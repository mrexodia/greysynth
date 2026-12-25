(* PolySim/BitTrans nonlinear MBA reduction, quotient polynomials, grouping, and recovery.
All algebraic outputs are untrusted until Rewrite_proof replay succeeds. *)

include Norm_poly

module AndPolynomial = Map.Make (Int)

let polysim_candidate cost expression =
  let nonlinear_memo = Nodes.create 128 in
  let rec has_nonlinear_product node =
    match Nodes.find_opt nonlinear_memo node with
    | Some result -> result
    | None ->
        let result =
          match node with
          | E.Binary { f = E.Mul; x; y; _ }
            when Option.is_none (constant_value x)
                 && Option.is_none (constant_value y) -> true
          | E.Unary { x; _ } -> has_nonlinear_product x
          | E.Binary { x; y; _ } ->
              has_nonlinear_product x || has_nonlinear_product y
          | E.Ite { c; t; e; _ } ->
              has_nonlinear_product c || has_nonlinear_product t
              || has_nonlinear_product e
          | _ -> false
        in
        Nodes.add nonlinear_memo node result;
        result
  in
  if not (has_nonlinear_product expression) then None else
  let width = E.sizeof expression in
  let modulus = Z.shift_left Z.one width in
  let normalize value =
    let value = Z.erem value modulus in
    if Z.sign value < 0 then Z.add value modulus else value
  in
  let atoms_table = Nodes.create 32 and collected_bitwise = Nodes.create 128
  and collected_ring = Nodes.create 128 in
  let rec collect_bitwise node =
    if not (Nodes.mem collected_bitwise node) then (
      Nodes.add collected_bitwise node ();
      match node with
    | E.Cst value when Bitvector.is_zeros value || Bitvector.is_fill value -> ()
    | E.Unary { f = E.Not; x; _ } -> collect_bitwise x
    | E.Binary { f = (E.And | E.Or | E.Xor); x; y; _ } ->
        collect_bitwise x; collect_bitwise y
    | atom -> Nodes.replace atoms_table atom ());
  and collect_ring node =
    if not (Nodes.mem collected_ring node) then (
      Nodes.add collected_ring node ();
      match node with
    | E.Unary { f = E.Minus; x; _ } -> collect_ring x
    | E.Binary { f = (E.Plus | E.Minus | E.Mul); x; y; _ } ->
        collect_ring x; collect_ring y
    | (E.Unary { f = E.Not; _ }
      | E.Binary { f = (E.And | E.Or | E.Xor); _ }) as bitwise ->
        collect_bitwise bitwise
    | E.Cst _ -> ()
    | atom -> Nodes.replace atoms_table atom ())
  in
  collect_ring expression;
  let atoms =
    Nodes.fold (fun atom () result -> atom :: result) atoms_table []
    |> List.sort E.compare |> Array.of_list
  in
  let atom_count = Array.length atoms in
  if atom_count < 2 || atom_count > 32
     || Array.exists (fun atom -> E.sizeof atom <> width) atoms
     || Greysynth_utils.Utils.dag_size_bounded ~limit:2048 expression > 2048
  then None
  else
    let atom_index expression =
      let rec find index =
        if index = atom_count then None
        else if E.is_equal atoms.(index) expression then Some index
        else find (index + 1)
      in
      find 0
    in
    let pure_memo = Nodes.create 128 in
    let rec pure_bitwise expression =
      match Nodes.find_opt pure_memo expression with
      | Some result -> result
      | None ->
          let result =
            match atom_index expression with
            | Some _ -> true
            | None ->
                match expression with
                | E.Cst value -> Bitvector.is_zeros value || Bitvector.is_fill value
                | E.Unary { f = E.Not; x; _ } -> pure_bitwise x
                | E.Binary { f = (E.And | E.Or | E.Xor); x; y; _ } ->
                    pure_bitwise x && pure_bitwise y
                | _ -> false
          in
          Nodes.add pure_memo expression result;
          result
    in
    let operations = ref 0 and total_monomials = ref 0 in
    let tick () =
      incr operations;
      if !operations > 1_000_000 then raise Ring_candidate_too_complex
    in
    let add_term monomial coefficient polynomial =
      tick ();
      let coefficient = normalize coefficient in
      let old = Option.value (AndPolynomial.find_opt monomial polynomial) ~default:Z.zero in
      let coefficient = normalize (Z.add old coefficient) in
      let result =
        if Z.equal coefficient Z.zero then AndPolynomial.remove monomial polynomial
        else AndPolynomial.add monomial coefficient polynomial
      in
      if AndPolynomial.cardinal result > 64 then raise Ring_candidate_too_complex;
      result
    in
    let poly_constant value = add_term 0 value AndPolynomial.empty in
    let add left right = AndPolynomial.fold add_term left right in
    let neg polynomial =
      AndPolynomial.fold
        (fun monomial coefficient result -> add_term monomial (Z.neg coefficient) result)
        polynomial AndPolynomial.empty
    in
    let sub left right = add left (neg right) in
    let scale coefficient polynomial =
      AndPolynomial.fold
        (fun monomial value result -> add_term monomial (Z.mul coefficient value) result)
        polynomial AndPolynomial.empty
    in
    let mul left right =
      AndPolynomial.fold
        (fun left_monomial left_coefficient result ->
          AndPolynomial.fold
            (fun right_monomial right_coefficient result ->
              add_term (left_monomial lor right_monomial)
                (Z.mul left_coefficient right_coefficient) result)
            right result)
        left AndPolynomial.empty
    in
    let memo = Nodes.create 64 in
    let rec transform expression =
      match Nodes.find_opt memo expression with
      | Some result -> result
      | None ->
          let result =
            match atom_index expression with
            | Some index -> add_term (1 lsl index) Z.one AndPolynomial.empty
            | None ->
                match expression with
                | E.Cst value when Bitvector.is_zeros value -> AndPolynomial.empty
                | E.Cst value when Bitvector.is_fill value -> poly_constant Z.one
                | E.Unary { f = E.Not; x; _ } -> sub (poly_constant Z.one) (transform x)
                | E.Binary { f = E.And; x; y; _ } -> mul (transform x) (transform y)
                | E.Binary { f = E.Or; x; y; _ } ->
                    let x = transform x and y = transform y in
                    sub (add x y) (mul x y)
                | E.Binary { f = E.Xor; x; y; _ } ->
                    let x = transform x and y = transform y in
                    sub (add x y) (scale (Z.of_int 2) (mul x y))
                | _ -> raise Ring_candidate_too_complex
          in
          Nodes.add memo expression result;
          result
    in
    let conjunction monomial =
      let terms = ref [] in
      for index = 0 to atom_count - 1 do
        if monomial land (1 lsl index) <> 0 then terms := atoms.(index) :: !terms
      done;
      match List.rev !terms with
      | head :: tail -> List.fold_left (E.binary E.And) head tail
      | [] -> constant width (Z.pred modulus)
    in
    let scaled coefficient term =
      if Z.equal coefficient Z.one then term
      else if Z.equal coefficient (Z.pred modulus) then E.unary E.Minus term
      else E.binary E.Mul (constant width coefficient) term
    in
    let expansion expression =
      let polynomial = transform expression in
      total_monomials := !total_monomials + AndPolynomial.cardinal polynomial;
      if !total_monomials > 2048 then raise Ring_candidate_too_complex;
      let terms =
        AndPolynomial.fold
          (fun monomial coefficient result ->
            let coefficient = if monomial = 0 then normalize (Z.neg coefficient)
              else coefficient in
            if Z.equal coefficient Z.zero then result
            else
              let term =
                if monomial = 0 then constant width coefficient
                else scaled coefficient (conjunction monomial)
              in
              term :: result)
          polynomial []
      in
      match List.sort E.compare terms with
      | [] -> zeros width
      | terms -> build_balanced E.Plus terms
    in
    let replacements = Nodes.create 64 in
    let linear_edges = ref [] and ring_edges = ref [] and nonlinear = ref false in
    let simplify_factor factor =
      match ring_polynomial_candidate cost factor with
      | Some candidate when cost candidate < cost factor ->
          ring_edges := (factor, candidate) :: !ring_edges;
          candidate
      | _ -> factor
    in
    let rec substitute expression =
      match Nodes.find_opt replacements expression with
      | Some result -> result
      | None ->
          let result =
            if pure_bitwise expression then (
              let result = expansion expression in
              if not (E.is_equal expression result) then
                linear_edges := (expression, result) :: !linear_edges;
              result)
            else
              match expression with
              | E.Unary { f; x; _ } -> E.unary f (substitute x)
              | E.Binary { f = E.Mul; x; y; _ } ->
                  let x = simplify_factor (substitute x)
                  and y = simplify_factor (substitute y) in
                  if Option.is_none (constant_value x) && Option.is_none (constant_value y)
                  then nonlinear := true;
                  E.binary E.Mul x y
              | E.Binary { f; x; y; _ } -> E.binary f (substitute x) (substitute y)
              | E.Ite { c; t; e; _ } -> E.ite (substitute c) (substitute t) (substitute e)
              | node -> node
          in
          Nodes.add replacements expression result;
          result
    in
    try
      let substituted = substitute expression in
      if not !nonlinear || List.length !linear_edges > 64 then None
      else
        match
          ring_polynomial_candidate ~max_operations:200_000
            ~max_monomials:4096 ~max_degree:16 cost substituted
        with
        | None -> None
        | Some polynomial ->
            let compact =
              if atom_count <= 8 then
                linear_candidates ~max_atoms:8 cost polynomial
                |> List.sort (fun left right -> Int.compare (cost left) (cost right))
                |> function head :: _ -> head | [] -> polynomial
              else polynomial
            in
            if cost compact >= cost expression then None
            else
              Some
                (compact, List.rev !linear_edges,
                 List.rev ((substituted, polynomial) :: !ring_edges),
                 if E.is_equal compact polynomial then [] else [ polynomial, compact ])
    with Ring_candidate_too_complex -> None

let nonlinear_poly_candidate ?(max_cost = 16_384) cost expression =
  match minterm_ring_poly_candidate cost expression with
  | Some _ as candidate -> candidate
  | None ->
      let expression_cost = cost expression in
      if expression_cost > max_cost then None
      else
        let has_bitwise =
          if expression_cost <= 2048 then true
          else
            let memo = Nodes.create 128 in
            let rec inspect node =
              match Nodes.find_opt memo node with
              | Some result -> result
              | None ->
                  let result =
                    match node with
                    | E.Unary { f = E.Not; _ }
                    | E.Binary { f = (E.And | E.Or | E.Xor); _ } -> true
                    | E.Unary { x; _ } -> inspect x
                    | E.Binary { x; y; _ } -> inspect x || inspect y
                    | E.Ite { c; t; e; _ } -> inspect c || inspect t || inspect e
                    | _ -> false
                  in
                  Nodes.add memo node result;
                  result
            in
            inspect expression
        in
        if has_bitwise
           && Greysynth_utils.Utils.dag_size_bounded ~limit:1024 expression <= 1024
        then polysim_candidate cost expression
        else None

let pair_complementary_atoms cost expression =
  if cost expression > 4096 then None else
  let width = E.sizeof expression in
  let atoms = Nodes.create 16 in
  let rec bitwise = function
    | E.Cst value when Bitvector.is_zeros value || Bitvector.is_fill value -> ()
    | E.Unary { f = E.Not; x; _ } -> bitwise x
    | E.Binary { f = (E.And | E.Or | E.Xor); x; y; _ } -> bitwise x; bitwise y
    | atom -> Nodes.replace atoms atom ()
  and inspect = function
    | E.Unary { f = E.Not; _ } as value -> bitwise value
    | E.Binary { f = (E.And | E.Or | E.Xor); _ } as value -> bitwise value
    | E.Unary { x; _ } -> inspect x
    | E.Binary { x; y; _ } -> inspect x; inspect y
    | E.Ite { c; t; e; _ } -> inspect c; inspect t; inspect e
    | _ -> ()
  in
  inspect expression;
  let atoms = Nodes.fold (fun atom () result -> atom :: result) atoms []
    |> List.filter (fun atom -> E.sizeof atom = width)
    |> List.sort E.compare |> Array.of_list in
  if Array.length atoms < 2 || Array.length atoms > 12
     || Greysynth_utils.Utils.dag_size_bounded ~limit:512 expression > 512
  then None
  else
    let replacements = Nodes.create 8 and ring_edges = ref []
    and linear_edges = ref [] in
    let fill = constant width (Z.pred (Z.shift_left Z.one width)) in
    let complement atom = E.unary E.Not atom in
    let negative atom = E.binary E.Minus (E.unary E.Minus atom) (integer width 1) in
    let pair left right =
      if Nodes.mem replacements left || Nodes.mem replacements right then ()
      else
        let sum = E.binary E.Plus left right in
        match ring_polynomial_candidate cost sum with
        | Some candidate when E.is_equal candidate fill ->
            let source, base =
              if cost right > cost (complement left) then right, left
              else if cost left > cost (complement right) then left, right
              else if E.compare left right <= 0 then right, left else left, right
            in
            let algebraic = negative base and replacement = complement base in
            Nodes.add replacements source replacement;
            ring_edges := (source, algebraic) :: !ring_edges;
            linear_edges := (algebraic, replacement) :: !linear_edges
        | _ -> ()
    in
    for i = 0 to Array.length atoms - 1 do
      for j = i + 1 to Array.length atoms - 1 do
        pair atoms.(i) atoms.(j)
      done
    done;
    if Nodes.length replacements = 0 then None
    else
      let memo = Nodes.create 64 in
      let rec rewrite node =
        match Nodes.find_opt replacements node with
        | Some result -> result
        | None ->
            match Nodes.find_opt memo node with
            | Some result -> result
            | None ->
                let result =
                  match node with
                  | E.Unary { f; x; _ } -> E.unary f (rewrite x)
                  | E.Binary { f; x; y; _ } -> E.binary f (rewrite x) (rewrite y)
                  | E.Ite { c; t; e; _ } -> E.ite (rewrite c) (rewrite t) (rewrite e)
                  | value -> value
                in
                Nodes.add memo node result;
                result
      in
      let candidate = rewrite expression in
      if cost candidate >= cost expression then None
      else Some (candidate, List.rev !ring_edges, List.rev !linear_edges)

let correlated_null_candidate cost expression =
  if cost expression > 4096
     || Greysynth_utils.Utils.dag_size_bounded ~limit:512 expression > 512
  then None else
  let ring_edges = ref [] and linear_edges = ref [] and changed = ref false in
  let canonical_memo = Nodes.create 32 in
  let rec canonical_ac node =
    match Nodes.find_opt canonical_memo node with
    | Some result -> result
    | None ->
        let result =
          match node with
          | E.Unary { f; x; _ } -> E.unary f (canonical_ac x)
          | E.Binary { f = (E.Plus | E.Mul | E.And | E.Or | E.Xor as f); x; y; _ } ->
              let x = canonical_ac x and y = canonical_ac y in
              if E.compare x y <= 0 then E.binary f x y else E.binary f y x
          | E.Binary { f; x; y; _ } -> E.binary f (canonical_ac x) (canonical_ac y)
          | value -> value
        in
        Nodes.add canonical_memo node result;
        result
  in
  let memo = Nodes.create 64 in
  let rec rewrite node =
    match Nodes.find_opt memo node with
    | Some result -> result
    | None ->
        let rebuilt =
          match node with
          | E.Unary { f; x; _ } -> E.unary f (rewrite x)
          | E.Binary { f; x; y; _ } -> E.binary f (rewrite x) (rewrite y)
          | E.Ite { c; t; e; _ } -> E.ite (rewrite c) (rewrite t) (rewrite e)
          | value -> value
        in
        let result =
          match rebuilt with
          | E.Unary { f = E.Minus;
                      x = E.Binary { f = E.Or; x = left; y = right; _ }; _ } ->
              let original_left = left and original_right = right in
              let left = canonical_ac left and right = canonical_ac right in
              let relation = E.binary E.Plus left right in
              (match ring_polynomial_candidate cost relation with
              | Some zero when E.is_equal zero (zeros (E.sizeof node)) ->
                  let normalized = E.unary E.Minus (E.binary E.Or left right) in
                  let injected = E.binary E.Plus normalized relation in
                  let candidate = E.binary E.And left right in
                  if not (E.is_equal original_left left) then
                    linear_edges := (original_left, left) :: !linear_edges;
                  if not (E.is_equal original_right right) then
                    linear_edges := (original_right, right) :: !linear_edges;
                  ring_edges := (normalized, injected) :: !ring_edges;
                  linear_edges := (injected, candidate) :: !linear_edges;
                  changed := true;
                  candidate
              | _ -> rebuilt)
          | _ -> rebuilt
        in
        Nodes.add memo node result;
        result
  in
  let candidate = rewrite expression in
  if not !changed || cost candidate >= cost expression then None
  else Some (candidate, List.rev !ring_edges, List.rev !linear_edges)

let minterm_polynomial_candidate cost expression =
  Option.bind (minterm_ring_expansion expression expression)
    (fun (equalities, ring_equalities, expanded, _) ->
      Option.bind (ring_polynomial_candidate cost expanded) (fun candidate ->
          if cost candidate >= cost expression then None
          else Some (candidate, equalities, (expanded, candidate) :: ring_equalities)))

let factor_group_steps cost expression =
  let width = E.sizeof expression in
  let modulus = Z.shift_left Z.one width in
  let normalize value =
    let value = Z.erem value modulus in
    if Z.sign value < 0 then Z.add value modulus else value
  in
  let rec additive coefficient = function
    | E.Binary { f = E.Plus; x; y; _ } -> additive coefficient x @ additive coefficient y
    | E.Binary { f = E.Minus; x; y; _ } ->
        additive coefficient x @ additive (Z.neg coefficient) y
    | E.Unary { f = E.Minus; x; _ } -> additive (Z.neg coefficient) x
    | term -> [ normalize coefficient, term ]
  in
  let rec factors coefficient = function
    | E.Cst value -> (normalize (Z.mul coefficient (Bitvector.value_of value)), [])
    | E.Unary { f = E.Minus; x; _ } -> factors (Z.neg coefficient) x
    | E.Binary { f = E.Mul; x; y; _ } ->
        let left_coefficient, left = factors coefficient x in
        let right_coefficient, right = factors Z.one y in
        (normalize (Z.mul left_coefficient right_coefficient), left @ right)
    | factor -> (normalize coefficient, [ factor ])
  in
  let terms =
    additive Z.one expression
    |> List.map (fun (coefficient, term) ->
           let coefficient, factors = factors coefficient term in
           (coefficient, List.sort E.compare factors))
  in
  let frequencies = Sexpr.BvTbl.create 32 in
  List.iter
    (fun (_, factors) ->
      List.sort_uniq E.compare factors
      |> List.iter (fun factor ->
             let count = Option.value (Sexpr.BvTbl.find_opt frequencies factor) ~default:0 in
             Sexpr.BvTbl.replace frequencies factor (count + 1)))
    terms;
  let selected =
    Sexpr.BvTbl.fold
      (fun factor frequency result ->
        if frequency < 2 then result else (factor, frequency) :: result)
      frequencies []
    |> List.sort (fun (left, left_frequency) (right, right_frequency) ->
           let order = Int.compare right_frequency left_frequency in
           if order <> 0 then order
           else
             let size_order = Int.compare (cost right) (cost left) in
             if size_order = 0 then E.compare left right else size_order)
    |> (fun factors ->
         let rec take count = function
           | _ when count = 0 -> []
           | [] -> []
           | head :: tail -> head :: take (count - 1) tail
         in
         take 6 factors)
  in
  List.filter_map (fun (factor, _) ->
      let remove_factor factors =
        let rec remove prefix = function
          | [] -> None
          | head :: tail when E.is_equal head factor -> Some (List.rev_append prefix tail)
          | head :: tail -> remove (head :: prefix) tail
        in
        remove [] factors
      in
      let grouped, remainder =
        List.fold_left
          (fun (grouped, remainder) (coefficient, factors) ->
            match remove_factor factors with
            | Some cofactor -> ((coefficient, cofactor) :: grouped, remainder)
            | None -> (grouped, (coefficient, factors) :: remainder))
          ([], []) terms
      in
      let term_expression (coefficient, factors) =
        let product =
          match factors with
          | [] -> None
          | head :: tail -> Some (List.fold_left (E.binary E.Mul) head tail)
        in
        match product with
        | None -> constant width coefficient
        | Some product when Z.equal coefficient Z.one -> product
        | Some product -> E.binary E.Mul (constant width coefficient) product
      in
      let sum terms =
        match List.map term_expression (List.rev terms) with
        | [] -> zeros width
        | head :: tail -> List.fold_left (E.binary E.Plus) head tail
      in
      let cofactor = sum grouped in
      let remainder_expression = sum remainder in
      let candidates =
        let variables =
          Sample_evaluator.variables_of_expr cofactor
          |> List.map (fun (name, size) -> E.var name size name)
        in
        let ring = Option.to_list (ring_polynomial_candidate cost cofactor) in
        variables @ ring @ linear_candidates cost cofactor
        |> List.filter (fun candidate -> cost candidate < cost cofactor)
        |> List.sort_uniq (fun left right ->
               let order = Int.compare (cost left) (cost right) in
               if order = 0 then E.compare left right else order)
      in
      let simplification =
        match
          List.find_map
            (fun candidate ->
              if not (Rewrite.samples_agree cofactor candidate) then None
              else
                Option.map (fun proof -> (candidate, proof))
                  (minterm_ring_proof cofactor candidate))
            candidates
        with
        | Some _ as result -> result
        | None -> Some (cofactor, ([], []))
      in
      Option.bind simplification (fun (simplified, (equalities, cofactor_ring)) ->
          let factored = E.binary E.Mul factor cofactor in
          let raw_simplified = E.binary E.Mul factor simplified in
          let simplified_factored =
            if is_number Z.zero simplified then zeros width
            else if is_number Z.one simplified then factor
            else if is_number (Z.pred modulus) simplified then E.unary E.Minus factor
            else raw_simplified
          in
          let raw =
            if is_number Z.zero remainder_expression then factored
            else E.binary E.Plus factored remainder_expression
          in
          let candidate =
            if is_number Z.zero simplified_factored then remainder_expression
            else if is_number Z.zero remainder_expression then simplified_factored
            else E.binary E.Plus simplified_factored remainder_expression
          in
          if cost candidate >= cost expression then None
          else
            let post =
              if is_number Z.zero remainder_expression then raw_simplified
              else E.binary E.Plus raw_simplified remainder_expression
            in
            let cleanup =
              (if E.is_equal raw_simplified simplified_factored then cofactor_ring
               else (raw_simplified, simplified_factored) :: cofactor_ring)
              |> fun edges ->
              if E.is_equal post candidate then edges else (post, candidate) :: edges
            in
            Some (candidate, equalities, (expression, raw) :: cleanup)))
    selected

let factor_group_candidate cost expression =
  let finish current equalities ring_equalities =
    if E.is_equal current expression then None
    else
      let refinements =
        Option.to_list (ring_polynomial_candidate cost current)
        @ linear_candidates cost current
        |> List.filter (fun candidate ->
               cost candidate < cost current && Rewrite.samples_agree current candidate)
        |> List.sort (fun left right -> Int.compare (cost left) (cost right))
      in
      match refinements with
      | candidate :: _ ->
          let next_equalities, next_ring =
            match minterm_ring_proof current candidate with
            | Some proof -> proof
            | None ->
                (match ring_polynomial_candidate cost current with
                | Some ring when E.is_equal ring candidate -> ([], [ current, candidate ])
                | _ -> ([ current, candidate ], []))
          in
          Some (candidate, equalities @ next_equalities,
                ring_equalities @ next_ring)
      | [] -> Some (current, equalities, ring_equalities)
  in
  let rec loop remaining current equalities ring_equalities =
    let terminal = finish current equalities ring_equalities in
    if remaining = 0 then terminal
    else
      let descendants =
        factor_group_steps cost current
        |> List.filter_map (fun (candidate, next_equalities, next_ring) ->
               if cost candidate >= cost current then None
               else
                 loop (remaining - 1) candidate
                   (equalities @ next_equalities) (ring_equalities @ next_ring))
      in
      List.fold_left
        (fun best candidate ->
          match best with
          | None -> Some candidate
          | Some (previous, _, _) ->
              let expression, _, _ = candidate in
              if cost expression < cost previous then Some candidate else best)
        terminal descendants
  in
  loop 6 expression [] []

let partial_linear_sum_candidate cost expression =
  if Greysynth_utils.Utils.dag_size_bounded ~limit:1024 expression > 1024 then None
  else
    let protected = Nodes.create 32 in
    let protect = function
      | (E.Binary { f = (E.Plus | E.Minus); _ } as node) ->
          Nodes.replace protected node ()
      | _ -> ()
    in
    let rec inspect = function
      | E.Unary { f = E.Not; x; _ } -> protect x; inspect x
      | E.Binary { f = (E.And | E.Or | E.Xor); x; y; _ } ->
          protect x; protect y; inspect x; inspect y
      | E.Unary { x; _ } -> inspect x
      | E.Binary { x; y; _ } -> inspect x; inspect y
      | E.Ite { c; t; e; _ } -> inspect c; inspect t; inspect e
      | _ -> ()
    in
    inspect expression;
    let used_protected = ref
      (match expression with
       | E.Binary { f = E.Minus; x = E.Binary { f = E.And; _ };
                    y = E.Binary { f = E.Minus; _ }; _ } -> true
       | _ -> false) in
    let rec additive sign = function
      | term when Nodes.mem protected term ->
          used_protected := true;
          [ if sign then term else E.unary E.Minus term ]
      | E.Binary { f = E.Plus; x; y; _ } -> additive sign x @ additive sign y
      | E.Binary { f = E.Minus; x; y; _ } -> additive sign x @ additive (not sign) y
      | E.Unary { f = E.Minus; x; _ } -> additive (not sign) x
      | E.Binary { f = E.Mul;
                   x = E.Binary { f = (E.Plus | E.Minus as op); x; y; _ };
                   y = factor; _ }
      | E.Binary { f = E.Mul; x = factor;
                   y = E.Binary { f = (E.Plus | E.Minus as op); x; y; _ }; _ } ->
          let left = E.binary E.Mul factor x and right = E.binary E.Mul factor y in
          if op = E.Plus then additive sign left @ additive sign right
          else additive sign left @ additive (not sign) right
      | term -> [ if sign then term else E.unary E.Minus term ]
    in
    let rec nonlinear = function
      | E.Binary { f = E.Mul; x; y; _ }
        when Option.is_none (constant_value x) && Option.is_none (constant_value y) -> true
      | E.Unary { x; _ } -> nonlinear x
      | E.Binary { x; y; _ } -> nonlinear x || nonlinear y
      | E.Ite { c; t; e; _ } -> nonlinear c || nonlinear t || nonlinear e
      | _ -> false
    in
    let terms = additive true expression in
    if List.length terms < 3 || List.length terms > 64 then None
    else
      let nonlinear_terms, linear_terms =
        List.partition nonlinear terms
      in
      if linear_terms = [] || (nonlinear_terms = [] && not !used_protected)
      then None
      else
        let sum = function
          | [] -> zeros (E.sizeof expression)
          | head :: tail -> List.fold_left (E.binary E.Plus) head tail
        in
        let nonlinear_sum = sum nonlinear_terms and linear_sum = sum linear_terms in
        let best_linear source =
          linear_candidates ~max_atoms:6 cost source
          |> List.filter (fun candidate -> Rewrite.samples_agree source candidate)
          |> List.sort (fun left right -> Int.compare (cost left) (cost right))
          |> function candidate :: _ when cost candidate < cost source -> Some candidate
                    | _ -> None
        in
        let linear_ring = ring_polynomial_candidate cost linear_sum in
        let options = ref [] in
        Option.iter
          (fun candidate ->
            options := (candidate, [], [ linear_sum, candidate ]) :: !options)
          (best_linear linear_sum);
        Option.iter
          (fun ring ->
            options := (ring, [ linear_sum, ring ], []) :: !options;
            Option.iter
              (fun candidate ->
                options := (candidate, [ linear_sum, ring ], [ ring, candidate ]) :: !options)
              (best_linear ring))
          linear_ring;
        let simplified_linear, linear_ring_edges, linear_equalities =
          match
            !options
            |> List.sort (fun (left, _, _) (right, _, _) ->
                   Int.compare (cost left) (cost right))
          with
          | best :: _ -> best
          | [] -> linear_sum, [], []
        in
        let simplified_nonlinear =
          Option.value (ring_polynomial_candidate cost nonlinear_sum)
            ~default:nonlinear_sum
        in
        let partitioned = if nonlinear_terms = [] then linear_sum
          else E.binary E.Plus nonlinear_sum linear_sum in
        let candidate = if nonlinear_terms = [] then simplified_linear
          else E.binary E.Plus simplified_nonlinear simplified_linear in
        if cost candidate >= cost expression then None
        else
          let ring_equalities = ref [ expression, partitioned ] in
          if not (E.is_equal simplified_nonlinear nonlinear_sum) then
            ring_equalities := (nonlinear_sum, simplified_nonlinear) :: !ring_equalities;
          ring_equalities := linear_ring_edges @ !ring_equalities;
          Some (candidate, List.rev !ring_equalities, linear_equalities)

let ite_mask_candidate cost expression =
  match expression with
  | E.Ite { c; t; e; _ } when E.sizeof c = 1 && is_number Z.zero t ->
      let mask = E.unary (E.Sext (E.sizeof e - 1)) c in
      let candidate = E.binary E.And e (E.unary E.Not mask) in
      if cost candidate <= cost expression then Some candidate else None
  | E.Ite { c; t; e; _ } when E.sizeof c = 1 && is_number Z.zero e ->
      let mask = E.unary (E.Sext (E.sizeof t - 1)) c in
      let candidate = E.binary E.And t mask in
      if cost candidate <= cost expression then Some candidate else None
  | _ -> None

let limb_product_candidate_decomposed cost expression =
  let width = E.sizeof expression in
  let rec lift_low target_bits = function
    | E.Unary { f = E.Restrict { lo = 0; hi }; x = base; _ }
      when hi + 1 = target_bits -> Some base
    | E.Unary { f; x; _ } -> Option.map (E.unary f) (lift_low target_bits x)
    | E.Binary { f = (E.And | E.Or | E.Xor as op); x; y; _ } ->
        Option.bind (lift_low target_bits x) (fun x ->
            Option.map (fun y -> E.binary op x y) (lift_low target_bits y))
    | _ -> None
  in
  let detect_low node =
    match node with
    | E.Unary { f = E.Uext extension; x; _ }
      when extension > 0 && extension < width && 2 * (width - extension) >= width ->
        let k = width - extension in
        Option.map (fun base -> (k, base)) (lift_low k x)
    | E.Binary { f = E.And; x; y; _ } ->
        let check mask base =
          let v = Bitvector.value_of mask in
          if Z.sign v > 0 && Z.popcount (Z.succ v) = 1 then
            let k = Z.trailing_zeros (Z.succ v) in
            if k > 0 && k < width && 2 * k >= width then Some (k, base) else None
          else None
        in
        (match x, y with
        | E.Cst m, base -> check m base
        | base, E.Cst m -> check m base
        | _ -> None)
    | _ -> None
  in
  let high_matches k node =
    let low_mask = Z.pred (Z.shift_left Z.one k) in
    let expected =
      Z.logand (Z.lognot low_mask) (Z.pred (Z.shift_left Z.one width))
    in
    match node with
    | E.Binary { f = E.And; x = E.Cst mask; y = base; _ }
      when Z.equal (Bitvector.value_of mask) expected -> Some base
    | E.Binary { f = E.And; x = base; y = E.Cst mask; _ }
      when Z.equal (Bitvector.value_of mask) expected -> Some base
    | _ -> None
  and factors = function E.Binary { f = E.Mul; x; y; _ } -> [x,y; y,x] | _ -> [] in
  match expression with
  | E.Binary { f = E.Plus; x; y; _ } ->
      let answers = ref [] in
      let offer lo_a b lo_b hi_a =
        match detect_low lo_a, detect_low lo_b with
        | Some (ka, a), Some (kb, same_b) when E.is_equal b same_b ->
            (match high_matches ka hi_a with
            | Some same_a when E.is_equal a same_a && ka + kb >= width ->
                let candidate = E.binary E.Mul a b in
                if cost candidate < cost expression then (
                  let hi_mask_b =
                    Z.logand
                      (Z.lognot (Z.pred (Z.shift_left Z.one kb)))
                      (Z.pred (Z.shift_left Z.one width))
                  in
                  let hi_b = E.binary E.And (constant width hi_mask_b) b in
                  let expanded_a = E.binary E.Plus lo_a hi_a
                  and expanded_b = E.binary E.Plus lo_b hi_b in
                  let loab = E.binary E.Mul lo_a b
                  and hiab = E.binary E.Mul hi_a b
                  and hialob = E.binary E.Mul hi_a lo_b
                  and hiahib = E.binary E.Mul hi_a hi_b in
                  let qa = E.unary (E.Uext ka) (E.restrict ~lo:ka ~hi:(width - 1) a)
                  and qb = E.unary (E.Uext kb) (E.restrict ~lo:kb ~hi:(width - 1) b) in
                  let sha = E.binary E.Lsl qa (constant width (Z.of_int ka))
                  and shb = E.binary E.Lsl qb (constant width (Z.of_int kb)) in
                  let fa = E.binary E.Mul (constant width (Z.shift_left Z.one ka)) qa
                  and fb = E.binary E.Mul (constant width (Z.shift_left Z.one kb)) qb in
                  answers :=
                    ( candidate,
                      [ a, expanded_a; b, expanded_b; hi_a, sha; hi_b, shb ],
                      [ sha, fa; shb, fb ],
                      [ expression, E.binary E.Plus loab hialob;
                        E.binary E.Mul expanded_a b, E.binary E.Plus loab hiab;
                        E.binary E.Mul hi_a expanded_b, E.binary E.Plus hialob hiahib;
                        E.binary E.Mul fa fb, zeros width;
                        E.binary E.Plus hialob (zeros width), hialob ] )
                    :: !answers)
            | _ -> ())
        | _ -> ()
      in
      List.iter (fun (lo_a, b) -> List.iter (fun (lo_b, hi_a) ->
          offer lo_a b lo_b hi_a) (factors y)) (factors x);
      List.iter (fun (lo_a, b) -> List.iter (fun (lo_b, hi_a) ->
          offer lo_a b lo_b hi_a) (factors x)) (factors y);
      !answers |> List.sort (fun (a,_,_,_) (b,_,_,_) -> Int.compare (cost a) (cost b))
      |> List.find_opt (fun _ -> true)
  | _ -> None

let limb_product_candidate cost expression =
  Option.map
    (fun (cand, smt, lin, ring) -> (cand, smt @ lin, ring))
    (limb_product_candidate_decomposed cost expression)

let complement_offset_candidate cost expression =
  let rec flatten sign node result = match node with
    | E.Binary { f = E.Plus; x; y; _ } -> flatten sign y (flatten sign x result)
    | E.Binary { f = E.Minus; x; y; _ } -> flatten (not sign) y (flatten sign x result)
    | E.Unary { f = E.Minus; x; _ } -> flatten (not sign) x result
    | term -> (sign, term) :: result
  in
  let terms = flatten true expression [] |> List.rev |> Array.of_list in
  let nonconstant = Array.fold_left (fun n (_,term) ->
      if Option.is_some (constant_value term) then n else n+1) 0 terms in
  if nonconstant < 2 then None else
  let answer = ref None in
  for i=0 to Array.length terms-1 do
    match terms.(i), constant_value (snd terms.(i)) with
    | (stored_sign,_), Some value
      when Z.equal (Bitvector.value_of value) Z.one
           || Z.equal (Bitvector.value_of value) (Z.pred (Z.shift_left Z.one (E.sizeof expression))) ->
        let constant_sign = if Z.equal (Bitvector.value_of value) Z.one
          then stored_sign else not stored_sign in
        for j=0 to Array.length terms-1 do
          if i<>j && Option.is_none !answer then
            let term_sign, body = terms.(j) in
            let eligible = match body with
              | E.Binary { f = (E.Plus | E.Minus | E.Mul); _ } -> false
              | _ -> cost body <= 16
            in
            if eligible && ((constant_sign && term_sign)
                            || ((not constant_sign) && not term_sign)) then (
              let replacement = if constant_sign then E.unary E.Minus (E.unary E.Not body)
                else E.unary E.Not body in
              let pair_lhs = E.binary E.Plus
                  (if stored_sign then snd terms.(i) else E.unary E.Minus (snd terms.(i)))
                  (if term_sign then body else E.unary E.Minus body) in
              let used=[i;j] and remainder=ref[] in
              Array.iteri(fun k(s,t)->if not(List.mem k used)then remainder:=(if s then t else E.unary E.Minus t)::!remainder)terms;
              let rest=match List.rev !remainder with []->zeros(E.sizeof expression)|h::t->List.fold_left(E.binary E.Plus)h t in
              let grouped=E.binary E.Plus pair_lhs rest and with_rhs=E.binary E.Plus replacement rest in
              let candidate=if E.is_equal rest(zeros(E.sizeof expression))then replacement else with_rhs in
              if cost candidate<=cost expression then answer:=Some(candidate,
                [expression,grouped;with_rhs,candidate],[pair_lhs,replacement])
            )
        done
    | _ -> ()
  done;
  !answer

let rec factored_xor_delta_candidate cost expression =
  let width = E.sizeof expression in
  let parse_scaled expected = function
    | E.Binary { f = E.Mul; x; y; _ } ->
        let check coefficient body =
          match constant_value coefficient, body with
          | Some value, E.Binary { f = E.And; x; y; _ }
            when Z.equal (Bitvector.value_of value) expected -> Some (x, y)
          | _ -> None
        in (match check x y with Some _ as result -> result | None -> check y x)
    | _ -> None
  in
  let negative_two = Z.sub (Z.shift_left Z.one width) (Z.of_int 2) in
  let parsed = match expression with
    | E.Binary { f = E.Plus; x; y; _ } ->
        (match parse_scaled negative_two y with
        | Some pair -> Some (x, y, pair, false)
        | None -> Option.map (fun pair -> y, x, pair, true) (parse_scaled negative_two x))
    | E.Binary { f = E.Minus; x = e1; y = correction; _ } ->
        Option.map (fun pair -> e1, correction, pair, false) (parse_scaled (Z.of_int 2) correction)
    | _ -> None
  in
  let factors = function
    | E.Binary { f = E.Mul; x; y; _ } -> [ x, y; y, x ] | _ -> [] in
  match parsed with
  | Some (e1, correction, (x, y), swapped) ->
      let sum = E.binary E.Plus x y and candidate = E.binary E.Xor x y in
      if cost candidate >= cost expression || not (Rewrite.samples_agree e1 sum)
      then None else
      let canonical = match expression with
        | E.Binary { f = E.Plus; _ } ->
            if swapped then E.binary E.Plus correction sum else E.binary E.Plus sum correction
        | _ -> E.binary E.Minus sum correction
      in
      let factored = ref None in
      List.iter (fun (m, a) -> List.iter (fun (other_m, b) ->
        if E.is_equal m other_m then
          List.iter (fun (e_m, s) -> if E.is_equal e_m m then
            factored := Some (m, a, b, s)) (factors e1)) (factors y)) (factors x);
      (match !factored with
      | Some (m, a, b, s) ->
          let expanded = E.binary E.Mul m (E.binary E.Plus a b) in
          Some (candidate,
                [ s, E.binary E.Plus a b; canonical, candidate ],
                [ e1, expanded; expanded, sum ])
      | None ->
          Some (candidate, [ e1, sum; canonical, candidate ], []))
  | None ->
      let rec flatten sign node result = match node with
        | E.Binary { f = E.Plus; x; y; _ } -> flatten sign y (flatten sign x result)
        | E.Binary { f = E.Minus; x; y; _ } ->
            flatten (not sign) y (flatten sign x result)
        | E.Unary { f = E.Minus; x; _ } -> flatten (not sign) x result
        | term -> (sign, term) :: result
      in
      let terms = flatten true expression [] |> List.rev |> Array.of_list in
      if Array.length terms <= 2 || Array.length terms > 12 then None else
      let answer = ref None in
      for i = 0 to Array.length terms - 1 do
        for j = 0 to Array.length terms - 1 do
          if i <> j && fst terms.(i) && Option.is_none !answer then
            let correction_sign, correction = terms.(j) in
            let pair = if correction_sign then E.binary E.Plus (snd terms.(i)) correction
              else E.binary E.Minus (snd terms.(i)) correction in
            match factored_xor_delta_candidate cost pair with
            | Some (replacement, linear, rings) ->
                let used = [ i; j ] in
                let remainder = ref [] in
                Array.iteri (fun n (sign, term) -> if not (List.mem n used) then
                  remainder := (if sign then term else E.unary E.Minus term) :: !remainder) terms;
                let sum first rest = List.fold_left (E.binary E.Plus) first (List.rev rest) in
                let grouped = sum pair !remainder and candidate = sum replacement !remainder in
                if cost candidate < cost expression then
                  answer := Some (candidate, linear, (expression, grouped) :: rings)
            | None -> ()
        done
      done;
      !answer

let three_xor_delta_candidate cost expression =
  let width = E.sizeof expression in
  let and_parts = function E.Binary { f = E.And; x; y; _ } -> [x,y; y,x] | _ -> []
  and or_parts = function E.Binary { f = E.Or; x; y; _ } -> [x,y; y,x] | _ -> []
  and xor_parts = function E.Binary { f = E.Xor; x; y; _ } -> [x,y; y,x] | _ -> [] in
  match expression with
  | E.Binary { f = E.Minus; x = sum; y = E.Binary { f = E.Mul; x; y; _ }; _ } ->
      let majority = if is_number (Z.of_int 2) x then Some y
        else if is_number (Z.of_int 2) y then Some x else None in
      (match majority with
      | None -> None
      | Some majority ->
          let triples = ref [] in
          List.iter (fun (first, second) ->
            List.iter (fun (y,z) ->
              List.iter (fun (x, yz) ->
                List.iter (fun (yy,zz) ->
                  if (E.is_equal y yy && E.is_equal z zz)
                     || (E.is_equal y zz && E.is_equal z yy)
                  then triples := (x,y,z,None) :: !triples) (or_parts yz))
                (and_parts first)) (and_parts second)) (or_parts majority);
          List.iter (fun (first,second)->
            List.iter(fun(p,q)->List.iter(fun(r,pq)->
              List.iter(fun(pp,qq)->if E.is_equal p pp&&E.is_equal q qq then
                triples:=(p,q,r,None)::!triples)(xor_parts pq))(and_parts second))
              (and_parts first)) (or_parts majority);
          let rec leaves result = function
            | E.Binary { f = (E.And | E.Or); x; y; _ } ->
                leaves (leaves result x) y
            | value -> value :: result
          in
          let atoms = leaves [] majority |> List.sort_uniq E.compare in
          (match atoms with
          | [x;y;z] ->
              let canonical_majority = E.binary E.Or
                  (E.binary E.And x (E.binary E.Or y z)) (E.binary E.And y z) in
              if Rewrite.samples_agree majority canonical_majority then
                triples := (x,y,z,Some canonical_majority) :: !triples
          | _ -> ());
          !triples |> List.filter_map (fun (x,y,z,majority_bridge) ->
            let expanded = E.binary E.Plus x (E.binary E.Plus y z) in
            if not (Rewrite.samples_agree sum expanded) then None else
            let canonical = E.binary E.Minus expanded
                (E.binary E.Mul (constant width (Z.of_int 2)) majority) in
            let candidate = E.binary E.Xor x (E.binary E.Xor y z) in
            if cost candidate < cost expression then
              let ring_ok = match ring_polynomial_candidate cost
                  (E.binary E.Minus sum expanded) with
                | Some value -> E.is_equal value (zeros (E.sizeof expression))
                | None -> false in
              let factor_proof () =
                let factors = function
                  | E.Binary { f = E.Mul; x; y; _ } -> [x,y; y,x] | _ -> [] in
                let sum_parts = match sum with
                  | E.Binary { f = E.Plus; x; y; _ } -> [x,y; y,x] | _ -> [] in
                let triples = [x,y,z; x,z,y; y,z,x] in
                List.find_map (fun (first,second,rest) ->
                  List.find_map (fun (m,a) ->
                    List.find_map (fun (mm,b) ->
                      let factor_bridge = if E.is_equal m mm then Some []
                        else if Rewrite.samples_agree m mm then Some [mm,m] else None in
                      Option.bind factor_bridge (fun factor_bridge ->
                      List.find_map (fun (e1,r) -> if not (E.is_equal r rest) then None else
                        List.find_map (fun (em,s) -> if not (E.is_equal em m) then None else
                          let ab=E.binary E.Plus a b in
                          let mab=E.binary E.Mul m ab in
                          let second'=E.binary E.Mul m b in
                          let xy=E.binary E.Plus first second' in
                          let associated=E.binary E.Plus first
                              (E.binary E.Plus second' rest) in
                          Some (factor_bridge @ [s,ab],
                                [mab,xy;E.binary E.Plus xy rest,associated]))
                          (factors e1)) sum_parts)) (factors second)) (factors first)) triples
              in
              let identity_edges = match majority_bridge with
                | None -> [canonical,candidate]
                | Some canonical_majority ->
                    let canonical' = E.binary E.Minus expanded
                        (E.binary E.Mul (constant width (Z.of_int 2)) canonical_majority) in
                    [majority,canonical_majority;canonical',candidate]
              in
              if ring_ok then Some (candidate,identity_edges,[sum,expanded])
              else (match factor_proof () with
                | Some (linear,rings) -> Some(candidate,identity_edges @ linear,rings)
                | None -> Some(candidate,identity_edges @ [sum,expanded],[]))
            else None) |> List.sort (fun (a,_,_) (b,_,_) -> Int.compare (cost a) (cost b))
          |> List.find_opt (fun _ -> true))
  | _ -> None

type selector_literal = {
  selector_base : E.t;
  selector_positive : bool;
  selector_expression : E.t;
  selector_bridge : (E.t * E.t) option;
}

let disjoint_mask_selector_candidate cost expression =
  if cost expression < 8 || cost expression > 4096 then None else
  let width = E.sizeof expression in
  let rec flatten operation = function
    | E.Binary { f; x; y; _ } when f = operation ->
        flatten operation x @ flatten operation y
    | value -> [ value ]
  in
  let balanced operation identity = function
    | [] -> identity | values -> build_balanced operation values
  in
  let literal = function
    | E.Unary { f = E.Not; x; _ } as value ->
        { selector_base=x; selector_positive=false; selector_expression=value;
          selector_bridge=None }
    | (E.Binary { f = E.Minus; x = E.Unary { f = E.Not; x = a; _ }; y=b; _ } as value) ->
        let base=E.binary E.Plus a b in
        let canonical=E.unary E.Not base in
        { selector_base=base;selector_positive=false;selector_expression=canonical;
          selector_bridge=Some(value,canonical) }
    | (E.Binary { f = E.Plus; x = E.Unary { f = E.Not; x = a; _ }; y=b; _ } as value)
    | (E.Binary { f = E.Plus; x=b; y = E.Unary { f = E.Not; x = a; _ }; _ } as value) ->
        let base=E.binary E.Minus a b in
        let canonical=E.unary E.Not base in
        { selector_base=base;selector_positive=false;selector_expression=canonical;
          selector_bridge=Some(value,canonical) }
    | value ->
        { selector_base=value;selector_positive=true;selector_expression=value;
          selector_bridge=None }
  in
  let rec flatten_conjunction = function
    |E.Binary { f=E.And;x;y;_ }->flatten_conjunction x@flatten_conjunction y
    |E.Unary { f=E.Not;x=E.Binary { f=E.Or;x=u;y=v;_ };_ }->
        flatten_conjunction(E.unary E.Not u)@flatten_conjunction(E.unary E.Not v)
    |value->[value]
  in
  let normalize_arm arm =
    let literals=flatten_conjunction arm |>List.map literal in
    let expression=literals|>List.map(fun l->l.selector_expression)
      |>balanced E.And (constant width Z.minus_one) in
    expression,literals
  in
  let complementary left right =
    List.exists(fun a->List.exists(fun b->a.selector_positive<>b.selector_positive
      && E.is_equal a.selector_base b.selector_base)right)left
  in
  let bridges=ref [] in
  let rec canonicalize node =
    let parsed=literal node in
    match parsed.selector_bridge with
    |Some edge->bridges:=edge::!bridges;parsed.selector_expression
    |None->match node with
      |E.Unary { f;x;_ }->E.unary f(canonicalize x)
      |E.Binary { f;x;y;_ }->E.binary f(canonicalize x)(canonicalize y)
      |E.Ite { c;t;e;_ }->E.ite(canonicalize c)(canonicalize t)(canonicalize e)
      |value->value
  in
  let normalize_or node =
    let arms=flatten E.Or node in
    if List.length arms<2 || List.length arms>8 then node else
    let parsed=List.map normalize_arm arms in
    List.iter(fun(_,ls)->List.iter(fun l->Option.iter(fun e->bridges:=e::!bridges)
      l.selector_bridge)ls)parsed;
    let rec pairwise=function
      | []->true|(_,a)::rest->List.for_all(fun(_,b)->complementary a b)rest&&pairwise rest in
    if pairwise parsed then parsed|>List.map fst|>balanced E.Xor(zeros width) else node
  in
  let rec normalize_top = function
    | E.Binary { f=E.Xor;x;y;_ }->E.binary E.Xor(normalize_top x)(normalize_top y)
    | (E.Binary { f=E.Or;_ } as node)->normalize_or node
    | node->node
  in
  let rewritten=canonicalize expression in
  let normalized=normalize_top rewritten in
  let factor_key value=
    let l=literal value in l.selector_base,l.selector_positive,l.selector_expression
  in
  let factors term=flatten_conjunction term|>List.map factor_key
    |>List.sort(fun(a,pa,_)(b,pb,_)->let c=E.compare a b in if c<>0 then c else Bool.compare pa pb) in
  let expr_of fs=fs|>List.map(fun(_,_,e)->e)|>balanced E.And(constant width Z.minus_one) in
  let compare_factor(a,pa,_)(b,pb,_)=let c=E.compare a b in if c<>0 then c else Bool.compare pa pb in
  let equal_factors a b=List.compare compare_factor a b=0 in
  let cancel terms=
    terms|>List.sort (List.compare compare_factor)
    |>List.fold_left(fun acc term->match acc with
      | previous::rest when equal_factors previous term->rest
      | _->term::acc)[]|>List.rev in
  let expand_noise terms =
    let find_partner rest x = List.exists(equal_factors x)rest in
    let expand_one all term =
      let rec choose prefix=function
        | []->None
        | ((_,_,E.Unary { f=E.Not;x=(E.Binary { f=E.Xor;_ } as xor);_ }) as current)::tail->
            let common=List.rev_append prefix tail in
            let leaves=flatten E.Xor xor in
            let expanded=match leaves with
              |first::rest->E.unary E.Not first::rest|[]->[] in
            let terms=List.map(fun leaf->factors(E.binary E.And(expr_of common)leaf))expanded in
            if List.exists(find_partner all)terms then Some terms
            else choose(current::prefix)tail
        | ((_,_,(E.Binary { f=E.Xor;_ } as xor)) as current)::tail->
            let common=List.rev_append prefix tail in
            let terms=flatten E.Xor xor
              |>List.map(fun leaf->factors(E.binary E.And(expr_of common)leaf)) in
            if List.exists(find_partner all)terms then Some terms
            else choose(current::prefix)tail
        | head::tail->choose(head::prefix)tail
      in choose[]term
    in
    let rec loop acc=function
      | []->List.rev acc
      | term::rest->(match expand_one terms term with
        |None->loop(term::acc)rest|Some values->loop(List.rev_append values acc)rest) in
    loop[]terms
  in
  let remove_one target values=
    let rec loop acc=function
      | []->None
      | head::tail when compare_factor head target=0->Some(List.rev_append acc tail)
      | head::tail->loop(head::acc)tail in loop[]values
  in
  let merge_complements terms =
    let rec find_pair prefix=function
      | []->None
      | left::rest->
          let answer=List.find_map(fun right->
            List.find_map(fun(base,positive,_ as lit)->
              let opposite=(base,not positive,
                if positive then E.unary E.Not base else base) in
              match remove_one lit left,remove_one opposite right with
              |Some l,Some r when equal_factors l r->Some(left,right,l)
              |_ ->None)left)rest in
          (match answer with Some _ as x->x|None->find_pair(left::prefix)rest)
    in
    let rec fixed fuel values = if fuel=0 then values else match find_pair[]values with
      |None->values|Some(left,right,merged)->
          let remaining=ref[]and removed_left=ref false and removed_right=ref false in
          List.iter(fun value->if not !removed_left&&equal_factors value left then removed_left:=true
            else if not !removed_right&&equal_factors value right then removed_right:=true
            else remaining:=value::!remaining)values;
          fixed(fuel-1)(merged::!remaining)
    in fixed 16 terms
  in
  let common_factors left right =
    let rec loop common l r=match l,r with
      |a::xs,b::ys->let order=compare_factor a b in
        if order=0 then loop(a::common)xs ys
        else if order<0 then loop common xs r else loop common l ys
      |_ ->List.rev common
    in loop[]left right
  in
  let subtract common values =
    List.fold_left(fun rest factor->Option.value(remove_one factor rest)~default:rest)values common
  in
  let factor_common terms =
    let rec best_pair best indexed = match indexed with
      |[]->best
      |(i,left)::rest->
        let best=List.fold_left(fun best(j,right)->
          let common=common_factors left right in
          if common=[] then best else
          let lrem=subtract common left and rrem=subtract common right in
          let payload=E.binary E.Xor(expr_of lrem)(expr_of rrem) in
          let merged=common@[(payload,true,payload)]|>List.sort compare_factor in
          let saving=cost(expr_of left)+cost(expr_of right)-cost(expr_of merged) in
          match best with None when saving>0->Some(saving,i,j,merged)
            |Some(old,_,_,_)when saving>old->Some(saving,i,j,merged)|_->best)best rest in
        best_pair best rest
    in
    let rec fixed fuel values=if fuel=0 then values else
      let indexed=List.mapi(fun i value->i,value)values in
      match best_pair None indexed with None->values|Some(_,i,j,merged)->
        let remaining=values|>List.mapi(fun k value->k,value)
          |>List.filter_map(fun(k,value)->if k=i||k=j then None else Some value)in
        fixed(fuel-1)(merged::remaining)
    in fixed 24 terms
  in
  let terms=flatten E.Xor normalized|>List.map factors|>expand_noise|>cancel
    |>merge_complements|>cancel|>factor_common|>cancel in
  let candidate=terms|>List.map expr_of|>balanced E.Xor(zeros width) in
  if cost candidate>=cost expression then None else
    let normalization_edges = if E.is_equal rewritten normalized then []
      else [rewritten,normalized] in
    let linear_mba_equalities=List.sort_uniq Stdlib.compare(List.rev !bridges)
      @ normalization_edges @ [ normalized,candidate ] in
    Some(candidate,linear_mba_equalities,[])

let common_factor_ring_cancel_candidate cost expression =
  if cost expression>4096 then None else
  let rec additive positive result=function
    |E.Binary { f=E.Plus;x;y;_ }->additive positive(additive positive result x)y
    |E.Binary { f=E.Minus;x;y;_ }->additive(not positive)(additive positive result x)y
    |E.Unary { f=E.Minus;x;_ }->additive(not positive)result x
    |value->(positive,value)::result in
  let rec factors=function
    |E.Binary { f=E.Mul;x;y;_ }->factors x@factors y|value->[value]in
  let remove_one target values =
    let rec loop prefix=function []->None
      |head::tail when E.is_equal target head->Some(List.rev_append prefix tail)
      |head::tail->loop(head::prefix)tail in loop[]values in
  let product width=function []->constant width Z.one|values->build_balanced E.Mul values in
  let signed positive value=if positive then value else E.unary E.Minus value in
  let terms=additive true[]expression|>Array.of_list in
  if Array.length terms<2||Array.length terms>4 then None else
  let width=E.sizeof expression and answers=ref[]in
  for i=0 to Array.length terms-1 do for j=i+1 to Array.length terms-1 do
    let si,ti=terms.(i)and sj,tj=terms.(j)in
    let fi=factors ti and fj=factors tj in
    let common=fi|>List.filter(function E.Cst _->false|_->true)
      |>List.filter(fun factor->List.exists(E.is_equal factor)fj)
      |>List.sort_uniq E.compare in
    if common<>[]then
      let ri=List.fold_left(fun rest factor->Option.value(remove_one factor rest)~default:rest)fi common
      and rj=List.fold_left(fun rest factor->Option.value(remove_one factor rest)~default:rest)fj common in
      let residual=E.binary E.Plus(signed si(product width ri))(signed sj(product width rj))in
      let simplified=Option.value(ring_polynomial_candidate cost residual)~default:residual in
      let factored=E.binary E.Mul simplified(product width common)in
      let remaining=Array.to_list terms|>List.mapi(fun index term->index,term)
        |>List.filter_map(fun(index,(sign,value))->if index=i||index=j then None
          else Some(signed sign value))in
      let candidate=match factored::remaining with
        |[value]->value|values->build_balanced E.Plus values in
      if cost candidate<cost expression then answers:=candidate::!answers
  done done;
  !answers|>List.sort_uniq E.compare|>List.sort(fun a b->Int.compare(cost a)(cost b))
  |>function candidate::_->Some candidate|[]->None

let masked_complement_delta_candidate cost expression =
  if cost expression>256 then None else
  let rec and_factors=function
    |E.Binary { f=E.And;x;y;_ }->and_factors x@and_factors y|value->[value]in
  let remove_one target values =
    let rec loop prefix=function []->None
      |head::tail when E.is_equal target head->Some(List.rev_append prefix tail)
      |head::tail->loop(head::prefix)tail in loop[]values in
  match expression with
  |E.Binary { f=E.Minus;x=left;y=right;_ }->
      let lf=and_factors left and rf=and_factors right in
      lf|>List.find_map(fun u->if cost u>=cost expression then None else
        match remove_one u rf with
        |Some remaining when remaining<>[]->
            let b=build_balanced E.And remaining in
            let candidate=E.binary E.Minus(E.binary E.Xor u b)b in
            if cost candidate<cost expression&&Rewrite.samples_agree expression candidate
            then Some(candidate,[expression,candidate])else None
        |_ ->None)
  |_ ->None

let ideal_complement_factor_candidate cost expression =
  let zero=zeros(E.sizeof expression)in
  let mul_parts=function E.Binary { f=E.Mul;x;y;_ }->[x,y;y,x]|_->[] in
  let rec mul_factors=function
    |E.Binary { f=E.Mul;x;y;_ }->mul_factors x@mul_factors y|value->[value]in
  let remove_factors needed available =
    let rec remove_one target prefix=function
      |[]->None|head::tail when E.is_equal target head->Some(List.rev_append prefix tail)
      |head::tail->remove_one target(head::prefix)tail in
    List.fold_left(fun result factor->Option.bind result(remove_one factor []))
      (Some available)needed in
  let plus_parts=function E.Binary { f=E.Plus;x;y;_ }->[x,y;y,x]|_->[] in
  let terms=plus_parts expression in
  let answers = terms |> List.concat_map (fun (first,second) ->
    mul_parts first |> List.concat_map (fun (shifted,a) ->
      plus_parts shifted |> List.filter_map (fun (p,h) ->
        match remove_factors(mul_factors h)(mul_factors second)with
        |Some remaining when remaining<>[]->
          let b=build_balanced E.Mul remaining in
          let sum=E.binary E.Plus a b in
          if not (Rewrite.samples_agree sum zero) then None else
          let candidate=E.binary E.Mul p a in
          if cost candidate>=cost expression then None else
          let grouped=E.binary E.Plus candidate(E.binary E.Mul h sum) in
          Some(candidate,[],[sum,zero],
            [expression,grouped;
             E.binary E.Plus candidate(E.binary E.Mul h zero),candidate])
        |_ ->None))) in
  match answers|>List.sort(fun(a,_,_,_)(b,_,_,_)->Int.compare(cost a)(cost b))with
  |head::_->Some head|[]->None

let conjugate_nilpotent_product_candidate cost expression =
  let width=E.sizeof expression in
  if cost expression<10||cost expression>2048 then None else
  let rec factors=function E.Binary { f=E.Mul;x;y;_ }->factors x@factors y|value->[value]in
  let rec additive positive result=function
    |E.Binary { f=E.Plus;x;y;_ }->additive positive(additive positive result x)y
    |E.Binary { f=E.Minus;x;y;_ }->additive(not positive)(additive positive result x)y
    |E.Unary { f=E.Minus;x;_ }->additive(not positive)result x
    |value->(positive,value)::result in
  let normalize_ideal positive term =
    let signed value=if positive then value else E.unary E.Minus value in
    match term with
    |E.Binary { f=E.Mul;x=E.Cst coefficient;y=body;_ }
    |E.Binary { f=E.Mul;x=body;y=E.Cst coefficient;_ }->
        let modulus=Z.shift_left Z.one width in
        let value=Z.erem(if positive then Bitvector.value_of coefficient
          else Z.neg(Bitvector.value_of coefficient))modulus in
        let value=if Z.sign value<0 then Z.add value modulus else value in
        let half=Z.shift_left Z.one(width-1)in
        if Z.equal value Z.zero then zeros width
        else if Z.gt value half then
          E.unary E.Minus(E.binary E.Mul(constant width(Z.sub modulus value))body)
        else E.binary E.Mul(constant width value)body
    |_ ->signed term in
  let parse factor =
    let terms=additive true[]factor in
    let ideals,bases=List.partition(fun(sign,term)->
      2*low_zero_bits(normalize_ideal sign term)>=width)terms in
    match ideals,bases with
    |[sign,ideal],_::_ ->
        let base=bases|>List.map(fun(sign,value)->if sign then value else E.unary E.Minus value)
          |>List.sort E.compare|>build_balanced E.Plus in
        [base,normalize_ideal sign ideal]
    |_ ->[]in
  let values=factors expression|>Array.of_list and answer=ref None in
  for i=0 to Array.length values-1 do for j=i+1 to Array.length values-1 do
    if Option.is_none !answer then
    List.iter(fun(base,left_ideal)->
      List.iter(fun(other_base,right_ideal)->
        if low_zero_bits left_ideal+low_zero_bits right_ideal>=width
           &&E.is_equal base other_base
           &&Rewrite.samples_agree(E.binary E.Plus left_ideal right_ideal)(zeros width)then
          let remaining=Array.to_list values|>List.mapi(fun index value->index,value)
            |>List.filter_map(fun(index,value)->if index=i||index=j then None else Some value)in
          let replacement=E.binary E.Mul base base in
          let candidate=match replacement::remaining with
            |[value]->value|all->build_balanced E.Mul all in
          if cost candidate<cost expression then answer:=Some candidate)
        (parse values.(j)))(parse values.(i))
  done done;
  !answer

let carmichael_parity_power_candidate cost expression =
  let width=E.sizeof expression in
  if width<4||width>8||cost expression<5 then None else
  let rec factors=function E.Binary { f=E.Mul;x;y;_ }->factors x@factors y|value->[value]in
  match factors expression with
  |[]->None
  |base::rest->
      let exponent=1+List.length rest and period=1 lsl(width-2)in
      if exponent<width||exponent mod period<>0||not(List.for_all(E.is_equal base)rest)
      then None else
      let candidate=E.unary(E.Uext(width-1))(E.restrict~lo:0~hi:0 base)in
      if cost candidate<cost expression then Some candidate else None

let high_mask_ideal_cancel_candidate cost expression =
  if cost expression>4096 then None else
  match expression with
  | E.Binary { f = (E.Plus | E.Minus); _ } ->
  let width=E.sizeof expression in
  let parse_mask=function
    |E.Binary { f=E.And;x=E.Cst mask;y=body;_ }
    |E.Binary { f=E.And;x=body;y=E.Cst mask;_ }->
        let value=Bitvector.value_of mask in
        if Z.equal value Z.zero then None else
        let bits=Z.trailing_zeros value in
        if bits>=1&&bits<width&&Z.equal value
          (Z.logand(Z.shift_left(Z.pred(Z.shift_left Z.one(width-bits)))bits)
             (Z.pred(Z.shift_left Z.one width)))
        then Some(mask,body,bits)else None
    |_ ->None
  in
  let rec signed positive result=function
    |E.Binary { f=E.Plus;x;y;_ }->signed positive(signed positive result x)y
    |E.Binary { f=E.Minus;x;y;_ }->signed(not positive)(signed positive result x)y
    |E.Unary { f=E.Minus;x;_ }->signed(not positive)result x
    |value->(positive,value)::result
  in
  let terms=signed true[]expression|>Array.of_list in
  let mask_count = ref 0 in
  for idx = 0 to Array.length terms - 1 do
    if Option.is_some (parse_mask (snd terms.(idx))) then incr mask_count
  done;
  if !mask_count < 2 then None else
  let complement_bridges=ref[]and canonical_ring_bridges=ref[]in
  let rec canonicalize node =
    let result=match node with
      |E.Binary { f=E.Minus;x=E.Unary { f=E.Not;x=a;_ };y=b;_ }->
          let a' = canonicalize a and b' = canonicalize b in
          let rebuilt = E.binary E.Minus (E.unary E.Not a') b' in
          let value=E.unary E.Not(E.binary E.Plus a' b')in
          complement_bridges:=(rebuilt,value)::!complement_bridges;value
      |E.Binary { f=E.Plus;x=E.Unary { f=E.Not;x=a;_ };y=b;_ } ->
          let a' = canonicalize a and b' = canonicalize b in
          let rebuilt = E.binary E.Plus (E.unary E.Not a') b' in
          let value=E.unary E.Not(E.binary E.Minus a' b')in
          complement_bridges:=(rebuilt,value)::!complement_bridges;value
      |E.Binary { f=E.Plus;x=b;y=E.Unary { f=E.Not;x=a;_ };_ }->
          let a' = canonicalize a and b' = canonicalize b in
          let rebuilt = E.binary E.Plus b' (E.unary E.Not a') in
          let value=E.unary E.Not(E.binary E.Minus a' b')in
          complement_bridges:=(rebuilt,value)::!complement_bridges;value
      |E.Unary { f;x;_ }->E.unary f(canonicalize x)
      |E.Binary { f;x;y;_ }->
          let x=canonicalize x and y=canonicalize y in
          let rebuilt = E.binary f x y in
          let value =
            match f, x, y with
            | E.Xor, E.Unary { f = E.Not; x = a; _ }, b
            | E.Xor, b, E.Unary { f = E.Not; x = a; _ } ->
                let left, right = if E.compare a b <= 0 then a, b else b, a in
                E.unary E.Not (E.binary E.Xor left right)
            | (E.Plus | E.Mul | E.And | E.Or | E.Xor), _, _ when E.compare y x < 0 ->
                E.binary f y x
            | _ -> rebuilt
          in
          if not(E.is_equal rebuilt value)then
            if f=E.Mul || f=E.Plus then canonical_ring_bridges:=(rebuilt,value)::!canonical_ring_bridges
            else complement_bridges:=(rebuilt,value)::!complement_bridges;
          value
      |_ ->node in result
  in
  let signed_expr positive value=if positive then value else E.unary E.Minus value in
  let rebuild replacements =
    replacements|>List.map(fun(sign,value)->signed_expr sign value)
    |>function []->zeros width|values->build_balanced E.Plus values in
  let relation base other =
    let compare_term(left_sign,left)(right_sign,right)=
      let order=Bool.compare left_sign right_sign in
      if order<>0 then order else E.compare left right in
    let base_terms=signed true[]base|>List.sort compare_term
    and other_terms=signed true[]other|>List.sort compare_term in
    let remove_one target values =
      let rec loop prefix=function
        |[]->None
        |head::tail when compare_term target head=0->Some(List.rev_append prefix tail)
        |head::tail->loop(head::prefix)tail in loop[]values in
    let remaining=List.fold_left(fun result term->Option.bind result(remove_one term))
      (Some other_terms)base_terms in
    match remaining with
    |Some[(positive,ideal)]->Some(positive,ideal)
    |Some(_ :: _ as items)->Some(true,rebuild items)
    |_->None
  in
  let answer=ref None in
  for i=0 to Array.length terms-1 do
    for j=i+1 to Array.length terms-1 do
      if Option.is_none !answer then
      let sign_i,left=terms.(i)and sign_j,right=terms.(j)in
      if sign_i<>sign_j then match parse_mask left,parse_mask right with
      |Some(mask,lbase_raw,k),Some(rmask,rbase_raw,rk)when k=rk&&Bitvector.equal mask rmask->
          let lbase=canonicalize lbase_raw and rbase=canonicalize rbase_raw in
          let attempt base perturbed perturbed_body perturbed_sign positive ideal =
            if low_zero_bits ideal<k then None else
            Option.map(fun (low_smt, low_lin, low_ring) ->
              let mask_expr=E.constant mask in
              let masked value=E.binary E.And mask_expr value in
              let masked_i=masked ideal in
              let operation=if positive then E.Plus else E.Minus in
              let canonical_body=E.binary operation base ideal in
              let masked_perturbed=masked(E.binary operation base masked_i)in
              let distributed=E.binary operation(masked base)masked_i in
              let residual_positive=perturbed_sign=positive in
              let remaining=Array.to_list terms|>List.mapi(fun index term->index,term)
                |>List.filter_map(fun(index,term)->if index=i||index=j then None else Some term)in
              let candidate=rebuild((residual_positive,ideal)::remaining)in
              let masked_candidate=rebuild((residual_positive,masked_i)::remaining)in
              let normalized_terms=Array.to_list terms|>List.mapi(fun index term->
                if index=i&&E.is_equal left perturbed then fst term,distributed
                else if index=j&&E.is_equal right perturbed then fst term,distributed
                else if index=i||index=j then fst term,masked base else term)in
              let normalized=rebuild normalized_terms in
              if cost candidate>=cost expression then None
              else Some(candidate,low_smt@[masked_perturbed,distributed],
                List.rev !complement_bridges @ low_lin,
                List.rev !canonical_ring_bridges @ low_ring @
                [perturbed_body,canonical_body;
                 expression,rebuild(Array.to_list terms);normalized,masked_candidate]))
              (low_zero_mask_proof_decomposed ideal k)|>Option.join
          in
          let result=match relation lbase rbase with
            |Some(positive,ideal)->attempt lbase right rbase sign_j positive ideal
            |None->(match relation rbase lbase with
              |Some(positive,ideal)->attempt rbase left lbase sign_i positive ideal|None->None)in
          Option.iter(fun value->answer:=Some value)result
      |_ ->()
    done
  done;
  !answer
  | _ -> None

let compound_borrow_candidate cost expression =
  let direct_borrow =
    let and_parts=function E.Binary { f=E.And;x;y;_ }->[x,y;y,x]|_->[]in
    let xor_parts=function E.Binary { f=E.Xor;x;y;_ }->[x,y;y,x]|_->[]in
    let scaled_and=function
      |E.Binary { f=E.Mul;x;y;_ }->
          let check coefficient body=if is_number(Z.of_int 2)coefficient then
            and_parts body|>List.map(fun(a,b)->body,a,b)else[]in
          check x y@check y x
      |_ ->[]in
    match expression with
    |E.Binary { f=E.Minus;x=xor;y=scaled;_ }->
        xor_parts xor|>List.find_map(fun(a,b)->
          scaled_and scaled|>List.find_map(fun(_,aa,complement)->
            if not(Rewrite.samples_agree a aa)
               ||not(Rewrite.samples_agree(E.binary E.Plus b complement)
                       (constant(E.sizeof expression)Z.minus_one))then None else
            let not_b=E.unary E.Not b in
            let transformed_and=E.binary E.And a not_b in
            let transformed_scaled=match scaled with
              |E.Binary { f=E.Mul;x;y=_;_ } when is_number(Z.of_int 2)x->
                  E.binary E.Mul x transformed_and
              |E.Binary { f=E.Mul;x=_;y;_ } when is_number(Z.of_int 2)y->
                  E.binary E.Mul transformed_and y
              |_ ->scaled in
            let transformed=E.binary E.Minus xor transformed_scaled in
            let candidate=E.binary E.Minus b a in
            if cost candidate>=cost expression then None else
            let bridges=(if E.is_equal aa a then[]else[aa,a])
              @if E.is_equal complement not_b then[]else[complement,not_b]in
            Some(candidate,[],bridges@[transformed,candidate])))
    |_ ->None
  in
  match direct_borrow with Some result->Some result|None->
  let width = E.sizeof expression and negative_two = Z.sub
      (Z.shift_left Z.one (E.sizeof expression)) (Z.of_int 2) in
  let rec flatten sign node result = match node with
    | E.Binary { f = E.Plus; x; y; _ } -> flatten sign y (flatten sign x result)
    | E.Binary { f = E.Minus; x; y; _ } -> flatten (not sign) y (flatten sign x result)
    | E.Unary { f = E.Minus; x; _ } -> flatten (not sign) x result
    | term -> (sign, term) :: result
  in
  let terms = flatten true expression [] |> List.rev |> Array.of_list in
  let parse sign term = match term with
    | E.Binary { f = E.And; x; y; _ } -> Some (`Or, sign, x, y)
    | E.Binary { f = E.Mul; x; y; _ } ->
        let check coefficient body = match constant_value coefficient, body with
          | Some value, E.Binary { f = E.And; x; y; _ } ->
              let value = Bitvector.value_of value in
              if Z.equal value (Z.of_int 2) then Some (`Xor, sign, x, y)
              else if Z.equal value negative_two then Some (`Xor, not sign, x, y)
              else None
          | _ -> None
        in (match check x y with Some _ as result -> result | None -> check y x)
    | _ -> None
  in
  let answer = ref None in
  for i = 0 to Array.length terms - 1 do
    match parse (fst terms.(i)) (snd terms.(i)) with
    | Some (kind, positive, a, b) when Option.is_none !answer ->
        let used = Array.make (Array.length terms) false in used.(i) <- true;
        let consume sign node =
          let wanted = flatten sign node [] in
          List.for_all (fun (wanted_sign, wanted_term) ->
            let found = ref None in
            for j = 0 to Array.length terms - 1 do
              if not used.(j) && fst terms.(j) = wanted_sign
                 && E.is_equal (snd terms.(j)) wanted_term && Option.is_none !found
              then found := Some j
            done;
            Option.fold ~none:false ~some:(fun j -> used.(j) <- true; true) !found) wanted
        in
        let opposite = not positive in
        if consume opposite a && consume opposite b then (
          let signed sign value = if sign then value else E.unary E.Minus value in
          let pair_lhs = E.binary E.Plus (signed (fst terms.(i)) (snd terms.(i)))
              (E.binary E.Plus (signed opposite a) (signed opposite b)) in
          let body = E.binary (if kind = `Or then E.Or else E.Xor) a b in
          let pair_rhs = signed (not positive) body in
          let remainder = ref [] in
          Array.iteri (fun index (sign, term) -> if not used.(index) then
            remainder := signed sign term :: !remainder) terms;
          let rest = match List.rev !remainder with
            | [] -> zeros width
            | head :: tail -> List.fold_left (E.binary E.Plus) head tail in
          let grouped = E.binary E.Plus pair_lhs rest
          and with_rhs = E.binary E.Plus pair_rhs rest in
          let candidate = if E.is_equal rest (zeros width) then pair_rhs else with_rhs in
          if cost candidate < cost expression then
            answer := Some (candidate,
              [ expression, grouped; with_rhs, candidate ], [ pair_lhs, pair_rhs ]))
    | _ -> ()
  done;
  !answer

let complement_delta_candidate cost expression =
  let width = E.sizeof expression and negative_two = Z.sub
      (Z.shift_left Z.one (E.sizeof expression)) (Z.of_int 2) in
  let rec flatten sign node result = match node with
    | E.Binary { f = E.Plus; x; y; _ } -> flatten sign y (flatten sign x result)
    | E.Binary { f = E.Minus; x; y; _ } -> flatten (not sign) y (flatten sign x result)
    | E.Unary { f = E.Minus; x; _ } -> flatten (not sign) x result
    | term -> (sign, term) :: result
  in
  let terms = flatten true expression [] |> List.rev |> Array.of_list in
  let parse = function
    | E.Binary { f = E.Mul; x; y; _ } ->
        let check coefficient body = match constant_value coefficient, body with
          | Some value, E.Binary { f = E.And; x = a; y = b; _ } ->
              let value = Bitvector.value_of value in
              if Z.equal value (Z.of_int 2) then Some (true, a, b)
              else if Z.equal value negative_two then Some (false, a, b) else None
          | _ -> None
        in (match check x y with Some _ as result -> result | None -> check y x)
    | _ -> None
  in
  let answer = ref None in
  Array.iteri (fun i (outer_sign, term) -> match parse term with
    | Some (coefficient_positive, a, b) when Option.is_none !answer ->
        let positive = outer_sign = coefficient_positive in
        let try_pair a b =
          let wanted_a = not positive and wanted_not = positive in
          let ia = ref None and ib = ref None in
          Array.iteri (fun j (sign, value) ->
            if j <> i && sign = wanted_a && E.is_equal value a then ia := Some j;
            match value with
            | E.Unary { f = E.Not; x; _ } when j <> i && sign = wanted_not
                                                 && E.is_equal x b -> ib := Some j
            | _ -> ()) terms;
          match !ia, !ib with
          | Some ia, Some ib when ia <> ib ->
              let used = [ i; ia; ib ] in
              let lhs = E.binary E.Plus
                  (if positive then term else E.unary E.Minus term)
                  (E.binary E.Plus
                     (if wanted_a then a else E.unary E.Minus a)
                     (if wanted_not then E.unary E.Not b
                      else E.unary E.Minus (E.unary E.Not b))) in
              let rhs_body = E.unary E.Not (E.binary E.Xor a b) in
              let rhs = if positive then rhs_body else E.unary E.Minus rhs_body in
              let remaining = ref [] in
              Array.iteri (fun j (sign, value) -> if not (List.mem j used) then
                remaining := (if sign then value else E.unary E.Minus value) :: !remaining) terms;
              let remainder = match List.rev !remaining with
                | [] -> zeros width
                | head :: tail -> List.fold_left (E.binary E.Plus) head tail in
              let grouped = E.binary E.Plus lhs remainder
              and with_rhs = E.binary E.Plus rhs remainder in
              let candidate = if E.is_equal remainder (zeros width) then rhs else with_rhs in
              if cost candidate < cost expression then
                let cleanup = if E.is_equal candidate with_rhs then []
                  else [ with_rhs, candidate ] in
                answer := Some (candidate,
                  (expression, grouped) :: cleanup, [ lhs, rhs ])
          | _ -> ()
        in try_pair a b; try_pair b a
    | _ -> ()) terms;
  !answer

let unary_neg_cleanup_candidate cost expression =
  let candidate, rule = match expression with
    | E.Binary { f = E.Plus; x = E.Unary { f = E.Minus; x = a; _ }; y = b; _ }
    | E.Binary { f = E.Plus; x = b; y = E.Unary { f = E.Minus; x = a; _ }; _ } ->
        Some (E.binary E.Minus b a), `Ring
    | E.Binary { f = E.Mul; x = E.Unary { f = E.Minus; x = a; _ };
                 y = E.Unary { f = E.Minus; x = b; _ }; _ } ->
        Some (E.binary E.Mul a b), `Ring
    | E.Unary { f = E.Minus;
                x = E.Binary { f = E.Plus; x = one;
                               y = E.Binary { f = E.Plus; x; y; _ }; _ }; _ }
      when is_number Z.one one ->
        Some (E.binary E.Minus (E.unary E.Not x) y), `Linear
    | E.Unary { f = E.Minus; x = E.Binary { f = E.Plus; x; y; _ }; _ }
      when is_number Z.one x -> Some (E.unary E.Not y), `Linear
    | E.Unary { f = E.Minus;
                x = E.Binary { f = E.Plus;
                               x = E.Binary { f = E.Plus; x = one; y = x; _ };
                               y; _ }; _ }
      when is_number Z.one one ->
        Some (E.binary E.Minus (E.unary E.Not x) y), `Linear
    | E.Unary { f = E.Minus; x = E.Binary { f = E.Plus; x; y; _ }; _ }
      when is_number Z.one y -> Some (E.unary E.Not x), `Linear
    | _ -> None, `Ring
  in
  match candidate with
  | Some candidate when cost candidate <= cost expression ->
      Some (candidate,
            (if rule = `Ring then [ expression, candidate ] else []),
            (if rule = `Linear then [ expression, candidate ] else []))
  | _ -> None

let boolean_pair_sum_candidate cost expression =
  let rec flatten sign node result =
    if List.length result > 32 then result
    else match node with
      | E.Binary { f = E.Plus; x; y; _ } ->
          flatten sign y (flatten sign x result)
      | E.Binary { f = E.Minus; x; y; _ } ->
          flatten (not sign) y (flatten sign x result)
      | E.Unary { f = E.Minus; x; _ } -> flatten (not sign) x result
      | term -> (sign, term) :: result
  in
  let terms = flatten true expression [] |> List.rev |> Array.of_list in
  if Array.length terms < 2 || Array.length terms > 32 then None
  else
    let bitwise = function
      | E.Binary { f = ((E.And | E.Or | E.Xor) as operation); x; y; _ } ->
          if E.compare x y <= 0 then Some (operation, x, y)
          else Some (operation, y, x)
      | _ -> None
    in
    let signed sign term = if sign then term else E.unary E.Minus term in
    let identity sign1 op1 sign2 op2 =
      let sign_of operation =
        if op1 = operation then Some sign1
        else if op2 = operation then Some sign2 else None
      in
      match sign_of E.And, sign_of E.Or, sign_of E.Xor with
      | Some sa, Some so, _ when sa = so -> Some (sa, E.Plus)
      | Some sa, Some so, _ when so && not sa -> Some (true, E.Xor)
      | Some sa, Some so, _ when sa && not so -> Some (false, E.Xor)
      | Some sa, _, Some sx when sa = sx -> Some (sa, E.Or)
      | _, Some so, Some sx when so && not sx -> Some (true, E.And)
      | _, Some so, Some sx when sx && not so -> Some (false, E.And)
      | _ -> None
    in
    let used = Array.make (Array.length terms) false in
    let grouped = ref [] and replaced = ref [] and linear_mba_equalities = ref [] in
    for i = 0 to Array.length terms - 1 do
      if not used.(i) then
        match bitwise (snd terms.(i)) with
        | None -> ()
        | Some (op1, a1, b1) ->
            let found = ref None in
            let j = ref (i + 1) in
            while !j < Array.length terms && Option.is_none !found do
              if not used.(!j) then (
                match bitwise (snd terms.(!j)) with
                | Some (op2, a2, b2)
                  when E.is_equal a1 a2 && E.is_equal b1 b2 ->
                    Option.iter (fun replacement -> found := Some (!j, replacement))
                      (identity (fst terms.(i)) op1 (fst terms.(!j)) op2)
                | _ -> ());
              incr j
            done;
            Option.iter
              (fun (j, (sign_result, operation)) ->
                used.(i) <- true; used.(j) <- true;
                let left = E.binary E.Plus
                    (signed (fst terms.(i)) (snd terms.(i)))
                    (signed (fst terms.(j)) (snd terms.(j))) in
                let body = E.binary operation a1 b1 in
                let right = signed sign_result body in
                grouped := left :: !grouped;
                replaced := right :: !replaced;
                linear_mba_equalities := (left, right) :: !linear_mba_equalities)
              !found
    done;
    if !linear_mba_equalities = [] then None
    else (
      Array.iteri
        (fun index (sign, term) ->
          if not used.(index) then (
            let term = signed sign term in
            grouped := term :: !grouped; replaced := term :: !replaced))
        terms;
      let sum = function
        | [] -> zeros (E.sizeof expression)
        | head :: tail -> List.fold_left (E.binary E.Plus) head tail
      in
      let grouped_sum = sum (List.rev !grouped)
      and candidate = sum (List.rev !replaced) in
      if cost candidate >= cost expression then None
      else Some (candidate, List.rev !linear_mba_equalities,
                 [ expression, grouped_sum ]))

let ring_factor_unit_candidate cost expression =
  let rec flatten sign node result =
    if List.length result > 8 then result
    else match node with
      | E.Binary { f = E.Plus; x; y; _ } -> flatten sign y (flatten sign x result)
      | E.Binary { f = E.Minus; x; y; _ } ->
          flatten (not sign) y (flatten sign x result)
      | E.Unary { f = E.Minus; x; _ } -> flatten (not sign) x result
      | term -> (sign, term) :: result
  in
  let terms = flatten true expression [] |> List.rev |> Array.of_list in
  if Array.length terms < 2 || Array.length terms > 8 then None
  else
    let signed sign term = if sign then term else E.unary E.Minus term in
    let is_negated_factor left right =
      match left, right with
      | E.Unary { f = E.Minus; x; _ }, other when E.is_equal x other -> true
      | other, E.Unary { f = E.Minus; x; _ } when E.is_equal x other -> true
      | E.Binary { f = E.Minus; x = a; y = b; _ },
        E.Binary { f = E.Minus; x = c; y = d; _ } ->
          E.is_equal a d && E.is_equal b c
      | _ ->
          let rec flatten sign result = function
            | E.Binary { f = E.Plus; x; y; _ } -> flatten sign (flatten sign result x) y
            | E.Binary { f = E.Minus; x; y; _ } -> flatten (not sign) (flatten sign result x) y
            | E.Unary { f = E.Minus; x; _ } -> flatten (not sign) result x
            | term -> (sign,term)::result in
          let l=List.sort Stdlib.compare(flatten true [] left)
          and r=List.sort Stdlib.compare(List.map(fun(s,t)->not s,t)(flatten true [] right))in
          l=r
    in
    let factor_relation left right =
      if E.is_equal left right then Some false
      else if is_negated_factor left right then Some true else None
    in
    let product = function
      | E.Binary { f = E.Mul; x; y; _ } -> Some (x, y)
      | _ -> None
    in
    let sum_with replacement removed =
      let values = ref [ replacement ] in
      Array.iteri (fun index (sign, term) ->
          if not (List.mem index removed) then values := signed sign term :: !values) terms;
      match List.rev !values with
      | head :: tail -> List.fold_left (E.binary E.Plus) head tail
      | [] -> assert false
    in
    let candidates = ref [] in
    let offer replacement removed =
      let candidate = sum_with replacement removed in
      if cost candidate < cost expression then candidates := candidate :: !candidates
    in
    for i = 0 to Array.length terms - 1 do
      match product (snd terms.(i)) with
      | None -> ()
      | Some (left, right) ->
          let product_sign = fst terms.(i) in
          List.iter (fun (factor, other) ->
              if cost factor >= 3 then
                for j = 0 to Array.length terms - 1 do
                  if i <> j then Option.iter (fun flipped ->
                    let term_sign = if flipped then not (fst terms.(j)) else fst terms.(j) in
                    let same_sign = product_sign = term_sign in
                    let inside = E.binary (if same_sign then E.Plus else E.Minus)
                        other (constant (E.sizeof expression) Z.one) in
                    offer (signed product_sign (E.binary E.Mul factor inside)) [ i; j ])
                    (factor_relation factor (snd terms.(j)))
                done)
            [ left, right; right, left ];
          (match left with
          | E.Binary { f = operation; x = first; y = second; _ }
            when operation = E.Plus || operation = E.Minus ->
              for j = 0 to Array.length terms - 1 do
                for k = j + 1 to Array.length terms - 1 do
                  if i <> j && i <> k then
                    let needed_second = if operation = E.Plus then product_sign
                      else not product_sign in
                    if fst terms.(j) = product_sign && fst terms.(k) = needed_second
                       && E.is_equal (snd terms.(j)) first
                       && E.is_equal (snd terms.(k)) second then
                      offer (signed product_sign
                               (E.binary E.Mul left
                                  (E.binary E.Plus right
                                     (constant (E.sizeof expression) Z.one))))
                        [ i; j; k ]
                done
              done
          | _ -> ());
          for j = i + 1 to Array.length terms - 1 do
            match product (snd terms.(j)) with
            | Some (a, b) ->
                let pairs = [ left, right, a, b; left, right, b, a;
                              right, left, a, b; right, left, b, a ] in
                List.iter (fun (factor, l, same_factor, r) ->
                    if cost factor >= 3 then Option.iter (fun flipped ->
                      let other_sign = if flipped then not (fst terms.(j)) else fst terms.(j) in
                      let inside = E.binary
                          (if fst terms.(i) = other_sign then E.Plus else E.Minus)
                          l r in
                      offer (signed (fst terms.(i)) (E.binary E.Mul factor inside))
                        [ i; j ]) (factor_relation factor same_factor)) pairs
            | None -> ()
          done
    done;
    !candidates
    |> List.sort (fun left right -> Int.compare (cost left) (cost right))
    |> List.find_opt (fun _ -> true)

let complement_unit_factor_candidate cost expression =
  let product = function
    | E.Binary { f = E.Mul; x; y; _ } -> [x,y; y,x] | _ -> [] in
  let parse_sum = function
    | E.Binary { f = E.Plus; x; y; _ } -> [x,y; y,x]
    | _ -> [] in
  match expression with
  | E.Unary { f = E.Minus; x = sum; _ } ->
      parse_sum sum |> List.filter_map (fun (prod, unit) ->
        product prod |> List.find_map (fun (a,b) ->
          if E.is_equal b unit then
            let positive = E.binary E.Plus a (constant (E.sizeof expression) Z.one) in
            let negative = E.unary E.Minus positive in
            let candidate = E.binary E.Mul (E.unary E.Not a) b in
            if cost candidate < cost expression then
              Some (candidate, [ E.unary E.Not a, negative ],
                    [ expression, E.binary E.Mul negative b ])
            else None
          else None)) |> List.find_opt (fun _ -> true)
  | _ -> None

let ring_unit_multiterm_candidate cost expression =
  let rec flatten sign node result = match node with
    | E.Binary { f = E.Plus; x; y; _ } -> flatten sign y (flatten sign x result)
    | E.Binary { f = E.Minus; x; y; _ } -> flatten (not sign) y (flatten sign x result)
    | E.Unary { f = E.Minus; x; _ } -> flatten (not sign) x result
    | term -> (sign, term) :: result
  in
  let terms = flatten true expression [] |> List.rev |> Array.of_list in
  let products = function E.Binary { f = E.Mul; x; y; _ } -> [x,y; y,x] | _ -> [] in
  let one_plus = function
    | E.Binary { f = E.Plus; x; y; _ } when is_number Z.one x -> Some y
    | E.Binary { f = E.Plus; x; y; _ } when is_number Z.one y -> Some x
    | _ -> None in
  let answer = ref None in
  Array.iteri (fun i (sign_kb, kb) -> products kb |> List.iter (fun (k,b) ->
    Array.iteri (fun j (sign_oa, oa) -> if i<>j then
      products oa |> List.iter (fun (one_k,a) -> match one_plus one_k with
        | Some same_k when E.is_equal same_k k ->
            let used = Array.make (Array.length terms) false in used.(i)<-true;used.(j)<-true;
            let pieces = flatten sign_kb b [] in
            let ok = List.for_all (fun (wanted_sign,wanted) ->
              let found=ref None in
              Array.iteri(fun n (s,t)->if not used.(n)&&s=wanted_sign&&E.is_equal t wanted&&Option.is_none !found then found:=Some n)terms;
              Option.fold~none:false~some:(fun n->used.(n)<-true;true)!found) pieces in
            if ok then (
              let body=E.binary (if sign_kb = sign_oa then E.Plus else E.Minus) a b in
              let factored=E.binary E.Mul one_k body in
              let values=ref[if sign_oa then factored else E.unary E.Minus factored] in
              Array.iteri(fun n(s,t)->if not used.(n)then values:=(if s then t else E.unary E.Minus t)::!values)terms;
              let candidate=match List.rev !values with h::t->List.fold_left(E.binary E.Plus)h t|[]->assert false in
              if cost candidate<cost expression then answer:=Some candidate)
        | _ -> ()))terms))terms;
  !answer

let cofactor_polynomial_factor_candidate cost expression =
  if cost expression < 12 || cost expression > 1024
     || Greysynth_utils.Utils.dag_size_bounded ~limit:2048 expression > 2048
  then None
  else
    let width = E.sizeof expression and modulus = Z.shift_left Z.one (E.sizeof expression) in
    let norm value = let value = Z.erem value modulus in
      if Z.sign value < 0 then Z.add value modulus else value in
    let memo = Nodes.create 128 and not_bridges = ref [] in
    let rec bridge node = match Nodes.find_opt memo node with
      | Some value -> value
      | None ->
          let value = match node with
            | E.Unary { f = E.Not; x; _ } as original ->
                let replacement = E.binary E.Minus
                    (constant width (Z.neg Z.one)) x in
                not_bridges := (original, replacement) :: !not_bridges;
                E.binary E.Minus (constant width (Z.neg Z.one)) (bridge x)
            | E.Unary { f = E.Minus; x; _ } -> E.unary E.Minus (bridge x)
            | E.Binary { f = ((E.Plus | E.Minus | E.Mul) as op); x; y; _ } ->
                E.binary op (bridge x) (bridge y)
            | value -> value
          in Nodes.add memo node value; value
    in
    let bridged = bridge expression in
    let operations = ref 0 and atoms = Nodes.create 16 in
    let add_term monomial coefficient polynomial =
      incr operations; if !operations > 32_000 || List.length monomial > 3 then
        raise Ring_candidate_too_complex;
      List.iter (fun atom -> Nodes.replace atoms atom ()) monomial;
      if Nodes.length atoms > 12 then raise Ring_candidate_too_complex;
      let old = Option.value (RingPolynomial.find_opt monomial polynomial) ~default:Z.zero in
      let value = norm (Z.add old coefficient) in
      let result = if Z.equal value Z.zero then RingPolynomial.remove monomial polynomial
        else RingPolynomial.add monomial value polynomial in
      if RingPolynomial.cardinal result > 256 then raise Ring_candidate_too_complex;
      result
    in
    let add left right = RingPolynomial.fold add_term left right in
    let neg value = RingPolynomial.fold
        (fun monomial coefficient result -> add_term monomial (Z.neg coefficient) result)
        value RingPolynomial.empty in
    let mul left right = RingPolynomial.fold (fun lm lc result ->
        RingPolynomial.fold (fun rm rc result ->
            add_term (List.sort E.compare (lm @ rm)) (Z.mul lc rc) result)
          right result) left RingPolynomial.empty in
    let parse_memo = Nodes.create 128 in
    let rec parse node = match Nodes.find_opt parse_memo node with
      | Some value -> value
      | None ->
          let value = match node with
            | E.Cst value -> add_term [] (Bitvector.value_of value) RingPolynomial.empty
            | E.Unary { f = E.Minus; x; _ } -> neg (parse x)
            | E.Binary { f = E.Plus; x; y; _ } -> add (parse x) (parse y)
            | E.Binary { f = E.Minus; x; y; _ } -> add (parse x) (neg (parse y))
            | E.Binary { f = E.Mul; x; y; _ } -> mul (parse x) (parse y)
            | atom -> add_term [ atom ] Z.one RingPolynomial.empty
          in Nodes.add parse_memo node value; value
    in
    let remove_once atom monomial =
      let rec loop before = function
        | head :: tail when E.is_equal head atom -> Some (List.rev_append before tail)
        | head :: tail -> loop (head :: before) tail | [] -> None
      in loop [] monomial
    in
    let divide_monomial divisor monomial =
      List.fold_left (fun result atom -> Option.bind result (remove_once atom))
        (Some monomial) divisor
    in
    let polynomial_expression polynomial =
      let terms = ref [] in
      RingPolynomial.iter (fun monomial coefficient ->
          let body = match monomial with
            | [] -> constant width coefficient
            | head :: tail ->
                let product = List.fold_left (E.binary E.Mul) head tail in
                if Z.equal coefficient Z.one then product
                else E.binary E.Mul (constant width coefficient) product
          in terms := body :: !terms) polynomial;
      match !terms with [] -> zeros width
      | head :: tail -> List.fold_left (E.binary E.Plus) head tail
    in
    let simplify_linear raw edges =
      match linear_candidates ~max_atoms:6 cost raw
            |> List.filter (fun candidate -> cost candidate < cost raw)
            |> List.sort (fun a b -> Int.compare (cost a) (cost b)) with
      | candidate :: _ -> edges := (raw, candidate) :: !edges; candidate
      | [] -> raw
    in
    try
      let polynomial = parse bridged in
      let atom_list = Nodes.to_seq_keys atoms |> List.of_seq |> List.sort E.compare in
      let answers = ref [] in
      List.iter (fun pivot_atom ->
        let valid = ref true and g = ref RingPolynomial.empty and h = ref RingPolynomial.empty in
        RingPolynomial.iter (fun monomial coefficient ->
          let count = List.fold_left (fun n atom -> if E.is_equal atom pivot_atom then n+1 else n) 0 monomial in
          if count > 1 then valid := false
          else if count = 1 then
            match remove_once pivot_atom monomial with
            | Some rest -> g := add_term rest coefficient !g | None -> ()
          else h := add_term monomial coefficient !h) polynomial;
        if !valid && RingPolynomial.cardinal !g >= 2 then (
          let pivots = RingPolynomial.bindings !g
            |> List.filter (fun (_, coefficient) -> Z.testbit coefficient 0)
            |> List.sort (fun (a,_) (b,_) -> Int.compare (List.length b) (List.length a)) in
          match pivots with
          | (pivot_monomial, pivot_coefficient) :: _ ->
              let inverse = Z.invert pivot_coefficient modulus in
              if not (Z.equal inverse Z.zero) then (
                let remainder = ref !h and quotient = ref RingPolynomial.empty and steps = ref 0 in
                let continue = ref true in
                while !continue && !steps < 32 do
                  incr steps; continue := false;
                  let divisible = RingPolynomial.bindings !remainder
                    |> List.find_opt (fun (monomial, _) -> Option.is_some (divide_monomial pivot_monomial monomial)) in
                  Option.iter (fun (monomial, coefficient) ->
                    match divide_monomial pivot_monomial monomial with
                    | Some qmonomial ->
                        continue := true;
                        let qcoefficient = norm (Z.mul coefficient inverse) in
                        quotient := add_term qmonomial qcoefficient !quotient;
                        let multiple = RingPolynomial.fold (fun gm gc result ->
                            add_term (List.sort E.compare (qmonomial @ gm))
                              (Z.neg (Z.mul qcoefficient gc)) result) !g RingPolynomial.empty in
                        remainder := add !remainder multiple
                    | None -> ()) divisible
                done;
                let g_raw = polynomial_expression !g
                and q_raw = E.binary E.Plus pivot_atom (polynomial_expression !quotient)
                and r_raw = polynomial_expression !remainder in
                let linear_edges = ref (List.rev !not_bridges) in
                let g_simp = simplify_linear g_raw linear_edges
                and q_simp = simplify_linear q_raw linear_edges
                and r_simp = simplify_linear r_raw linear_edges in
                let raw_factored = E.binary E.Plus (E.binary E.Mul g_raw q_raw) r_raw in
                let candidate = if E.is_equal r_simp (zeros width) then E.binary E.Mul g_simp q_simp
                  else E.binary E.Plus (E.binary E.Mul g_simp q_simp) r_simp in
                let rec polish node =
                  let rebuilt = match node with
                    | E.Unary { f; x; _ } -> E.unary f (polish x)
                    | E.Binary { f; x; y; _ } -> E.binary f (polish x) (polish y)
                    | value -> value
                  in
                  match rebuilt with
                  | E.Binary { f = E.Mul; x = E.Unary { f = E.Not; x = a; _ };
                               y = E.Binary { f = E.Plus; x; y; _ }; _ }
                  | E.Binary { f = E.Mul; x = E.Binary { f = E.Plus; x; y; _ };
                               y = E.Unary { f = E.Not; x = a; _ }; _ } ->
                      let rec terms = function
                        | E.Binary { f = E.Plus; x; y; _ } -> terms x @ terms y
                        | value -> [ value ] in
                      let values = terms (E.binary E.Plus x y) in
                      let ones, rest = List.partition (is_number Z.one) values in
                      let complement = function
                        | E.Unary { f = E.Not; x; _ } -> Some x
                        | E.Binary { f = E.And; x; y; _ } ->
                            (match x, y with
                            | E.Unary { f = E.Not; x = p; _ }, q
                            | q, E.Unary { f = E.Not; x = p; _ } ->
                                Some (E.binary E.Or p (E.unary E.Not q))
                            | _ -> None)
                        | _ -> None in
                      (match ones, rest with
                      | [ _ ], [ first; second ] ->
                          (match complement first, complement second with
                          | Some c, None -> E.binary E.Mul
                              (E.binary E.Plus a (constant width Z.one))
                              (E.binary E.Minus c second)
                          | None, Some c -> E.binary E.Mul
                              (E.binary E.Plus a (constant width Z.one))
                              (E.binary E.Minus c first)
                          | _ -> rebuilt)
                      | _ -> rebuilt)
                  | _ -> rebuilt
                in
                let polished = polish candidate in
                if not (E.is_equal polished candidate) then
                  linear_edges := (candidate, polished) :: !linear_edges;
                if cost polished < cost expression then
                  answers := (polished, !linear_edges, [ bridged, raw_factored ]) :: !answers)
          | [] -> ())) atom_list;
      let result = !answers
        |> List.filter (fun (candidate, _, ring_edges) ->
               Rewrite.samples_agree expression candidate
               && List.for_all (fun (left, right) ->
                    match ring_polynomial_candidate cost (E.binary E.Minus left right) with
                    | Some value -> E.is_equal value (zeros width)
                    | None -> false) ring_edges)
        |> List.sort (fun (a,_,_) (b,_,_) -> Int.compare (cost a) (cost b))
        |> List.find_opt (fun _ -> true)
      in
      (match result with
      | Some _ -> result
      | None ->
          let fallback = Option.to_list (common_factor_pullout_candidate cost bridged)
            @ Option.to_list (ring_factor_unit_candidate cost bridged) in
          fallback
          |> List.filter (fun candidate -> cost candidate < cost expression
                                          && Rewrite.samples_agree expression candidate)
          |> List.sort (fun a b -> Int.compare (cost a) (cost b))
          |> function
             | candidate :: _ -> Some (candidate, List.rev !not_bridges,
                                       [ bridged, candidate ])
             | [] -> None)
    with Ring_candidate_too_complex -> None

let complement_product_candidate cost expression =
  let rec sum_terms = function
    | E.Binary { f = E.Plus; x; y; _ } -> sum_terms x @ sum_terms y
    | value -> [ value ]
  in
  let complement = function
    | E.Unary { f = E.Not; x; _ } -> Some x
    | E.Binary { f = E.And; x; y; _ } ->
        (match x, y with
        | E.Unary { f = E.Not; x = p; _ }, q
        | q, E.Unary { f = E.Not; x = p; _ } ->
            Some (E.binary E.Or p (E.unary E.Not q))
        | _ -> None)
    | _ -> None
  in
  let combine negated other = match negated with
    | E.Unary { f = E.Not; x = a; _ } ->
        let ones, rest = List.partition (is_number Z.one) (sum_terms other) in
        (match ones, rest with
        | [ _ ], [ first; second ] ->
            let build c b =
              let positive_left = E.binary E.Plus a (constant (E.sizeof expression) Z.one)
              and positive_right = E.binary E.Minus c b in
              let negative_left = E.unary E.Minus positive_left
              and negative_right = E.unary E.Minus positive_right in
              let candidate = E.binary E.Mul positive_left positive_right in
              if cost candidate < cost expression then
                Some (candidate,
                      [ negated, negative_left; other, negative_right ],
                      [ E.binary E.Mul negative_left negative_right, candidate ])
              else None
            in
            (match complement first, complement second with
            | Some c, None -> build c second
            | None, Some c -> build c first
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  match expression with
  | E.Binary { f = E.Mul; x; y; _ } ->
      (match combine x y with Some _ as result -> result | None -> combine y x)
  | _ -> None

let ring_rectangle_factor_candidate cost expression =
  let sign, body = match expression with
    | E.Unary { f = E.Minus; x; _ } -> false, x
    | value -> true, value
  in
  let rec flatten = function
    | E.Binary { f = E.Plus; x; y; _ } -> flatten x @ flatten y
    | term -> [ term ]
  in
  let terms = flatten body in
  let product_parts = function
    | E.Binary { f = E.Mul; x; y; _ } -> [ x, y; y, x ] | _ -> [] in
  let unit_plus = function
    | E.Binary { f = E.Plus; x; y; _ } when is_number Z.one x -> Some y
    | E.Binary { f = E.Plus; x; y; _ } when is_number Z.one y -> Some x
    | _ -> None in
  let plus_parts = function
    | E.Binary { f = E.Plus; x; y; _ } -> [ x, y; y, x ] | _ -> [] in
  let answers = ref [] in
  List.iter (fun unit_term ->
    List.iter (fun (one_x, a) -> Option.iter (fun x ->
      List.iter (fun cross -> List.iter (fun (y, same_x) ->
        if E.is_equal x same_x then
          List.iter (fun composite -> List.iter (fun (a_y, z) ->
            plus_parts a_y |> List.iter (fun (same_a, same_y) ->
              if E.is_equal a same_a && E.is_equal y same_y
                 && List.exists (E.is_equal y) terms then
                let factored = E.binary E.Mul (E.binary E.Plus a y)
                    (E.binary E.Plus (E.binary E.Plus
                       (constant (E.sizeof expression) Z.one) x) z) in
                let candidate = if sign then factored else E.unary E.Minus factored in
                if cost candidate < cost expression then answers := candidate :: !answers))
            (product_parts composite)) terms)
        (product_parts cross)) terms) (unit_plus one_x))
      (product_parts unit_term)) terms;
  !answers |> List.sort (fun a b -> Int.compare (cost a) (cost b))
  |> List.find_opt (fun _ -> true)

let bitwise_mux_factor_candidate cost expression =
  let and_pairs = function
    | E.Binary { f = E.And; x; y; _ } -> [ x, y; y, x ]
    | _ -> []
  in
  let op_pairs = function
    | E.Binary { f = (E.Xor | E.And | E.Or as op); x; y; _ } ->
        [ op, x, y; op, y, x ]
    | _ -> []
  in
  match expression with
  | E.Binary { f = (E.Or | E.Xor | E.Plus); x = left; y = right; _ } ->
      and_pairs left
      |> List.find_map (fun (s1, v1) ->
             and_pairs right
             |> List.find_map (fun (s2, v2) ->
                    let complements =
                      (match s1 with E.Unary { f = E.Not; x = a; _ } -> E.is_equal a s2 | _ -> false)
                      || (match s2 with E.Unary { f = E.Not; x = a; _ } -> E.is_equal a s1 | _ -> false)
                    in
                    if not complements then None
                    else
                      op_pairs v1
                      |> List.find_map (fun (op1, a1, p) ->
                             op_pairs v2
                             |> List.find_map (fun (op2, a2, q) ->
                                    if op1 = op2 && E.is_equal a1 a2 then
                                      let mux =
                                        E.binary E.Or
                                          (E.binary E.And s1 p)
                                          (E.binary E.And s2 q)
                                      in
                                      let candidate = E.binary op1 a1 mux in
                                      if cost candidate < cost expression then
                                        Some candidate
                                      else None
                                    else None))))
  | _ -> None

let ring_bilinear_factor_candidate cost expression =
  let c_expr = cost expression in
  if c_expr < 9 || c_expr > 96 then None
  else
    match expression with
    | E.Binary { f = (E.Plus | E.Minus); _ } | E.Unary { f = E.Minus; _ } ->
        let width = E.sizeof expression in
        let modulus = Z.shift_left Z.one width in
        let mask = Z.pred modulus in
        let normalize v = Z.logand v mask in
        let atoms = ref [] in
        let atom_index node =
          let rec find i = function
            | [] ->
                if i >= 2 then raise Too_complex;
                atoms := !atoms @ [ node ];
                i
            | head :: tail -> if E.is_equal head node then i else find (i + 1) tail
          in
          find 0 !atoms
        in
        let add4 (a0, a1, a2, a3) (b0, b1, b2, b3) =
          (normalize (Z.add a0 b0), normalize (Z.add a1 b1),
           normalize (Z.add a2 b2), normalize (Z.add a3 b3))
        in
        let sub4 (a0, a1, a2, a3) (b0, b1, b2, b3) =
          (normalize (Z.sub a0 b0), normalize (Z.sub a1 b1),
           normalize (Z.sub a2 b2), normalize (Z.sub a3 b3))
        in
        let neg4 (a0, a1, a2, a3) =
          (normalize (Z.neg a0), normalize (Z.neg a1),
           normalize (Z.neg a2), normalize (Z.neg a3))
        in
        let mul4 (a0, a1, a2, a3) (b0, b1, b2, b3) =
          let zero = Z.zero in
          (* Reject any quadratic/cubic terms a^2, b^2, a^2*b, a*b^2 *)
          if (not (Z.equal a1 zero) && (not (Z.equal b1 zero) || not (Z.equal b3 zero)))
             || (not (Z.equal a2 zero) && (not (Z.equal b2 zero) || not (Z.equal b3 zero)))
             || (not (Z.equal a3 zero) && (not (Z.equal b1 zero) || not (Z.equal b2 zero) || not (Z.equal b3 zero)))
          then raise Too_complex;
          let c00 = normalize (Z.mul a0 b0) in
          let c10 = normalize (Z.add (Z.mul a0 b1) (Z.mul a1 b0)) in
          let c01 = normalize (Z.add (Z.mul a0 b2) (Z.mul a2 b0)) in
          let c11 =
            normalize
              (Z.add (Z.add (Z.mul a0 b3) (Z.mul a3 b0))
                 (Z.add (Z.mul a1 b2) (Z.mul a2 b1)))
          in
          (c00, c10, c01, c11)
        in
        let steps = ref 0 in
        let rec parse node =
          incr steps;
          if !steps > 256 || E.sizeof node <> width then raise Too_complex;
          match node with
          | E.Cst v -> (normalize (Bitvector.value_of v), Z.zero, Z.zero, Z.zero)
          | E.Unary { f = E.Minus; x; _ } -> neg4 (parse x)
          | E.Binary { f = E.Plus; x; y; _ } -> add4 (parse x) (parse y)
          | E.Binary { f = E.Minus; x; y; _ } -> sub4 (parse x) (parse y)
          | E.Binary { f = E.Mul; x; y; _ } -> mul4 (parse x) (parse y)
          | other ->
              if atom_index other = 0 then (Z.zero, Z.one, Z.zero, Z.zero)
              else (Z.zero, Z.zero, Z.one, Z.zero)
        in
        (try
           let c00, c10, c01, c11 = parse expression in
           match !atoms with
           | [ a; b ]
             when not (Z.equal c11 Z.zero) && Z.testbit c11 0
                  && not (Z.equal c10 Z.zero) && not (Z.equal c01 Z.zero)
                  && Z.equal (normalize (Z.mul c00 c11)) (normalize (Z.mul c10 c01)) ->
               let inv = Z.invert c11 modulus in
               let p = normalize (Z.mul c01 inv) in
               let q = normalize (Z.mul c10 inv) in
               let scale coeff atom =
                 let coeff = normalize coeff in
                 if Z.equal coeff Z.one then atom
                 else if Z.equal coeff mask then E.unary E.Minus atom
                 else E.binary E.Mul (constant width coeff) atom
               in
               let affine coeff atom offset =
                 let offset = normalize offset in
                 let lhs = scale coeff atom in
                 if Z.equal offset Z.zero then lhs
                 else
                   let neg_off = normalize (Z.neg offset) in
                   if Z.lt neg_off offset then
                     E.binary E.Minus lhs (constant width neg_off)
                   else
                     E.binary E.Plus lhs (constant width offset)
               in
               let candidates =
                 if Z.equal c11 Z.one then
                   [ E.binary E.Mul (affine Z.one a p) (affine Z.one b q) ]
                 else if Z.equal c11 mask then
                   [ E.unary E.Minus (E.binary E.Mul (affine Z.one a p) (affine Z.one b q)) ]
                 else
                   [
                     E.binary E.Mul (affine c11 a c01) (affine Z.one b q);
                     E.binary E.Mul (affine Z.one a p) (affine c11 b c10);
                   ]
               in
               candidates
               |> List.filter (fun cand -> cost cand < c_expr)
               |> List.sort (fun l r -> Int.compare (cost l) (cost r))
               |> List.find_opt (fun _ -> true)
           | _ -> None
         with Too_complex -> None)
    | _ -> None

let ring_bridged_bitwise_linear_candidate cost expression =
  let c_expr = cost expression in
  if c_expr < 5 || c_expr > 4096 then None
  else
    match expression with
    | E.Binary { f = (E.And | E.Or | E.Xor | E.Plus | E.Minus); _ }
    | E.Unary { f = E.Minus; _ } ->
        let width = E.sizeof expression in
        let is_ring_expr = function
          | E.Binary { f = (E.Plus | E.Minus | E.Mul); _ }
          | E.Unary { f = E.Minus; _ } -> true
          | _ -> false
        in
        let saw_bitwise = ref false in
        let has_ring_atom = ref false in
        let atoms = Nodes.create 16 in
        let const_atoms = Nodes.create 8 in
        let visited = ref 0 in
        let rec collect in_bitwise node =
          incr visited;
          if !visited > 128 || Nodes.length atoms > 12 then raise Too_complex;
          match node with
          | E.Binary { f = (E.And | E.Or | E.Xor); x; y; _ } ->
              saw_bitwise := true;
              collect true x;
              collect true y
          | E.Unary { f = E.Not; x; _ } ->
              saw_bitwise := true;
              collect true x
          | E.Binary { f = (E.Plus | E.Minus); x; y; _ } when not in_bitwise ->
              collect false x;
              collect false y
          | E.Unary { f = E.Minus; x; _ } when not in_bitwise ->
              collect false x
          | E.Binary { f = E.Mul; x; y; _ }
            when (not in_bitwise) && Option.is_some (constant_value x) ->
              collect false y
          | E.Binary { f = E.Mul; x; y; _ }
            when (not in_bitwise) && Option.is_some (constant_value y) ->
              collect false x
          | E.Cst _ when E.sizeof node = width ->
              if Nodes.length const_atoms < 8 then Nodes.replace const_atoms node ()
          | atom when E.sizeof atom = width ->
              if is_ring_expr atom && cost atom >= 3 then has_ring_atom := true;
              Nodes.replace atoms atom ()
          | _ -> ()
        in
        (try
           collect false expression;
           if (not !saw_bitwise) || (not !has_ring_atom) || Nodes.length atoms < 2 then None
           else
             let atom_list =
               Nodes.fold (fun a () acc -> a :: acc) atoms []
               |> List.sort (fun a b ->
                      let d = Int.compare (cost a) (cost b) in
                      if d <> 0 then d else E.compare a b)
             in
             let ev = !Config.evaluator in
             let reps = ref [] in
             let subst = Nodes.create 16 in
             let ring_eqs = ref [] in
             let linear_eqs = ref [] in
             let expand_ring_nots root =
               let memo = Nodes.create 16 in
               let rec go node =
                 match Nodes.find_opt memo node with
                 | Some cached -> cached
                 | None ->
                     let res =
                       match node with
                       | E.Unary { f = E.Not; x; _ } ->
                           let x' = go x in
                           let not_x' = E.unary E.Not x' in
                           let neg_m1 =
                             E.binary E.Minus (E.unary E.Minus x')
                               (constant (E.sizeof x') Z.one)
                           in
                           linear_eqs := (not_x', neg_m1) :: !linear_eqs;
                           neg_m1
                       | E.Unary { f = E.Minus; x; _ } ->
                           E.unary E.Minus (go x)
                       | E.Binary { f = (E.Plus | E.Minus | E.Mul) as f; x; y; _ } ->
                           E.binary f (go x) (go y)
                       | other -> other
                     in
                     Nodes.replace memo node res;
                     res
               in
               go root
             in
             List.iter
               (fun b ->
                 let vals_b = List.init 8 (fun sid -> ev.eval b sid) in
                 let not_vals_b = List.map Bitvector.lognot vals_b in
                 let b_is_ring = is_ring_expr b in
                 let matched =
                   List.find_map
                     (fun (a, vals_a, not_vals_a, a_is_ring) ->
                       if (not a_is_ring && not b_is_ring) || cost a + cost b > 1024 then None
                       else if List.for_all2 Bitvector.equal vals_b vals_a then
                         if E.is_equal a b then None else Some (`Eq a)
                       else if List.for_all2 Bitvector.equal vals_b not_vals_a then
                         if E.is_equal b (E.unary E.Not a) then None else Some (`Not a)
                       else None)
                     !reps
                 in
                 match matched with
                 | Some (`Eq a) ->
                     let a_ring = expand_ring_nots a in
                     let b_ring = expand_ring_nots b in
                     Nodes.replace subst b a;
                     if not (E.is_equal b_ring a_ring) then
                       ring_eqs := (b_ring, a_ring) :: !ring_eqs
                 | Some (`Not a) ->
                     let a_ring = expand_ring_nots a in
                     let b_ring = expand_ring_nots b in
                     let neg_m1_ring =
                       E.binary E.Minus (E.unary E.Minus a_ring) (constant width Z.one)
                     in
                     let neg_m1_a =
                       E.binary E.Minus (E.unary E.Minus a) (constant width Z.one)
                     in
                     let not_a = E.unary E.Not a in
                     Nodes.replace subst b not_a;
                     if not (E.is_equal b_ring neg_m1_ring) then
                       ring_eqs := (b_ring, neg_m1_ring) :: !ring_eqs;
                     linear_eqs := (neg_m1_a, not_a) :: !linear_eqs
                 | None ->
                     reps := !reps @ [ (b, vals_b, not_vals_b, b_is_ring) ])
               atom_list;
             if Nodes.length subst = 0 then None
             else
               let const_bridged = ref false in
               if Nodes.length const_atoms >= 2 then (
                 let const_list =
                   Nodes.fold (fun c () acc -> c :: acc) const_atoms []
                   |> List.sort E.compare
                 in
                 let const_reps = ref [] in
                 List.iter
                   (fun c_node ->
                     match constant_value c_node with
                     | None -> ()
                     | Some bv ->
                         let not_bv = Bitvector.lognot bv in
                         match
                           List.find_opt
                             (fun (_, rep_not_bv) -> Bitvector.equal bv rep_not_bv)
                             !const_reps
                         with
                         | Some (rep_node, _) ->
                             let neg_m1 =
                               E.binary E.Minus (E.unary E.Minus rep_node)
                                 (constant width Z.one)
                             in
                             let not_rep = E.unary E.Not rep_node in
                             Nodes.replace subst c_node not_rep;
                             ring_eqs := (c_node, neg_m1) :: !ring_eqs;
                             linear_eqs := (neg_m1, not_rep) :: !linear_eqs;
                             const_bridged := true
                         | None ->
                             const_reps := (c_node, not_bv) :: !const_reps)
                   const_list);
               let rec rewrite in_bitwise node =
                 match Nodes.find_opt subst node with
                 | Some rep -> rep
                 | None ->
                     (match node with
                     | E.Binary { f = (E.And | E.Or | E.Xor) as f; x; y; _ } ->
                         E.binary f (rewrite true x) (rewrite true y)
                     | E.Unary { f = E.Not; x; _ } ->
                         E.unary E.Not (rewrite true x)
                     | E.Binary { f = (E.Plus | E.Minus) as f; x; y; _ } when not in_bitwise ->
                         E.binary f (rewrite false x) (rewrite false y)
                     | E.Unary { f = E.Minus; x; _ } when not in_bitwise ->
                         E.unary E.Minus (rewrite false x)
                     | E.Binary { f = E.Mul; x; y; _ }
                       when (not in_bitwise) && Option.is_some (constant_value x) ->
                         E.binary E.Mul x (rewrite false y)
                     | E.Binary { f = E.Mul; x; y; _ }
                       when (not in_bitwise) && Option.is_some (constant_value y) ->
                         E.binary E.Mul (rewrite false x) y
                     | other -> other)
               in
               let bridged = rewrite false expression in
               if E.is_equal bridged expression then None
               else
                 let linear_props =
                   linear_candidates ~max_atoms:6 cost bridged
                   |> List.sort (fun l r -> Int.compare (cost l) (cost r))
                 in
                 match linear_props with
                 | lin :: _ ->
                     let r_eqs = !ring_eqs in
                     let l_eqs = (bridged, lin) :: !linear_eqs in
                     let final_cand, r_eqs, l_eqs =
                       if cost lin <= 2048 then
                         let prev_lin = !linear_eqs in
                         let lin_ring = expand_ring_nots lin in
                         let added_lin =
                           let rec take_diff acc cur =
                             if cur == prev_lin then acc
                             else
                               match cur with
                               | h :: t -> take_diff (h :: acc) t
                               | [] -> acc
                           in
                           take_diff [] !linear_eqs
                         in
                         linear_eqs := prev_lin;
                         match ring_polynomial_candidate cost lin_ring with
                         | Some simp when cost simp < cost lin ->
                             simp, (lin_ring, simp) :: r_eqs, added_lin @ l_eqs
                         | _ -> lin, r_eqs, l_eqs
                       else lin, r_eqs, l_eqs
                     in
                     if cost final_cand < c_expr then
                       Some (final_cand, List.rev r_eqs, List.rev l_eqs)
                     else None
                 | [] ->
                     if (not !const_bridged) && cost bridged < c_expr then
                       Some (bridged, List.rev !ring_eqs, List.rev !linear_eqs)
                     else None
         with Too_complex -> None)
    | _ -> None

let ring_complement_factor_candidate cost expression =
  let rec flatten sign node result = match node with
    | E.Binary { f = E.Plus; x; y; _ } -> flatten sign y (flatten sign x result)
    | E.Binary { f = E.Minus; x; y; _ } -> flatten (not sign) y (flatten sign x result)
    | E.Unary { f = E.Minus; x; _ } -> flatten (not sign) x result
    | term -> (sign, term) :: result
  in
  let terms = flatten true expression [] |> List.rev |> Array.of_list in
  let product_parts = function
    | E.Binary { f = E.Mul; x; y; _ } -> [ x, y; y, x ]
    | _ -> []
  in
  let answer = ref None in
  for i = 0 to Array.length terms - 1 do
    let sign_not, term = terms.(i) in
    if sign_not && Option.is_none !answer then
      List.iter (fun (factor, b) -> match factor with
        | E.Unary { f = E.Not; x = a; _ } ->
            for j = 0 to Array.length terms - 1 do
              let sign_product, product = terms.(j) in
              if i <> j && sign_product then
                List.iter (fun (same_a, c) ->
                  if E.is_equal same_a a then
                    for k = 0 to Array.length terms - 1 do
                      let sign_c, unit = terms.(k) in
                      if k <> i && k <> j && sign_c && E.is_equal unit c then (
                        let positive = E.binary E.Plus a
                            (constant (E.sizeof expression) Z.one) in
                        let candidate = E.binary E.Mul positive (E.binary E.Minus c b) in
                        if cost candidate < cost expression then (
                          let replacement = E.unary E.Minus positive in
                          let rec bridge node =
                            if E.is_equal node factor then replacement
                            else match node with
                              | E.Unary { f; x; _ } -> E.unary f (bridge x)
                              | E.Binary { f; x; y; _ } -> E.binary f (bridge x) (bridge y)
                              | value -> value
                          in
                          answer := Some (candidate, [ factor, replacement ],
                                          [ bridge expression, candidate ]))
                      )
                    done) (product_parts product)
            done
        | _ -> ()) (product_parts term)
  done;
  !answer

let mask_conjunction_candidate cost expression =
  match expression with
  | E.Binary { f = E.And; x; y; _ } ->
      let attempts = match x,y with
        | a, E.Binary { f = E.And; x=c; y=d; _ }
        | E.Binary { f = E.And; x=c; y=d; _ }, a -> [a,c,d;a,d,c]
        | _ -> [] in
      let special a c =
        let same_pair left right x y =
          (E.is_equal left x && E.is_equal right y)
          || (E.is_equal left y && E.is_equal right x) in
        match a,c with
        | E.Unary { f=E.Not; x=E.Binary { f=E.Minus;
            x=E.Binary { f=E.Or; x=p; y=r; _ };
            y=E.Binary { f=E.And; x=q; y=rr; _ }; _ }; _ },
          E.Binary { f=E.Minus;
            x=E.Binary { f=E.Or; x=pp; y=qq; _ };
            y=E.Binary { f=E.And; x=pp2; y=r2; _ }; _ }
          when E.is_equal r rr && same_pair p q pp qq
               && E.is_equal p pp2 && E.is_equal r r2 ->
            let left = E.binary E.Xor (E.binary E.Or p r) (E.binary E.And q r)
            and right = E.binary E.Xor (E.binary E.Or p q) (E.binary E.And p r) in
            let candidate = E.binary E.And q (E.unary E.Not p) in
            Some (candidate, [
              (match a with E.Unary { x; _ } -> x | _ -> a), left;
              c, right;
              E.binary E.And (E.unary E.Not left) right, candidate ])
        | _ -> None
      in
      attempts |> List.filter_map(fun(a,c,d)->
        let pair=E.binary E.And a c in
        let candidates = Option.to_list (special a c) @ Option.to_list (special c a)
          @ List.map (fun candidate -> candidate, [pair,candidate])
              (linear_candidates~max_atoms:5 cost pair
               @ linear_candidates~max_atoms:5~semantic_bitwise:true cost pair) in
        match candidates
          |>List.sort_uniq (fun (a,_) (b,_) -> E.compare a b)
          |>List.filter(fun (candidate,_)->cost candidate<cost pair)
          |>List.sort(fun (a,_) (b,_)->Int.compare(cost a)(cost b)) with
        | (reduced,edges)::_->let candidate=E.binary E.And reduced d in
          let associated=E.binary E.And pair d in
          if cost candidate<cost expression then
            Some(candidate,(expression,associated)::edges)else None
        |[]->None)
      |>List.sort(fun(a,_)(b,_)->Int.compare(cost a)(cost b))|>List.find_opt(fun _->true)
  | _ -> None

let bitwise_selector_candidate cost expression =
  let same = E.is_equal in
  let rec xor_leaves result = function
    | E.Binary { f = E.Xor; x; y; _ } when List.length result < 7 ->
        xor_leaves (xor_leaves result x) y
    | value -> value :: result
  in
  let remove value values =
    let rec loop before = function
      | head :: tail when same head value -> Some (List.rev_append before tail)
      | head :: tail -> loop (head :: before) tail | [] -> None
    in loop [] values
  in
  let xor_other value expression =
    let remaining = ref (xor_leaves [] expression) and ok = ref true in
    List.iter (fun leaf -> if !ok then match remove leaf !remaining with
      | Some rest -> remaining := rest | None -> ok := false) (xor_leaves [] value);
    if not !ok || !remaining = [] then None
    else match !remaining with
      | head :: tail -> Some (List.fold_left (E.binary E.Xor) head tail)
      | [] -> None
  in
  let select fallback = function
    | E.Binary { f = E.And; x; y; _ } ->
        let parts = match xor_other fallback y with
          | Some selected -> Some (x, selected)
          | None -> Option.map (fun selected -> y, selected) (xor_other fallback x)
        in
        (match parts with
        | Some (mask, selected) ->
            let basic = E.binary E.Or (E.binary E.And mask selected)
                (E.binary E.And (E.unary E.Not mask) fallback) in
            let associated = match fallback with
              | E.Binary { f = E.And; x; y; _ } ->
                  [ x, y; y, x ] |> List.map (fun (m1, payload) ->
                    let pair = E.binary E.And m1 (E.unary E.Not mask) in
                    let smaller = linear_candidates ~max_atoms:5 cost pair
                      |> List.filter (fun candidate -> cost candidate < cost pair)
                      |> List.sort (fun a b -> Int.compare (cost a) (cost b)) in
                    let reduced = match smaller with head :: _ -> head | [] -> pair in
                    E.binary E.Xor (E.binary E.And reduced payload)
                      (E.binary E.And mask selected))
              | _ -> []
            in
            basic :: associated
            |> List.filter (fun candidate -> cost candidate < cost expression)
            |> List.sort (fun a b -> Int.compare (cost a) (cost b))
            |> List.find_opt (fun _ -> true)
        | None -> None)
    | _ -> None
  in
  let masked = function
    | E.Binary { f = E.And; x; y; _ } -> [ x, y; y, x ]
    | _ -> []
  in
  let select4 key inner =
    match inner with
    | E.Binary { f = E.Xor; x; y; _ } ->
        let attempts = [ x, y; y, x ] in
        attempts |> List.concat_map (fun (negative_arm, positive_arm) ->
          masked negative_arm |> List.concat_map (fun (negative_mask, negative_value) ->
          masked positive_arm |> List.filter_map (fun (mask, b) ->
            match negative_mask with
            | E.Unary { f = E.Not; x = other_mask; _ } when same mask other_mask ->
                (match xor_other key negative_value with
                | Some a ->
                    let candidate = E.binary E.Or
                        (E.binary E.And negative_mask a)
                        (E.binary E.And mask (E.binary E.Xor key b)) in
                    if cost candidate < cost expression then Some candidate else None
                | None -> None)
            | _ -> None))) |> List.find_opt (fun _ -> true)
    | _ -> None
  in
  match expression with
  | E.Binary { f = E.Xor; x; y; _ } ->
      (match select x y with Some _ as result -> result
      | None -> (match select y x with Some _ as result -> result
          | None -> (match select4 x y with Some _ as result -> result | None -> select4 y x)))
  | _ -> None

let mask_bucket_linear_sum_candidate cost expression =
  let root_ok = match expression with
    | E.Binary { f = (E.Plus | E.Minus); _ } -> true | _ -> false in
  if not root_ok || cost expression < 24 || cost expression > 16_384
     || Greysynth_utils.Utils.dag_size_bounded ~limit:2048 expression > 2048
  then None
  else
    let rec flatten sign node result =
      if List.length result > 128 then result else
      match node with
      | E.Binary { f = E.Plus; x; y; _ } -> flatten sign y (flatten sign x result)
      | E.Binary { f = E.Minus; x; y; _ } ->
          flatten (not sign) y (flatten sign x result)
      | E.Unary { f = E.Minus; x; _ } -> flatten (not sign) x result
      | term -> (if sign then term else E.unary E.Minus term) :: result
    in
    let terms = List.rev (flatten true expression []) in
    if List.length terms < 4 || List.length terms > 128 then None else
    let term_mask term =
      let masks = ref [] and seen = Nodes.create 32 in
      let rec walk under node =
        if List.length !masks <= 2 && not (Nodes.mem seen node) then (
          Nodes.add seen node ();
          match node with
          | E.Cst value when under
            && not (Bitvector.is_zeros value || Bitvector.is_fill value) ->
              let value = Bitvector.value_of value in
              if not (List.mem value !masks) then masks := value :: !masks
          | E.Unary { f = E.Not; x; _ } -> walk under x
          | E.Binary { f = (E.And | E.Or | E.Xor); x; y; _ } -> walk true x; walk true y
          | E.Unary { x; _ } -> walk false x
          | E.Binary { x; y; _ } -> walk false x; walk false y
          | _ -> ())
      in walk false term;
      match !masks with [ value ] -> Some value | _ -> None
    in
    let buckets = ref [] and rest = ref [] in
    List.iter (fun term -> match term_mask term with
      | None -> rest := term :: !rest
      | Some mask ->
          let rec add prefix = function
            | [] -> buckets := List.rev_append prefix [ mask, [ term ] ]
            | (old, values) :: tail when Z.equal old mask ->
                buckets := List.rev_append prefix ((old, term :: values) :: tail)
            | item :: tail -> add (item :: prefix) tail
          in add [] !buckets) terms;
    let width = E.sizeof expression in
    let sum = function [] -> zeros width | [ value ] -> value
      | values -> build_balanced E.Plus values in
    let useful, singletons = List.partition (fun (_, values) -> List.length values >= 2) !buckets in
    let rest = List.concat_map snd singletons @ !rest in
    if useful = [] then None else
    let improved = ref false and rings = ref [] and linears = ref [] in
    let pairs = List.map (fun (_, values) ->
      Config.check_timeout ();
      let original = sum values in
      let proposals =
        if cost original <= 512 then
          linear_candidates_with_rings ~max_atoms:6 cost original
        else
          linear_candidates ~max_atoms:6 cost original
          |> List.map (fun candidate -> candidate, [], original)
      in
      let proposals = proposals
        |> List.filter (fun (candidate, _, _) -> cost candidate < cost original
             && Rewrite.samples_agree original candidate)
        |> List.sort (fun (a,_,_) (b,_,_) -> Int.compare (cost a) (cost b)) in
      match proposals with
      | (candidate, edges, rewritten) :: _ ->
          improved := true; rings := edges @ !rings;
          linears := (rewritten, candidate) :: !linears;
          original, candidate
      | [] -> original, original) useful in
    if not !improved then None else
    let rest_sum = if rest = [] then [] else [ sum rest ] in
    let partitioned = sum (List.map fst pairs @ rest_sum)
    and candidate = sum (List.map snd pairs @ rest_sum) in
    if cost candidate >= cost expression then None
    else Some (candidate, (expression, partitioned) :: !rings, !linears)

let rec product_partition_candidate expression =
  let same = E.is_equal in
  let commutative_operator = function
    | E.Plus | E.Mul | E.And | E.Or | E.Xor -> true
    | _ -> false
  in
  let rec canonical = function
    | E.Unary { f; x; _ } -> E.unary f (canonical x)
    | E.Binary { f; x; y; _ } ->
        let x = canonical x and y = canonical y in
        if commutative_operator f && E.compare x y > 0 then E.binary f y x
        else E.binary f x y
    | E.Ite { c; t; e; _ } -> E.ite (canonical c) (canonical t) (canonical e)
    | expression -> expression
  in
  let canonical_expression = canonical expression in
  let commutative op left right = function
    | E.Binary { f; x; y; _ } when f = op ->
        (same x left && same y right) || (same x right && same y left)
    | _ -> false
  in
  let product left right = commutative E.Mul left right in
  let union left right = commutative E.Or left right in
  let cbin op left right =
    if commutative_operator op && E.compare left right > 0 then E.binary op right left
    else E.binary op left right
  in
  let try_order source first second =
    match first with
    | E.Binary { f = E.Mul; x = factor; y = other; _ } ->
        let try_factors m1 union_term =
          match m1 with
          | E.Binary { f = E.And; x; y; _ } when union x y union_term ->
              let m2 = cbin E.And x (E.unary E.Not y) in
              let m3 = cbin E.And (E.unary E.Not x) y in
              if not (product m2 m3 second) then None
              else
                let add = E.binary E.Plus and mul = E.binary E.Mul in
                let ordered_source = add first second in
                let ordered_first = mul m1 union_term in
                let ordered_second = mul m2 m3 in
                let candidate = mul x y in
                let x_parts = add m1 m2 and y_parts = add m1 m3 in
                let all_parts = add (add m1 m2) m3 in
                let left0 = mul m1 all_parts in
                let left1 = add (mul m1 (add m1 m2)) (mul m1 m3) in
                let left2 = add (add (mul m1 m1) (mul m1 m2)) (mul m1 m3) in
                let expanded_left = add left2 (mul m2 m3) in
                let right0 = mul x_parts y_parts in
                let right1 = add (mul x_parts m1) (mul x_parts m3) in
                let expanded_right =
                  add (add (mul m1 m1) (mul m1 m2))
                    (add (mul m1 m3) (mul m2 m3))
                in
                Some
                  (candidate,
                   [ expression, canonical_expression;
                     source, ordered_source;
                     first, ordered_first;
                     second, ordered_second;
                     x, x_parts; y, y_parts; union_term, all_parts;
                     left0, left1; mul m1 (add m1 m2), add (mul m1 m1) (mul m1 m2);
                     right0, right1; mul x_parts m1, add (mul m1 m1) (mul m2 m1);
                     mul x_parts m3, add (mul m1 m3) (mul m2 m3);
                     mul m2 m1, mul m1 m2;
                     expanded_left, expanded_right ])
          | _ -> None
        in
        (match try_factors factor other with
        | Some result -> Some result
        | None -> try_factors other factor)
    | _ -> None
  in
  let scaled = function
    | E.Binary { f = E.Mul; x = E.Cst coefficient; y; _ }
    | E.Binary { f = E.Mul; x = y; y = E.Cst coefficient; _ } ->
        Some (coefficient, y)
    | _ -> None
  in
  match canonical_expression with
  | E.Binary { f = E.Plus; x; y; _ } ->
      (match try_order canonical_expression x y with
      | Some result -> Some result
      | None ->
          (match try_order canonical_expression y x with
          | Some result -> Some result
          | None ->
              match scaled x, scaled y with
              | Some (left_coefficient, left), Some (right_coefficient, right)
                when Bitvector.equal left_coefficient right_coefficient ->
                  let inner = E.binary E.Plus left right in
                  Option.map
                    (fun (candidate, equalities) ->
                      let factor = E.constant left_coefficient in
                      let factored = E.binary E.Mul factor inner in
                      let result = E.binary E.Mul factor candidate in
                      (result,
                       (expression, canonical_expression)
                       :: (canonical_expression, factored) :: equalities))
                    (product_partition_candidate inner)
              | _ -> None))
  | _ -> None

let complement_linear_candidate cost expression =
  let equalities = ref [] in
  let rec rewrite expression =
    let rebuilt =
      match expression with
      | E.Unary { f; x; _ } -> E.unary f (rewrite x)
      | E.Binary { f; x; y; _ } -> E.binary f (rewrite x) (rewrite y)
      | E.Ite { c; t; e; _ } -> E.ite (rewrite c) (rewrite t) (rewrite e)
      | expression -> expression
    in
    let complement =
      match rebuilt with
      | E.Unary { f = E.Not;
                  x = E.Binary { f = E.Minus; x = base; y = one; _ }; _ }
        when is_number Z.one one -> Some (E.unary E.Minus base)
      | E.Unary { f = E.Not; x = E.Unary { f = E.Minus; x = base; _ }; _ } ->
          Some (E.binary E.Minus base (integer (E.sizeof base) 1))
      | E.Binary { f = E.Plus; x = E.Unary { f = E.Not; x = base; _ }; y = one; _ }
        when is_number Z.one one -> Some (E.unary E.Minus base)
      | E.Binary { f = E.Plus; x = one; y = E.Unary { f = E.Not; x = base; _ }; _ }
        when is_number Z.one one -> Some (E.unary E.Minus base)
      | E.Binary { f = E.Minus; x = E.Unary { f = E.Minus; x = base; _ };
                   y = one; _ }
        when is_number Z.one one -> Some (E.unary E.Not base)
      | _ -> None
    in
    match complement with
    | Some candidate -> equalities := (rebuilt, candidate) :: !equalities; candidate
    | None ->
        (match product_partition_candidate rebuilt with
        | Some (candidate, edges) when cost candidate < cost rebuilt ->
            equalities := edges @ !equalities;
            candidate
        | _ -> rebuilt)
  in
  let transformed = rewrite expression in
  match
    linear_candidates cost transformed
    |> List.sort (fun left right -> Int.compare (cost left) (cost right))
  with
  | candidate :: _ when cost candidate < cost expression ->
      let proof_equalities, ring_equalities =
        Option.value (minterm_ring_proof transformed candidate)
          ~default:([ transformed, candidate ], [])
      in
      Some (candidate, List.rev_append !equalities proof_equalities, ring_equalities)
  | _ -> None

let bitsliced_candidate cost expression =
  let width = E.sizeof expression in
  let variables = Sample_evaluator.variables_of_expr expression in
  let rec has_nontrivial_mask = function
    | E.Binary { f = (E.And | E.Or | E.Xor); x; y; _ } ->
        let here =
          match constant_value x, constant_value y with
          | Some value, _ | _, Some value ->
              not (Bitvector.is_zeros value || Bitvector.is_fill value)
          | _ -> false
        in
        here || has_nontrivial_mask x || has_nontrivial_mask y
    | E.Unary { x; _ } -> has_nontrivial_mask x
    | E.Binary { x; y; _ } -> has_nontrivial_mask x || has_nontrivial_mask y
    | E.Ite { c; t; e; _ } ->
        has_nontrivial_mask c || has_nontrivial_mask t || has_nontrivial_mask e
    | _ -> false
  in
  match variables with
  | [ name, variable_width ]
    when variable_width = width && width <= 128 && has_nontrivial_mask expression ->
      let variable = E.var name width name in
      let evaluate value =
        let bindings = Hashtbl.create 1 in
        Hashtbl.add bindings variable (Bitvector.create value width);
        Sample_evaluator.eval_with_bindings bindings expression
      in
      (try
         let modulus = Z.shift_left Z.one width in
         let normalize value =
           let value = Z.erem value modulus in
           if Z.sign value < 0 then Z.add value modulus else value
         in
         let eval_candidate candidate value =
           let bindings = Hashtbl.create 1 in
           Hashtbl.add bindings variable (Bitvector.create value width);
           Sample_evaluator.eval_with_bindings bindings candidate
         in
         let test_inputs =
           Z.zero :: Z.pred modulus
           :: List.init width (fun bit -> Z.shift_left Z.one bit)
         in
         let agrees candidate =
           List.for_all
             (fun input -> Bitvector.equal (evaluate input) (eval_candidate candidate input))
             test_inputs
         in
         let base = evaluate Z.zero in
         let mask = ref Z.zero and valid = ref true in
         for bit = 0 to width - 1 do
           let input = Z.shift_left Z.one bit in
           let difference =
             Bitvector.logxor (evaluate input) base |> Bitvector.value_of
           in
           if Z.equal difference Z.zero then ()
           else if Z.equal difference input then mask := Z.logor !mask input
           else valid := false
         done;
         let candidates = ref [] in
         if !valid then (
           let masked =
             let full = Z.pred modulus in
             if Z.equal !mask full then variable
             else E.binary E.And variable (constant width !mask)
           in
           let candidate =
             if Bitvector.is_zeros base then masked
             else E.binary E.Xor masked (E.constant base)
           in
           candidates := candidate :: !candidates);
         let bitwise_constants = ref [] in
         let rec collect = function
           | E.Binary { f = (E.And | E.Or | E.Xor); x; y; _ } ->
               (match constant_value x, constant_value y with
               | Some value, _ -> bitwise_constants := value :: !bitwise_constants
               | _, Some value -> bitwise_constants := value :: !bitwise_constants
               | _ -> ());
               collect x; collect y
           | E.Unary { x; _ } -> collect x
           | E.Binary { x; y; _ } -> collect x; collect y
           | E.Ite { c; t; e; _ } -> collect c; collect t; collect e
           | _ -> ()
         in
         collect expression;
         List.sort_uniq Bitvector.compare !bitwise_constants
         |> List.iter (fun xor_constant ->
                let constant_value = Bitvector.value_of xor_constant in
                let toggled = Z.logxor constant_value Z.one |> normalize in
                let delta = normalize (Z.sub toggled constant_value) in
                if Z.testbit delta 0 then (
                  let output_delta =
                    normalize
                      (Z.sub (Bitvector.value_of (evaluate Z.one))
                         (Bitvector.value_of base))
                  in
                  let coefficient = normalize (Z.mul output_delta (Z.invert delta modulus)) in
                  let offset =
                    normalize
                      (Z.sub (Bitvector.value_of base)
                         (Z.mul coefficient constant_value))
                  in
                  let xor = E.binary E.Xor variable (E.constant xor_constant) in
                  let scaled =
                    if Z.equal coefficient Z.one then xor
                    else E.binary E.Mul (constant width coefficient) xor
                  in
                  let candidate =
                    if Z.equal offset Z.zero then scaled
                    else E.binary E.Plus scaled (constant width offset)
                  in
                  candidates := candidate :: !candidates));
         !candidates
         |> List.filter (fun candidate -> cost candidate < cost expression && agrees candidate)
         |> List.sort (fun left right -> Int.compare (cost left) (cost right))
         |> function head :: _ -> Some head | [] -> None
       with _ -> None)
  | _ -> None

let first_some left right = match left with Some _ -> left | None -> right

let bitsliced_ring_proof original candidate =
  let width = E.sizeof original in
  let masked_variable = function
    | E.Binary { f = E.And; x = (E.Var _ as variable); y = E.Cst mask; _ }
    | E.Binary { f = E.And; x = E.Cst mask; y = (E.Var _ as variable); _ } ->
        Some (variable, Bitvector.value_of mask)
    | _ -> None
  in
  let candidate_parts =
    match candidate with
    | E.Binary { f = E.Xor; x = masked; y = E.Cst constant; _ }
    | E.Binary { f = E.Xor; x = E.Cst constant; y = masked; _ } ->
        Option.map
          (fun (variable, mask) -> variable, mask, Bitvector.value_of constant)
          (masked_variable masked)
    | _ -> None
  in
  Option.bind candidate_parts (fun (variable, candidate_mask, xor_constant) ->
      let masks = ref [ candidate_mask; xor_constant ] in
      let valid = ref true in
      let rec collect = function
        | expression ->
            (match masked_variable expression with
            | Some (other, mask) when E.is_equal variable other -> masks := mask :: !masks
            | Some _ -> valid := false
            | None ->
                match expression with
                | E.Unary { x; _ } -> collect x
                | E.Binary { x; y; _ } -> collect x; collect y
                | E.Ite { c; t; e; _ } -> collect c; collect t; collect e
                | (E.Var _ as other) when not (E.is_equal variable other) -> valid := false
                | _ -> ())
      in
      collect original;
      if not !valid then None
      else
        let signatures = Hashtbl.create width in
        for bit = 0 to width - 1 do
          let signature =
            List.map (fun mask -> Z.testbit mask bit) !masks
            |> List.map string_of_bool |> String.concat ""
          in
          let block = Option.value (Hashtbl.find_opt signatures signature) ~default:Z.zero in
          Hashtbl.replace signatures signature
            (Z.logor block (Z.shift_left Z.one bit))
        done;
        let blocks = Hashtbl.fold (fun _ block result -> block :: result) signatures [] in
        let masked block = E.binary E.And variable (constant width block) in
        let sum = function
          | [] -> zeros width
          | head :: tail -> List.fold_left (E.binary E.Plus) head tail
        in
        let blocks_for mask =
          List.filter (fun block -> not (Z.equal Z.zero (Z.logand block mask))) blocks
        in
        let edges = ref [] and seen = Nodes.create 32 in
        let rec expand = function
          | expression ->
              (match masked_variable expression with
              | Some (other, mask) when E.is_equal variable other ->
                  let expanded = blocks_for mask |> List.map masked |> sum in
                  if not (E.is_equal expression expanded) && not (Nodes.mem seen expression) then (
                    Nodes.add seen expression ();
                    edges := (expression, expanded) :: !edges);
                  expanded
              | _ ->
                  match expression with
                  | E.Unary { f; x; _ } -> E.unary f (expand x)
                  | E.Binary { f; x; y; _ } -> E.binary f (expand x) (expand y)
                  | E.Ite { c; t; e; _ } -> E.ite (expand c) (expand t) (expand e)
                  | expression -> expression)
        in
        let expanded_original = expand original in
        let positive, negative =
          blocks_for candidate_mask
          |> List.partition (fun block -> Z.equal Z.zero (Z.logand block xor_constant))
        in
        let expanded_candidate =
          let base = constant width xor_constant in
          let with_positive =
            List.fold_left (fun result block -> E.binary E.Plus result (masked block))
              base positive
          in
          List.fold_left (fun result block -> E.binary E.Minus result (masked block))
            with_positive negative
        in
        let equalities =
          if E.is_equal candidate expanded_candidate then !edges
          else (candidate, expanded_candidate) :: !edges
        in
        Some (equalities, [ expanded_original, expanded_candidate ]))
