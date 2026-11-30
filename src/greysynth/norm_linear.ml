(* SiMBA/GAMBA linear-MBA truth-table and Boolean reconstruction over Z/(2^w).
Candidates are untrusted until independently accepted and replayed. *)

open Config
include Norm_peepholes

type form =
  | Number of Z.t
  | Atom of int
  | Add of form * form
  | Sub of form * form
  | Scale of Z.t * form
  | Not of form
  | And of form * form
  | Or of form * form
  | Xor of form * form

exception Too_complex

let demorgan_not expression =
  let cost = Greysynth_utils.Utils.size_of_expr in
  let choose candidates =
    List.fold_left (fun best candidate ->
        if cost candidate < cost best then candidate else best)
      (List.hd candidates) (List.tl candidates)
  in
  let rec visit depth expression =
    let direct = E.unary E.Not expression in
    if depth >= 12 then direct
    else
      match expression with
      | E.Unary { f = E.Not; x; _ } -> x
      | E.Binary { f = E.And; x; y; _ } ->
          choose [ direct; E.binary E.Or (visit (depth + 1) x) (visit (depth + 1) y) ]
      | E.Binary { f = E.Or; x; y; _ } ->
          choose [ direct; E.binary E.And (visit (depth + 1) x) (visit (depth + 1) y) ]
      | E.Binary { f = E.Minus; x = a; y = one; _ }
        when is_number Z.one one -> choose [ direct; E.unary E.Minus a ]
      | E.Binary { f = E.Plus; x = E.Cst fill; y = a; _ }
        when Bitvector.is_fill fill -> choose [ direct; E.unary E.Minus a ]
      | E.Binary { f = E.Plus; x = a; y = E.Cst fill; _ }
        when Bitvector.is_fill fill -> choose [ direct; E.unary E.Minus a ]
      | E.Binary { f = E.Xor; x; y; _ } ->
          choose [ direct; E.binary E.Xor (visit (depth + 1) x) y;
                   E.binary E.Xor x (visit (depth + 1) y) ]
      | E.Cst value when Bitvector.is_zeros value ->
          E.constant (Bitvector.fill (Bitvector.size_of value))
      | E.Cst value when Bitvector.is_fill value ->
          E.constant (Bitvector.zeros (Bitvector.size_of value))
      | _ -> direct
  in
  visit 0 expression

let not_pushdown_candidate cost expression =
  if cost expression > 64 then None
  else
    let choose candidates =
      candidates
      |> List.filter (fun candidate -> cost candidate < cost expression)
      |> List.sort (fun left right -> Int.compare (cost left) (cost right))
      |> function candidate :: _ -> Some candidate | [] -> None
    in
    match expression with
    | E.Binary { f = E.Minus;
                 x = E.Unary { f = E.Not; x = a; _ };
                 y = E.Unary { f = E.Not; x = b; _ }; _ } ->
        choose [ E.binary E.Minus b a ]
    | E.Binary { f = E.Minus;
                 x = E.Unary { f = E.Not; x = a; _ };
                 y = E.Binary { f = E.Plus;
                       x = E.Unary { f = E.Not; x = b; _ }; y = c; _ }; _ }
    | E.Binary { f = E.Minus;
                 x = E.Unary { f = E.Not; x = a; _ };
                 y = E.Binary { f = E.Plus;
                       x = c; y = E.Unary { f = E.Not; x = b; _ }; _ }; _ } ->
        choose [ E.binary E.Minus (E.binary E.Minus b a) c ]
    | E.Unary { f = E.Not; x; _ } ->
        let candidates =
          demorgan_not x ::
          (match x with
          | E.Binary { f = E.Plus; x = E.Unary { f = E.Not; x = a; _ }; y = b; _ }
          | E.Binary { f = E.Plus; x = b; y = E.Unary { f = E.Not; x = a; _ }; _ } ->
              [ E.binary E.Minus a b ]
          | E.Binary { f = E.Minus;
                       x = E.Unary { f = E.Not; x = a; _ };
                       y = E.Unary { f = E.Not; x = b; _ }; _ } ->
              [ E.binary E.Minus b a ]
          | E.Binary { f = E.Minus;
                       x = E.Unary { f = E.Not; x = a; _ };
                       y = E.Binary { f = E.Plus;
                             x = E.Unary { f = E.Not; x = b; _ }; y = c; _ }; _ }
          | E.Binary { f = E.Minus;
                       x = E.Unary { f = E.Not; x = a; _ };
                       y = E.Binary { f = E.Plus;
                             x = c; y = E.Unary { f = E.Not; x = b; _ }; _ }; _ } ->
              [ E.binary E.Minus (E.binary E.Minus b a) c ]
          | E.Binary { f = E.Minus; x = left; y = right; _ } ->
              [ E.binary E.Plus right (demorgan_not left) ]
          | _ -> [])
        in
        choose candidates
    | _ -> None

let rec linear_candidates_with_rings ?(opaque_atoms = [])
    ?(max_atoms = !c_normalization_max_atoms) ?(semantic_bitwise = false)
    ?(ring_bridges = true) ?(bitwise_stops = true) cost expression =
  let width = E.sizeof expression in
  let modulus = Z.shift_left Z.one width in
  let mask = Z.pred modulus in
  let normalize value = Z.logand value mask in
  let ring_edges = ref [] and replacements = Nodes.create 32 in
  let record_ring original rewritten =
    if not (E.is_equal original rewritten) then (
      ring_edges := (original, rewritten) :: !ring_edges;
      Nodes.replace replacements original rewritten)
  in
  let scalar_expression coefficient base =
    let coefficient = normalize coefficient in
    if Z.equal coefficient Z.zero then zeros width
    else if Z.equal coefficient Z.one then base
    else if Z.equal coefficient mask then E.unary E.Minus base
    else E.binary E.Mul (constant width coefficient) base
  in
  let extract_product_scalar root =
    let steps = ref 0 in
    let rec collect coefficient factors = function
      | E.Cst value -> normalize (Z.mul coefficient (Bitvector.value_of value)), factors
      | E.Unary { f = E.Minus; x; _ } -> collect (Z.neg coefficient) factors x
      | E.Binary { f = E.Mul; x; y; _ } ->
          incr steps;
          if !steps > 64 then raise Too_complex;
          let coefficient, factors = collect coefficient factors x in
          collect coefficient factors y
      | factor -> coefficient, factor :: factors
    in
    let coefficient, factors = collect Z.one [] root in
    let factors = List.rev factors in
    if List.length factors < 2 then None
    else
      let sorted = List.sort E.compare factors in
      let reordered = List.exists2 (fun left right -> not (E.is_equal left right))
          factors sorted in
      if Z.equal (normalize coefficient) Z.one && not reordered then None
      else
        let base = build_balanced E.Mul sorted in
        let rewritten = scalar_expression coefficient base in
        Some (normalize coefficient, base, rewritten)
  in
  let canonical_ac_atom original =
    if not ring_bridges then original else
    let rec flatten operation acc = function
      | E.Binary { f; x; y; _ } when f = operation ->
          flatten operation (flatten operation acc x) y
      | value -> value :: acc
    in
    let rec signed sign acc = function
      | E.Binary { f = E.Plus; x; y; _ } -> signed sign (signed sign acc x) y
      | E.Binary { f = E.Minus; x; y; _ } -> signed (not sign) (signed sign acc x) y
      | E.Unary { f = E.Minus; x; _ } -> signed (not sign) acc x
      | value -> (if sign then value else E.unary E.Minus value) :: acc
    in
    match original with
    | E.Binary { f = (E.Plus | E.Minus); _ } | E.Unary { f = E.Minus; _ } ->
        let terms = signed true [] original |> List.sort E.compare in
        if List.length terms > 4 then original else
          let canonical = build_balanced E.Plus terms in
          record_ring original canonical; canonical
    | E.Binary { f = E.Mul; _ } ->
        let terms = flatten E.Mul [] original |> List.sort E.compare in
        if List.length terms > 4 then original else
          let canonical = build_balanced E.Mul terms in
          record_ring original canonical; canonical
    | _ -> original
  in
  let bitwise_linear_atoms = Nodes.create 32
  and linear_candidates_seen = Nodes.create 32 in
  let scan_linear_seen = Nodes.create 128 and scan_bitwise_seen = Nodes.create 128
  and scan_count = ref 0 in
  let scaled_shift = function
    | (E.Binary { f = E.Lsl; x; y = E.Cst count; _ } as original) ->
        let count = Bitvector.value_of count in
        if Z.gt count Z.zero && Z.lt count (Z.of_int width) then
          let coefficient = constant width (Z.shift_left Z.one (Z.to_int count)) in
          Some (original, canonical_ac_atom (E.binary E.Mul coefficient x))
        else None
    | _ -> None
  in
  let linear_position = function
    | E.Unary { f = E.Minus; _ }
    | E.Binary { f = (E.Plus | E.Minus | E.Mul | E.Lsl); _ } -> true
    | _ -> false
  in
  let rec scan_bitwise node =
    if !scan_count < 64 && not (Nodes.mem scan_bitwise_seen node) then (
      incr scan_count;
      Nodes.add scan_bitwise_seen node ();
      match node with
      | E.Cst value when Bitvector.is_zeros value || Bitvector.is_fill value -> ()
      | E.Unary { f = E.Not; x; _ } -> scan_bitwise x
      | E.Binary { f = (E.And | E.Or | E.Xor); x; y; _ } ->
          scan_bitwise x; scan_bitwise y
      | value when linear_position value ->
          Nodes.replace bitwise_linear_atoms (canonical_ac_atom value) ();
          Option.iter (fun (_, scaled) ->
              Nodes.replace bitwise_linear_atoms scaled ()) (scaled_shift value)
      | _ -> ())
  and scan_linear node =
    if !scan_count < 64 && not (Nodes.mem scan_linear_seen node) then (
      incr scan_count;
      Nodes.add scan_linear_seen node ();
      let add_linear value =
        if linear_position value then
          Nodes.replace linear_candidates_seen (canonical_ac_atom value) ()
      in
      match node with
      | E.Cst _ -> ()
      | E.Unary { f = E.Minus; x; _ } -> add_linear node; scan_linear x
      | E.Unary { f = E.Not; _ } -> scan_bitwise node
      | E.Binary { f = (E.Plus | E.Minus); x; y; _ } ->
          add_linear node; scan_linear x; scan_linear y
      | E.Binary { f = E.Mul; x; y; _ } ->
          (match constant_value x, constant_value y with
          | Some _, _ -> add_linear node; scan_linear y
          | _, Some _ -> add_linear node; scan_linear x
          | _ ->
              (match if ring_bridges then extract_product_scalar node else None with
              | Some (_, base, _) -> Nodes.replace linear_candidates_seen base ()
              | None -> add_linear node))
      | E.Binary { f = E.Lsl; x; y; _ } ->
          add_linear node;
          Option.iter (fun (_, scaled) ->
              Nodes.replace linear_candidates_seen scaled ()) (scaled_shift node);
          (match constant_value y with Some _ -> scan_linear x | None -> ())
      | E.Binary { f = (E.And | E.Or | E.Xor); _ } -> scan_bitwise node
      | _ -> ())
  in
  if bitwise_stops then scan_linear expression;
  let has_boundary_overlap =
    bitwise_stops
    && Nodes.fold
         (fun atom () found -> found || Nodes.mem linear_candidates_seen atom)
         bitwise_linear_atoms false
  in
  let is_bitwise_linear_atom expression =
    has_boundary_overlap
    && (Nodes.mem bitwise_linear_atoms expression
        || Nodes.mem bitwise_linear_atoms (canonical_ac_atom expression))
  in
  let atoms = ref [] in
  let saw_nonlinear = ref false in
  let visited = ref 0 in
  let tick () =
    incr visited;
    let visit_limit = max 4096 (16 * (1 lsl min 10 !c_normalization_max_atoms)) in
    if !visited > visit_limit then raise Too_complex;
    if !visited mod 32 = 0 then check_timeout ()
  in
  let atom expression =
    if E.sizeof expression <> width then raise Too_complex;
    let expression, complemented = canonical_bitwise_atom expression in
    let expression = canonical_ac_atom expression in
    let rec lookup index = function
      | [] ->
          if index >= max_atoms then raise Too_complex;
          atoms := !atoms @ [ expression ];
          Atom index
      | previous :: rest ->
          if E.is_equal previous expression then Atom index
          else lookup (index + 1) rest
    in
    let result = lookup 0 !atoms in
    if complemented then Not result else result
  in
  let linear_memo = Nodes.create 128 and boolean_memo = Nodes.create 128 in
  let rec linear expression =
    match Nodes.find_opt linear_memo expression with
    | Some result -> result
    | None ->
        tick ();
        let result =
          if List.exists (E.is_equal expression) opaque_atoms then atom expression
          else match expression with
          | E.Binary { f = E.Mul; x; y; _ } -> (
              match constant_value x, constant_value y with
              | Some k, _ ->
                  if is_bitwise_linear_atom expression then atom expression
                  else Scale (Bitvector.value_of k, linear y)
              | _, Some k ->
                  if is_bitwise_linear_atom expression then atom expression
                  else Scale (Bitvector.value_of k, linear x)
              | _ ->
                  (match if ring_bridges then extract_product_scalar expression else None with
                  | Some (coefficient, base, rewritten) ->
                      record_ring expression rewritten;
                      saw_nonlinear := true;
                      Scale (coefficient, atom base)
                  | None -> saw_nonlinear := true; atom expression))
          | _ when is_bitwise_linear_atom expression -> atom expression
          | E.Cst value -> Number (Bitvector.value_of value)
          | E.Unary { f = E.Minus; x; _ } -> Scale (mask, linear x)
          | E.Unary { f = E.Not; x; _ } -> Not (linear x)
          | E.Binary { f = E.Plus; x; y; _ } -> Add (linear x, linear y)
          | E.Binary { f = E.Minus; x; y; _ } -> Sub (linear x, linear y)
          | E.Binary { f = E.Lsl; x; y; _ } -> (
              match constant_value y with
              | Some count ->
                  if is_bitwise_linear_atom expression then atom expression
                  else
                    (match scaled_shift expression with
                    | Some (_, scaled) when Nodes.mem bitwise_linear_atoms scaled ->
                        record_ring expression scaled;
                        atom scaled
                    | _ ->
                        let count = bounded_count width count in
                        if count >= width then Number Z.zero
                        else Scale (Z.shift_left Z.one count, linear x))
              | None -> atom expression)
          | _ -> boolean expression
        in
        Nodes.add linear_memo expression result;
        result
  and boolean expression =
    match Nodes.find_opt boolean_memo expression with
    | Some result -> result
    | None ->
        tick ();
        let result =
          if List.exists (E.is_equal expression) opaque_atoms then atom expression
          else match expression with
          | E.Cst value when Bitvector.is_zeros value || Bitvector.is_fill value ->
              Number (Bitvector.value_of value)
          | E.Unary { f = E.Not; x; _ } -> Not (boolean x)
          | E.Binary { f = E.And; x; y; _ } -> And (boolean x, boolean y)
          | E.Binary { f = E.Or; x; y; _ } -> Or (boolean x, boolean y)
          | E.Binary { f = E.Xor; x; y; _ } -> Xor (boolean x, boolean y)
          | _ -> atom expression
        in
        Nodes.add boolean_memo expression result;
        result
  in
  try
    let source = linear expression in
    let atoms = Array.of_list !atoms in
    let count = Array.length atoms in
    let rec evaluate assignment = function
      | Number n -> normalize n
      | Atom index -> if assignment land (1 lsl index) = 0 then Z.zero else Z.one
      | Add (x, y) -> normalize (Z.add (evaluate assignment x) (evaluate assignment y))
      | Sub (x, y) -> normalize (Z.sub (evaluate assignment x) (evaluate assignment y))
      | Scale (k, x) -> normalize (Z.mul k (evaluate assignment x))
      | Not x -> Z.logxor mask (evaluate assignment x)
      | And (x, y) -> Z.logand (evaluate assignment x) (evaluate assignment y)
      | Or (x, y) -> Z.logor (evaluate assignment x) (evaluate assignment y)
      | Xor (x, y) -> Z.logxor (evaluate assignment x) (evaluate assignment y)
    in
    let table form = Array.init (1 lsl count) (fun input -> evaluate input form) in
    let target = table source in
    let results = ref [] in
    let offer candidate =
      if cost candidate < cost expression then results := candidate :: !results;
      let companion =
        match candidate with
        | E.Binary { f = E.Plus; x = E.Cst value; y = body; _ }
          when Z.equal (Bitvector.value_of value) Z.one ->
            Some (E.unary E.Minus (demorgan_not body))
        | E.Binary { f = E.Plus; x = body; y = E.Cst value; _ }
          when Z.equal (Bitvector.value_of value) Z.one ->
            Some (E.unary E.Minus (demorgan_not body))
        | E.Binary { f = E.Minus; x = E.Cst value; y = body; _ }
          when Z.equal (Bitvector.value_of value) mask ->
            Some (demorgan_not body)
        | _ -> None
      in
      Option.iter (fun value ->
          if cost value < cost expression then results := value :: !results)
        companion
    in
    let scale coefficient value =
      if Z.equal coefficient Z.zero then zeros width
      else if Z.equal coefficient Z.one then value
      else if Z.equal coefficient mask then E.unary E.Minus value
      else E.binary E.Mul value (constant width coefficient)
    in
    let offer_linear_sum offset terms =
      let terms = List.filter (fun (coefficient, _) ->
          not (Z.equal (normalize coefficient) Z.zero)) terms in
      let build const_offset values =
        let negative, positive =
          List.partition (fun (coefficient, _) ->
              Z.equal (normalize coefficient) mask) values
        in
        let positive =
          (if Z.equal (normalize const_offset) Z.zero then []
           else [ constant width (normalize const_offset) ])
          @ List.map (fun (coefficient, body) ->
                scale (normalize coefficient) body) positive
        in
        let base = match positive with
          | [] -> None | [ value ] -> Some value
          | values -> Some (build_balanced E.Plus values)
        in
        match base, List.map snd negative with
        | None, [] -> zeros width
        | None, head :: tail ->
            List.fold_left (fun total body -> E.binary E.Minus total body)
              (E.unary E.Minus head) tail
        | Some value, negatives ->
            List.fold_left (fun total body -> E.binary E.Minus total body)
              value negatives
      in
      offer (build offset terms);
      if not (Z.equal (normalize offset) Z.zero) then
        List.iteri (fun index (coefficient, body) ->
            if Z.equal (normalize coefficient) (normalize offset) then
              let remaining =
                terms |> List.mapi (fun i term -> i, term)
                |> List.filter_map (fun (i, term) ->
                       if i = index then None else Some term)
              in
              offer (build Z.zero
                ((normalize (Z.neg offset), demorgan_not body) :: remaining)))
          terms
    in
    let combine op identity terms =
      match terms with [] -> identity | terms -> build_balanced op terms
    in
    if count = 3 && cost expression > 6 then (
      let basis = ref [] in
      Array.iter (fun atom ->
          basis := atom :: E.unary E.Not atom :: !basis) atoms;
      for i = 0 to 2 do
        for j = i + 1 to 2 do
          let a = atoms.(i) and b = atoms.(j) in
          basis := [ E.binary E.And a b; E.binary E.Or a b; E.binary E.Xor a b;
                     E.binary E.And a (E.unary E.Not b);
                     E.binary E.And (E.unary E.Not a) b;
                     E.unary E.Not (E.binary E.And a b);
                     E.unary E.Not (E.binary E.Or a b);
                     E.unary E.Not (E.binary E.Xor a b) ] @ !basis
        done
      done;
      let basis = List.sort_uniq E.compare !basis in
      let vectors = List.map (fun value -> value, table (boolean value)) basis in
      let agrees operation left right offset =
        let valid = ref true in
        for index = 0 to Array.length target - 1 do
          let value = normalize (Z.add offset (operation left.(index) right.(index))) in
          if not (Z.equal value target.(index)) then valid := false
        done;
        !valid
      in
      List.iteri (fun i (left, lv) ->
        List.iteri (fun j (right, rv) -> if i <= j then (
          if agrees Z.add lv rv Z.zero then offer (E.binary E.Plus left right);
          if agrees Z.sub lv rv Z.zero then offer (E.binary E.Minus left right);
          if agrees (fun a b -> Z.neg (Z.add a b)) lv rv Z.zero then
            offer (E.unary E.Minus (E.binary E.Plus left right));
          if agrees Z.add lv rv Z.one then
            offer (E.binary E.Plus (constant width Z.one) (E.binary E.Plus left right));
          if agrees Z.add lv rv (Z.neg Z.one) then
            offer (E.binary E.Minus (E.binary E.Plus left right) (constant width Z.one))
        )) vectors) vectors
    );
    let boolean_candidates truth =
      let assignments = Array.length target in
      let recursive_boolean () =
        let memo = Hashtbl.create 256 and nodes = ref 0 in
        let key vars values =
          String.concat "," (List.map string_of_int vars) ^ ":" ^
          String.init (Array.length values) (fun i -> if values.(i) then '1' else '0')
        in
        let choose values = match values with
          | [] -> zeros width
          | head::tail -> List.fold_left(fun best value->
              if cost value<cost best then value else best)head tail
        in
        let cofactor pivot values =
          let size=Array.length values/2 in
          let low=Array.make size false and high=Array.make size false in
          for projected=0 to size-1 do
            let lower=projected land ((1 lsl pivot)-1) in
            let upper=projected lsr pivot in
            let base=lower lor (upper lsl (pivot+1)) in
            low.(projected)<-values.(base);
            high.(projected)<-values.(base lor (1 lsl pivot))
          done;low,high
        in
        let rec synth vars values =
          incr nodes;if !nodes mod 128=0 then check_timeout();
          if !nodes>4096 then raise Too_complex;
          let memo_key=key vars values in
          match Hashtbl.find_opt memo memo_key with Some value->value|None->
          let value =
            if Array.for_all((=)false)values then zeros width
            else if Array.for_all((=)true)values then constant width mask
            else match vars with
            |[]->if values.(0)then constant width mask else zeros width
            |_ ->
              let ranked=List.mapi(fun pivot variable->
                let low,high=cofactor pivot values in
                let support table=Array.fold_left(fun n bit->if bit then n+1 else n)0 table in
                let delta=Array.init(Array.length low)(fun i->low.(i)<>high.(i))in
                (support low+support high+support delta,pivot,variable,low,high,delta))vars
                |>List.sort(fun(a,_,_,_,_,_)(b,_,_,_,_,_)->Int.compare a b) in
              let rec take n=function []->[]|_ when n=0->[]|x::xs->x::take(n-1)xs in
              take 4 ranked|>List.map(fun(_,pivot,variable,low,high,delta)->
                let rest=List.mapi(fun i v->i,v)vars|>List.filter_map(fun(i,v)->if i=pivot then None else Some v)in
                let s0=synth rest low and s1=synth rest high in
                if Array.for_all((=)false)delta then s0
                else if Array.for_all((=)true)delta then E.binary E.Xor atoms.(variable)s0
                else let sd=synth rest delta in
                  choose[
                    E.binary E.Or(E.binary E.And atoms.(variable)s1)
                      (E.binary E.And(E.unary E.Not atoms.(variable))s0);
                    E.binary E.Xor s0(E.binary E.And atoms.(variable)sd);
                    E.binary E.Xor s1(E.binary E.And(E.unary E.Not atoms.(variable))sd)])
              |>choose
          in Hashtbl.add memo memo_key value;value
        in
        synth(List.init count Fun.id)truth
      in
      let literal assignment index =
        if assignment land (1 lsl index) = 0 then E.unary E.Not atoms.(index)
        else atoms.(index)
      in
      let minterms =
        List.init assignments Fun.id
        |> List.filter (fun assignment -> truth.(assignment))
        |> List.map (fun assignment ->
               List.init count (literal assignment)
               |> combine E.And (constant width mask))
      in
      let clauses =
        List.init assignments Fun.id
        |> List.filter (fun assignment -> not truth.(assignment))
        |> List.map (fun assignment ->
               List.init count (fun index ->
                   if assignment land (1 lsl index) = 0 then atoms.(index)
                   else E.unary E.Not atoms.(index))
               |> combine E.Or (zeros width))
      in
      let coefficients = Array.copy truth in
      for bit = 0 to count - 1 do
        for subset = 0 to assignments - 1 do
          if subset land (1 lsl bit) <> 0 then
            coefficients.(subset) <-
              coefficients.(subset) <> coefficients.(subset lxor (1 lsl bit))
        done
      done;
      let anf =
        List.init assignments Fun.id
        |> List.filter (fun subset -> coefficients.(subset))
        |> List.map (fun subset ->
               if subset = 0 then constant width mask
               else
                 List.init count Fun.id
                 |> List.filter (fun index -> subset land (1 lsl index) <> 0)
                 |> List.map (Array.get atoms)
                 |> combine E.And (constant width mask))
        |> combine E.Xor (zeros width)
      in
      let shannon = ref [] in
      if count = 3 && cost expression <= 128 then (
        let synth2 u v bits =
          match bits with
          | 0 -> zeros width
          | 15 -> constant width mask
          | 10 -> u | 12 -> v
          | 5 -> demorgan_not u | 3 -> demorgan_not v
          | 8 -> E.binary E.And u v
          | 14 -> E.binary E.Or u v
          | 6 -> E.binary E.Xor u v
          | 9 -> demorgan_not (E.binary E.Xor u v)
          | 2 -> E.binary E.And u (demorgan_not v)
          | 4 -> E.binary E.And (demorgan_not u) v
          | 11 -> E.binary E.Or u (demorgan_not v)
          | 13 -> E.binary E.Or (demorgan_not u) v
          | 7 -> demorgan_not (E.binary E.And u v)
          | 1 -> demorgan_not (E.binary E.Or u v)
          | _ -> zeros width
        in
        for pivot = 0 to 2 do
          let remaining = List.init 3 Fun.id |> List.filter ((<>) pivot) in
          let u_index = List.nth remaining 0 and v_index = List.nth remaining 1 in
          let pattern pivot_value =
            let bits = ref 0 in
            for assignment = 0 to 3 do
              let original =
                (if pivot_value then 1 lsl pivot else 0)
                lor (if assignment land 1 <> 0 then 1 lsl u_index else 0)
                lor (if assignment land 2 <> 0 then 1 lsl v_index else 0)
              in
              if truth.(original) then bits := !bits lor (1 lsl assignment)
            done;
            !bits
          in
          let f0 = pattern false and f1 = pattern true in
          let pivot_atom = atoms.(pivot) and u = atoms.(u_index) and v = atoms.(v_index) in
          let s0 = synth2 u v f0 and s1 = synth2 u v f1 in
          if f1 = 0 then
            shannon := E.binary E.And (demorgan_not pivot_atom) s0 :: !shannon;
          if f0 = 0 then
            shannon := E.binary E.And pivot_atom s1 :: !shannon;
          if f1 = 15 then
            shannon := E.binary E.Or pivot_atom s0 :: !shannon;
          if f0 = 15 then
            shannon := E.binary E.Or (demorgan_not pivot_atom) s1 :: !shannon;
          if f1 = (15 lxor f0) then
            shannon := E.binary E.Xor pivot_atom s0 :: !shannon;
          let delta = synth2 u v (f0 lxor f1) in
          shannon := E.binary E.Xor
              (E.binary E.And pivot_atom delta) s0 :: !shannon;
          shannon := E.binary E.Xor
              (E.binary E.And (demorgan_not pivot_atom) delta) s1 :: !shannon;
          if f0 land (15 lxor f1) = 0 then
            shannon := E.binary E.Or s0 (E.binary E.And pivot_atom s1) :: !shannon
        done;
        let target_mask = ref 0 in
        Array.iteri (fun index value ->
            if value then target_mask := !target_mask lor (1 lsl index)) truth;
        List.iter (fun (s, p, q) ->
          let gmask = Array.make 15 0 and hmask = Array.make 15 0 in
          for bits = 1 to 14 do
            for assignment = 0 to 7 do
              let si = if assignment land (1 lsl s) <> 0 then 1 else 0
              and pi = if assignment land (1 lsl p) <> 0 then 2 else 0
              and qi = if assignment land (1 lsl q) <> 0 then 2 else 0 in
              if bits land (1 lsl (si lor pi)) <> 0 then
                gmask.(bits) <- gmask.(bits) lor (1 lsl assignment);
              if bits land (1 lsl (si lor qi)) <> 0 then
                hmask.(bits) <- hmask.(bits) lor (1 lsl assignment)
            done
          done;
          for gbits = 1 to 14 do
            for hbits = 1 to 14 do
              let gm = gmask.(gbits) and hm = hmask.(hbits) in
              let use_and = gm land hm = !target_mask
              and use_or = gm lor hm = !target_mask
              and use_xor = gm lxor hm = !target_mask in
              if use_and || use_or || use_xor then (
                let left = synth2 atoms.(s) atoms.(p) gbits
                and right = synth2 atoms.(s) atoms.(q) hbits in
                if use_and then shannon := E.binary E.And left right :: !shannon;
                if use_or then shannon := E.binary E.Or left right :: !shannon;
                if use_xor then shannon := E.binary E.Xor left right :: !shannon)
            done
          done) [ 0,1,2; 1,0,2; 2,0,1 ]);
      if count = 4 && cost expression <= 128 then (
        let synth2 u v bits =
          match bits with
          | 0 -> zeros width | 15 -> constant width mask
          | 10 -> u | 12 -> v | 5 -> demorgan_not u | 3 -> demorgan_not v
          | 8 -> E.binary E.And u v | 14 -> E.binary E.Or u v
          | 6 -> E.binary E.Xor u v | 9 -> demorgan_not (E.binary E.Xor u v)
          | 2 -> E.binary E.And u (demorgan_not v)
          | 4 -> E.binary E.And (demorgan_not u) v
          | 11 -> E.binary E.Or u (demorgan_not v)
          | 13 -> E.binary E.Or (demorgan_not u) v
          | 7 -> demorgan_not (E.binary E.And u v)
          | 1 -> demorgan_not (E.binary E.Or u v)
          | _ -> zeros width
        in
        List.iter (fun (u0, u1, v0, v1) ->
          List.iter (fun operation ->
            for gbits = 0 to 15 do
              for hbits = 0 to 15 do
                let valid = ref true in
                for assignment = 0 to 15 do
                  let ui = (if assignment land (1 lsl u0) <> 0 then 1 else 0)
                           lor (if assignment land (1 lsl u1) <> 0 then 2 else 0)
                  and vi = (if assignment land (1 lsl v0) <> 0 then 1 else 0)
                           lor (if assignment land (1 lsl v1) <> 0 then 2 else 0) in
                  let g = gbits land (1 lsl ui) <> 0
                  and h = hbits land (1 lsl vi) <> 0 in
                  let value = if operation = E.Xor then g <> h
                    else if operation = E.Or then g || h else g && h in
                  if value <> truth.(assignment) then valid := false
                done;
                if !valid then
                  shannon := E.binary operation
                      (synth2 atoms.(u0) atoms.(u1) gbits)
                      (synth2 atoms.(v0) atoms.(v1) hbits) :: !shannon
              done
            done)
            [ E.Xor; E.Or; E.And ])
          [ 0,1,2,3; 0,2,1,3; 0,3,1,2 ]);
      let recursive = try [ recursive_boolean () ] with Too_complex -> [] in
      [ combine E.Or (zeros width) minterms;
        combine E.And (constant width mask) clauses;
        anf ] @ recursive @ !shannon
      |> List.sort_uniq E.compare
    in
    if semantic_bitwise && count>=4 && count<=min 8 max_atoms then (
      let residual=Array.copy target and tails=ref[] in
      for bit=0 to count-1 do
        let coefficient=ref None and constant=ref true in
        for assignment=0 to Array.length residual-1 do
          if assignment land(1 lsl bit)=0 then
            let difference=normalize(Z.sub residual.(assignment lor(1 lsl bit))residual.(assignment))in
            match !coefficient with None->coefficient:=Some difference
              |Some previous->if not(Z.equal previous difference)then constant:=false
        done;
        match !coefficient with
        |Some coefficient when !constant&&not(Z.equal coefficient Z.zero)->
            tails:=(coefficient,atoms.(bit))::!tails;
            for assignment=0 to Array.length residual-1 do
              if assignment land(1 lsl bit)<>0 then
                residual.(assignment)<-normalize(Z.sub residual.(assignment)coefficient)
            done
        |_ ->()
      done;
      let values=Array.to_list residual|>List.sort_uniq Z.compare in
      match values with
      |[low;high] when Z.equal(normalize(Z.sub high low))Z.one->
          let truth=Array.map(Z.equal high)residual in
          List.iter(fun boolean->offer_linear_sum low((Z.one,boolean)::!tails))
            (boolean_candidates truth)
      |[low;high] when Z.equal(normalize(Z.sub low high))Z.one->
          let truth=Array.map(Z.equal low)residual in
          List.iter(fun boolean->offer_linear_sum high((Z.one,boolean)::!tails))
            (boolean_candidates truth)
      |_ ->());
    let distinct =
      Array.to_list target |> List.sort_uniq Z.compare
    in
    let active =
      List.init count Fun.id
      |> List.filter (fun bit ->
             let changed = ref false in
             for assignment = 0 to Array.length target - 1 do
               if assignment land (1 lsl bit) = 0
                  && not (Z.equal target.(assignment)
                            target.(assignment lor (1 lsl bit)))
               then changed := true
             done;
             !changed)
    in
    if List.length active <= 4 && List.length distinct = 2
    then (
      let active = Array.of_list active and active_count = List.length active in
      let assignments = 1 lsl active_count in
      let original_assignment assignment =
        let result = ref 0 in
        Array.iteri (fun projected original ->
            if assignment land (1 lsl projected) <> 0 then
              result := !result lor (1 lsl original)) active;
        !result
      in
      let reduced = Array.init assignments (fun assignment ->
          target.(original_assignment assignment)) in
      let v0 = target.(0) in
      let v1 =
        List.find (fun value -> not (Z.equal value v0)) distinct
      in
      let truth = Array.map (Z.equal v1) reduced in
      let literal assignment projected =
        let atom = atoms.(active.(projected)) in
        if assignment land (1 lsl projected) = 0 then E.unary E.Not atom else atom
      in
      let minterms =
        List.init assignments Fun.id
        |> List.filter (Array.get truth)
        |> List.map (fun assignment ->
               List.init active_count (literal assignment)
               |> build_balanced E.And)
      and clauses =
        List.init assignments Fun.id
        |> List.filter (fun assignment -> not truth.(assignment))
        |> List.map (fun assignment ->
               List.init active_count (fun projected ->
                   let atom = atoms.(active.(projected)) in
                   if assignment land (1 lsl projected) = 0 then atom
                   else E.unary E.Not atom)
               |> build_balanced E.Or)
      in
      let coefficients = Array.copy truth in
      for bit = 0 to active_count - 1 do
        for subset = 0 to assignments - 1 do
          if subset land (1 lsl bit) <> 0 then
            coefficients.(subset) <-
              coefficients.(subset) <> coefficients.(subset lxor (1 lsl bit))
        done
      done;
      let anf =
        List.init assignments Fun.id
        |> List.filter (Array.get coefficients)
        |> List.map (fun subset ->
               if subset = 0 then constant width mask
               else
                 Array.to_list active
                 |> List.mapi (fun projected original -> projected, atoms.(original))
                 |> List.filter_map (fun (projected, atom) ->
                        if subset land (1 lsl projected) = 0 then None else Some atom)
                 |> build_balanced E.And)
        |> build_balanced E.Xor
      in
      let booleans = ref
        [ (match minterms with [] -> zeros width | terms -> build_balanced E.Or terms);
          (match clauses with [] -> constant width mask | terms -> build_balanced E.And terms);
          anf ]
      in
      if active_count = 3 && cost expression <= 128 then (
        let synth2 u v bits =
          match bits with
          | 0 -> zeros width | 15 -> constant width mask
          | 10 -> u | 12 -> v | 5 -> demorgan_not u | 3 -> demorgan_not v
          | 8 -> E.binary E.And u v | 14 -> E.binary E.Or u v
          | 6 -> E.binary E.Xor u v | 9 -> demorgan_not (E.binary E.Xor u v)
          | 2 -> E.binary E.And u (demorgan_not v)
          | 4 -> E.binary E.And (demorgan_not u) v
          | 11 -> E.binary E.Or u (demorgan_not v)
          | 13 -> E.binary E.Or (demorgan_not u) v
          | 7 -> demorgan_not (E.binary E.And u v)
          | 1 -> demorgan_not (E.binary E.Or u v)
          | _ -> zeros width
        in
        for pivot = 0 to 2 do
          let remaining = List.init 3 Fun.id |> List.filter ((<>) pivot) in
          let ui = List.nth remaining 0 and vi = List.nth remaining 1 in
          let pattern pivot_value =
            let bits = ref 0 in
            for assignment = 0 to 3 do
              let original =
                (if pivot_value then 1 lsl pivot else 0)
                lor (if assignment land 1 <> 0 then 1 lsl ui else 0)
                lor (if assignment land 2 <> 0 then 1 lsl vi else 0)
              in
              if truth.(original) then bits := !bits lor (1 lsl assignment)
            done;
            !bits
          in
          let f0 = pattern false and f1 = pattern true in
          let p = atoms.(active.(pivot))
          and u = atoms.(active.(ui)) and v = atoms.(active.(vi)) in
          let s0 = synth2 u v f0 and s1 = synth2 u v f1 in
          if f1 = 0 then booleans := E.binary E.And (demorgan_not p) s0 :: !booleans;
          if f0 = 0 then booleans := E.binary E.And p s1 :: !booleans;
          if f1 = 15 then booleans := E.binary E.Or p s0 :: !booleans;
          if f0 = 15 then booleans := E.binary E.Or (demorgan_not p) s1 :: !booleans;
          if f1 = (15 lxor f0) then booleans := E.binary E.Xor p s0 :: !booleans;
          let delta = synth2 u v (f0 lxor f1) in
          booleans := E.binary E.Xor
              (E.binary E.And p delta) s0 :: !booleans;
          booleans := E.binary E.Xor
              (E.binary E.And (demorgan_not p) delta) s1 :: !booleans;
          if f0 land (15 lxor f1) = 0 then
            booleans := E.binary E.Or s0 (E.binary E.And p s1) :: !booleans
        done);
      List.iter (fun boolean ->
          let delta0 = normalize (Z.sub v1 v0) in
          let weighted0 = scale delta0 boolean in
          offer (if Z.equal v0 Z.zero then weighted0
                 else E.binary E.Plus (constant width v0) weighted0);
          let boolean1 =
            if count = 3 && cost expression <= 128 then demorgan_not boolean
            else E.unary E.Not boolean
          in
          let delta1 = normalize (Z.sub v0 v1) in
          let offset1 = normalize (Z.sub (Z.add v0 v0) v1) in
          let weighted1 = scale delta1 boolean1 in
          offer (if Z.equal offset1 Z.zero then weighted1
                 else E.binary E.Plus (constant width offset1) weighted1)) !booleans);
    if semantic_bitwise && count <= min 8 max_atoms then (
      let zero = Z.zero and one = Z.one
      and minus_one = mask and minus_two = normalize (Z.of_int (-2)) in
      if Z.equal target.(0) zero
         && Array.for_all (fun value -> Z.equal value zero || Z.equal value one) target
      then
        let truth = Array.map (Z.equal one) target in
        List.iter offer (boolean_candidates truth)
      else if Z.equal target.(0) minus_one
              && Array.for_all
                   (fun value -> Z.equal value minus_one || Z.equal value minus_two)
                   target
      then
        let low_truth = Array.map (Z.equal minus_two) target in
        List.iter
          (fun boolean ->
            offer (if count = 3 && cost expression <= 128 then demorgan_not boolean
                   else E.unary E.Not boolean))
          (boolean_candidates low_truth));
    (match distinct with
    | [ low; high ] when count <= min 8 max_atoms ->
        let truth = Array.map (Z.equal high) target in
        List.iter
          (fun boolean ->
            let coefficient = normalize (Z.sub high low) in
            let weighted = scale coefficient boolean in
            let candidate =
              if Z.equal low Z.zero then weighted
              else E.binary E.Plus (constant width low) weighted
            in
            offer candidate)
          (boolean_candidates truth)
    | _ -> ());
    let rec obvious_minterm = function
      | E.Var _ | E.Unary { f = E.Not; x = E.Var _; _ } -> true
      | E.Binary { f = E.And; x; y; _ } -> obvious_minterm x && obvious_minterm y
      | _ -> false
    in
    let rec obvious_grouped_sum = function
      | E.Binary { f = E.Plus; x; y; _ } -> obvious_grouped_sum x && obvious_grouped_sum y
      | E.Binary { f = E.Mul; x = E.Cst _; y; _ }
      | E.Binary { f = E.Mul; x = y; y = E.Cst _; _ } -> obvious_minterm y
      | term -> obvious_minterm term
    in
    if not !saw_nonlinear && count <= min 8 max_atoms
       && List.length distinct <= 8
       && (count <= 4 || cost expression >= 300 || obvious_grouped_sum expression) then (
      let grouped =
        distinct
        |> List.filter (fun value -> not (Z.equal value Z.zero))
        |> List.filter_map (fun value ->
               let truth = Array.map (Z.equal value) target in
               match
                 boolean_candidates truth
                 |> List.sort (fun left right -> Int.compare (cost left) (cost right))
               with
               | boolean :: _ -> Some (scale value boolean)
               | [] -> None)
      in
      match grouped with
      | [] -> ()
      | terms -> offer (build_balanced E.Plus terms));
    if not !saw_nonlinear && count <= min 4 !c_normalization_max_atoms then (
      let offset = target.(0) in
      let shifted = Array.map (fun value -> normalize (Z.sub value offset)) target in
      let shifted_distinct =
        Array.to_list shifted |> List.sort_uniq Z.compare
      in
      let add_offset candidate =
        if Z.equal offset Z.zero then candidate
        else E.binary E.Plus (constant width offset) candidate
      in
      let indicator value =
        let truth = Array.map (Z.equal value) shifted in
        boolean_candidates truth
        |> List.sort (fun left right -> Int.compare (cost left) (cost right))
        |> function candidate :: _ -> Some candidate | [] -> None
      in
      (match shifted_distinct with
      | [ zero; first; second ] when Z.equal zero Z.zero ->
          (match indicator first, indicator second with
          | Some first_boolean, Some second_boolean ->
              offer_linear_sum offset
                [ first, first_boolean; second, second_boolean ];
              if Z.equal (normalize (Z.add first second)) Z.zero then
                offer (add_offset
                  (scale first (E.binary E.Minus first_boolean second_boolean)))
          | _ -> ())
      | [ zero; first; second; combined ] when Z.equal zero Z.zero ->
          if Z.equal combined (normalize (Z.add first second)) then
            let first_truth = Array.map
                (fun value -> Z.equal value first || Z.equal value combined) shifted
            and second_truth = Array.map
                (fun value -> Z.equal value second || Z.equal value combined) shifted in
            (match
               boolean_candidates first_truth
               |> List.sort (fun left right -> Int.compare (cost left) (cost right)),
               boolean_candidates second_truth
               |> List.sort (fun left right -> Int.compare (cost left) (cost right))
             with
            | first_boolean :: _, second_boolean :: _ ->
                offer_linear_sum offset
                  [ first, first_boolean; second, second_boolean ]
            | _ -> ())
      | _ -> ());
      if count = 2 && cost expression <= 128 then (
        let v10 = shifted.(1) and v01 = shifted.(2) and v11 = shifted.(3) in
        let cx = normalize (Z.sub v11 v01)
        and cy = normalize (Z.sub v11 v10)
        and cor = normalize (Z.sub (Z.add v10 v01) v11) in
        offer_linear_sum offset
          [ cx, atoms.(0); cy, atoms.(1);
            cor, E.binary E.Or atoms.(0) atoms.(1) ];
        let cand = normalize (Z.sub (Z.sub v11 v10) v01) in
        offer_linear_sum offset
          [ v10, atoms.(0); v01, atoms.(1);
            cand, E.binary E.And atoms.(0) atoms.(1) ];
        let synth2 bits =
          let u = atoms.(0) and v = atoms.(1) in
          match bits with
          | 0 -> zeros width | 15 -> constant width mask
          | 10 -> u | 12 -> v | 5 -> demorgan_not u | 3 -> demorgan_not v
          | 8 -> E.binary E.And u v | 14 -> E.binary E.Or u v
          | 6 -> E.binary E.Xor u v | 9 -> demorgan_not (E.binary E.Xor u v)
          | 2 -> E.binary E.And u (demorgan_not v)
          | 4 -> E.binary E.And (demorgan_not u) v
          | 11 -> E.binary E.Or u (demorgan_not v)
          | 13 -> E.binary E.Or (demorgan_not u) v
          | 7 -> demorgan_not (E.binary E.And u v)
          | 1 -> demorgan_not (E.binary E.Or u v)
          | _ -> zeros width
        in
        for b1 = 1 to 14 do
          for b2 = b1 + 1 to 14 do
            if b1 land 1 = 0 && b2 land 1 = 0 then (
            let c1 = ref None and c2 = ref None in
            for i = 0 to 3 do
              let p = b1 land (1 lsl i) <> 0
              and q = b2 land (1 lsl i) <> 0 in
              if p && not q then c1 := Some shifted.(i);
              if q && not p then c2 := Some shifted.(i)
            done;
            let c1, c2 =
              match !c1, !c2 with
              | Some c1, Some c2 -> Some c1, Some c2
              | Some c1, None ->
                  let value = ref None in
                  for i = 0 to 3 do
                    if b1 land (1 lsl i) <> 0 && b2 land (1 lsl i) <> 0 then
                      value := Some (normalize (Z.sub shifted.(i) c1))
                  done;
                  Some c1, !value
              | None, Some c2 ->
                  let value = ref None in
                  for i = 0 to 3 do
                    if b1 land (1 lsl i) <> 0 && b2 land (1 lsl i) <> 0 then
                      value := Some (normalize (Z.sub shifted.(i) c2))
                  done;
                  !value, Some c2
              | None, None -> None, None
            in
            (match c1, c2 with
            | Some c1, Some c2 ->
                let valid = ref true in
                for i = 0 to 3 do
                  let value = normalize
                      (Z.add (if b1 land (1 lsl i) <> 0 then c1 else Z.zero)
                         (if b2 land (1 lsl i) <> 0 then c2 else Z.zero)) in
                  if not (Z.equal value shifted.(i)) then valid := false
                done;
                if !valid then (
                  let e1 = synth2 b1 and e2 = synth2 b2 in
                  offer_linear_sum offset [ c1, e1; c2, e2 ];
                  if Z.equal offset Z.zero && Z.equal c1 c2
                     && not (Z.equal c1 Z.zero) then
                    offer (scale c1 (E.binary E.Plus e1 e2));
                  if Z.equal offset Z.zero
                     && Z.equal (normalize (Z.add c1 c2)) Z.zero
                     && not (Z.equal c1 Z.zero) then (
                    offer (scale c1 (E.binary E.Minus e1 e2));
                    offer (scale c2 (E.binary E.Minus e2 e1))))
            | _ -> ()))
          done
        done)
    );
    if not !saw_nonlinear && count <= min 4 !c_normalization_max_atoms
       && Z.equal target.(0) Z.zero && List.length distinct = 4
    then (
      let nonzero = List.filter (fun value -> not (Z.equal value Z.zero)) distinct in
      List.iter
        (fun first ->
          List.iter
            (fun second ->
              if Z.compare first second < 0 then
                let combined = normalize (Z.add first second) in
                if List.mem combined distinct then (
                  let first_truth = Array.map
                      (fun value -> Z.equal value first || Z.equal value combined) target
                  and second_truth = Array.map
                      (fun value -> Z.equal value second || Z.equal value combined) target in
                  match
                    boolean_candidates first_truth
                    |> List.sort (fun left right -> Int.compare (cost left) (cost right)),
                    boolean_candidates second_truth
                    |> List.sort (fun left right -> Int.compare (cost left) (cost right))
                  with
                  | first_boolean :: _, second_boolean :: _ ->
                      offer
                        (E.binary E.Plus (scale first first_boolean)
                           (scale second second_boolean))
                  | _ -> ()))
            nonzero)
        nonzero);
    let affine candidate form =
      check_timeout ();
      let values = table form in
      let difference index = normalize (Z.sub values.(index) values.(0)) in
      let pivot = ref None in
      for index = 1 to Array.length values - 1 do
        if !pivot = None && Z.testbit (difference index) 0 then pivot := Some index
      done;
      match !pivot with
      | None -> ()
      | Some index ->
          let coefficient = normalize
              (Z.mul (Z.sub target.(index) target.(0))
                 (Z.invert (difference index) modulus)) in
          let offset = normalize (Z.sub target.(0) (Z.mul coefficient values.(0))) in
          if Array.for_all Fun.id (Array.mapi (fun i value ->
              Z.equal target.(i) (normalize (Z.add offset (Z.mul coefficient value)))) values)
          then
            let result = scale coefficient candidate in
            offer (if Z.equal offset Z.zero then result
                   else E.binary E.Plus result (constant width offset))
    in
    Array.iteri (fun index value ->
        affine value (Atom index);
        affine (E.unary E.Not value) (Not (Atom index));
        affine (E.unary E.Minus value) (Scale (mask, Atom index))) atoms;
    for i = 0 to count - 1 do
      for j = i + 1 to count - 1 do
        let a = atoms.(i) and b = atoms.(j) in
        let x = Atom i and y = Atom j in
        List.iter (fun (op, form) -> affine (E.binary op a b) form)
          [ E.Plus, Add (x, y); E.And, And (x, y);
            E.Or, Or (x, y); E.Xor, Xor (x, y);
            E.Minus, Sub (x, y) ];
        affine (E.binary E.Minus b a) (Sub (y, x))
      done
    done;
    (* Möbius inversion obtains coefficients of the AND-monomial basis. *)
    let coefficients = Array.copy target in
    for bit = 0 to count - 1 do
      for subset = 0 to Array.length coefficients - 1 do
        if subset land (1 lsl bit) <> 0 then
          coefficients.(subset) <- normalize
              (Z.sub coefficients.(subset) coefficients.(subset lxor (1 lsl bit)))
      done
    done;
    let result = ref
        (if Z.equal coefficients.(0) Z.zero then None
         else Some (constant width coefficients.(0))) in
    for subset = 1 to Array.length coefficients - 1 do
      let coefficient = coefficients.(subset) in
      if not (Z.equal coefficient Z.zero) then (
        let term = ref None in
        Array.iteri (fun index atom ->
            if subset land (1 lsl index) <> 0 then
              term := Some (match !term with None -> atom | Some old -> E.binary E.And old atom)) atoms;
        let term = Option.get !term in
        result := Some (match !result with
          | None -> scale coefficient term
          | Some old when Z.equal coefficient mask -> E.binary E.Minus old term
          | Some old -> E.binary E.Plus old (scale coefficient term)))
    done;
    offer (Option.value !result ~default:(zeros width));
    let signed coefficient =
      let coefficient = normalize coefficient in
      if Z.testbit coefficient (width - 1) then Z.sub coefficient modulus
      else coefficient
    in
    let monomial subset =
      if subset = 0 then constant width Z.one
      else
        Array.to_list atoms
        |> List.mapi (fun index atom -> index, atom)
        |> List.filter_map (fun (index, atom) ->
               if subset land (1 lsl index) = 0 then None else Some atom)
        |> build_balanced E.And
    in
    let buckets = ref [] in
    let add_bucket magnitude positive term =
      let rec merge prefix = function
        | [] ->
            buckets := List.rev_append prefix
                [ magnitude, (if positive then [ term ] else []),
                  (if positive then [] else [ term ]) ]
        | (old, positives, negatives) :: rest when Z.equal old magnitude ->
            buckets := List.rev_append prefix
                ((old,
                  (if positive then term :: positives else positives),
                  (if positive then negatives else term :: negatives)) :: rest)
        | item :: rest -> merge (item :: prefix) rest
      in
      merge [] !buckets
    in
    Array.iteri (fun subset coefficient ->
        let coefficient = signed coefficient in
        if not (Z.equal coefficient Z.zero) then
          add_bucket (Z.abs coefficient) (Z.sign coefficient > 0) (monomial subset))
      coefficients;
    let sum_terms = function
      | [] -> zeros width
      | [ value ] -> value
      | values -> build_balanced E.Plus values
    in
    let grouped =
      List.map
        (fun (magnitude, positives, negatives) ->
          let positive = sum_terms positives and negative = sum_terms negatives in
          let body =
            if negatives = [] then positive
            else if positives = [] then E.unary E.Minus negative
            else E.binary E.Minus positive negative
          in
          scale magnitude body)
        !buckets
    in
    if grouped <> [] then offer (sum_terms grouped);
    let nonzero_signed =
      Array.to_list coefficients |> List.map signed
      |> List.filter (fun value -> not (Z.equal value Z.zero))
    in
    if not (Z.equal coefficients.(0) Z.zero)
       && List.length nonzero_signed <= 4
    then (
      let terms = ref [] in
      Array.iteri (fun subset coefficient ->
          if subset <> 0 && not (Z.equal coefficient Z.zero) then
            terms := (signed coefficient, monomial subset) :: !terms)
        coefficients;
      offer_linear_sum (signed coefficients.(0)) !terms);
    let gcd =
      List.fold_left (fun result value -> Z.gcd result (Z.abs value))
        Z.zero nonzero_signed
    in
    if Z.gt gcd Z.one
       && List.for_all (fun value -> Z.leq (Z.abs value) (Z.of_int 65536)) nonzero_signed
    then (
      let inner_terms = ref [] in
      Array.iteri (fun subset coefficient ->
          let coefficient = signed coefficient in
          if not (Z.equal coefficient Z.zero) then
            inner_terms := scale (normalize (Z.div coefficient gcd)) (monomial subset)
                           :: !inner_terms)
        coefficients;
      if !inner_terms <> [] then offer (scale gcd (sum_terms !inner_terms)));
    let memo = Nodes.create 128 and active = Nodes.create 32 in
    let rec substitute node =
      if Nodes.mem active node then node
      else
        match Nodes.find_opt memo node with
        | Some result -> result
        | None ->
            Nodes.add active node ();
            Fun.protect
              ~finally:(fun () -> Nodes.remove active node)
              (fun () ->
                let result =
                  match Nodes.find_opt replacements node with
                  | Some replacement when not (E.is_equal replacement node) ->
                      substitute replacement
                  | _ ->
                      match node with
                      | E.Unary { f; x; _ } -> E.unary f (substitute x)
                      | E.Binary { f; x; y; _ } ->
                          E.binary f (substitute x) (substitute y)
                      | E.Ite { c; t; e; _ } ->
                          E.ite (substitute c) (substitute t) (substitute e)
                      | value -> value
                in
                Nodes.add memo node result;
                result)
    in
    let rewritten_source = substitute expression
    and ring_edges = List.rev !ring_edges in
    let proposals =
      List.map (fun candidate -> candidate, ring_edges, rewritten_source) !results
    in
    if has_boundary_overlap then
      let sort proposals =
        proposals
        |> List.sort_uniq (fun (left, _, _) (right, _, _) -> E.compare left right)
        |> List.sort (fun (left, _, _) (right, _, _) ->
               let order = Int.compare (cost left) (cost right) in
               if order = 0 then E.compare left right else order)
      in
      let proposals = sort proposals in
      if (match proposals with (candidate, _, _) :: _ -> cost candidate <= 7 | [] -> false)
      then proposals
      else
        let standard =
          linear_candidates_with_rings ~opaque_atoms ~max_atoms ~semantic_bitwise
            ~ring_bridges ~bitwise_stops:false cost expression
        in
        let merged = sort (proposals @ standard) in
        if merged <> [] || not ring_bridges then merged
        else
          linear_candidates_with_rings ~opaque_atoms ~max_atoms ~semantic_bitwise
            ~ring_bridges:false ~bitwise_stops:false cost expression
          |> sort
    else proposals
  with Too_complex ->
    if bitwise_stops then
      let standard =
        linear_candidates_with_rings ~opaque_atoms ~max_atoms ~semantic_bitwise
          ~ring_bridges ~bitwise_stops:false cost expression
      in
      if standard <> [] || not ring_bridges then standard
      else
        linear_candidates_with_rings ~opaque_atoms ~max_atoms ~semantic_bitwise
          ~ring_bridges:false ~bitwise_stops:false cost expression
    else []

let linear_candidates ?opaque_atoms ?max_atoms ?semantic_bitwise cost expression =
  linear_candidates_with_rings ?opaque_atoms ?max_atoms ?semantic_bitwise
    ~ring_bridges:false ~bitwise_stops:false cost expression
  |> List.map (fun (candidate, _, _) -> candidate)

let high_shift_xor_candidate cost expression =
  let width=E.sizeof expression in
  let shifted=function
    |E.Binary { f=E.Lsl;x;y=E.Cst amount;_ }->Some(x,bounded_count width amount)
    |_ ->None in
  let rec flatten=function
    |E.Binary { f=E.Xor;x;y;_ }->flatten x@flatten y|value->[value]in
  let leaves=flatten expression|>Array.of_list and answer=ref None in
  for i=0 to Array.length leaves-1 do for j=i+1 to Array.length leaves-1 do
    if Option.is_none !answer then match shifted leaves.(i),shifted leaves.(j)with
    |Some(base,left),Some(other,right)
      when E.is_equal base other&&left<>right&&max left right+1>=width->
        let coefficient=Z.add(Z.shift_left Z.one left)(Z.shift_left Z.one right)in
        let combined=E.binary E.Mul(constant width coefficient)base in
        let remaining=Array.to_list leaves|>List.mapi(fun index value->index,value)
          |>List.filter_map(fun(index,value)->if index=i||index=j then None else Some value)in
        let candidate=match combined::remaining with
          |[value]->value|values->build_balanced E.Xor values in
        if cost candidate<cost expression then answer:=Some candidate
    |_ ->()
  done done;!answer

let boolean_overlap_sum_candidate cost expression =
  let parts operation=function
    |E.Binary { f;x;y;_ }when f=operation->[x,y;y,x]|_->[]in
  let same_pair left right=List.exists(fun(a,b)->
    List.exists(fun(c,d)->E.is_equal a c&&E.is_equal b d)(right))left in
  let candidate=match expression with
    |E.Binary { f=E.Plus;x;y;_ }->
        if same_pair(parts E.And x)(parts E.Or y)||same_pair(parts E.And y)(parts E.Or x)
        then let a,b=List.hd(if parts E.And x<>[]then parts E.And x else parts E.And y)in Some(E.binary E.Plus a b)
        else if same_pair(parts E.And x)(parts E.Xor y)||same_pair(parts E.And y)(parts E.Xor x)
        then let a,b=List.hd(if parts E.And x<>[]then parts E.And x else parts E.And y)in Some(E.binary E.Or a b)
        else None
    |E.Binary { f=E.Minus;x;y;_ }when same_pair(parts E.Or x)(parts E.And y)->
        let a,b=List.hd(parts E.Or x)in Some(E.binary E.Xor a b)
    |_ ->None in
  match candidate with Some value when cost value<cost expression->Some(value,[expression,value])|_->None

let semilinear_masked_complement_sum_candidate cost expression =
  let rec signed positive result=function
    |E.Binary { f=E.Plus;x;y;_ }->signed positive(signed positive result x)y
    |E.Binary { f=E.Minus;x;y;_ }->signed(not positive)(signed positive result x)y
    |E.Unary { f=E.Minus;x;_ }->signed(not positive)result x
    |value->(positive,value)::result in
  let and_parts=function E.Binary { f=E.And;x;y;_ }->[x,y;y,x]|_->[]in
  let xor_parts=function E.Binary { f=E.Xor;x;y;_ }->[x,y;y,x]|_->[]in
  let terms=signed true[]expression in
  let complements=terms|>List.filter_map(function
    |true,(E.Unary { f=E.Not;x=m;_ }as complement)->Some(m,complement)
    |true,(E.Cst value as complement)->
        let width=Bitvector.size_of value in
        let mask=Z.pred(Z.shift_left Z.one width)in
        Some(constant width(Z.logand(Z.lognot(Bitvector.value_of value))mask),complement)
    |_ ->None)in
  let answer=List.find_map(fun(m,complement)->
    let positives=terms|>List.filter_map(function
      |true,value->and_parts value|>List.find_map(fun(mm,a)->if E.is_equal m mm then Some a else None)
      |_ ->None)in
    List.find_map(fun a->
      terms|>List.find_map(function
        |false,value->and_parts value|>List.find_map(fun(mask,payload)->
          if E.is_equal mask complement then
            xor_parts payload|>List.find_map(fun(aa,b)->if E.is_equal a aa then Some b else None)
          else None)
        |_ ->None)
      |>Option.map(fun b->E.unary E.Not(E.binary E.Xor a(E.binary E.Or m b))))positives)complements in
  match answer with Some candidate when cost candidate<cost expression->Some(candidate,[expression,candidate])|_->None

let arithmetic_mux_candidate cost expression =
  let rec signed positive result = function
    |E.Binary { f=E.Plus;x;y;_ }->signed positive(signed positive result x)y
    |E.Binary { f=E.Minus;x;y;_ }->signed(not positive)(signed positive result x)y
    |E.Unary { f=E.Minus;x;_ }->signed(not positive)result x
    |value->(positive,value)::result
  in
  let terms=signed true[]expression in
  if List.length terms<>3 then None else
  let and_parts=function
    |E.Binary { f=E.And;x;y;_ }->[x,y;y,x]|_->[] in
  let positives=List.filter_map(fun(sign,value)->if sign then Some value else None)terms
  and negatives=List.filter_map(fun(sign,value)->if sign then None else Some value)terms in
  let answers=List.concat_map(fun base->List.concat_map(fun masked_a->
    List.concat_map(fun(m,a)->List.concat_map(fun masked_b->
      and_parts masked_b|>List.filter_map(fun(mm,b)->
        if E.is_equal m mm&&E.is_equal base b then
          let candidate=E.binary E.Xor(E.binary E.And(E.binary E.Xor a b)m)b in
          if cost candidate<cost expression then Some candidate else None
        else None))negatives)(and_parts masked_a))positives)positives in
  match answers|>List.sort_uniq E.compare
    |>List.sort(fun a b->Int.compare(cost a)(cost b))with
  |candidate::_->Some(candidate,[expression,candidate])|[]->None

let shannon_davio_linear_candidate cost expression =
  let expression_cost=cost expression in
  let variable_count=List.length(Sample_evaluator.variables_of_expr expression)in
  if expression_cost<16 || expression_cost>512
     || variable_count<4 || variable_count>8
     ||(match expression with E.Binary { f=E.Mul;_ }->true|_->false)
  then None else
  let rec has_nonlinear_mul=function
    |E.Binary { f=E.Mul;x;y;_ }->
        (Option.is_none(constant_value x)&&Option.is_none(constant_value y))
        ||has_nonlinear_mul x||has_nonlinear_mul y
    |E.Unary { x;_ }->has_nonlinear_mul x
    |E.Binary { x;y;_ }->has_nonlinear_mul x||has_nonlinear_mul y
    |E.Ite { c;t;e;_ }->has_nonlinear_mul c||has_nonlinear_mul t||has_nonlinear_mul e
    |_ ->false in
  let rec pure_bitwise=function
    |E.Var _->true
    |E.Cst value->Bitvector.is_zeros value||Bitvector.is_fill value
    |E.Unary { f=E.Not;x;_ }->pure_bitwise x
    |E.Binary { f=(E.And|E.Or|E.Xor);x;y;_ }->pure_bitwise x&&pure_bitwise y
    |_ ->false
  in
  let direct=linear_candidates_with_rings ~max_atoms:8 ~semantic_bitwise:true cost expression
    |>List.filter_map(fun(candidate,rings,source)->
      if cost candidate<expression_cost&&not(rings<>[]&&has_nonlinear_mul source)then
        Some(candidate,rings,[source,candidate])else None)in
  let rec signed positive result=function
    |E.Binary { f=E.Plus;x;y;_ }->signed positive(signed positive result x)y
    |E.Binary { f=E.Minus;x;y;_ }->signed(not positive)(signed positive result x)y
    |E.Unary { f=E.Minus;x;_ }->signed(not positive)result x
    |value->(positive,value)::result
  in
  let terms=signed true[]expression in
  let signed_expr(sign,value)=if sign then value else E.unary E.Minus value in
  let holdouts=if direct<>[]||List.length terms<2 then[]else
    terms|>List.mapi(fun index held->index,held)
    |>List.filter_map(fun(index,((_,held_body)as held))->
      if cost held_body>4 then None else
      let rest=terms|>List.mapi(fun i value->i,value)
        |>List.filter_map(fun(i,value)->if i=index then None else Some(signed_expr value))in
      if rest=[] then None else
      let rest_expression=build_balanced E.Plus rest in
      linear_candidates_with_rings ~max_atoms:8 ~semantic_bitwise:true cost rest_expression
      |>List.filter_map(fun(boolean,rings,source)->if not(pure_bitwise boolean)then None else
        let held_expression=signed_expr held in
        let candidate=E.binary E.Plus boolean held_expression in
        if cost candidate>=expression_cost then None else
        let regrouped=E.binary E.Plus rest_expression held_expression in
        Some(candidate,(expression,regrouped)::rings,[source,boolean]))
      |>List.sort(fun(a,_,_)(b,_,_)->Int.compare(cost a)(cost b))
      |>function head::_->Some head|[]->None)in
  (direct@holdouts)|>List.sort(fun(a,_,_)(b,_,_)->Int.compare(cost a)(cost b))
  |>function head::_->Some head|[]->None

let is_semantically_bitwise cost expression =
  let memo = Nodes.create 32 in
  let rec pure node =
    match Nodes.find_opt memo node with
    | Some result -> result
    | None ->
        let result =
          match node with
          | E.Var _ -> true
          | E.Cst value -> Bitvector.is_zeros value || Bitvector.is_fill value
          | E.Unary { f = E.Not; x; _ } -> pure x
          | E.Binary { f = (E.And | E.Or | E.Xor); x; y; _ } ->
              pure x && pure y
          | _ -> false
        in
        Nodes.add memo node result;
        result
  in
  linear_candidates ~max_atoms:6 ~semantic_bitwise:true cost expression
  |> List.filter pure
  |> List.sort (fun left right -> Int.compare (cost left) (cost right))
  |> function candidate :: _ -> Some candidate | [] -> None
