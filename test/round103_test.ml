module E = Libterm.Sexpr.Expr
module U = Greysynth_utils.Utils
module C = Greysynth__Config
module R = Greysynth__Rewrite
module N = Greysynth__Normalization
module P = Rewrite_proof
module J = Yojson.Basic.Util

let require condition message = if not condition then failwith message
let var name width = E.var name width name
let zero width = E.constant (Bitvector.zeros width)
let rec balanced operation = function
  | [] -> invalid_arg "balanced"
  | [ value ] -> value
  | values ->
      let count = List.length values / 2 in
      let rec split n acc rest = if n=0 then List.rev acc,rest else
        match rest with head::tail->split(n-1)(head::acc)tail|[]->assert false in
      let left, right = split count [] values in
      E.binary operation (balanced operation left) (balanced operation right)

let setup original =
  C.reset_defaults ();
  C.evaluator := Sample_evaluator.make
      ~variables:(Sample_evaluator.variables_of_expr original) ~seed:103 128;
  C.g_total_timeout := 0.;
  C.g_has_timedout := false;
  C.c_reject_non_equiv_simplifications := true;
  R.reset ~original ();
  R.start_recording original

let proof_index = ref 0
let accept original candidate linear ring =
  incr proof_index;
  setup original;
  require (R.accepts_compositional ~pass:"round103" ~equalities:[]
      ~linear_mba_equalities:linear ~ring_equalities:ring original candidate)
    (Printf.sprintf "Round-103 producer rejected zero-SMT edge %d" !proof_index);
  let certificate = P.finish (Option.get !(R.journal)) candidate in
  let report = P.verify ~timeouts:[ 1.; 5. ] ~original ~candidate certificate in
  require (J.member "verification" report = `String "proved_compositional")
    "Round-103 independent replay failed"

let selector_candidate expression =
  match N.disjoint_mask_selector_candidate U.size_of_expr expression with
  | Some value -> value
  | None -> failwith "missing disjoint-mask selector candidate"

let shannon_candidate expression =
  match N.shannon_davio_linear_candidate U.size_of_expr expression with
  | Some value -> value
  | None -> failwith "missing Shannon/Davio candidate"

let minterm atoms assignment =
  atoms
  |> List.mapi (fun index atom ->
         if assignment land (1 lsl index) = 0 then E.unary E.Not atom else atom)
  |> balanced E.And

let dnf atoms truth width =
  let terms =
    List.init (1 lsl List.length atoms) Fun.id
    |> List.filter truth
    |> List.map (minterm atoms)
  in
  match terms with [] -> zero width | _ -> balanced E.Or terms

let has_arithmetic expression =
  let rec visit = function
    | E.Binary { f = (E.Plus | E.Minus | E.Mul); _ } -> true
    | E.Unary { x; _ } -> visit x
    | E.Binary { x; y; _ } -> visit x || visit y
    | E.Ite { c; t; e; _ } -> visit c || visit t || visit e
    | _ -> false
  in
  visit expression

let test_width width =
  let m = var "r103_m" width and a = var "r103_a" width
  and b = var "r103_b" width and c = var "r103_c" width
  and p = var "r103_p" width and q = var "r103_q" width in
  let ma = E.binary E.And m a in
  let disjoint = E.binary E.Xor
      (E.binary E.Or ma (E.binary E.And (E.unary E.Not m) b)) ma in
  let candidate, linear, ring = selector_candidate disjoint in
  accept disjoint candidate linear ring;

  let sum = E.binary E.Plus a b in
  let arithmetic_mask = E.binary E.Minus (E.unary E.Not a) b in
  let arm = E.binary E.And arithmetic_mask p in
  let arithmetic = E.binary E.Xor
      (E.binary E.Or arm (E.binary E.And sum q)) arm in
  let candidate, linear, ring = selector_candidate arithmetic in
  accept arithmetic candidate linear ring;

  let noise = E.binary E.Xor
      (E.binary E.And c (E.unary E.Not (E.binary E.Xor p q)))
      (E.binary E.And c q) in
  let candidate, linear, ring = selector_candidate noise in
  accept noise candidate linear ring;

  let cube = E.binary E.Xor
      (E.binary E.And (E.binary E.And c m) p)
      (E.binary E.And (E.binary E.And c (E.unary E.Not m)) p) in
  let candidate, linear, ring = selector_candidate cube in
  accept cube candidate linear ring;

  let mux = E.binary E.Plus
      (E.binary E.Minus (E.binary E.And m a) (E.binary E.And m b)) b in
  let mux_candidate, mux_linear = match N.arithmetic_mux_candidate U.size_of_expr mux with
    | Some value -> value | None -> failwith "missing arithmetic mux" in
  accept mux mux_candidate mux_linear [];

  let atoms = List.init 5 (fun index -> var (Printf.sprintf "r103_s%d" index) width) in
  let truth assignment =
    let bit index = assignment land (1 lsl index) <> 0 in
    ((bit 0 && bit 1) <> ((not (bit 0)) && bit 2)) <> (bit 3 && bit 4)
  in
  let encoded = dnf atoms truth width in
  let candidate, ring, linear = shannon_candidate encoded in
  accept encoded candidate linear ring;

  let additive =
    List.init 5 (fun index -> var (Printf.sprintf "r103_n%d" index) width)
    |> fun values -> E.binary E.And (balanced E.Plus values) (List.hd values)
  in
  match N.shannon_davio_linear_candidate U.size_of_expr additive with
  | None -> ()
  | Some (candidate, _, _) ->
      require (has_arithmetic candidate) "carry-bearing sum was incorrectly Boolean-muxed"

let () =
  List.iter test_width [ 8; 16; 32; 64 ];
  Printf.printf "round103_test: disjoint masks and Shannon/Davio replay passed\n"
