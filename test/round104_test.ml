module E=Libterm.Sexpr.Expr
module U=Greysynth_utils.Utils
module C=Greysynth__Config
module R=Greysynth__Rewrite
module N=Greysynth__Normalization
module P=Rewrite_proof
module J=Yojson.Basic.Util
let require value message=if not value then failwith message
let v name width=E.var name width name
let c width value=E.constant(Bitvector.of_int~size:width value)
let setup original=C.reset_defaults();C.evaluator:=Sample_evaluator.make
  ~variables:(Sample_evaluator.variables_of_expr original)~seed:104 128;
  C.g_total_timeout:=0.;C.g_has_timedout:=false;
  C.c_reject_non_equiv_simplifications:=true;R.reset~original();R.start_recording original
let accept original candidate equalities linear rings=
  setup original;
  let accepted=R.accepts_compositional~pass:"round104"~equalities
    ~linear_mba_equalities:linear~ring_equalities:rings original candidate in
  if not accepted then (
    let builder=P.create original in
    List.iter(fun(l,r)->P.record builder~pass:"debug"l r)equalities;
    List.iter(fun(l,r)->P.record_linear_mba builder~pass:"debug"l r)linear;
    List.iter(fun(l,r)->P.record_ring builder~pass:"debug"l r)rings;
    let report=P.verify~timeouts:[1.;5.]~original~candidate(P.finish builder candidate)in
    failwith("producer:"^Yojson.Basic.to_string report));
  let certificate=P.finish(Option.get!(R.journal))candidate in
  let report=P.verify~timeouts:[1.;5.]~original~candidate certificate in
  require(J.member"verification"report=`String"proved_compositional")"replay"
let test width=
  let x=v"r104_x"width and h=v"r104_h"width and a=v"r104_a"width
  and b=v"r104_b"width in
  let k=max 1(width/2)in
  let ideal=E.binary E.Lsl h(c width k)in
  let mask=N.top_mask width k in
  let masked value=E.binary E.And mask value in
  let expression=E.binary E.Minus(masked x)(masked(E.binary E.Plus x ideal))in
  let candidate,equalities,linear,rings=match N.high_mask_ideal_cancel_candidate U.size_of_expr expression with
    |Some value->value|None->failwith"high-mask"in
  accept expression candidate equalities linear rings;
  let shared=E.binary E.Lsl h(c width k)in
  let p=v"r104_p"width in
  let complement=E.unary E.Minus a in
  let factored=E.binary E.Plus(E.binary E.Mul(E.binary E.Plus p shared)a)
      (E.binary E.Mul shared complement)in
  let candidate,linear,semilinear,rings=match N.ideal_complement_factor_candidate U.size_of_expr factored with
    |Some value->value|None->failwith"ideal-complement"in
  setup factored;
  require(R.accepts_compositional~pass:"round104-semilinear"~equalities:[]
    ~linear_mba_equalities:linear~semilinear_mba_equalities:semilinear
    ~ring_equalities:rings factored candidate)"semilinear producer";
  let certificate=P.finish(Option.get!(R.journal))candidate in
  require(J.member"verification"(P.verify~timeouts:[1.;5.]~original:factored
    ~candidate certificate)=`String"proved_compositional")"semilinear replay";
  let low=E.unary(E.Uext(width-k))(E.restrict~lo:0~hi:(k-1)b)in
  let delta=E.binary E.Minus(E.binary E.Xor ideal b)low in
  require(N.low_zero_bits delta>=k)"low-slice valuation";
  let product=E.binary E.Mul delta delta in
  let candidate,equalities,rings=match N.low_zero_algebra_candidate U.size_of_expr product with
    |Some value->value|None->failwith"nilpotent"in
  accept product candidate equalities[]rings;
  let unsafe=E.binary E.And mask(E.binary E.Minus ideal x)in
  require(N.high_mask_ideal_cancel_candidate U.size_of_expr unsafe=None)"borrow negative";
  let shallow=max 1(k-1)in
  let nonnilpotent=E.binary E.Mul(E.binary E.Lsl a(c width shallow))
      (E.binary E.Lsl b(c width shallow))in
  if shallow+shallow<width then
    require(N.low_zero_algebra_candidate U.size_of_expr nonnilpotent=None)
      "non-nilpotent negative"
let ()=List.iter test[8;16;32;64];Printf.printf"round104_test: high masks and nilpotent ideals replayed\n"
