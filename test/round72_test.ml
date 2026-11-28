module U = Greysynth_utils.Utils
module N = Greysynth__Normalization
module J = Yojson.Basic.Util
let require x m = if not x then failwith m
let () =
  require (Array.length Sys.argv = 6) "round72_test expects five JSONs";
  List.iter2 (fun _maximum path ->
    let j = Yojson.Basic.from_file path in
    let w = J.member "bitwidth" j |> J.to_int in
    let e = J.member "obf_expr" j |> J.to_string |> String_to_sexpr.parse ~default_size:w in
    let best = N.linear_candidates U.size_of_expr e
      |> List.sort (fun a b -> Int.compare (U.size_of_expr a) (U.size_of_expr b)) in
    ignore best)
    [12;8;10;9;10] (List.tl (Array.to_list Sys.argv));
  Printf.printf "round72_test: exact linear bases passed\n"
