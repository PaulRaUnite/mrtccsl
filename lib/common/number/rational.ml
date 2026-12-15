open Prelude
open Sexplib0.Sexp_conv
include Mpqf

include Interface.ExpOrder.Make (struct
    include Mpqf

    let compare = cmp
  end)

include Interface.Number.Operators.Make (struct
    include Mpqf

    let zero = of_int 0
    let one = of_int 1

    (* let div x y =
      if equal y zero then failwith "rational: division by zero" else Mpqf.div x y
    ;; *)
  end)

let minus_one = of_int (-1)

let sexp_of_t x =
  let nom = get_num x in
  let denom = get_den x in
  Sexplib0.Sexp_conv.(sexp_of_pair sexp_of_int sexp_of_int)
    (Mpz.get_int nom, Mpz.get_int denom)
;;

let t_of_sexp sexp =
  let x, y = Sexplib0.Sexp_conv.(pair_of_sexp int_of_sexp int_of_sexp) sexp in
  of_frac x y
;;

let to_fix_point_string ~resolution =
  if resolution < 0
  then raise (Invalid_argument "Q.to_fix_point_string : resolution < 0")
  else (
    let pow_base = Mpz.init () in
    Mpz.ui_pow_ui pow_base 10 resolution;
    let zero_str = Printf.sprintf " 0.%s" @@ String.make resolution '0' in
    fun x ->
      if Mpqf.cmp_int x 0 = 0
      then zero_str
      else (
        let nom, denom = to_mpzf2 x in
        let sign_str =
          match Mpz.sgn nom with
          | 0 -> " "
          | 1 -> "+"
          | -1 -> "-"
          | _ -> raise Unreachable
        in
        let nom = Mpzf.mul (Mpzf.abs nom) pow_base in
        let whole = Mpzf.fdiv_q nom denom in
        let digits = Mpz.to_string whole in
        let len = String.length digits in
        (* Pad with leading zeros if the value is smaller than 1.0 *)
        let missing_whole_digits = Int.sub resolution len in
        if missing_whole_digits >= 0
        then (
          let padded = String.make missing_whole_digits '0' ^ digits in
          Printf.sprintf "%s0.%s" sign_str padded)
        else (
          let split = Int.neg missing_whole_digits in
          Printf.sprintf
            "%s%s.%s"
            sign_str
            (String.sub digits 0 split)
            (String.sub digits split resolution))))
;;

let%test_unit "fix point string" =
  let open Ppx_compare_lib.Builtin in
  [%test_eq: string] (to_fix_point_string ~resolution:9 zero) " 0.000000000";
  [%test_eq: string] (to_fix_point_string ~resolution:3 zero) " 0.000";
  [%test_eq: string] (to_fix_point_string ~resolution:9 (of_frac 1 1000)) "+0.001000000";
  [%test_eq: string]
    (to_fix_point_string ~resolution:9 (of_frac (-3) 1000))
    "-0.003000000";
  [%test_eq: string]
    (to_fix_point_string ~resolution:9 (of_frac 3333333 1000000))
    "+3.333333000"
;;

(*TODO: lossy convertion, but low priority*)
let t_to_string x = Printf.sprintf "%f" (to_float x)
let to_string = t_to_string

let round_up step x y =
  let v = x + step in
  let r = if more_eq v y then (x + y) / of_int 2 else v in
  r
;;

let round_down step x y =
  let v = y - step in
  let r = if less_eq v x then (x + y) / of_int 2 else v in
  r
;;

let random l r =
  let denom = Int.add (Random.int 1000) 1 in
  let nom = Random.int denom in
  let nom = of_int nom
  and denom = of_int denom in
  l + ((r - l) * (nom / denom))
;;

let to_rational = Fun.id
let of_pair (nom, denom) = of_frac nom denom

let of_positive_string s =
  match String.split_on_char '.' s with
  | [ whole; decimal ] ->
    let whole = (of_int << int_of_string) whole in
    let decimal_num = int_of_string decimal in
    let len_after_zero = String.length decimal in
    let decimal = of_frac decimal_num (Int.pow 10 len_after_zero) in
    add whole decimal
  | [ whole ] -> of_int (int_of_string whole)
  | _ -> failwithf "wrong decimal number: %s" s
;;

let of_decimal_string s =
  let negative = String.chop_prefix ~pre:"-" s in
  match negative with
  | Some positive -> neg @@ of_positive_string positive
  | None -> of_positive_string s
;;

let%test_unit "parsing" =
  [%test_eq: t] (of_decimal_string "0.0") zero;
  [%test_eq: t] (of_decimal_string "-0.0") zero;
  [%test_eq: t] (of_decimal_string "1.0") one;
  [%test_eq: t] (of_decimal_string "-1.0") minus_one;
  [%test_eq: t] (of_decimal_string "1.010") (of_frac 101 100);
  [%test_eq: t] (of_decimal_string "-0.010") (of_frac (-1) 100)
;;

let of_float v =
  if Float.is_nan v
  then failwith "cannot represent nan as rational"
  else if Float.is_infinite v
  then failwith "cannot represent infinity as rational"
  else of_float v
;;

let compare_int = Int.compare

(** [modulo_floor x ~divisor] returns [int(x/divisor), int(x/divisor)*divisor, rem(x/divisor)*divisor]*)
let[@inline] modulo_floor x ~divisor : int * t * t =
  let parts = div x divisor in
  let nom = Mpqf.get_num parts
  and denom = Mpqf.get_den parts in
  let whole, rem = Mpzf.fdiv_qr nom denom in
  Mpz.get_int whole, Mpqf.of_mpz whole * divisor, Mpqf.of_mpz2 rem denom * divisor
;;

let%test_unit "correct modulo floor" =
  [%test_eq: int * t * t]
    (modulo_floor (of_int 1) ~divisor:(of_frac 1 2))
    (2, of_int 1, of_int 0);
  [%test_eq: int * t * t]
    (modulo_floor (of_frac 5 4) ~divisor:(of_frac 1 2))
    (2, of_int 1, of_frac 1 4);
  [%test_eq: int * t * t]
    (modulo_floor (of_int (-1)) ~divisor:(of_frac 1 2))
    (-2, of_int (-1), of_int 0);
  [%test_eq: int * t * t]
    (modulo_floor (of_frac (-5) 4) ~divisor:(of_frac 1 2))
    (-3, of_frac (-3) 2, of_frac 1 4)
;;

(** [modulo_ceil x ~divisor] returns [int(x/divisor)+1, (int(x/divisor)+1)*divisor, -rem(x/divisor)*divisor]*)
let[@inline] modulo_ceil x ~divisor : int * t * t =
  let parts = div x divisor in
  let nom = Mpqf.get_num parts
  and denom = Mpqf.get_den parts in
  let whole, rem = Mpzf.cdiv_qr nom denom in
  Mpz.get_int whole, Mpqf.of_mpz whole * divisor, Mpqf.of_mpz2 rem denom * divisor
;;

let%test_unit "correct modulo ceil" =
  [%test_eq: int * t * t]
    (modulo_ceil (of_int 1) ~divisor:(of_frac 1 2))
    (2, of_int 1, of_int 0);
  [%test_eq: int * t * t]
    (modulo_ceil (of_frac 5 4) ~divisor:(of_frac 1 2))
    (3, of_frac 3 2, of_frac (-1) 4);
  [%test_eq: int * t * t]
    (modulo_ceil (of_int (-1)) ~divisor:(of_frac 1 2))
    (-2, of_int (-1), of_int 0);
  [%test_eq: int * t * t]
    (modulo_ceil (of_frac (-5) 4) ~divisor:(of_frac 1 2))
    (-2, of_int (-1), of_frac (-1) 4)
;;

(** [modulo_near x ~divisor] returns closest whole number dividend.*)
let[@inline] modulo_near x ~divisor : int * t * t =
  let divisor = div divisor (of_int 2) in
  let parts = div x divisor in
  let nom = Mpqf.get_num parts
  and denom = Mpqf.get_den parts in
  let whole, rem = Mpzf.fdiv_qr nom denom in
  let whole_int = Mpz.get_int whole in
  let whole_int, rem =
    if whole_int mod 2 = 0
    then Int.div whole_int 2, rem
    else Int.succ (Int.div whole_int 2), Mpzf.neg rem
  in
  whole_int, Mpqf.of_int (Int.mul whole_int 2) * divisor, Mpqf.of_mpz2 rem denom * divisor
;;

let modulo_near x ~divisor =
  if Int.mul (sgn x) (sgn divisor) = -1
  then (
    let whole_int, whole, rem = modulo_near (neg x) ~divisor in
    Int.neg whole_int, neg whole, neg rem)
  else modulo_near x ~divisor
;;

let%test_unit "correct modulo near+" =
  [%test_eq: int * t * t]
    (modulo_near (of_frac 5 4) ~divisor:(of_int 1))
    (1, of_int 1, of_frac 1 4);
  [%test_eq: int * t * t]
    (modulo_near (of_frac 3 4) ~divisor:(of_int 1))
    (1, of_int 1, of_frac (-1) 4);
  [%test_eq: int * t * t]
    (modulo_near (of_frac 7 4) ~divisor:(of_int 1))
    (2, of_int 2, of_frac (-1) 4);
  [%test_eq: int * t * t]
    (modulo_near (of_frac 9 4) ~divisor:(of_int 1))
    (2, of_int 2, of_frac 1 4)
;;

let%test_unit "correct modulo near-" =
  [%test_eq: int * t * t]
    (modulo_near (of_frac (-5) 4) ~divisor:(of_int 1))
    (-1, of_int (-1), of_frac (-1) 4);
  [%test_eq: int * t * t]
    (modulo_near (of_frac (-3) 4) ~divisor:(of_int 1))
    (-1, of_int (-1), of_frac 1 4);
  [%test_eq: int * t * t]
    (modulo_near (of_frac (-7) 4) ~divisor:(of_int 1))
    (-2, of_int (-2), of_frac 1 4);
  [%test_eq: int * t * t]
    (modulo_near (of_frac (-9) 4) ~divisor:(of_int 1))
    (-2, of_int (-2), of_frac (-1) 4)
;;

let round_with modulo bin_size x =
  let _, closest_whole, _ = modulo x ~divisor:bin_size in
  closest_whole
;;

let round_near = round_with modulo_near
let round_floor = round_with modulo_floor
let round_ceil = round_with modulo_ceil
let of_string = of_decimal_string

let to_int n =
  let nom, denom = to_mpzf2 n in
  let result = Mpzf.fdiv_q nom denom in
  Mpz.get_int result
;;

let to_int2 n =
  let nom, denom = to_mpzf2 n in
  Mpz.get_int nom, Mpz.get_int denom
;;

let pp fmt x = Format.pp_print_string fmt (to_string x)

let do_op op l r =
  match op with
  | `Add -> add l r
  | `Sub -> sub l r
  | `Mul -> mul l r
  | `Div -> div l r
;;

let to_exact_string n =
  let num, denom = Mpqf.to_mpzf2 n in
  let num = Mpzf.to_string num
  and denom = Mpzf.to_string denom in
  Printf.sprintf "%s/%s" num denom
;;

let of_exact_string s =
  match String.split_on_char '/' s with
  | [ num; denom ] ->
    let num = Mpzf.of_string num
    and denom = Mpzf.of_string denom in
    Mpqf.of_mpz2 num denom
  | _ -> failwithf "Rational.of_exact_string: expected x/y, got \"%s\"" s
;;
