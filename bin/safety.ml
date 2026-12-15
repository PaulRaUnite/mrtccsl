open Cmdliner
open Cmdliner.Term.Syntax
open Aux

let sim_hist_arg =
  Arg.(
    required
    & pos 0 (some non_dir_file) None
    & info [] ~doc:"Simulation histogram" ~docv:"SIM")
;;

let impl_hist_arg =
  Arg.(
    required
    & pos 1 (some non_dir_file) None
    & info [] ~doc:"Implementation histogram" ~docv:"IMPL")
;;

let resolution_arg =
  Arg.(
    required
    & opt (some rational) None
    & info
        [ "r"; "resolution" ]
        ~doc:
          "Histogram resolution written into a modified specification, indicated by \
           $(MODIFIED_HIST)."
        ~docv:"RESOLUTION")
;;

let output_arg =
  Arg.(
    required
    & opt (some string) None
    & info [ "o"; "output" ] ~doc:"Path to output histogram." ~docv:"OUT")
;;

open Common
open Prelude

module F = struct
  include Frequency.ContinuousDecimal

  let bin_column_name = "bin"
  let frequency_column_name = "total"
end

open Number
module H = Histogram.Binned (F) (Rational)
module Support = Map.Make (Rational)

let to_support hist =
  Support.of_seq (Seq.map (fun ((bin, _), freq) -> bin, freq) (H.to_seq hist))
;;

let range support = fst @@ Support.min_binding support, fst @@ Support.max_binding support

let cdf ~range ~left ~resolution support =
  let total = Support.fold (fun _ freq total -> total + freq) support 0 in
  let arr = Array.make range Rational.zero in
  let cdf = ref 0 in
  for i = 0 to Int.pred range do
    let bin = Rational.((resolution * of_int i) + left) in
    let local_cdf = !cdf + Support.value ~default:0 bin support in
    cdf := local_cdf;
    let prob = Rational.of_pair (local_cdf, total) in
    Array.set arr i prob
  done;
  arr
;;

let totally_safe impl candidate =
  Array.for_all2 (fun f_impl f_cand -> f_impl >= f_cand) impl candidate
;;

let find_safe_shift ~resolution ~cutoff impl sim =
  let len = Array.length sim in
  let until = len / 2 in
  let rec search j =
    let before_cutoff = ref Rational.zero in
    let cutoff_pos = ref 0 in
    let candidate =
      Array.init len (fun i ->
        let index = i - j in
        let prob = if index <= 0 then Rational.zero else Array.get sim index in
        if Rational.(prob <= cutoff)
        then (
          before_cutoff := prob;
          cutoff_pos := index;
          prob)
        else !before_cutoff)
    in
    if totally_safe impl candidate
    then j, !cutoff_pos, candidate
    else if j >= until
    then failwith "cannot find safe shift"
    else search (Int.succ j)
  in
  let shift, pos, candidate = search 0 in
  Rational.(resolution * of_int shift), Rational.(resolution * of_int pos), candidate
;;

let compute_safety ~left ~resolution (sim, sim_mean, sim_dev) impl output =
  let cutoff999 = Rational.of_frac 999 1000 in
  let shift999, cutoff999, cand999 =
    find_safe_shift ~cutoff:cutoff999 ~resolution impl sim
  in
  let shift100, cutoff100, cand100 =
    find_safe_shift ~cutoff:Rational.one ~resolution impl sim
  in
  print_endline "mean,dev,99.9shift,99.9frac,100shift,100frac";
  Printf.printf
    "%s,%s,%s,%s,%s,%s\n"
    (Rational.to_string sim_mean)
    (Rational.to_string sim_dev)
    (Rational.to_string shift999)
    Rational.(to_string (shift999 / sim_dev))
    (Rational.to_string shift100)
    Rational.(to_string (shift100 / sim_dev));
  Printf.fprintf
    output
    "bin,threshold,Fi-Fs,min,sim+%s,sim+%s,sim,impl\n"
    (Rational.to_string shift999)
    (Rational.to_string shift100);
  Array.iteri2
    (fun i f_sim f_impl ->
       let open Rational in
       let open Operators in
       let bin = left + (of_int i * resolution) in
       let comp = f_impl - f_sim in
       let min = min f_impl f_sim in
       let threshold = if f_impl >= f_sim then one else zero in
       let cand999 = Array.get cand999 i in
       (* let th999 = if f_impl >= cand999 then one else zero in *)
       let cand100 = Array.get cand100 i in
       (* let th100 = if f_impl >= cand100 then one else zero in *)
       Printf.fprintf
         output
         "%s,%s,%s,%s,%s,%s,%s,%s\n"
         (Rational.to_string bin)
         (Rational.to_string threshold)
         (Rational.to_string comp)
         (Rational.to_string min)
         (* (Rational.to_string th999) *)
         (Rational.to_string cand999)
         (* (Rational.to_string th100) *)
         (Rational.to_string cand100)
         (Rational.to_string f_sim)
         (Rational.to_string f_impl))
    sim
    impl
;;

let do_cmd ~sim_path ~impl_path ~resolution ~output =
  let sim_hist = H.load_rat_freq resolution (open_in sim_path) in
  let sim_mean = Frequency.mean (module F) (module F.STDN) (H.freqs sim_hist) in
  let sim_std =
    Frequency.std (module F) (module F.STDN) ~mean:sim_mean (H.freqs sim_hist)
  in
  let sim = to_support @@ sim_hist in
  let impl_hist = H.load_rat_freq resolution (open_in impl_path) in
  let impl = to_support @@ impl_hist in
  let sim_left, sim_right = range sim
  and impl_left, impl_right = range impl in
  let left = Rational.(min sim_left impl_left - resolution)
  and right = Rational.max sim_right impl_right in
  let range = (2 * Rational.(to_int @@ ((right - left) / resolution))) + 2 in
  let sim_cdf = cdf ~range ~resolution ~left sim
  and impl_cdf = cdf ~range ~resolution ~left impl in
  let output = open_out output in
  compute_safety ~left ~resolution (sim_cdf, sim_mean, sim_std) impl_cdf output
;;

let cmd =
  let man =
    [ `S Manpage.s_description
    ; `P "$(cmd) computes safety/trust in the simulation results."
    ]
  in
  Cmd.v
    (Cmd.info
       "safety"
       ~version
       ~doc:"Compute reaction times of traces using functional chain specification"
       ~man)
  @@ Term.ret
  @@
  let+ sim_path = sim_hist_arg
  and+ impl_path = impl_hist_arg
  and+ resolution = resolution_arg
  and+ output = output_arg in
  `Ok (Ok (do_cmd ~sim_path ~impl_path ~resolution ~output))
;;

let main () = Cmd.eval_result cmd
let () = if !Sys.interactive then () else exit (main ())
