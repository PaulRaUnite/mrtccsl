open Common
open Mrtccsl
open Prelude
module A = Backend.Naive.Make (String) (Number.Rational)
module NumStrat = Backend.Strategy.Num (Number.Rational) (A.NI)
module LabelStrat = Backend.Strategy.Solution (A.L) (A.NI)
module Trace = Common.Trace.MakeIO (Number.Rational) (A.L)
module Hist = Histogram.Binned (Frequency.ContinuousExact) (Number.Rational)
open Number.Rational

let priority_strategy priorities general_strategy =
  let priorities = A.L.of_list priorities in
  let f candidates =
    let candidates =
      List.stable_sort
        (fun (x, _) (y, _) ->
           Int.neg
           @@ Int.compare
                (A.L.cardinal (A.L.inter x priorities))
                (A.L.cardinal (A.L.inter y priorities)))
        candidates
    in
    let prioritized, rest =
      List.partition (fun (l, _) -> A.L.cardinal (A.L.inter l priorities) > 0) candidates
    in
    if List.is_empty prioritized
    then general_strategy rest
    else general_strategy prioritized
  in
  f
;;

let rec random_exp l r =
  let mean = 400.0 in
  let frac = Owl_stats.exponential_rvs ~lambda:(1.0 /. mean) in
  if Float.compare frac 1000.0 >= 0
  then random_exp l r
  else (
    let frac = frac /. 1000.0 in
    l + ((r - l) * of_float frac))
;;

let random_strat ~rounding_error ~upper_bound =
  LabelStrat.refuse_empty
  @@ LabelStrat.random_label
       (NumStrat.random_leap
          ~upper_bound
          ~ceil:(round_up rounding_error)
          ~floor:(round_down rounding_error)
          ~rand:random_exp)
;;

type 'n config =
  { steps : int
  ; horizon : 'n option
  ; output_dir : string
  ; cores : int
  ; traces : int
  ; rounding_error : 'n
  ; default_upper_bound : 'n
  ; histograms : string option
  }

module Opt = Mrtccsl.Optimization.Order.Make (String)
open Cmdliner
open Cmdliner.Term.Syntax
open Aux

let recommended_cores = Stdlib.Domain.recommended_domain_count ()

let spec_file_arg =
  Arg.(
    required
    (* TODO: make it possible to use stdin (need modifications to parsing and its error reporting) *)
    & pos 0 (some non_dir_file) None
    & info [] ~doc:"Path to specification file." ~docv:"SPEC")
;;

let output_dir_arg =
  Arg.(
    required
    & opt (some string) None
    & info [ "o"; "output" ] ~doc:"Path to output directory." ~docv:"OUT")
;;

let cores_arg =
  Arg.(
    value
    & opt int recommended_cores
    & info
        [ "j"; "num-cores" ]
        ~doc:"Number of cores (>= 1) that are used to generate traces."
        ~docv:"CORES")
;;

let traces_arg =
  Arg.(
    value
    & opt int 1
    & info
        [ "t"; "traces" ]
        ~doc:"Number of traces (>= 1) to be generated."
        ~docv:"TRACES")
;;

let horizon_arg =
  Arg.(
    value
    & opt (some string) None
    & info
        [ "h"; "horizon" ]
        ~doc:
          "Maximum value in real-time that the simulation can reach. Has to be positive \
           non-null decimal number (any precision)."
        ~absent:"The trace is only limited by number of $(i,STEPS)."
        ~docv:"HORIZON")
;;

let default_upper_bound_arg =
  Arg.(
    value
    & opt (some string) None
    & info
        [ "u"; "upper_bound" ]
        ~doc:
          "The upper bound for unbound intervals of real-time used to generate \
           timestamps in the default strategy."
        ~absent:
          "Default value is 1000 converted to the engine's numbering (currently only \
           rationals)"
        ~docv:"UPPER_BOUND")
;;

let rounding_error_arg =
  Arg.(
    value
    & opt (some string) None
    & info
        [ "e"; "round_error" ]
        ~doc:"The value to which the solving engine may try to convert inequality bounds."
        ~absent:
          "Default value is 1/1000 converted to the engine's numbering (currently only \
           rationals)"
        ~docv:"ROUND_ERROR")
;;

let steps_arg =
  Arg.(
    value
    & opt int 100_000
    & info
        [ "s"; "steps" ]
        ~doc:"Maximum number (>= 0) of steps in a trace."
        ~docv:"STEPS")
;;

let histograms_arg =
  Arg.(
    value
    & opt (some string) None
    & info [ "hist" ] ~doc:"Path to directory with histograms." ~docv:"HIST")
;;

let verify_config config =
  if config.cores < 1
  then
    failwithf
      "invalid value %i of CORES variable: has to be bigger or equal to one"
      config.cores
  else (
    match config.horizon with
    | Some horizon when Number.Rational.less_eq horizon Number.Rational.zero ->
      failwithf
        "invalid value %s of HORIZON variable: has to be positive non-zero decimal number"
        (Number.Rational.to_string horizon)
    | _ ->
      ();
      if config.steps < 0
      then
        failwithf
          "invalid value %i of STEPS variable: has to be non-negative integer"
          config.steps)
;;

let generate_trace ~config clocks env i =
  let strategy =
    random_strat
      ~rounding_error:config.rounding_error
      ~upper_bound:config.default_upper_bound
  in
  let trace = A.gen_trace ~debug:false strategy env |> Trace.take ~steps:config.steps in
  let trace, was_cut =
    match config.horizon with
    | Some horizon -> Trace.until ~horizon trace
    | None -> trace, ref false
  in
  let size = ref 0 in
  let monitor_size i x =
    size := Int.succ i;
    x
  in
  let trace = Seq.mapi monitor_size trace in
  let basename = Printf.sprintf "%s/%i" config.output_dir i in
  let _ =
    Sys.write_file ~filename:(Printf.sprintf "%s.trace" basename) (fun ch ->
      Trace.CSV.write ch clocks trace)
  in
  let deadlocked = if !was_cut then false else !size < config.steps in
  Printf.printf "deadlocked: %b, was_cut: %b, size: %i\n" deadlocked !was_cut !size;
  if deadlocked
  then (
    print_endline @@ A.sim_to_string env;
    flush stdout)
;;

let load_histogram_rvs_builder dir ~bounds name resolution =
  let filename = Printf.sprintf "%s/%s.freq" dir name in
  let hist = Hist.CDF.load_int_freq filename resolution in
  let hist =
    Option.map_or
      ~default:hist
      (fun (lower, upper) ->
         Hist.CDF.filter lower upper hist)
      bounds
  in
  Hist.CDF.rvs hist
;;

let simulate ~config m =
  verify_config config;
  let processor =
    if config.cores <> 1
    then (
      let pool =
        Domainslib.Task.setup_pool
          ~num_domains:(Int.min config.cores recommended_cores)
          ()
      in
      fun f ->
        Domainslib.Task.run pool (fun _ ->
          Domainslib.Task.parallel_for_reduce
            ~chunk_size:1
            ~start:0
            ~finish:(Int.pred config.traces)
            ~body:(fun v -> [ f v ])
            pool
            List.append
            []))
    else
      fun f ->
        Iter.int_range ~start:0 ~stop:(Int.pred config.traces)
        |> Iter.map f
        |> Iter.fold (Fun.flip List.cons) []
  in
  let _ = Random.self_init () in
  let spec = Mrtccsl.CCSL.Language.Module.flatten m in
  let spec = Opt.optimize spec in
  let clocks = CCSL.Language.Specification.clocks spec in
  let _ = print_endline config.output_dir in
  let _ = Sys.create_dir config.output_dir in
  let _ =
    print_endline
      (CCSL.Language.Specification.show
         Format.pp_print_string
         Format.pp_print_string
         Format.pp_print_string
         Format.pp_print_string
         Format.pp_print_string
         (fun state v ->
            let s = to_string v in
            Format.pp_print_string state s)
         spec)
  in
  let load_histogram_rvs = Option.map load_histogram_rvs_builder config.histograms in
  let simulations =
    Array.init config.traces (fun _ -> A.sim_of_spec ~debug:false ?load_histogram_rvs spec)
  in
  ignore @@ processor @@ fun i -> generate_trace ~config clocks simulations.(i) i
;;

let cmd =
  Cmd.v
    (Cmd.info
       "simulate"
       ~version
       ~doc:"Simulate a CCSL+ specification using \"naive\" backend.")
  @@ Term.ret
  @@ let+ specification = spec_file_arg
     and+ output_dir = output_dir_arg
     and+ cores = cores_arg
     and+ horizon = horizon_arg
     and+ steps = steps_arg
     and+ traces = traces_arg
     and+ default_upper_bound = default_upper_bound_arg
     and+ rounding_error = rounding_error_arg
     and+ histograms = histograms_arg in
     let _, m = Mrtccslparsing.load_with_string specification Format.err_formatter in
     let horizon = Option.map Number.Rational.of_decimal_string horizon in
     let default_upper_bound =
       Option.map_or
         ~default:(of_int 1000)
         Number.Rational.of_decimal_string
         default_upper_bound
     in
     let rounding_error =
       Option.map_or
         ~default:(of_frac 1 1000)
         Number.Rational.of_decimal_string
         rounding_error
     in
     let config =
       { cores
       ; output_dir
       ; horizon
       ; steps
       ; traces
       ; default_upper_bound
       ; rounding_error
       ; histograms
       }
     in
     `Ok (Ok (simulate ~config m))
;;

let main () = Cmd.eval_result cmd
