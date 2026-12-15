open Cmdliner
open Cmdliner.Term.Syntax
open Aux
open Common
open Prelude
open Number

let input_arg =
  Arg.(
    required
    & opt (some non_dir_file) None
    & info [ "i"; "input" ] ~doc:"Path to input histogram." ~docv:"INPUT")
;;

let output_arg =
  Arg.(
    required
    & opt (some string) None
    & info [ "o"; "output" ] ~doc:"Path to output histogram." ~docv:"OUTPUT")
;;

(* 
let in_freq_column_arg =
  Arg.(
    value
    & opt (some string) None
    & info
        [ "in-column" ]
        ~doc:"Column name that indicates frequency/probability in input."
        ~docv:"IN_COL")
;;

let out_freq_column_arg =
  Arg.(
    value
    & opt (some string) None
    & info
        [ "out-column" ]
        ~doc:"Column name that indicates frequency/probability in output."
        ~docv:"OUT_COL")
;;

let convert_to_int_freq =
  let man =
    [ `S Manpage.s_description
    ; `P "$(cmd) converts decimal probability into integer frequency"
    ]
  in
  Cmd.v
    (Cmd.info "reaction" ~version ~doc:"Convert probability into integer frequency" ~man)
  @@ Term.ret
  @@ let+ input = input_arg
     and+ output = output_arg
     and+ in_column = in_freq_column_arg
     and+ out_column = out_freq_column_arg in
     let in_column = Option.value ~default:"total" in_column in
     let out_column = Option.value ~default:"frequency" out_column in
     let csv = Csv.of_channel ~has_header:true (open_in input) in
     let header = Csv.Rows.header csv in
     if not @@ List.mem in_column header
     then failwithf "column %s not found in the header" in_column
     else (
       Csv.Rows.fold_left ~f:(fun row -> let  Csv.Row.find in_column) csv;
       `Ok (Ok ()))
;; *)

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

let convert_to_dec_freq =
  let man =
    [ `S Manpage.s_description
    ; `P "$(cmd) converts integer frequencies to decimal probability"
    ]
  in
  Cmd.v
    (Cmd.info
       "to_prob"
       ~version
       ~doc:"Convert integer frequency into decimal (normalized) probability"
       ~man)
  @@ Term.ret
  @@ let+ input = input_arg
     and+ output = output_arg
     and+ resolution = resolution_arg in
     let module H = Histogram.Binned (Frequency.ContinuousExact) (Rational) in
     let hist = H.load_int_freq resolution (open_in input) in
     let seq = H.to_prob_seq hist in
     let file = open_out output in
     Printf.fprintf file "bin,total\n";
     Seq.iter
       (fun ((bin, _), freq) ->
          Printf.fprintf file "%s,%s\n" (Rational.to_string bin) (Rational.to_string freq))
       seq;
     `Ok (Ok ())
;;

let convert_histogram =
  let default = Term.(ret (const (`Help (`Pager, Some "histogram convert")))) in
  Cmd.(
    group ~default (info ~doc:"Converts histograms." "convert") [ convert_to_dec_freq ])
;;

let cmd : (unit, string) result Cmd.t =
  let default = Term.(ret (const (`Help (`Pager, Some "histogram")))) in
  Cmd.(
    group
      ~default
      (info ~doc:"Operations on histograms." "histogram")
      [ convert_histogram ])
;;
