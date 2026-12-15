open Cmdliner
open Aux

let cmd =
  let default = Term.(ret (const (`Help (`Pager, None)))) in
  Cmd.group
    ~default
    (Cmd.info
       ~version
       "ccsl+"
       ~doc:"Collection of tools for CCSL+ (modular, real-time, probabilistic CCSL).")
    [ Simulate.cmd
    ; Simulate2.cmd
    ; Reaction.cmd
    ; Reaction2.cmd
    ; Reaction_check.cmd
    ; Trace.cmd
    ; Check.cmd
    ; View.cmd
    ; Debug.cmd
    ; Compare.cmd
    ; Conform.cmd
    ; Histogram.cmd
    ]
;;

let main () = Cmd.eval_result cmd
let () = if !Sys.interactive then () else exit (main ())
