(lang dune 3.14)

(using menhir 3.0)

(name mrtccsl)

(generate_opam_files true)

(source
 (github PaulRaUnite/mrtccsl))

(authors "Pavlo Tokariev")

(maintainers "Pavlo Tokariev")

(license APACHE-2.0)

(documentation https://paulraunite.github.io/mrtccsl/mrtccsl/index.html)

(version 0.5.0)

(package
 (name mrtccsl)
 (synopsis "A collection of tools implementing MRTCCSL")
 (description
  "MRTCCSL stands for Modular Real-Time Clock Constraint Specification Language. It is an extension to CCSL that is used to describe events and their relations in a system. In this project we provide simulator and partial analysis of such specifications implementing real-time and module extentions.")
 (depends
  (ocaml
   (>= 5.5.2))
  (dune :with-build)
  (menhir
   (= 20260209))
  (ppx_sexp_conv
   (and
    (>= v0.17.0)
    (< v0.18.0)))
  (uuseg
   (>= 16.0.0))
  (uutf
   (>= 1.0.3))
  (ppx_assert
   (and
    (>= v0.17.0)
    (< v0.18.0)))
  (ppx_inline_test
   (and
    (>= v0.17.0)
    (< v0.18.0)))
  (ppx_compare
   (and
    (>= v0.17.0)
    (< v0.18.0)))
  (zarith
   (= 1.14))
  vpl-core
  (ocamlgraph
   (= 2.2.0))
  (ocolor
   (>= 1.3.1))
  (containers
   (>= 3.0.0))
  (alcotest
   (and
    (= 1.9.1)
    :with-test))
  (domainslib
   (>= 0.5))
  (sexplib
   (and
    (>= v0.17)
    (< v0.18.0)))
  (ppx_deriving
   (>= 6.0.3))
  (owl
   (>= 1.2))
  bitvectorset
  (cmdliner
   (= 2.1.0))
  dune-build-info
  (csv
   (= 2.4))
  (gbddml
   (= 2.71.15))
  (mtime
   (and
    (= 2.1.0)
    :with-test))
  (unionFind
   (= 20260226))
  (mlgmpidl
   (= 1.3.0))
  (sek
   (= 20260619)))
 (tags
  (simulation
   "model checking"
   "abstract interpretation"
   "induction"
   "real-time"
   "logical clock"
   "dsl")))

; See the complete stanza docs at https://dune.readthedocs.io/en/stable/dune-files.html#dune-project
