# Changelog

## [unreleased]

### Changed

- *(release)* Started using common-changelog format and more consistent versioning
- Cleanup and simplification of `naive` MRTCCSL simulation backend
- Strategy is now mostly common between backends
- Probability and numerical constraint definitions are simplified
- Wall-test correctness test is generalized for all backends

### Added


- MRTCCSL specifications now accept histograms for duration-valued variables
    - Supported by all simulations
- Implement Symbolic MRTCCSL backend
    - Definition of the language in terms of Symbolic Transition Systems
    - Solving of the constraints using BDD
    - Rewriting of the representation to extract the parameters from the traces
- Extend CLI to include
    - `reaction2` : `v2` of reaction time extractor
    - `simulation2` : BDD-based symbolic MRTCCSL specification simulator
    - `compare` : checks a satisfaction of a requirement of the form `P(R <= c) >= p`, where `R` is a response time from a histogram
    - `conform` : checks if the trace conforms to a specification and can extract implicit parameters using the specification definition 
    - `histogram` : auxiliary conversion tool between histogram formats (sample frequencies to normalized histogram for now)
    - `view` : allows to visualize specifications as either constraint graph or a transition in Symbolic Transition System definition
- Add additional CLI tools
    - `safety` : checks if reaction times from implementation and simulation of the same system satisfy safety property, i.e. requirements checked on simulation results are always guaranteed in implementation
- Implement several attempts of correct functional chain (FC) semantics
    - `v2` is an implementation based on Petri Net-like communication description and purely OCaml-based post-processing
    - `v3` (unfinished) uses a modified Calculus of Communicating Systems to describe uniformly the various parts of the FC semantics as processes that then can be freely composed
    - `v4` describes the semantics as reactions of the form `(id,i) -> (id, o)*`, allowing to specify all parts uniformly
- Add `common` library
    - Extend `Stdlib`
    - Extend numbers : add `Z`, fixed-point and floating point modules, extend rational and integer modules
    - Add Boolean formula module
    - Add distribution, frequency and histogram related modules
    - Collect common interface module types
    - Improve interval module : better documentation, include common integer interval specialization
    - Minor improvement of statistics and trace modules
- Added tests
    - Bisimulation check between naive and symbolic backends

### Removed

- Initial functional chain extraction implementation : it was not correct with respect to micro order of events in a step


## Fixed

- Rational number now correctly parses decimal format strings
- Real-time delay constraint encoding was wrong in `naive` backend
- Reimplemented microstep randomisation, now event dependencies are correctly enforced
- Order optimization does not fail on edge cases anymore

## [0.4-beta] - 2026-01-05

### Other

- Translation of rational numbers to decimals.

