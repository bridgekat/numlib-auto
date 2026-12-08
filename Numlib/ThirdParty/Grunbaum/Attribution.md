# Provenance of the Grünbaum proof dependencies

The Prékopa–Leindler and Brunn–Minkowski proofs are by Jonathan Ho and are
distributed under the Apache License 2.0. The local Prékopa–Leindler module
includes the upstream supremum lemmas. The modules use the `MeasureTheory`
namespace and have been updated for this repository's Mathlib version.
[LeanPool source revision](https://github.com/Vilin97/lean-pool/tree/1bd76c49ce846f98a75d9a010799998666d168be/LeanPool/Isoperimetric)

The CDF power estimate is adapted from the probability component of the
OpenAI-authored Grünbaum formalization in `alphaXiv/feige-231f2e0b`.
The local module keeps the CDF and Jensen arguments in the `ProbabilityTheory`
namespace and updates their Mathlib interfaces.
[Grünbaum source revision](https://github.com/alphaXiv/feige-231f2e0b/tree/50b0b2de0940b7f8ebc8c7c9fd628803f4283ba4/Grunbaum)

The original copyright headers accompany the Lean sources. The upstream
Apache License 2.0 accompanies these modules and the upstream attribution
notice is reproduced in the repository's root `NOTICE`.
