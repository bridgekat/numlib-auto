# Provenance of the finite-dimensional Brouwer proof

These five modules preserve the MIT-licensed proof for continuous self-maps
of nonempty compact convex subsets of finite-dimensional real normed
spaces. The dependency chain uses the cubical Sperner lemma and a
homeomorphism to the cube in the dimension of the affine span.
The upstream license and file-level provenance accompany the sources.
The formatting and some tactic scripts differ from upstream, to satisfy the linters of this project.
[Upstream revision](https://github.com/harfe/fixed-point-theorems-lean4/tree/93a3eed3364281a9dbf9652bb52356a8db65057c)

The proofs of the cubical Sperner lemma are in `Numlib.ThirdParty.FixedPoint.CubicalSperner`
and `Numlib.ThirdParty.FixedPoint.CubicalSpernerPreparation`. The cube fixed-point theorem and its
extension to compact convex domains are in `Numlib.ThirdParty.FixedPoint`.
These declarations use the namespace `Numlib.FixedPoint`.
