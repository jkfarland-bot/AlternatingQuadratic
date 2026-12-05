module

public import AlternatingQuadratic.Defs
public import AlternatingQuadratic.Core
public import AlternatingQuadratic.Prime
public import AlternatingQuadratic.Composite
public import AlternatingQuadratic.OrbitSums.Defs
public import AlternatingQuadratic.OrbitSums.Basic
public import AlternatingQuadratic.OrbitSums.Orbit
public import AlternatingQuadratic.OrbitSums.Quartic

/-!
# AlternatingQuadratic

Lean 4 formalization of the note "The alternating quadratic floor sum: congruences modulo 4, class numbers, and orbit
sums over subgroups" (doi:10.5281/zenodo.24796053).

* `AlternatingQuadratic.Defs`: the floor sum `A h N`, the lattice count `L h N`, `S p` and `hB p`.
* `AlternatingQuadratic.Core`: the parity step, sums over `ZMod p`, the fibre count and the pairing.
* `AlternatingQuadratic.Prime`: prime moduli: the exact formula for `L(h/p)`, the congruence modulo 4, even numerators.
* `AlternatingQuadratic.Composite`: every odd `N`, through the mean quadratic residue (MeanResidue).
* `AlternatingQuadratic.OrbitSums`: the sign form of `F`, its Fourier coefficients and orbit sums, the quartic orbit
  and `F` modulo 4.

`AlternatingQuadratic/Challenge.lean` states the results for Lean's comparator and `AlternatingQuadratic/Solution.lean` proves them.
-/
