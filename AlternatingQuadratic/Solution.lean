module

public import AlternatingQuadratic

public section

/-!
# Proved solution

Every statement of `AlternatingQuadratic/Challenge.lean` is proved, with the same name and type, in the development
`AlternatingQuadratic/` that this module imports: `AlternatingQuadratic/Core.lean` (the parity step, the fibre count,
the pairing), `AlternatingQuadratic/Prime.lean` (prime moduli: the exact formula for the lattice count, the congruence
modulo 4, even numerators) and `AlternatingQuadratic/Composite.lean` (every odd modulus, through MeanResidue), and
`AlternatingQuadratic/OrbitSums/` (`Basic.lean`: the sign form of `F` and the sums `G`, `H`, `S`; `Orbit.lean`: the
factorization of the Fourier coefficients and the orbit identities; `Quartic.lean`: the quartic orbit and `F` modulo
`4`). The definitions are those of `AlternatingQuadratic/Defs.lean` and `AlternatingQuadratic/OrbitSums/Defs.lean`,
compared by Comparator with the copies in `AlternatingQuadratic/Challenge.lean` through the theorems listed in
comparator.json whose statements use them.
-/
