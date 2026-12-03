module

public import AlternatingQuadratic

public section

/-!
# Proved solution

Every statement of `Challenge.lean` is proved, with the same name and type, in the development `AlternatingQuadratic/` that this
module imports: `AlternatingQuadratic/Core.lean` (the parity step, the fibre count, the pairing), `AlternatingQuadratic/Prime.lean` (prime
moduli: the exact formula for the lattice count, the congruence modulo 4, even numerators) and
`AlternatingQuadratic/Composite.lean` (every odd modulus, through MeanResidue). The definitions are those of
`AlternatingQuadratic/Defs.lean`, compared by Comparator with the copies in `Challenge.lean`, bodies included.
-/
