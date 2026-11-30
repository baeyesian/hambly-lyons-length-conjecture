import HamblyLyonsPoissonLength.Util
import HamblyLyonsPoissonLength.Proof.Root_CSupermultiplicative_CoordinateShuffle
import Mathlib
import HamblyLyonsPoissonLength.Defs

open scoped BigOperators Topology
open Filter Set HamblyLyons

/-- Shuffle identity for signature coordinates: the product of the coordinates
for the words `w` (length `p`) and `v` (length `q`) is the sum, over the
`p`-element subsets `s` of positions, of the degree `p + q` coordinate of the
interleaving that places `w` in order at the positions in `s` and `v` in order
at the remaining positions. Used for `Root_CSupermultiplicative`. -/
theorem HamblyLyonsPoissonLength.Root_CSupermultiplicative_CoordinateShuffle
    {d : ℕ} (γ : BVPath d) (p q : ℕ)
    (w : Fin p → Fin d) (v : Fin q → Fin d) :
    signature γ p w * signature γ q v =
      ∑ s : {s : Finset (Fin (p + q)) // s.card = p},
        signature γ (p + q)
          (Sum.elim w v ∘
            (finSumEquivOfFinset s.property
              (by simp [Finset.card_compl, s.property])).symm) := by
  exact_reverting @HamblyLyonsPoissonLength.Root_CSupermultiplicative_CoordinateShuffle.solution
