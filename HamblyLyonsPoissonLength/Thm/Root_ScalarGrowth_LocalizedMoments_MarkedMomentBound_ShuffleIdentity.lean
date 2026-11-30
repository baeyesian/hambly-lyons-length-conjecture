import HamblyLyonsPoissonLength.Util
import HamblyLyonsPoissonLength.Proof.Root_ScalarGrowth_LocalizedMoments_MarkedMomentBound_ShuffleIdentity
import Mathlib
import HamblyLyonsPoissonLength.MarkedShuffle

open scoped BigOperators Topology
open Set MeasureTheory HamblyLyons HamblyLyons.Localization
open HamblyLyons.Localization.MarkedShuffle

namespace HamblyLyonsPoissonLength

open Classical in
/-- Marked shuffle identity: the signed ordered integral of a prefix monomial
times the `k`th power of the phase equals the sum, over the admissible
placements of the labelled letters, of the evaluation of the signature at the
covector word the placement reads. A placement is admissible when it keeps the
markers in order, keeps each prefix word in order, and puts each prefix word
before its marker. Used for the marked moment bound. -/
theorem Root_ScalarGrowth_LocalizedMoments_MarkedMomentBound_ShuffleIdentity
    {d m : ℕ} (γ : BVPath d)
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ)
    (w : Fin m → Fin d) (P : PrefixMonomial d m) (hP : Continuous (weight γ P))
    (k : ℕ) :
    (∑ ε : Fin m → Bool, ∫ t, signedWeight γ P ε t * phase γ ℓ t ^ k
      ∂simplexMeasure γ w ε) =
      ∑ e : Placement P k, if Admissible e then
        scalarEvaluation (signature γ (Fintype.card (Letters P k))) (covectors ℓ w e)
        else 0 := by
  exact_reverting @HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_MarkedMomentBound_ShuffleIdentity.solution

end HamblyLyonsPoissonLength
