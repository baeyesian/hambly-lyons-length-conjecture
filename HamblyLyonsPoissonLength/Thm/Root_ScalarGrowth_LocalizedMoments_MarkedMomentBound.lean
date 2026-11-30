import HamblyLyonsPoissonLength.Util
import HamblyLyonsPoissonLength.Proof.Root_ScalarGrowth_LocalizedMoments_MarkedMomentBound
import Mathlib
import HamblyLyonsPoissonLength.Defs
import HamblyLyonsPoissonLength.Scalar
import HamblyLyonsPoissonLength.Localization

open scoped BigOperators Topology
open Set MeasureTheory HamblyLyons HamblyLyons.Localization

/-- For covectors of norm at most one and a continuous prefix monomial weight, the
difference of the `k`th moments of the two parts `partMeasure γ ℓ w P true`
and `partMeasure γ ℓ w P false` is at most `c γ (k + m + Q)`, where `m` is the
number of markers and `Q` the total length of the prefix words. Used for the
moment bound in `Root_ScalarGrowth_LocalizedMoments`. -/
theorem HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_MarkedMomentBound
    {d m : ℕ} (γ : BVPath d)
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ) (hℓ : ∀ i, ‖ℓ i‖ ≤ 1)
    (w : Fin m → Fin d) (P : PrefixMonomial d m) (hP : Continuous (weight γ P))
    (k : ℕ) :
    |(∫ x : ℝ, x ^ k ∂(partMeasure γ ℓ w P true)) -
      (∫ x : ℝ, x ^ k ∂(partMeasure γ ℓ w P false))| ≤
      c γ (k + (m + (P.map (fun iw => iw.2.1)).sum)) := by
  exact_reverting @HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_MarkedMomentBound.solution
