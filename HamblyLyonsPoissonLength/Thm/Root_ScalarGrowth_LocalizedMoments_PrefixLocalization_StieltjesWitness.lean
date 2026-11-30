import HamblyLyonsPoissonLength.Util
import HamblyLyonsPoissonLength.Proof.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_StieltjesWitness
import Mathlib
import HamblyLyonsPoissonLength.Defs
import HamblyLyonsPoissonLength.Localization

open scoped BigOperators Topology
open Set MeasureTheory HamblyLyons HamblyLyons.Localization

namespace HamblyLyonsPoissonLength

/-- For `0 ≤ r < length η` there are covectors of norm at most one, a marker word
`w`, a continuous test `g` of the marker times that is unchanged when markers
move across subpaths on which `η` is constant, and a continuous compactly
supported `f` vanishing on `(-∞, r]`, such that the signed pairing
`∑ ε, (∏ i, ±1) * ∫ g t * f (phase η ℓ t) ∂(simplexMeasure η w ε)` is nonzero.
Used for `Root_ScalarGrowth_LocalizedMoments_PrefixLocalization`. -/
theorem Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_StieltjesWitness
    {d : ℕ} (η : BVPath d) (r : ℝ) (hr : 0 ≤ r) (hrL : r < length η) :
    ∃ (m : ℕ) (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ)
      (w : Fin m → Fin d) (g : C(Times m, ℝ)) (f : ℝ → ℝ),
      (∀ i, ‖ℓ i‖ ≤ 1) ∧ Continuous f ∧ HasCompactSupport f ∧
      (∀ x ≤ r, f x = 0) ∧
      (∀ s t : Times m,
        (∀ i (u : ℝ),
          u ∈ Icc (min (s i : ℝ) (t i : ℝ)) (max (s i : ℝ) (t i : ℝ)) →
          η.path u = η.path (s i : ℝ)) → g s = g t) ∧
      (∑ ε : Fin m → Bool, (∏ i, if ε i then (1 : ℝ) else -1) *
        ∫ t, g t * f (phase η ℓ t) ∂simplexMeasure η w ε) ≠ 0 := by
  exact_reverting @HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_StieltjesWitness.solution

end HamblyLyonsPoissonLength
