import HamblyLyonsPoissonLength.Util
import HamblyLyonsPoissonLength.Proof.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization
import Mathlib
import HamblyLyonsPoissonLength.Defs
import HamblyLyonsPoissonLength.Localization

open scoped BigOperators Topology
open Set MeasureTheory HamblyLyons HamblyLyons.Localization

/-- For a shortest representative `η` of its own signature and `0 ≤ r < length η`,
there are covectors of norm at most one, a marker word, a prefix monomial with
continuous weight, and a continuous compactly supported `f` vanishing on
`(-∞, r]` whose integrals against the two parts `partMeasure η ℓ w P true` and
`partMeasure η ℓ w P false` differ. Used for `Root_ScalarGrowth_LocalizedMoments`. -/
theorem HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization
    {d : ℕ} (η : BVPath d) (hη : IsReducedRepresentative η η)
    (r : ℝ) (hr : 0 ≤ r) (hrL : r < length η) :
    ∃ (m : ℕ) (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ)
      (w : Fin m → Fin d) (P : PrefixMonomial d m) (f : ℝ → ℝ),
      (∀ i, ‖ℓ i‖ ≤ 1) ∧ Continuous (weight η P) ∧
      Continuous f ∧ HasCompactSupport f ∧
      (∀ x ≤ r, f x = 0) ∧
      (∫ x : ℝ, f x ∂(partMeasure η ℓ w P true)) ≠
        (∫ x : ℝ, f x ∂(partMeasure η ℓ w P false)) := by
  exact_reverting @HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization.solution
