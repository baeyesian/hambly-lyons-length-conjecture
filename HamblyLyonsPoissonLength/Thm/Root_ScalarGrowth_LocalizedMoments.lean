import HamblyLyonsPoissonLength.Util
import HamblyLyonsPoissonLength.Proof.Root_ScalarGrowth_LocalizedMoments
import Mathlib
import HamblyLyonsPoissonLength.Defs
import HamblyLyonsPoissonLength.Scalar

open scoped BigOperators Topology
open Set MeasureTheory HamblyLyons

/-- For a shortest representative `η` of its own signature and `0 ≤ r < length η`,
there are finite measures `μ`, `ν` vanishing outside `[-length η, length η]`,
constants `q` and `A ≥ 0`, and a continuous compactly supported `f` vanishing
on `(-∞, r]`, such that `∫ f ∂μ ≠ ∫ f ∂ν` and the difference of the `k`th
moments is at most `A * c η (k + q)` for every `k`. Used for `Root_ScalarGrowth`. -/
theorem HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments
    {d : ℕ} (η : BVPath d) (hη : IsReducedRepresentative η η)
    (r : ℝ) (hr : 0 ≤ r) (hrL : r < length η) :
    ∃ (q : ℕ) (A : ℝ) (μ ν : Measure ℝ) (f : ℝ → ℝ),
      0 ≤ A ∧ IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      μ ((Icc (-length η) (length η))ᶜ) = 0 ∧
      ν ((Icc (-length η) (length η))ᶜ) = 0 ∧
      Continuous f ∧ HasCompactSupport f ∧
      (∀ x ≤ r, f x = 0) ∧
      (∫ x : ℝ, f x ∂μ) ≠ (∫ x : ℝ, f x ∂ν) ∧
      ∀ k : ℕ,
        |(∫ x : ℝ, x ^ k ∂μ) - (∫ x : ℝ, x ^ k ∂ν)| ≤ A * c η (k + q) := by
  exact_reverting @HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments.solution
