import HamblyLyonsPoissonLength.Util
import HamblyLyonsPoissonLength.Proof.Root_ScalarGrowth_MomentSupport
import Mathlib

open scoped BigOperators Topology
open Set MeasureTheory

/-- Let `μ`, `ν` be finite measures vanishing outside `[-B, B]` whose `k`th
moments differ by at most `C * r ^ k` for every `k`, with `r > 0`. Then
`∫ f ∂μ = ∫ f ∂ν` for every continuous compactly supported `f` that vanishes on
`(-∞, r]`. Used for `Root_ScalarGrowth`. -/
theorem HamblyLyonsPoissonLength.Root_ScalarGrowth_MomentSupport
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (B r C : ℝ) (hB : 0 ≤ B) (hr : 0 < r) (hC : 0 ≤ C)
    (hμ : μ ((Icc (-B) B)ᶜ) = 0)
    (hν : ν ((Icc (-B) B)ᶜ) = 0)
    (hmom : ∀ k : ℕ,
      |(∫ x : ℝ, x ^ k ∂μ) - (∫ x : ℝ, x ^ k ∂ν)| ≤ C * r ^ k)
    (f : ℝ → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfzero : ∀ x ≤ r, f x = 0) :
    (∫ x : ℝ, f x ∂μ) = (∫ x : ℝ, f x ∂ν) := by
  exact_reverting @HamblyLyonsPoissonLength.Root_ScalarGrowth_MomentSupport.solution
