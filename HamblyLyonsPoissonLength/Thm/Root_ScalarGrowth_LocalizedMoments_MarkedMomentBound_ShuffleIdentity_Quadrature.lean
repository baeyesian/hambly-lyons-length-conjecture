import HamblyLyonsPoissonLength.Util
import HamblyLyonsPoissonLength.Proof.Root_ScalarGrowth_LocalizedMoments_MarkedMomentBound_ShuffleIdentity_Quadrature
import HamblyLyonsPoissonLength.MarkedRiemannSums

open scoped BigOperators Topology
open Filter Set MeasureTheory HamblyLyons HamblyLyons.Localization
open HamblyLyons.Localization.MarkedRiemannSums

/-- For a continuous prefix monomial weight, the labelled sums
`labeledSum γ ℓ w P k n` converge as `n → ∞` to the signed ordered integral
`∑ ε, ∫ signedWeight γ P ε t * phase γ ℓ t ^ k ∂(simplexMeasure γ w ε)`.
Used for the marked shuffle identity. -/
theorem HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_MarkedMomentBound_ShuffleIdentity_Quadrature
    {d m : ℕ} (γ : BVPath d)
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ)
    (w : Fin m → Fin d) (P : PrefixMonomial d m) (hP : Continuous (weight γ P))
    (k : ℕ) :
    Tendsto (labeledSum γ ℓ w P k) atTop
      (𝓝 (∑ ε : Fin m → Bool, ∫ t, signedWeight γ P ε t * phase γ ℓ t ^ k
        ∂simplexMeasure γ w ε)) := by
  exact_reverting @HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_MarkedMomentBound_ShuffleIdentity_Quadrature.solution
