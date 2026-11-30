import HamblyLyonsPoissonLength.Util
import HamblyLyonsPoissonLength.Proof.Root_ScalarGrowth_LocalizedMoments_MarkedMomentBound_ShuffleIdentity_Quadrature_MarkerQuadrature
import HamblyLyonsPoissonLength.PrefixQuadrature

open scoped BigOperators Topology
open Filter Set MeasureTheory HamblyLyons HamblyLyons.Localization
open HamblyLyons.Localization.PrefixQuadrature

/-- For a continuous prefix monomial weight and a continuous function `F` of the
marker times, the marker sums `markerSum γ w P F n` converge as `n → ∞` to the
signed ordered integral `∑ ε, ∫ signedWeight γ P ε t * F t ∂(simplexMeasure γ w ε)`.
Used for the labelled-sum convergence. -/
theorem HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_MarkedMomentBound_ShuffleIdentity_Quadrature_MarkerQuadrature
    {d m : ℕ} (γ : BVPath d) (w : Fin m → Fin d)
    (P : PrefixMonomial d m) (hP : Continuous (weight γ P))
    (F : Times m → ℝ) (hF : Continuous F) :
    Tendsto (markerSum γ w P F) atTop
      (𝓝 (∑ ε : Fin m → Bool, ∫ t, signedWeight γ P ε t * F t
        ∂simplexMeasure γ w ε)) := by
  exact_reverting @HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_MarkedMomentBound_ShuffleIdentity_Quadrature_MarkerQuadrature.solution
