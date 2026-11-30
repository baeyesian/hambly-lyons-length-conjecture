import HamblyLyonsPoissonLength.Util
import HamblyLyonsPoissonLength.Proof.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_StieltjesWitness_TensorDetection
import Mathlib
import HamblyLyonsPoissonLength.Defs
import HamblyLyonsPoissonLength.Localization

open scoped BigOperators Topology
open Set MeasureTheory HamblyLyons HamblyLyons.Localization

namespace HamblyLyonsPoissonLength

/-- A continuous function `H` of the marker times that is unchanged when markers
move across subpaths on which `η` is constant, vanishes at every monotone but
not strictly monotone marker configuration (endpoints included), and is
nonzero at some strictly monotone one, has nonzero signed pairing
`∑ ε, (∏ i, ±1) * ∫ g t * H t ∂(simplexMeasure η w ε)` for some marker word `w`
and some continuous test `g` with the same constancy property. Used for
`Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_StieltjesWitness`. -/
theorem Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_StieltjesWitness_TensorDetection
    {d m : ℕ} (η : BVPath d) (H : C(Times m, ℝ))
    (hflat : ∀ s t : Times m,
      (∀ i (u : ℝ),
        u ∈ Icc (min (s i : ℝ) (t i : ℝ)) (max (s i : ℝ) (t i : ℝ)) →
        η.path u = η.path (s i : ℝ)) → H s = H t)
    (hboundary : ∀ t : Times m, Monotone (partition t) →
      ¬ StrictMono (partition t) → H t = 0)
    (hne : ∃ t : Times m, StrictMono (partition t) ∧ H t ≠ 0) :
    ∃ (w : Fin m → Fin d) (g : C(Times m, ℝ)),
      (∀ s t : Times m,
        (∀ i (u : ℝ),
          u ∈ Icc (min (s i : ℝ) (t i : ℝ)) (max (s i : ℝ) (t i : ℝ)) →
          η.path u = η.path (s i : ℝ)) → g s = g t) ∧
      (∑ ε : Fin m → Bool, (∏ i, if ε i then (1 : ℝ) else -1) *
        ∫ t, g t * H t ∂simplexMeasure η w ε) ≠ 0 := by
  exact_reverting @HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_StieltjesWitness_TensorDetection.solution

end HamblyLyonsPoissonLength
