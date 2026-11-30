import HamblyLyonsPoissonLength.Util
import HamblyLyonsPoissonLength.Proof.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_StieltjesWitness_TensorDetection_ScalarSeparation
import Mathlib
import HamblyLyonsPoissonLength.Defs
import HamblyLyonsPoissonLength.Localization

open scoped BigOperators Topology
open Set MeasureTheory HamblyLyons HamblyLyons.Localization

namespace HamblyLyonsPoissonLength

/-- A continuous function on `[0, 1]` that is constant across every subpath on
which `η` is constant, vanishes at `0` and `1`, and pairs to zero with the
difference of the positive and negative coordinate measures of every
coordinate against every test function with the same constancy property, is
identically zero. Used for `Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_StieltjesWitness_TensorDetection`. -/
theorem Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_StieltjesWitness_TensorDetection_ScalarSeparation
    {d : ℕ} (η : BVPath d) (f : C(Time, ℝ))
    (hflat : ∀ s t : Time,
      (∀ u : ℝ, u ∈ Icc (min (s : ℝ) (t : ℝ)) (max (s : ℝ) (t : ℝ)) →
        η.path u = η.path (s : ℝ)) → f s = f t)
    (hzero : f ⟨0, by norm_num⟩ = 0) (hone : f ⟨1, by norm_num⟩ = 0)
    (hpair : ∀ (a : Fin d) (g : C(Time, ℝ)),
      (∀ s t : Time,
        (∀ u : ℝ, u ∈ Icc (min (s : ℝ) (t : ℝ)) (max (s : ℝ) (t : ℝ)) →
          η.path u = η.path (s : ℝ)) → g s = g t) →
      (∫ x, g x * f x ∂coordinateMeasure η a true) -
        (∫ x, g x * f x ∂coordinateMeasure η a false) = 0) :
    ∀ x : Time, f x = 0 := by
  exact_reverting @HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_StieltjesWitness_TensorDetection_ScalarSeparation.solution

end HamblyLyonsPoissonLength
