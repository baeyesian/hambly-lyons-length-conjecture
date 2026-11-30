import HamblyLyonsPoissonLength.Util
import HamblyLyonsPoissonLength.Proof.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_PrefixEmbedding
import Mathlib
import HamblyLyonsPoissonLength.Defs
import HamblyLyonsPoissonLength.Localization

open scoped Topology
open Set HamblyLyons HamblyLyons.Localization

namespace HamblyLyonsPoissonLength

/-- For a shortest representative `η` of its own signature, every prefix
coordinate is continuous in time, and if all prefix coordinates agree at two
times then `η` is constant between them. Used for the Stone–Weierstrass step
in `Root_ScalarGrowth_LocalizedMoments_PrefixLocalization`. -/
theorem Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_PrefixEmbedding
    {d : ℕ} (η : BVPath d) (hη : IsReducedRepresentative η η) :
    (∀ v : Word d, Continuous (fun t : Time => prefixCoordinate η t v)) ∧
    ∀ s t : Time,
      (∀ v : Word d, prefixCoordinate η s v = prefixCoordinate η t v) →
      ∀ u ∈ Icc (min (s : ℝ) (t : ℝ)) (max (s : ℝ) (t : ℝ)),
        η.path u = η.path (s : ℝ) := by
  exact_reverting @HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_PrefixEmbedding.solution

end HamblyLyonsPoissonLength
