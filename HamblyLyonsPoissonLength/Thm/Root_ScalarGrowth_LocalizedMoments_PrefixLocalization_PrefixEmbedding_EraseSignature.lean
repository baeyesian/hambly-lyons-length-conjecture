import HamblyLyonsPoissonLength.Util
import HamblyLyonsPoissonLength.Proof.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_PrefixEmbedding_EraseSignature
import Mathlib
import HamblyLyonsPoissonLength.Defs
import HamblyLyonsPoissonLength.Localization

open Set HamblyLyons HamblyLyons.Localization

/-- If the prefix signatures of `γ` at times `s ≤ t` agree, then the path `ζ`
that follows `γ` on `[0, s]` and `(t, 1]` and stays at `γ s` on `(s, t]` has
the same signature as `γ`. Used for `Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_PrefixEmbedding`. -/
theorem HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_PrefixEmbedding_EraseSignature
    {d : ℕ} (γ ζ : BVPath d) (s t : Time) (hst : s ≤ t)
    (hprefix : ∀ v : Word d, prefixCoordinate γ s v = prefixCoordinate γ t v)
    (hζ : ∀ u ∈ Icc (0 : ℝ) 1, ζ.path u =
      if u ≤ (s : ℝ) then γ.path u else
      if u ≤ (t : ℝ) then γ.path s else γ.path u) :
    SameSignature γ ζ := by
  exact_reverting @HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_PrefixEmbedding_EraseSignature.solution
