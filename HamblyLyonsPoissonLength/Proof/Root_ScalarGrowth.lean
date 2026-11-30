import Mathlib
import HamblyLyonsPoissonLength.Defs
import HamblyLyonsPoissonLength.Scalar
import HamblyLyonsPoissonLength.Thm.Root_CLeB
import HamblyLyonsPoissonLength.Thm.Root_BLeLengthPow
import HamblyLyonsPoissonLength.Thm.Root_ScalarGrowth_MomentSupport
import HamblyLyonsPoissonLength.Thm.Root_ScalarGrowth_LocalizedMoments

open scoped BigOperators Topology
open Filter Set HamblyLyons MeasureTheory

namespace HamblyLyonsPoissonLength.Root_ScalarGrowth

lemma scalar_nonneg {d : ℕ} (γ : BVPath d) (k : ℕ) : 0 ≤ c γ k := by
  cases k with
  | zero => exact zero_le_one
  | succ k =>
    apply mul_nonneg (Nat.cast_nonneg _)
    apply Real.sSup_nonneg
    rintro z ⟨ℓ, _, rfl⟩
    exact abs_nonneg _

lemma scalar_eq_of_sameSignature {d : ℕ} {γ η : BVPath d}
    (h : SameSignature γ η) : c γ = c η := by
  funext k
  cases k with
  | zero => rfl
  | succ k => simp only [c, h (k + 1)]

lemma root_le {u L : ℝ} {k : ℕ} (hu : 0 ≤ u) (hL : 0 ≤ L)
    (hbound : u ≤ L ^ k) (hk : k ≠ 0) :
    Real.rpow u (1 / (k : ℝ)) ≤ L := by
  calc
    Real.rpow u (1 / (k : ℝ)) ≤ Real.rpow (L ^ k) (1 / (k : ℝ)) :=
      Real.rpow_le_rpow hu hbound (by positivity)
    _ = L := by simpa only [one_div, Real.rpow_eq_pow] using Real.pow_rpow_inv_natCast hL hk

lemma roots_bounded {u : ℕ → ℝ} {L : ℝ} (hu : ∀ k, 0 ≤ u k)
    (hL : 0 ≤ L) (hbound : ∀ k, u k ≤ L ^ k) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun k : ℕ => Real.rpow (u k) (1 / (k : ℝ))) := by
  refine ⟨L, ?_⟩
  change ∀ᶠ k : ℕ in atTop, Real.rpow (u k) (1 / (k : ℝ)) ≤ L
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  exact root_le (hu k) hL (hbound k) (Nat.ne_of_gt hk)

lemma roots_limsup_nonneg {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hb : IsBoundedUnder (· ≤ ·) atTop
      (fun k : ℕ => Real.rpow (u k) (1 / (k : ℝ)))) :
    0 ≤ Filter.limsup (fun k : ℕ => Real.rpow (u k) (1 / (k : ℝ))) atTop := by
  apply le_limsup_of_le hb
  intro b hb
  obtain ⟨k, hk⟩ := hb.exists
  exact (Real.rpow_nonneg (hu k) _).trans hk

lemma roots_limsup_le {u : ℕ → ℝ} {L : ℝ} (hu : ∀ k, 0 ≤ u k)
    (hL : 0 ≤ L) (hbound : ∀ k, u k ≤ L ^ k) :
    Filter.limsup (fun k : ℕ => Real.rpow (u k) (1 / (k : ℝ))) atTop ≤ L := by
  apply limsup_le_of_le
    (isCoboundedUnder_le_of_le atTop (fun k => Real.rpow_nonneg (hu k) _))
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  exact root_le (hu k) hL (hbound k) (Nat.ne_of_gt hk)

/-- A root-limsup bound controls every coefficient, with one constant absorbing
the finite initial segment. This also handles sequences with zero coefficients. -/
lemma coefficient_bound {u : ℕ → ℝ} {r : ℝ} (hu : ∀ k, 0 ≤ u k)
    (hb : IsBoundedUnder (· ≤ ·) atTop
      (fun k : ℕ => Real.rpow (u k) (1 / (k : ℝ)))) (hr : 0 < r)
    (hlt : Filter.limsup (fun k : ℕ => Real.rpow (u k) (1 / (k : ℝ))) atTop < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, u k ≤ C * r ^ k := by
  have he := eventually_lt_of_limsup_lt hlt hb
  have hratio : IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ => u k / r ^ k) := by
    refine ⟨1, ?_⟩
    change ∀ᶠ k : ℕ in atTop, u k / r ^ k ≤ 1
    filter_upwards [he, eventually_gt_atTop (0 : ℕ)] with k hk hkpos
    apply (div_le_iff₀ (pow_pos hr k)).mpr
    rw [one_mul]
    calc
      u k = (Real.rpow (u k) (1 / (k : ℝ))) ^ k := by
        simpa only [one_div, Real.rpow_eq_pow] using
          (Real.rpow_inv_natCast_pow (hu k) (Nat.ne_of_gt hkpos)).symm
      _ ≤ r ^ k := pow_le_pow_left₀ (Real.rpow_nonneg (hu k) _) hk.le k
  obtain ⟨C, hC⟩ := hratio.bddAbove_range
  refine ⟨max C 0, le_max_right _ _, fun k => ?_⟩
  apply (div_le_iff₀ (pow_pos hr k)).mp
  exact (hC (mem_range_self k)).trans (le_max_left _ _)

end HamblyLyonsPoissonLength.Root_ScalarGrowth

open HamblyLyonsPoissonLength.Root_ScalarGrowth

theorem HamblyLyonsPoissonLength.Root_ScalarGrowth.solution {d : ℕ} (γ η : BVPath d)
    (hη : IsReducedRepresentative γ η) :
    Filter.limsup (fun k : ℕ => Real.rpow (c γ k) (1 / (k : ℝ))) atTop =
      length η := by
  rw [scalar_eq_of_sameSignature hη.1]
  have hL : 0 ≤ length η := ENNReal.toReal_nonneg
  have hnonneg := scalar_nonneg η
  have hpow (k : ℕ) : c η k ≤ length η ^ k :=
    (HamblyLyonsPoissonLength.Root_CLeB η k).trans
      (HamblyLyonsPoissonLength.Root_BLeLengthPow η k)
  have hb := roots_bounded hnonneg hL hpow
  apply le_antisymm (roots_limsup_le hnonneg hL hpow)
  by_contra hnot
  have hlt : Filter.limsup
      (fun k : ℕ => Real.rpow (c η k) (1 / (k : ℝ))) atTop < length η :=
    lt_of_not_ge hnot
  obtain ⟨r, hrR, hrL⟩ := exists_between hlt
  have hr : 0 < r := (roots_limsup_nonneg hnonneg hb).trans_lt hrR
  obtain ⟨C, hC, hcoef⟩ := coefficient_bound hnonneg hb hr hrR
  have hself : IsReducedRepresentative η η := by
    refine ⟨fun _ => rfl, fun ζ hζ => hη.2 ζ ?_⟩
    exact fun k => (hη.1 k).trans (hζ k)
  obtain ⟨q, A, μ, ν, f, hA, hμfin, hνfin, hμ, hν, hf, hfc, hfzero, hne, hmom⟩ :=
    HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments η hself r hr.le hrL
  letI : IsFiniteMeasure μ := hμfin
  letI : IsFiniteMeasure ν := hνfin
  -- A fixed degree shift changes only the constant in the moment bound.
  have hmom' (k : ℕ) :
      |(∫ x : ℝ, x ^ k ∂μ) - (∫ x : ℝ, x ^ k ∂ν)| ≤
        (A * C * r ^ q) * r ^ k := by
    calc
      _ ≤ A * c η (k + q) := hmom k
      _ ≤ A * (C * r ^ (k + q)) := mul_le_mul_of_nonneg_left (hcoef (k + q)) hA
      _ = (A * C * r ^ q) * r ^ k := by rw [pow_add]; ring
  exact hne (HamblyLyonsPoissonLength.Root_ScalarGrowth_MomentSupport
    μ ν (length η) r (A * C * r ^ q) hL hr (by positivity)
    hμ hν hmom' f hf hfc hfzero)
