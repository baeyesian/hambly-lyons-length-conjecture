import HamblyLyonsPoissonLength.Thm.Root_ScalarGrowth
import HamblyLyonsPoissonLength.Thm.Root_CSupermultiplicative
import HamblyLyonsPoissonLength.Thm.Root_CLeB
import HamblyLyonsPoissonLength.Thm.Root_BLeLengthPow

open scoped BigOperators Topology
open Filter Set HamblyLyons

namespace HamblyLyonsPoissonLength.KthRootC

/-- Repeating a positive block gives a lower bound on each arithmetic progression. -/
private lemma block_bound {u : ℕ → ℝ}
    (hmul : ∀ p q, u p * u q ≤ u (p + q)) {n : ℕ} (hn : 0 < u n)
    (k r : ℕ) : u n ^ k * u r ≤ u (k * n + r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      u n ^ (k + 1) * u r = u n * (u n ^ k * u r) := by ring
      _ ≤ u n * u (k * n + r) := mul_le_mul_of_nonneg_left ih hn.le
      _ ≤ u (n + (k * n + r)) := hmul _ _
      _ = u ((k + 1) * n + r) := by congr 1; ring

/-- Lower estimate along arithmetic progressions with residues shifted into the positive tail. -/
private lemma eventually_root_gt {u : ℕ → ℝ}
    (hmul : ∀ p q, u p * u q ≤ u (p + q))
    {k₀ : ℕ} (hpos : ∀ k, k₀ ≤ k → 0 < u k)
    {n : ℕ} (hn : n ≠ 0) (hun : 0 < u n) {a : ℝ}
    (ha : a < Real.rpow (u n) (1 / (n : ℝ))) :
    ∀ᶠ k in atTop, a < Real.rpow (u k) (1 / (k : ℝ)) := by
  have hshift : ∀ᶠ k in atTop,
      a < Real.rpow (u (k + k₀)) (1 / ((k + k₀ : ℕ) : ℝ)) := by
    refine .atTop_of_arithmetic hn fun r _ => ?_
    have hur : 0 < u (r + k₀) := hpos _ (Nat.le_add_left _ _)
    have hnat : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hA : Tendsto (fun x : ℝ =>
        (Real.log (u n) + Real.log (u (r + k₀)) / x) /
          ((n : ℝ) + (r + k₀ : ℕ) / x)) atTop
        (𝓝 ((Real.log (u n) + 0) / ((n : ℝ) + 0))) :=
      (tendsto_const_nhds.add <| tendsto_const_nhds.div_atTop tendsto_id).div
        (tendsto_const_nhds.add <| tendsto_const_nhds.div_atTop tendsto_id)
        (by simpa using hnat)
    have hB : Tendsto (fun x : ℝ =>
        (x * Real.log (u n) + Real.log (u (r + k₀))) /
          (x * n + (r + k₀ : ℕ))) atTop (𝓝 (Real.log (u n) / n)) := by
      simp only [add_zero] at hA
      refine hA.congr' <| (eventually_ne_atTop 0).mono fun x hx => ?_
      simp only [add_div' _ _ _ hx, div_div_div_cancel_right₀ hx, mul_comm]
    have hE : Tendsto (fun k : ℕ => Real.exp
        (((k : ℝ) * Real.log (u n) + Real.log (u (r + k₀))) /
          ((k : ℝ) * n + (r + k₀ : ℕ)))) atTop
        (𝓝 (Real.rpow (u n) (1 / (n : ℝ)))) := by
      rw [Real.rpow_eq_pow, Real.rpow_def_of_pos hun]
      simpa only [mul_one_div, Function.comp_def] using
        Real.continuous_exp.continuousAt.tendsto.comp
          (hB.comp tendsto_natCast_atTop_atTop)
    filter_upwards [hE.eventually (lt_mem_nhds ha)] with k hk
    apply hk.trans_le
    have hb := block_bound hmul hun k (r + k₀)
    have hprod : 0 < u n ^ k * u (r + k₀) := mul_pos (pow_pos hun _) hur
    have htotal : 0 < u (n * k + r + k₀) := by
      simpa [Nat.mul_comm, Nat.add_assoc] using hprod.trans_le hb
    rw [Real.rpow_eq_pow, Real.rpow_def_of_pos htotal]
    apply Real.exp_le_exp.mpr
    rw [mul_one_div]
    have hlog := Real.log_le_log hprod hb
    rw [Real.log_mul (pow_ne_zero _ hun.ne') hur.ne', Real.log_pow] at hlog
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.mul_comm, Nat.add_assoc,
      mul_comm] using div_le_div_of_nonneg_right hlog
        (show (0 : ℝ) ≤ (k * n + (r + k₀) : ℕ) by positivity)
  rw [← map_add_atTop_eq_nat k₀]
  exact hshift

end HamblyLyonsPoissonLength.KthRootC

/-- Supermultiplicativity propagates every strict lower bound for a tail root;
the established limsup identity then identifies the full limit. -/
theorem HamblyLyonsPoissonLength.KthRootC.solution {d : ℕ} (γ η : BVPath d)
    (hη : IsReducedRepresentative γ η) (hpos : ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → 0 < c γ k) :
    Filter.Tendsto (fun k : ℕ => Real.rpow (c γ k) (1 / (k : ℝ))) atTop (nhds (length η)) := by
  have hnonneg := HamblyLyonsPoissonLength.Root_ScalarGrowth.scalar_nonneg γ
  have hbound := HamblyLyonsPoissonLength.Root_ScalarGrowth.roots_bounded
    hnonneg (show 0 ≤ length γ from ENNReal.toReal_nonneg)
    (fun k => (HamblyLyonsPoissonLength.Root_CLeB γ k).trans
      (HamblyLyonsPoissonLength.Root_BLeLengthPow γ k))
  have hlim := HamblyLyonsPoissonLength.Root_ScalarGrowth γ η hη
  obtain ⟨k₀, hpos⟩ := hpos
  apply tendsto_order.2
  constructor
  · intro a ha
    have hfreq : ∃ᶠ k in atTop, a < Real.rpow (c γ k) (1 / (k : ℝ)) :=
      frequently_lt_of_lt_limsup
        (isCoboundedUnder_le_of_le atTop (fun k => Real.rpow_nonneg (hnonneg k) _))
        (by simpa only [hlim] using ha)
    obtain ⟨n, han, hn₀, hn1⟩ :=
      (hfreq.and_eventually ((eventually_ge_atTop k₀).and (eventually_ge_atTop 1))).exists
    exact HamblyLyonsPoissonLength.KthRootC.eventually_root_gt
      (HamblyLyonsPoissonLength.Root_CSupermultiplicative γ) hpos
      (by omega) (hpos n hn₀) han
  · intro a ha
    exact eventually_lt_of_limsup_lt (by simpa only [hlim] using ha) hbound
