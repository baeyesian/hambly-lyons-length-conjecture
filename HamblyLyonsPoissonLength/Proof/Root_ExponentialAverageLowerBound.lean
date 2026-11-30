import Mathlib
import HamblyLyonsPoissonLength.Defs

open scoped BigOperators Topology
open Filter Set HamblyLyons

namespace HamblyLyonsPoissonLength.Root_ExponentialAverageLowerBound

private theorem average_summable {u : ℕ → ℝ} {L α : ℝ}
    (hu : ∀ k, 0 ≤ u k) (hbound : ∀ k, u k ≤ L ^ k) (hα : 0 ≤ α) :
    Summable (fun k : ℕ => α ^ k / (Nat.factorial k : ℝ) * u k) := by
  refine (Real.summable_pow_div_factorial (α * L)).of_nonneg_of_le
    (fun k => mul_nonneg (by positivity) (hu k)) ?_
  intro k
  calc
    α ^ k / (Nat.factorial k : ℝ) * u k ≤
        α ^ k / (Nat.factorial k : ℝ) * L ^ k :=
      mul_le_mul_of_nonneg_left (hbound k) (by positivity)
    _ = (α * L) ^ k / (Nat.factorial k : ℝ) := by rw [mul_pow]; ring

-- Grouping the exponential series into blocks loses only a polynomial factor.
private theorem exp_le_polynomial_average {u : ℕ → ℝ} {L c α : ℝ} {n : ℕ}
    (hu : ∀ k, 0 ≤ u k) (hbound : ∀ k, u k ≤ L ^ k)
    (hα : 0 ≤ α) (hn : n ≠ 0) (hx : 1 ≤ α * c)
    (hcoef : ∀ j, c ^ (j * n) ≤ u (j * n)) :
    Real.exp (α * c) ≤ (n : ℝ) * (α * c) ^ n * exponentialAverage u α := by
  let : NeZero n := ⟨hn⟩
  let f : ℕ → ℝ := fun k => (α * c) ^ k / (k.factorial : ℝ)
  let w : ℕ → ℝ := fun j => α ^ (j * n) / ((j * n).factorial : ℝ) * u (j * n)
  have hs := average_summable hu hbound hα
  have hinj : Function.Injective (fun j : ℕ => j * n) := by
    intro a b h
    exact (mul_left_inj' hn).mp h
  have hw : Summable w := hs.comp_injective hinj
  have hwB : (∑' j, w j) ≤ exponentialAverage u α :=
    tsum_comp_le_tsum_of_inj hs (fun k => mul_nonneg (by positivity) (hu k)) hinj
  have he : HasSum f (Real.exp (α * c)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (α * c)
  have heprod : Summable (fun p : ℕ × Fin n => f (p.1 * n + p.2)) :=
    (Nat.divModEquiv n).symm.summable_iff.mpr he.summable
  have hpoint (j : ℕ) (i : Fin n) : f (j * n + i) ≤ (α * c) ^ n * w j := by
    have hfac : ((j * n).factorial : ℝ) ≤ ((j * n + i).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right (j * n) i)
    have hbase : (α * c) ^ (j * n) / ((j * n).factorial : ℝ) ≤ w j := by
      dsimp [w]
      rw [mul_pow]
      calc
        α ^ (j * n) * c ^ (j * n) / ((j * n).factorial : ℝ) =
            α ^ (j * n) / ((j * n).factorial : ℝ) * c ^ (j * n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hcoef j) (by positivity)
    calc
      f (j * n + i) ≤ (α * c) ^ (j * n + i) / ((j * n).factorial : ℝ) := by
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
      _ = (α * c) ^ (i : ℕ) * ((α * c) ^ (j * n) / ((j * n).factorial : ℝ)) := by
        rw [pow_add]; ring
      _ ≤ (α * c) ^ n * w j :=
        mul_le_mul (pow_le_pow_right₀ hx i.isLt.le) hbase (by positivity) (by positivity)
  have hblock (j : ℕ) : (∑' i : Fin n, f (j * n + i)) ≤
      (n : ℝ) * (α * c) ^ n * w j := by
    rw [tsum_fintype]
    calc
      ∑ i : Fin n, f (j * n + i) ≤ ∑ _i : Fin n, (α * c) ^ n * w j :=
        Finset.sum_le_sum (fun i _ => hpoint j i)
      _ = _ := by simp [mul_assoc]
  calc
    Real.exp (α * c) = ∑' j, ∑' i : Fin n, f (j * n + i) := by
      rw [← heprod.tsum_prod]
      exact he.tsum_eq.symm.trans ((Nat.divModEquiv n).symm.tsum_eq f).symm
    _ ≤ ∑' j, (n : ℝ) * (α * c) ^ n * w j :=
      Summable.tsum_le_tsum hblock heprod.prod (hw.mul_left _)
    _ = (n : ℝ) * (α * c) ^ n * ∑' j, w j := tsum_mul_left
    _ ≤ (n : ℝ) * (α * c) ^ n * exponentialAverage u α :=
      mul_le_mul_of_nonneg_left hwB (by positivity)

theorem solution {u v : ℕ → ℝ} {L : ℝ}
    (hL : 0 < L) (hu0 : u 0 = 1) (hv0 : v 0 = 1)
    (hv : ∀ k, 0 ≤ v k) (hvu : ∀ k, v k ≤ u k)
    (huL : ∀ k, u k ≤ L ^ k)
    (hmul : ∀ p q, v p * v q ≤ v (p + q))
    (hgrowth : Filter.limsup
      (fun k : ℕ => Real.rpow (v k) (1 / (k : ℝ))) atTop = L) :
    ∀ r < L, ∀ᶠ α : ℝ in atTop,
      r < Real.log (exponentialAverage u α) / α := by
  intro r hr
  -- The limsup supplies a positive degree with root strictly above the target.
  have hfreq : ∃ᶠ k : ℕ in atTop, max r 0 < Real.rpow (v k) (1 / (k : ℝ)) := by
    apply frequently_lt_of_lt_limsup
      (u := fun k : ℕ => Real.rpow (v k) (1 / (k : ℝ)))
      (isCoboundedUnder_le_of_le atTop (fun k => Real.rpow_nonneg (hv k) _))
    rw [hgrowth]
    exact max_lt hr hL
  obtain ⟨n, hnroot, hnpos⟩ := (hfreq.and_eventually (eventually_ge_atTop 1)).exists
  have hn : n ≠ 0 := by omega
  let c := Real.rpow (v n) (1 / (n : ℝ))
  have hc : 0 < c := lt_of_le_of_lt (le_max_right r 0) hnroot
  have hrc : r < c := lt_of_le_of_lt (le_max_left r 0) hnroot
  have hroot : c ^ n = v n := by
    dsimp [c]
    rw [one_div]
    exact Real.rpow_inv_natCast_pow (hv n) hn
  -- A single coefficient controls all multiples of its degree.
  have hmult (j : ℕ) : v n ^ j ≤ v (j * n) := by
    induction j with
    | zero => simp [hv0]
    | succ j ih =>
      calc
        v n ^ (j + 1) = v n ^ j * v n := pow_succ _ _
        _ ≤ v (j * n) * v n := mul_le_mul_of_nonneg_right ih (hv n)
        _ ≤ v (j * n + n) := hmul _ _
        _ = v ((j + 1) * n) := by rw [Nat.add_mul, one_mul]
  have hcoef (j : ℕ) : c ^ (j * n) ≤ u (j * n) := by
    calc
      c ^ (j * n) = (c ^ n) ^ j := by rw [Nat.mul_comm j n, pow_mul]
      _ = v n ^ j := by rw [hroot]
      _ ≤ v (j * n) := hmult j
      _ ≤ u (j * n) := hvu _
  have hu (k : ℕ) : 0 ≤ u k := (hv k).trans (hvu k)
  -- The polynomial loss contributes only constants/α and log α/α.
  have hloglim : Tendsto (fun α : ℝ => Real.log α / α) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlim : Tendsto (fun α : ℝ =>
      c - ((Real.log (n : ℝ) + (n : ℝ) * Real.log c) / α +
        (n : ℝ) * (Real.log α / α))) atTop (𝓝 c) := by
    have hconst : Tendsto (fun α : ℝ =>
        (Real.log (n : ℝ) + (n : ℝ) * Real.log c) / α) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [mul_zero, add_zero, sub_zero] using
      (tendsto_const_nhds (x := c)).sub
        (hconst.add ((tendsto_const_nhds (x := (n : ℝ))).mul hloglim))
  filter_upwards [(tendsto_order.mp hlim).1 r hrc,
    eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (1 / c)] with α hrα hα hlarge
  have hx : 1 ≤ α * c := (div_le_iff₀ hc).mp hlarge
  have hB : 0 < exponentialAverage u α := by
    have h := (average_summable hu huL hα.le).le_tsum 0
      (fun k _ => mul_nonneg (by positivity) (hu k))
    have h1 : 1 ≤ exponentialAverage u α := by
      simpa [exponentialAverage, hu0] using h
    exact zero_lt_one.trans_le h1
  have hexp := exp_le_polynomial_average hu huL hα.le hn hx hcoef
  have hlog := Real.log_le_log (Real.exp_pos (α * c)) hexp
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [Real.log_exp, Real.log_mul (mul_ne_zero hnR (pow_ne_zero _ (mul_pos hα hc).ne')) hB.ne',
    Real.log_mul hnR (pow_ne_zero _ (mul_pos hα hc).ne'), Real.log_pow,
    Real.log_mul hα.ne' hc.ne'] at hlog
  refine hrα.trans_le ((le_div_iff₀ hα).mpr ?_)
  have hid : (c - ((Real.log (n : ℝ) + (n : ℝ) * Real.log c) / α +
      (n : ℝ) * (Real.log α / α))) * α =
      α * c - (Real.log (n : ℝ) + (n : ℝ) * (Real.log α + Real.log c)) := by
    field_simp
    ring
  rw [hid]
  linarith

end HamblyLyonsPoissonLength.Root_ExponentialAverageLowerBound
