import HamblyLyonsPoissonLength.Defs
import HamblyLyonsPoissonLength.Scalar
import HamblyLyonsPoissonLength.Thm.Root_SignatureSumTendsto
import HamblyLyonsPoissonLength.Thm.Root_CLeB
import HamblyLyonsPoissonLength.Thm.Root_BLeLengthPow
import HamblyLyonsPoissonLength.Thm.Root_ScalarGrowth
import HamblyLyonsPoissonLength.Thm.Root_CSupermultiplicative
import HamblyLyonsPoissonLength.Thm.Root_ExponentialAverageLowerBound

noncomputable section

open scoped BigOperators Topology
open Filter Set

namespace HamblyLyons

theorem length_nonneg {d : ℕ} (γ : BVPath d) : 0 ≤ length γ :=
  ENNReal.toReal_nonneg

theorem algebraTensorNorm_nonneg {d k : ℕ} (x : Tensor d k) :
    0 ≤ algebraTensorNorm x := by
  apply Real.sSup_nonneg
  rintro z ⟨F, _, rfl⟩
  exact norm_nonneg _

theorem scalarTensorNorm_nonneg {d k : ℕ} (x : Tensor d k) :
    0 ≤ scalarTensorNorm x := by
  apply Real.sSup_nonneg
  rintro z ⟨ℓ, _, rfl⟩
  exact abs_nonneg _

/-- A finite coordinate bound makes the supremum in the specified
operator tensor norm bounded above. -/
theorem operatorEvaluation_bound {d k : ℕ} (x : Tensor d k)
    (F : Fin k → Space d →L[ℝ] Operator d) (hF : ∀ i, ‖F i‖ = 1) :
    ‖operatorEvaluation x F‖ ≤ ∑ w : Fin k → Fin d, |x w| := by
  classical
  unfold operatorEvaluation
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  apply mul_le_of_le_one_right (abs_nonneg _)
  calc
    ‖(List.ofFn (fun i => F i (EuclideanSpace.single (w i) 1))).prod‖ ≤
        ((List.ofFn (fun i => F i (EuclideanSpace.single (w i) 1))).map norm).prod :=
      List.norm_prod_le _
    _ = ∏ i : Fin k, ‖F i (EuclideanSpace.single (w i) 1)‖ := by
      simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply]
    _ ≤ 1 := by
      apply Finset.prod_le_one (fun i _ => norm_nonneg _)
      intro i _
      simpa [hF i, PiLp.norm_single] using
        (F i).le_opNorm (EuclideanSpace.single (w i) 1)

theorem algebraTensorNorm_bddAbove {d k : ℕ} (x : Tensor d k) :
    BddAbove {z : ℝ | ∃ F : Fin k → Space d →L[ℝ] Operator d,
      (∀ i, ‖F i‖ = 1) ∧ z = ‖operatorEvaluation x F‖} := by
  refine ⟨∑ w : Fin k → Fin d, |x w|, ?_⟩
  rintro z ⟨F, hF, rfl⟩
  exact operatorEvaluation_bound x F hF

@[simp] theorem b_zero {d : ℕ} (γ : BVPath d) : b γ 0 = 1 := rfl
@[simp] theorem c_zero {d : ℕ} (γ : BVPath d) : c γ 0 = 1 := rfl

theorem b_nonneg {d : ℕ} (γ : BVPath d) (k : ℕ) : 0 ≤ b γ k := by
  cases k with
  | zero => exact zero_le_one
  | succ k => exact mul_nonneg (Nat.cast_nonneg _) (algebraTensorNorm_nonneg _)

theorem c_nonneg {d : ℕ} (γ : BVPath d) (k : ℕ) : 0 ≤ c γ k := by
  cases k with
  | zero => exact zero_le_one
  | succ k => exact mul_nonneg (Nat.cast_nonneg _) (scalarTensorNorm_nonneg _)

theorem b_eq_of_sameSignature {d : ℕ} {γ η : BVPath d}
    (h : SameSignature γ η) : b γ = b η := by
  funext k
  cases k with
  | zero => rfl
  | succ k => simp only [b, h (k + 1)]

/-- The empty iterated integral is one, also under the ordered-sum
definition used here. -/
theorem signature_zero {d : ℕ} (γ : BVPath d) (w : Fin 0 → Fin d) :
    signature γ 0 w = 1 := by
  have h : Tendsto (fun n => signatureSum γ 0 n w) atTop (𝓝 (1 : ℝ)) := by
    simp [signatureSum, StrictMono]
  exact h.limUnder_eq

/-- The explicit convention b₀ = 1 agrees with the same operator-norm
formula used at every positive degree. -/
theorem b_eq_factorial_mul_norm {d : ℕ} (γ : BVPath d) (k : ℕ) :
    b γ k = (Nat.factorial k : ℝ) * algebraTensorNorm (signature γ k) := by
  classical
  cases k with
  | succ k => rfl
  | zero =>
    have hs : {z : ℝ | ∃ F : Fin 0 → Space d →L[ℝ] Operator d,
        (∀ i, ‖F i‖ = 1) ∧ z = ‖operatorEvaluation (signature γ 0) F‖} = {1} := by
      ext z
      constructor
      · rintro ⟨F, _, rfl⟩
        simp [operatorEvaluation, signature_zero]
      · intro hz
        have hz' : z = 1 := hz
        subst z
        refine ⟨Fin.elim0, (fun i => Fin.elim0 i), ?_⟩
        simp [operatorEvaluation, signature_zero]
    simp only [b, Nat.factorial_zero, Nat.cast_one, one_mul, algebraTensorNorm]
    rw [hs]
    simp

theorem b_le_reduced_length_pow {d : ℕ} {γ η : BVPath d}
    (h : SameSignature γ η) (k : ℕ) : b γ k ≤ length η ^ k := by
  rw [b_eq_of_sameSignature h]
  exact HamblyLyonsPoissonLength.Root_BLeLengthPow η k

/-- Iteration of the shuffle inequality, as used in the Poisson lower
bound. This deduction is independent of signature theory. -/
theorem pow_le_multiple_index {v : ℕ → ℝ} (hv0 : v 0 = 1)
    (hv : ∀ k, 0 ≤ v k) (hmul : ∀ p q, v p * v q ≤ v (p + q))
    (n j : ℕ) : v n ^ j ≤ v (j * n) := by
  induction j with
  | zero => simp [hv0]
  | succ j ih =>
    calc
      v n ^ (j + 1) = v n ^ j * v n := pow_succ _ _
      _ ≤ v (j * n) * v n := mul_le_mul_of_nonneg_right ih (hv n)
      _ ≤ v (j * n + n) := hmul _ _
      _ = v ((j + 1) * n) := by rw [Nat.add_mul, one_mul]

/-- Comparison with the usual exponential series gives actual convergence,
so the `tsum` defining B is not using its nonsummable default. -/
theorem exponentialAverage_summable {u : ℕ → ℝ} {L α : ℝ}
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

theorem one_le_exponentialAverage {u : ℕ → ℝ} {L α : ℝ}
    (hzero : u 0 = 1) (hu : ∀ k, 0 ≤ u k)
    (hbound : ∀ k, u k ≤ L ^ k) (hα : 0 ≤ α) :
    1 ≤ exponentialAverage u α := by
  have h := (exponentialAverage_summable hu hbound hα).le_tsum 0
    (fun k _ => mul_nonneg (by positivity) (hu k))
  simpa [exponentialAverage, hzero] using h

theorem exponentialAverage_le_exp {u : ℕ → ℝ} {L α : ℝ}
    (hu : ∀ k, 0 ≤ u k) (hbound : ∀ k, u k ≤ L ^ k) (hα : 0 ≤ α) :
    exponentialAverage u α ≤ Real.exp (α * L) := by
  have hs : HasSum (fun k : ℕ => (α * L) ^ k / (Nat.factorial k : ℝ))
      (Real.exp (α * L)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (α * L)
  rw [← hs.tsum_eq]
  apply Summable.tsum_le_tsum _ (exponentialAverage_summable hu hbound hα) hs.summable
  intro k
  calc
    α ^ k / (Nat.factorial k : ℝ) * u k ≤
        α ^ k / (Nat.factorial k : ℝ) * L ^ k :=
      mul_le_mul_of_nonneg_left (hbound k) (by positivity)
    _ = (α * L) ^ k / (Nat.factorial k : ℝ) := by rw [mul_pow]; ring

theorem exponentialAverage_growth {u v : ℕ → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hu0 : u 0 = 1) (hv0 : v 0 = 1)
    (hv : ∀ k, 0 ≤ v k) (hvu : ∀ k, v k ≤ u k)
    (huL : ∀ k, u k ≤ L ^ k)
    (hmul : ∀ p q, v p * v q ≤ v (p + q))
    (hgrowth : Filter.limsup
      (fun k : ℕ => Real.rpow (v k) (1 / (k : ℝ))) atTop = L) :
    Tendsto (fun α : ℝ => Real.log (exponentialAverage u α) / α)
      atTop (𝓝 L) := by
  have hu : ∀ k, 0 ≤ u k := fun k => (hv k).trans (hvu k)
  by_cases hz : L = 0
  · rw [hz] at huL ⊢
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with α hα
    have hB : exponentialAverage u α = 1 :=
      le_antisymm (by simpa using exponentialAverage_le_exp hu huL hα)
        (one_le_exponentialAverage hu0 hu huL hα)
    simp [hB]
  · apply tendsto_order.mpr
    refine ⟨HamblyLyonsPoissonLength.Root_ExponentialAverageLowerBound
      (lt_of_le_of_ne hL (Ne.symm hz)) hu0 hv0 hv hvu huL hmul hgrowth, ?_⟩
    intro r hr
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    have hB : 0 < exponentialAverage u α :=
      lt_of_lt_of_le zero_lt_one (one_le_exponentialAverage hu0 hu huL hα.le)
    have hlog : Real.log (exponentialAverage u α) ≤ α * L :=
      (Real.log_le_iff_le_exp hB).mpr (exponentialAverage_le_exp hu huL hα.le)
    exact lt_of_le_of_lt ((div_le_iff₀ hα).mpr (by nlinarith)) hr

theorem poissonAverage_pos {d : ℕ} (γ : BVPath d) {α : ℝ} (hα : 0 ≤ α) :
    0 < poissonAverage γ α := by
  apply mul_pos (Real.exp_pos _)
  exact lt_of_lt_of_le zero_lt_one
    (one_le_exponentialAverage (b_zero γ) (b_nonneg γ)
      (HamblyLyonsPoissonLength.Root_BLeLengthPow γ) hα)

/-- The final cancellation is valid because the generating function is
positive and α is nonzero. -/
theorem poisson_log_identity {d : ℕ} (γ : BVPath d) {α : ℝ} (hα : 0 < α) :
    1 + Real.log (poissonAverage γ α) / α =
      Real.log (exponentialAverage (b γ) α) / α := by
  have hB : 0 < exponentialAverage (b γ) α :=
    lt_of_lt_of_le zero_lt_one
      (one_le_exponentialAverage (b_zero γ) (b_nonneg γ)
        (HamblyLyonsPoissonLength.Root_BLeLengthPow γ) hα.le)
  rw [poissonAverage, Real.log_mul (Real.exp_ne_zero _) (ne_of_gt hB), Real.log_exp]
  field_simp
  ring

end HamblyLyons

open HamblyLyons

/-- For every continuous BV path and every shortest path with the same signature,
one plus the logarithm of its Poisson average divided by the averaging parameter
tends to the shortest path's length as the parameter tends to infinity. -/
theorem HamblyLyonsPoissonLength.Root.solution {d : ℕ} (γ η : BVPath d)
    (hη : IsReducedRepresentative γ η) :
    Tendsto (fun α : ℝ => 1 + Real.log (poissonAverage γ α) / α)
      atTop (𝓝 (length η)) := by
  have hg := exponentialAverage_growth (length_nonneg η) (b_zero γ) (c_zero γ)
    (c_nonneg γ) (HamblyLyonsPoissonLength.Root_CLeB γ) (b_le_reduced_length_pow hη.1)
    (HamblyLyonsPoissonLength.Root_CSupermultiplicative γ)
    (HamblyLyonsPoissonLength.Root_ScalarGrowth γ η hη)
  apply hg.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  exact (poisson_log_identity γ hα).symm
