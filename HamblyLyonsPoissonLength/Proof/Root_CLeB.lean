import Mathlib
import HamblyLyonsPoissonLength.Defs
import HamblyLyonsPoissonLength.Scalar

open scoped BigOperators Topology
open Filter Set HamblyLyons

noncomputable section
namespace HamblyLyonsPoissonLength.Root_CLeB

lemma operator_nonneg {d k : ℕ} (x : Tensor d k) : 0 ≤ algebraTensorNorm x := by
  apply Real.sSup_nonneg
  rintro z ⟨F, hF, rfl⟩
  exact norm_nonneg _

/-- The coordinate ℓ¹ bound makes the operator supremum finite. -/
lemma operator_bdd {d k : ℕ} (x : Tensor d k) :
    BddAbove {z : ℝ | ∃ F : Fin k → Space d →L[ℝ] Operator d,
      (∀ i, ‖F i‖ = 1) ∧ z = ‖operatorEvaluation x F‖} := by
  classical
  refine ⟨∑ w, |x w|, ?_⟩
  rintro z ⟨F, hF, rfl⟩
  unfold operatorEvaluation
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  refine (List.norm_prod_le _).trans ?_
  rw [List.map_ofFn, List.prod_ofFn]
  apply Finset.prod_le_one
  · intros; exact norm_nonneg _
  · intro i _
    simpa [hF i] using (F i).le_opNorm (EuclideanSpace.single (w i) 1)

/-- Scalar multiples of the identity preserve the ordered tensor evaluation. -/
lemma scalar_embedding {d k : ℕ} (x : Tensor d k)
    (ℓ : Fin k → Space d →L[ℝ] ℝ) :
    operatorEvaluation x (fun i => (ℓ i).smulRight (1 : Operator d)) =
      scalarEvaluation x ℓ • (1 : Operator d) := by
  classical
  unfold operatorEvaluation scalarEvaluation
  rw [Finset.sum_smul (R := ℝ) (M := Operator d)]
  apply Finset.sum_congr rfl
  intro w _
  have hprod : (List.ofFn (fun i => (ℓ i).smulRight (1 : Operator d)
      (EuclideanSpace.single (w i) 1))).prod =
      (∏ i, ℓ i (EuclideanSpace.single (w i) 1)) • (1 : Operator d) := by
    simpa only [List.map_ofFn, List.prod_ofFn, Function.comp_def, Algebra.algebraMap_eq_smul_one,
      ContinuousLinearMap.smulRight_apply] using
      (map_list_prod (algebraMap ℝ (Operator d))
        (List.ofFn (fun i => ℓ i (EuclideanSpace.single (w i) 1)))).symm
  rw [hprod, smul_smul]

lemma scalar_rescale {d k : ℕ} (x : Tensor d k)
    (ℓ : Fin k → Space d →L[ℝ] ℝ) (a : Fin k → ℝ) :
    scalarEvaluation x (fun i => a i • ℓ i) =
      (∏ i, a i) * scalarEvaluation x ℓ := by
  classical
  unfold scalarEvaluation
  simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

lemma scalar_zero {d k : ℕ} (x : Tensor d k)
    (ℓ : Fin k → Space d →L[ℝ] ℝ) (i : Fin k) (hi : ℓ i = 0) :
    scalarEvaluation x ℓ = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro w _
  have : ∏ j, ℓ j (EuclideanSpace.single (w j) 1) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp [this]

/-- Normalize nonzero covectors to satisfy the operator norm's sphere constraint.
Zero scalar evaluations are handled by nonnegativity, even in dimension zero. -/
lemma scalar_le_operator {d k : ℕ} (x : Tensor d k) :
    scalarTensorNorm x ≤ algebraTensorNorm x := by
  classical
  apply csSup_le
  · exact ⟨|scalarEvaluation x (fun _ => 0)|, fun _ => 0, by simp, rfl⟩
  · rintro z ⟨ℓ, hℓ, rfl⟩
    by_cases heval : scalarEvaluation x ℓ = 0
    · simpa [heval] using operator_nonneg x
    have hnz : ∀ i, ℓ i ≠ 0 := by
      intro i hi
      exact heval (scalar_zero x ℓ i hi)
    let m : Fin k → Space d →L[ℝ] ℝ := fun i => NormedSpace.normalize (ℓ i)
    have hm : ∀ i, ‖m i‖ = 1 := fun i => NormedSpace.norm_normalize (hnz i)
    have hscale : scalarEvaluation x ℓ = (∏ i, ‖ℓ i‖) * scalarEvaluation x m := by
      rw [← scalar_rescale]
      congr 1
      funext i
      exact (NormedSpace.norm_smul_normalize (ℓ i)).symm
    have hprod : 0 ≤ ∏ i, ‖ℓ i‖ := Finset.prod_nonneg (fun i _ => norm_nonneg _)
    have hprod_le : ∏ i, ‖ℓ i‖ ≤ 1 :=
      Finset.prod_le_one (fun i _ => norm_nonneg _) (fun i _ => hℓ i)
    calc
      |scalarEvaluation x ℓ| ≤ |scalarEvaluation x m| := by
        rw [hscale, abs_mul, abs_of_nonneg hprod]
        exact mul_le_of_le_one_left (abs_nonneg _) hprod_le
      _ = ‖operatorEvaluation x (fun i => (m i).smulRight (1 : Operator d))‖ := by
        rw [scalar_embedding, norm_smul, norm_one, mul_one, Real.norm_eq_abs]
      _ ≤ algebraTensorNorm x := by
        apply le_csSup (operator_bdd x)
        refine ⟨fun i => (m i).smulRight (1 : Operator d), ?_, rfl⟩
        intro i
        rw [ContinuousLinearMap.norm_smulRight_apply, hm i, norm_one, mul_one]

end HamblyLyonsPoissonLength.Root_CLeB

theorem HamblyLyonsPoissonLength.Root_CLeB.solution
    {d : ℕ} (γ : BVPath d) (k : ℕ) : c γ k ≤ b γ k := by
  cases k with
  | zero => rfl
  | succ k =>
    exact mul_le_mul_of_nonneg_left
      (HamblyLyonsPoissonLength.Root_CLeB.scalar_le_operator (signature γ (k + 1)))
      (by positivity)
