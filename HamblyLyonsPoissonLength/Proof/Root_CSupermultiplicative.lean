import Mathlib
import HamblyLyonsPoissonLength.Defs
import HamblyLyonsPoissonLength.Scalar
import HamblyLyonsPoissonLength.Thm.Root_CSupermultiplicative_CoordinateShuffle

open scoped BigOperators Topology
open Filter Set HamblyLyons

noncomputable section
namespace HamblyLyonsPoissonLength.Root_CSupermultiplicative

lemma scalar_bdd {d k : ℕ} (x : Tensor d k) :
    BddAbove {z : ℝ | ∃ ℓ : Fin k → Space d →L[ℝ] ℝ,
      (∀ i, ‖ℓ i‖ ≤ 1) ∧ z = |scalarEvaluation x ℓ|} := by
  classical
  refine ⟨∑ w, |x w|, ?_⟩
  rintro z ⟨ℓ, hℓ, rfl⟩
  unfold scalarEvaluation
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  apply Finset.prod_le_one (fun i _ => abs_nonneg _)
  intro i _
  calc
    |ℓ i (EuclideanSpace.single (w i) 1)| ≤ ‖ℓ i‖ * ‖EuclideanSpace.single (w i) (1 : ℝ)‖ :=
      (ℓ i).le_opNorm _
    _ ≤ 1 := by simpa using hℓ i

lemma scalar_nonempty {d k : ℕ} (x : Tensor d k) :
    {z : ℝ | ∃ ℓ : Fin k → Space d →L[ℝ] ℝ,
      (∀ i, ‖ℓ i‖ ≤ 1) ∧ z = |scalarEvaluation x ℓ|}.Nonempty :=
  ⟨|scalarEvaluation x (fun _ => 0)|, fun _ => 0, by simp, rfl⟩

lemma scalar_nonneg {d k : ℕ} (x : Tensor d k) : 0 ≤ scalarTensorNorm x := by
  apply Real.sSup_nonneg
  rintro z ⟨ℓ, hℓ, rfl⟩
  exact abs_nonneg _

lemma evaluation_le {d k : ℕ} (x : Tensor d k)
    (ℓ : Fin k → Space d →L[ℝ] ℝ) (hℓ : ∀ i, ‖ℓ i‖ ≤ 1) :
    |scalarEvaluation x ℓ| ≤ scalarTensorNorm x :=
  le_csSup (scalar_bdd x) ⟨ℓ, hℓ, rfl⟩

/-- Reindex the tensor-coordinate sum through an interleaving of two words. -/
lemma interleave_evaluation {d p q : ℕ} (x : Tensor d (p + q))
    (e : Fin p ⊕ Fin q ≃ Fin (p + q))
    (ℓ : Fin p → Space d →L[ℝ] ℝ) (m : Fin q → Space d →L[ℝ] ℝ) :
    (∑ w : Fin p → Fin d, ∑ v : Fin q → Fin d,
      x (Sum.elim w v ∘ e.symm) *
        ((∏ i, ℓ i (EuclideanSpace.single (w i) 1)) *
          ∏ j, m j (EuclideanSpace.single (v j) 1))) =
      scalarEvaluation x (Sum.elim ℓ m ∘ e.symm) := by
  classical
  let E : ((Fin p → Fin d) × (Fin q → Fin d)) ≃ (Fin (p + q) → Fin d) :=
    (Equiv.sumArrowEquivProdArrow (Fin p) (Fin q) (Fin d)).symm.trans
      (e.arrowCongr (Equiv.refl (Fin d)))
  rw [← Fintype.sum_prod_type (f := fun z : (Fin p → Fin d) × (Fin q → Fin d) =>
    x (Sum.elim z.1 z.2 ∘ e.symm) *
      ((∏ i, ℓ i (EuclideanSpace.single (z.1 i) 1)) *
        ∏ j, m j (EuclideanSpace.single (z.2 j) 1)))]
  unfold scalarEvaluation
  apply Fintype.sum_equiv E
  rintro ⟨w, v⟩
  change x (Sum.elim w v ∘ e.symm) * _ = x (Sum.elim w v ∘ e.symm) * _
  congr 1
  calc
    _ = ∏ i : Fin p ⊕ Fin q,
        (Sum.elim ℓ m i) (EuclideanSpace.single (Sum.elim w v i) 1) :=
      (Fintype.prod_sum_type _).symm
    _ = _ := Fintype.prod_equiv e _ _ (by intro i; cases i <;> simp [E])

abbrev Shuffles (p q : ℕ) := {s : Finset (Fin (p + q)) // s.card = p}

def shuffleEquiv {p q : ℕ} (s : Shuffles p q) : Fin p ⊕ Fin q ≃ Fin (p + q) :=
  finSumEquivOfFinset s.property (by simp [Finset.card_compl, s.property])

/-- Multilinearity upgrades the coordinate shuffle identity to arbitrary covectors. -/
lemma scalar_shuffle {d p q : ℕ} (γ : BVPath d)
    (hshuffle : ∀ (w : Fin p → Fin d) (v : Fin q → Fin d),
      signature γ p w * signature γ q v =
        ∑ s : Shuffles p q,
          signature γ (p + q) (Sum.elim w v ∘ (shuffleEquiv s).symm))
    (ℓ : Fin p → Space d →L[ℝ] ℝ) (m : Fin q → Space d →L[ℝ] ℝ) :
    scalarEvaluation (signature γ p) ℓ * scalarEvaluation (signature γ q) m =
      ∑ s : Shuffles p q,
        scalarEvaluation (signature γ (p + q)) (Sum.elim ℓ m ∘ (shuffleEquiv s).symm) := by
  classical
  calc
    _ = ∑ w : Fin p → Fin d, ∑ v : Fin q → Fin d,
        (signature γ p w * signature γ q v) *
          ((∏ i, ℓ i (EuclideanSpace.single (w i) 1)) *
            ∏ j, m j (EuclideanSpace.single (v j) 1)) := by
      simp only [scalarEvaluation, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = ∑ s : Shuffles p q, ∑ w : Fin p → Fin d, ∑ v : Fin q → Fin d,
        signature γ (p + q) (Sum.elim w v ∘ (shuffleEquiv s).symm) *
          ((∏ i, ℓ i (EuclideanSpace.single (w i) 1)) *
            ∏ j, m j (EuclideanSpace.single (v j) 1)) := by
      simp_rw [hshuffle, Finset.sum_mul]
      conv_lhs =>
        arg 2
        intro w
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      exact interleave_evaluation _ _ _ _

/-- Bound the supremum after multiplication by a fixed nonnegative scalar. -/
lemma scalar_norm_mul_le {d k : ℕ} (x : Tensor d k) {a M : ℝ}
    (ha : 0 ≤ a) (hM : 0 ≤ M)
    (h : ∀ ℓ : Fin k → Space d →L[ℝ] ℝ,
      (∀ i, ‖ℓ i‖ ≤ 1) → |scalarEvaluation x ℓ| * a ≤ M) :
    scalarTensorNorm x * a ≤ M := by
  by_cases hzero : a = 0
  · simpa [hzero] using hM
  have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm hzero)
  apply (le_div_iff₀ hpos).mp
  apply csSup_le (scalar_nonempty x)
  rintro z ⟨ℓ, hℓ, rfl⟩
  exact (le_div_iff₀ hpos).mpr (h ℓ hℓ)

/-- Each shuffle is admissible for the injective norm, and there are binomially many. -/
lemma norm_shuffle_bound {d p q : ℕ} (γ : BVPath d)
    (hshuffle : ∀ (w : Fin p → Fin d) (v : Fin q → Fin d),
      signature γ p w * signature γ q v =
        ∑ s : Shuffles p q,
          signature γ (p + q) (Sum.elim w v ∘ (shuffleEquiv s).symm)) :
    scalarTensorNorm (signature γ p) * scalarTensorNorm (signature γ q) ≤
      ((p + q).choose p : ℝ) * scalarTensorNorm (signature γ (p + q)) := by
  classical
  have hnonneg : 0 ≤ ((p + q).choose p : ℝ) *
      scalarTensorNorm (signature γ (p + q)) :=
    mul_nonneg (Nat.cast_nonneg _) (scalar_nonneg _)
  apply scalar_norm_mul_le _ (scalar_nonneg _) hnonneg
  intro ℓ hℓ
  rw [mul_comm]
  apply scalar_norm_mul_le _ (abs_nonneg _) hnonneg
  intro m hm
  rw [mul_comm, ← abs_mul, scalar_shuffle γ hshuffle ℓ m]
  calc
    _ ≤ ∑ s : Shuffles p q,
        |scalarEvaluation (signature γ (p + q))
          (Sum.elim ℓ m ∘ (shuffleEquiv s).symm)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Shuffles p q, scalarTensorNorm (signature γ (p + q)) := by
      apply Finset.sum_le_sum
      intro s _
      apply evaluation_le
      intro i
      change ‖Sum.elim ℓ m ((shuffleEquiv s).symm i)‖ ≤ 1
      cases (shuffleEquiv s).symm i with
      | inl j => exact hℓ j
      | inr j => exact hm j
    _ = _ := by simp [Shuffles, Fintype.card_finset_len]

lemma factorial_normalization (p q : ℕ) :
    (p.factorial : ℝ) * (q.factorial : ℝ) * ((p + q).choose p : ℝ) =
      ((p + q).factorial : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p q)
  have h' : (p + q).choose p * p.factorial * q.factorial = (p + q).factorial := by
    simpa using h
  exact_mod_cast (by simpa [mul_comm, mul_left_comm, mul_assoc] using h' :
    p.factorial * q.factorial * (p + q).choose p = (p + q).factorial)

theorem solution_from_shuffle {d : ℕ} (γ : BVPath d) (p q : ℕ)
    (hshuffle : ∀ (w : Fin p → Fin d) (v : Fin q → Fin d),
      signature γ p w * signature γ q v =
        ∑ s : Shuffles p q,
          signature γ (p + q) (Sum.elim w v ∘ (shuffleEquiv s).symm)) :
    c γ p * c γ q ≤ c γ (p + q) := by
  cases p with
  | zero => simp [c]
  | succ p =>
    cases q with
    | zero => simp [c]
    | succ q =>
      have h := mul_le_mul_of_nonneg_left (norm_shuffle_bound γ hshuffle)
        (mul_nonneg (Nat.cast_nonneg (p + 1).factorial)
          (Nat.cast_nonneg (q + 1).factorial) :
          0 ≤ ((p + 1).factorial : ℝ) * ((q + 1).factorial : ℝ))
      calc
        c γ (p + 1) * c γ (q + 1) =
            ((p + 1).factorial : ℝ) * ((q + 1).factorial : ℝ) *
              (scalarTensorNorm (signature γ (p + 1)) *
                scalarTensorNorm (signature γ (q + 1))) := by simp only [c]; ring
        _ ≤ _ := h
        _ = c γ (p + 1 + (q + 1)) := by
          rw [← mul_assoc, factorial_normalization]
          rfl

end HamblyLyonsPoissonLength.Root_CSupermultiplicative

theorem HamblyLyonsPoissonLength.Root_CSupermultiplicative.solution
    {d : ℕ} (γ : BVPath d) (p q : ℕ) :
    c γ p * c γ q ≤ c γ (p + q) := by
  apply HamblyLyonsPoissonLength.Root_CSupermultiplicative.solution_from_shuffle γ p q
  exact HamblyLyonsPoissonLength.Root_CSupermultiplicative_CoordinateShuffle γ p q
