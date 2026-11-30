import Mathlib
import HamblyLyonsPoissonLength.Defs
import HamblyLyonsPoissonLength.Thm.Root_SignatureSumTendsto

open scoped BigOperators Topology
open Filter Set HamblyLyons

namespace HamblyLyonsPoissonLength.Root_BLeLengthPow

/-- Permuting increasing tuples embeds their factorial-many copies into all tuples. -/
lemma ordered_simplex_bound (k m : ℕ) (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (k.factorial : ℝ) * (∑ j : Fin k → Fin m,
      if StrictMono j then ∏ i, a (j i) else 0) ≤ (∑ i, a i) ^ k := by
  classical
  let S := {j : Fin k → Fin m // StrictMono j}
  let e : S × Equiv.Perm (Fin k) → (Fin k → Fin m) := fun p => p.1.val ∘ p.2
  have he : Function.Injective e := by
    rintro ⟨⟨j, hj⟩, σ⟩ ⟨⟨l, hl⟩, τ⟩ h
    have hfun : j ∘ σ = l ∘ τ := h
    have hr : Set.range j = Set.range l := by
      have := congrArg Set.range hfun
      simpa only [Set.range_comp, Equiv.range_eq_univ, Set.image_univ] using this
    have hjl : j = l := (hj.range_inj hl).mp hr
    subst l
    have hστ : σ = τ := by
      apply Equiv.ext
      intro i
      exact hj.injective (congrFun hfun i)
    subst τ
    rfl
  have hsum : (∑ p : S × Equiv.Perm (Fin k), ∏ i, a (e p i)) =
      (k.factorial : ℝ) * (∑ j : Fin k → Fin m,
        if StrictMono j then ∏ i, a (j i) else 0) := by
    have hp (j : S) (σ : Equiv.Perm (Fin k)) :
        (∏ i, a (e (j, σ) i)) = ∏ i, a (j.val i) :=
      Equiv.prod_comp σ (fun i => a (j.val i))
    simp_rw [Fintype.sum_prod_type, hp]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype
      (Finset.univ.filter (fun j : Fin k → Fin m => StrictMono j))
      (by intro j; simp) (fun j => ∏ i, a (j i))).symm
  calc
    _ = ∑ p : S × Equiv.Perm (Fin k), ∏ i, a (e p i) := hsum.symm
    _ = ∑ j ∈ Finset.univ.image e, ∏ i, a (j i) :=
      (Finset.sum_image (f := fun j : Fin k → Fin m => ∏ i, a (j i)) he.injOn).symm
    _ ≤ ∑ j : Fin k → Fin m, ∏ i, a (j i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => Finset.prod_nonneg (fun i _ => ha (j i)))
    _ = (∑ i, a i) ^ k := by
      rw [← Fintype.prod_sum]
      simp

/-- Multilinearity expands a product of operators in the Euclidean tensor basis. -/
lemma pure_evaluation {d k : ℕ} (v : Fin k → Space d)
    (F : Fin k → Space d →L[ℝ] Operator d) :
    operatorEvaluation (fun w => ∏ i, v i (w i)) F =
      (List.ofFn (fun i => F i (v i))).prod := by
  classical
  let M := (ContinuousMultilinearMap.mkPiAlgebraFin ℝ k (Operator d)).compContinuousLinearMap F
  have hv : ∀ i, (∑ a : Fin d, v i a • EuclideanSpace.single a 1) = v i := by
    intro i
    simpa using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (v i)
  have h := M.map_sum (fun i a => v i a • EuclideanSpace.single a 1)
  simp only [hv, M.map_smul_univ] at h
  exact h.symm

/-- The uniform partition's polygonal length is at most the path's variation. -/
lemma partition_length_le {d : ℕ} (γ : BVPath d) (n : ℕ) :
    (∑ j : Fin (n + 1),
      ‖γ.path (((j : ℕ) + 1 : ℝ) / (n + 1 : ℝ)) -
        γ.path ((j : ℕ) / (n + 1 : ℝ))‖) ≤ length γ := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h := eVariationOn.sum_le_of_monotoneOn_Iic (f := γ.path)
    (s := Icc 0 1) (n := n + 1) (u := fun i : ℕ => (i : ℝ) / (n + 1 : ℝ))
    (by intro i hi j hj hij; exact div_le_div_of_nonneg_right (by exact_mod_cast hij) hn.le)
    (by
      intro i hi
      exact ⟨div_nonneg (Nat.cast_nonneg _) hn.le,
        (div_le_one hn).mpr (by exact_mod_cast hi)⟩)
  have ht := ENNReal.toReal_mono γ.bv h
  simpa [length, ENNReal.toReal_sum, edist_dist, dist_eq_norm, Finset.sum_range,
    Nat.cast_add, Nat.cast_one] using ht

lemma signatureSum_evaluation {d k : ℕ} (γ : BVPath d) (n : ℕ)
    (F : Fin k → Space d →L[ℝ] Operator d) :
    operatorEvaluation (signatureSum γ k n) F =
      ∑ j : Fin k → Fin (n + 1), if StrictMono j then
        (List.ofFn (fun i => F i
          (γ.path (((j i : ℕ) + 1 : ℝ) / (n + 1 : ℝ)) -
            γ.path ((j i : ℕ) / (n + 1 : ℝ))))).prod else 0 := by
  classical
  simp only [operatorEvaluation, signatureSum]
  conv_lhs =>
    arg 2
    intro w
    rw [Finset.sum_smul (R := ℝ) (M := Operator d)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : StrictMono j
  · simp only [if_pos hj]
    exact pure_evaluation
      (fun i => γ.path (((j i : ℕ) + 1 : ℝ) / (n + 1 : ℝ)) -
        γ.path ((j i : ℕ) / (n + 1 : ℝ))) F
  · simp [hj]

lemma signatureSum_bound {d k : ℕ} (γ : BVPath d) (n : ℕ)
    (F : Fin k → Space d →L[ℝ] Operator d) (hF : ∀ i, ‖F i‖ = 1) :
    (k.factorial : ℝ) * ‖operatorEvaluation (signatureSum γ k n) F‖ ≤ length γ ^ k := by
  classical
  let v : Fin (n + 1) → Space d := fun j =>
    γ.path (((j : ℕ) + 1 : ℝ) / (n + 1 : ℝ)) -
      γ.path ((j : ℕ) / (n + 1 : ℝ))
  have hprod (j : Fin k → Fin (n + 1)) :
      ‖(List.ofFn (fun i => F i (v (j i)))).prod‖ ≤ ∏ i, ‖v (j i)‖ := by
    calc
      _ ≤ ∏ i, ‖F i (v (j i))‖ := by
        simpa only [List.map_ofFn, List.prod_ofFn, Function.comp_def] using
          List.norm_prod_le (List.ofFn (fun i => F i (v (j i))))
      _ ≤ _ := Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => by
        simpa only [hF, one_mul] using (F i).le_opNorm (v (j i)))
  have hnorm : ‖operatorEvaluation (signatureSum γ k n) F‖ ≤
      ∑ j : Fin k → Fin (n + 1), if StrictMono j then ∏ i, ‖v (j i)‖ else 0 := by
    rw [signatureSum_evaluation]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro j _
    by_cases hj : StrictMono j
    · simpa only [if_pos hj] using hprod j
    · simp only [if_neg hj, norm_zero, le_refl]
  calc
    _ ≤ (k.factorial : ℝ) *
        (∑ j : Fin k → Fin (n + 1), if StrictMono j then ∏ i, ‖v (j i)‖ else 0) :=
      mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
    _ ≤ (∑ i, ‖v i‖) ^ k :=
      ordered_simplex_bound k (n + 1) (fun i => ‖v i‖) (fun _ => norm_nonneg _)
    _ ≤ length γ ^ k := pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
      (partition_length_le γ n) k

/-- Coordinate convergence passes the uniform finite-sum bound to the signature. -/
lemma signature_evaluation_bound {d k : ℕ} (γ : BVPath d)
    (F : Fin k → Space d →L[ℝ] Operator d) (hF : ∀ i, ‖F i‖ = 1) :
    (k.factorial : ℝ) * ‖operatorEvaluation (signature γ k) F‖ ≤ length γ ^ k := by
  have ht : Tendsto (fun n => operatorEvaluation (signatureSum γ k n) F) atTop
      (𝓝 (operatorEvaluation (signature γ k) F)) := by
    unfold operatorEvaluation
    exact tendsto_finsetSum _ fun w _ =>
      (HamblyLyonsPoissonLength.Root_SignatureSumTendsto γ k w).smul tendsto_const_nhds
  exact le_of_tendsto' (tendsto_const_nhds.mul ht.norm) (fun n => signatureSum_bound γ n F hF)

theorem solution {d : ℕ} (γ : BVPath d) (k : ℕ) :
    b γ k ≤ length γ ^ k := by
  classical
  cases k with
  | zero => simp [b]
  | succ k =>
    change ((k + 1).factorial : ℝ) * algebraTensorNorm (signature γ (k + 1)) ≤
      length γ ^ (k + 1)
    have hf : (0 : ℝ) < (k + 1).factorial := by exact_mod_cast Nat.factorial_pos (k + 1)
    have hbound : algebraTensorNorm (signature γ (k + 1)) ≤
        length γ ^ (k + 1) / (k + 1).factorial := by
      unfold algebraTensorNorm
      by_cases hs : {z : ℝ | ∃ F : Fin (k + 1) → Space d →L[ℝ] Operator d,
          (∀ i, ‖F i‖ = 1) ∧ z = ‖operatorEvaluation (signature γ (k + 1)) F‖}.Nonempty
      · apply csSup_le hs
        rintro z ⟨F, hF, rfl⟩
        apply (le_div_iff₀ hf).mpr
        simpa only [mul_comm] using signature_evaluation_bound γ F hF
      · rw [Set.not_nonempty_iff_eq_empty.mp hs, Real.sSup_empty]
        exact div_nonneg (pow_nonneg ENNReal.toReal_nonneg _) hf.le
    simpa only [mul_comm] using (le_div_iff₀ hf).mp hbound

end HamblyLyonsPoissonLength.Root_BLeLengthPow
