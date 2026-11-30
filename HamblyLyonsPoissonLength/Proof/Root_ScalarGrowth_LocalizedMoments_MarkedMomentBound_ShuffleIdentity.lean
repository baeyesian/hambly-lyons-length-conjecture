import Mathlib
import HamblyLyonsPoissonLength.MarkedRiemannSums
import HamblyLyonsPoissonLength.Thm.Root_CSupermultiplicative_CoordinateShuffle
import HamblyLyonsPoissonLength.Thm.Root_ScalarGrowth_LocalizedMoments_MarkedMomentBound_ShuffleIdentity_Quadrature

open scoped BigOperators Topology
open Filter Set MeasureTheory HamblyLyons HamblyLyons.Localization
open HamblyLyons.Localization.MarkedShuffle HamblyLyons.Localization.MarkedRiemannSums
open HamblyLyonsPoissonLength.Root_CSupermultiplicative_CoordinateShuffle
open Classical

noncomputable section
set_option Elab.async false
namespace HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_MarkedMomentBound_ShuffleIdentity

def unsort {I : Type*} [Fintype I] (N : ℕ)
    (p : (I ≃ Fin (Fintype.card I)) ×
      {j : Fin (Fintype.card I) → Fin N // StrictMono j}) :
    {x : I → Fin N // Function.Injective x} :=
  ⟨p.2.val ∘ p.1, p.2.property.injective.comp p.1.injective⟩

lemma unsort_injective {I : Type*} [Fintype I] (N : ℕ) :
    Function.Injective (unsort (I := I) N) := by
  rintro ⟨e, j, hj⟩ ⟨e', j', hj'⟩ h
  have hfun : j ∘ e = j' ∘ e' := congrArg Subtype.val h
  have hr : Set.range j = Set.range j' := by
    have := congrArg Set.range hfun
    simpa only [Set.range_comp, Equiv.range_eq_univ, Set.image_univ] using this
  have heq : j = j' := (hj.range_inj hj').mp hr
  subst j'
  have he : e = e' := Equiv.ext fun i => hj.injective (congrFun hfun i)
  subst e'
  rfl

lemma unsort_surjective {I : Type*} [Fintype I] (N : ℕ) :
    Function.Surjective (unsort (I := I) N) := by
  classical
  rintro ⟨x, hx⟩
  let s := Finset.univ.image x
  have hs : s.card = Fintype.card I := by
    simp [s, Finset.card_image_of_injective _ hx]
  let g : I ≃ s := Equiv.ofBijective
    (fun i => ⟨x i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun i j h => hx (congrArg Subtype.val h), by
      rintro ⟨z, hz⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
      exact ⟨i, Subtype.ext hi⟩⟩
  let e := g.trans (s.orderIsoOfFin hs).symm.toEquiv
  refine ⟨⟨e, s.orderEmbOfFin hs, (s.orderEmbOfFin hs).strictMono⟩, ?_⟩
  apply Subtype.ext
  funext i
  change ((s.orderIsoOfFin hs) ((s.orderIsoOfFin hs).symm (g i)) : Fin N) = x i
  simp only [OrderIso.apply_symm_apply]
  rfl

/-- Every injection into a finite linear order has a unique increasing enumeration
of its image and a unique assignment of ranks to its labels. -/
lemma sort_sum {I : Type*} [Fintype I] [DecidableEq I] (N : ℕ) (W : (I → Fin N) → ℝ) :
    (∑ x : I → Fin N, if Function.Injective x then W x else 0) =
      ∑ e : I ≃ Fin (Fintype.card I), ∑ j : Fin (Fintype.card I) → Fin N,
        if StrictMono j then W (j ∘ e) else 0 := by
  let E := Equiv.ofBijective (unsort (I := I) N) ⟨unsort_injective N, unsort_surjective N⟩
  rw [← sum_subtype_ite (Function.Injective) W, ← E.sum_comp]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  exact sum_subtype_ite (fun j : Fin (Fintype.card I) → Fin N => StrictMono j)
    (fun j => W (j ∘ e))

lemma respects_sorted {d m k N : ℕ} {P : PrefixMonomial d m}
    (e : Placement P k) {j : Fin (Fintype.card (Letters P k)) → Fin N}
    (hj : StrictMono j) : Respects (j ∘ e) ↔ Admissible e := by
  simp only [Respects, Admissible, Function.comp_apply, StrictMono, hj.lt_iff_lt]

lemma covector_sorted {d m k N : ℕ} {P : PrefixMonomial d m}
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ) (w : Fin m → Fin d)
    (e : Placement P k) {j : Fin (Fintype.card (Letters P k)) → Fin N}
    (hj : StrictMono j) (a : Letters P k) :
    letterCovector ℓ w (j ∘ e) a = covectors ℓ w e (e a) := by
  have hg : cellGap (j ∘ e) a = gap e a := by
    apply Fin.ext
    simp only [cellGap, gap, Function.comp_apply, hj.lt_iff_lt]
  cases a with
  | inl i => simpa [letterCovector, covectors] using congrArg ℓ hg
  | inr a => cases a with
    | inl i => simp [letterCovector, covectors]
    | inr a => rcases a with ⟨j, i⟩; simp [letterCovector, covectors]

/-- Expanding the Euclidean basis commutes with the ordered cell sum. -/
lemma scalar_sum_evaluation {d q : ℕ} (γ : BVPath d) (n : ℕ)
    (F : Fin q → Space d →L[ℝ] ℝ) :
    scalarEvaluation (signatureSum γ q n) F =
      ∑ j : Fin q → Fin (n + 1), if StrictMono j then
        ∏ i, F i (increment γ n (j i)) else 0 := by
  classical
  have hv (v : Space d) : (∑ a : Fin d, v a • EuclideanSpace.single a 1) = v := by
    simpa using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  simp only [scalarEvaluation, signatureSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : StrictMono j
  · simp only [if_pos hj, ← Finset.prod_mul_distrib]
    change (∑ v : Fin q → Fin d, ∏ i, (increment γ n (j i)) (v i) *
      F i (EuclideanSpace.single (v i) 1)) = _
    rw [← Fintype.prod_sum (fun i a => (increment γ n (j i)) a *
      F i (EuclideanSpace.single a 1))]
    apply Finset.prod_congr rfl
    intro i _
    have h := congrArg (F i) (hv (increment γ n (j i)))
    simpa [map_sum, map_smul, increment] using h
  · simp [hj]

/-- Sorting distinct cells gives exactly the marked permutation sum at every mesh. -/
lemma distinct_sum {d m : ℕ} (γ : BVPath d)
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ) (w : Fin m → Fin d)
    (P : PrefixMonomial d m) (k n : ℕ) :
    (∑ x : Letters P k → Fin (n + 1),
      if Function.Injective x then (if Respects x then term γ ℓ w n x else 0) else 0) =
      ∑ e : Placement P k, if Admissible e then
        scalarEvaluation (signatureSum γ (Fintype.card (Letters P k)) n) (covectors ℓ w e)
        else 0 := by
  classical
  refine (sort_sum (n + 1) (fun x : Letters P k → Fin (n + 1) =>
    if Respects x then term γ ℓ w n x else 0)).trans ?_
  apply Finset.sum_congr rfl
  intro e _
  rw [scalar_sum_evaluation]
  by_cases he : Admissible e
  · rw [if_pos he]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : StrictMono j
    · rw [if_pos hj, if_pos ((respects_sorted e hj).mpr he)]
      unfold term
      simp_rw [covector_sorted ℓ w e hj]
      simpa only [if_pos hj, Function.comp_apply] using
        e.prod_comp (fun r => covectors ℓ w e r (increment γ n (j r)))
    · simp [hj]
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : StrictMono j
    · simp [hj, (respects_sorted e hj).not.mpr he]
    · simp [hj]

/-- A prescribed pair of equal cells costs one maximal cell mass. -/
lemma collision_pair_bound (q N : ℕ) (a : Fin N → ℝ) (ha : ∀ z, 0 ≤ a z)
    (δ : ℝ) (hδ : ∀ z, a z ≤ δ) (i j : Fin (q + 1)) (hij : i ≠ j) :
    (∑ x : Fin (q + 1) → Fin N,
      if x i = x j then ∏ l, a (x l) else 0) ≤ δ * (∑ z, a z) ^ q := by
  obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hij
  rw [← (Fin.insertNthEquiv (fun _ : Fin (q + 1) => Fin N) j).sum_comp]
  simp only [Fintype.sum_prod_type, Fin.insertNthEquiv, Equiv.coe_fn_mk,
    Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hp (z : Fin N) (v : Fin q → Fin N) :
      (∏ l, a (Fin.insertNth (α := fun _ : Fin (q + 1) => Fin N) j z v l)) =
        a z * ∏ l, a (v l) := by
    rw [← Fin.prod_insertNth j (a z) (fun l => a (v l))]
    apply Finset.prod_congr rfl
    intro l _
    refine Fin.succAboveCases j ?_ ?_ l
    · simp
    · intro i; simp
  simp_rw [hp]
  rw [Finset.sum_comm]
  calc
    _ = ∑ v : Fin q → Fin N, a (v i') * ∏ l, a (v l) := by simp
    _ ≤ ∑ v : Fin q → Fin N, δ * ∏ l, a (v l) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hδ _)
        (Finset.prod_nonneg fun l _ => ha _)
    _ = _ := by
      rw [← Finset.mul_sum, ← Fintype.prod_sum]
      simp

/-- A union bound over pairs controls all noninjective assignments. -/
lemma collisions_bound (q N : ℕ) (a : Fin N → ℝ) (ha : ∀ z, 0 ≤ a z)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : ∀ z, a z ≤ δ) :
    (∑ x : Fin q → Fin N, if ¬ Function.Injective x then ∏ l, a (x l) else 0) ≤
      (q : ℝ) ^ 2 * (δ * (∑ z, a z) ^ (q - 1)) := by
  cases q with
  | zero => simp [Function.Injective]
  | succ q =>
    have hp (x : Fin (q + 1) → Fin N) :
        (if ¬ Function.Injective x then ∏ l, a (x l) else 0) ≤
          ∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
            if i ≠ j ∧ x i = x j then ∏ l, a (x l) else 0 := by
      have hnonneg : 0 ≤ ∏ l, a (x l) := Finset.prod_nonneg fun l _ => ha _
      have ht (i j : Fin (q + 1)) :
          0 ≤ if i ≠ j ∧ x i = x j then ∏ l, a (x l) else 0 := by
        split <;> positivity
      by_cases hx : Function.Injective x
      · simp only [hx, not_true_eq_false, if_false]
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ht i j
      · have hex : ∃ i j, i ≠ j ∧ x i = x j := by
          by_contra! h
          apply hx
          intro i j hij
          by_contra hne
          exact h i j hne hij
        obtain ⟨i, j, hij⟩ := hex
        rw [if_pos hx]
        calc
          _ ≤ ∑ l : Fin (q + 1), if i ≠ l ∧ x i = x l then ∏ r, a (x r) else 0 := by
            simpa [hij] using Finset.single_le_sum (fun l _ => ht i l) (Finset.mem_univ j)
          _ ≤ _ := Finset.single_le_sum
            (fun l _ => Finset.sum_nonneg fun r _ => ht l r) (Finset.mem_univ i)
    calc
      _ ≤ ∑ x : Fin (q + 1) → Fin N, ∑ i : Fin (q + 1), ∑ j : Fin (q + 1),
          if i ≠ j ∧ x i = x j then ∏ l, a (x l) else 0 :=
        Finset.sum_le_sum fun x _ => hp x
      _ = ∑ i : Fin (q + 1), ∑ j : Fin (q + 1), ∑ x : Fin (q + 1) → Fin N,
          if i ≠ j ∧ x i = x j then ∏ l, a (x l) else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ ≤ ∑ _i : Fin (q + 1), ∑ _j : Fin (q + 1), δ * (∑ z, a z) ^ q := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        by_cases hij : i = j
        · simp only [hij, ne_eq, not_true_eq_false, false_and, if_false,
            Finset.sum_const_zero]
          exact mul_nonneg hδ0 (pow_nonneg (Finset.sum_nonneg fun z _ => ha z) _)
        · simpa only [hij, ne_eq, not_false_eq_true, true_and] using
            collision_pair_bound q N a ha δ hδ i j hij
      _ = _ := by simp [pow_two, mul_assoc]

lemma collisions_bound_fintype {I : Type*} [Fintype I] [DecidableEq I] (N : ℕ)
    (a : Fin N → ℝ) (ha : ∀ z, 0 ≤ a z)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : ∀ z, a z ≤ δ) :
    (∑ x : I → Fin N, if ¬ Function.Injective x then ∏ l, a (x l) else 0) ≤
      (Fintype.card I : ℝ) ^ 2 * (δ * (∑ z, a z) ^ (Fintype.card I - 1)) := by
  let e := Fintype.equivFin I
  let E : (Fin (Fintype.card I) → Fin N) ≃ (I → Fin N) :=
    Equiv.arrowCongr e.symm (Equiv.refl _)
  rw [← E.sum_comp]
  have h (x : Fin (Fintype.card I) → Fin N) :
      Function.Injective (E x) ↔ Function.Injective x := by
    change Function.Injective (x ∘ e) ↔ _
    exact Function.Injective.of_comp_iff' x e.bijective
  simp_rw [h]
  have hp (x : Fin (Fintype.card I) → Fin N) :
      (∏ l, a (E x l)) = ∏ l, a (x l) := e.prod_comp (fun l => a (x l))
  simp_rw [hp]
  exact collisions_bound _ _ a ha δ hδ0 hδ

lemma letter_norm_bound {d m k N : ℕ} {P : PrefixMonomial d m}
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ) (w : Fin m → Fin d)
    (C : ℝ) (hC : 1 ≤ C) (hℓ : ∀ i, ‖ℓ i‖ ≤ C)
    (x : Letters P k → Fin N) (a : Letters P k) :
    ‖letterCovector ℓ w x a‖ ≤ C := by
  have hp (i : Fin d) : ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ ≤ C := by
    refine le_trans ?_ hC
    apply (EuclideanSpace.proj (𝕜 := ℝ) i).opNorm_le_bound (by norm_num)
    intro v
    simpa using PiLp.norm_apply_le (p := 2) v i
  rcases a with i | (i | ⟨j, i⟩)
  · exact hℓ _
  · exact hp _
  · exact hp _

lemma term_bound {d m k : ℕ} {P : PrefixMonomial d m} (γ : BVPath d)
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ) (w : Fin m → Fin d)
    (C : ℝ) (hC : 1 ≤ C) (hℓ : ∀ i, ‖ℓ i‖ ≤ C)
    (n : ℕ) (x : Letters P k → Fin (n + 1)) :
    |term γ ℓ w n x| ≤ C ^ Fintype.card (Letters P k) * ∏ a, ‖increment γ n (x a)‖ := by
  rw [term, Finset.abs_prod]
  calc
    _ ≤ ∏ a : Letters P k, C * ‖increment γ n (x a)‖ := by
      apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
      intro a _
      exact ((letterCovector ℓ w x a).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (letter_norm_bound ℓ w C hC hℓ x a) (norm_nonneg _))
    _ = _ := by simp [Finset.prod_mul_distrib]

/-- The entire error is supported on repeated cells; its other factors have a
uniform bound in terms of the path variation and the given covectors. -/
lemma marked_error_bound {d m : ℕ} (γ : BVPath d)
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ) (w : Fin m → Fin d)
    (P : PrefixMonomial d m) (k n : ℕ)
    (C : ℝ) (hC : 1 ≤ C) (hℓ : ∀ i, ‖ℓ i‖ ≤ C)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : ∀ z, ‖increment γ n z‖ ≤ δ) :
    |labeledSum γ ℓ w P k n -
      ∑ e : Placement P k, if Admissible e then
        scalarEvaluation (signatureSum γ (Fintype.card (Letters P k)) n) (covectors ℓ w e)
        else 0| ≤
      C ^ Fintype.card (Letters P k) * (Fintype.card (Letters P k) : ℝ) ^ 2 *
        (δ * length γ ^ (Fintype.card (Letters P k) - 1)) := by
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  rw [← distinct_sum γ ℓ w P k n, labeledSum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x : Letters P k → Fin (n + 1),
        if ¬ Function.Injective x then
          C ^ Fintype.card (Letters P k) * ∏ a, ‖increment γ n (x a)‖ else 0 := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : Function.Injective x
      · simp [hx]
      · by_cases hr : Respects x
        · simpa [hx, hr] using term_bound γ ℓ w C hC hℓ n x
        · simp only [hx, hr, if_false, sub_self, abs_zero, not_false_eq_true, if_true]
          positivity
    _ = C ^ Fintype.card (Letters P k) *
        ∑ x : Letters P k → Fin (n + 1),
          if ¬ Function.Injective x then ∏ a, ‖increment γ n (x a)‖ else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      split <;> simp
    _ ≤ C ^ Fintype.card (Letters P k) *
        ((Fintype.card (Letters P k) : ℝ) ^ 2 *
          (δ * (∑ z, ‖increment γ n z‖) ^ (Fintype.card (Letters P k) - 1))) :=
      mul_le_mul_of_nonneg_left
        (collisions_bound_fintype (I := Letters P k) (n + 1) _ (fun _ => norm_nonneg _)
          δ hδ0 hδ) (pow_nonneg hC0 _)
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hC0 _)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_left _ hδ0
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Root_BLeLengthPow.partition_length_le γ n) _

/-- Continuity makes the maximal cell increment tend to zero, so collisions
vanish even though the number of assignments grows with the partition. -/
lemma marked_error_tendsto {d m : ℕ} (γ : BVPath d)
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ) (w : Fin m → Fin d)
    (P : PrefixMonomial d m) (k : ℕ) :
    Tendsto (fun n => labeledSum γ ℓ w P k n -
      ∑ e : Placement P k, if Admissible e then
        scalarEvaluation (signatureSum γ (Fintype.card (Letters P k)) n) (covectors ℓ w e)
        else 0) atTop (𝓝 0) := by
  let C : ℝ := 1 + ∑ i, ‖ℓ i‖
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hℓ (i : Fin (m + 1)) : ‖ℓ i‖ ≤ C := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun i => ‖ℓ i‖)
      (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    dsimp [C]
    linarith
  let B := C ^ Fintype.card (Letters P k) * (Fintype.card (Letters P k) : ℝ) ^ 2 *
    length γ ^ (Fintype.card (Letters P k) - 1)
  have hB : 0 ≤ B := by dsimp [B, C, length]; positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / (B + 1) := div_pos hε (by positivity)
  filter_upwards [increments_small γ hδ] with n hn
  have h := marked_error_bound γ ℓ w P k n C hC hℓ (ε / (B + 1)) hδ.le
    (fun z => (hn z).le)
  rw [Real.dist_eq, sub_zero]
  calc
    _ ≤ (ε / (B + 1)) * B := by convert h using 1; dsimp [B]; ring
    _ < (ε / (B + 1)) * (B + 1) := mul_lt_mul_of_pos_left (by linarith) hδ
    _ = ε := div_mul_cancel₀ ε (by positivity)

end HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_MarkedMomentBound_ShuffleIdentity

open HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_MarkedMomentBound_ShuffleIdentity

theorem HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_MarkedMomentBound_ShuffleIdentity.solution
    {d m : ℕ} (γ : BVPath d)
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ)
    (w : Fin m → Fin d) (P : PrefixMonomial d m) (hP : Continuous (weight γ P))
    (k : ℕ) :
    (∑ ε : Fin m → Bool, ∫ t, signedWeight γ P ε t * phase γ ℓ t ^ k
      ∂simplexMeasure γ w ε) =
      ∑ e : Placement P k, if Admissible e then
        scalarEvaluation (signature γ (Fintype.card (Letters P k))) (covectors ℓ w e)
        else 0 := by
  have hsum : Tendsto (fun n =>
      ∑ e : Placement P k, if Admissible e then
        scalarEvaluation (signatureSum γ (Fintype.card (Letters P k)) n) (covectors ℓ w e)
        else 0) atTop
      (𝓝 (∑ e : Placement P k, if Admissible e then
        scalarEvaluation (signature γ (Fintype.card (Letters P k))) (covectors ℓ w e)
        else 0)) := by
    apply tendsto_finsetSum
    intro e _
    by_cases he : Admissible e
    · simp only [if_pos he, scalarEvaluation]
      exact tendsto_finsetSum _ fun v _ =>
        (HamblyLyonsPoissonLength.Root_SignatureSumTendsto γ _ v).mul tendsto_const_nhds
    · simp only [if_neg he]
      exact tendsto_const_nhds
  have hquad := HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_MarkedMomentBound_ShuffleIdentity_Quadrature
    γ ℓ w P hP k
  exact sub_eq_zero.mp (tendsto_nhds_unique (hquad.sub hsum) (marked_error_tendsto γ ℓ w P k))
