import HamblyLyonsPoissonLength.PrefixQuadrature
import HamblyLyonsPoissonLength.Thm.Root_ScalarGrowth_LocalizedMoments_MarkedMomentBound_ShuffleIdentity_Quadrature_MarkerQuadrature

open scoped BigOperators Topology
open Filter Set MeasureTheory HamblyLyons HamblyLyons.Localization
open HamblyLyons.Localization.MarkedShuffle HamblyLyons.Localization.MarkedRiemannSums
open HamblyLyons.Localization.PrefixQuadrature

noncomputable section
namespace HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_MarkedMomentBound_ShuffleIdentity_Quadrature

/-- Number of marker cells strictly before a cell. -/
def rank {m N : ℕ} (j : Fin m → Fin N) (z : Fin N) : Fin (m + 1) :=
  ⟨(Finset.univ.filter fun i => j i < z).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m))⟩

/-- Sum of projected increments with the covector selected by the marker gap. -/
def gridPhase {d m : ℕ} (γ : BVPath d) (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ)
    (n : ℕ) (j : Fin m → Fin (n + 1)) : ℝ :=
  ∑ z : Fin (n + 1), ℓ (rank j z) (increment γ n z)

lemma sum_arrow_sum {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B]
    (f : (A ⊕ B → C) → ℝ) :
    (∑ x, f x) = ∑ a : A → C, ∑ b : B → C, f (Sum.elim a b) := by
  classical
  rw [← (Equiv.sumArrowEquivProdArrow A B C).symm.sum_comp f,
    Fintype.sum_prod_type]
  rfl

lemma prod_ite_zero {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p]
    (f : A → ℝ) : (∏ a, if p a then f a else 0) = if ∀ a, p a then ∏ a, f a else 0 := by
  classical
  by_cases h : ∀ a, p a
  · simp [h]
  · rw [if_neg h]
    obtain ⟨a, ha⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha)

/-- Independent prefix words factor even when letters from different words share cells. -/
lemma prefix_factorization {d m N : ℕ} (P : PrefixMonomial d m)
    (j : Fin m → Fin N) (v : (a : Fin P.length) → Fin (P.get a).2.1 → Fin N → ℝ) :
    (∑ y : (Σ a : Fin P.length, Fin (P.get a).2.1) → Fin N,
      if ∀ a, StrictMono (fun i => y ⟨a, i⟩) ∧ ∀ i, y ⟨a, i⟩ < j (P.get a).1
      then ∏ a, ∏ i, v a i (y ⟨a, i⟩) else 0) =
    ∏ a, ∑ x : Fin (P.get a).2.1 → Fin N,
      if StrictMono x ∧ ∀ i, x i < j (P.get a).1 then ∏ i, v a i (x i) else 0 := by
  classical
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv
    (Equiv.piCurry (fun (a : Fin P.length) (_ : Fin (P.get a).2.1) => Fin N)) _ _ ?_
  intro x
  dsimp +instances only [Equiv.piCurry, Equiv.coe_fn_mk, Sigma.curry]
  erw [prod_ite_zero]
  split_ifs <;> first | rfl | contradiction

/-- Separate phase, marker, and prefix assignments; sum the independent phase labels. -/
lemma labeled_factorization {d m : ℕ} (γ : BVPath d)
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ) (w : Fin m → Fin d)
    (P : PrefixMonomial d m) (k n : ℕ) :
    labeledSum γ ℓ w P k n =
    ∑ j : Fin m → Fin (n + 1), if StrictMono j then
      weightSum γ P n j * gridPhase γ ℓ n j ^ k *
        ∏ i, (increment γ n (j i)) (w i) else 0 := by
  classical
  unfold labeledSum Letters
  rw [sum_arrow_sum]
  simp_rw [sum_arrow_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : StrictMono j
  · rw [if_pos hj]
    have hterm (a : Fin k → Fin (n + 1))
        (b : (Σ a : Fin P.length, Fin (P.get a).2.1) → Fin (n + 1)) :
        term γ ℓ w n (Sum.elim a (Sum.elim j b)) =
        (∏ i, ℓ (rank j (a i)) (increment γ n (a i))) *
          (∏ i, (increment γ n (j i)) (w i)) *
          ∏ u, ∏ i, (increment γ n (b ⟨u, i⟩)) ((P.get u).2.2 i) := by
      simp only [term, Fintype.prod_sum_type, Fintype.prod_sigma, letterCovector,
        mul_assoc]
      rfl
    simp_rw [Respects, Sum.elim_inr, Sum.elim_inl, hj, true_and, hterm]
    simp_rw [← mul_ite_zero, ← Finset.mul_sum]
    rw [prefix_factorization P j (fun a i z => (increment γ n z) ((P.get a).2.2 i))]
    change (∑ a : Fin k → Fin (n + 1),
      (∏ i, ℓ (rank j (a i)) (increment γ n (a i))) *
        (∏ i, (increment γ n (j i)) (w i)) * weightSum γ P n j) = _
    rw [← Finset.sum_mul, ← Finset.sum_mul,
      ← Fintype.prod_sum (fun (_ : Fin k) (z : Fin (n + 1)) =>
        ℓ (rank j z) (increment γ n z))]
    simp [gridPhase, mul_comm, mul_left_comm]
  · simp [Respects, hj]





/-- For ordered markers, the markers before a cell form an initial segment. -/
lemma rank_lt_iff {m N : ℕ} (j : Fin m → Fin N) (hj : StrictMono j)
    (z : Fin N) (i : Fin m) : i.val < (rank j z).val ↔ j i < z := by
  classical
  change i.val < (Finset.univ.filter fun a => j a < z).card ↔ j i < z
  constructor
  · intro hi
    by_contra h
    have hs : (Finset.univ.filter fun a => j a < z) ⊆ Finset.Iio i := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact Finset.mem_Iio.mpr (hj.lt_iff_lt.mp (ha.trans_le (le_of_not_gt h)))
    have hc := Finset.card_le_card hs
    rw [Fin.card_Iio] at hc
    omega
  · intro hi
    have hs : Finset.Iic i ⊆ (Finset.univ.filter fun a => j a < z) := by
      intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hj.monotone (Finset.mem_Iic.mp ha)).trans_lt hi⟩
    have hc := Finset.card_le_card hs
    rw [Fin.card_Iic] at hc
    omega

lemma telescope_prefix {V : Type*} [AddCommGroup V] {n : ℕ}
    (f : Fin (n + 1) → V) (r : Fin (n + 1)) :
    (∑ i : Fin n, if i.val < r.val then f i.succ - f i.castSucc else 0) = f r - f 0 := by
  classical
  cases r using Fin.cases with
  | zero => simp
  | succ r =>
    rw [← Fin.sum_Iic_sub r f, ← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
      Finset.mem_Iic, Fin.le_def, Nat.lt_succ_iff]

lemma telescope_all {V : Type*} [AddCommGroup V] {n : ℕ}
    (f : Fin (n + 1) → V) :
    (∑ i : Fin n, (f i.succ - f i.castSucc)) = f (Fin.last n) - f 0 := by
  simpa only [Fin.val_last, Fin.isLt, if_true] using telescope_prefix f (Fin.last n)

lemma telescope_tail {V : Type*} [AddCommGroup V] {n : ℕ}
    (f : Fin (n + 1) → V) (r : Fin n) :
    (∑ i : Fin n, if r < i then f i.succ - f i.castSucc else 0) =
      f (Fin.last n) - f r.succ := by
  classical
  have h := telescope_prefix f r.succ
  have ha := telescope_all f
  have hs : (∑ i : Fin n, if r < i then f i.succ - f i.castSucc else 0) +
      (∑ i : Fin n, if i.val < r.succ.val then f i.succ - f i.castSucc else 0) =
      ∑ i : Fin n, (f i.succ - f i.castSucc) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.val_succ]
    by_cases hi : r < i
    · rw [if_pos hi, if_neg (Nat.not_lt.mpr hi)]
      simp
    · rw [if_neg hi, if_pos (Nat.lt_succ_iff.mpr (show i.val ≤ r.val from le_of_not_gt hi))]
      simp
  rw [h, ha] at hs
  calc
    _ = (f (Fin.last n) - f 0) - (f r.succ - f 0) := eq_sub_of_add_eq hs
    _ = _ := by abel

lemma covector_rank {d m N : ℕ} (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ)
    (j : Fin m → Fin N) (hj : StrictMono j) (z : Fin N) :
    ℓ (rank j z) = ℓ 0 + ∑ i : Fin m,
      if j i < z then ℓ i.succ - ℓ i.castSucc else 0 := by
  simp_rw [← rank_lt_iff j hj]
  rw [telescope_prefix]
  abel





lemma phase_expansion {d m : ℕ} (γ : BVPath d)
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ) (t : Times m) :
    phase γ ℓ t = ℓ (Fin.last m) (γ.path 1) - ℓ 0 (γ.path 0) +
      ∑ i : Fin m, (ℓ i.castSucc - ℓ i.succ) (γ.path (t i)) := by
  unfold phase
  simp_rw [map_sub]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.castSucc_succ, partition, Fin.cons_succ, Fin.snoc_castSucc,
    Fin.snoc_last, Fin.castSucc_zero, Fin.cons_zero, sub_apply,
    Finset.sum_sub_distrib]
  ring

/-- Summation by parts identifies the discrete gap sum with the phase at right endpoints. -/
lemma gridPhase_eq {d m : ℕ} (γ : BVPath d)
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ)
    (n : ℕ) (j : Fin m → Fin (n + 1)) (hj : StrictMono j) :
    gridPhase γ ℓ n j = phase γ ℓ (fun i => gridTime n (j i)) := by
  classical
  let f : Fin (n + 2) → Space d := fun i => γ.path ((i : ℕ) / (n + 1 : ℝ))
  have hinc (i : Fin (n + 1)) : increment γ n i = f i.succ - f i.castSucc := by
    simp [f, increment]
  have hf0 : f 0 = γ.path 0 := by simp [f]
  have hflast : f (Fin.last (n + 1)) = γ.path 1 := by
    simp [f, Nat.cast_add, Nat.cast_one, ne_of_gt (show (0 : ℝ) < n + 1 by positivity)]
  have hfj (i : Fin m) : f (j i).succ = γ.path (gridTime n (j i)) := by
    simp [f, gridTime]
  unfold gridPhase
  simp_rw [covector_rank ℓ j hj, add_apply,
    sum_apply, hinc]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have hs (i : Fin m) :
      (∑ z : Fin (n + 1),
        (if j i < z then ℓ i.succ - ℓ i.castSucc else 0) (f z.succ - f z.castSucc)) =
      (ℓ i.succ - ℓ i.castSucc) (f (Fin.last (n + 1)) - f (j i).succ) := by
    rw [map_sub, ← telescope_tail (fun z => (ℓ i.succ - ℓ i.castSucc) (f z)) (j i)]
    apply Finset.sum_congr rfl
    intro z _
    split_ifs <;> simp [map_sub]
  simp_rw [hs]
  rw [← map_sum, telescope_all]
  rw [hflast, hf0]
  simp_rw [hfj]
  rw [phase_expansion]
  simp_rw [map_sub, sub_apply]
  rw [Finset.sum_sub_distrib]
  have hcoeff : (∑ i : Fin m, (ℓ i.succ (γ.path 1) - ℓ i.castSucc (γ.path 1))) =
      ℓ (Fin.last m) (γ.path 1) - ℓ 0 (γ.path 1) :=
    telescope_all (fun i => ℓ i (γ.path 1))
  rw [hcoeff]
  simp only [Finset.sum_sub_distrib]
  ring





/-- Exact conversion to quadrature with a continuous test function on marker times. -/
lemma labeled_eq_markerSum {d m : ℕ} (γ : BVPath d)
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ) (w : Fin m → Fin d)
    (P : PrefixMonomial d m) (k n : ℕ) :
    labeledSum γ ℓ w P k n = markerSum γ w P (fun t => phase γ ℓ t ^ k) n := by
  rw [labeled_factorization]
  unfold markerSum
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : StrictMono j
  · rw [if_pos hj, if_pos hj, gridPhase_eq γ ℓ n j hj]
  · rw [if_neg hj, if_neg hj]

lemma partition_continuous {m : ℕ} (i : Fin (m + 2)) :
    Continuous (fun t : Times m => partition t i) := by
  cases i using Fin.cases with
  | zero =>
    simpa [partition] using
      (continuous_const : Continuous (fun _ : Times m => (⟨0, by norm_num⟩ : Time)))
  | succ i =>
    cases i using Fin.lastCases with
    | last =>
      simpa [partition] using
        (continuous_const : Continuous (fun _ : Times m => (⟨1, by norm_num⟩ : Time)))
    | cast i => simpa [partition] using (continuous_apply i : Continuous (fun t : Times m => t i))

lemma phase_continuous {d m : ℕ} (γ : BVPath d)
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ) : Continuous (phase γ ℓ) := by
  apply continuous_finsetSum
  intro i _
  apply (ℓ i).continuous.comp
  apply Continuous.sub
  · exact γ.continuous.comp_continuous
      (continuous_subtype_val.comp (partition_continuous i.succ))
      (fun t => (partition t i.succ).property)
  · exact γ.continuous.comp_continuous
      (continuous_subtype_val.comp (partition_continuous i.castSucc))
      (fun t => (partition t i.castSucc).property)

theorem solution
    {d m : ℕ} (γ : BVPath d)
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ)
    (w : Fin m → Fin d) (P : PrefixMonomial d m) (hP : Continuous (weight γ P))
    (k : ℕ) :
    Tendsto (labeledSum γ ℓ w P k) atTop
      (𝓝 (∑ ε : Fin m → Bool, ∫ t, signedWeight γ P ε t * phase γ ℓ t ^ k
        ∂simplexMeasure γ w ε)) := by
  have heq : labeledSum γ ℓ w P k = markerSum γ w P (fun t => phase γ ℓ t ^ k) :=
    funext (labeled_eq_markerSum γ ℓ w P k)
  rw [heq]
  exact HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_MarkedMomentBound_ShuffleIdentity_Quadrature_MarkerQuadrature
    γ w P hP (fun t => phase γ ℓ t ^ k) ((phase_continuous γ ℓ).pow k)

end HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_MarkedMomentBound_ShuffleIdentity_Quadrature
