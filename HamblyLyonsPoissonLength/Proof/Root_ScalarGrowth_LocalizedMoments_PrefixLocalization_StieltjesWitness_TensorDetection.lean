import Mathlib
import HamblyLyonsPoissonLength.Localization
import HamblyLyonsPoissonLength.Thm.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_StieltjesWitness_TensorDetection_ScalarSeparation

open scoped BigOperators Topology
open Set MeasureTheory HamblyLyons HamblyLyons.Localization
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.longLine false
namespace HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_StieltjesWitness_TensorDetection

def Flat {d : ℕ} (η : BVPath d) (f : Time → ℝ) : Prop :=
  ∀ s t : Time, (∀ u : ℝ, u ∈ Icc (min (s : ℝ) (t : ℝ)) (max (s : ℝ) (t : ℝ)) →
    η.path u = η.path s) → f s = f t

def FlatCube {d m : ℕ} (η : BVPath d) (F : Times m → ℝ) : Prop :=
  ∀ s t : Times m, (∀ i (u : ℝ),
    u ∈ Icc (min (s i : ℝ) (t i : ℝ)) (max (s i : ℝ) (t i : ℝ)) →
    η.path u = η.path (s i : ℝ)) → F s = F t

lemma coordinate_finite {d : ℕ} (η : BVPath d) (a : Fin d) (b : Bool) :
    IsFiniteMeasure (coordinateMeasure η a b) := by
  have h := HamblyLyonsPoissonLength.Root_SignatureSumTendsto.coordinate_measures η a
  have := h.choose_spec.choose_spec.1
  have := h.choose_spec.choose_spec.2.1
  unfold coordinateMeasure
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

local instance {d : ℕ} (η : BVPath d) (a : Fin d) (b : Bool) :
    IsFiniteMeasure (coordinateMeasure η a b) := coordinate_finite η a b

lemma cont_cons {m : ℕ} : Continuous (fun p : Time × Times m => (Fin.cons p.1 p.2 : Times (m + 1))) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
  · exact continuous_fst
  · exact (continuous_apply _).comp continuous_snd

lemma cint {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def pair {d m : ℕ} (η : BVPath d) (w : Fin m → Fin d) (F : Times m → ℝ) : ℝ :=
  ∑ ε : Fin m → Bool, (∏ i, if ε i then (1 : ℝ) else -1) *
    ∫ t, F t ∂Measure.pi (fun i => coordinateMeasure η (w i) (ε i))

lemma integral_cons {m : ℕ} (μ : Fin (m + 1) → Measure Time)
    [∀ i, IsFiniteMeasure (μ i)] {F : Times (m + 1) → ℝ} (hF : Continuous F) :
    (∫ t, F t ∂Measure.pi μ) =
      ∫ t, (∫ x, F (Fin.cons x t) ∂μ 0) ∂Measure.pi (fun i => μ i.succ) := by
  rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).integral_comp']
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.zero_succAbove, cast_eq]
  exact integral_prod_symm _ (cint _ (hF.comp cont_cons))

lemma cont_partial {m : ℕ} (μ : Measure Time) [IsFiniteMeasure μ]
    {F : Times (m + 1) → ℝ} (hF : Continuous F) :
    Continuous (fun t : Times m => ∫ x, F (Fin.cons x t) ∂μ) := by
  have hc : Continuous (fun p : Times m × Time => F (Fin.cons p.2 p.1)) :=
    hF.comp (cont_cons.comp continuous_swap)
  simpa using continuous_parametric_integral_of_continuous hc isCompact_univ

lemma pair_cons {d m : ℕ} (η : BVPath d) (a : Fin d) (w : Fin m → Fin d)
    {F : Times (m + 1) → ℝ} (hF : Continuous F) :
    pair η (Fin.cons a w) F = pair η w (fun t =>
      (∫ x, F (Fin.cons x t) ∂coordinateMeasure η a true) -
      (∫ x, F (Fin.cons x t) ∂coordinateMeasure η a false)) := by
  classical
  unfold pair
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ]
  simp_rw [integral_cons _ hF]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ε _
  rw [integral_sub (cint _ (cont_partial _ hF)) (cint _ (cont_partial _ hF))]
  ring


lemma flat_cons {d m : ℕ} (η : BVPath d) {F : Times (m + 1) → ℝ}
    (hF : FlatCube η F) (t : Times m) : Flat η (fun x => F (Fin.cons x t)) := by
  intro s u hsu
  apply hF
  intro i v hv
  cases i using Fin.cases with
  | zero => exact hsu v hv
  | succ i =>
    simp only [Fin.cons_succ, min_self, max_self, mem_Icc] at hv
    rw [le_antisymm hv.2 hv.1]
    rfl

lemma flat_partial {d m : ℕ} (η : BVPath d) {F : Times (m + 1) → ℝ}
    (hF : FlatCube η F) (μ : Measure Time) (h : Time → ℝ) :
    FlatCube η (fun t => ∫ x, h x * F (Fin.cons x t) ∂μ) := by
  intro s t hst
  apply integral_congr_ae
  filter_upwards [] with x
  congr 1
  apply hF
  intro i v hv
  cases i using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero, min_self, max_self, mem_Icc] at hv
    rw [le_antisymm hv.2 hv.1]
    rfl
  | succ i => exact hst i v hv

/-- Separation in each variable implies separation by products of tests. -/
lemma cube_zero {d : ℕ} (η : BVPath d)
    (sep : ∀ f : C(Time, ℝ), Flat η f → f ⟨0, by norm_num⟩ = 0 →
      f ⟨1, by norm_num⟩ = 0 →
      (∀ (a : Fin d) (g : C(Time, ℝ)), Flat η g →
        (∫ x, g x * f x ∂coordinateMeasure η a true) -
        (∫ x, g x * f x ∂coordinateMeasure η a false) = 0) → ∀ x, f x = 0)
    {m : ℕ} (F : C(Times m, ℝ)) (hF : FlatCube η F)
    (hbd : ∀ t i, (t i : ℝ) = 0 ∨ (t i : ℝ) = 1 → F t = 0)
    (hz : ∀ (w : Fin m → Fin d) (g : Fin m → C(Time, ℝ)),
      (∀ i, Flat η (g i)) → pair η w (fun t => (∏ i, g i (t i)) * F t) = 0) :
    ∀ t, F t = 0 := by
  classical
  induction m with
  | zero =>
    intro t
    have h := hz Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)
    have heq : (default : Times 0) = t := Subsingleton.elim _ _
    simpa [pair, integral_unique, measureReal_def, Measure.pi_univ, heq] using h
  | succ m ih =>
    have hpartial (a : Fin d) (g : C(Time, ℝ)) (hg : Flat η g) :
        ∀ t, (∫ x, g x * F (Fin.cons x t) ∂coordinateMeasure η a true) -
          (∫ x, g x * F (Fin.cons x t) ∂coordinateMeasure η a false) = 0 := by
      have hc : Continuous (fun t : Times (m + 1) => g (t 0) * F t) :=
        (g.continuous.comp (continuous_apply 0)).mul F.continuous
      let G : C(Times m, ℝ) := ⟨fun t =>
        (∫ x, g x * F (Fin.cons x t) ∂coordinateMeasure η a true) -
        (∫ x, g x * F (Fin.cons x t) ∂coordinateMeasure η a false),
        (cont_partial _ hc).sub (cont_partial _ hc)⟩
      apply ih G
      · intro s t hst
        exact congrArg₂ (· - ·) (flat_partial η hF _ g s t hst)
          (flat_partial η hF _ g s t hst)
      · intro t i hi
        have hzero (x : Time) : F (Fin.cons x t) = 0 := hbd _ i.succ hi
        change (∫ x, g x * F (Fin.cons x t) ∂coordinateMeasure η a true) -
          (∫ x, g x * F (Fin.cons x t) ∂coordinateMeasure η a false) = 0
        simp only [hzero, mul_zero, integral_zero, sub_self]
      · intro w q hq
        have htest := hz (Fin.cons a w) (Fin.cons g q) (by
          intro i
          cases i using Fin.cases
          · exact hg
          · exact hq _)
        have hcont : Continuous (fun t : Times (m + 1) =>
            (∏ i, (Fin.cons g q : Fin (m + 1) → C(Time, ℝ)) i (t i)) * F t) := by
          apply Continuous.mul _ F.continuous
          exact continuous_finsetProd _ fun i _ =>
            ((Fin.cons g q : Fin (m + 1) → C(Time, ℝ)) i).continuous.comp (continuous_apply i)
        rw [pair_cons η a w hcont] at htest
        convert htest using 1
        congr 1
        funext t
        simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        simp_rw [mul_assoc, mul_left_comm (g _), integral_const_mul]
        dsimp [G]
        ring
    intro t
    let f : C(Time, ℝ) := ⟨fun x => F (Fin.cons x (Fin.tail t)),
      F.continuous.comp (cont_cons.comp (continuous_id.prodMk continuous_const))⟩
    have hf := sep f (flat_cons η hF _) (hbd _ 0 (Or.inl rfl))
      (hbd _ 0 (Or.inr rfl)) (fun a g hg => hpartial a g hg (Fin.tail t)) (t 0)
    simpa [f, Fin.cons_self_tail] using hf


lemma partition_continuous {m : ℕ} : Continuous (partition (m := m)) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simpa [partition] using (continuous_const : Continuous (fun _ : Times m => (⟨0, by norm_num⟩ : Time)))
  | succ i =>
    cases i using Fin.lastCases with
    | last => simpa [partition] using (continuous_const : Continuous (fun _ : Times m => (⟨1, by norm_num⟩ : Time)))
    | cast i => simpa [partition] using (continuous_apply i : Continuous (fun t : Times m => t i))

lemma strict_open {m : ℕ} : IsOpen {t : Times m | StrictMono (partition t)} := by
  have heq : {t : Times m | StrictMono (partition t)} =
      ⋂ (i : Fin (m + 2)) (j : Fin (m + 2)) (_ : i < j),
        {t | partition t i < partition t j} := by ext; simp [StrictMono]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt
      ((continuous_apply i).comp partition_continuous)
      ((continuous_apply j).comp partition_continuous)

lemma partition_monotone {m : ℕ} (t : Times m) (ht : Monotone t) :
    Monotone (partition t) := by
  intro i j hij
  cases i using Fin.cases with
  | zero => exact (partition t j).property.1
  | succ i =>
    cases j using Fin.cases with
    | zero => simp at hij
    | succ j =>
      have hij' : i ≤ j := Fin.succ_le_succ_iff.mp hij
      cases i using Fin.lastCases with
      | last =>
        have hj : j = Fin.last m := le_antisymm (Fin.le_last _) hij'
        subst j
        rfl
      | cast i =>
        cases j using Fin.lastCases with
        | last =>
          simp only [partition, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last]
          exact (t i).property.2
        | cast j => simpa [partition] using ht hij'

/-- Boundary vanishing permits extension from the closed ordered simplex by zero. -/
lemma extension_continuous {m : ℕ} (H : C(Times m, ℝ))
    (hboundary : ∀ t : Times m, Monotone (partition t) →
      ¬ StrictMono (partition t) → H t = 0) :
    Continuous ({t : Times m | Monotone (partition t)}.indicator H) := by
  classical
  apply continuous_indicator _ H.continuous.continuousOn
  intro t ht
  have hclosed : IsClosed {t : Times m | Monotone (partition t)} :=
    isClosed_monotone.preimage partition_continuous
  apply hboundary t (hclosed.frontier_subset ht)
  intro hstrict
  have hi : t ∈ interior {t : Times m | Monotone (partition t)} :=
    (interior_mono (show {t : Times m | StrictMono (partition t)} ⊆
      {t : Times m | Monotone (partition t)} from fun _ h => h.monotone))
      (by rw [strict_open.interior_eq]; exact hstrict)
  exact ht.2 hi

lemma extension_flat {d m : ℕ} (η : BVPath d) (H : C(Times m, ℝ))
    (hflat : FlatCube η H)
    (hc : Continuous ({t : Times m | Monotone (partition t)}.indicator H)) :
    FlatCube η ({t : Times m | Monotone (partition t)}.indicator H) := by
  classical
  intro s t hst
  let K : Set (Times m) := univ.pi (fun i => Icc (min (s i) (t i)) (max (s i) (t i)))
  have hK : IsPreconnected K := isPreconnected_univ_pi fun _ => isPreconnected_Icc
  have hval : ∀ r ∈ K, H s = H r := by
    intro r hr
    apply hflat
    intro i u hu
    have hri := hr i (mem_univ i)
    have hri' : min (s i : ℝ) (t i : ℝ) ≤ (r i : ℝ) ∧
        (r i : ℝ) ≤ max (s i : ℝ) (t i : ℝ) := hri
    apply hst i u
    exact ⟨(le_min (min_le_left _ _) hri'.1).trans hu.1,
      hu.2.trans (max_le (le_max_left _ _) hri'.2)⟩
  apply hK.constant_of_mapsTo (Set.toFinite ({0, H s} : Set ℝ)).isDiscrete hc.continuousOn
  · intro r hr
    by_cases h : Monotone (partition r)
    · simp only [Set.indicator, mem_ofPred_eq, if_pos h, mem_insert_iff, mem_singleton_iff]
      exact Or.inr (hval r hr).symm
    · simp only [Set.indicator, mem_ofPred_eq, if_neg h, mem_insert_iff, mem_singleton_iff]
      exact Or.inl trivial
  · exact fun i _ => ⟨min_le_left _ _, le_max_left _ _⟩
  · exact fun i _ => ⟨min_le_right _ _, le_max_right _ _⟩

lemma extension_boundary {m : ℕ} (H : C(Times m, ℝ))
    (hboundary : ∀ t : Times m, Monotone (partition t) →
      ¬ StrictMono (partition t) → H t = 0)
    (t : Times m) (i : Fin m) (hi : (t i : ℝ) = 0 ∨ (t i : ℝ) = 1) :
    {t : Times m | Monotone (partition t)}.indicator H t = 0 := by
  classical
  by_cases hm : Monotone (partition t)
  · rw [indicator_of_mem hm]
    apply hboundary t hm
    intro hs
    rcases hi with hi | hi
    · have hh := hs (show (0 : Fin (m + 2)) < i.castSucc.succ by simp)
      have hh' : (0 : ℝ) < (t i : ℝ) := by
        simpa only [partition, Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc] using
          (Subtype.coe_lt_coe.mpr hh)
      linarith
    · have hh := hs (show i.castSucc.succ < Fin.last (m + 1) by
        simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_last]; omega)
      have hh' : (t i : ℝ) < 1 := by
        simpa only [partition, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last,
          show Fin.last (m + 1) = (Fin.last m).succ from rfl] using
          (Subtype.coe_lt_coe.mpr hh)
      linarith
  · exact indicator_of_notMem hm _


lemma strict_markers {m : ℕ} {t : Times m} (ht : StrictMono (partition t)) :
    StrictMono t := by
  intro i j hij
  simpa only [partition, Fin.cons_succ, Fin.snoc_castSucc] using
    ht (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr hij))

lemma extension_eq_indicator {m : ℕ} (H : C(Times m, ℝ))
    (hboundary : ∀ t : Times m, Monotone (partition t) →
      ¬ StrictMono (partition t) → H t = 0) :
    {t : Times m | Monotone (partition t)}.indicator H =
      {t : Times m | StrictMono t}.indicator H := by
  classical
  funext t
  by_cases ht : StrictMono t
  · simp only [Set.indicator, mem_ofPred_eq, if_pos ht,
      if_pos (partition_monotone t ht.monotone)]
  · rw [indicator_of_notMem (s := {t : Times m | StrictMono t}) ht]
    by_cases hm : Monotone (partition t)
    · rw [indicator_of_mem hm]
      exact hboundary t hm (fun h => ht (strict_markers h))
    · exact indicator_of_notMem hm _

lemma strict_markers_measurable {m : ℕ} : MeasurableSet {t : Times m | StrictMono t} := by
  have heq : {t : Times m | StrictMono t} =
      ⋂ (i : Fin m) (j : Fin m) (_ : i < j), {t | t i < t j} := by
    ext; simp [StrictMono]
  rw [heq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

lemma detection_of_scalar_separation {d m : ℕ} (η : BVPath d) (H : C(Times m, ℝ))
    (sep : ∀ f : C(Time, ℝ), Flat η f → f ⟨0, by norm_num⟩ = 0 →
      f ⟨1, by norm_num⟩ = 0 →
      (∀ (a : Fin d) (g : C(Time, ℝ)), Flat η g →
        (∫ x, g x * f x ∂coordinateMeasure η a true) -
        (∫ x, g x * f x ∂coordinateMeasure η a false) = 0) → ∀ x, f x = 0)
    (hflat : FlatCube η H)
    (hboundary : ∀ t : Times m, Monotone (partition t) →
      ¬ StrictMono (partition t) → H t = 0)
    (hne : ∃ t : Times m, StrictMono (partition t) ∧ H t ≠ 0) :
    ∃ (w : Fin m → Fin d) (g : C(Times m, ℝ)), FlatCube η g ∧
      (∑ ε : Fin m → Bool, (∏ i, if ε i then (1 : ℝ) else -1) *
        ∫ t, g t * H t ∂simplexMeasure η w ε) ≠ 0 := by
  classical
  by_contra! hz
  let F : C(Times m, ℝ) := ⟨_, extension_continuous H hboundary⟩
  have hF : FlatCube η F := extension_flat η H hflat F.continuous
  have hFbd : ∀ t i, (t i : ℝ) = 0 ∨ (t i : ℝ) = 1 → F t = 0 :=
    extension_boundary H hboundary
  have hzero : ∀ t, F t = 0 := by
    apply cube_zero η sep F hF hFbd
    intro w g hg
    let G : C(Times m, ℝ) := ⟨fun t => ∏ i, g i (t i),
      continuous_finsetProd _ fun i _ => (g i).continuous.comp (continuous_apply i)⟩
    have hG : FlatCube η G := by
      intro s t hst
      change (∏ i, g i (s i)) = ∏ i, g i (t i)
      apply Finset.prod_congr rfl
      intro i _
      exact hg i (s i) (t i) (hst i)
    have heq (ε : Fin m → Bool) :
        (∫ t, G t * F t ∂Measure.pi (fun i => coordinateMeasure η (w i) (ε i))) =
          ∫ t, G t * H t ∂simplexMeasure η w ε := by
      rw [simplexMeasure, ← integral_indicator strict_markers_measurable]
      apply integral_congr_ae
      filter_upwards [] with t
      change G t * {t : Times m | Monotone (partition t)}.indicator H t = _
      rw [extension_eq_indicator H hboundary]
      by_cases ht : StrictMono t
      · simp only [Set.indicator, mem_ofPred_eq, if_pos ht]
      · simp only [Set.indicator, mem_ofPred_eq, if_neg ht, mul_zero]
    change pair η w (fun t => G t * F t) = 0
    simpa only [pair, heq] using hz w G hG
  obtain ⟨t, ht, hHt⟩ := hne
  apply hHt
  have hz' : {t : Times m | Monotone (partition t)}.indicator H t = 0 := hzero t
  simpa only [Set.indicator, mem_ofPred_eq, if_pos ht.monotone] using hz'

/-- Tensorization and continuous zero extension reduce detection to scalar separation. -/
theorem solution
    {d m : ℕ} (η : BVPath d) (H : C(Times m, ℝ))
    (hflat : ∀ s t : Times m,
      (∀ i (u : ℝ),
        u ∈ Icc (min (s i : ℝ) (t i : ℝ)) (max (s i : ℝ) (t i : ℝ)) →
        η.path u = η.path (s i : ℝ)) → H s = H t)
    (hboundary : ∀ t : Times m, Monotone (partition t) →
      ¬ StrictMono (partition t) → H t = 0)
    (hne : ∃ t : Times m, StrictMono (partition t) ∧ H t ≠ 0) :
    ∃ (w : Fin m → Fin d) (g : C(Times m, ℝ)),
      (∀ s t : Times m,
        (∀ i (u : ℝ),
          u ∈ Icc (min (s i : ℝ) (t i : ℝ)) (max (s i : ℝ) (t i : ℝ)) →
          η.path u = η.path (s i : ℝ)) → g s = g t) ∧
      (∑ ε : Fin m → Bool, (∏ i, if ε i then (1 : ℝ) else -1) *
        ∫ t, g t * H t ∂simplexMeasure η w ε) ≠ 0 := by
  exact detection_of_scalar_separation η H
    (Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_StieltjesWitness_TensorDetection_ScalarSeparation η)
    hflat hboundary hne

end HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_StieltjesWitness_TensorDetection
