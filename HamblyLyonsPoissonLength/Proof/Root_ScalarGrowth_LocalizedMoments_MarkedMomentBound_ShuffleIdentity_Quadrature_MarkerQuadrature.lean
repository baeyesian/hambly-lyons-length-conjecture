import HamblyLyonsPoissonLength.PrefixQuadrature
import HamblyLyonsPoissonLength.Thm.Root_BLeLengthPow
import HamblyLyonsPoissonLength.Thm.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_PrefixEmbedding

noncomputable section
open scoped BigOperators Topology
open Filter Set MeasureTheory HamblyLyons HamblyLyons.Localization
open HamblyLyons.Localization.PrefixQuadrature HamblyLyons.Localization.MarkedRiemannSums

namespace HamblyLyonsPoissonLength.MarkerQuadratureProof

lemma prefix_bound {d : ℕ} (γ : BVPath d) (n : ℕ) (b : Fin (n + 1)) (v : Word d) :
    ‖prefixSum γ n b v‖ ≤ length γ ^ v.1 := by
  classical
  calc
    _ ≤ ∑ x : Fin v.1 → Fin (n + 1), ‖if StrictMono x ∧ ∀ i, x i < b then
        ∏ i, (increment γ n (x i)) (v.2 i) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ x : Fin v.1 → Fin (n + 1), ∏ i, ‖increment γ n (x i)‖ := by
      apply Finset.sum_le_sum
      intro x _
      split_ifs
      · rw [norm_prod]
        exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => PiLp.norm_apply_le _ _)
      · simpa using Finset.prod_nonneg (fun i _ => norm_nonneg (increment γ n (x i)))
    _ = (∑ j : Fin (n + 1), ‖increment γ n j‖) ^ v.1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin v.1) j => ‖increment γ n j‖)]; simp
    _ ≤ length γ ^ v.1 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Root_BLeLengthPow.partition_length_le γ n) _

def cell (n : ℕ) (j : Fin (n + 1)) : Set Time :=
  {t | (t : ℝ) ∈ Ioc ((j : ℕ) / (n + 1 : ℝ)) (((j : ℕ) + 1 : ℝ) / (n + 1 : ℝ))}

lemma cell_measurable (n : ℕ) (j : Fin (n + 1)) : MeasurableSet (cell n j) :=
  measurableSet_Ioc.preimage measurable_subtype_coe

lemma cell_pos {n : ℕ} {j : Fin (n + 1)} {t : Time} (ht : t ∈ cell n j) :
    0 < (t : ℝ) := (div_nonneg (Nat.cast_nonneg _) (by positivity)).trans_lt ht.1

lemma cell_order {n : ℕ} {j l : Fin (n + 1)} (hjl : j < l)
    {s t : Time} (hs : s ∈ cell n j) (ht : t ∈ cell n l) : s < t := by
  exact (hs.2.trans (div_le_div_of_nonneg_right
    (by exact_mod_cast (Nat.succ_le_iff.mpr hjl)) (by positivity))).trans_lt ht.1

lemma cell_disjoint (n : ℕ) : Pairwise (fun j l => Disjoint (cell n j) (cell n l)) := by
  intro j l hjl
  apply Set.disjoint_left.mpr
  intro t htj htl
  rcases lt_or_gt_of_ne hjl with h | h
  · exact lt_irrefl t (cell_order h htj htl)
  · exact lt_irrefl t (cell_order h htl htj)

lemma cell_cover (n : ℕ) (t : Time) (ht : 0 < (t : ℝ)) :
    ∃ j : Fin (n + 1), t ∈ cell n j := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have h := Ioc_subset_biUnion_Ioc (n + 1) (fun i : ℕ => (i : ℝ) / (n + 1 : ℝ))
  have ht' : (t : ℝ) ∈ Ioc ((0 : ℕ) / (n + 1 : ℝ)) ((n + 1 : ℕ) / (n + 1 : ℝ)) := by
    simpa [hn] using (show (t : ℝ) ∈ Ioc 0 1 from ⟨ht, t.property.2⟩)
  obtain ⟨j, hj, htj⟩ := Set.mem_iUnion₂.mp (h ht')
  exact ⟨⟨j, Finset.mem_range.mp hj⟩, by simpa [cell, Nat.cast_add, Nat.cast_one] using htj⟩

def cellIndex (n : ℕ) (t : Time) : Fin (n + 1) :=
  if ht : 0 < (t : ℝ) then (cell_cover n t ht).choose else 0

lemma mem_cellIndex (n : ℕ) (t : Time) (ht : 0 < (t : ℝ)) : t ∈ cell n (cellIndex n t) := by
  simpa [cellIndex, ht] using (cell_cover n t ht).choose_spec

lemma index_eq {n : ℕ} {t : Time} {j : Fin (n + 1)} (ht : t ∈ cell n j) :
    cellIndex n t = j := by
  by_contra h
  exact Set.disjoint_left.mp (cell_disjoint n h) (mem_cellIndex n t (cell_pos ht)) ht

lemma grid_tendsto (t : Time) (ht : 0 < (t : ℝ)) :
    Tendsto (fun n => gridTime n (cellIndex n t)) atTop (𝓝 t) := by
  apply tendsto_subtype_rng.mpr
  have hu : Tendsto (fun n : ℕ => (t : ℝ) + 1 / (n + 1 : ℝ)) atTop (𝓝 (t : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (t : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  · intro n; exact (mem_cellIndex n t ht).2
  · intro n
    have h := (mem_cellIndex n t ht).1
    change (((cellIndex n t : Fin (n+1)) : ℕ) + 1 : ℝ) / (n+1:ℝ) ≤ _
    rw [add_div]
    dsimp; linarith

lemma eventually_ordered {m : ℕ} (t : Times m) (ht : ∀ i, 0 < (t i : ℝ)) :
    ∀ᶠ n : ℕ in atTop, StrictMono (fun i => cellIndex n (t i)) ↔ StrictMono t := by
  by_cases hm : StrictMono t
  · have hmesh : ∀ᶠ n : ℕ in atTop, ∀ i l : Fin m,
        i < l → 1 / (n + 1 : ℝ) < (t l : ℝ) - (t i : ℝ) := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro l
      by_cases hil : i < l
      · exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
          (gt_mem_nhds (sub_pos.mpr (show (t i : ℝ) < (t l : ℝ) from hm hil)))).mono (fun n hn _ => hn)
      · exact Eventually.of_forall (fun n h => (hil h).elim)
    filter_upwards [hmesh] with n hn
    refine iff_of_true ?_ hm
    intro i l hil
    by_contra hij
    have hji : cellIndex n (t l) ≤ cellIndex n (t i) := le_of_not_gt hij
    have hbound : ((cellIndex n (t l) : ℕ) : ℝ) / (n + 1 : ℝ) ≤
        ((cellIndex n (t i) : ℕ) : ℝ) / (n + 1 : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hji) (by positivity)
    have hgap := hn i l hil
    have hleft := (mem_cellIndex n (t i) (ht i)).1
    have hright := (mem_cellIndex n (t l) (ht l)).2
    rw [add_div] at hright
    linarith
  · exact Eventually.of_forall fun n => iff_of_false
      (fun h => hm (fun i l hil => cell_order (h hil)
        (mem_cellIndex n (t i) (ht i)) (mem_cellIndex n (t l) (ht l)))) hm


def box {m : ℕ} (n : ℕ) (j : Fin m → Fin (n + 1)) : Set (Times m) :=
  if StrictMono j then Set.univ.pi (fun i => cell n (j i)) else ∅

lemma box_measurable {m : ℕ} (n : ℕ) (j : Fin m → Fin (n + 1)) :
    MeasurableSet (box n j) := by
  classical
  unfold box
  split_ifs
  · exact MeasurableSet.univ_pi (fun _ => cell_measurable _ _)
  · exact MeasurableSet.empty

lemma box_membership {m : ℕ} {n : ℕ} {j : Fin m → Fin (n + 1)} {t : Times m}
    (ht : t ∈ box n j) : StrictMono j ∧ ∀ i, t i ∈ cell n (j i) := by
  classical
  by_cases hj : StrictMono j
  · exact ⟨hj, by simpa [box, hj] using ht⟩
  · simp [box, hj] at ht

lemma box_ordered {m : ℕ} {n : ℕ} {j : Fin m → Fin (n + 1)} {t : Times m}
    (ht : t ∈ box n j) : StrictMono t := by
  obtain ⟨hj, ht⟩ := box_membership ht
  exact fun i l hil => cell_order (hj hil) (ht i) (ht l)

lemma box_unique {m : ℕ} {n : ℕ} {j l : Fin m → Fin (n + 1)} {t : Times m}
    (hj : t ∈ box n j) (hl : t ∈ box n l) : j = l := by
  funext i
  exact (index_eq ((box_membership hj).2 i)).symm.trans (index_eq ((box_membership hl).2 i))

def step {m : ℕ} (n : ℕ) (a : (Fin m → Fin (n + 1)) → ℝ) (t : Times m) : ℝ :=
  ∑ j : Fin m → Fin (n + 1), (box n j).indicator (fun _ => a j) t

lemma step_on_box {m : ℕ} {n : ℕ} (a : (Fin m → Fin (n + 1)) → ℝ)
    {j : Fin m → Fin (n + 1)} {t : Times m} (ht : t ∈ box n j) : step n a t = a j := by
  classical
  rw [step, Finset.sum_eq_single j]
  · exact Set.indicator_of_mem ht _
  · intro l _ hlj
    exact Set.indicator_of_notMem (fun hl => hlj (box_unique hl ht)) _
  · simp

lemma step_zero {m : ℕ} {n : ℕ} (a : (Fin m → Fin (n + 1)) → ℝ)
    {t : Times m} (ht : ∀ j, t ∉ box n j) : step n a t = 0 := by
  classical
  exact Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (ht j) _

lemma step_bound {m : ℕ} {n : ℕ} (a : (Fin m → Fin (n + 1)) → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (ha : ∀ j, ‖a j‖ ≤ C) (t : Times m) : ‖step n a t‖ ≤ C := by
  classical
  by_cases ht : ∃ j, t ∈ box n j
  · obtain ⟨j, hj⟩ := ht
    rw [step_on_box a hj]
    exact ha j
  · rw [step_zero a (not_exists.mp ht), norm_zero]
    exact hC

lemma simplex_measurable (m : ℕ) : MeasurableSet {t : Times m | StrictMono t} := by
  simp only [StrictMono, ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

/-- Bounded cell coefficients converging along each tuple of marker times give
convergence of ordered quadrature for arbitrary finite positive product measures. -/
lemma positive_quadrature {m : ℕ} (μ : Fin m → Measure Time)
    [∀ i, IsFiniteMeasure (μ i)] (hμ : ∀ i, ∀ᵐ (t : Time) ∂μ i, 0 < (t : ℝ))
    (a : (n : ℕ) → (Fin m → Fin (n + 1)) → ℝ) (G : Times m → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (ha : ∀ n j, ‖a n j‖ ≤ C)
    (hlim : ∀ t : Times m, (∀ i, 0 < (t i : ℝ)) → StrictMono t →
      Tendsto (fun n => a n (fun i => cellIndex n (t i))) atTop (𝓝 (G t))) :
    Tendsto (fun n => ∑ j : Fin m → Fin (n + 1), if StrictMono j then
      a n j * ∏ i, (μ i).real (cell n (j i)) else 0) atTop
      (𝓝 (∫ t in {t | StrictMono t}, G t ∂Measure.pi μ)) := by
  classical
  let ν := Measure.pi μ
  have hInt (n : ℕ) (j : Fin m → Fin (n + 1)) :
      Integrable ((box n j).indicator (fun _ => a n j)) ν :=
    (integrable_const _).indicator (box_measurable n j)
  have hEq (n : ℕ) : (∫ t, step n (a n) t ∂ν) =
      ∑ j : Fin m → Fin (n + 1), if StrictMono j then
        a n j * ∏ i, (μ i).real (cell n (j i)) else 0 := by
    simp only [step]
    rw [integral_finsetSum _ (fun j _ => hInt n j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_indicator_const _ (box_measurable n j)]
    by_cases hj : StrictMono j
    · simp [box, hj, ν, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, mul_comm]
    · simp [box, hj]
  have hAe : ∀ᵐ t ∂ν, ∀ i, 0 < (t i : ℝ) :=
    ae_all_iff.mpr fun i => Measure.tendsto_eval_ae_ae.eventually (hμ i)
  have hConv : ∀ᵐ t ∂ν, Tendsto (fun n => step n (a n) t) atTop
      (𝓝 ({t : Times m | StrictMono t}.indicator G t)) := by
    filter_upwards [hAe] with t ht
    by_cases hm : StrictMono t
    · rw [Set.indicator_of_mem hm]
      apply (hlim t ht hm).congr'
      filter_upwards [eventually_ordered t ht] with n hn
      apply (step_on_box (a n) ?_).symm
      simp only [box, if_pos (hn.mpr hm), mem_univ_pi]
      exact fun i => mem_cellIndex n (t i) (ht i)
    · rw [Set.indicator_of_notMem hm]
      have hz (n : ℕ) : step n (a n) t = 0 :=
        step_zero (a n) (fun j hj => hm (box_ordered hj))
      simp_rw [hz]
      exact tendsto_const_nhds
  have h := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ => C)
    (fun n => (integrable_finsetSum _ (fun j _ => hInt n j)).aestronglyMeasurable)
    (integrable_const C) (fun n => ae_of_all _ (step_bound (a n) hC (ha n))) hConv
  simp only [step] at hEq
  simpa only [hEq, integral_indicator (simplex_measurable m)] using h

lemma coordinate_finite {d : ℕ} (γ : BVPath d) (a : Fin d) (b : Bool) :
    IsFiniteMeasure (coordinateMeasure γ a b) := by
  have h := (Root_SignatureSumTendsto.coordinate_measures γ a).choose_spec.choose_spec
  let := h.1
  let := h.2.1
  unfold coordinateMeasure
  cases b <;> dsimp <;> infer_instance

lemma coordinate_positive {d : ℕ} (γ : BVPath d) (a : Fin d) (b : Bool) :
    ∀ᵐ (t : Time) ∂coordinateMeasure γ a b, 0 < (t : ℝ) := by
  unfold coordinateMeasure
  rw [ae_map_iff continuous_projIcc.measurable.aemeasurable
    (measurableSet_lt measurable_const measurable_subtype_coe)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simpa only [projIcc_of_mem _ ⟨ht.1.le, ht.2⟩] using ht.1

lemma coordinate_cell {d : ℕ} (γ : BVPath d) (a : Fin d) (n : ℕ) (j : Fin (n + 1)) :
    (increment γ n j) a = (coordinateMeasure γ a true).real (cell n j) -
      (coordinateMeasure γ a false).real (cell n j) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hlo : (j : ℕ) / (n + 1 : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn).mpr (by exact_mod_cast j.isLt.le)⟩
  have hhi : ((j : ℕ) + 1 : ℝ) / (n + 1 : ℝ) ∈ Icc (0 : ℝ) 1 :=
    (gridTime n j).property
  have hset : (projIcc 0 1 (by norm_num) ⁻¹' cell n j) ∩ Ioc (0 : ℝ) 1 =
      Ioc ((j : ℕ) / (n + 1 : ℝ)) (((j : ℕ) + 1 : ℝ) / (n + 1 : ℝ)) := by
    ext t
    constructor
    · rintro ⟨ht, h01⟩
      simpa only [mem_preimage, cell, mem_ofPred_eq, projIcc_of_mem _ ⟨h01.1.le, h01.2⟩] using ht
    · intro ht
      have h01 : t ∈ Ioc (0 : ℝ) 1 := ⟨hlo.1.trans_lt ht.1, ht.2.trans hhi.2⟩
      exact ⟨by simpa only [mem_preimage, cell, mem_ofPred_eq,
        projIcc_of_mem _ ⟨h01.1.le, h01.2⟩] using ht, h01⟩
  simp only [coordinateMeasure, measureReal_def,
    Measure.map_apply continuous_projIcc.measurable (cell_measurable n j),
    Measure.restrict_apply ((cell_measurable n j).preimage continuous_projIcc.measurable), hset]
  exact (Root_SignatureSumTendsto.coordinate_measures γ a).choose_spec.choose_spec.2.2
    _ hlo _ hhi (div_le_div_of_nonneg_right (by linarith) hn.le)


lemma weighted_product_sub {m N : ℕ} (A : (Fin m → Fin N) → ℝ)
    (a b : Fin m → Fin N → ℝ) :
    (∑ j : Fin m → Fin N, if StrictMono j then A j * ∏ i, (a i (j i) - b i (j i)) else 0) =
    ∑ ε : Fin m → Bool, (∏ i, if ε i then (1 : ℝ) else -1) *
      ∑ j : Fin m → Fin N, if StrictMono j then
        A j * ∏ i, (if ε i then a i (j i) else b i (j i)) else 0 := by
  classical
  have hp (j : Fin m → Fin N) : (∏ i, (a i (j i) - b i (j i))) =
      ∑ ε : Fin m → Bool, (∏ i, if ε i then (1 : ℝ) else -1) *
        ∏ i, (if ε i then a i (j i) else b i (j i)) := by
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (i : Fin m) (e : Bool) =>
      (if e then (1 : ℝ) else -1) * (if e then a i (j i) else b i (j i)))]
    apply Finset.prod_congr rfl
    intro i _
    simp [sub_eq_add_neg]
  have hex (j : Fin m → Fin N) :
      (if StrictMono j then A j * ∏ i, (a i (j i) - b i (j i)) else 0) =
      ∑ ε : Fin m → Bool, (∏ i, if ε i then (1 : ℝ) else -1) *
        (if StrictMono j then A j * ∏ i, (if ε i then a i (j i) else b i (j i)) else 0) := by
    by_cases hj : StrictMono j <;> simp [hj, hp, Finset.mul_sum, mul_left_comm]
  simp_rw [hex]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

lemma weight_prod {d m : ℕ} (γ : BVPath d) (P : PrefixMonomial d m) (t : Times m) :
    weight γ P t = ∏ a : Fin P.length, prefixCoordinate γ (t (P.get a).1) (P.get a).2 := by
  unfold weight
  conv_lhs => rw [← List.ofFn_get P, List.map_ofFn, List.prod_ofFn]
  rfl

/-- Once a single moving prefix cutoff converges, products of prefixes and
arbitrary continuous marker tests follow by bounded convergence. -/
lemma quadrature_of_prefix {d m : ℕ} (γ : BVPath d) (w : Fin m → Fin d)
    (P : PrefixMonomial d m) (F : Times m → ℝ) (hF : Continuous F)
    (hpref : ∀ (v : Word d) (b : (n : ℕ) → Fin (n + 1)) (t : Time),
      Tendsto (fun n => gridTime n (b n)) atTop (𝓝 t) →
      Tendsto (fun n => prefixSum γ n (b n) v) atTop (𝓝 (prefixCoordinate γ t v))) :
    Tendsto (markerSum γ w P F) atTop
      (𝓝 (∑ ε : Fin m → Bool, ∫ t, signedWeight γ P ε t * F t
        ∂simplexMeasure γ w ε)) := by
  classical
  let A (n : ℕ) (j : Fin m → Fin (n + 1)) :=
    weightSum γ P n j * F (fun i => gridTime n (j i))
  obtain ⟨B, hB, hFB⟩ := (isCompact_univ.image hF).isBounded.exists_pos_norm_le
  have hFB' (t : Times m) : ‖F t‖ ≤ B := hFB _ (mem_image_of_mem F (mem_univ t))
  let C : ℝ := ∏ a : Fin P.length, length γ ^ (P.get a).2.1
  have hC : 0 ≤ C := Finset.prod_nonneg fun _ _ => pow_nonneg ENNReal.toReal_nonneg _
  have hA (n : ℕ) (j : Fin m → Fin (n + 1)) : ‖A n j‖ ≤ C * B := by
    change ‖weightSum γ P n j * F (fun i => gridTime n (j i))‖ ≤ _
    rw [norm_mul]
    apply mul_le_mul _ (hFB' _) (norm_nonneg _) hC
    rw [weightSum, norm_prod]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (fun a _ => prefix_bound γ n _ _)
  have hlim (t : Times m) (ht : ∀ i, 0 < (t i : ℝ)) :
      Tendsto (fun n => A n (fun i => cellIndex n (t i))) atTop (𝓝 (weight γ P t * F t)) := by
    apply Tendsto.mul
    · rw [weight_prod]
      exact tendsto_finsetProd _ fun a _ => hpref (P.get a).2
        (fun n => cellIndex n (t (P.get a).1)) _ (grid_tendsto _ (ht _))
    · exact (hF.tendsto t).comp (tendsto_pi_nhds.mpr fun i => grid_tendsto _ (ht i))
  let μ (ε : Fin m → Bool) (i : Fin m) := coordinateMeasure γ (w i) (ε i)
  have : ∀ ε i, IsFiniteMeasure (μ ε i) := fun ε i => coordinate_finite γ (w i) (ε i)
  have hpos (ε : Fin m → Bool) := positive_quadrature (μ ε)
    (fun i => coordinate_positive γ (w i) (ε i)) A (fun t => weight γ P t * F t)
    (C * B) (mul_nonneg hC hB.le) hA (fun t ht _ => hlim t ht)
  have hEq (n : ℕ) : markerSum γ w P F n =
      ∑ ε : Fin m → Bool, (∏ i, if ε i then (1 : ℝ) else -1) *
        ∑ j : Fin m → Fin (n + 1), if StrictMono j then
          A n j * ∏ i, (μ ε i).real (cell n (j i)) else 0 := by
    unfold markerSum
    simp_rw [coordinate_cell]
    rw [weighted_product_sub (A n)
      (fun i j => (coordinateMeasure γ (w i) true).real (cell n j))
      (fun i j => (coordinateMeasure γ (w i) false).real (cell n j))]
    apply Finset.sum_congr rfl
    intro ε _
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with hj
    · congr 1
      apply Finset.prod_congr rfl
      intro i _
      dsimp [μ]
      cases ε i <;> rfl
    · rfl
  change Tendsto (fun n => markerSum γ w P F n) atTop _
  simp_rw [hEq, signedWeight, mul_assoc, integral_const_mul]
  exact tendsto_finsetSum _ fun ε _ => tendsto_const_nhds.mul (hpos ε)


lemma grid_strictMono (n : ℕ) : StrictMono (gridTime n) := by
  intro j l hjl
  change ((j : ℕ) + 1 : ℝ) / (n + 1 : ℝ) < ((l : ℕ) + 1 : ℝ) / (n + 1 : ℝ)
  apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
  exact_mod_cast Nat.add_lt_add_right hjl 1

def realCell (n : ℕ) (j : Fin (n + 1)) : Set ℝ :=
  Ioc ((j : ℕ) / (n + 1 : ℝ)) (((j : ℕ) + 1 : ℝ) / (n + 1 : ℝ))

lemma realCell_subset (n : ℕ) (j : Fin (n + 1)) : realCell n j ⊆ Ioc (0 : ℝ) 1 := by
  intro t ht
  exact ⟨(div_nonneg (Nat.cast_nonneg _) (by positivity)).trans_lt ht.1,
    ht.2.trans (gridTime n j).property.2⟩

lemma realCell_order {n : ℕ} {j l : Fin (n + 1)} (hjl : j < l)
    {s t : ℝ} (hs : s ∈ realCell n j) (ht : t ∈ realCell n l) : s < t := by
  exact (hs.2.trans (div_le_div_of_nonneg_right
    (by exact_mod_cast (Nat.succ_le_iff.mpr hjl)) (by positivity))).trans_lt ht.1

lemma realCell_disjoint (n : ℕ) : Pairwise (fun j l => Disjoint (realCell n j) (realCell n l)) := by
  intro j l hjl
  apply Set.disjoint_left.mpr
  intro t htj htl
  rcases lt_or_gt_of_ne hjl with h | h
  · exact lt_irrefl t (realCell_order h htj htl)
  · exact lt_irrefl t (realCell_order h htl htj)

def prefixBox {k : ℕ} (n : ℕ) (b : Fin (n + 1)) (j : Fin k → Fin (n + 1)) :
    Set (Fin k → ℝ) :=
  if StrictMono j ∧ ∀ i, j i < b then Set.univ.pi (fun i => realCell n (j i)) else ∅

lemma prefixBox_measurable {k : ℕ} (n : ℕ) (b : Fin (n + 1)) (j : Fin k → Fin (n + 1)) :
    MeasurableSet (prefixBox n b j) := by
  classical
  unfold prefixBox
  split_ifs
  · exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  · exact MeasurableSet.empty

lemma prefixBox_membership {k n : ℕ} {b : Fin (n + 1)} {j : Fin k → Fin (n + 1)}
    {x : Fin k → ℝ} (hx : x ∈ prefixBox n b j) :
    (StrictMono j ∧ ∀ i, j i < b) ∧ ∀ i, x i ∈ realCell n (j i) := by
  classical
  by_cases hj : StrictMono j ∧ ∀ i, j i < b
  · exact ⟨hj, by simpa [prefixBox, hj] using hx⟩
  · simp [prefixBox, hj] at hx

lemma prefixBox_subset {k n : ℕ} {b : Fin (n + 1)} {j : Fin k → Fin (n + 1)}
    {x : Fin k → ℝ} (hx : x ∈ prefixBox n b j) :
    (∀ i, x i ∈ Ioc (0 : ℝ) 1) ∧ StrictMono x := by
  obtain ⟨hj, hx⟩ := prefixBox_membership hx
  exact ⟨fun i => realCell_subset n (j i) (hx i),
    fun i l hil => realCell_order (hj.1 hil) (hx i) (hx l)⟩

lemma prefixBox_disjoint {k : ℕ} (n : ℕ) (b : Fin (n + 1)) :
    Pairwise (fun j l => Disjoint (@prefixBox k n b j) (prefixBox n b l)) := by
  intro j l hjl
  apply Set.disjoint_left.mpr
  intro x hxj hxl
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hjl
  exact Set.disjoint_left.mp (realCell_disjoint n hi)
    ((prefixBox_membership hxj).2 i) ((prefixBox_membership hxl).2 i)

/-- Away from the moving cutoff's limiting boundary, every prefix box
membership eventually agrees with membership in the limiting simplex. -/
lemma eventually_prefixBox {k : ℕ} (b : (n : ℕ) → Fin (n + 1)) (t : Time)
    (hb : Tendsto (fun n => gridTime n (b n)) atTop (𝓝 t))
    (x : Fin k → ℝ) (hne : ∀ i, x i ≠ (t : ℝ)) :
    ∀ᶠ n : ℕ in atTop, x ∈ (⋃ j : Fin k → Fin (n + 1), prefixBox n (b n) j) ↔
      (∀ i, x i ∈ Ioc 0 (t : ℝ)) ∧ StrictMono x := by
  classical
  by_cases hx : (∀ i, x i ∈ Ioc (0 : ℝ) 1) ∧ StrictMono x
  · let q : Times k := fun i => ⟨x i, (hx.1 i).1.le, (hx.1 i).2⟩
    have hq (i : Fin k) : 0 < (q i : ℝ) := (hx.1 i).1
    have hqm : StrictMono q := hx.2
    have hmem (n : ℕ) : x ∈ (⋃ j : Fin k → Fin (n + 1), prefixBox n (b n) j) ↔
        StrictMono (fun i => cellIndex n (q i)) ∧ ∀ i, cellIndex n (q i) < b n := by
      constructor
      · intro h
        obtain ⟨j, hj⟩ := mem_iUnion.mp h
        obtain ⟨hj, hcell⟩ := prefixBox_membership hj
        have heq : (fun i => cellIndex n (q i)) = j :=
          funext fun i => index_eq (show q i ∈ cell n (j i) from hcell i)
        simpa only [← heq] using hj
      · intro hj
        apply mem_iUnion.mpr
        refine ⟨fun i => cellIndex n (q i), ?_⟩
        simp only [prefixBox, if_pos hj, mem_univ_pi]
        exact fun i => mem_cellIndex n (q i) (hq i)
    have hcut (i : Fin k) : ∀ᶠ n : ℕ in atTop, cellIndex n (q i) < b n ↔ x i ≤ (t : ℝ) := by
      rcases lt_or_gt_of_ne (hne i) with hi | hi
      · have h := (grid_tendsto (q i) (hq i)).eventually_lt hb (show q i < t from hi)
        filter_upwards [h] with n hn
        exact iff_of_true ((grid_strictMono n).lt_iff_lt.mp hn) hi.le
      · have h := hb.eventually_lt (grid_tendsto (q i) (hq i)) (show t < q i from hi)
        filter_upwards [h] with n hn
        exact iff_of_false (not_lt.mpr ((grid_strictMono n).lt_iff_lt.mp hn).le) (not_le.mpr hi)
    filter_upwards [eventually_ordered q hq, eventually_all.mpr hcut] with n hm hc
    rw [hmem]
    constructor
    · intro h
      exact ⟨fun i => ⟨(hx.1 i).1, (hc i).mp (h.2 i)⟩, hx.2⟩
    · intro h
      exact ⟨hm.mpr hqm, fun i => (hc i).mpr (h.1 i).2⟩
  · apply Eventually.of_forall
    intro n
    apply iff_of_false
    · intro h
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact hx (prefixBox_subset hj)
    · intro h
      exact hx ⟨fun i => ⟨(h.1 i).1, (h.1 i).2.trans t.property.2⟩, h.2⟩

lemma realSimplex_measurable (k : ℕ) (t : ℝ) :
    MeasurableSet {x : Fin k → ℝ | (∀ i, x i ∈ Ioc 0 t) ∧ StrictMono x} := by
  have hm : MeasurableSet {x : Fin k → ℝ | StrictMono x} := by
    simp only [StrictMono, ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  have hi : MeasurableSet {x : Fin k → ℝ | ∀ i, x i ∈ Ioc 0 t} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_Ioc.preimage (measurable_pi_apply i)
  exact hi.inter hm

lemma positive_prefix_tendsto {k : ℕ} (μ : Fin k → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, NullSingletonClass (μ i)]
    (b : (n : ℕ) → Fin (n + 1)) (t : Time)
    (hb : Tendsto (fun n => gridTime n (b n)) atTop (𝓝 t)) :
    Tendsto (fun n => ∑ j : Fin k → Fin (n + 1),
      if StrictMono j ∧ ∀ i, j i < b n then ∏ i, (μ i).real (realCell n (j i)) else 0)
      atTop (𝓝 ((Measure.pi μ).real {x | (∀ i, x i ∈ Ioc 0 (t : ℝ)) ∧ StrictMono x})) := by
  classical
  have hne : ∀ᵐ x ∂Measure.pi μ, ∀ i, x i ≠ (t : ℝ) :=
    ae_all_iff.mpr fun i => Measure.ae_eval_ne μ i t
  have hlim := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    (μ := Measure.pi μ) (realSimplex_measurable k t)
    (fun n => MeasurableSet.iUnion (prefixBox_measurable n (b n)))
    (hne.mono (fun x hx => eventually_prefixBox b t hb x hx))
  have hr := (ENNReal.tendsto_toReal (measure_ne_top (Measure.pi μ) _)).comp hlim
  convert hr using 1 <;> try rfl
  ext n
  change _ = (Measure.pi μ).real (⋃ j : Fin k → Fin (n + 1), prefixBox n (b n) j)
  rw [measureReal_iUnion_fintype (prefixBox_disjoint n (b n)) (prefixBox_measurable n (b n))]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : StrictMono j ∧ ∀ i, j i < b n
  · simp [prefixBox, hj, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  · simp [prefixBox, hj]


lemma restricted_product_sub {k N : ℕ} (Q : (Fin k → Fin N) → Prop) [DecidablePred Q]
    (a b : Fin k → Fin N → ℝ) :
    (∑ j : Fin k → Fin N, if StrictMono j ∧ Q j then ∏ i, (a i (j i) - b i (j i)) else 0) =
    ∑ ε : Fin k → Bool, (∏ i, if ε i then (1 : ℝ) else -1) *
      ∑ j : Fin k → Fin N, if StrictMono j ∧ Q j then
        ∏ i, (if ε i then a i (j i) else b i (j i)) else 0 := by
  classical
  simpa only [ite_mul, one_mul, zero_mul, ite_and] using
    weighted_product_sub (fun j => if Q j then 1 else 0) a b

/-- Truncated sums converge even when their cutoff moves: positive atomless
Jordan measures identify their limit with the prefix-coordinate formula. -/
lemma prefix_tendsto {d : ℕ} (γ : BVPath d) (v : Word d)
    (b : (n : ℕ) → Fin (n + 1)) (t : Time)
    (hb : Tendsto (fun n => gridTime n (b n)) atTop (𝓝 t)) :
    Tendsto (fun n => prefixSum γ n (b n) v) atTop (𝓝 (prefixCoordinate γ t v)) := by
  classical
  rcases v with ⟨k, w⟩
  choose μ ν hμ hν haμ haν hcoord using fun i : Fin k =>
    Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_PrefixEmbedding.coordinate_measures γ (w i)
  let : ∀ i, IsFiniteMeasure (μ i) := hμ
  let : ∀ i, IsFiniteMeasure (ν i) := hν
  let : ∀ i, NullSingletonClass (μ i) := haμ
  let : ∀ i, NullSingletonClass (ν i) := haν
  let M (ε : Fin k → Bool) (i : Fin k) : Measure ℝ := if ε i then μ i else ν i
  have : ∀ ε i, IsFiniteMeasure (M ε i) := by
    intro ε i
    dsimp [M]
    split <;> infer_instance
  have : ∀ ε i, NullSingletonClass (M ε i) := by
    intro ε i
    dsimp [M]
    split <;> infer_instance
  have hcoord' (n : ℕ) (i : Fin k) (j : Fin (n + 1)) :
      (increment γ n j) (w i) = (μ i).real (realCell n j) - (ν i).real (realCell n j) := by
    have hn : (0 : ℝ) < n + 1 := by positivity
    exact hcoord i _
      ⟨by positivity, (div_le_one hn).mpr (by exact_mod_cast j.isLt.le)⟩
      _ (gridTime n j).property (div_le_div_of_nonneg_right (by linarith) hn.le)
  have hEq (n : ℕ) : prefixSum γ n (b n) ⟨k, w⟩ =
      ∑ ε : Fin k → Bool, (∏ i, if ε i then (1 : ℝ) else -1) *
        ∑ j : Fin k → Fin (n + 1), if StrictMono j ∧ ∀ i, j i < b n then
          ∏ i, (M ε i).real (realCell n (j i)) else 0 := by
    unfold prefixSum
    simp_rw [hcoord']
    rw [restricted_product_sub (fun j => ∀ i, j i < b n)
      (fun i j => (μ i).real (realCell n j)) (fun i j => (ν i).real (realCell n j))]
    apply Finset.sum_congr rfl
    intro ε _
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    split_ifs
    · apply Finset.prod_congr rfl
      intro i _
      dsimp [M]
      cases ε i <;> rfl
    · rfl
  rw [Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_PrefixEmbedding.prefix_formula
    γ w μ ν hcoord t]
  simp_rw [hEq]
  exact tendsto_finsetSum _ fun ε _ =>
    tendsto_const_nhds.mul (positive_prefix_tendsto (M ε) b t hb)

end HamblyLyonsPoissonLength.MarkerQuadratureProof

open HamblyLyonsPoissonLength.MarkerQuadratureProof

theorem HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_MarkedMomentBound_ShuffleIdentity_Quadrature_MarkerQuadrature.solution
    {d m : ℕ} (γ : BVPath d) (w : Fin m → Fin d)
    (P : PrefixMonomial d m) (hP : Continuous (weight γ P))
    (F : Times m → ℝ) (hF : Continuous F) :
    Tendsto (markerSum γ w P F) atTop
      (𝓝 (∑ ε : Fin m → Bool, ∫ t, signedWeight γ P ε t * F t
        ∂simplexMeasure γ w ε)) := by
  clear hP
  exact quadrature_of_prefix γ w P F hF (prefix_tendsto γ)

