import Mathlib
import HamblyLyonsPoissonLength.Defs
import HamblyLyonsPoissonLength.Localization
import HamblyLyonsPoissonLength.Thm.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_PrefixEmbedding_EraseSignature

noncomputable section
open scoped BigOperators Topology
open Filter Set HamblyLyons HamblyLyons.Localization MeasureTheory

namespace HamblyLyonsPoissonLength
namespace Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_PrefixEmbedding

/-- Continuous coordinate paths have finite atomless Jordan measures. -/
lemma coordinate_measures {d : ℕ} (γ : BVPath d) (c : Fin d) :
    ∃ μ ν : Measure ℝ, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      NullSingletonClass μ ∧ NullSingletonClass ν ∧
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
        γ.path b c - γ.path a c = μ.real (Ioc a b) - ν.real (Ioc a b) := by
  let p : ℝ → ℝ := fun t => (projIcc 0 1 (by norm_num) t : ℝ)
  have hp : Continuous p := continuous_subtype_val.comp continuous_projIcc
  have hpm : Monotone p := fun a b hab => monotone_projIcc (by norm_num) hab
  have hpr (t : ℝ) : p t ∈ Icc (0 : ℝ) 1 := (projIcc 0 1 (by norm_num) t).property
  have hv : BoundedVariationOn (γ.path ∘ p) univ := by
    exact ne_of_lt ((eVariationOn.comp_le_of_monotoneOn γ.path p (hpm.monotoneOn _)
      (fun t _ => hpr t)).trans_lt γ.bv.lt_top)
  let f : ℝ → ℝ := fun t => γ.path (p t) c
  have hf : BoundedVariationOn f univ :=
    (EuclideanSpace.proj (𝕜 := ℝ) c).lipschitz.comp_boundedVariationOn hv
  have hc : Continuous f :=
    (EuclideanSpace.proj (𝕜 := ℝ) c).continuous.comp (γ.continuous.comp_continuous hp hpr)
  let s : SignedMeasure ℝ := hf.vectorMeasure
  let μ := s.toJordanDecomposition.posPart
  let ν := s.toJordanDecomposition.negPart
  have hz (x : ℝ) : s {x} = 0 := by
    change hf.vectorMeasure {x} = 0
    rw [hf.vectorMeasure_singleton,
      hc.continuousAt.continuousWithinAt.rightLim_eq,
      hc.continuousAt.continuousWithinAt.leftLim_eq, sub_self]
  have hsing (x : ℝ) : μ {x} = 0 ∧ ν {x} = 0 := by
    have heq := s.apply_eq_posPart_real_sub_negPart_real (i := {x}) (measurableSet_singleton x)
    rw [hz] at heq
    have heq' : μ {x} = ν {x} :=
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp
        (sub_eq_zero.mp heq.symm)
    obtain ⟨S, _, hS, hSc⟩ := s.toJordanDecomposition.mutuallySingular
    by_cases hx : x ∈ S
    · have h : μ {x} = 0 := measure_mono_null (singleton_subset_iff.mpr hx) hS
      exact ⟨h, heq' ▸ h⟩
    · have h : ν {x} = 0 := measure_mono_null (singleton_subset_iff.mpr hx) hSc
      exact ⟨heq'.symm ▸ h, h⟩
  refine ⟨μ, ν, inferInstance, inferInstance, ⟨fun x => (hsing x).1⟩,
    ⟨fun x => (hsing x).2⟩, ?_⟩
  intro a ha b hb hab
  have hmeasure := hf.vectorMeasure_Ioc hab
  rw [hc.continuousAt.continuousWithinAt.rightLim_eq,
    hc.continuousAt.continuousWithinAt.rightLim_eq] at hmeasure
  have heq := s.apply_eq_posPart_real_sub_negPart_real (i := Ioc a b) measurableSet_Ioc
  rw [show s (Ioc a b) = f b - f a from hmeasure] at heq
  simpa only [f, p, projIcc_of_mem _ ha, projIcc_of_mem _ hb] using heq

private def cell (b : ℝ) (n : ℕ) (j : Fin (n + 1)) : Set ℝ :=
  Ioc (b * ((j : ℕ) / (n + 1 : ℝ))) (b * (((j : ℕ) + 1 : ℝ) / (n + 1 : ℝ)))

private lemma cell_subset {b : ℝ} (hb : 0 ≤ b) (n : ℕ) (j : Fin (n + 1)) :
    cell b n j ⊆ Ioc 0 b := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  intro t ht
  refine ⟨lt_of_le_of_lt (mul_nonneg hb (div_nonneg (Nat.cast_nonneg _) hn.le)) ht.1,
    ht.2.trans ?_⟩
  exact mul_le_of_le_one_right hb ((div_le_one hn).mpr
    (by exact_mod_cast (Nat.succ_le_iff.mpr j.isLt)))

private lemma cell_order {b : ℝ} (hb : 0 ≤ b) {n : ℕ} {j l : Fin (n + 1)}
    (hjl : j < l) {s t : ℝ} (hs : s ∈ cell b n j) (ht : t ∈ cell b n l) : s < t := by
  exact (hs.2.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (by exact_mod_cast (Nat.succ_le_iff.mpr hjl)) (by positivity)) hb)).trans_lt ht.1

private lemma cell_disjoint {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    Pairwise (fun j l => Disjoint (cell b n j) (cell b n l)) := by
  intro j l hjl
  apply Set.disjoint_left.mpr
  intro t htj htl
  rcases lt_or_gt_of_ne hjl with h | h
  · exact lt_irrefl t (cell_order hb h htj htl)
  · exact lt_irrefl t (cell_order hb h htl htj)

private lemma cell_cover (b : ℝ) (n : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 b) :
    ∃ j : Fin (n + 1), t ∈ cell b n j := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have h := Ioc_subset_biUnion_Ioc (n + 1) (fun i : ℕ => b * ((i : ℝ) / (n + 1 : ℝ)))
  have ht' : t ∈ Ioc (b * ((0 : ℕ) / (n + 1 : ℝ)))
      (b * ((n + 1 : ℕ) / (n + 1 : ℝ))) := by simpa [hn] using ht
  obtain ⟨j, hj, htj⟩ := Set.mem_iUnion₂.mp (h ht')
  exact ⟨⟨j, Finset.mem_range.mp hj⟩, by simpa [cell, Nat.cast_add, Nat.cast_one] using htj⟩

private def orderedBox {k : ℕ} (b : ℝ) (n : ℕ) (j : Fin k → Fin (n + 1)) :
    Set (Fin k → ℝ) :=
  if StrictMono j then Set.univ.pi (fun i => cell b n (j i)) else ∅

private lemma orderedBox_measurable {k : ℕ} (b : ℝ) (n : ℕ) (j : Fin k → Fin (n + 1)) :
    MeasurableSet (orderedBox b n j) := by
  classical
  unfold orderedBox
  split_ifs
  · exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)
  · exact MeasurableSet.empty

private lemma orderedBox_disjoint {k : ℕ} {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    Pairwise (fun j l => Disjoint (@orderedBox k b n j) (orderedBox b n l)) := by
  classical
  intro j l hjl
  by_cases hj : StrictMono j
  · by_cases hl : StrictMono l
    · simp only [orderedBox, if_pos hj, if_pos hl]
      apply Set.disjoint_left.mpr
      intro t htj htl
      obtain ⟨i, hi⟩ : ∃ i, j i ≠ l i := Function.ne_iff.mp hjl
      exact Set.disjoint_left.mp (cell_disjoint hb n hi)
        (htj i (mem_univ i)) (htl i (mem_univ i))
    · simp [orderedBox, hl]
  · simp [orderedBox, hj]

private lemma orderedBox_subset {k : ℕ} {b : ℝ} (hb : 0 ≤ b) (n : ℕ)
    (j : Fin k → Fin (n + 1)) :
    orderedBox b n j ⊆ {t | (∀ i, t i ∈ Ioc 0 b) ∧ StrictMono t} := by
  classical
  intro t ht
  by_cases hj : StrictMono j
  · simp only [orderedBox, if_pos hj, mem_univ_pi] at ht
    exact ⟨fun i => cell_subset hb n (j i) (ht i),
      fun i l hil => cell_order hb (hj hil) (ht i) (ht l)⟩
  · simp [orderedBox, hj] at ht

private lemma eventually_mem_orderedBox {k : ℕ} {b : ℝ} (hb : 0 ≤ b) (t : Fin k → ℝ) :
    ∀ᶠ n : ℕ in atTop,
      t ∈ (⋃ j : Fin k → Fin (n + 1), orderedBox b n j) ↔
        (∀ i, t i ∈ Ioc 0 b) ∧ StrictMono t := by
  classical
  by_cases ht : (∀ i, t i ∈ Ioc 0 b) ∧ StrictMono t
  · have hmesh : ∀ᶠ n : ℕ in atTop, ∀ i l : Fin k,
        i < l → b * (1 / (n + 1 : ℝ)) < t l - t i := by
      have hlim : Tendsto (fun n : ℕ => b * (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := b)).mul tendsto_one_div_add_atTop_nhds_zero_nat
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro l
      by_cases hil : i < l
      · exact (hlim.eventually (gt_mem_nhds (sub_pos.mpr (ht.2 hil)))).mono (fun n hn _ => hn)
      · exact Eventually.of_forall (fun n h => (hil h).elim)
    filter_upwards [hmesh] with n hn
    refine iff_of_true ?_ ht
    choose j hj using fun i => cell_cover b n (ht.1 i)
    have hjmono : StrictMono j := by
      intro i l hil
      by_contra hij
      have hji : j l ≤ j i := le_of_not_gt hij
      have hbound : b * (((j l : ℕ) : ℝ) / (n + 1 : ℝ)) ≤
          b * (((j i : ℕ) : ℝ) / (n + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (by exact_mod_cast hji) (by positivity)) hb
      have hgap := hn i l hil
      have hleft := (hj i).1
      have hright := (hj l).2
      rw [add_div, mul_add] at hright
      linarith
    exact mem_iUnion.mpr ⟨j, by simpa only [orderedBox, if_pos hjmono, mem_univ_pi] using hj⟩
  · apply Eventually.of_forall
    intro n
    refine iff_of_false ?_ ht
    intro hn
    obtain ⟨j, hj⟩ := mem_iUnion.mp hn
    exact ht (orderedBox_subset hb n j hj)

/-- The scaled ordered sums converge to the product measure of the prefix simplex. -/
lemma positive_measure_convergence (k : ℕ) (μ : Fin k → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun n => ∑ j : Fin k → Fin (n + 1),
      if StrictMono j then ∏ i, (μ i).real (cell b n (j i)) else 0)
      atTop (𝓝 ((Measure.pi μ).real {t | (∀ i, t i ∈ Ioc 0 b) ∧ StrictMono t})) := by
  classical
  let ν := Measure.pi μ
  let A : Set (Fin k → ℝ) := {t | (∀ i, t i ∈ Ioc 0 b) ∧ StrictMono t}
  have hlim := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop ν
    (fun n => MeasurableSet.iUnion (orderedBox_measurable b n)) (eventually_mem_orderedBox hb)
  have hr := (ENNReal.tendsto_toReal (measure_ne_top ν A)).comp hlim
  convert hr using 1 <;> try rfl
  ext n
  change _ = ν.real (⋃ j : Fin k → Fin (n + 1), orderedBox b n j)
  rw [measureReal_iUnion_fintype (orderedBox_disjoint hb n) (orderedBox_measurable b n)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : StrictMono j
  · simp [orderedBox, hj, ν, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  · simp [orderedBox, hj]

/-- The defining limit agrees with the signed product-measure formula. -/
lemma prefix_formula {d k : ℕ} (γ : BVPath d) (w : Fin k → Fin d)
    (μ ν : Fin k → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (hcoord : ∀ i, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
      γ.path b (w i) - γ.path a (w i) = (μ i).real (Ioc a b) - (ν i).real (Ioc a b))
    (t : Time) :
    prefixCoordinate γ t ⟨k, w⟩ =
      ∑ ε : Fin k → Bool, (∏ i, if ε i then (1 : ℝ) else -1) *
        (Measure.pi fun i => if ε i then μ i else ν i).real
          {x | (∀ i, x i ∈ Ioc 0 (t : ℝ)) ∧ StrictMono x} := by
  classical
  let M (ε : Fin k → Bool) (i : Fin k) : Measure ℝ := if ε i then μ i else ν i
  have : ∀ (ε : Fin k → Bool) (i : Fin k), IsFiniteMeasure (M ε i) := by
    intro ε i
    dsimp [M]
    split <;> infer_instance
  have hcoord' (n : ℕ) (i : Fin k) (j : Fin (n + 1)) :
      γ.path ((t : ℝ) * (((j : ℕ) + 1 : ℝ) / (n + 1 : ℝ))) (w i) -
        γ.path ((t : ℝ) * ((j : ℕ) / (n + 1 : ℝ))) (w i) =
        (μ i).real (cell t n j) - (ν i).real (cell t n j) := by
    have hn : (0 : ℝ) < n + 1 := by positivity
    have ha : (j : ℕ) / (n + 1 : ℝ) ≤ 1 :=
      (div_le_one hn).mpr (by exact_mod_cast j.isLt.le)
    have hb : ((j : ℕ) + 1 : ℝ) / (n + 1 : ℝ) ≤ 1 :=
      (div_le_one hn).mpr (by exact_mod_cast (Nat.succ_le_iff.mpr j.isLt))
    apply hcoord i
    · exact ⟨mul_nonneg t.property.1 (by positivity),
        (mul_le_of_le_one_right t.property.1 ha).trans t.property.2⟩
    · exact ⟨mul_nonneg t.property.1 (by positivity),
        (mul_le_of_le_one_right t.property.1 hb).trans t.property.2⟩
    · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hn.le) t.property.1
  have hexpand (n : ℕ) := Root_SignatureSumTendsto.ordered_sum_sub k (n + 1)
    (fun i j => (μ i).real (cell t n j)) (fun i j => (ν i).real (cell t n j))
  dsimp only [prefixCoordinate]
  simp_rw [hcoord', hexpand]
  apply Tendsto.limUnder_eq
  apply tendsto_finsetSum
  intro ε _
  apply tendsto_const_nhds.mul
  convert positive_measure_convergence k (M ε) t.property.1 using 1 <;> try rfl
  ext n
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hj
  · apply Finset.prod_congr rfl
    intro i _
    dsimp [M]
    split <;> rfl
  · rfl

private lemma simplex_measurable (k : ℕ) (b : ℝ) :
    MeasurableSet {x : Fin k → ℝ | (∀ i, x i ∈ Ioc 0 b) ∧ StrictMono x} := by
  have h : MeasurableSet {x : Fin k → ℝ | StrictMono x} := by
    simp only [StrictMono, ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  have hi : MeasurableSet {x : Fin k → ℝ | ∀ i, x i ∈ Ioc 0 b} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_Ioc.preimage (measurable_pi_apply i)
  exact hi.inter h

/-- Atomlessness makes a simplex's mass continuous in its upper endpoint. -/
lemma simplex_mass_continuous (k : ℕ) (μ : Fin k → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, NullSingletonClass (μ i)] :
    Continuous (fun b : ℝ => (Measure.pi μ).real
      {x | (∀ i, x i ∈ Ioc 0 b) ∧ StrictMono x}) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  apply (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 b)
    (simplex_measurable k b) (simplex_measurable k)
  have hne : ∀ᵐ x ∂Measure.pi μ, ∀ i, x i ≠ b :=
    (ae_all_iff).mpr (fun i => Measure.ae_eval_ne μ i b)
  filter_upwards [hne] with x hx
  have hi (i : Fin k) : ∀ᶠ c in 𝓝 b, x i ≤ c ↔ x i ≤ b := by
    rcases lt_or_gt_of_ne (hx i) with h | h
    · filter_upwards [lt_mem_nhds h] with c hc
      exact iff_of_true hc.le h.le
    · filter_upwards [gt_mem_nhds h] with c hc
      exact iff_of_false (not_le.mpr hc) (not_le.mpr h)
  filter_upwards [eventually_all.mpr hi] with c hc
  simp only [mem_Ioc, hc]

lemma prefix_continuous {d : ℕ} (γ : BVPath d) (v : Word d) :
    Continuous (fun t : Time => prefixCoordinate γ t v) := by
  classical
  rcases v with ⟨k, w⟩
  choose μ ν hμ hν haμ haν hcoord using fun i : Fin k => coordinate_measures γ (w i)
  let : ∀ i, IsFiniteMeasure (μ i) := hμ
  let : ∀ i, IsFiniteMeasure (ν i) := hν
  let : ∀ i, NullSingletonClass (μ i) := haμ
  let : ∀ i, NullSingletonClass (ν i) := haν
  simp_rw [prefix_formula γ w μ ν hcoord]
  apply continuous_finsetSum
  intro ε _
  apply continuous_const.mul
  let M (i : Fin k) : Measure ℝ := if ε i then μ i else ν i
  have : ∀ i, IsFiniteMeasure (M i) := by intro i; dsimp [M]; split <;> infer_instance
  have : ∀ i, NullSingletonClass (M i) := by intro i; dsimp [M]; split <;> infer_instance
  exact (simplex_mass_continuous k M).comp continuous_subtype_val

lemma prefix_one {d : ℕ} (γ : BVPath d) (t : Time) (a : Fin d) :
    prefixCoordinate γ t ⟨1, fun _ => a⟩ = γ.path t a - γ.path 0 a := by
  classical
  have heq (n : ℕ) :
      (∑ j : Fin 1 → Fin (n + 1), if StrictMono j then
        ∏ i : Fin 1, (γ.path ((t : ℝ) * (((j i : ℕ) + 1 : ℝ) / (n + 1 : ℝ))) a -
          γ.path ((t : ℝ) * ((j i : ℕ) / (n + 1 : ℝ))) a) else 0) =
        γ.path t a - γ.path 0 a := by
    have hm (j : Fin 1 → Fin (n + 1)) : StrictMono j :=
      fun i l h => (not_lt_of_ge (Subsingleton.elim l i).le h).elim
    simp only [hm, if_true, Fin.prod_univ_one]
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (n + 1)))
      (fun j : Fin 1 → Fin (n + 1) =>
        γ.path ((t : ℝ) * (((j 0 : ℕ) + 1 : ℝ) / (n + 1 : ℝ))) a -
          γ.path ((t : ℝ) * ((j 0 : ℕ) / (n + 1 : ℝ))) a)
      (fun j => γ.path ((t : ℝ) * (((j : ℕ) + 1 : ℝ) / (n + 1 : ℝ))) a -
        γ.path ((t : ℝ) * ((j : ℕ) / (n + 1 : ℝ))) a)
      (fun _ => by simp only [Equiv.funUnique_apply, Fin.default_eq_zero])]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      γ.path ((t : ℝ) * (((j : ℝ) + 1) / (n + 1 : ℝ))) a -
        γ.path ((t : ℝ) * ((j : ℝ) / (n + 1 : ℝ))) a) (n + 1)]
    have htel := Finset.sum_range_sub
      (fun j : ℕ => γ.path ((t : ℝ) * ((j : ℝ) / (n + 1 : ℝ))) a) (n + 1)
    simpa [Nat.cast_add, Nat.cast_one, show (n + 1 : ℝ) ≠ 0 by positivity] using htel
  unfold prefixCoordinate
  simp_rw [heq]
  exact tendsto_const_nhds.limUnder_eq

lemma endpoints_eq {d : ℕ} (γ : BVPath d) (s t : Time)
    (h : ∀ v : Word d, prefixCoordinate γ s v = prefixCoordinate γ t v) :
    γ.path s = γ.path t := by
  ext a
  have ha := h ⟨1, fun _ => a⟩
  rw [prefix_one, prefix_one] at ha
  linarith

/-- Replacing a closed segment by a pause gives a BV path, and removes exactly
the variation of the segment. The assertion is purely metric. -/
lemma erase_segment {d : ℕ} (γ : BVPath d) (s t : Time) (hst : s ≤ t)
    (heq : γ.path s = γ.path t) :
    ∃ ζ : BVPath d,
      (∀ u ∈ Icc (0 : ℝ) 1, ζ.path u =
        if u ≤ (s : ℝ) then γ.path u else
        if u ≤ (t : ℝ) then γ.path s else γ.path u) ∧
      length ζ + (eVariationOn γ.path (Icc (s : ℝ) (t : ℝ))).toReal = length γ := by
  classical
  let f : ℝ → Space d := fun u => if u ≤ (s : ℝ) then γ.path u else
    if u ≤ (t : ℝ) then γ.path s else γ.path u
  have hc' : ContinuousOn (fun u => if u ≤ (t : ℝ) then γ.path s else γ.path u)
      (Icc (0 : ℝ) 1) := by
    apply ContinuousOn.if _ continuousOn_const (γ.continuous.mono inter_subset_left)
    intro u hu
    have hut : u = (t : ℝ) := by simpa only [Iic_def, frontier_Iic, mem_singleton_iff] using hu.2
    simpa [hut] using heq
  have hc : ContinuousOn f (Icc (0 : ℝ) 1) := by
    apply ContinuousOn.if _ (γ.continuous.mono inter_subset_left) (hc'.mono inter_subset_left)
    intro u hu
    have hus : u = (s : ℝ) := by simpa only [Iic_def, frontier_Iic, mem_singleton_iff] using hu.2
    simp [hus, hst]
  have hleft : EqOn f γ.path (Icc (0 : ℝ) (s : ℝ)) := by
    intro u hu
    simp [f, hu.2]
  have hmid : EqOn f (fun _ => γ.path s) (Icc (s : ℝ) (t : ℝ)) := by
    intro u hu
    dsimp [f]
    split_ifs with hus hut
    · congr 1
      exact le_antisymm hus hu.1
    · rfl
    · exact (hut hu.2).elim
  have hright : EqOn f γ.path (Icc (t : ℝ) 1) := by
    intro u hu
    dsimp [f]
    split_ifs with hus hut
    · rfl
    · have hut' : u = (t : ℝ) := le_antisymm hut hu.1
      simpa [hut'] using heq
    · rfl
  have hsplit (g : ℝ → Space d) :
      eVariationOn g (Icc (0 : ℝ) 1) =
        eVariationOn g (Icc (0 : ℝ) (s : ℝ)) +
        eVariationOn g (Icc (s : ℝ) (t : ℝ)) +
        eVariationOn g (Icc (t : ℝ) 1) := by
    have h₁ := eVariationOn.Icc_add_Icc g (s := univ) s.property.1 hst (mem_univ _)
    have h₂ := eVariationOn.Icc_add_Icc g (s := univ) t.property.1 t.property.2 (mem_univ _)
    simp only [univ_inter] at h₁ h₂
    rw [← h₂, ← h₁]
  have hm0 : eVariationOn f (Icc (s : ℝ) (t : ℝ)) = 0 := by
    rw [eVariationOn.congr hmid]
    exact eVariationOn.constant_on (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl)
  have hfvar : eVariationOn f (Icc (0 : ℝ) 1) =
      eVariationOn γ.path (Icc (0 : ℝ) (s : ℝ)) +
      eVariationOn γ.path (Icc (t : ℝ) 1) := by
    rw [hsplit f, eVariationOn.congr hleft, hm0, eVariationOn.congr hright, add_zero]
  have hsum : eVariationOn f (Icc (0 : ℝ) 1) +
      eVariationOn γ.path (Icc (s : ℝ) (t : ℝ)) = eVariationOn γ.path (Icc (0 : ℝ) 1) := by
    rw [hfvar, hsplit γ.path]
    ac_rfl
  have hb : BoundedVariationOn f (Icc (0 : ℝ) 1) := by
    apply ne_of_lt
    exact (le_self_add.trans_eq hsum).trans_lt γ.bv.lt_top
  let ζ : BVPath d := ⟨f, hc, hb⟩
  refine ⟨ζ, fun u _ => rfl, ?_⟩
  have hmidfinite : eVariationOn γ.path (Icc (s : ℝ) (t : ℝ)) ≠ ⊤ :=
    (γ.bv.mono (Icc_subset_Icc s.property.1 t.property.2))
  change (eVariationOn f (Icc (0 : ℝ) 1)).toReal + _ =
    (eVariationOn γ.path (Icc (0 : ℝ) 1)).toReal
  rw [← ENNReal.toReal_add hb hmidfinite, hsum]

lemma constant_of_prefix_eq {d : ℕ} (η : BVPath d) (hη : IsReducedRepresentative η η)
    (s t : Time) (hst : s ≤ t)
    (hprefix : ∀ v : Word d, prefixCoordinate η s v = prefixCoordinate η t v) :
    ∀ u ∈ Icc (s : ℝ) (t : ℝ), η.path u = η.path (s : ℝ) := by
  obtain ⟨ζ, hζ, hlength⟩ := erase_segment η s t hst (endpoints_eq η s t hprefix)
  have hsame :=
    Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_PrefixEmbedding_EraseSignature
      η ζ s t hst hprefix hζ
  have hmin := hη.2 ζ hsame
  have hreal : (eVariationOn η.path (Icc (s : ℝ) (t : ℝ))).toReal = 0 := by
    have := ENNReal.toReal_nonneg (a := eVariationOn η.path (Icc (s : ℝ) (t : ℝ)))
    linarith
  have hfinite : eVariationOn η.path (Icc (s : ℝ) (t : ℝ)) ≠ ⊤ :=
    η.bv.mono (Icc_subset_Icc s.property.1 t.property.2)
  have hzero : eVariationOn η.path (Icc (s : ℝ) (t : ℝ)) = 0 := by
    simpa only [ENNReal.toReal_eq_zero_iff, hfinite, or_false] using hreal
  intro u hu
  apply edist_eq_zero.mp
  exact (eVariationOn.eq_zero_iff η.path).mp hzero u hu s ⟨le_rfl, hst⟩

end Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_PrefixEmbedding

open Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_PrefixEmbedding

theorem Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_PrefixEmbedding.solution
    {d : ℕ} (η : BVPath d) (hη : IsReducedRepresentative η η) :
    (∀ v : Word d, Continuous (fun t : Time => prefixCoordinate η t v)) ∧
    ∀ s t : Time,
      (∀ v : Word d, prefixCoordinate η s v = prefixCoordinate η t v) →
      ∀ u ∈ Icc (min (s : ℝ) (t : ℝ)) (max (s : ℝ) (t : ℝ)),
        η.path u = η.path (s : ℝ) := by
  refine ⟨prefix_continuous η, ?_⟩
  intro s t hprefix
  rcases le_total s t with hst | hts
  · have hst' : (s : ℝ) ≤ (t : ℝ) := hst
    simpa only [min_eq_left hst', max_eq_right hst'] using
      constant_of_prefix_eq η hη s t hst hprefix
  · have h := constant_of_prefix_eq η hη t s hts (fun v => (hprefix v).symm)
    have hts' : (t : ℝ) ≤ (s : ℝ) := hts
    intro u hu
    exact (h u (by simpa only [min_eq_right hts', max_eq_left hts'] using hu)).trans
      (endpoints_eq η s t hprefix).symm

end HamblyLyonsPoissonLength
