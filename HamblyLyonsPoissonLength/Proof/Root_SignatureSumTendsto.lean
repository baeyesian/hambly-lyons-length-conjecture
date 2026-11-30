import Mathlib
import HamblyLyonsPoissonLength.Defs

open scoped BigOperators Topology
open Filter Set HamblyLyons MeasureTheory

namespace HamblyLyonsPoissonLength.Root_SignatureSumTendsto

/-- Extend a coordinate constantly outside the interval, then take the Jordan decomposition
of its Stieltjes measure. Continuity identifies interval masses with path increments. -/
lemma coordinate_measures {d : ℕ} (γ : BVPath d) (c : Fin d) :
    ∃ μ ν : Measure ℝ, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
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
  refine ⟨s.toJordanDecomposition.posPart, s.toJordanDecomposition.negPart,
    inferInstance, inferInstance, ?_⟩
  intro a ha b hb hab
  have hmeasure := hf.vectorMeasure_Ioc hab
  have har : f.rightLim a = f a := hc.continuousAt.continuousWithinAt.rightLim_eq
  have hbr : f.rightLim b = f b := hc.continuousAt.continuousWithinAt.rightLim_eq
  rw [har, hbr] at hmeasure
  have heq := s.apply_eq_posPart_real_sub_negPart_real (i := Ioc a b) measurableSet_Ioc
  rw [show s (Ioc a b) = f b - f a from hmeasure] at heq
  simpa only [f, p, projIcc_of_mem _ ha, projIcc_of_mem _ hb] using heq

private def cell (n : ℕ) (j : Fin (n + 1)) : Set ℝ :=
  Ioc ((j : ℕ) / (n + 1 : ℝ)) (((j : ℕ) + 1 : ℝ) / (n + 1 : ℝ))

private lemma cell_subset (n : ℕ) (j : Fin (n + 1)) : cell n j ⊆ Ioc (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  intro t ht
  refine ⟨lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hn.le) ht.1, ht.2.trans ?_⟩
  exact (div_le_one hn).mpr (by exact_mod_cast (Nat.succ_le_iff.mpr j.isLt))

private lemma cell_order {n : ℕ} {j l : Fin (n + 1)} (hjl : j < l)
    {s t : ℝ} (hs : s ∈ cell n j) (ht : t ∈ cell n l) : s < t := by
  have hn : (0 : ℝ) ≤ n + 1 := by positivity
  exact (hs.2.trans (div_le_div_of_nonneg_right
    (by exact_mod_cast (Nat.succ_le_iff.mpr hjl)) hn)).trans_lt ht.1

private lemma cell_disjoint (n : ℕ) : Pairwise (fun j l => Disjoint (cell n j) (cell n l)) := by
  intro j l hjl
  apply Set.disjoint_left.mpr
  intro t htj htl
  rcases lt_or_gt_of_ne hjl with h | h
  · exact lt_irrefl t (cell_order h htj htl)
  · exact lt_irrefl t (cell_order h htl htj)

private lemma cell_cover (n : ℕ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ∃ j : Fin (n + 1), t ∈ cell n j := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have h := Ioc_subset_biUnion_Ioc (n + 1) (fun i : ℕ => (i : ℝ) / (n + 1 : ℝ))
  have ht' : t ∈ Ioc ((0 : ℕ) / (n + 1 : ℝ)) ((n + 1 : ℕ) / (n + 1 : ℝ)) := by
    simpa [hn] using ht
  obtain ⟨j, hj, htj⟩ := Set.mem_iUnion₂.mp (h ht')
  exact ⟨⟨j, Finset.mem_range.mp hj⟩, by simpa [cell, Nat.cast_add, Nat.cast_one] using htj⟩

private def orderedBox {k : ℕ} (n : ℕ) (j : Fin k → Fin (n + 1)) : Set (Fin k → ℝ) :=
  if StrictMono j then Set.univ.pi (fun i => cell n (j i)) else ∅

private lemma orderedBox_measurable {k : ℕ} (n : ℕ) (j : Fin k → Fin (n + 1)) :
    MeasurableSet (orderedBox n j) := by
  classical
  unfold orderedBox
  split_ifs
  · exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)
  · exact MeasurableSet.empty

private lemma orderedBox_disjoint {k : ℕ} (n : ℕ) :
    Pairwise (fun j l => Disjoint (@orderedBox k n j) (orderedBox n l)) := by
  classical
  intro j l hjl
  by_cases hj : StrictMono j
  · by_cases hl : StrictMono l
    · simp only [orderedBox, if_pos hj, if_pos hl]
      apply Set.disjoint_left.mpr
      intro t htj htl
      obtain ⟨i, hi⟩ : ∃ i, j i ≠ l i := Function.ne_iff.mp hjl
      exact Set.disjoint_left.mp (cell_disjoint n hi)
        (htj i (mem_univ i)) (htl i (mem_univ i))
    · simp [orderedBox, hl]
  · simp [orderedBox, hj]

private lemma orderedBox_subset {k : ℕ} (n : ℕ) (j : Fin k → Fin (n + 1)) :
    orderedBox n j ⊆ {t | (∀ i, t i ∈ Ioc (0 : ℝ) 1) ∧ StrictMono t} := by
  classical
  intro t ht
  by_cases hj : StrictMono j
  · simp only [orderedBox, if_pos hj, mem_univ_pi] at ht
    exact ⟨fun i => cell_subset n (j i) (ht i), fun i l hil => cell_order (hj hil) (ht i) (ht l)⟩
  · simp [orderedBox, hj] at ht

/-- Distinct ordered times eventually lie in distinct ordered cells; tuples with a repeated
or unordered time never belong to an ordered box. -/
private lemma eventually_mem_orderedBox {k : ℕ} (t : Fin k → ℝ) :
    ∀ᶠ n : ℕ in atTop,
      t ∈ (⋃ j : Fin k → Fin (n + 1), orderedBox n j) ↔
        (∀ i, t i ∈ Ioc (0 : ℝ) 1) ∧ StrictMono t := by
  classical
  by_cases ht : (∀ i, t i ∈ Ioc (0 : ℝ) 1) ∧ StrictMono t
  · have hmesh : ∀ᶠ n : ℕ in atTop, ∀ i l : Fin k,
        i < l → 1 / (n + 1 : ℝ) < t l - t i := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro l
      by_cases hil : i < l
      · exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
          (gt_mem_nhds (sub_pos.mpr (ht.2 hil)))).mono (fun n hn _ => hn)
      · exact Eventually.of_forall (fun n h => (hil h).elim)
    filter_upwards [hmesh] with n hn
    refine iff_of_true ?_ ht
    choose j hj using fun i => cell_cover n (ht.1 i)
    have hjmono : StrictMono j := by
      intro i l hil
      by_contra hij
      have hji : j l ≤ j i := le_of_not_gt hij
      have hbound : ((j l : ℕ) : ℝ) / (n + 1 : ℝ) ≤
          ((j i : ℕ) : ℝ) / (n + 1 : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hji) (by positivity)
      have hgap := hn i l hil
      have hleft := (hj i).1
      have hright := (hj l).2
      rw [add_div] at hright
      linarith
    exact mem_iUnion.mpr ⟨j, by simpa only [orderedBox, if_pos hjmono, mem_univ_pi] using hj⟩
  · apply Eventually.of_forall
    intro n
    refine iff_of_false ?_ ht
    intro hn
    obtain ⟨j, hj⟩ := mem_iUnion.mp hn
    exact ht (orderedBox_subset n j hj)

/-- The ordered sum is the product measure of a disjoint union of boxes. Pointwise
convergence of these sets gives convergence of their measures by dominated convergence. -/
lemma positive_measure_convergence (k : ℕ) (μ : Fin k → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] :
    ∃ l : ℝ, Tendsto (fun n => ∑ j : Fin k → Fin (n + 1),
      if StrictMono j then ∏ i, (μ i).real
        (Ioc ((j i : ℕ) / (n + 1 : ℝ)) (((j i : ℕ) + 1 : ℝ) / (n + 1 : ℝ))) else 0)
      atTop (𝓝 l) := by
  classical
  let ν := Measure.pi μ
  let A : Set (Fin k → ℝ) := {t | (∀ i, t i ∈ Ioc (0 : ℝ) 1) ∧ StrictMono t}
  have hlim := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop ν
    (fun n => MeasurableSet.iUnion (orderedBox_measurable n)) eventually_mem_orderedBox
  have hr := (ENNReal.tendsto_toReal (measure_ne_top ν A)).comp hlim
  refine ⟨ν.real A, ?_⟩
  convert hr using 1 <;> try rfl
  ext n
  change _ = ν.real (⋃ j : Fin k → Fin (n + 1), orderedBox n j)
  rw [measureReal_iUnion_fintype (orderedBox_disjoint n) (orderedBox_measurable n)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : StrictMono j
  · simp [orderedBox, hj, ν, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, cell]
  · simp [orderedBox, hj]

/-- Expand coordinate differences into a finite signed sum of positive-measure products. -/
lemma ordered_sum_sub (k N : ℕ) (a b : Fin k → Fin N → ℝ) :
    (∑ j : Fin k → Fin N, if StrictMono j then ∏ i, (a i (j i) - b i (j i)) else 0) =
    ∑ ε : Fin k → Bool, (∏ i, if ε i then (1 : ℝ) else -1) *
      ∑ j : Fin k → Fin N, if StrictMono j then
        ∏ i, (if ε i then a i (j i) else b i (j i)) else 0 := by
  classical
  have hp (j : Fin k → Fin N) : (∏ i, (a i (j i) - b i (j i))) =
      ∑ ε : Fin k → Bool, (∏ i, if ε i then (1 : ℝ) else -1) *
        ∏ i, (if ε i then a i (j i) else b i (j i)) := by
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (i : Fin k) (e : Bool) =>
      (if e then (1 : ℝ) else -1) * (if e then a i (j i) else b i (j i)))]
    · apply Finset.prod_congr rfl
      intro i _
      simp [sub_eq_add_neg]
  simp_rw [hp]
  have hi (j : Fin k → Fin N) :
      (if StrictMono j then ∑ ε : Fin k → Bool,
        (∏ i, if ε i then (1 : ℝ) else -1) *
        ∏ i, (if ε i then a i (j i) else b i (j i)) else 0) =
      ∑ ε : Fin k → Bool, (∏ i, if ε i then (1 : ℝ) else -1) *
        (if StrictMono j then ∏ i, (if ε i then a i (j i) else b i (j i)) else 0) := by
    by_cases hj : StrictMono j <;> simp [hj]
  simp_rw [hi]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

theorem solution {d : ℕ} (γ : BVPath d) (k : ℕ)
    (w : Fin k → Fin d) :
    Tendsto (fun n => signatureSum γ k n w) atTop (𝓝 (signature γ k w)) := by
  classical
  choose μ ν hμ hν hcoord using fun i : Fin k => coordinate_measures γ (w i)
  let : ∀ i, IsFiniteMeasure (μ i) := hμ
  let : ∀ i, IsFiniteMeasure (ν i) := hν
  let M (ε : Fin k → Bool) (i : Fin k) : Measure ℝ := if ε i then μ i else ν i
  have : ∀ (ε : Fin k → Bool) (i : Fin k), IsFiniteMeasure (M ε i) := by
    intro ε i
    dsimp [M]
    split <;> infer_instance
  choose l hl using fun ε : Fin k → Bool => positive_measure_convergence k (M ε)
  have heq (n : ℕ) : signatureSum γ k n w =
      ∑ ε : Fin k → Bool, (∏ i, if ε i then (1 : ℝ) else -1) *
        ∑ j : Fin k → Fin (n + 1), if StrictMono j then
          ∏ i, (M ε i).real (Ioc ((j i : ℕ) / (n + 1 : ℝ))
            (((j i : ℕ) + 1 : ℝ) / (n + 1 : ℝ))) else 0 := by
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hcoord' (i : Fin k) (j : Fin (n + 1)) :
        γ.path (((j : ℕ) + 1 : ℝ) / (n + 1 : ℝ)) (w i) -
          γ.path ((j : ℕ) / (n + 1 : ℝ)) (w i) =
        (μ i).real (cell n j) - (ν i).real (cell n j) := by
      apply hcoord i
      · exact ⟨div_nonneg (Nat.cast_nonneg _) hn.le,
          (div_le_one hn).mpr (by exact_mod_cast j.isLt.le)⟩
      · exact ⟨div_nonneg (by positivity) hn.le,
          (div_le_one hn).mpr (by exact_mod_cast (Nat.succ_le_iff.mpr j.isLt))⟩
      · exact div_le_div_of_nonneg_right (by linarith) hn.le
    unfold signatureSum
    simp_rw [hcoord']
    rw [ordered_sum_sub k (n + 1) (fun i j => (μ i).real (cell n j))
      (fun i j => (ν i).real (cell n j))]
    apply Finset.sum_congr rfl
    intro ε _
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : StrictMono j
    · simp only [if_pos hj]
      apply Finset.prod_congr rfl
      intro i _
      dsimp [M, cell]
      split <;> rfl
    · simp only [if_neg hj]
  apply tendsto_nhds_limUnder
  refine ⟨∑ ε : Fin k → Bool, (∏ i, if ε i then (1 : ℝ) else -1) * l ε, ?_⟩
  simp_rw [heq]
  exact tendsto_finsetSum _ (fun ε _ => tendsto_const_nhds.mul (hl ε))

end HamblyLyonsPoissonLength.Root_SignatureSumTendsto
