import Mathlib
import HamblyLyonsPoissonLength.Defs
import HamblyLyonsPoissonLength.Localization
import HamblyLyonsPoissonLength.Thm.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_StieltjesWitness_TensorDetection

open scoped BigOperators Topology
open Set MeasureTheory HamblyLyons HamblyLyons.Localization

noncomputable section
namespace HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_StieltjesWitness

lemma delete_lower {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    i.castSucc.succAbove j.castSucc = (i.succAbove j).castSucc := by
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> rfl

lemma delete_upper {n : ℕ} {E : Type*} (v : Fin (n + 2) → E)
    (i : Fin (n + 1)) (hi : v i.castSucc = v i.succ) (j : Fin n) :
    v (i.castSucc.succAbove j.succ) = v (i.succAbove j).succ := by
  by_cases h : (j : ℕ) + 1 = i
  · have h₁ : i.castSucc.succAbove j.succ = i.succ := by
      apply Fin.ext
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> simp_all
    have h₂ : (i.succAbove j).succ = i.castSucc := by
      apply Fin.ext
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> simp_all
      omega
    rw [h₁, h₂, hi]
  · congr 1
    apply Fin.ext
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> simp_all <;> omega

lemma delete_sum {d n : ℕ} (η : BVPath d) (v : Fin (n + 2) → Time)
    (ℓ : Fin (n + 1) → Space d →L[ℝ] ℝ) (i : Fin (n + 1))
    (hi : v i.castSucc = v i.succ) :
    (∑ j : Fin n, ℓ (i.succAbove j)
      (η.path (v (i.castSucc.succAbove j.succ)) -
        η.path (v (i.castSucc.succAbove j.castSucc)))) =
      ∑ j : Fin (n + 1), ℓ j (η.path (v j.succ) - η.path (v j.castSucc)) := by
  rw [Fin.sum_univ_succAbove _ i]
  simp only [hi, sub_self, map_zero, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [delete_lower, delete_upper v i hi]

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
          change (t i : ℝ) ≤ 1
          exact (t i).property.2
        | cast j => simpa [partition] using ht hij'

/-- Extract a polygon from the defining supremum of variation, adjoin the
endpoints, and choose a norming covector for each increment. -/
lemma exists_polygon {d : ℕ} (η : BVPath d) (r : ℝ) (hr : 0 ≤ r)
    (hrL : r < length η) :
    ∃ (m : ℕ) (t : Times m) (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ),
      Monotone (partition t) ∧ (∀ i, ‖ℓ i‖ ≤ 1) ∧ r < phase η ℓ t := by
  classical
  have hv : ENNReal.ofReal r < eVariationOn η.path (Icc 0 1) :=
    (ENNReal.ofReal_lt_iff_lt_toReal hr η.bv).mpr hrL
  rw [eVariationOn, lt_iSup_iff] at hv
  obtain ⟨⟨n, u, hu, hus⟩, hsum⟩ := hv
  have hsum' : r < ∑ i : Fin n, ‖η.path (u (i + 1)) - η.path (u i)‖ := by
    have hfin : (∑ i ∈ Finset.range n, edist (η.path (u (i + 1))) (η.path (u i))) ≠ ⊤ := by
      simp
    have := (ENNReal.ofReal_lt_iff_lt_toReal hr hfin).mp hsum
    simpa [ENNReal.toReal_sum, edist_dist, dist_eq_norm, Finset.sum_range] using this
  let t : Times (n + 1) := fun i => ⟨u i, hus i⟩
  choose ℓ hℓnorm hℓval using fun i : Fin (n + 2) =>
    exists_dual_vector'' ℝ (η.path (partition t i.succ) - η.path (partition t i.castSucc))
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hℓval
  refine ⟨n + 1, t, ℓ, partition_monotone t (fun i j hij => hu hij),
    hℓnorm, ?_⟩
  unfold phase
  simp_rw [hℓval]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have heq : (∑ i : Fin n, ‖η.path (partition t i.castSucc.succ.succ) -
      η.path (partition t i.castSucc.succ.castSucc)‖) =
      ∑ i : Fin n, ‖η.path (u (i + 1)) - η.path (u i)‖ := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [partition, Fin.cons_succ, Fin.castSucc_succ, Fin.snoc_castSucc]
    rw [Fin.succ_castSucc, Fin.snoc_castSucc]
    rfl
  rw [heq]
  linarith [norm_nonneg (η.path (partition t (0 : Fin (n + 2)).succ) -
    η.path (partition t (0 : Fin (n + 2)).castSucc)),
    norm_nonneg (η.path (partition t (Fin.last n).succ.succ) -
      η.path (partition t (Fin.last n).succ.castSucc))]

lemma partition_reconstruct {m : ℕ} (v : Fin (m + 2) → Time)
    (h₀ : v 0 = ⟨0, by norm_num⟩) (h₁ : v (Fin.last (m + 1)) = ⟨1, by norm_num⟩) :
    partition (fun i : Fin m => v i.succ.castSucc) = v := by
  funext i
  cases i using Fin.cases with
  | zero => simpa [partition] using h₀.symm
  | succ i =>
    cases i using Fin.lastCases with
    | last => simpa [partition] using h₁.symm
    | cast i => simp [partition]

lemma delete_endpoints {m : ℕ} (v : Fin (m + 3) → Time)
    (h₀ : v 0 = ⟨0, by norm_num⟩) (h₁ : v (Fin.last (m + 2)) = ⟨1, by norm_num⟩)
    (i : Fin (m + 2)) (hi : v i.castSucc = v i.succ) :
    v (i.castSucc.succAbove 0) = ⟨0, by norm_num⟩ ∧
      v (i.castSucc.succAbove (Fin.last (m + 1))) = ⟨1, by norm_num⟩ := by
  constructor
  · by_cases hiz : i = 0
    · subst i
      simpa using hi.symm.trans h₀
    · have hindex : i.castSucc.succAbove 0 = 0 := by
        apply Fin.ext
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_zero]
        split_ifs <;> simp_all
      rwa [hindex]
  · have hindex : i.castSucc.succAbove (Fin.last (m + 1)) = Fin.last (m + 2) := by
      apply Fin.ext
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
      split_ifs <;> simp_all
      omega
    rwa [hindex]

/-- Deleting a repeated vertex preserves the projected polygonal sum. -/
lemma delete_marker {d m : ℕ} (η : BVPath d) (t : Times (m + 1))
    (ℓ : Fin (m + 2) → Space d →L[ℝ] ℝ)
    (ht : Monotone (partition t)) (hℓ : ∀ i, ‖ℓ i‖ ≤ 1)
    (hrep : ¬ StrictMono (partition t)) :
    ∃ (s : Times m) (L : Fin (m + 1) → Space d →L[ℝ] ℝ),
      Monotone (partition s) ∧ (∀ i, ‖L i‖ ≤ 1) ∧ phase η L s = phase η ℓ t := by
  have hrep' : ∃ i : Fin (m + 2), partition t i.castSucc = partition t i.succ := by
    rw [Fin.strictMono_iff_lt_succ] at hrep
    push Not at hrep
    obtain ⟨i, hi⟩ := hrep
    exact ⟨i, le_antisymm (ht (Fin.castSucc_le_succ i)) hi⟩
  obtain ⟨i, hi⟩ := hrep'
  let v : Fin (m + 2) → Time := fun j => partition t (i.castSucc.succAbove j)
  have hv := delete_endpoints (partition t) (by simp [partition]) (by simp [partition]) i hi
  have hp := partition_reconstruct v hv.1 hv.2
  refine ⟨fun j => v j.succ.castSucc, fun j => ℓ (i.succAbove j), ?_,
    fun j => hℓ _, ?_⟩
  · rw [hp]
    exact ht.comp (Fin.strictMono_succAbove _).monotone
  · simp only [phase, hp]
    exact delete_sum η (partition t) ℓ i hi

lemma phase_continuous {d m : ℕ} (η : BVPath d)
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ) : Continuous (phase η ℓ) := by
  have hp (i : Fin (m + 2)) : Continuous (fun t : Times m => partition t i) := by
    cases i using Fin.cases with
    | zero => simpa [partition] using
        (continuous_const : Continuous (fun _ : Times m => (⟨0, by norm_num⟩ : Time)))
    | succ i =>
      cases i using Fin.lastCases with
      | last => simpa [partition] using
          (continuous_const : Continuous (fun _ : Times m => (⟨1, by norm_num⟩ : Time)))
      | cast i => simpa [partition] using
          (continuous_apply i : Continuous (fun t : Times m => t i))
  apply continuous_finsetSum
  intro i _
  apply (ℓ i).continuous.comp
  apply Continuous.sub
  · exact η.continuous.comp_continuous
      (continuous_subtype_val.comp (hp i.succ)) (fun t => (partition t i.succ).property)
  · exact η.continuous.comp_continuous
      (continuous_subtype_val.comp (hp i.castSucc)) (fun t => (partition t i.castSucc).property)

lemma phase_flat {d m : ℕ} (η : BVPath d)
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ) (s t : Times m)
    (hst : ∀ i (u : ℝ),
      u ∈ Icc (min (s i : ℝ) (t i : ℝ)) (max (s i : ℝ) (t i : ℝ)) →
      η.path u = η.path (s i : ℝ)) : phase η ℓ s = phase η ℓ t := by
  have hpath (i : Fin (m + 2)) :
      η.path (partition s i) = η.path (partition t i) := by
    cases i using Fin.cases with
    | zero => simp [partition]
    | succ i =>
      cases i using Fin.lastCases with
      | last => simp [partition]
      | cast i =>
        simpa [partition] using (hst i (t i) ⟨min_le_right _ _, le_max_right _ _⟩).symm
  simp only [phase, hpath]

/-- At the least number of markers detecting the threshold, every boundary
configuration lies below it: otherwise a repeated vertex could be removed. -/
lemma minimal_polygon {d : ℕ} (η : BVPath d) (r : ℝ) (hr : 0 ≤ r)
    (hrL : r < length η) :
    ∃ (m : ℕ) (t : Times m) (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ),
      StrictMono (partition t) ∧ (∀ i, ‖ℓ i‖ ≤ 1) ∧ r < phase η ℓ t ∧
      (∀ s : Times m, Monotone (partition s) →
        ¬ StrictMono (partition s) → phase η ℓ s ≤ r) := by
  classical
  let P (m : ℕ) : Prop := ∃ (t : Times m) (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ),
    Monotone (partition t) ∧ (∀ i, ‖ℓ i‖ ≤ 1) ∧ r < phase η ℓ t
  have hex : ∃ m, P m := exists_polygon η r hr hrL
  obtain ⟨t, ℓ, ht, hℓ, hphase⟩ := Nat.find_spec hex
  have hboundary (s : Times (Nat.find hex)) (hs : Monotone (partition s))
      (hns : ¬ StrictMono (partition s)) : phase η ℓ s ≤ r := by
    by_contra! hgt
    generalize hn : Nat.find hex = n at *
    cases n with
    | zero =>
      exact hns (Fin.strictMono_iff_lt_succ.mpr (by
        intro i
        fin_cases i
        change (0 : ℝ) < 1
        norm_num))
    | succ n =>
      obtain ⟨s', L, hs', hL, heq⟩ := delete_marker η s ℓ hs hℓ hns
      apply Nat.find_min hex (m := n) (by omega)
      exact ⟨s', L, hs', hL, heq ▸ hgt⟩
  refine ⟨Nat.find hex, t, ℓ, ?_, hℓ, hphase, hboundary⟩
  by_contra h
  exact (not_le_of_gt hphase) (hboundary t ht h)

theorem solution
    {d : ℕ} (η : BVPath d) (r : ℝ) (hr : 0 ≤ r) (hrL : r < length η) :
    ∃ (m : ℕ) (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ)
      (w : Fin m → Fin d) (g : C(Times m, ℝ)) (f : ℝ → ℝ),
      (∀ i, ‖ℓ i‖ ≤ 1) ∧ Continuous f ∧ HasCompactSupport f ∧
      (∀ x ≤ r, f x = 0) ∧
      (∀ s t : Times m,
        (∀ i (u : ℝ),
          u ∈ Icc (min (s i : ℝ) (t i : ℝ)) (max (s i : ℝ) (t i : ℝ)) →
          η.path u = η.path (s i : ℝ)) → g s = g t) ∧
      (∑ ε : Fin m → Bool, (∏ i, if ε i then (1 : ℝ) else -1) *
        ∫ t, g t * f (phase η ℓ t) ∂simplexMeasure η w ε) ≠ 0 := by
  classical
  obtain ⟨m, t, ℓ, ht, hℓ, hgt, hboundary⟩ := minimal_polygon η r hr hrL
  have hdisjoint : Disjoint {phase η ℓ t} (Iic r) := by
    apply Set.disjoint_left.mpr
    intro x hx hxr
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact (not_le_of_gt hgt) hxr
  obtain ⟨f, hf₁, hf₀, hfc, _⟩ :=
    exists_continuous_one_zero_of_isCompact isCompact_singleton isClosed_Iic hdisjoint
  have hfzero (x : ℝ) (hx : x ≤ r) : f x = 0 := hf₀ hx
  let H : C(Times m, ℝ) := ⟨fun s => f (phase η ℓ s),
    f.continuous.comp (phase_continuous η ℓ)⟩
  have hHflat : ∀ s t : Times m,
      (∀ i (u : ℝ),
        u ∈ Icc (min (s i : ℝ) (t i : ℝ)) (max (s i : ℝ) (t i : ℝ)) →
        η.path u = η.path (s i : ℝ)) → H s = H t := by
    intro s t hst
    exact congrArg f (phase_flat η ℓ s t hst)
  have hHboundary (s : Times m) (hs : Monotone (partition s))
      (hns : ¬ StrictMono (partition s)) : H s = 0 :=
    hfzero _ (hboundary s hs hns)
  have hHne : ∃ s : Times m, StrictMono (partition s) ∧ H s ≠ 0 := by
    refine ⟨t, ht, ?_⟩
    change f (phase η ℓ t) ≠ 0
    have hfone : f (phase η ℓ t) = 1 := hf₁ (mem_singleton _)
    rw [hfone]
    norm_num
  obtain ⟨w, g, hgflat, hdetect⟩ :=
    HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_StieltjesWitness_TensorDetection
      η H hHflat hHboundary hHne
  exact ⟨m, ℓ, w, g, f, hℓ, f.continuous, hfc, hfzero, hgflat, hdetect⟩

end HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_StieltjesWitness
