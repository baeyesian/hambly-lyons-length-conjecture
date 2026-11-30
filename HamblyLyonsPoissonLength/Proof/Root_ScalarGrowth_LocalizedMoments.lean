import Mathlib
import HamblyLyonsPoissonLength.Defs
import HamblyLyonsPoissonLength.Scalar
import HamblyLyonsPoissonLength.Localization
import HamblyLyonsPoissonLength.Thm.Root_SignatureSumTendsto
import HamblyLyonsPoissonLength.Thm.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization
import HamblyLyonsPoissonLength.Thm.Root_ScalarGrowth_LocalizedMoments_MarkedMomentBound

open scoped BigOperators Topology
open Set MeasureTheory HamblyLyons HamblyLyons.Localization

namespace HamblyLyons.Localization

lemma coordinate_finite {d : ℕ} (γ : BVPath d) (a : Fin d) (b : Bool) :
    IsFiniteMeasure (coordinateMeasure γ a b) := by
  have h := HamblyLyonsPoissonLength.Root_SignatureSumTendsto.coordinate_measures γ a
  have := h.choose_spec.choose_spec.1
  have := h.choose_spec.choose_spec.2.1
  unfold coordinateMeasure
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

lemma simplex_finite {d m : ℕ} (γ : BVPath d) (w : Fin m → Fin d) (ε : Fin m → Bool) :
    IsFiniteMeasure (simplexMeasure γ w ε) := by
  have (i : Fin m) := coordinate_finite γ (w i) (ε i)
  unfold simplexMeasure
  infer_instance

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

/-- Continuous weights on the compact time cube give finite weighted pushforwards. -/
lemma part_finite {d m : ℕ} (γ : BVPath d)
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ) (w : Fin m → Fin d)
    (P : PrefixMonomial d m) (hP : Continuous (weight γ P)) (b : Bool) :
    IsFiniteMeasure (partMeasure γ ℓ w P b) := by
  have (ε : Fin m → Bool) := simplex_finite γ w ε
  have hd (ε : Fin m → Bool) : Continuous (fun t =>
      if b then signedWeight γ P ε t else -signedWeight γ P ε t) := by
    have hc : Continuous (signedWeight γ P ε) := continuous_const.mul hP
    cases b
    · exact hc.neg
    · exact hc
  have (ε : Fin m → Bool) :=
    isFiniteMeasure_withDensity_ofReal ((hd ε).integrable_of_hasCompactSupport
      (μ := simplexMeasure γ w ε)
      (HasCompactSupport.of_compactSpace _)).2
  unfold partMeasure
  infer_instance

lemma partition_monotone {m : ℕ} (t : Times m) (ht : StrictMono t) :
    Monotone (partition t) := by
  intro i j hij
  cases i using Fin.cases with
  | zero => exact (partition t j).property.1
  | succ i =>
    cases j using Fin.cases with
    | zero => simp at hij
    | succ j =>
      have hij' : i ≤ j := by simpa using hij
      cases j using Fin.lastCases with
      | last =>
        change (partition t i.succ : ℝ) ≤ (partition t (Fin.last m).succ : ℝ)
        simpa only [partition, Fin.cons_succ, Fin.snoc_last] using
          (partition t i.succ).property.2
      | cast j =>
        cases i using Fin.lastCases with
        | last => simp at hij'
        | cast i =>
          simpa [partition] using ht.monotone (show i ≤ j by simpa using hij')

/-- The variation bound applies to every ordered marker partition, including endpoints. -/
lemma polygonal_bound {d m : ℕ} (γ : BVPath d) (t : Times m) (ht : StrictMono t) :
    (∑ i : Fin (m + 1), ‖γ.path (partition t i.succ) -
      γ.path (partition t i.castSucc)‖) ≤ length γ := by
  let u : ℕ → ℝ := fun n => partition t (Fin.clamp n (m + 1))
  have hu : Monotone u := fun i j hij =>
    partition_monotone t ht (Fin.clamp_monotone hij)
  have hb := eVariationOn.sum_le (f := γ.path) (n := m + 1) hu
    (fun i => (partition t (Fin.clamp i (m + 1))).property)
  have hr := ENNReal.toReal_mono γ.bv hb
  have hc (i : Fin (m + 1)) : Fin.clamp (i : ℕ) (m + 1) = i.castSucc := by
    apply Fin.ext
    simp only [Fin.clamp, Fin.val_castSucc, Nat.min_eq_left (Nat.le_of_lt i.isLt)]
  have hs (i : Fin (m + 1)) : Fin.clamp ((i : ℕ) + 1) (m + 1) = i.succ := by
    apply Fin.ext
    simp only [Fin.clamp, Fin.val_succ, Nat.min_eq_left (Nat.succ_le_of_lt i.isLt)]
  simpa [u, length, edist_dist, dist_eq_norm, Finset.sum_range, hc, hs,
    ENNReal.toReal_sum] using hr

lemma phase_bound {d m : ℕ} (γ : BVPath d)
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ) (hℓ : ∀ i, ‖ℓ i‖ ≤ 1)
    (t : Times m) (ht : StrictMono t) : phase γ ℓ t ∈ Icc (-length γ) (length γ) := by
  apply abs_le.mp
  calc
    |phase γ ℓ t| ≤ ∑ i : Fin (m + 1),
        |ℓ i (γ.path (partition t i.succ) - γ.path (partition t i.castSucc))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (m + 1),
        ‖γ.path (partition t i.succ) - γ.path (partition t i.castSucc)‖ := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ ‖ℓ i‖ * ‖γ.path (partition t i.succ) - γ.path (partition t i.castSucc)‖ :=
          (ℓ i).le_opNorm _
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (hℓ i) (norm_nonneg _)
    _ ≤ length γ := polygonal_bound γ t ht

/-- Weighting preserves the simplex support, and its projected sums stay within the length. -/
lemma part_support {d m : ℕ} (γ : BVPath d)
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ) (hℓ : ∀ i, ‖ℓ i‖ ≤ 1)
    (w : Fin m → Fin d) (P : PrefixMonomial d m) (b : Bool) :
    partMeasure γ ℓ w P b ((Icc (-length γ) (length γ))ᶜ) = 0 := by
  classical
  unfold partMeasure
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro ε _
  rw [Measure.map_apply (phase_continuous γ ℓ).measurable measurableSet_Icc.compl]
  apply withDensity_absolutelyContinuous
  unfold simplexMeasure
  rw [Measure.restrict_apply ((phase_continuous γ ℓ).measurable measurableSet_Icc.compl)]
  have he : phase γ ℓ ⁻¹' (Icc (-length γ) (length γ))ᶜ ∩ {t | StrictMono t} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    exact ht.1 (phase_bound γ ℓ hℓ t ht.2)
  rw [he, measure_empty]

end HamblyLyons.Localization

theorem HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments.solution
    {d : ℕ} (η : BVPath d) (hη : IsReducedRepresentative η η)
    (r : ℝ) (hr : 0 ≤ r) (hrL : r < length η) :
    ∃ (q : ℕ) (A : ℝ) (μ ν : Measure ℝ) (f : ℝ → ℝ),
      0 ≤ A ∧ IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      μ ((Icc (-length η) (length η))ᶜ) = 0 ∧
      ν ((Icc (-length η) (length η))ᶜ) = 0 ∧
      Continuous f ∧ HasCompactSupport f ∧
      (∀ x ≤ r, f x = 0) ∧
      (∫ x : ℝ, f x ∂μ) ≠ (∫ x : ℝ, f x ∂ν) ∧
      ∀ k : ℕ,
        |(∫ x : ℝ, x ^ k ∂μ) - (∫ x : ℝ, x ^ k ∂ν)| ≤ A * c η (k + q) := by
  obtain ⟨m, ℓ, w, P, f, hℓ, hP, hf, hfc, hfzero, hne⟩ :=
    HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization
      η hη r hr hrL
  refine ⟨m + (P.map (fun iw => iw.2.1)).sum, 1,
    partMeasure η ℓ w P true, partMeasure η ℓ w P false, f,
    zero_le_one, part_finite η ℓ w P hP true, part_finite η ℓ w P hP false,
    part_support η ℓ hℓ w P true, part_support η ℓ hℓ w P false,
    hf, hfc, hfzero, hne, ?_⟩
  intro k
  simpa only [one_mul] using
    HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_MarkedMomentBound
      η ℓ hℓ w P hP k
