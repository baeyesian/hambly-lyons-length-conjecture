import Mathlib
import HamblyLyonsPoissonLength.Defs
import HamblyLyonsPoissonLength.Scalar
import HamblyLyonsPoissonLength.Localization
import HamblyLyonsPoissonLength.MarkedShuffle
import HamblyLyonsPoissonLength.Thm.Root_CSupermultiplicative
import HamblyLyonsPoissonLength.Thm.Root_ScalarGrowth_LocalizedMoments_MarkedMomentBound_ShuffleIdentity

open scoped BigOperators Topology
open Set MeasureTheory HamblyLyons HamblyLyons.Localization

noncomputable section
namespace HamblyLyons.Localization.MarkedShuffle

lemma card_letters {d m : ℕ} (P : PrefixMonomial d m) (k : ℕ) :
    Fintype.card (Letters P k) = k + (m + (P.map (fun iw => iw.2.1)).sum) := by
  simp only [Letters, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  congr 2
  calc
    _ = (List.ofFn (fun j : Fin P.length => (P.get j).2.1)).sum :=
      List.sum_ofFn.symm
    _ = _ := congrArg List.sum (List.ofFn_getElem_eq_map P (fun iw => iw.2.1))

lemma proj_norm {d : ℕ} (a : Fin d) :
    ‖EuclideanSpace.proj (𝕜 := ℝ) a‖ ≤ 1 := by
  apply (EuclideanSpace.proj (𝕜 := ℝ) a).opNorm_le_bound (by norm_num)
  intro x
  simpa using (PiLp.norm_apply_le (p := 2) x a)

lemma covectors_norm {d m k : ℕ} {P : PrefixMonomial d m}
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ) (hℓ : ∀ i, ‖ℓ i‖ ≤ 1)
    (w : Fin m → Fin d) (e : Placement P k) (r) : ‖covectors ℓ w e r‖ ≤ 1 := by
  rcases h : e.symm r with i | (i | ⟨j, i⟩)
  · simpa only [covectors, h] using hℓ (gap e (Sum.inl i))
  · simpa only [covectors, h] using proj_norm (w i)
  · simpa only [covectors, h] using proj_norm ((P.get j).2.2 i)

end HamblyLyons.Localization.MarkedShuffle

namespace HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_MarkedMomentBound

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

/-- Pull a continuous observable through a positive weighted pushforward. -/
lemma integral_weighted_map {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [BorelSpace α] [CompactSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f g : α → ℝ) (hf : Continuous f) (hg : Continuous g)
    (φ : ℝ → ℝ) (hφ : Continuous φ) :
    (∫ x, φ x ∂Measure.map f (μ.withDensity fun t => ENNReal.ofReal (g t))) =
      ∫ t, max (g t) 0 * φ (f t) ∂μ := by
  rw [integral_map hf.measurable.aemeasurable hφ.aestronglyMeasurable]
  rw [integral_withDensity_eq_integral_toReal_smul hg.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal', smul_eq_mul]

lemma integrable_weighted_map {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [BorelSpace α] [CompactSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f g : α → ℝ) (hf : Continuous f) (hg : Continuous g)
    (φ : ℝ → ℝ) (hφ : Continuous φ) :
    Integrable φ (Measure.map f (μ.withDensity fun t => ENNReal.ofReal (g t))) := by
  have : IsFiniteMeasure (μ.withDensity fun t => ENNReal.ofReal (g t)) :=
    isFiniteMeasure_withDensity_ofReal
      (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).2
  apply (integrable_map_measure hφ.aestronglyMeasurable hf.measurable.aemeasurable).mpr
  exact (hφ.comp hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Subtracting the two positive parts recovers the signed simplex integral. -/
lemma moment_eq {d m : ℕ} (γ : BVPath d)
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ) (w : Fin m → Fin d)
    (P : PrefixMonomial d m) (hP : Continuous (weight γ P)) (k : ℕ) :
    (∫ x : ℝ, x ^ k ∂partMeasure γ ℓ w P true) -
      (∫ x : ℝ, x ^ k ∂partMeasure γ ℓ w P false) =
        ∑ ε : Fin m → Bool, ∫ t, signedWeight γ P ε t * phase γ ℓ t ^ k
          ∂simplexMeasure γ w ε := by
  classical
  have (ε : Fin m → Bool) := simplex_finite γ w ε
  have hφ : Continuous (fun x : ℝ => x ^ k) := continuous_id.pow k
  have hw (ε : Fin m → Bool) : Continuous (signedWeight γ P ε) := continuous_const.mul hP
  have hint (b : Bool) (ε : Fin m → Bool) :
      Integrable (fun x : ℝ => x ^ k) (Measure.map (phase γ ℓ)
        ((simplexMeasure γ w ε).withDensity fun t =>
          ENNReal.ofReal (if b then signedWeight γ P ε t else -signedWeight γ P ε t))) := by
    apply integrable_weighted_map _ _ _ (phase_continuous γ ℓ) _ _ hφ
    cases b
    · exact (hw ε).neg
    · exact hw ε
  unfold partMeasure
  rw [integral_finsetSum_measure (fun ε _ => hint true ε),
    integral_finsetSum_measure (fun ε _ => hint false ε), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ε _
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [integral_weighted_map _ _ _ (phase_continuous γ ℓ) (hw ε) _ hφ,
    integral_weighted_map _ _ (fun t => -signedWeight γ P ε t)
      (phase_continuous γ ℓ) (hw ε).neg _ hφ]
  have hp : Integrable (fun t => max (signedWeight γ P ε t) 0 * phase γ ℓ t ^ k)
      (simplexMeasure γ w ε) :=
    (((hw ε).max continuous_const).mul
      ((phase_continuous γ ℓ).pow k)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hn : Integrable (fun t => max (-signedWeight γ P ε t) 0 * phase γ ℓ t ^ k)
      (simplexMeasure γ w ε) :=
    ((((hw ε).neg).max continuous_const).mul
      ((phase_continuous γ ℓ).pow k)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub hp hn]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [← sub_mul]
  congr 1
  rcases le_total 0 (signedWeight γ P ε t) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring

lemma signature_zero {d : ℕ} (γ : BVPath d) (w : Fin 0 → Fin d) :
    signature γ 0 w = 1 := by
  have h : Filter.Tendsto (fun n => signatureSum γ 0 n w) Filter.atTop (𝓝 (1 : ℝ)) := by
    simp [signatureSum, StrictMono]
  exact h.limUnder_eq

lemma c_eq {d : ℕ} (γ : BVPath d) (n : ℕ) :
    c γ n = (n.factorial : ℝ) * scalarTensorNorm (signature γ n) := by
  cases n with
  | zero => simp [c, scalarTensorNorm, scalarEvaluation, signature_zero]
  | succ n => rfl

open MarkedShuffle
open HamblyLyonsPoissonLength.Root_CSupermultiplicative

open Classical in
/-- The labeled shuffle expansion has at most one unit-covector term per permutation. -/
lemma expansion_bound {d m k : ℕ} (γ : BVPath d) (P : PrefixMonomial d m)
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ) (hℓ : ∀ i, ‖ℓ i‖ ≤ 1)
    (w : Fin m → Fin d) :
    |∑ e : Placement P k, if Admissible e then
      scalarEvaluation (signature γ (Fintype.card (Letters P k))) (covectors ℓ w e)
      else 0| ≤ c γ (k + (m + (P.map (fun iw => iw.2.1)).sum)) := by
  classical
  let N := Fintype.card (Letters P k)
  calc
    _ ≤ ∑ e : Placement P k, |if Admissible e then
        scalarEvaluation (signature γ N) (covectors ℓ w e) else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e : Placement P k, scalarTensorNorm (signature γ N) := by
      apply Finset.sum_le_sum
      intro e _
      by_cases he : Admissible e
      · simp only [if_pos he]
        exact evaluation_le _ _ (covectors_norm ℓ hℓ w e)
      · simpa only [if_neg he, abs_zero] using scalar_nonneg (signature γ N)
    _ = (N.factorial : ℝ) * scalarTensorNorm (signature γ N) := by
      have hc : Fintype.card (Placement P k) = N.factorial :=
        Fintype.card_equiv (Fintype.equivFin (Letters P k))
      simp only [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
    _ = c γ (k + (m + (P.map (fun iw => iw.2.1)).sum)) := by
      rw [← c_eq, show N = _ from card_letters P k]

theorem solution
    {d m : ℕ} (γ : BVPath d)
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ) (hℓ : ∀ i, ‖ℓ i‖ ≤ 1)
    (w : Fin m → Fin d) (P : PrefixMonomial d m) (hP : Continuous (weight γ P))
    (k : ℕ) :
    |(∫ x : ℝ, x ^ k ∂(partMeasure γ ℓ w P true)) -
      (∫ x : ℝ, x ^ k ∂(partMeasure γ ℓ w P false))| ≤
      c γ (k + (m + (P.map (fun iw => iw.2.1)).sum)) := by
  rw [moment_eq γ ℓ w P hP k,
    Root_ScalarGrowth_LocalizedMoments_MarkedMomentBound_ShuffleIdentity γ ℓ w P hP k]
  exact expansion_bound γ P ℓ hℓ w

end HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_MarkedMomentBound
