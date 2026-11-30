import Mathlib
import HamblyLyonsPoissonLength.Defs
import HamblyLyonsPoissonLength.Localization
import HamblyLyonsPoissonLength.Thm.Root_SignatureSumTendsto
import HamblyLyonsPoissonLength.Thm.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_PrefixEmbedding
import HamblyLyonsPoissonLength.Thm.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_StieltjesWitness

open scoped BigOperators Topology
open Set MeasureTheory HamblyLyons HamblyLyons.Localization

noncomputable section
namespace HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization

/-- Stone--Weierstrass on the image of a family of coordinates: a continuous
functional detecting a function constant on coordinate fibers detects a monomial. -/
lemma exists_monomial {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    (p : ι → C(X, ℝ)) (g : C(X, ℝ))
    (hg : ∀ x y, (∀ i, p i x = p i y) → g x = g y)
    (L : C(X, ℝ) →L[ℝ] ℝ) (hne : L g ≠ 0) :
    ∃ l : List ι, L (l.map p).prod ≠ 0 := by
  classical
  by_contra! hz
  let e : X → (ι → ℝ) := fun x i => p i x
  have he : Continuous e := continuous_pi fun i => (p i).continuous
  let S := Set.range e
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_range he)
  let q : C(X, S) := ⟨Set.rangeFactorization e, he.subtype_mk _⟩
  have hq : Function.Surjective q := Set.rangeFactorization_surjective
  let G : S → ℝ := fun y => g (hq y).choose
  have hGq : ∀ x, G (q x) = g x := by
    intro x
    apply hg
    intro i
    have h := congrArg (fun z : S => z.val i) (hq (q x)).choose_spec
    exact h
  have hG : Continuous G :=
    (Topology.IsQuotientMap.of_surjective_continuous hq q.continuous).continuous_iff.mpr
      (by simpa only [Function.comp_def, hGq] using g.continuous)
  let c : ι → C(S, ℝ) := fun i =>
    ⟨fun y => y.val i, (continuous_apply i).comp continuous_subtype_val⟩
  let A := Algebra.adjoin ℝ (Set.range c)
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hn : ∃ i, x.val i ≠ y.val i := by
      by_contra! h
      exact hxy (Subtype.ext (funext h))
    obtain ⟨i, hi⟩ := hn
    exact ⟨c i, ⟨c i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩, hi⟩
  let K : C(S, ℝ) →L[ℝ] ℝ := L.comp (ContinuousMap.compCLM ℝ ℝ q)
  have hK (l : List ι) : K (l.map c).prod = 0 := by
    change L (((l.map c).prod).comp q) = 0
    have hp : ((l.map c).prod).comp q = (l.map p).prod := by
      induction l with
      | nil => ext x; simp
      | cons i l ih =>
        simpa only [List.map_cons, List.prod_cons, ContinuousMap.mul_comp, ih] using
          congrArg (fun z : C(X, ℝ) => z * (l.map p).prod)
            (show (c i).comp q = p i by rfl)
    rw [hp]
    exact hz l
  have hA : A.toSubmodule ≤ K.ker := by
    rw [Algebra.adjoin_eq_span]
    apply Submodule.span_le.mpr
    intro a ha
    have hl : ∃ l : List ι, (l.map c).prod = a := by
      induction ha using Submonoid.closure_induction with
      | mem a ha =>
        obtain ⟨i, rfl⟩ := ha
        exact ⟨[i], by simp⟩
      | one => exact ⟨[], by simp⟩
      | mul a b ha hb iha ihb =>
        obtain ⟨la, rfl⟩ := iha
        obtain ⟨lb, rfl⟩ := ihb
        exact ⟨la ++ lb, by simp⟩
    obtain ⟨l, rfl⟩ := hl
    exact hK l
  have hzero : K ⟨G, hG⟩ = 0 := by
    apply closure_minimal hA K.isClosed_ker
    exact ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A hsep
      ⟨G, hG⟩
  apply hne
  change L ((⟨G, hG⟩ : C(S, ℝ)).comp q) = 0 at hzero
  have hcm : (⟨G, hG⟩ : C(S, ℝ)).comp q = g := by
    ext x
    exact hGq x
  rwa [hcm] at hzero

/-- Integration on a compact space, bounded by the total mass. -/
def integralMap {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    C(X, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g => ∫ x, g x ∂μ
      map_add' := fun g h => integral_add
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c g => by simpa using integral_const_mul c (fun x => g x) }
    (μ.real univ) fun g => by
      change ‖∫ x, g x ∂μ‖ ≤ μ.real univ * ‖g‖
      rw [mul_comm]
      exact norm_integral_le_of_norm_le_const
        (Filter.Eventually.of_forall fun x => g.norm_coe_le_norm x)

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

/-- The two positive pushforwards give the signed simplex pairing for any
continuous observable, not just powers. -/
lemma pairing_eq {d m : ℕ} (γ : BVPath d)
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ) (w : Fin m → Fin d)
    (P : PrefixMonomial d m) (hP : Continuous (weight γ P))
    (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x : ℝ, f x ∂partMeasure γ ℓ w P true) -
      (∫ x : ℝ, f x ∂partMeasure γ ℓ w P false) =
        ∑ ε : Fin m → Bool, (∏ i, if ε i then (1 : ℝ) else -1) *
          ∫ t, weight γ P t * f (phase γ ℓ t) ∂simplexMeasure γ w ε := by
  classical
  have (ε : Fin m → Bool) := simplex_finite γ w ε
  have hw (ε : Fin m → Bool) : Continuous (signedWeight γ P ε) := continuous_const.mul hP
  have hint (b : Bool) (ε : Fin m → Bool) :
      Integrable f (Measure.map (phase γ ℓ)
        ((simplexMeasure γ w ε).withDensity fun t =>
          ENNReal.ofReal (if b then signedWeight γ P ε t else -signedWeight γ P ε t))) := by
    apply integrable_weighted_map _ _ _ (phase_continuous γ ℓ) _ _ hf
    cases b
    · exact (hw ε).neg
    · exact hw ε
  unfold partMeasure
  rw [integral_finsetSum_measure (fun ε _ => hint true ε),
    integral_finsetSum_measure (fun ε _ => hint false ε), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ε _
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [integral_weighted_map _ _ _ (phase_continuous γ ℓ) (hw ε) _ hf,
    integral_weighted_map _ _ (fun t => -signedWeight γ P ε t)
      (phase_continuous γ ℓ) (hw ε).neg _ hf]
  have hp : Integrable (fun t => max (signedWeight γ P ε t) 0 * f (phase γ ℓ t))
      (simplexMeasure γ w ε) :=
    (((hw ε).max continuous_const).mul
      (hf.comp (phase_continuous γ ℓ))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hn : Integrable (fun t => max (-signedWeight γ P ε t) 0 * f (phase γ ℓ t))
      (simplexMeasure γ w ε) :=
    ((((hw ε).neg).max continuous_const).mul
      (hf.comp (phase_continuous γ ℓ))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub hp hn, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [← sub_mul]
  have hmax : max (signedWeight γ P ε t) 0 - max (-signedWeight γ P ε t) 0 =
      signedWeight γ P ε t := by
    rcases le_total 0 (signedWeight γ P ε t) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
  rw [hmax]
  exact mul_assoc _ _ _

/-- Integrating a variable continuous weight is a continuous linear functional. -/
def pairingMap {d m : ℕ} (γ : BVPath d)
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ) (w : Fin m → Fin d)
    (f : ℝ → ℝ) (hf : Continuous f) : C(Times m, ℝ) →L[ℝ] ℝ := by
  classical
  have (ε : Fin m → Bool) := simplex_finite γ w ε
  let F : C(Times m, ℝ) := ⟨fun t => f (phase γ ℓ t), hf.comp (phase_continuous γ ℓ)⟩
  exact ∑ ε : Fin m → Bool, (∏ i, if ε i then (1 : ℝ) else -1) •
    (integralMap (simplexMeasure γ w ε)).comp ((ContinuousLinearMap.mul ℝ C(Times m, ℝ)).flip F)

lemma pairingMap_apply {d m : ℕ} (γ : BVPath d)
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ) (w : Fin m → Fin d)
    (f : ℝ → ℝ) (hf : Continuous f) (g : C(Times m, ℝ)) :
    pairingMap γ ℓ w f hf g =
      ∑ ε : Fin m → Bool, (∏ i, if ε i then (1 : ℝ) else -1) *
        ∫ t, g t * f (phase γ ℓ t) ∂simplexMeasure γ w ε := by
  simp [pairingMap, integralMap, mul_comm]

/-- Pass to the compact prefix-signature image, approximate there, and extract
one monomial from a detected polynomial. -/
theorem solution
    {d : ℕ} (η : BVPath d) (hη : IsReducedRepresentative η η)
    (r : ℝ) (hr : 0 ≤ r) (hrL : r < length η) :
    ∃ (m : ℕ) (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ)
      (w : Fin m → Fin d) (P : PrefixMonomial d m) (f : ℝ → ℝ),
      (∀ i, ‖ℓ i‖ ≤ 1) ∧ Continuous (weight η P) ∧
      Continuous f ∧ HasCompactSupport f ∧
      (∀ x ≤ r, f x = 0) ∧
      (∫ x : ℝ, f x ∂(partMeasure η ℓ w P true)) ≠
        (∫ x : ℝ, f x ∂(partMeasure η ℓ w P false)) := by
  classical
  obtain ⟨hcont, hsep⟩ :=
    Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_PrefixEmbedding
      η hη
  obtain ⟨m, ℓ, w, g, f, hℓ, hf, hfc, hfzero, hg, hne⟩ :=
    Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_StieltjesWitness
      η r hr hrL
  let p : (Fin m × Word d) → C(Times m, ℝ) := fun iw =>
    ⟨fun t => prefixCoordinate η (t iw.1) iw.2,
      (hcont iw.2).comp (continuous_apply iw.1)⟩
  have hfib : ∀ s t : Times m, (∀ iw, p iw s = p iw t) → g s = g t := by
    intro s t h
    apply hg s t
    intro i u hu
    exact hsep (s i) (t i) (fun v => h (i, v)) u hu
  let L := pairingMap η ℓ w f hf
  have hLg : L g ≠ 0 := by
    simpa only [L, pairingMap_apply] using hne
  obtain ⟨P, hPne⟩ := exists_monomial p g hfib L hLg
  have heval (Q : PrefixMonomial d m) (t : Times m) :
      (Q.map p).prod t = weight η Q t := by
    induction Q with
    | nil => simp [weight]
    | cons iw Q ih =>
      change p iw t * (Q.map p).prod t = p iw t * weight η Q t
      rw [ih]
  have hP : Continuous (weight η P) := by
    convert ((P.map p).prod).continuous using 1
    ext t
    exact (heval P t).symm
  refine ⟨m, ℓ, w, P, f, hℓ, hP, hf, hfc, hfzero, ?_⟩
  apply sub_ne_zero.mp
  rw [pairing_eq η ℓ w P hP f hf]
  simpa only [L, pairingMap_apply, heval] using hPne

end HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization
