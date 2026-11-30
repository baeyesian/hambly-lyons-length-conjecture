import Mathlib
import HamblyLyonsPoissonLength.Defs
import HamblyLyonsPoissonLength.Localization

open scoped BigOperators Topology ENNReal NNReal
open Set MeasureTheory HamblyLyons HamblyLyons.Localization Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.longLine false
namespace HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_StieltjesWitness_TensorDetection_ScalarSeparation

abbrev FlatInterval {d : ℕ} (η : BVPath d) (s t : Time) : Prop :=
  ∀ u : ℝ, u ∈ Icc (min (s : ℝ) (t : ℝ)) (max (s : ℝ) (t : ℝ)) →
    η.path u = η.path (s : ℝ)

/-- Cumulative variation is continuous, and its fibers are exactly the flat subpaths. -/
lemma exists_clock {d : ℕ} (η : BVPath d) :
    ∃ q : C(Time, ℝ), Monotone q ∧ ∀ s t, q s = q t ↔ FlatInterval η s t := by
  let p : Time → Space d := fun t => η.path t
  have hp : Continuous p := continuousOn_iff_continuous_domRestrict.mp η.continuous
  have hb : BoundedVariationOn p univ := by
    exact ne_of_lt ((eVariationOn.comp_le_of_monotoneOn η.path Subtype.val
      (fun _ _ _ _ h => h) (fun t _ => t.property)).trans_lt η.bv.lt_top)
  let v : Time → ℝ := variationOnFromTo p univ ⟨0, by norm_num⟩
  have hv : Continuous v := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply continuousAt_iff_continuous_left'_right'.mpr
    constructor
    · have h := variationOnFromTo.tendsto_left (mem_univ (⟨0, by norm_num⟩ : Time))
        (mem_univ x) hb.locallyBoundedVariationOn
        (hp.continuousAt.tendsto.mono_left inf_le_left :
          Tendsto p (𝓝[univ ∩ Iio x] x) (𝓝 (p x)))
      simpa [v, ContinuousWithinAt] using h
    · have h := variationOnFromTo.tendsto_right (mem_univ (⟨0, by norm_num⟩ : Time))
        (mem_univ x) hb.locallyBoundedVariationOn
        (hp.continuousAt.tendsto.mono_left inf_le_left :
          Tendsto p (𝓝[univ ∩ Ioi x] x) (𝓝 (p x)))
      simpa [v, ContinuousWithinAt] using h
  refine ⟨⟨v, hv⟩, fun s t h =>
    variationOnFromTo.monotoneOn hb.locallyBoundedVariationOn (mem_univ _)
      (mem_univ s) (mem_univ t) h, ?_⟩
  intro s t
  change v s = v t ↔ _
  rw [show (v s = v t) ↔ variationOnFromTo p univ s t = 0 from
    variationOnFromTo.eq_left_iff hb.locallyBoundedVariationOn
      (mem_univ _) (mem_univ _) (mem_univ _)]
  rw [variationOnFromTo.eq_zero_iff hb.locallyBoundedVariationOn (mem_univ _) (mem_univ _)]
  constructor
  · intro h u hu
    have hu01 : u ∈ Icc (0 : ℝ) 1 :=
      ⟨(le_min s.property.1 t.property.1).trans hu.1,
        hu.2.trans (max_le s.property.2 t.property.2)⟩
    exact edist_eq_zero.mp (h (x := ⟨u, hu01⟩) ⟨mem_univ _, hu⟩
      (y := s) ⟨mem_univ _, min_le_left s t, le_max_left s t⟩)
  · intro h x hx y hy
    change edist (η.path (x : ℝ)) (η.path (y : ℝ)) = 0
    rw [h x hx.2, h y hy.2, edist_self]

lemma coordinate_finite {d : ℕ} (η : BVPath d) (a : Fin d) (b : Bool) :
    IsFiniteMeasure (coordinateMeasure η a b) := by
  have h := HamblyLyonsPoissonLength.Root_SignatureSumTendsto.coordinate_measures η a
  have := h.choose_spec.choose_spec.1
  have := h.choose_spec.choose_spec.2.1
  unfold coordinateMeasure
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

local instance {d : ℕ} (η : BVPath d) (a : Fin d) (b : Bool) :
    IsFiniteMeasure (coordinateMeasure η a b) := coordinate_finite η a b

lemma coordinate_increment {d : ℕ} (η : BVPath d) (a : Fin d) (s t : Time)
    (hst : s ≤ t) :
    η.path t a - η.path s a =
      (coordinateMeasure η a true).real (Ioc s t) -
      (coordinateMeasure η a false).real (Ioc s t) := by
  have h := HamblyLyonsPoissonLength.Root_SignatureSumTendsto.coordinate_measures η a
  have hpre : (projIcc 0 1 (by norm_num) ⁻¹' Ioc s t) ∩ Ioc (0 : ℝ) 1 =
      Ioc (s : ℝ) (t : ℝ) := by
    ext u
    constructor
    · rintro ⟨hu, hu01⟩
      rw [mem_preimage, projIcc_of_mem _ ⟨hu01.1.le, hu01.2⟩] at hu
      exact hu
    · intro hu
      have hu01 : u ∈ Ioc (0 : ℝ) 1 := ⟨s.property.1.trans_lt hu.1, hu.2.trans t.property.2⟩
      refine ⟨?_, hu01⟩
      rw [mem_preimage, projIcc_of_mem _ ⟨hu01.1.le, hu01.2⟩]
      exact hu
  have hm (μ : Measure ℝ) :
      (Measure.map (projIcc 0 1 (by norm_num)) (μ.restrict (Ioc 0 1))).real (Ioc s t) =
        μ.real (Ioc (s : ℝ) (t : ℝ)) := by
    rw [measureReal_def, Measure.map_apply continuous_projIcc.measurable measurableSet_Ioc,
      Measure.restrict_apply (continuous_projIcc.measurable measurableSet_Ioc), hpre]
    rfl
  simpa only [coordinateMeasure, Bool.false_eq_true, ↓reduceIte, hm] using
    h.choose_spec.choose_spec.2.2 s s.property t t.property hst

/-- A continuous monotone clock loses no signed measure when the signed mass
of every collapsed interval is already zero. -/
lemma map_injective_of_flat_intervals (q : C(Time, ℝ)) (hq : Monotone q)
    (μ ν : Measure Time) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmap : Measure.map q μ = Measure.map q ν)
    (hflat : ∀ s t : Time, s ≤ t → q s = q t → μ (Ioc s t) = ν (Ioc s t)) :
    μ = ν := by
  apply Measure.ext_of_Iic
  intro t
  let S : Set Time := q ⁻¹' Iic (q t)
  have hc : IsCompact S := (isClosed_Iic.preimage q.continuous).isCompact
  obtain ⟨b, hb, hmax⟩ := hc.exists_isGreatest ⟨t, show q t ≤ q t from le_rfl⟩
  have htb : t ≤ b := hmax (show q t ≤ q t from le_rfl)
  have hqb : q t = q b := le_antisymm (hq htb) hb
  have hS : S = Iic b := by
    ext x
    exact ⟨fun hx => hmax hx, fun hx => (hq hx).trans hb⟩
  have heq : μ (Iic b) = ν (Iic b) := by
    have hm := congrArg (fun ρ : Measure ℝ => ρ (Iic (q t))) hmap
    simpa only [Measure.map_apply q.continuous.measurable measurableSet_Iic, ← hS] using hm
  have hf := hflat t b htb hqb
  have hd : Iic b \ Ioc t b = Iic t := by
    ext x
    simp only [Set.mem_sdiff, mem_Iic, mem_Ioc]
    constructor
    · exact fun h => le_of_not_gt (fun htx => h.2 ⟨htx, h.1⟩)
    · exact fun h => ⟨h.trans htb, fun hh => (not_lt_of_ge h) hh.1⟩
  rw [← hd, measure_sdiff Ioc_subset_Iic_self measurableSet_Ioc.nullMeasurableSet (measure_ne_top μ _),
    measure_sdiff Ioc_subset_Iic_self measurableSet_Ioc.nullMeasurableSet (measure_ne_top ν _), heq, hf]

/-- Testing against `f` times functions of cumulative variation identifies the
positive and negative coordinate measures weighted by `f²`. -/
lemma weighted_measures_eq {d : ℕ} (η : BVPath d) (f : C(Time, ℝ))
    (hflat : ∀ s t : Time, FlatInterval η s t → f s = f t)
    (hpair : ∀ (a : Fin d) (g : C(Time, ℝ)),
      (∀ s t : Time, FlatInterval η s t → g s = g t) →
      (∫ x, g x * f x ∂coordinateMeasure η a true) -
        (∫ x, g x * f x ∂coordinateMeasure η a false) = 0)
    (a : Fin d) :
    (coordinateMeasure η a true).withDensity (fun x => ENNReal.ofReal (f x ^ 2)) =
    (coordinateMeasure η a false).withDensity (fun x => ENNReal.ofReal (f x ^ 2)) := by
  obtain ⟨q, hq, hqflat⟩ := exists_clock η
  let w : Time → ℝ≥0∞ := fun x => ENNReal.ofReal (f x ^ 2)
  have hw : Measurable w := (f.continuous.pow 2).measurable.ennreal_ofReal
  have hfinite (b : Bool) : IsFiniteMeasure ((coordinateMeasure η a b).withDensity w) :=
    isFiniteMeasure_withDensity_ofReal ((f.continuous.pow 2).integrable_of_hasCompactSupport
      (μ := coordinateMeasure η a b) (HasCompactSupport.of_compactSpace _)).2
  let := hfinite true
  let := hfinite false
  apply map_injective_of_flat_intervals q hq
  · apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro k
    let g : C(Time, ℝ) := ⟨fun x => k (q x) * f x,
      (k.continuous.comp q.continuous).mul f.continuous⟩
    have hg : ∀ s t : Time, FlatInterval η s t → g s = g t := by
      intro s t hst
      change k (q s) * f s = k (q t) * f t
      rw [(hqflat s t).mpr hst, hflat s t hst]
    have he := sub_eq_zero.mp (hpair a g hg)
    rw [integral_map q.continuous.measurable.aemeasurable k.continuous.aestronglyMeasurable,
      integral_map q.continuous.measurable.aemeasurable k.continuous.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hw (Eventually.of_forall fun x => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hw (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    have hwreal (x : Time) : (w x).toReal = f x ^ 2 := ENNReal.toReal_ofReal (sq_nonneg _)
    simp only [hwreal, smul_eq_mul]
    simpa only [g, ContinuousMap.coe_mk, pow_two, mul_assoc, mul_left_comm, mul_comm] using he
  · intro s t hst hqt
    have hpath := (hqflat s t).mp hqt
    have hincr := coordinate_increment η a s t hst
    have hpaths : η.path t = η.path s :=
      hpath t ⟨min_le_right _ _, le_max_right _ _⟩
    rw [hpaths, sub_self] at hincr
    have heq : coordinateMeasure η a true (Ioc s t) =
        coordinateMeasure η a false (Ioc s t) := by
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      exact (sub_eq_zero.mp hincr.symm)
    have heval (b : Bool) : ((coordinateMeasure η a b).withDensity w) (Ioc s t) =
        w s * coordinateMeasure η a b (Ioc s t) := by
      rw [withDensity_apply _ measurableSet_Ioc]
      calc
        _ = ∫⁻ x in Ioc s t, w s ∂coordinateMeasure η a b := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          have hqx : q s = q x := le_antisymm (hq hx.1.le)
            ((hq hx.2).trans_eq hqt.symm)
          dsimp [w]
          rw [hflat s x ((hqflat s x).mp hqx)]
        _ = _ := by simp
    rw [heval true, heval false, heq]

/-- A positive density can be cancelled on any measurable set where it does not vanish. -/
lemma restrict_eq_of_weighted_eq {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {w : X → ℝ≥0∞} (hw : Measurable w)
    (htop : ∀ x, w x ≠ ∞) (heq : μ.withDensity w = ν.withDensity w)
    {s : Set X} (hs : MeasurableSet s) (hpos : ∀ x ∈ s, w x ≠ 0) :
    μ.restrict s = ν.restrict s := by
  have he := congrArg (fun ρ : Measure X => (ρ.restrict s).withDensity (fun x => (w x)⁻¹)) heq
  rw [restrict_withDensity hs, restrict_withDensity hs] at he
  have hm (ρ : Measure X) : ((ρ.restrict s).withDensity w).withDensity
      (fun x => (w x)⁻¹) = ρ.restrict s := by
    apply withDensity_inv_same hw
    · filter_upwards [ae_restrict_mem hs] with x hx using hpos x hx
    · exact Eventually.of_forall htop
  rwa [hm μ, hm ν] at he

/-- Cancelling `f²` on a nonzero interval forces every path coordinate to be constant there. -/
lemma flat_on_nonzero {d : ℕ} (η : BVPath d) (f : C(Time, ℝ))
    (heq : ∀ a : Fin d,
      (coordinateMeasure η a true).withDensity (fun x => ENNReal.ofReal (f x ^ 2)) =
      (coordinateMeasure η a false).withDensity (fun x => ENNReal.ofReal (f x ^ 2)))
    (s t : Time) (hst : s ≤ t) (hf : ∀ u ∈ Icc s t, f u ≠ 0) :
    FlatInterval η s t := by
  intro u hu
  have hu' : (s : ℝ) ≤ u ∧ u ≤ (t : ℝ) := by
    simpa only [min_eq_left (show (s : ℝ) ≤ (t : ℝ) from hst),
      max_eq_right (show (s : ℝ) ≤ (t : ℝ) from hst), mem_Icc] using hu
  let v : Time := ⟨u, s.property.1.trans hu'.1, hu'.2.trans t.property.2⟩
  have hsv : s ≤ v := hu'.1
  have hvt : v ≤ t := hu'.2
  ext a
  have hm := restrict_eq_of_weighted_eq
    (f.continuous.pow 2).measurable.ennreal_ofReal
    (fun _ => ENNReal.ofReal_ne_top) (heq a) measurableSet_Ioc
    (s := Ioc s v) (fun x hx => by
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero (hf x ⟨hx.1.le, hx.2.trans hvt⟩))))
  have hmass := congrArg (fun ρ : Measure Time => ρ (Ioc s v)) hm
  simp only [Measure.restrict_apply measurableSet_Ioc, inter_self] at hmass
  apply sub_eq_zero.mp
  change η.path v a - η.path s a = 0
  rw [coordinate_increment η a s v hsv]
  exact sub_eq_zero.mpr (congrArg ENNReal.toReal hmass)

/-- A continuous function which is constant on every nonzero interval cannot
leave its zero value on a connected interval. -/
lemma zero_of_constant_nonzero_intervals (f : C(Time, ℝ))
    (hzero : f ⟨0, by norm_num⟩ = 0)
    (hconst : ∀ s t : Time, s ≤ t → (∀ u ∈ Icc s t, f u ≠ 0) → f s = f t) :
    ∀ x : Time, f x = 0 := by
  intro x
  by_contra hx
  have hc : IsClosed {y | f y = f x} := isClosed_eq f.continuous continuous_const
  have ho : IsOpen {y | f y = f x} := by
    apply Metric.isOpen_iff.mpr
    intro y hy
    have hny : f y ≠ 0 := by rwa [hy]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
      (isOpen_ne_fun f.continuous continuous_const) y hny
    refine ⟨ε, hε, ?_⟩
    intro z hz
    have hnonzero : ∀ u ∈ uIcc y z, f u ≠ 0 := by
      intro u hu
      apply hball
      change dist u y < ε
      apply lt_of_le_of_lt _ hz
      change dist (u : ℝ) (y : ℝ) ≤ dist (z : ℝ) (y : ℝ)
      simpa only [dist_comm (y : ℝ)] using
        (Real.dist_left_le_of_mem_uIcc (show (u : ℝ) ∈ uIcc (y : ℝ) (z : ℝ) from hu))
    have hyz : f y = f z := by
      rcases le_total y z with hyz | hzy
      · apply hconst y z hyz
        simpa only [uIcc_of_le hyz] using hnonzero
      · symm
        apply hconst z y hzy
        simpa only [uIcc_of_ge hzy] using hnonzero
    exact hyz.symm.trans hy
  have hall := (IsClopen.eq_univ ⟨hc, ho⟩ (show {y | f y = f x}.Nonempty from ⟨x, rfl⟩))
  have h0 : (⟨0, by norm_num⟩ : Time) ∈ {y | f y = f x} := by rw [hall]; trivial
  exact hx (h0.symm.trans hzero)

set_option linter.unusedVariables false in
theorem solution
    {d : ℕ} (η : BVPath d) (f : C(Time, ℝ))
    (hflat : ∀ s t : Time,
      (∀ u : ℝ, u ∈ Icc (min (s : ℝ) (t : ℝ)) (max (s : ℝ) (t : ℝ)) →
        η.path u = η.path (s : ℝ)) → f s = f t)
    (hzero : f ⟨0, by norm_num⟩ = 0) (hone : f ⟨1, by norm_num⟩ = 0)
    (hpair : ∀ (a : Fin d) (g : C(Time, ℝ)),
      (∀ s t : Time,
        (∀ u : ℝ, u ∈ Icc (min (s : ℝ) (t : ℝ)) (max (s : ℝ) (t : ℝ)) →
          η.path u = η.path (s : ℝ)) → g s = g t) →
      (∫ x, g x * f x ∂coordinateMeasure η a true) -
        (∫ x, g x * f x ∂coordinateMeasure η a false) = 0) :
    ∀ x : Time, f x = 0 := by
  have hw := weighted_measures_eq η f hflat hpair
  apply zero_of_constant_nonzero_intervals f hzero
  intro s t hst hf
  exact hflat s t (flat_on_nonzero η f hw s t hst hf)

end HamblyLyonsPoissonLength.Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_StieltjesWitness_TensorDetection_ScalarSeparation
