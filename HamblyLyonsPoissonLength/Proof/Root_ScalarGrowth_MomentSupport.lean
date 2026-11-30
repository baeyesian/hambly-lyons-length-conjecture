import Mathlib

/-! Moment bounds give a holomorphic Cauchy transform to the right of `r`.
Weak Poisson-kernel inversion then recovers the measure on that half-line. -/

open scoped BigOperators Topology
open Set MeasureTheory Filter

namespace HamblyLyonsPoissonLength.Root_ScalarGrowth_MomentSupport

private lemma series_bound (m : ℕ → ℝ) (r C s : ℝ)
    (hr : 0 ≤ r) (hC : 0 ≤ C) (hs : 0 < s)
    (hm : ∀ k, |m k| ≤ C * r ^ k)
    (k : ℕ) (z : ℂ) (hz : s ≤ ‖z‖) :
    ‖-(m k : ℂ) * z⁻¹ ^ (k + 1)‖ ≤ C * s⁻¹ * (r * s⁻¹) ^ k := by
  simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_inv]
  calc
    |m k| * ‖z‖⁻¹ ^ (k + 1) ≤ (C * r ^ k) * s⁻¹ ^ (k + 1) := by
      gcongr
      · exact hm k
    _ = C * s⁻¹ * (r * s⁻¹) ^ k := by rw [mul_pow, pow_succ]; ring

/-- The moment series converges locally uniformly on the right half-plane. -/
private lemma series_differentiable (m : ℕ → ℝ) (r C : ℝ)
    (hr : 0 < r) (hC : 0 ≤ C) (hm : ∀ k, |m k| ≤ C * r ^ k) :
    DifferentiableOn ℂ (fun z : ℂ => ∑' k, -(m k : ℂ) * z⁻¹ ^ (k + 1))
      {z | r < z.re} := by
  intro z hz
  obtain ⟨s, hrs, hsz⟩ := exists_between (show r < z.re from hz)
  have hs : 0 < s := hr.trans hrs
  have ho : IsOpen {w : ℂ | s < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hgeom : Summable (fun k : ℕ => C * s⁻¹ * (r * s⁻¹) ^ k) := by
    apply Summable.mul_left
    apply summable_geometric_of_lt_one (by positivity)
    rw [← div_eq_mul_inv, div_lt_one hs]
    exact hrs
  have hd : DifferentiableOn ℂ (fun w : ℂ => ∑' k, -(m k : ℂ) * w⁻¹ ^ (k + 1))
      {w | s < w.re} := by
    apply Complex.differentiableOn_tsum_of_summable_norm hgeom
    · intro k w hw
      have hw0 : w ≠ 0 := by intro h; simp [h] at hw; linarith
      exact (differentiableAt_const _).mul
        ((differentiableAt_id.inv hw0).pow _ ) |>.differentiableWithinAt
    · exact ho
    · intro k w hw
      exact series_bound m r C s hr.le hC hs hm k w
        ((le_of_lt hw).trans (Complex.re_le_norm w))
  exact (hd.differentiableAt (ho.mem_nhds hsz)).differentiableWithinAt

private lemma series_real (m : ℕ → ℝ) (x : ℝ) :
    (∑' k, -(m k : ℂ) * (x : ℂ)⁻¹ ^ (k + 1)).im = 0 := by
  have h : (∑' k, -(m k : ℂ) * (x : ℂ)⁻¹ ^ (k + 1)) =
      ((∑' k, -(m k) * x⁻¹ ^ (k + 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_inv]
  rw [h, Complex.ofReal_im]

/-- Outside the original compact support, integrate the geometric series term by term. -/
private lemma transform_series (μ : Measure ℝ) [IsFiniteMeasure μ]
    (B : ℝ) (hB : 0 ≤ B) (hμ : μ ((Icc (-B) B)ᶜ) = 0)
    (z : ℂ) (hz : B < ‖z‖) :
    HasSum (fun k : ℕ => -((∫ x : ℝ, x ^ k ∂μ) : ℂ) * z⁻¹ ^ (k + 1))
      (resolventTransform μ z) := by
  have hz0 : 0 < ‖z‖ := hB.trans_lt hz
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz0
  have hae : ∀ᵐ x ∂μ, x ∈ Icc (-B) B := by
    rwa [ae_iff]
  have hgeom : Summable (fun k : ℕ => ‖z‖⁻¹ * (B * ‖z‖⁻¹) ^ k) := by
    apply Summable.mul_left
    apply summable_geometric_of_lt_one (by positivity)
    rw [← div_eq_mul_inv, div_lt_one hz0]
    exact hz
  have hint := hasSum_integral_of_dominated_convergence
    (μ := μ) (F := fun (k : ℕ) (x : ℝ) => -(x : ℂ) ^ k * z⁻¹ ^ (k + 1))
    (f := fun x : ℝ => ((x : ℂ) - z)⁻¹)
    (fun k _ => ‖z‖⁻¹ * (B * ‖z‖⁻¹) ^ k)
    (fun k => by fun_prop)
    (fun k => ?_) (Eventually.of_forall (fun _ => hgeom)) (integrable_const _)
    ?_
  · convert! hint using 1
    · ext k
      rw [integral_mul_const, integral_neg]
    · simp [resolventTransform, resolvent, Ring.inverse_eq_inv]
  · filter_upwards [hae] with x hx
    have hxB : |x| ≤ B := abs_le.mpr hx
    simp only [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_inv]
    calc
      |x| ^ k * ‖z‖⁻¹ ^ (k + 1) ≤ B ^ k * ‖z‖⁻¹ ^ (k + 1) := by gcongr
      _ = ‖z‖⁻¹ * (B * ‖z‖⁻¹) ^ k := by rw [mul_pow, pow_succ]; ring
  · filter_upwards [hae] with x hx
    have hxz : ‖(x : ℂ) * z⁻¹‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv, ← div_eq_mul_inv,
        div_lt_one hz0]
      exact (abs_le.mpr hx).trans_lt hz
    have hs := (hasSum_geometric_of_norm_lt_one hxz).mul_left (-z⁻¹)
    convert! hs using 1
    · ext k
      rw [mul_pow, pow_succ]
      ring
    · field_simp
      rw [show z - (x : ℂ) = -((x : ℂ) - z) by ring]
      simp only [one_div, inv_neg, neg_neg]


private lemma transform_analytic (μ : Measure ℝ) [IsFiniteMeasure μ] :
    AnalyticOnNhd ℂ (resolventTransform μ) {z : ℂ | 0 < z.im} := by
  apply (Complex.analyticOnNhd_iff_differentiableOn
    (isOpen_lt continuous_const Complex.continuous_im)).mpr
  intro z hz
  apply (hasDerivAt_resolventTransform z ?_).differentiableAt.differentiableWithinAt
  rintro ⟨x, _, hx⟩
  have heq := congrArg Complex.im hx
  change 0 = z.im at heq
  exact (ne_of_gt hz) heq.symm

/-- Continue the moment series from infinity using the identity theorem. -/
private lemma moment_extension (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (B r C : ℝ) (hB : 0 ≤ B) (hr : 0 < r) (hC : 0 ≤ C)
    (hμ : μ ((Icc (-B) B)ᶜ) = 0) (hν : ν ((Icc (-B) B)ᶜ) = 0)
    (hmom : ∀ k : ℕ,
      |(∫ x : ℝ, x ^ k ∂μ) - (∫ x : ℝ, x ^ k ∂ν)| ≤ C * r ^ k) :
    ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F {z | r < z.re} ∧
      (∀ x : ℝ, (F x).im = 0) ∧
      (∀ z : ℂ, r < z.re → 0 < z.im →
        F z = resolventTransform μ z - resolventTransform ν z) := by
  let m : ℕ → ℝ := fun k => (∫ x : ℝ, x ^ k ∂μ) - (∫ x : ℝ, x ^ k ∂ν)
  let F : ℂ → ℂ := fun z => ∑' k, -(m k : ℂ) * z⁻¹ ^ (k + 1)
  have hd := series_differentiable m r C hr hC hmom
  refine ⟨F, hd, series_real m, ?_⟩
  have heq : ∀ z : ℂ, B < ‖z‖ → F z = resolventTransform μ z - resolventTransform ν z := by
    intro z hz
    have h := (transform_series μ B hB hμ z hz).sub (transform_series ν B hB hν z hz)
    rw [← h.tsum_eq]
    apply tsum_congr
    intro k
    simp only [m, Complex.ofReal_sub, ← Complex.ofReal_pow, integral_complex_ofReal]
    ring
  let U : Set ℂ := {z | r < z.re} ∩ {z | 0 < z.im}
  have hc : IsPreconnected U :=
    (((convex_Ioi r).linear_preimage Complex.reLm).inter
      ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm)).isPreconnected
  have haF : AnalyticOnNhd ℂ F U :=
    (Complex.analyticOnNhd_iff_differentiableOn
      (isOpen_lt continuous_const Complex.continuous_re)).mpr hd |>.mono inter_subset_left
  have haG : AnalyticOnNhd ℂ
      (fun z => resolventTransform μ z - resolventTransform ν z) U :=
    ((transform_analytic μ).sub (transform_analytic ν)).mono inter_subset_right
  let z₀ : ℂ := (max B r + 1 : ℝ) + Complex.I
  have hzre : z₀.re = max B r + 1 := by simp [z₀]
  have hzim : z₀.im = 1 := by simp [z₀]
  have hzU : z₀ ∈ U := by
    constructor
    · change r < z₀.re
      rw [hzre]
      linarith [le_max_right B r]
    · change 0 < z₀.im
      rw [hzim]
      norm_num
  have hzB : B < ‖z₀‖ := by
    have := Complex.re_le_norm z₀
    rw [hzre] at this
    linarith [le_max_left B r]
  have hn : ∀ᶠ z in 𝓝 z₀, B < ‖z‖ :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hzB
  have hid := haF.eqOn_of_preconnected_of_eventuallyEq haG hc hzU (hn.mono heq)
  intro z hzr hzi
  exact hid ⟨hzr, hzi⟩

private lemma kernel_nonneg (y t x : ℝ) (hy : 0 < y) :
    0 ≤ y / ((t - x) ^ 2 + y ^ 2) := by positivity

private lemma kernel_bound (y t x : ℝ) (hy : 0 < y) :
    y / ((t - x) ^ 2 + y ^ 2) ≤ y⁻¹ := by
  rw [← one_div, div_le_div_iff₀ (by positivity) hy]
  nlinarith [sq_nonneg (t - x)]

private lemma transform_im (μ : Measure ℝ) [IsFiniteMeasure μ] (x y : ℝ) (hy : 0 < y) :
    (resolventTransform μ ((x : ℂ) + y * Complex.I)).im =
      ∫ t : ℝ, y / ((t - x) ^ 2 + y ^ 2) ∂μ := by
  have hnot : (x : ℂ) + y * Complex.I ∉ algebraMap ℝ ℂ '' μ.support := by
    rintro ⟨t, _, heq⟩
    have h := congrArg Complex.im heq
    simp at h
    linarith
  have hi := integrable_resolvent (μ := μ) hnot
  change RCLike.im (∫ t : ℝ, resolvent ((x : ℂ) + y * Complex.I) t ∂μ) = _
  rw [← integral_im hi]
  congr 1
  ext t
  simp [resolvent, Ring.inverse_eq_inv, Complex.normSq_apply, pow_two]

private lemma kernel_scale (f : ℝ → ℝ) (y t : ℝ) (hy : 0 < y) :
    (∫ x : ℝ, f x * (y / ((t - x) ^ 2 + y ^ 2))) =
      ∫ u : ℝ, f (t + y * u) * (1 + u ^ 2)⁻¹ := by
  let g : ℝ → ℝ := fun x => f x * (y / ((t - x) ^ 2 + y ^ 2))
  have heq : ∀ u : ℝ, y * g (t + y * u) = f (t + y * u) * (1 + u ^ 2)⁻¹ := by
    intro u
    dsimp [g]
    have hu : 1 + u ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  calc
    (∫ x, g x) = y * (∫ u, g (t + y * u)) := by
      rw [Measure.integral_comp_mul_left (fun u => g (t + u)) y,
        integral_add_left_eq_self, smul_eq_mul, abs_of_pos (inv_pos.mpr hy)]
      field_simp
    _ = ∫ u, y * g (t + y * u) := (integral_const_mul _ _).symm
    _ = _ := integral_congr_ae (Eventually.of_forall heq)

private lemma inversion_rewrite (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (y : ℝ) (hy : 0 < y) :
    (∫ x : ℝ, f x * (resolventTransform μ ((x : ℂ) + y * Complex.I)).im) =
      ∫ t : ℝ, (∫ u : ℝ, f (t + y * u) * (1 + u ^ 2)⁻¹) ∂μ := by
  have hdom : Integrable (fun p : ℝ × ℝ => (‖f p.1‖ * y⁻¹) * (1 : ℝ))
      (volume.prod μ) :=
    ((hf.integrable_of_hasCompactSupport hfc).norm.mul_const _).mul_prod (integrable_const 1)
  have hker : Continuous (fun p : ℝ × ℝ => f p.1 * (y / ((p.2 - p.1)^2 + y^2))) := by
    apply hf.comp continuous_fst |>.mul
    exact continuous_const.div (by fun_prop) (fun p => by positivity)
  have hint : Integrable (fun p : ℝ × ℝ => f p.1 * (y / ((p.2 - p.1)^2 + y^2)))
      (volume.prod μ) := by
    apply hdom.mono' hker.aestronglyMeasurable
    filter_upwards with p
    rw [norm_mul, Real.norm_of_nonneg (kernel_nonneg y p.2 p.1 hy), mul_one]
    exact mul_le_mul_of_nonneg_left (kernel_bound y p.2 p.1 hy) (norm_nonneg _)
  simp_rw [transform_im μ _ y hy, ← integral_const_mul]
  rw [integral_integral_swap hint]
  apply integral_congr_ae
  filter_upwards with t
  exact kernel_scale f y t hy

/-- Fubini and rescaling turn the Poisson kernel into a fixed integrable kernel,
so dominated convergence recovers every continuous compactly supported test function. -/
private lemma weak_inversion (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    Tendsto (fun y : ℝ => ∫ x : ℝ,
      f x * (resolventTransform μ ((x : ℂ) + y * Complex.I)).im)
      (𝓝[>] 0) (𝓝 (Real.pi * ∫ t : ℝ, f t ∂μ)) := by
  obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
  have hbound : Integrable (fun p : ℝ × ℝ => M * (1 + p.2 ^ 2)⁻¹) (μ.prod volume) :=
    (integrable_const M).mul_prod integrable_inv_one_add_sq
  have hdom := tendsto_integral_filter_of_dominated_convergence
    (μ := μ.prod volume) (l := 𝓝[>] (0 : ℝ))
    (F := fun y (p : ℝ × ℝ) => f (p.1 + y * p.2) * (1 + p.2 ^ 2)⁻¹)
    (f := fun p : ℝ × ℝ => f p.1 * (1 + p.2 ^ 2)⁻¹)
    (fun p => M * (1 + p.2 ^ 2)⁻¹)
    (Eventually.of_forall (fun y => by fun_prop))
    (Eventually.of_forall (fun y => Eventually.of_forall (fun p => by
      rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (1 + p.2 ^ 2)⁻¹)]
      exact mul_le_mul_of_nonneg_right (hM _) (by positivity)))) hbound
    (Eventually.of_forall (fun p => by
      have hlim : Tendsto (fun y : ℝ => f (p.1 + y * p.2)) (𝓝[>] 0) (𝓝 (f p.1)) := by
        have hc : ContinuousAt (fun y : ℝ => f (p.1 + y * p.2)) 0 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      exact hlim.mul_const _))
  have hi (y : ℝ) : Integrable
      (fun p : ℝ × ℝ => f (p.1 + y * p.2) * (1 + p.2 ^ 2)⁻¹) (μ.prod volume) := by
    apply hbound.mono' (by fun_prop)
    filter_upwards with p
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (1 + p.2 ^ 2)⁻¹)]
    exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
  have htarget : (∫ p : ℝ × ℝ, f p.1 * (1 + p.2 ^ 2)⁻¹ ∂μ.prod volume) =
      Real.pi * ∫ t, f t ∂μ := by
    rw [integral_prod_mul f (fun u : ℝ => (1 + u ^ 2)⁻¹),
      integral_univ_inv_one_add_sq, mul_comm]
  rw [htarget] at hdom
  apply hdom.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [inversion_rewrite μ f hf hfc y hy, integral_prod _ (hi y)]


private lemma transform_test_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (g : ℝ → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g)
    (y : ℝ) (hy : 0 < y) :
    Integrable (fun x : ℝ => g x *
      (resolventTransform μ ((x : ℂ) + y * Complex.I)).im) := by
  have hc : Continuous (fun x : ℝ => resolventTransform μ ((x : ℂ) + y * Complex.I)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply ((transform_analytic μ) _ (by simpa)).continuousAt.comp
    fun_prop
  exact (hg.mul (Complex.continuous_im.comp hc)).integrable_of_hasCompactSupport hgc.mul_right

/-- Real boundary values force vanishing against tests supported strictly above `r`. -/
private lemma vanish_separated (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (r : ℝ) (F : ℂ → ℂ) (hF : ContinuousOn F {z | r < z.re})
    (hreal : ∀ x : ℝ, (F x).im = 0)
    (heq : ∀ z : ℂ, r < z.re → 0 < z.im →
      F z = resolventTransform μ z - resolventTransform ν z)
    (g : ℝ → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ Ioi r) :
    (∫ x, g x ∂μ) = (∫ x, g x ∂ν) := by
  have hopen : IsOpen {z : ℂ | r < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hat (x : ℝ) (hx : x ∈ tsupport g) (y : ℝ) :
      ContinuousAt F ((x : ℂ) + y * Complex.I) := by
    apply hF.continuousAt (hopen.mem_nhds ?_)
    simpa using hgs hx
  have hprod (y : ℝ) : Continuous (fun x : ℝ => g x * (F ((x : ℂ) + y * Complex.I)).im) := by
    apply continuous_of_tsupport
    intro x hx
    have hxg : x ∈ tsupport g := tsupport_mul_subset_left hx
    exact hg.continuousAt.mul (Complex.continuous_im.continuousAt.comp
      ((hat x hxg y).comp (f := fun t : ℝ => (t : ℂ) + y * Complex.I) (by fun_prop)))
  let K : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I) ''
    (tsupport g ×ˢ Icc (0 : ℝ) 1)
  have hK : IsCompact K := (hgc.prod isCompact_Icc).image (by fun_prop)
  have hKF : K ⊆ {z : ℂ | r < z.re} := by
    rintro z ⟨⟨x,y⟩, ⟨hx, hy⟩, rfl⟩
    simpa using hgs hx
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hF.mono hKF)
  have hlim : Tendsto (fun y : ℝ => ∫ x : ℝ, g x * (F ((x : ℂ) + y * Complex.I)).im)
      (𝓝[>] 0) (𝓝 0) := by
    have hd := tendsto_integral_filter_of_dominated_convergence
      (μ := (volume : Measure ℝ)) (l := 𝓝[>] (0 : ℝ))
      (F := fun y x : ℝ => g x * (F ((x : ℂ) + y * Complex.I)).im)
      (f := fun _ : ℝ => (0 : ℝ)) (fun x => ‖g x‖ * M)
      (Eventually.of_forall (fun y => (hprod y).aestronglyMeasurable)) ?_
      ((hg.integrable_of_hasCompactSupport hgc).norm.mul_const M) ?_
    · simpa using hd
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with y hy
      filter_upwards with x
      by_cases hx : x ∈ tsupport g
      · rw [norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact (Complex.abs_im_le_norm _).trans
          (hM _ ⟨(x,y), ⟨hx, hy.1.le, hy.2.le⟩, rfl⟩)
      · simp [image_eq_zero_of_notMem_tsupport hx]
    · filter_upwards with x
      by_cases hx : x ∈ tsupport g
      · have hc : ContinuousAt (fun y : ℝ => g x * (F ((x : ℂ) + y * Complex.I)).im) 0 :=
          continuousAt_const.mul (Complex.continuous_im.continuousAt.comp
            ((hat x hx 0).comp (f := fun y : ℝ => (x : ℂ) + y * Complex.I) (by fun_prop)))
        simpa [hreal] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · simp [image_eq_zero_of_notMem_tsupport hx]
  have hid : ∀ᶠ y : ℝ in 𝓝[>] 0,
      (∫ x : ℝ, g x * (F ((x : ℂ) + y * Complex.I)).im) =
      (∫ x : ℝ, g x * (resolventTransform μ ((x : ℂ) + y * Complex.I)).im) -
      (∫ x : ℝ, g x * (resolventTransform ν ((x : ℂ) + y * Complex.I)).im) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [← integral_sub (transform_test_integrable μ g hg hgc y hy)
      (transform_test_integrable ν g hg hgc y hy)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport g
    · rw [heq _ (by simpa using hgs hx) (by simpa using hy), Complex.sub_im, mul_sub]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hi := (weak_inversion μ g hg hgc).sub (weak_inversion ν g hg hgc)
  have hz := tendsto_nhds_unique hi (hlim.congr' hid)
  have hpi := Real.pi_pos
  nlinarith

theorem solution
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (B r C : ℝ) (hB : 0 ≤ B) (hr : 0 < r) (hC : 0 ≤ C)
    (hμ : μ ((Icc (-B) B)ᶜ) = 0)
    (hν : ν ((Icc (-B) B)ᶜ) = 0)
    (hmom : ∀ k : ℕ,
      |(∫ x : ℝ, x ^ k ∂μ) - (∫ x : ℝ, x ^ k ∂ν)| ≤ C * r ^ k)
    (f : ℝ → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfzero : ∀ x ≤ r, f x = 0) :
    (∫ x : ℝ, f x ∂μ) = (∫ x : ℝ, f x ∂ν) := by
  obtain ⟨F, hF, hreal, heq⟩ := moment_extension μ ν B r C hB hr hC hμ hν hmom
  -- Shift the test function to separate its support from `r`, then let the shift vanish.
  have hshift (ε : ℝ) (hε : 0 < ε) :
      (∫ x : ℝ, f (x - ε) ∂μ) = (∫ x : ℝ, f (x - ε) ∂ν) := by
    apply vanish_separated μ ν r F hF.continuousOn hreal heq
      (fun x => f (x - ε)) (by fun_prop) (hfc.comp_homeomorph (Homeomorph.subRight ε))
    have hs : tsupport (fun x => f (x - ε)) ⊆ Ici (r + ε) := by
      apply closure_minimal ?_ isClosed_Ici
      intro x hx
      change r + ε ≤ x
      by_contra hn
      exact hx (hfzero (x - ε) (by linarith))
    intro x hx
    have := hs hx
    change r + ε ≤ x at this
    change r < x
    linarith
  obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf
  have hlim (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      Tendsto (fun ε : ℝ => ∫ x : ℝ, f (x - ε) ∂ρ) (𝓝[>] 0)
        (𝓝 (∫ x : ℝ, f x ∂ρ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    · exact Eventually.of_forall (fun ε => by fun_prop)
    · exact Eventually.of_forall (fun ε => Eventually.of_forall (fun x => hM (x - ε)))
    · exact integrable_const M
    · filter_upwards with x
      have hc : ContinuousAt (fun ε : ℝ => f (x - ε)) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  apply tendsto_nhds_unique (hlim μ)
  apply (hlim ν).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (hshift ε hε).symm
end HamblyLyonsPoissonLength.Root_ScalarGrowth_MomentSupport
