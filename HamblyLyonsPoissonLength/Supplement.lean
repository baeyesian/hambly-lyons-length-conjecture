import HamblyLyonsPoissonLength.Main
import HamblyLyonsPoissonLength.Proof.Root_SignatureSumTendsto
import HamblyLyonsPoissonLength.Proof.Root

/-!
# Supplementary statements

* `signature_eq_iterated_stieltjes`: the Riemann-sum signature is the iterated
  Stieltjes integral over the ordered simplex, for every decomposition of the coordinate
  Stieltjes measures into finite measures; `stieltjes_decomposition_exists` says one exists.
* `segment_isReducedRepresentative`: a straight segment is a shortest representative of its
  own signature class, of length `‖Δ‖`, so the hypothesis of the main theorems is satisfiable.
* `root_length_of_length_zero`: if the shortest representative has length zero,
  `b_k^(1/k) → 0`.
-/

noncomputable section

open scoped BigOperators Topology
open Filter Set MeasureTheory

namespace HamblyLyonsPoissonLength.SimplexLimit

open HamblyLyons HamblyLyonsPoissonLength.Root_SignatureSumTendsto

/-! The cell and ordered-box lemmas below repeat the private ones of
`Proof/Root_SignatureSumTendsto.lean`, where the limit is only shown to exist. -/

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

/-- The limit in `positive_measure_convergence`, named: the product measure of the ordered
simplex `{0 < t₀ < ⋯ < t_(k-1) ≤ 1}`. -/
lemma positive_measure_tendsto (k : ℕ) (μ : Fin k → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] :
    Tendsto (fun n => ∑ j : Fin k → Fin (n + 1),
      if StrictMono j then ∏ i, (μ i).real
        (Ioc ((j i : ℕ) / (n + 1 : ℝ)) (((j i : ℕ) + 1 : ℝ) / (n + 1 : ℝ))) else 0)
      atTop (𝓝 ((Measure.pi μ).real {t | (∀ i, t i ∈ Ioc (0 : ℝ) 1) ∧ StrictMono t})) := by
  classical
  let ν := Measure.pi μ
  let A : Set (Fin k → ℝ) := {t | (∀ i, t i ∈ Ioc (0 : ℝ) 1) ∧ StrictMono t}
  have hlim := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop ν
    (fun n => MeasurableSet.iUnion (orderedBox_measurable n)) eventually_mem_orderedBox
  have hr := (ENNReal.tendsto_toReal (measure_ne_top ν A)).comp hlim
  convert hr using 1 <;> try rfl
  ext n
  change _ = ν.real (⋃ j : Fin k → Fin (n + 1), orderedBox n j)
  rw [measureReal_iUnion_fintype (orderedBox_disjoint n) (orderedBox_measurable n)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : StrictMono j
  · simp [orderedBox, hj, ν, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, cell]
  · simp [orderedBox, hj]

/-- For any decomposition `dγ_c = μ_c - ν_c` of the coordinate Stieltjes measures on `(0,1]`
into finite measures, the ordered sums converge to the expansion of the product signed
measure `dγ_(w 0) ⊗ ⋯ ⊗ dγ_(w (k-1))` of the ordered simplex. -/
lemma tendsto_simplex {d : ℕ} (γ : BVPath d) (k : ℕ) (w : Fin k → Fin d)
    (μ ν : Fin d → Measure ℝ) [∀ c, IsFiniteMeasure (μ c)] [∀ c, IsFiniteMeasure (ν c)]
    (hcoord : ∀ c, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
      γ.path b c - γ.path a c = (μ c).real (Ioc a b) - (ν c).real (Ioc a b)) :
    Tendsto (fun n => signatureSum γ k n w) atTop
      (𝓝 (∑ ε : Fin k → Bool, (∏ i, if ε i then (1 : ℝ) else -1) *
        (Measure.pi fun i => if ε i then μ (w i) else ν (w i)).real
          {t | (∀ i, t i ∈ Ioc (0 : ℝ) 1) ∧ StrictMono t})) := by
  classical
  let M (ε : Fin k → Bool) (i : Fin k) : Measure ℝ := if ε i then μ (w i) else ν (w i)
  have : ∀ (ε : Fin k → Bool) (i : Fin k), IsFiniteMeasure (M ε i) := by
    intro ε i
    dsimp [M]
    split <;> infer_instance
  have heq (n : ℕ) : signatureSum γ k n w =
      ∑ ε : Fin k → Bool, (∏ i, if ε i then (1 : ℝ) else -1) *
        ∑ j : Fin k → Fin (n + 1), if StrictMono j then
          ∏ i, (M ε i).real (Ioc ((j i : ℕ) / (n + 1 : ℝ))
            (((j i : ℕ) + 1 : ℝ) / (n + 1 : ℝ))) else 0 := by
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hcoord' (i : Fin k) (j : Fin (n + 1)) :
        γ.path (((j : ℕ) + 1 : ℝ) / (n + 1 : ℝ)) (w i) -
          γ.path ((j : ℕ) / (n + 1 : ℝ)) (w i) =
        (μ (w i)).real (cell n j) - (ν (w i)).real (cell n j) := by
      apply hcoord (w i)
      · exact ⟨div_nonneg (Nat.cast_nonneg _) hn.le,
          (div_le_one hn).mpr (by exact_mod_cast j.isLt.le)⟩
      · exact ⟨div_nonneg (by positivity) hn.le,
          (div_le_one hn).mpr (by exact_mod_cast (Nat.succ_le_iff.mpr j.isLt))⟩
      · exact div_le_div_of_nonneg_right (by linarith) hn.le
    unfold signatureSum
    simp_rw [hcoord']
    rw [ordered_sum_sub k (n + 1) (fun i j => (μ (w i)).real (cell n j))
      (fun i j => (ν (w i)).real (cell n j))]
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
  simp_rw [heq]
  exact tendsto_finsetSum _ (fun ε _ =>
    tendsto_const_nhds.mul (positive_measure_tendsto k (M ε)))


end HamblyLyonsPoissonLength.SimplexLimit

namespace HamblyLyons

/-- Every coordinate of a continuous BV path has its Stieltjes measure on `(0,1]` written as a
difference of two finite measures (the Jordan decomposition). -/
theorem stieltjes_decomposition_exists {d : ℕ} (γ : BVPath d) (c : Fin d) :
    ∃ μ ν : Measure ℝ, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
        γ.path b c - γ.path a c = μ.real (Ioc a b) - ν.real (Ioc a b) :=
  HamblyLyonsPoissonLength.Root_SignatureSumTendsto.coordinate_measures γ c

/-- The signature coordinate `signature γ k w` equals the iterated Stieltjes integral
`∫_{0 < t₀ < ⋯ < t_(k-1) ≤ 1} dγ_(w 0)(t₀) ⋯ dγ_(w (k-1))(t_(k-1))`, i.e. the measure of the
ordered simplex under the product of the signed coordinate measures `μ_c - ν_c`, expanded
multilinearly into products of positive measures. -/
theorem signature_eq_iterated_stieltjes {d k : ℕ} (γ : BVPath d) (w : Fin k → Fin d)
    (μ ν : Fin d → Measure ℝ) [∀ c, IsFiniteMeasure (μ c)] [∀ c, IsFiniteMeasure (ν c)]
    (hcoord : ∀ c, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
      γ.path b c - γ.path a c = (μ c).real (Ioc a b) - (ν c).real (Ioc a b)) :
    signature γ k w = ∑ ε : Fin k → Bool, (∏ i, if ε i then (1 : ℝ) else -1) *
      (Measure.pi fun i => if ε i then μ (w i) else ν (w i)).real
        {t | (∀ i, t i ∈ Ioc (0 : ℝ) 1) ∧ StrictMono t} :=
  tendsto_nhds_unique (HamblyLyonsPoissonLength.Root_SignatureSumTendsto γ k w)
    (HamblyLyonsPoissonLength.SimplexLimit.tendsto_simplex γ k w μ ν hcoord)

/-- The level-one signature is the increment. -/
theorem signature_one {d : ℕ} (γ : BVPath d) (w : Fin 1 → Fin d) :
    signature γ 1 w = γ.path 1 (w 0) - γ.path 0 (w 0) := by
  have hsum (n : ℕ) : signatureSum γ 1 n w = γ.path 1 (w 0) - γ.path 0 (w 0) := by
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    unfold signatureSum
    rw [← (Equiv.funUnique (Fin 1) (Fin (n + 1))).symm.sum_comp]
    simp only [Equiv.funUnique_symm_apply, Fin.default_eq_zero, Fin.isValue,
      Finset.univ_unique, Finset.prod_singleton]
    have hsm (j : Fin (n + 1)) : StrictMono (uniqueElim j : Fin 1 → Fin (n + 1)) :=
      fun a b hab => absurd hab (by simp [Subsingleton.elim a b])
    simp only [hsm, if_true, uniqueElim_const]
    rw [Fin.sum_univ_eq_sum_range
      (fun j => γ.path (((j : ℝ) + 1) / (n + 1 : ℝ)) (w 0) - γ.path ((j : ℝ) / (n + 1 : ℝ)) (w 0))]
    have := Finset.sum_range_sub (fun j : ℕ => γ.path ((j : ℝ) / (n + 1 : ℝ)) (w 0)) (n + 1)
    simp only [Nat.cast_add, Nat.cast_one] at this
    rw [this]
    simp [hn]
  have hlim := HamblyLyonsPoissonLength.Root_SignatureSumTendsto γ 1 w
  simp only [hsum] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Every path with the same signature as `γ` is at least as long as the increment of `γ`. -/
theorem norm_increment_le_length {d : ℕ} {γ ζ : BVPath d} (h : SameSignature γ ζ) :
    ‖γ.path 1 - γ.path 0‖ ≤ length ζ := by
  have hinc : γ.path 1 - γ.path 0 = ζ.path 1 - ζ.path 0 := by
    ext c
    have := congrFun (h 1) (fun _ => c)
    simpa [signature_one] using this
  rw [hinc, ← dist_eq_norm, dist_edist, length]
  exact ENNReal.toReal_mono ζ.bv (eVariationOn.edist_le _ (by norm_num) (by norm_num))

/-- The straight segment `t ↦ x + t • Δ`. -/
def segment {d : ℕ} (x Δ : Space d) : BVPath d where
  path t := x + t • Δ
  continuous := (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  bv := by
    have hL : LipschitzWith ‖Δ‖₊ (fun t : ℝ => x + t • Δ) :=
      LipschitzWith.of_dist_le_mul fun a b => by
        rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
          ← Real.dist_eq, mul_comm, coe_nnnorm]
    exact hL.comp_boundedVariationOn (g := id) (BoundedVariationOn.id_Icc 0 1)

theorem length_segment {d : ℕ} (x Δ : Space d) : length (segment x Δ) = ‖Δ‖ := by
  apply le_antisymm
  · have hL : LipschitzWith ‖Δ‖₊ (fun t : ℝ => x + t • Δ) :=
      LipschitzWith.of_dist_le_mul fun a b => by
        rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
          ← Real.dist_eq, mul_comm, coe_nnnorm]
    have h := hL.lipschitzOnWith.comp_eVariationOn_le (g := id) (s := Icc (0 : ℝ) 1)
      (mapsTo_univ _ _)
    rw [eVariationOn_id_Icc] at h
    have h' : (eVariationOn (segment x Δ).path (Icc 0 1)).toReal ≤
        ((‖Δ‖₊ : ENNReal) * ENNReal.ofReal (1 - 0)).toReal :=
      ENNReal.toReal_mono (by finiteness) h
    simpa [length] using h'
  · have := norm_increment_le_length (γ := segment x Δ) (ζ := segment x Δ) (fun _ => rfl)
    simpa [segment] using this

/-- A straight segment is a shortest representative of its own signature class: the
hypothesis `IsReducedRepresentative` of the main theorems is satisfiable. -/
theorem segment_isReducedRepresentative {d : ℕ} (x Δ : Space d) :
    IsReducedRepresentative (segment x Δ) (segment x Δ) := by
  refine ⟨fun _ => rfl, fun ζ hζ => ?_⟩
  rw [length_segment]
  simpa [segment] using norm_increment_le_length hζ

/-- If a shortest representative has length zero, then `b_k^(1/k) → 0`. -/
theorem root_length_of_length_zero {d : ℕ} (γ η : BVPath d)
    (hη : IsReducedRepresentative γ η) (hL : length η = 0) :
    Tendsto (fun k : ℕ => Real.rpow (b γ k) (1 / (k : ℝ))) atTop (𝓝 0) := by
  have hb : ∀ k, 1 ≤ k → b γ k = 0 := by
    intro k hk
    rw [b_eq_of_sameSignature hη.1]
    apply le_antisymm _ (b_nonneg η k)
    have := HamblyLyonsPoissonLength.Root_BLeLengthPow η k
    rwa [hL, zero_pow (by omega)] at this
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [hb k hk]
  exact (Real.zero_rpow (by positivity)).symm

end HamblyLyons

#print axioms HamblyLyons.signature_eq_iterated_stieltjes
#print axioms HamblyLyons.stieltjes_decomposition_exists
#print axioms HamblyLyons.segment_isReducedRepresentative
#print axioms HamblyLyons.length_segment
#print axioms HamblyLyons.norm_increment_le_length
#print axioms HamblyLyons.root_length_of_length_zero
