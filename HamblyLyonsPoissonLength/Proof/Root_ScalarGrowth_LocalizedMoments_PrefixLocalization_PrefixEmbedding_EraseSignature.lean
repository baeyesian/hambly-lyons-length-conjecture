import Mathlib
import HamblyLyonsPoissonLength.Defs
import HamblyLyonsPoissonLength.Localization
import HamblyLyonsPoissonLength.Thm.Root_SignatureSumTendsto

noncomputable section
open scoped BigOperators Topology
open Filter Set HamblyLyons HamblyLyons.Localization

namespace HamblyLyons.Localization.Erasure

/-- Signature coordinate on an interval, using its affine parametrization. -/
def intervalCoordinate {d k : ℕ} (γ : BVPath d) (a b : Time)
    (w : Fin k → Fin d) : ℝ :=
  limUnder atTop fun n : ℕ => ∑ j : Fin k → Fin (n + 1),
    if StrictMono j then ∏ i : Fin k,
      (γ.path ((a : ℝ) + ((b : ℝ) - a) * (((j i : ℕ) + 1 : ℝ) / (n + 1 : ℝ))) (w i) -
        γ.path ((a : ℝ) + ((b : ℝ) - a) * ((j i : ℕ) / (n + 1 : ℝ))) (w i))
    else 0

abbrev wordTake {α : Type*} {k : ℕ} (w : Fin k → α) (j : Fin (k + 1)) : Fin j → α :=
  fun i => w ⟨i, by omega⟩

abbrev wordDrop {α : Type*} {k : ℕ} (w : Fin k → α) (j : Fin (k + 1)) : Fin (k - j) → α :=
  fun i => w ⟨j + i, by omega⟩

lemma interval_prefix {d k : ℕ} (γ : BVPath d) (t : Time) (w : Fin k → Fin d) :
    intervalCoordinate γ ⟨0, by norm_num⟩ t w = prefixCoordinate γ t ⟨k, w⟩ := by
  simp only [intervalCoordinate, prefixCoordinate, sub_zero, zero_add]

lemma interval_full {d k : ℕ} (γ : BVPath d) (w : Fin k → Fin d) :
    intervalCoordinate γ ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ w = signature γ k w := by
  simp only [intervalCoordinate, signature, signatureSum, sub_zero, one_mul, zero_add]

lemma interval_empty {d : ℕ} (γ : BVPath d) (a b : Time) (w : Fin 0 → Fin d) :
    intervalCoordinate γ a b w = 1 := by
  have hm (n : ℕ) (j : Fin 0 → Fin (n + 1)) : StrictMono j := by
    intro i
    exact Fin.elim0 i
  simp only [intervalCoordinate, hm, if_true, Fin.prod_univ_zero, Fintype.sum_unique]
  exact tendsto_const_nhds.limUnder_eq

lemma affine_mem {a b : Time} (hab : a ≤ b) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (a : ℝ) + ((b : ℝ) - a) * x ∈ Icc (a : ℝ) b := by
  have hab' : (a : ℝ) ≤ b := hab
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hab') hx.1]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hab') (sub_nonneg.mpr hx.2)]

lemma grid_mem (n : ℕ) (j : Fin (n + 1)) :
    ((j : ℕ) / (n + 1 : ℝ)) ∈ Icc (0 : ℝ) 1 ∧
      (((j : ℕ) + 1 : ℝ) / (n + 1 : ℝ)) ∈ Icc (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  constructor
  · exact ⟨by positivity, (div_le_one hn).mpr (by exact_mod_cast j.isLt.le)⟩
  · exact ⟨by positivity, (div_le_one hn).mpr (by exact_mod_cast j.isLt)⟩

lemma interval_congr {d k : ℕ} (γ ζ : BVPath d) (a b : Time) (hab : a ≤ b)
    (h : ∀ u ∈ Icc (a : ℝ) b, γ.path u = ζ.path u) (w : Fin k → Fin d) :
    intervalCoordinate γ a b w = intervalCoordinate ζ a b w := by
  unfold intervalCoordinate
  congr 1
  funext n
  apply Finset.sum_congr rfl
  intro j _
  split_ifs
  · apply Finset.prod_congr rfl
    intro i _
    rw [h _ (affine_mem hab (grid_mem n (j i)).2),
      h _ (affine_mem hab (grid_mem n (j i)).1)]
  · rfl

lemma interval_constant {d k : ℕ} (γ : BVPath d) (a b : Time) (hab : a ≤ b)
    (h : ∀ u ∈ Icc (a : ℝ) b, γ.path u = γ.path a) (w : Fin (k + 1) → Fin d) :
    intervalCoordinate γ a b w = 0 := by
  have hs (n : ℕ) :
      (∑ j : Fin (k + 1) → Fin (n + 1), if StrictMono j then
        ∏ i : Fin (k + 1),
          (γ.path ((a : ℝ) + ((b : ℝ) - a) * (((j i : ℕ) + 1 : ℝ) / (n + 1 : ℝ))) (w i) -
            γ.path ((a : ℝ) + ((b : ℝ) - a) * ((j i : ℕ) / (n + 1 : ℝ))) (w i))
        else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    split_ifs
    · apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (k + 1)))
      rw [h _ (affine_mem hab (grid_mem n (j 0)).2),
        h _ (affine_mem hab (grid_mem n (j 0)).1), sub_self]
    · rfl
  unfold intervalCoordinate
  simp_rw [hs]
  exact tendsto_const_nhds.limUnder_eq

lemma wordTake_last {d k : ℕ} (w : Fin k → Fin d) : wordTake w (Fin.last k) = w := rfl

lemma interval_empty_degree {d k : ℕ} (γ : BVPath d) (a b : Time)
    (hk : k = 0) (w : Fin k → Fin d) : intervalCoordinate γ a b w = 1 := by
  subst k
  exact interval_empty γ a b w

lemma interval_drop_last {d k : ℕ} (γ : BVPath d) (a b : Time) (w : Fin k → Fin d) :
    intervalCoordinate γ a b (wordDrop w (Fin.last k)) = 1 := by
  exact interval_empty_degree γ a b (Nat.sub_self k) _

end HamblyLyons.Localization.Erasure

namespace HamblyLyons.Localization.Erasure

lemma interval_constant_ne_zero {d k : ℕ} (γ : BVPath d) (a b : Time) (hab : a ≤ b)
    (h : ∀ u ∈ Icc (a : ℝ) b, γ.path u = γ.path a) (hk : k ≠ 0)
    (w : Fin k → Fin d) : intervalCoordinate γ a b w = 0 := by
  cases k with
  | zero => exact (hk rfl).elim
  | succ k => exact interval_constant γ a b hab h w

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

/-- Chen's identity and the signature of a constant segment imply the erasure identity. -/
lemma erase_of_chen
    (chen : ∀ {d k : ℕ} (γ : BVPath d) (a b c : Time), a ≤ b → b ≤ c →
      ∀ w : Fin k → Fin d, intervalCoordinate γ a c w =
        ∑ j : Fin (k + 1), intervalCoordinate γ a b (wordTake w j) *
          intervalCoordinate γ b c (wordDrop w j))
    {d : ℕ} (γ ζ : BVPath d) (s t : Time) (hst : s ≤ t)
    (hprefix : ∀ v : Word d, prefixCoordinate γ s v = prefixCoordinate γ t v)
    (hζ : ∀ u ∈ Icc (0 : ℝ) 1, ζ.path u =
      if u ≤ (s : ℝ) then γ.path u else
      if u ≤ (t : ℝ) then γ.path s else γ.path u) :
    SameSignature γ ζ := by
  classical
  let a : Time := ⟨0, by norm_num⟩
  let b : Time := ⟨1, by norm_num⟩
  have has : a ≤ s := s.property.1
  have htb : t ≤ b := t.property.2
  have heq : γ.path s = γ.path t := by
    ext c
    have h := hprefix ⟨1, fun _ => c⟩
    rw [prefix_one, prefix_one] at h
    linarith
  have hfirst : ∀ u ∈ Icc (a : ℝ) s, ζ.path u = γ.path u := by
    intro u hu
    rw [hζ u ⟨hu.1, hu.2.trans s.property.2⟩, if_pos hu.2]
  have hmiddle : ∀ u ∈ Icc (s : ℝ) t, ζ.path u = ζ.path s := by
    intro u hu
    rw [hfirst s ⟨s.property.1, le_rfl⟩,
      hζ u ⟨s.property.1.trans hu.1, hu.2.trans t.property.2⟩]
    by_cases hus : u ≤ (s : ℝ)
    · have hu' : u = (s : ℝ) := le_antisymm hus hu.1
      simp [hu']
    · rw [if_neg hus, if_pos hu.2]
  have hlast : ∀ u ∈ Icc (t : ℝ) b, ζ.path u = γ.path u := by
    intro u hu
    rw [hζ u ⟨t.property.1.trans hu.1, hu.2⟩]
    split_ifs with hus hut
    · rfl
    · have hu' : u = (t : ℝ) := le_antisymm hut hu.1
      simpa [hu'] using heq
    · rfl
  have hp (k : ℕ) (w : Fin k → Fin d) :
      intervalCoordinate ζ a t w = intervalCoordinate γ a t w := by
    rw [chen ζ a s t has hst w]
    rw [Fintype.sum_eq_single (Fin.last k)]
    · rw [wordTake_last, interval_drop_last, mul_one,
        interval_congr ζ γ a s has hfirst w]
      simpa only [a, interval_prefix] using hprefix ⟨k, w⟩
    · intro j hj
      have hjk : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
      have hk : k - (j : ℕ) ≠ 0 := by omega
      rw [interval_constant_ne_zero ζ s t hst hmiddle hk, mul_zero]
  intro k
  funext w
  rw [← interval_full γ w, ← interval_full ζ w,
    chen γ a t b (has.trans hst) htb w, chen ζ a t b (has.trans hst) htb w]
  apply Finset.sum_congr rfl
  intro j _
  rw [hp, interval_congr ζ γ t b htb hlast]

end HamblyLyons.Localization.Erasure

noncomputable section
open scoped BigOperators Topology
open Filter Set HamblyLyons HamblyLyons.Localization MeasureTheory
namespace HamblyLyons.Localization.Erasure

private def cell (a b : ℝ) (n : ℕ) (j : Fin (n + 1)) : Set ℝ :=
  Ioc (a + b * ((j : ℕ) / (n + 1 : ℝ)))
    (a + b * (((j : ℕ) + 1 : ℝ) / (n + 1 : ℝ)))

private lemma cell_subset (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (n : ℕ) (j : Fin (n + 1)) :
    cell a b n j ⊆ Ioc a (a + b) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  intro t ht
  have hlo : 0 ≤ b * ((j : ℕ) / (n + 1 : ℝ)) := mul_nonneg hb (by positivity)
  have hhi : b * (((j : ℕ) + 1 : ℝ) / (n + 1 : ℝ)) ≤ b :=
    mul_le_of_le_one_right hb ((div_le_one hn).mpr (by exact_mod_cast j.isLt))
  exact ⟨lt_of_le_of_lt (by linarith) ht.1, ht.2.trans (by linarith)⟩

private lemma cell_order (a : ℝ) {b : ℝ} (hb : 0 ≤ b) {n : ℕ} {j l : Fin (n + 1)}
    (hjl : j < l) {s t : ℝ} (hs : s ∈ cell a b n j) (ht : t ∈ cell a b n l) : s < t := by
  have hbound : (((j : ℕ) + 1 : ℝ) / (n + 1 : ℝ)) ≤ ((l : ℕ) / (n + 1 : ℝ)) :=
    div_le_div_of_nonneg_right (by exact_mod_cast (Nat.succ_le_iff.mpr hjl)) (by positivity)
  exact (hs.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbound hb))).trans_lt ht.1

private lemma cell_disjoint (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    Pairwise (fun j l => Disjoint (cell a b n j) (cell a b n l)) := by
  intro j l hjl
  apply Set.disjoint_left.mpr
  intro t htj htl
  rcases lt_or_gt_of_ne hjl with h | h
  · exact lt_irrefl t (cell_order a hb h htj htl)
  · exact lt_irrefl t (cell_order a hb h htl htj)

private lemma cell_cover (a b : ℝ) (n : ℕ) {t : ℝ} (ht : t ∈ Ioc a (a + b)) :
    ∃ j : Fin (n + 1), t ∈ cell a b n j := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have h := Ioc_subset_biUnion_Ioc (n + 1) (fun i : ℕ => a + b * ((i : ℝ) / (n + 1 : ℝ)))
  have ht' : t ∈ Ioc (a + b * ((0 : ℕ) / (n + 1 : ℝ)))
      (a + b * ((n + 1 : ℕ) / (n + 1 : ℝ))) := by simpa [hn] using ht
  obtain ⟨j, hj, htj⟩ := Set.mem_iUnion₂.mp (h ht')
  exact ⟨⟨j, Finset.mem_range.mp hj⟩, by simpa [cell, Nat.cast_add, Nat.cast_one] using htj⟩

private def orderedBox {k : ℕ} (a b : ℝ) (n : ℕ) (j : Fin k → Fin (n + 1)) :
    Set (Fin k → ℝ) :=
  if StrictMono j then Set.univ.pi (fun i => cell a b n (j i)) else ∅

private lemma orderedBox_measurable {k : ℕ} (a b : ℝ) (n : ℕ) (j : Fin k → Fin (n + 1)) :
    MeasurableSet (orderedBox a b n j) := by
  classical
  unfold orderedBox
  split_ifs
  · exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)
  · exact MeasurableSet.empty

private lemma orderedBox_disjoint {k : ℕ} (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    Pairwise (fun j l => Disjoint (@orderedBox k a b n j) (orderedBox a b n l)) := by
  classical
  intro j l hjl
  by_cases hj : StrictMono j
  · by_cases hl : StrictMono l
    · simp only [orderedBox, if_pos hj, if_pos hl]
      apply Set.disjoint_left.mpr
      intro t htj htl
      obtain ⟨i, hi⟩ : ∃ i, j i ≠ l i := Function.ne_iff.mp hjl
      exact Set.disjoint_left.mp (cell_disjoint a hb n hi)
        (htj i (mem_univ i)) (htl i (mem_univ i))
    · simp [orderedBox, hl]
  · simp [orderedBox, hj]

private lemma orderedBox_subset {k : ℕ} (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (n : ℕ)
    (j : Fin k → Fin (n + 1)) :
    orderedBox a b n j ⊆ {t | (∀ i, t i ∈ Ioc a (a + b)) ∧ StrictMono t} := by
  classical
  intro t ht
  by_cases hj : StrictMono j
  · simp only [orderedBox, if_pos hj, mem_univ_pi] at ht
    exact ⟨fun i => cell_subset a hb n (j i) (ht i),
      fun i l hil => cell_order a hb (hj hil) (ht i) (ht l)⟩
  · simp [orderedBox, hj] at ht

private lemma eventually_mem_orderedBox {k : ℕ} (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (t : Fin k → ℝ) :
    ∀ᶠ n : ℕ in atTop,
      t ∈ (⋃ j : Fin k → Fin (n + 1), orderedBox a b n j) ↔
        (∀ i, t i ∈ Ioc a (a + b)) ∧ StrictMono t := by
  classical
  by_cases ht : (∀ i, t i ∈ Ioc a (a + b)) ∧ StrictMono t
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
    choose j hj using fun i => cell_cover a b n (ht.1 i)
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
    exact ht (orderedBox_subset a hb n j hj)

/-- Ordered grid boxes converge pointwise to the simplex on an arbitrary interval. -/
lemma positive_measure_convergence (k : ℕ) (μ : Fin k → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun n => ∑ j : Fin k → Fin (n + 1),
      if StrictMono j then ∏ i, (μ i).real (cell a b n (j i)) else 0)
      atTop (𝓝 ((Measure.pi μ).real {t | (∀ i, t i ∈ Ioc a (a + b)) ∧ StrictMono t})) := by
  classical
  let ν := Measure.pi μ
  let A : Set (Fin k → ℝ) := {t | (∀ i, t i ∈ Ioc a (a + b)) ∧ StrictMono t}
  have hlim := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop ν
    (fun n => MeasurableSet.iUnion (orderedBox_measurable a b n)) (eventually_mem_orderedBox a hb)
  have hr := (ENNReal.tendsto_toReal (measure_ne_top ν A)).comp hlim
  convert hr using 1 <;> try rfl
  ext n
  change _ = ν.real (⋃ j : Fin k → Fin (n + 1), orderedBox a b n j)
  rw [measureReal_iUnion_fintype (orderedBox_disjoint a hb n) (orderedBox_measurable a b n)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : StrictMono j
  · simp [orderedBox, hj, ν, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  · simp [orderedBox, hj]

end HamblyLyons.Localization.Erasure

namespace HamblyLyons.Localization.Erasure

/-- The signed product mass of the ordered simplex in an interval. -/
def signedMass {k : ℕ} (μ ν : Fin k → Measure ℝ) (a b : ℝ) : ℝ :=
  ∑ ε : Fin k → Bool, (∏ i, if ε i then (1 : ℝ) else -1) *
    (Measure.pi fun i => if ε i then μ i else ν i).real
      {x | (∀ i, x i ∈ Ioc a b) ∧ StrictMono x}

/-- Expand coordinate increments into Jordan measures and pass to the defining limit. -/
lemma interval_formula {d k : ℕ} (γ : BVPath d) (w : Fin k → Fin d)
    (μ ν : Fin k → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (hcoord : ∀ i, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
      γ.path b (w i) - γ.path a (w i) = (μ i).real (Ioc a b) - (ν i).real (Ioc a b))
    (a b : Time) (hab : a ≤ b) :
    intervalCoordinate γ a b w = signedMass μ ν a b := by
  classical
  let M (ε : Fin k → Bool) (i : Fin k) : Measure ℝ := if ε i then μ i else ν i
  have : ∀ (ε : Fin k → Bool) (i : Fin k), IsFiniteMeasure (M ε i) := by
    intro ε i
    dsimp [M]
    split <;> infer_instance
  have hcoord' (n : ℕ) (i : Fin k) (j : Fin (n + 1)) :
      γ.path ((a : ℝ) + ((b : ℝ) - a) * (((j : ℕ) + 1 : ℝ) / (n + 1 : ℝ))) (w i) -
        γ.path ((a : ℝ) + ((b : ℝ) - a) * ((j : ℕ) / (n + 1 : ℝ))) (w i) =
        (μ i).real (cell a ((b : ℝ) - a) n j) -
          (ν i).real (cell a ((b : ℝ) - a) n j) := by
    have hlo := affine_mem hab (grid_mem n j).1
    have hhi := affine_mem hab (grid_mem n j).2
    apply hcoord i
    · exact ⟨a.property.1.trans hlo.1, hlo.2.trans b.property.2⟩
    · exact ⟨a.property.1.trans hhi.1, hhi.2.trans b.property.2⟩
    · apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left
      · exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      · exact sub_nonneg.mpr hab
  have hexpand (n : ℕ) :=
    HamblyLyonsPoissonLength.Root_SignatureSumTendsto.ordered_sum_sub k (n + 1)
      (fun i j => (μ i).real (cell a ((b : ℝ) - a) n j))
      (fun i j => (ν i).real (cell a ((b : ℝ) - a) n j))
  dsimp only [intervalCoordinate, signedMass]
  simp_rw [hcoord', hexpand]
  apply Tendsto.limUnder_eq
  apply tendsto_finsetSum
  intro ε _
  apply tendsto_const_nhds.mul
  convert positive_measure_convergence k (M ε) a (sub_nonneg.mpr hab) using 1
  · ext n
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with hj
    · apply Finset.prod_congr rfl
      intro i _
      dsimp [M]
      split <;> rfl
    · rfl
  · congr 2
    ext x
    rw [show (a : ℝ) + ((b : ℝ) - a) = b by ring]

lemma chen_of_mass_split
    (h : ∀ {k : ℕ} (μ ν : Fin k → Measure ℝ),
      (∀ i, IsFiniteMeasure (μ i)) → (∀ i, IsFiniteMeasure (ν i)) →
      ∀ a b c : ℝ, a ≤ b → b ≤ c →
        signedMass μ ν a c = ∑ j : Fin (k + 1),
          signedMass (wordTake μ j) (wordTake ν j) a b *
            signedMass (wordDrop μ j) (wordDrop ν j) b c)
    {d k : ℕ} (γ : BVPath d) (a b c : Time) (hab : a ≤ b) (hbc : b ≤ c)
    (w : Fin k → Fin d) : intervalCoordinate γ a c w =
      ∑ j : Fin (k + 1), intervalCoordinate γ a b (wordTake w j) *
        intervalCoordinate γ b c (wordDrop w j) := by
  classical
  choose μ ν hμ hν hcoord using fun i : Fin k =>
    HamblyLyonsPoissonLength.Root_SignatureSumTendsto.coordinate_measures γ (w i)
  let : ∀ i, IsFiniteMeasure (μ i) := hμ
  let : ∀ i, IsFiniteMeasure (ν i) := hν
  rw [interval_formula γ w μ ν hcoord a c (hab.trans hbc),
    h μ ν hμ hν a b c hab hbc]
  apply Finset.sum_congr rfl
  intro j _
  have htake : ∀ i, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y →
      γ.path y (wordTake w j i) - γ.path x (wordTake w j i) =
        (wordTake μ j i).real (Ioc x y) - (wordTake ν j i).real (Ioc x y) :=
    fun i => hcoord ⟨i, by omega⟩
  have hdrop : ∀ i, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y →
      γ.path y (wordDrop w j i) - γ.path x (wordDrop w j i) =
        (wordDrop μ j i).real (Ioc x y) - (wordDrop ν j i).real (Ioc x y) :=
    fun i => hcoord ⟨j + i, by omega⟩
  rw [interval_formula γ (wordTake w j) (wordTake μ j) (wordTake ν j) htake a b hab,
    interval_formula γ (wordDrop w j) (wordDrop μ j) (wordDrop ν j) hdrop b c hbc]

end HamblyLyons.Localization.Erasure

namespace HamblyLyons.Localization.Erasure

def simplex (k : ℕ) (a b : ℝ) : Set (Fin k → ℝ) :=
  {x | (∀ i, x i ∈ Ioc a b) ∧ StrictMono x}

lemma simplex_measurable (k : ℕ) (a b : ℝ) : MeasurableSet (simplex k a b) := by
  have h : MeasurableSet {x : Fin k → ℝ | StrictMono x} := by
    simp only [StrictMono, ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  have hi : MeasurableSet {x : Fin k → ℝ | ∀ i, x i ∈ Ioc a b} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_Ioc.preimage (measurable_pi_apply i)
  exact hi.inter h

def cutIndex {k : ℕ} (j : Fin (k + 1)) : Fin j ⊕ Fin (k - j) ≃ Fin k :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)))

@[simp] lemma cutIndex_left {k : ℕ} (j : Fin (k + 1)) (i : Fin j) :
    cutIndex j (Sum.inl i) = ⟨i, by omega⟩ := rfl
@[simp] lemma cutIndex_right {k : ℕ} (j : Fin (k + 1)) (i : Fin (k - j)) :
    cutIndex j (Sum.inr i) = ⟨j + i, by omega⟩ := rfl

def cutEquiv {k : ℕ} (α : Type*) [MeasurableSpace α] (j : Fin (k + 1)) :
    (Fin k → α) ≃ᵐ ((Fin j → α) × (Fin (k - j) → α)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin k => α) (cutIndex j)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin j ⊕ Fin (k - j) => α))

@[simp] lemma cutEquiv_apply {k : ℕ} {α : Type*} [MeasurableSpace α]
    (j : Fin (k + 1)) (x : Fin k → α) :
    cutEquiv α j x = (wordTake x j, wordDrop x j) := rfl

lemma cut_preserving {k : ℕ} (μ : Fin k → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (j : Fin (k + 1)) : MeasurePreserving (cutEquiv ℝ j) (Measure.pi μ)
      ((Measure.pi (wordTake μ j)).prod (Measure.pi (wordDrop μ j))) := by
  exact (measurePreserving_sumPiEquivProdPi (fun i => μ (cutIndex j i))).comp
    ((measurePreserving_piCongrLeft μ (cutIndex j)).symm)

lemma cut_measure {k : ℕ} (μ : Fin k → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (j : Fin (k + 1)) (a b c : ℝ) :
    (Measure.pi μ).real ((cutEquiv ℝ j) ⁻¹'
      (simplex j a b ×ˢ simplex (k - j) b c)) =
        (Measure.pi (wordTake μ j)).real (simplex j a b) *
          (Measure.pi (wordDrop μ j)).real (simplex (k - j) b c) := by
  have h := congrArg (fun m : Measure ((Fin j → ℝ) × (Fin (k - j) → ℝ)) =>
    m (simplex j a b ×ˢ simplex (k - j) b c)) (cut_preserving μ j).map_eq
  rw [(cutEquiv ℝ j).map_apply, Measure.prod_prod] at h
  simpa only [measureReal_def, ENNReal.toReal_mul] using congrArg ENNReal.toReal h

lemma exists_cut {k : ℕ} (x : Fin k → ℝ) (hx : StrictMono x) (b : ℝ) :
    ∃ j : Fin (k + 1), ∀ i : Fin k, (i.val < j.val ↔ x i ≤ b) := by
  classical
  let P : Fin (k + 1) → Prop := fun j => ∀ h : j.val < k, b < x ⟨j, h⟩
  have hex : ∃ j, P j := ⟨Fin.last k, fun h => (Nat.lt_irrefl k h).elim⟩
  let j := Fin.find P hex
  refine ⟨j, fun i => ⟨?_, ?_⟩⟩
  · intro hij
    have hp : ¬P i.castSucc := Fin.find_min hex hij
    have hp' : ∃ h : i.val < k, x ⟨i, h⟩ ≤ b := by
      simpa only [P, Fin.val_castSucc, not_forall, not_lt] using hp
    obtain ⟨_, hp'⟩ := hp'
    exact hp'
  · intro hxi
    by_contra hij
    have hji : j.val ≤ i.val := Nat.le_of_not_gt hij
    have hjk : j.val < k := lt_of_le_of_lt hji i.isLt
    have hpos : b < x ⟨j, hjk⟩ := Fin.find_spec hex hjk
    exact not_lt_of_ge hxi (hpos.trans_le (hx.monotone hji))

/-- Partition the simplex by the number of coordinates at or before the split time. -/
lemma cut_cover {k : ℕ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    simplex k a c = ⋃ j : Fin (k + 1), (cutEquiv ℝ j) ⁻¹'
      (simplex j a b ×ˢ simplex (k - j) b c) := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := exists_cut x hx.2 b
    apply mem_iUnion.mpr
    refine ⟨j, ?_⟩
    change ((∀ i : Fin j, wordTake x j i ∈ Ioc a b) ∧ StrictMono (wordTake x j)) ∧
      ((∀ i : Fin (k - j), wordDrop x j i ∈ Ioc b c) ∧ StrictMono (wordDrop x j))
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro i
      exact ⟨(hx.1 ⟨i, by omega⟩).1, (hj ⟨i, by omega⟩).mp i.isLt⟩
    · intro i l hil
      exact hx.2 hil
    · intro i
      refine ⟨?_, (hx.1 ⟨j + i, by omega⟩).2⟩
      apply lt_of_not_ge
      intro h
      have hlt : j.val + i.val < j.val := (hj ⟨j.val + i.val, by omega⟩).mpr h
      omega
    · intro i l hil
      apply hx.2
      change j.val + i.val < j.val + l.val
      exact Nat.add_lt_add_left hil _
  · intro hx
    obtain ⟨j, hx⟩ := mem_iUnion.mp hx
    change ((∀ i : Fin j, wordTake x j i ∈ Ioc a b) ∧ StrictMono (wordTake x j)) ∧
      ((∀ i : Fin (k - j), wordDrop x j i ∈ Ioc b c) ∧ StrictMono (wordDrop x j)) at hx
    have hlo (i : Fin k) (hi : i.val < j.val) : x i ∈ Ioc a b := hx.1.1 ⟨i, hi⟩
    have hhi (i : Fin k) (hi : j.val ≤ i.val) : x i ∈ Ioc b c := by
      simpa only [wordDrop, Nat.add_sub_of_le hi] using hx.2.1 ⟨i.val - j.val, by omega⟩
    refine ⟨fun i => ?_, fun i l hil => ?_⟩
    · by_cases hi : i.val < j.val
      · exact ⟨(hlo i hi).1, (hlo i hi).2.trans hbc⟩
      · exact ⟨hab.trans_lt (hhi i (Nat.le_of_not_gt hi)).1,
          (hhi i (Nat.le_of_not_gt hi)).2⟩
    · by_cases hl : l.val < j.val
      · exact hx.1.2 (show (⟨i, by omega⟩ : Fin j) < ⟨l, hl⟩ from hil)
      · by_cases hi : i.val < j.val
        · exact (hlo i hi).2.trans_lt (hhi l (Nat.le_of_not_gt hl)).1
        · have hji : j.val ≤ i.val := Nat.le_of_not_gt hi
          have hjl : j.val ≤ l.val := Nat.le_of_not_gt hl
          have h := hx.2.2 (show (⟨i.val - j.val, by omega⟩ : Fin (k - j)) <
              ⟨l.val - j.val, by omega⟩ by simp only [Fin.mk_lt_mk]; omega)
          simpa only [wordDrop, Nat.add_sub_of_le hji, Nat.add_sub_of_le hjl] using h

lemma cut_disjoint {k : ℕ} (a b c : ℝ) :
    Pairwise (fun j l : Fin (k + 1) => Disjoint
      ((cutEquiv ℝ j) ⁻¹' (simplex j a b ×ˢ simplex (k - j) b c))
      ((cutEquiv ℝ l) ⁻¹' (simplex l a b ×ˢ simplex (k - l) b c))) := by
  have hdis (j l : Fin (k + 1)) (hjl : j < l) : Disjoint
      ((cutEquiv ℝ j) ⁻¹' (simplex j a b ×ˢ simplex (k - j) b c))
      ((cutEquiv ℝ l) ⁻¹' (simplex l a b ×ˢ simplex (k - l) b c)) := by
    apply Set.disjoint_left.mpr
    intro x hxj hxl
    have h1 := hxj.2.1 (⟨0, by omega⟩ : Fin (k - j))
    have h2 := hxl.1.1 (⟨j, hjl⟩ : Fin l)
    exact not_lt_of_ge h2.2
      (by simpa only [cutEquiv_apply, wordTake, wordDrop, Nat.add_zero] using h1.1)
  intro j l hjl
  rcases lt_or_gt_of_ne hjl with h | h
  · exact hdis j l h
  · exact (hdis l j h).symm

lemma positive_split {k : ℕ} (μ : Fin k → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    (Measure.pi μ).real (simplex k a c) = ∑ j : Fin (k + 1),
      (Measure.pi (wordTake μ j)).real (simplex j a b) *
        (Measure.pi (wordDrop μ j)).real (simplex (k - j) b c) := by
  rw [cut_cover hab hbc, measureReal_iUnion_fintype (cut_disjoint a b c)
    (fun j => ((simplex_measurable j a b).prod (simplex_measurable (k - j) b c)).preimage
      (cutEquiv ℝ j).measurable)]
  exact Finset.sum_congr rfl fun j _ => cut_measure μ j a b c

end HamblyLyons.Localization.Erasure

namespace HamblyLyons.Localization.Erasure

lemma product_cut {k : ℕ} (f : Fin k → ℝ) (j : Fin (k + 1)) :
    ∏ i, f i = (∏ i, wordTake f j i) * ∏ i, wordDrop f j i := by
  rw [← (cutIndex j).prod_comp f, Fintype.prod_sum_type]
  rfl

/-- The simplex partition factors the signed product mass into the Chen convolution. -/
lemma signed_split {k : ℕ} (μ ν : Fin k → Measure ℝ)
    (hμ : ∀ i, IsFiniteMeasure (μ i)) (hν : ∀ i, IsFiniteMeasure (ν i))
    (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    signedMass μ ν a c = ∑ j : Fin (k + 1),
      signedMass (wordTake μ j) (wordTake ν j) a b *
        signedMass (wordDrop μ j) (wordDrop ν j) b c := by
  classical
  let : ∀ i, IsFiniteMeasure (μ i) := hμ
  let : ∀ i, IsFiniteMeasure (ν i) := hν
  let M (ε : Fin k → Bool) (i : Fin k) : Measure ℝ := if ε i then μ i else ν i
  have : ∀ (ε : Fin k → Bool) (i : Fin k), IsFiniteMeasure (M ε i) := by
    intro ε i
    dsimp [M]
    split <;> infer_instance
  change (∑ ε : Fin k → Bool, (∏ i, if ε i then (1 : ℝ) else -1) *
    (Measure.pi (M ε)).real (simplex k a c)) = _
  simp_rw [positive_split (M _) a b c hab hbc, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let A (ε : Fin j → Bool) : ℝ :=
    (∏ i, if ε i then (1 : ℝ) else -1) *
      (Measure.pi fun i => if ε i then wordTake μ j i else wordTake ν j i).real (simplex j a b)
  let B (ε : Fin (k - j) → Bool) : ℝ :=
    (∏ i, if ε i then (1 : ℝ) else -1) *
      (Measure.pi fun i => if ε i then wordDrop μ j i else wordDrop ν j i).real
        (simplex (k - j) b c)
  change _ = (∑ ε, A ε) * ∑ ε, B ε
  calc
    _ = ∑ ε : Fin k → Bool, A (wordTake ε j) * B (wordDrop ε j) := by
      apply Finset.sum_congr rfl
      intro ε _
      rw [product_cut (fun i => if ε i then (1 : ℝ) else -1) j]
      dsimp [A, B, M, wordTake, wordDrop]
      ring
    _ = ∑ ε : (Fin j → Bool) × (Fin (k - j) → Bool), A ε.1 * B ε.2 :=
      Fintype.sum_equiv (cutEquiv Bool j).toEquiv _ _ (fun ε => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]

end HamblyLyons.Localization.Erasure

open HamblyLyons.Localization.Erasure

namespace HamblyLyonsPoissonLength

/-- Erasing a segment between equal prefix signatures preserves every signature coordinate. -/
theorem
    Root_ScalarGrowth_LocalizedMoments_PrefixLocalization_PrefixEmbedding_EraseSignature.solution
    {d : ℕ} (γ ζ : BVPath d) (s t : Time) (hst : s ≤ t)
    (hprefix : ∀ v : Word d, prefixCoordinate γ s v = prefixCoordinate γ t v)
    (hζ : ∀ u ∈ Icc (0 : ℝ) 1, ζ.path u =
      if u ≤ (s : ℝ) then γ.path u else
      if u ≤ (t : ℝ) then γ.path s else γ.path u) :
    SameSignature γ ζ := by
  exact erase_of_chen (chen_of_mass_split signed_split) γ ζ s t hst hprefix hζ

end HamblyLyonsPoissonLength
