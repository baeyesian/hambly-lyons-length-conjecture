import Mathlib
import HamblyLyonsPoissonLength.Defs
import HamblyLyonsPoissonLength.Thm.Root_SignatureSumTendsto
import HamblyLyonsPoissonLength.Thm.Root_BLeLengthPow

open scoped BigOperators Topology
open Filter Set HamblyLyons

noncomputable section
namespace HamblyLyonsPoissonLength.Root_CSupermultiplicative_CoordinateShuffle

/-- Fixing one coordinate leaves an unrestricted product sum on the other coordinates. -/
lemma sum_fixed_coordinate (q N : ℕ) (a : Fin N → ℝ) (j : Fin (q + 1)) (z : Fin N) :
    (∑ v : Fin (q + 1) → Fin N, if z = v j then ∏ l, a (v l) else 0) =
      a z * (∑ l, a l) ^ q := by
  classical
  rw [← (Fin.insertNthEquiv (fun _ : Fin (q + 1) => Fin N) j).sum_comp]
  simp only [Fintype.sum_prod_type, Fin.insertNthEquiv, Equiv.coe_fn_mk,
    Fin.insertNth_apply_same]
  have hp (x : Fin N) (v : Fin q → Fin N) :
      (∏ l, a (Fin.insertNth (α := fun _ : Fin (q + 1) => Fin N) j x v l)) =
        a x * ∏ l, a (v l) := by
    rw [← Fin.prod_insertNth j (a x) (fun l => a (v l))]
    apply Finset.prod_congr rfl
    intro l _
    refine Fin.succAboveCases j ?_ ?_ l
    · simp
    · intro i; simp
  simp_rw [hp]
  simp [← Finset.mul_sum, ← Fintype.prod_sum]

/-- A union bound over pairs of positions removes one factor from each collision. -/
lemma collision_bound (p q N : ℕ) (a : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i)
    (δ : ℝ) (hδ : ∀ i, a i ≤ δ) :
    (∑ u : Fin p → Fin N, ∑ v : Fin (q + 1) → Fin N,
      if ∃ i j, u i = v j then (∏ i, a (u i)) * ∏ j, a (v j) else 0) ≤
      (p : ℝ) * (q + 1 : ℝ) * (δ * (∑ l, a l) ^ (p + q)) := by
  classical
  let W (u : Fin p → Fin N) (v : Fin (q + 1) → Fin N) :=
    (∏ i, a (u i)) * ∏ j, a (v j)
  have hw (u : Fin p → Fin N) (v : Fin (q + 1) → Fin N) : 0 ≤ W u v :=
    mul_nonneg (Finset.prod_nonneg (fun _ _ => ha _))
      (Finset.prod_nonneg (fun _ _ => ha _))
  have hpoint (u : Fin p → Fin N) (v : Fin (q + 1) → Fin N) :
      (if ∃ i j, u i = v j then W u v else 0) ≤
        ∑ i : Fin p, ∑ j : Fin (q + 1), if u i = v j then W u v else 0 := by
    have ht (i : Fin p) (j : Fin (q + 1)) : 0 ≤ if u i = v j then W u v else 0 := by
      split
      · exact hw u v
      · exact le_rfl
    by_cases h : ∃ i j, u i = v j
    · obtain ⟨i, j, hij⟩ := h
      rw [if_pos ⟨i, j, hij⟩]
      calc
        _ ≤ ∑ l : Fin (q + 1), if u i = v l then W u v else 0 := by
          simpa [hij] using Finset.single_le_sum
            (f := fun l => if u i = v l then W u v else 0)
            (fun l _ => ht i l) (Finset.mem_univ j)
        _ ≤ _ := Finset.single_le_sum
          (f := fun i : Fin p => ∑ j : Fin (q + 1), if u i = v j then W u v else 0)
          (fun l _ => Finset.sum_nonneg (fun t _ => ht l t))
          (Finset.mem_univ i)
    · rw [if_neg h]
      exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ht i j))
  calc
    _ ≤ ∑ u : Fin p → Fin N, ∑ v : Fin (q + 1) → Fin N,
        ∑ i : Fin p, ∑ j : Fin (q + 1), if u i = v j then W u v else 0 :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpoint u v
    _ = ∑ i : Fin p, ∑ j : Fin (q + 1), ∑ u : Fin p → Fin N,
        (∏ l, a (u l)) * (a (u i) * (∑ l, a l) ^ q) := by
      conv_lhs =>
        arg 2
        intro u
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      conv_lhs =>
        arg 2
        intro u
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro u _
      rw [← sum_fixed_coordinate q N a j (u i), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      split_ifs <;> simp [W]
    _ ≤ ∑ _i : Fin p, ∑ _j : Fin (q + 1), δ * (∑ l, a l) ^ (p + q) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ ∑ u : Fin p → Fin N, (∏ l, a (u l)) * (δ * (∑ l, a l) ^ q) :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hδ _) (pow_nonneg (Finset.sum_nonneg
              (fun _ _ => ha _)) _)) (Finset.prod_nonneg (fun _ _ => ha _))
        _ = _ := by
          rw [← Finset.sum_mul, ← Fintype.prod_sum]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_add]
          ring
    _ = _ := by simp [mul_assoc]

abbrev Shuffles (p q : ℕ) := {s : Finset (Fin (p + q)) // s.card = p}
def shuffleEquiv {p q : ℕ} (s : Shuffles p q) : Fin p ⊕ Fin q ≃ Fin (p + q) :=
  finSumEquivOfFinset s.property (by simp [Finset.card_compl, s.property])

/-- Sorting the union of two disjoint increasing tuples produces their shuffle. -/
lemma exists_shuffle {p q N : ℕ} (u : Fin p → Fin N) (v : Fin q → Fin N)
    (hu : StrictMono u) (hv : StrictMono v) (hd : ∀ i j, u i ≠ v j) :
    ∃ (s : Shuffles p q) (l : Fin (p + q) → Fin N), StrictMono l ∧
      (∀ i, l (shuffleEquiv s (.inl i)) = u i) ∧
      (∀ j, l (shuffleEquiv s (.inr j)) = v j) := by
  classical
  let U := Finset.univ.image u
  let V := Finset.univ.image v
  have hdUV : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, hij⟩ := Finset.mem_image.mp hy
    exact hd i j hij.symm
  have hcard : (U ∪ V).card = p + q := by
    rw [Finset.card_union_of_disjoint hdUV]
    simp [U, V, Finset.card_image_of_injective, hu.injective, hv.injective]
  let e := (U ∪ V).orderIsoOfFin hcard
  let a : Fin p → Fin (p + q) := fun i => e.symm
    ⟨u i, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩
  let b : Fin q → Fin (p + q) := fun j => e.symm
    ⟨v j, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)⟩
  have ha : StrictMono a := fun i j hij => e.symm.strictMono (hu hij)
  have hb : StrictMono b := fun i j hij => e.symm.strictMono (hv hij)
  let S := Finset.univ.image a
  have hs : S.card = p := by simp [S, Finset.card_image_of_injective _ ha.injective]
  let s : Shuffles p q := ⟨S, hs⟩
  have hab (i : Fin p) (j : Fin q) : a i ≠ b j := by
    intro h
    have h' := congrArg (fun x => (e x : Fin N)) h
    exact hd i j (by simpa [a, b] using h')
  have hae : a = S.orderEmbOfFin hs :=
    Finset.orderEmbOfFin_unique hs
      (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) ha
  have hbe : b = Sᶜ.orderEmbOfFin (by simp [Finset.card_compl, hs]) := by
    apply Finset.orderEmbOfFin_unique
    · intro j
      simp only [Finset.mem_compl, S, Finset.mem_image, Finset.mem_univ, true_and]
      rintro ⟨i, hij⟩
      exact hab i j hij
    · exact hb
  refine ⟨s, (U ∪ V).orderEmbOfFin hcard, ((U ∪ V).orderEmbOfFin hcard).strictMono, ?_, ?_⟩
  · intro i
    change ((e (S.orderEmbOfFin hs i)) : Fin N) = u i
    rw [← hae]
    simp [a]
  · intro j
    change ((e (Sᶜ.orderEmbOfFin (by simp [Finset.card_compl, hs]) j)) : Fin N) = v j
    rw [← hbe]
    simp [b]

lemma range_split {p q N : ℕ} (s : Shuffles p q) (l : Fin (p + q) → Fin N) :
    Set.range l = Set.range (fun i => l (shuffleEquiv s (.inl i))) ∪
      Set.range (fun j => l (shuffleEquiv s (.inr j))) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨i, rfl⟩ := (shuffleEquiv s).surjective i
    cases i with
    | inl i => exact Or.inl ⟨i, rfl⟩
    | inr j => exact Or.inr ⟨j, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩) <;> exact ⟨_, rfl⟩

abbrev Ordered (k N : ℕ) := {l : Fin k → Fin N // StrictMono l}
abbrev Pairs (p q N : ℕ) := {uv : Ordered p N × Ordered q N //
  ∀ i j, uv.1.val i ≠ uv.2.val j}

def split {p q N : ℕ} (x : Shuffles p q × Ordered (p + q) N) : Pairs p q N :=
  ⟨(⟨fun i => x.2.val (shuffleEquiv x.1 (.inl i)),
      x.2.property.comp (x.1.val.orderEmbOfFin x.1.property).strictMono⟩,
    ⟨fun j => x.2.val (shuffleEquiv x.1 (.inr j)),
      x.2.property.comp (x.1.valᶜ.orderEmbOfFin
        (by simp [Finset.card_compl, x.1.property])).strictMono⟩), by
    intro i j h
    have := (shuffleEquiv x.1).injective (x.2.property.injective h)
    cases this⟩

lemma split_injective {p q N : ℕ} : Function.Injective (@split p q N) := by
  rintro ⟨s, ⟨l, hl⟩⟩ ⟨t, ⟨m, hm⟩⟩ h
  have hu : (fun i => l (shuffleEquiv s (.inl i))) =
      (fun i => m (shuffleEquiv t (.inl i))) :=
    congrArg (fun x : Pairs p q N => x.val.1.val) h
  have hv : (fun i => l (shuffleEquiv s (.inr i))) =
      (fun i => m (shuffleEquiv t (.inr i))) :=
    congrArg (fun x : Pairs p q N => x.val.2.val) h
  have hlm : l = m := by
    apply (hl.range_inj hm).mp
    rw [range_split s l, range_split t m, hu, hv]
  subst m
  have he : (fun i => shuffleEquiv s (.inl i)) = (fun i => shuffleEquiv t (.inl i)) :=
    funext fun i => hl.injective (congrFun hu i)
  have hst : s = t := by
    apply Subtype.ext
    apply Finset.coe_injective
    have hr := congrArg Set.range he
    simpa only [shuffleEquiv, finSumEquivOfFinset_inl, Finset.range_orderEmbOfFin] using hr
  subst t
  rfl

lemma split_surjective {p q N : ℕ} : Function.Surjective (@split p q N) := by
  rintro ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, hd⟩
  obtain ⟨s, l, hl, heu, hev⟩ := exists_shuffle u v hu hv hd
  refine ⟨⟨s, ⟨l, hl⟩⟩, ?_⟩
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext
  · exact funext heu
  · exact funext hev

lemma sum_subtype_ite {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (f : α → ℝ) :
    (∑ x : {x // P x}, f x) = ∑ x, if P x then f x else 0 := by
  classical
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by intro x; simp) f).symm

/-- Reindex products over disjoint ordered tuples by the unique interleaving. -/
lemma disjoint_shuffle (p q N : ℕ)
    (f : Fin p → Fin N → ℝ) (g : Fin q → Fin N → ℝ) :
    (∑ u : Fin p → Fin N, ∑ v : Fin q → Fin N,
      if StrictMono u ∧ StrictMono v ∧ (∀ i j, u i ≠ v j) then
        (∏ i, f i (u i)) * ∏ j, g j (v j) else 0) =
      ∑ s : Shuffles p q, ∑ l : Fin (p + q) → Fin N,
        if StrictMono l then ∏ k, Sum.elim f g ((shuffleEquiv s).symm k) (l k) else 0 := by
  classical
  let W (z : (Fin p → Fin N) × (Fin q → Fin N)) :=
    (∏ i, f i (z.1 i)) * ∏ j, g j (z.2 j)
  have hp : (∑ z : Pairs p q N, W (z.val.1.val, z.val.2.val)) =
      ∑ u : Fin p → Fin N, ∑ v : Fin q → Fin N,
        if StrictMono u ∧ StrictMono v ∧ (∀ i j, u i ≠ v j) then W (u, v) else 0 := by
    rw [sum_subtype_ite (fun uv : Ordered p N × Ordered q N =>
      ∀ i j, uv.1.val i ≠ uv.2.val j) (fun uv => W (uv.1.val, uv.2.val))]
    rw [Fintype.sum_prod_type]
    rw [sum_subtype_ite (fun u : Fin p → Fin N => StrictMono u)
      (fun u => ∑ v : Ordered q N,
        if ∀ i j, u i ≠ v.val j then W (u, v.val) else 0)]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : StrictMono u
    · rw [if_pos hu]
      rw [sum_subtype_ite (fun v : Fin q → Fin N => StrictMono v)
        (fun v => if ∀ i j, u i ≠ v j then W (u, v) else 0)]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : StrictMono v <;> simp [hu, hv]
    · simp [hu]
  rw [← hp]
  let E : (Shuffles p q × Ordered (p + q) N) ≃ Pairs p q N :=
    Equiv.ofBijective split ⟨split_injective, split_surjective⟩
  rw [← E.sum_comp]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  have hprod (l : Ordered (p + q) N) :
      W ((E (s, l)).val.1.val, (E (s, l)).val.2.val) =
        ∏ k, Sum.elim f g ((shuffleEquiv s).symm k) (l.val k) := by
    change (∏ i, f i (l.val (shuffleEquiv s (.inl i)))) *
      (∏ j, g j (l.val (shuffleEquiv s (.inr j)))) = _
    calc
      _ = ∏ k : Fin p ⊕ Fin q, Sum.elim f g k (l.val (shuffleEquiv s k)) :=
        (Fintype.prod_sum_type _).symm
      _ = _ := Fintype.prod_equiv (shuffleEquiv s) _ _ (by intro k; cases k <;> simp)
  simp_rw [hprod]
  exact sum_subtype_ite (fun l : Fin (p + q) → Fin N => StrictMono l)
    (fun l => ∏ k, Sum.elim f g ((shuffleEquiv s).symm k) (l k))

lemma collision_bound_all (p q N : ℕ) (a : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i)
    (δ : ℝ) (hδ : ∀ i, a i ≤ δ) :
    (∑ u : Fin p → Fin N, ∑ v : Fin q → Fin N,
      if ∃ i j, u i = v j then (∏ i, a (u i)) * ∏ j, a (v j) else 0) ≤
      (p : ℝ) * (q : ℝ) * (δ * (∑ l, a l) ^ (p + q - 1)) := by
  cases q with
  | zero => simp
  | succ q =>
    simpa only [Nat.cast_add, Nat.cast_one, Nat.add_succ, Nat.succ_sub_one,
      Nat.cast_succ] using collision_bound p q N a ha δ hδ

/-- The discrepancy of the finite shuffle formula is supported on shared cells. -/
lemma shuffle_error_bound (p q N : ℕ)
    (f : Fin p → Fin N → ℝ) (g : Fin q → Fin N → ℝ)
    (a : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hf : ∀ i j, |f i j| ≤ a j) (hg : ∀ i j, |g i j| ≤ a j)
    (δ : ℝ) (hδ : ∀ i, a i ≤ δ) :
    |(∑ u : Fin p → Fin N, if StrictMono u then ∏ i, f i (u i) else 0) *
        (∑ v : Fin q → Fin N, if StrictMono v then ∏ j, g j (v j) else 0) -
      (∑ s : Shuffles p q, ∑ l : Fin (p + q) → Fin N,
        if StrictMono l then ∏ k, Sum.elim f g ((shuffleEquiv s).symm k) (l k) else 0)| ≤
      (p : ℝ) * (q : ℝ) * (δ * (∑ l, a l) ^ (p + q - 1)) := by
  classical
  rw [← disjoint_shuffle]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_)
    (collision_bound_all p q N a ha δ hδ)
  have hp : |(∏ i, f i (u i)) * ∏ j, g j (v j)| ≤
      (∏ i, a (u i)) * ∏ j, a (v j) := by
    rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
    exact mul_le_mul (Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => hf i _))
      (Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => hg j _))
      (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
      (Finset.prod_nonneg (fun _ _ => ha _))
  have hnonneg : 0 ≤ (∏ i, a (u i)) * ∏ j, a (v j) :=
    mul_nonneg (Finset.prod_nonneg (fun _ _ => ha _))
      (Finset.prod_nonneg (fun _ _ => ha _))
  by_cases hu : StrictMono u
  · by_cases hv : StrictMono v
    · by_cases hd : ∀ i j, u i ≠ v j
      · have he : ¬∃ i j, u i = v j := by simpa using hd
        simp [hu, hv, hd]
      · have he : ∃ i j, u i = v j := by simpa using hd
        simpa [hu, hv, hd, he] using hp
    · simp only [hu, hv, if_true, if_false, mul_zero, true_and, false_and,
        sub_zero, abs_zero]
      split <;> positivity
  · simp only [hu, if_false, zero_mul, false_and, sub_zero, abs_zero]
    split <;> positivity


/-- Continuity on the compact parameter interval makes every cell increment small. -/
lemma increments_small {d : ℕ} (γ : BVPath d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ j : Fin (n + 1),
      ‖γ.path (((j : ℕ) + 1 : ℝ) / (n + 1 : ℝ)) -
        γ.path ((j : ℕ) / (n + 1 : ℝ))‖ < ε := by
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous γ.continuous) ε hε
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with n hn
  intro j
  have hpos : (0 : ℝ) < n + 1 := by positivity
  have hlo : ((j : ℕ) : ℝ) / (n + 1 : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hpos.le,
      (div_le_one hpos).mpr (by exact_mod_cast j.isLt.le)⟩
  have hhi : (((j : ℕ) + 1 : ℝ) / (n + 1 : ℝ)) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by positivity) hpos.le,
      (div_le_one hpos).mpr (by exact_mod_cast Nat.succ_le_iff.mpr j.isLt)⟩
  rw [← dist_eq_norm]
  apply huc _ hhi _ hlo
  rw [Real.dist_eq, show (((j : ℕ) + 1 : ℝ) / (n + 1 : ℝ)) -
    ((j : ℕ) : ℝ) / (n + 1 : ℝ) = 1 / (n + 1 : ℝ) by ring,
      abs_of_pos (by positivity)]
  exact hn

lemma signatureSum_shuffle_bound {d : ℕ} (γ : BVPath d) (p q n : ℕ)
    (w : Fin p → Fin d) (v : Fin q → Fin d) (δ : ℝ) (hδ : 0 ≤ δ)
    (hinc : ∀ j : Fin (n + 1),
      ‖γ.path (((j : ℕ) + 1 : ℝ) / (n + 1 : ℝ)) -
        γ.path ((j : ℕ) / (n + 1 : ℝ))‖ ≤ δ) :
    |signatureSum γ p n w * signatureSum γ q n v -
      ∑ s : Shuffles p q, signatureSum γ (p + q) n
        (Sum.elim w v ∘ (shuffleEquiv s).symm)| ≤
      (p : ℝ) * (q : ℝ) * (δ * length γ ^ (p + q - 1)) := by
  classical
  let x (j : Fin (n + 1)) := γ.path (((j : ℕ) + 1 : ℝ) / (n + 1 : ℝ)) -
    γ.path ((j : ℕ) / (n + 1 : ℝ))
  let f (i : Fin p) (j : Fin (n + 1)) := x j (w i)
  let g (i : Fin q) (j : Fin (n + 1)) := x j (v i)
  have h := shuffle_error_bound p q (n + 1) f g (fun j => ‖x j‖)
    (fun _ => norm_nonneg _) (fun i j => PiLp.norm_apply_le (x j) (w i))
    (fun i j => PiLp.norm_apply_le (x j) (v i)) δ hinc
  have hcoord (s : Shuffles p q) (k : Fin (p + q)) (j : Fin (n + 1)) :
      Sum.elim f g ((shuffleEquiv s).symm k) j =
        x j (Sum.elim w v ((shuffleEquiv s).symm k)) := by
    cases (shuffleEquiv s).symm k <;> rfl
  simp_rw [hcoord] at h
  change |signatureSum γ p n w * signatureSum γ q n v -
    ∑ s : Shuffles p q, signatureSum γ (p + q) n
      (Sum.elim w v ∘ (shuffleEquiv s).symm)| ≤ _ at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply mul_le_mul_of_nonneg_left _ hδ
  exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    (HamblyLyonsPoissonLength.Root_BLeLengthPow.partition_length_le γ n) _

/-- Bounded total variation and vanishing cell increments kill the collision error. -/
lemma signatureSum_shuffle_error_tendsto {d : ℕ} (γ : BVPath d) (p q : ℕ)
    (w : Fin p → Fin d) (v : Fin q → Fin d) :
    Tendsto (fun n => signatureSum γ p n w * signatureSum γ q n v -
      ∑ s : Shuffles p q, signatureSum γ (p + q) n
        (Sum.elim w v ∘ (shuffleEquiv s).symm)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := (p : ℝ) * (q : ℝ) * length γ ^ (p + q - 1)
  have hC : 0 ≤ C := by dsimp [C, length]; positivity
  have hC1 : 0 < C + 1 := by positivity
  have hδ : 0 < ε / (C + 1) := div_pos hε hC1
  filter_upwards [increments_small γ hδ] with n hn
  have h := signatureSum_shuffle_bound γ p q n w v (ε / (C + 1)) hδ.le
    (fun j => (hn j).le)
  rw [Real.dist_eq, sub_zero]
  calc
    _ ≤ (ε / (C + 1)) * C := by convert h using 1; dsimp [C]; ring
    _ < (ε / (C + 1)) * (C + 1) := mul_lt_mul_of_pos_left (by linarith) hδ
    _ = ε := div_mul_cancel₀ ε (ne_of_gt hC1)

theorem solution
    {d : ℕ} (γ : BVPath d) (p q : ℕ)
    (w : Fin p → Fin d) (v : Fin q → Fin d) :
    signature γ p w * signature γ q v =
      ∑ s : {s : Finset (Fin (p + q)) // s.card = p},
        signature γ (p + q)
          (Sum.elim w v ∘
            (finSumEquivOfFinset s.property
              (by simp [Finset.card_compl, s.property])).symm) := by
  have hprod := (HamblyLyonsPoissonLength.Root_SignatureSumTendsto γ p w).mul
    (HamblyLyonsPoissonLength.Root_SignatureSumTendsto γ q v)
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Shuffles p q))
    (fun s _ => HamblyLyonsPoissonLength.Root_SignatureSumTendsto γ (p + q)
      (Sum.elim w v ∘ (shuffleEquiv s).symm))
  exact sub_eq_zero.mp (tendsto_nhds_unique (hprod.sub hsum)
    (signatureSum_shuffle_error_tendsto γ p q w v))

end HamblyLyonsPoissonLength.Root_CSupermultiplicative_CoordinateShuffle
