import HamblyLyonsPoissonLength.Thm.KthRootC
import HamblyLyonsPoissonLength.Thm.Root_CLeB
import HamblyLyonsPoissonLength.Thm.Root_BLeLengthPow

open scoped BigOperators Topology
open Filter Set HamblyLyons

/-- Transfer the scalar root limit to the operator norm by squeezing against the
length of the reduced representative. -/
theorem HamblyLyonsPoissonLength.KthRootB.solution {d : ℕ} (γ η : BVPath d)
    (hη : IsReducedRepresentative γ η) (hpos : ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → 0 < c γ k) :
    Filter.Tendsto (fun k : ℕ => Real.rpow (b γ k) (1 / (k : ℝ))) atTop (nhds (length η)) := by
  have hc := HamblyLyonsPoissonLength.KthRootC γ η hη hpos
  obtain ⟨k₀, hpos⟩ := hpos
  have hlength : 0 ≤ length η := ENNReal.toReal_nonneg
  have hb (k : ℕ) : b γ k ≤ length η ^ k := by
    have heq : b γ k = b η k := by
      cases k with
      | zero => rfl
      | succ k => simp only [b, hη.1 (k + 1)]
    rw [heq]
    exact HamblyLyonsPoissonLength.Root_BLeLengthPow η k
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hc tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop k₀] with k hk
    exact Real.rpow_le_rpow (hpos k hk).le
      (HamblyLyonsPoissonLength.Root_CLeB γ k) (by positivity)
  · filter_upwards [eventually_ge_atTop k₀, eventually_ge_atTop 1] with k hk hk1
    have hbnonneg : 0 ≤ b γ k :=
      (hpos k hk).le.trans (HamblyLyonsPoissonLength.Root_CLeB γ k)
    calc
      Real.rpow (b γ k) (1 / (k : ℝ)) ≤
          Real.rpow (length η ^ k) (1 / (k : ℝ)) :=
        Real.rpow_le_rpow hbnonneg (hb k) (by positivity)
      _ = length η := by
        simpa only [one_div, Real.rpow_eq_pow] using
          (Real.pow_rpow_inv_natCast (n := k) hlength (by omega))
