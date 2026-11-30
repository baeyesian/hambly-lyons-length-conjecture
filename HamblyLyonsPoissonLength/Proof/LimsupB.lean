import HamblyLyonsPoissonLength.Thm.Root_ScalarGrowth
import HamblyLyonsPoissonLength.Thm.Root_CLeB
import HamblyLyonsPoissonLength.Thm.Root_BLeLengthPow

open scoped BigOperators Topology
open Filter Set HamblyLyons
open HamblyLyonsPoissonLength.Root_ScalarGrowth

/-- Squeeze the operator root limsup between the scalar root limsup and the
length bound, transporting the latter along equality of signatures. -/
theorem HamblyLyonsPoissonLength.LimsupB.solution {d : ℕ} (γ η : BVPath d)
    (hη : IsReducedRepresentative γ η) :
    Filter.limsup (fun k : ℕ => Real.rpow (b γ k) (1 / (k : ℝ))) atTop = length η := by
  have hc (k : ℕ) : 0 ≤ c γ k := scalar_nonneg γ k
  have hcb (k : ℕ) : c γ k ≤ b γ k :=
    HamblyLyonsPoissonLength.Root_CLeB γ k
  have hb (k : ℕ) : 0 ≤ b γ k := (hc k).trans (hcb k)
  have hlength : 0 ≤ length η := ENNReal.toReal_nonneg
  have hpow (k : ℕ) : b γ k ≤ length η ^ k := by
    have heq : b γ k = b η k := by
      cases k with
      | zero => rfl
      | succ k => simp only [b, hη.1 (k + 1)]
    rw [heq]
    exact HamblyLyonsPoissonLength.Root_BLeLengthPow η k
  apply le_antisymm (roots_limsup_le hb hlength hpow)
  rw [← HamblyLyonsPoissonLength.Root_ScalarGrowth γ η hη]
  apply limsup_le_limsup
    (Eventually.of_forall fun k => Real.rpow_le_rpow (hc k) (hcb k) (by positivity))
    (isCoboundedUnder_le_of_le atTop (fun k => Real.rpow_nonneg (hc k) _))
    (roots_bounded hb hlength hpow)
