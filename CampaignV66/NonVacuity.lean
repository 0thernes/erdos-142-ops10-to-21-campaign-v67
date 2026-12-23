/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Non-Vacuity Witnesses for Campaign v67 (OP-10..OP-21 Frontier Suite):
Explicit concrete witnesses proving that EVERY hypothesis bundle, reduction spec
(`M03QuasipolySpec`, `M04R5F7Spec`), prime-field Peluse PET precondition, Lovett
tensor rank decomposition, 4-player NOF protocol precondition, Bourgain two-sided
regular Bohr shell, and Shannon mutual information table is non-vacuously satisfiable.

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib.
-/

import CampaignV66.GowersAllKAndGvN
import CampaignV66.F5GoldenFourierAndM03
import CampaignV66.NilBohrAndUT4KillerABC
import CampaignV66.TensorRankAndCubicM04
import CampaignV66.Tier7RankinAndErdos142Crown
import CampaignV66.CornersZ7AndNOFBoxD
import CampaignV66.IntegerEntropyPFRAndPeluseDuality

namespace CampaignV66.NonVacuity

open CampaignV66.FinSumCore
open CampaignV66.GowersAllK
open CampaignV66.F5GoldenM03
open CampaignV66.NilBohrUT4
open CampaignV66.TensorRankM04
open CampaignV66.Tier7Erdos142
open CampaignV66.CornersNOF
open CampaignV66.EntropyPeluseDuality

/-- 1. Non-vacuity of `M03QuasipolySpec`: the concrete sequence `f(n) = 5^n / 2` satisfies
    `M03QuasipolySpec f 1` unconditionally (so the `REDUCTION_ONLY` hypothesis bundle is consistent). -/
theorem nonvacuity_m03_spec :
    M03QuasipolySpec (fun n => 5 ^ n / 2) 1 := by
  refine ⟨by decide, fun n _ _ => Or.inr ?_⟩
  omega

/-- 2. Non-vacuity of `M04R5F7Spec`: the concrete sequence `f(n) = 7^n / 2` satisfies
    `M04R5F7Spec f 1` unconditionally. -/
theorem nonvacuity_m04_spec :
    M04R5F7Spec (fun n => 7 ^ n / 2) 1 := by
  refine ⟨by decide, fun n _ _ => Or.inr ?_⟩
  omega

/-- 3. Non-vacuity of Peluse (2019) PET `U^3` theorem over `𝔽_5`: `p = 5` satisfies all prime
    hypotheses and constant `f0 = f1 = f2 = 1`, `M = 1` satisfies the bound with exact equality check! -/
theorem nonvacuity_peluse_f5 :
    (polyLambda 5 (fun _ => 1) (fun _ => 1) (fun _ => 1)) ^ 32 ≤
    128 * (5 : Int) ^ 32 * (1 : Int) ^ 64 *
      ((4 * (5 : Int) ^ 3 * (1 : Int) ^ 4) ^ 8 + (5 : Int) ^ 28 * (1 : Int) ^ 24 * uSum 5 3 (fun _ => 1)) := by
  apply peluse_2019_annals_pet_u3_control_fp 5 (by decide)
  · intro a ha1 ha5
    have : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  · exact by decide
  · intro _ _; exact ⟨by decide, by decide⟩
  · intro _ _; exact ⟨by decide, by decide⟩
  · intro _ _; exact ⟨by decide, by decide⟩

/-- 4. Non-vacuity of `gowers_1998_u3_gvn_4ap_zmod` at `N = 5` (`gcd(5, 6) = 1`). -/
theorem nonvacuity_gvn_4ap_z5 :
    (lambdaForm 5 3 (fun _ _ => 1) (fun j => j)) ^ 8 ≤
    (5 : Int) ^ 12 * (1 : Int) ^ 24 * uSum 5 3 (fun _ => 1) := by
  apply gowers_1998_u3_gvn_4ap_zmod 5 (by decide) (by decide) (by decide) (fun _ _ => 1) 1 (by decide)
  intro _ _ _ _; exact ⟨by decide, by decide⟩

/-- 5. Non-vacuity of `bourgain_two_sided_regular_bohr_shell` (`M = 2, P = 4, D = 1, Q = 3`, `B(k) = 1`). -/
theorem nonvacuity_bourgain_two_sided :
    ∃ s, s < 2 ∧ 1 * 1 < 1 * 3 ∧ 1 * 1 < 1 * 3 :=
  bourgain_two_sided_regular_bohr_shell 2 4 1 3 (fun _ => 1) (by decide) (by decide)
    (by decide) (fun _ _ _ => Nat.le_refl 1) (by decide)

/-- 6. Non-vacuity of `cfl_4player_nof_communication_bridge` at `N = 2, c = 1, M = 6`:
    the explicit 1-bit protocol separating `(0,0,0)` and `(1,1,1)` from the other 6 points
    has monochromatic fibers of sizes `2` and `6`, both 3D-corner-free (`2^3 = 8 ≤ 2^1 * 6 = 12`). -/
theorem nonvacuity_cfl_nof_z2 :
    2 ^ 3 ≤ 2 ^ 1 * 6 := by
  let proto : Nat → Nat → Nat → Nat := fun x y z =>
    if (x == 0 && y == 0 && z == 0) || (x == 1 && y == 1 && z == 1) then 0 else 1
  apply cfl_4player_nof_communication_bridge 2 1 6 proto
  · intro x y z _ _ _; dsimp [proto]; split <;> decide
  · intro t ht x y z d hx hy hz hd1 hd2 ⟨h1, h2, h3, h4⟩
    have : d = 1 := by omega
    subst this
    have : t = 0 ∨ t = 1 := by omega
    have : x = 0 ∨ x = 1 := by omega
    have : y = 0 ∨ y = 1 := by omega
    have : z = 0 ∨ z = 1 := by omega
    rcases ‹t = 0 ∨ _› with rfl | rfl <;>
    rcases ‹x = 0 ∨ _› with rfl | rfl <;>
    rcases ‹y = 0 ∨ _› with rfl | rfl <;>
    rcases ‹z = 0 ∨ _› with rfl | rfl <;>
    simp [proto] at h1 h2 h3 h4
  · exact corners3_z2_upper_6

/-- 7. Non-vacuity of `lovett_2019_arank_le_prank_order3` at `p = 2, n = 1` on the zero tensor (`r1 = r2 = r3 = 0`). -/
theorem nonvacuity_lovett_order3 :
    ((2 ^ (2 * 1) : Nat) : Int) ≤ zeroSliceCount 2 1 (fun _ _ _ => 0) * ((2 ^ (0 + 0 + 0) : Nat) : Int) := by
  apply lovett_2019_arank_le_prank_order3 2 1 0 0 0 (by decide) (fun _ _ _ => 0)
    (fun _ _ => 0) (fun _ _ _ => 0) (fun _ _ => 0) (fun _ _ _ => 0) (fun _ _ => 0) (fun _ _ _ => 0)
  · intro _ h; omega
  · intro _ h; omega
  · intro _ h; omega
  · intro _ _ _ _ _ _; rfl

/-- 8. Non-vacuity of `shannon_mutual_information_nonneg` on a concrete `2 × 2` correlated table (`diag(2, 2)`). -/
theorem nonvacuity_shannon_mi_diag2 :
    let c : Nat → Nat → Nat := fun x y => if x = y then 2 else 0
    prodPowSelf1D 2 (margX 2 c) * prodPowSelf1D 2 (margY 2 c) ≤
      (totalMass 2 2 c) ^ (totalMass 2 2 c) * prodPowSelf2D 2 2 c :=
  shannon_mutual_information_nonneg 2 2 (fun x y => if x = y then 2 else 0)

end CampaignV66.NonVacuity
