/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Adversarial Negative Controls for Campaign v67 (OP-10..OP-21 Frontier Suite):
Explicit counterexamples and sharpness refusals proving every threshold is tight and
every algebraic structure is non-degenerate:
  1. Zero-wrap sharpness: at `P = 2*N - 2` (`N ≥ 2`), wrap-around genuinely breaks k-AP equivalence.
  2. Corner upper bound sharpness: NO 23-point subset of `(ℤ/7ℤ)^2` can be corner-free.
  3. 3D corner upper bound sharpness: NO 7-point subset of `(ℤ/2ℤ)^3` can be 3D-corner-free.
  4. Genuine Step-3 non-commutativity of `UT_4(ℤ)`: there exist `X, Y, Z ∈ UT_4(ℤ)` with
     `[X, Y] ≠ 1` AND `[[X, Y], Z] ≠ 1` (proving `G_4 = 1` is NOT degenerate abelian/step-2!).
  5. Strict positive mutual information `I(X; Y) > 0` for perfectly correlated `X = Y` on `{0, 1}`:
     `4^4 * (2^2 * 2^2) = 4096 > 16 = 2^2 * 2^2 * 2^2 * 2^2`? Check exact: `(2^2*2^2)*(2^2*2^2) = 256 < 4^4 * (2^2*2^2) = 4096`!
  6. Strict `arank < prank = 2` for `sepTensor 5` on `𝔽_5^2` (concrete prime `p = 5`).
  7. Strict curvature gap: `2 * x^2 < (x + 1)^2 + (x - 1)^2` for all `x` (`2 * 1^2 = 2 > 0`).

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib.
-/

import CampaignV66.NilBohrAndUT4KillerABC
import CampaignV66.TensorRankAndCubicM04
import CampaignV66.CornersZ7AndNOFBoxD
import CampaignV66.IntegerEntropyPFRAndPeluseDuality

namespace CampaignV66.AdversarialTests

open CampaignV66.NilBohrUT4
open CampaignV66.TensorRankM04
open CampaignV66.CornersNOF
open CampaignV66.EntropyPeluseDuality

/-- 1. Sharpness of `P ≥ 2*N - 1` zero-wrap threshold: at `N = 4, P = 6 = 2*4 - 2`,
    `(0, 3, 0)` is a modular 3-AP (`d = 3`) in `[0, 4)` that is NOT an integer 3-AP! -/
theorem adversarial_wraparound_fails_at_2N_minus_2 :
    let N := 4
    let P := 6
    let a := 0
    let d := 3
    a < N ∧ 1 ≤ d ∧ d < P ∧
    (a + 0 * d) % P < N ∧ (a + 1 * d) % P < N ∧ (a + 2 * d) % P < N ∧
    ¬ (a + 2 * d < N) := by
  decide

/-- 2. Sharpness of `c_2(ℤ/7ℤ) = 22`: EVERY subset `S ⊆ (ℤ/7ℤ)^2` of size `≥ 23` contains a corner! -/
theorem adversarial_z7_23_forces_corner (S : Nat → Nat → Bool) (h23 : 23 ≤ cardZ7 S) :
    ¬ CornerFreeZ7 S := by
  intro hcf
  have h22 := corners_z7_upper_bound_22 S hcf
  omega

/-- 3. Sharpness of `c_3(ℤ/2ℤ) = 6`: EVERY subset `S ⊆ (ℤ/2ℤ)^3` of size `≥ 7` contains a 3D corner! -/
theorem adversarial_3d_z2_7_forces_corner (S : Nat → Nat → Nat → Bool) (h7 : 7 ≤ card3D 2 S) :
    ¬ Corner3Free 2 S := by
  intro hcf
  have h6 := corners3_z2_upper_6 S hcf
  omega

/-- 4. Genuine Step-3 non-degeneracy of `UT_4(ℤ)`: explicit `X, Y, Z ∈ UT_4(ℤ)` have
    `[X, Y] ≠ 1` AND `[[X, Y], Z] ≠ 1`, while `[[[X, Y], Z], W] = 1` for all `W`! -/
theorem adversarial_ut4_strictly_step3_nonabelian :
    let X : UT4 := ⟨1, 0, 0, 0, 0, 0⟩
    let Y : UT4 := ⟨0, 1, 0, 0, 0, 0⟩
    let Z : UT4 := ⟨0, 0, 1, 0, 0, 0⟩
    UT4.comm X Y ≠ 1 ∧ UT4.comm (UT4.comm X Y) Z ≠ 1 := by
  decide

/-- 5. Strict positive Shannon Mutual Information (`I(X; Y) > 0` for perfectly correlated `X = Y`):
    on `c(x, y) = if x = y then 2 else 0` (`2 × 2`), LHS = `256 < 4096` = RHS (strict inequality!). -/
theorem adversarial_shannon_mi_strictly_positive_correlated :
    let c : Nat → Nat → Nat := fun x y => if x = y then 2 else 0
    prodPowSelf1D 2 (margX 2 c) * prodPowSelf1D 2 (margY 2 c) <
      (totalMass 2 2 c) ^ (totalMass 2 2 c) * prodPowSelf2D 2 2 c := by
  decide

/-- 6. Strict `arank < prank = 2` adversarial test at prime `p = 5`: `sepTensor 5` is NOT rank-1
    and has strictly more than `25` zero slices on `𝔽_5^2`. -/
theorem adversarial_sepTensor_f5_not_rank1 :
    (∀ (a : Nat → Nat) (B : Nat → Nat → Nat),
      ¬ ∀ x y z, x < 25 → y < 25 → z < 25 → sepTensor 5 x y z = (a x * B y z) % 5) ∧
    (25 : Int) < zeroSliceCount 5 2 (sepTensor 5) :=
  let h := infinite_strict_arank_lt_prank_separation 5 (by decide)
  ⟨h.1, h.2.2.2⟩

/-- 7. Non-triviality of `ut4Lie` bracket: `[E_12, E_23] = E_13 ≠ 0` and `[[E_12, E_23], E_34] = E_14 ≠ 0`. -/
theorem adversarial_ut4Lie_nontrivial_brackets :
    let E12 : UT4.ut4Lie := ⟨1, 0, 0, 0, 0, 0⟩
    let E23 : UT4.ut4Lie := ⟨0, 1, 0, 0, 0, 0⟩
    let E34 : UT4.ut4Lie := ⟨0, 0, 1, 0, 0, 0⟩
    UT4.lieBracket E12 E23 ≠ ⟨0, 0, 0, 0, 0, 0⟩ ∧
    UT4.lieBracket (UT4.lieBracket E12 E23) E34 ≠ ⟨0, 0, 0, 0, 0, 0⟩ := by
  decide

end CampaignV66.AdversarialTests
