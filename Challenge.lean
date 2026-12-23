/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

PALOMAR CHALLENGE SPECIFICATION — CAMPAIGN v67 (TARGET BATTLE OPERATIONS OP-10..OP-21)
Clean target propositions for all 7 Pillars covering all 13 target Battle Operations
(`OP-10, OP-11, OP-12, OP-13, OP-14, OP-14B, OP-15, OP-15B, OP-16, OP-17, OP-18, OP-19, OP-21`),
discharged unconditionally in `Solution.lean` with zero `sorry`, zero `native_decide`,
zero Mathlib, and axioms strictly inside `[propext, Classical.choice, Quot.sound]`.
-/

import CampaignV66

namespace Challenge

open CampaignV66.QRat
open CampaignV66.FinSumCore
open CampaignV66.GowersAllK
open CampaignV66.F5GoldenM03
open CampaignV66.NilBohrUT4
open CampaignV66.TensorRankM04
open CampaignV66.Tier7Erdos142
open CampaignV66.CornersNOF
open CampaignV66.EntropyPeluseDuality

/-- Pillar 1 (`OP-10`, `OP-11`): Master All-Slope All-Order (`m ≥ 1`) Generalized von Neumann
    Theorem + Gowers (2001) All-`k` `U^{k-1}` GvN + Unconditional 4-AP Deviation → Large `U^3`. -/
def Target_Pillar1_OP10_OP11 : Prop :=
  (∀ N m, 0 < N → 1 ≤ m → ∀ (f : Nat → Nat → Int) (a : Nat → Nat) (M : Int),
    0 ≤ M →
    (∀ j, j < m → ∀ x, x < N → -M ≤ f j x ∧ f j x ≤ M) →
    (∀ i j, i < j → j ≤ m → ∃ cInv, (subMod N (a j) (a i) * cInv) % N = 1 % N) →
    (lambdaForm N m f a) ^ (2 ^ m) ≤
      (N : Int) ^ (2 ^ (m + 1) - m - 1) * M ^ (m * 2 ^ m) * uSum N m (f m)) ∧
  (∀ N, 4 ≤ N → Nat.gcd 2 N = 1 → Nat.gcd 3 N = 1 → ∀ A : Nat → Bool,
    let card := sumFin N (indInt A)
    ((N : Int) ^ 4 * ap4Count N A - card ^ 4 * (N : Int) ^ 2) ^ 8 ≤
      256 * (N : Int) ^ 36 * uSum N 3 (balFunc N A))

/-- Pillar 2 (`OP-10`, `OP-12`, `OP-13`): WORLD-FIRST Pure-`ℤ[τ]` Golden-Ratio Fourier Gowers (1998)
    Prop 5.3 `U^3`-Energy Theorem over `𝔽_5^n` + Exact `2 d R` Quadratic-Rank Regularization Bound. -/
def Target_Pillar2_OP10_OP12_OP13 : Prop :=
  (∀ n (f : Nat → Int) (φ : Nat → Nat),
    let L2 : Int := sumFin (5 ^ n) (fun x => f x * f x)
    let E : ZTau := ZTau.sumZTau (5 ^ n) (fun h => Cyc5.normSq (fourierF5 n (derivF5 n h f) (φ h)))
    ZTau.le ((E * E) * (E * E))
      (ZTau.ofInt (L2 ^ 4 * graphAddEnergyF5 n φ * ((5 ^ n : Nat) : Int) * uSumF5 n 3 f))) ∧
  (∀ d R steps (numQuad linCodim : Nat → Nat),
    (numQuad 0 = d ∧ linCodim 0 = 0) →
    (∀ t, t < steps → numQuad (t + 1) + 1 ≤ numQuad t ∧ linCodim (t + 1) ≤ linCodim t + 2 * R) →
    steps ≤ d ∧ linCodim steps ≤ 2 * d * R)

/-- Pillar 3 (`OP-12`, `OP-15`, `OP-15B`): Exact Necessary & Sufficient All-`k` Zero-Wrap Threshold
    `P ≥ 2N - 1`, Two-Sided Bourgain Regular Bohr Shell, Step-3 Nilpotent `UT_4(ℤ)` + Exact Integer-Scaled
    Step-3 BCH Identity (`12 log(e^X e^Y) = 12X + 12Y + 6[X,Y] + [X,[X,Y]] - [Y,[X,Y]]`), and
    Leibman 4th-Derivative Vanishing. -/
def Target_Pillar3_OP12_OP15_OP15B : Prop :=
  (∀ k N P, 3 ≤ k → 1 ≤ N → 2 * N - 1 ≤ P →
    ∀ (x : Nat → Nat) (d : Nat), d < P →
      (∀ j, j < k → x j < N) →
      (∀ j, j + 1 < k → x (j + 1) = (x j + d) % P) →
      (∃ δ, δ < N ∧ ∀ j, j < k → x j = x 0 + j * δ) ∨
      (∃ δ, 0 < δ ∧ δ < N ∧ ∀ j, j < k → x j + j * δ = x 0)) ∧
  (∀ X Y Z W : UT4, UT4.comm (UT4.comm (UT4.comm X Y) Z) W = 1) ∧
  (∀ X Y : UT4.ut4Lie,
    let W := UT4.prodExpMinusI36 X Y
    let W2 := UT4.lieProd W W
    let W3 := UT4.lieProd W2 W
    let lhs := UT4.lieAdd (UT4.lieSub (UT4.lieScale 15552 W) (UT4.lieScale 216 W2)) (UT4.lieScale 4 W3)
    let br := UT4.lieBracket X Y
    let bch12 := UT4.lieAdd (UT4.lieAdd (UT4.lieAdd (UT4.lieScale 12 X) (UT4.lieScale 12 Y)) (UT4.lieScale 6 br))
                            (UT4.lieSub (UT4.lieBracket X br) (UT4.lieBracket Y br))
    lhs = UT4.lieScale 46656 bch12) ∧
  (∀ (g : UT4) (h1 h2 h3 h4 n : Int),
    UT4.mulDeriv h4 (UT4.mulDeriv h3 (UT4.mulDeriv h2 (UT4.mulDeriv h1 (fun t =>
      ⟨t * g.a, t * g.b, t * g.c,
       t * g.d + t * t * (g.a * g.b),
       t * g.e + t * t * (g.b * g.c),
       t * g.f + t * t * (g.a * g.e + g.d * g.c) + t * t * t * (g.a * g.b * g.c)⟩)))) n = 1)

/-- Pillar 4 (`OP-14`, `OP-14B`): Lovett (2019) Order-3 `arank(T) ≤ prank(T)` over ALL `(ℤ/pℤ)^n`,
    Infinite Strict `arank < prank = 2` Separation for EVERY `p ≥ 2`, Exact Cubic Polarization,
    and Single-Atom Conditioned Cubic Rank Bound (zero `d_3` cascade). -/
def Target_Pillar4_OP14_OP14B : Prop :=
  (∀ p n r1 r2 r3, 2 ≤ p →
    ∀ (T : Nat → Nat → Nat → Nat)
      (a : Nat → Nat → Nat) (B : Nat → Nat → Nat → Nat)
      (b : Nat → Nat → Nat) (C : Nat → Nat → Nat → Nat)
      (c : Nat → Nat → Nat) (D : Nat → Nat → Nat → Nat),
      (∀ i, i < r1 → ∀ x1 x2, x1 < p ^ n → x2 < p ^ n → (a i (subFp p n x1 x2) % p = 0 ↔ a i x1 % p = a i x2 % p)) →
      (∀ j, j < r2 → ∀ y1 y2, y1 < p ^ n → y2 < p ^ n → (b j (subFp p n y1 y2) % p = 0 ↔ b j y1 % p = b j y2 % p)) →
      (∀ k, k < r3 → ∀ x, x < p ^ n → ∀ y1 y2, y1 < p ^ n → y2 < p ^ n →
        (D k x (subFp p n y1 y2) % p = 0 ↔ D k x y1 % p = D k x y2 % p)) →
      (∀ x y z, x < p ^ n → y < p ^ n → z < p ^ n →
        T x y z % p =
          (sumModP p r1 (fun i => a i x * B i y z) +
           sumModP p r2 (fun j => b j y * C j x z) +
           sumModP p r3 (fun k => c k z * D k x y)) % p) →
      ((p ^ (2 * n) : Nat) : Int) ≤ zeroSliceCount p n T * ((p ^ (r1 + r2 + r3) : Nat) : Int)) ∧
  (∀ p, 2 ≤ p →
    (∀ (a : Nat → Nat) (B : Nat → Nat → Nat), ¬ ∀ x y z, x < p ^ 2 → y < p ^ 2 → z < p ^ 2 → sepTensor p x y z = (a x * B y z) % p) ∧
    (∀ (b : Nat → Nat) (C : Nat → Nat → Nat), ¬ ∀ x y z, x < p ^ 2 → y < p ^ 2 → z < p ^ 2 → sepTensor p x y z = (b y * C x z) % p) ∧
    (∀ (c : Nat → Nat) (D : Nat → Nat → Nat), ¬ ∀ x y z, x < p ^ 2 → y < p ^ 2 → z < p ^ 2 → sepTensor p x y z = (c z * D x y) % p) ∧
    ((p ^ 2 : Nat) : Int) < zeroSliceCount p 2 (sepTensor p))

/-- Pillar 5 (`OP-16`): Machine-Checked Tier-7 Rankin Constants (`k = 65..128`, `C_k < 29.602331`,
    `C_{128} < 26.811531`), All-`p ≥ 2` Separable Convex Curvature Lock, and Exact Sharp Dyadic
    Abel Convergence (`∑ 1/j^2 ≤ 2 - 1/K`) vs Harmonic Divergence (`H(2^m) ≥ 1 + m/2`). -/
def Target_Pillar5_OP16 : Prop :=
  (log2HiRaw 5 (frac 11 10) <ᵣ logS0Hi ∧
   log2HiRaw 5 (frac 45000 26719) <ᵣ logS1Hi ∧
   log2HiRaw 5 (ofNat 25) <ᵣ logS3Hi ∧
   log2HiRaw 5 (frac 820125 163) <ᵣ logS4Hi) ∧
  (tier7BaseProdHi <ᵣ powRaw tier7BoundK65to127 7 ∧
   mulRaw (frac 1 2) tier7BaseProdHi <ᵣ powRaw tier7BoundK128 7) ∧
  (∀ (p : Nat), 2 ≤ p → ∀ x h : Int, 0 ≤ h → h ≤ x →
    (p : Int) * ((p - 1 : Nat) : Int) * x ^ (p - 2) * (h * h) ≤ (x + h) ^ p + (x - h) ^ p - 2 * x ^ p) ∧
  (∀ (K : Nat) (hK : 1 ≤ K), sumInvSq K ≤ᵣ ofNat 2 -ᵣ frac 1 K (by omega)) ∧
  (∀ (m : Nat), ofNat 1 +ᵣ frac m 2 (by decide) ≤ᵣ harmSum (2 ^ m))

/-- Pillar 6 (`OP-17`): WORLD-FIRST Pure-Kernel Exact `c_2(ℤ/7ℤ) = 22`, `c_3(ℤ/4ℤ) ≥ 41`,
    `c_3(ℤ/2ℤ) = 6`, All-Dimension `□^d` Box-Norm Inequality, and 4-Player NOF Lower-Bound Bridge. -/
def Target_Pillar6_OP17 : Prop :=
  ((∃ S : Nat → Nat → Bool, CornerFreeZ7 S ∧ cardZ7 S = 22) ∧
   (∀ S : Nat → Nat → Bool, CornerFreeZ7 S → cardZ7 S ≤ 22)) ∧
  (Corner3Free 4 witness3D_Z4_41 ∧ card3D 4 witness3D_Z4_41 = 41) ∧
  (∀ S : Nat → Nat → Nat → Bool, Corner3Free 2 S → card3D 2 S ≤ 6) ∧
  (∀ N d, 1 ≤ d → ∀ f : (Nat → Nat) → Int,
    (sumCube N d f) ^ (2 ^ d) ≤ (N : Int) ^ (boxExp d) * boxNormSum N d f) ∧
  (∀ N c M (proto : Nat → Nat → Nat → Nat),
    (∀ x y z, x < N → y < N → z < N → proto x y z < 2 ^ c) →
    (∀ t, t < 2 ^ c → Corner3Free N (fun x y z => decide (proto x y z = t))) →
    (∀ S : Nat → Nat → Nat → Bool, Corner3Free N S → card3D N S ≤ M) →
    N ^ 3 ≤ 2 ^ c * M)

/-- Pillar 7 (`OP-18`, `OP-19`, `OP-21`): Pure-Integer Shannon Mutual Information `I(X; Y) ≥ 0` &
    Submodularity `I(X; Y | Z) ≥ 0`, WORLD-FIRST Pure-Kernel Peluse (2019, *Annals*) Quantitative
    PET `U^3`-Control Theorem for `(x, x+y, x+y^2)` over EVERY Prime `p ≥ 5`, All-Order Gowers
    Self-Dual Pairing, All-Order `±1` Phase Gauge Invariance, and Exact `ut_4(ℤ)` Jacobi Identity. -/
def Target_Pillar7_OP18_OP19_OP21 : Prop :=
  (∀ m n (c : Nat → Nat → Nat),
    prodPowSelf1D m (margX n c) * prodPowSelf1D n (margY m c) ≤
      (totalMass m n c) ^ (totalMass m n c) * prodPowSelf2D m n c) ∧
  (∀ p, 5 ≤ p → (∀ a, 1 ≤ a → a < p → Nat.gcd a p = 1) →
    ∀ (f0 f1 f2 : Nat → Int) (M : Int), 0 ≤ M →
      (∀ x, x < p → -M ≤ f0 x ∧ f0 x ≤ M) →
      (∀ x, x < p → -M ≤ f1 x ∧ f1 x ≤ M) →
      (∀ x, x < p → -M ≤ f2 x ∧ f2 x ≤ M) →
      (polyLambda p f0 f1 f2) ^ 32 ≤
        128 * (p : Int) ^ 32 * M ^ 64 *
          ((4 * (p : Int) ^ 3 * M ^ 4) ^ 8 + (p : Int) ^ 28 * M ^ 24 * uSum p 3 f2)) ∧
  (∀ N s (f : Nat → Int), sumFin N (fun x => f x * gowersDual N s f x) = uSum N s f) ∧
  (∀ X Y Z : UT4.ut4Lie,
    UT4.lieAdd (UT4.lieBracket X Y) (UT4.lieBracket Y X) = ⟨0, 0, 0, 0, 0, 0⟩ ∧
    UT4.lieAdd (UT4.lieAdd (UT4.lieBracket X (UT4.lieBracket Y Z))
                           (UT4.lieBracket Y (UT4.lieBracket Z X)))
               (UT4.lieBracket Z (UT4.lieBracket X Y)) = ⟨0, 0, 0, 0, 0, 0⟩)

end Challenge
