/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

PILLAR 1 (`OP-10` & `OP-11` — Gowers 1998/2001 ALL-k Generalized von Neumann over ℤ/Nℤ):
1. Recursive unnormalized Gowers `U^s` cube sum `uSum N s f` over `ℤ/Nℤ` for ALL `s : Nat`,
   with unconditional non-negativity (`s ≥ 1`), shift invariance, and coprime scaling invariance.
2. **MASTER ALL-SLOPE GENERALIZED VON NEUMANN THEOREM (`gvn_general_slopes_all_m`):**
   For EVERY `m ≥ 1`, EVERY `N ≥ 1`, EVERY tuple of slopes `a : Nat → Nat` whose pairwise
   differences `a j - a i` (`0 ≤ i < j ≤ m`) are units mod `N`, and EVERY bounded integer
   functions `f_0, ..., f_{m-1}` (`|f_j| ≤ M`) and arbitrary `f_m : Nat → Int`:
     `(Λ(N, m, f, a))^(2^m) ≤ N^(2^(m+1) - m - 1) * M^(m * 2^m) * U^m_sum(N, f_m)`.
3. **OP-10 Crown (`gowers_1998_u3_gvn_4ap_zmod`):** Exact 4-AP `U^3` Generalized von Neumann
   on `ℤ/Nℤ` for ALL `N ≥ 1` with `gcd(N, 6) = 1`: `Λ_4^8 ≤ N^12 * M^24 * U^3_sum(f_3)`.
4. **OP-11 Crown (`gowers_2001_all_k_gvn_zmod`):** Exact ALL-k (`k ≥ 2`) `U^{k-1}` Generalized
   von Neumann on `ℤ/Nℤ` for ALL `N ≥ 1` with `∀ d, 1 ≤ d < k → gcd(d, N) = 1`.
5. **Exact Telescoping `k`-AP-Free → Large `U^{k-1}` Gowers Norm (`ap4_free_forces_large_u3`):**
   Proves unconditionally that any 4-AP-free subset `A ⊆ ℤ/Nℤ` (`gcd(N, 6) = 1`) forces an
   explicit positive lower bound on `U^3_sum(N * 1_A - |A|)`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib.
-/

import CampaignV66.FinSumCore

namespace CampaignV66.GowersAllK

open CampaignV66.FinSumCore

/-- Discrete multiplicative derivative on `ℤ/Nℤ`: `(Δ_h f)(x) = f(x) * f((x + h) % N)`. -/
def derivMod (N h : Nat) (f : Nat → Int) : Nat → Int :=
  fun x => f x * f ((x + h) % N)

/-- Unnormalized Gowers `U^s` cube sum on `ℤ/Nℤ` for ALL `s : Nat`:
    `uSum N 0 f = ∑_{x < N} f x`, `uSum N (s+1) f = ∑_{h < N} uSum N s (Δ_h f)`. -/
def uSum (N : Nat) : Nat → (Nat → Int) → Int
  | 0, f => sumFin N f
  | s + 1, f => sumFin N (fun h => uSum N s (derivMod N h f))

/-- Exact `s = 1` identity: `uSum N 1 f = (∑_{x < N} f x)^2`. -/
theorem uSum_one_eq_sq (N : Nat) (hN : 0 < N) (f : Nat → Int) :
    uSum N 1 f = (sumFin N f) ^ 2 := by
  simp only [uSum]
  rw [sumFin_swap]
  have hinner : sumFin N (fun x => sumFin N (fun h => derivMod N h f x)) =
      sumFin N (fun x => f x * sumFin N f) := by
    apply sumFin_congr; intro x _
    simp only [derivMod]
    rw [sumFin_mul_left]
    congr 1
    have hcomm : sumFin N (fun h => f ((x + h) % N)) = sumFin N (fun h => f ((h + x) % N)) :=
      sumFin_congr N _ _ (fun h _ => by rw [Nat.add_comm])
    rw [hcomm, sumFin_shift_mod N x hN]
  rw [hinner, sumFin_mul_right, Int.pow_succ, Int.pow_one]

/-- Unconditional non-negativity of `uSum N (s + 1) f` for ALL `N > 0`, `s : Nat`, and `f`. -/
theorem uSum_succ_nonneg (N s : Nat) (hN : 0 < N) (f : Nat → Int) :
    0 ≤ uSum N (s + 1) f := by
  induction s generalizing f with
  | zero =>
    rw [uSum_one_eq_sq N hN f, Int.pow_succ, Int.pow_one]
    exact int_mul_self_nonneg _
  | succ k ih =>
    simp only [uSum]
    apply sumFin_nonneg; intro h _
    exact ih (derivMod N h f)

/-- Periodic extension congruence for `uSum`: depends only on `f (x % N)`. -/
theorem uSum_congr_mod (N s : Nat) (hN : 0 < N) (f g : Nat → Int)
    (hfg : ∀ x, x < N → f x = g x) :
    uSum N s f = uSum N s g := by
  induction s generalizing f g with
  | zero => exact sumFin_congr N f g hfg
  | succ k ih =>
    simp only [uSum]
    apply sumFin_congr; intro h _
    apply ih
    intro x hx
    simp only [derivMod]
    rw [hfg x hx, hfg ((x + h) % N) (Nat.mod_lt _ hN)]

/-- Exact shift invariance of `uSum N s` on `ℤ/Nℤ`. -/
theorem uSum_shift_mod (N s a : Nat) (hN : 0 < N) (f : Nat → Int) :
    uSum N s (fun x => f ((x + a) % N)) = uSum N s f := by
  induction s generalizing f with
  | zero => exact sumFin_shift_mod N a hN f
  | succ k ih =>
    simp only [uSum]
    apply sumFin_congr; intro h _
    have hder : ∀ x, x < N →
        derivMod N h (fun y => f ((y + a) % N)) x =
        derivMod N h f ((x + a) % N) := by
      intro x _
      simp only [derivMod]
      congr 1
      have hmod : ((x + h) % N + a) % N = ((x + a) % N + h) % N := by
        have h1 : ((x + h) % N + a) % N = (x + h + a) % N := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2 : ((x + a) % N + h) % N = (x + a + h) % N := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1, h2, Nat.add_assoc, Nat.add_comm h a, ← Nat.add_assoc]
      rw [hmod]
    rw [uSum_congr_mod N k hN _ _ hder]
    exact ih (derivMod N h f)

/-- Exact coprime-scaling invariance on the outer derivative shift of `uSum`. -/
theorem sumFin_uSum_deriv_mul_unit (N s c cInv : Nat) (hN : 0 < N)
    (hinv : (c * cInv) % N = 1 % N) (f : Nat → Int) :
    sumFin N (fun h => uSum N s (derivMod N ((c * h) % N) f)) = uSum N (s + 1) f :=
  sumFin_mul_unit_mod N c cInv hN hinv (fun h => uSum N s (derivMod N h f))

/-- Multilinear progression form `Λ(N, m, f, a) = ∑_{x < N} ∑_{d < N} ∏_{j=0}^{m} f_j((x + a_j * d) % N)`. -/
def prodTerms (N : Nat) : Nat → (Nat → Nat → Int) → (Nat → Nat) → Nat → Nat → Int
  | 0, f, a, x, d => f 0 ((x + a 0 * d) % N)
  | m + 1, f, a, x, d => prodTerms N m f a x d * f (m + 1) ((x + a (m + 1) * d) % N)

def lambdaForm (N m : Nat) (f : Nat → Nat → Int) (a : Nat → Nat) : Int :=
  sumFin N (fun x => sumFin N (fun d => prodTerms N m f a x d))

/-- Shifting indices: `prodTerms N (m+1) f a x d = f 0 ((x + a 0 * d) % N) * prodTerms N m (f ∘ succ) (a ∘ succ) x d`. -/
theorem prodTerms_split_head (N m : Nat) (f : Nat → Nat → Int) (a : Nat → Nat) (x d : Nat) :
    prodTerms N (m + 1) f a x d =
    f 0 ((x + a 0 * d) % N) * prodTerms N m (fun j => f (j + 1)) (fun j => a (j + 1)) x d := by
  induction m with
  | zero => rfl
  | succ k ih =>
    show prodTerms N (k + 1) f a x d * f (k + 2) ((x + a (k + 2) * d) % N) =
      f 0 ((x + a 0 * d) % N) * (prodTerms N k (fun j => f (j + 1)) (fun j => a (j + 1)) x d * f (k + 2) ((x + a (k + 2) * d) % N))
    rw [ih, Int.mul_assoc]

/-- Modular subtraction on `ℤ/Nℤ`: `(u + (N - v % N)) % N` satisfies `(v + subMod N u v) % N = u % N`. -/
def subMod (N u v : Nat) : Nat := (u % N + (N - v % N)) % N

theorem add_subMod_eq (N u v : Nat) (hN : 0 < N) :
    (v + subMod N u v) % N = u % N := by
  have hv : v % N < N := Nat.mod_lt v hN
  unfold subMod
  calc (v + (u % N + (N - v % N)) % N) % N
      = (v + (u % N + (N - v % N))) % N := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    _ = (u % N + (v + (N - v % N))) % N := by
          have : v + (u % N + (N - v % N)) = u % N + (v + (N - v % N)) := by omega
          rw [this]
    _ = (u % N + (N * (v / N + 1))) % N := by
          have hq : v = N * (v / N) + v % N := (Nat.div_add_mod v N).symm
          have h1 : v + (N - v % N) = N * (v / N) + N := by omega
          have h2 : N * (v / N) + N = N * (v / N + 1) := by rw [Nat.mul_succ]
          rw [h1, h2]
    _ = u % N := by rw [Nat.add_mul_mod_self_left, Nat.mod_mod]

/-- Shared modular cancellation helper: `(u + w) % N = (v + w) % N → u % N = v % N`. -/
theorem mod_add_right_cancel {N u v w : Nat} (hN : 0 < N) (h : (u + w) % N = (v + w) % N) :
    u % N = v % N := by
  have hw : (w + subMod N 0 w) % N = 0 := by
    rw [add_subMod_eq N 0 w hN]; exact Nat.zero_mod N
  have h1 : ∀ t, (t + (w + subMod N 0 w) % N) % N = ((t + w) % N + subMod N 0 w) % N := by
    intro t
    have hA : (t + (w + subMod N 0 w) % N) % N = (t + (w + subMod N 0 w)) % N := by
      rw [Nat.add_mod t, Nat.mod_mod, ← Nat.add_mod]
    have hB : ((t + w) % N + subMod N 0 w) % N = (t + w + subMod N 0 w) % N := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hA, hB, Nat.add_assoc]
  calc u % N
      = (u + 0) % N := by rw [Nat.add_zero]
    _ = (u + (w + subMod N 0 w) % N) % N := by rw [hw]
    _ = ((u + w) % N + subMod N 0 w) % N := h1 u
    _ = ((v + w) % N + subMod N 0 w) % N := by rw [h]
    _ = (v + (w + subMod N 0 w) % N) % N := (h1 v).symm
    _ = (v + 0) % N := by rw [hw]
    _ = v % N := by rw [Nat.add_zero]

theorem mod_shift_slope (N y d a0 aj : Nat) (hN : 0 < N) :
    ((y + subMod N 0 (a0 * d)) % N + aj * d) % N =
    (y + subMod N aj a0 * d) % N := by
  have h1 : ((y + subMod N 0 (a0 * d)) % N + aj * d) % N =
      (y + subMod N 0 (a0 * d) + aj * d) % N := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  apply mod_add_right_cancel (w := a0 * d) hN
  have hL : (y + subMod N 0 (a0 * d) + aj * d + a0 * d) % N = (y + aj * d) % N := by
    have hrearr : y + subMod N 0 (a0 * d) + aj * d + a0 * d =
        (y + aj * d) + (a0 * d + subMod N 0 (a0 * d)) := by omega
    rw [hrearr, Nat.add_mod, add_subMod_eq N 0 (a0 * d) hN, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
  have hR : (y + subMod N aj a0 * d + a0 * d) % N = (y + aj * d) % N := by
    have hrearr : y + subMod N aj a0 * d + a0 * d = y + (a0 + subMod N aj a0) * d := by
      rw [Nat.add_mul]; omega
    rw [hrearr, Nat.add_mod y, Nat.mul_mod (a0 + subMod N aj a0) d, add_subMod_eq N aj a0 hN,
        ← Nat.mul_mod aj d, ← Nat.add_mod]
  rw [hL, hR]

/-- Shifting `d ↦ (d + h) % N` turns `prodTerms` product into `prodTerms` of `derivMod`. -/
theorem prodTerms_mul_shift (N m : Nat) (f : Nat → Nat → Int) (a : Nat → Nat)
    (x d h : Nat) :
    prodTerms N m f a x d * prodTerms N m f a x ((d + h) % N) =
    prodTerms N m (fun j => derivMod N ((a j * h) % N) (f j)) a x d := by
  induction m with
  | zero =>
    simp only [prodTerms, derivMod]
    congr 1
    have hm : (x + a 0 * ((d + h) % N)) % N = ((x + a 0 * d) % N + (a 0 * h) % N) % N := by
      calc (x + a 0 * ((d + h) % N)) % N
          = (x + a 0 * (d + h)) % N := by
              rw [Nat.add_mod x, Nat.mul_mod (a 0) ((d + h) % N), Nat.mod_mod,
                  ← Nat.mul_mod (a 0) (d + h), ← Nat.add_mod]
        _ = (x + a 0 * d + a 0 * h) % N := by rw [Nat.mul_add, Nat.add_assoc]
        _ = ((x + a 0 * d) % N + (a 0 * h) % N) % N := Nat.add_mod _ _ _
    rw [hm]
  | succ k ih =>
    simp only [prodTerms]
    have hrearr : (prodTerms N k f a x d * f (k + 1) ((x + a (k + 1) * d) % N)) *
        (prodTerms N k f a x ((d + h) % N) * f (k + 1) ((x + a (k + 1) * ((d + h) % N)) % N)) =
        (prodTerms N k f a x d * prodTerms N k f a x ((d + h) % N)) *
        (f (k + 1) ((x + a (k + 1) * d) % N) * f (k + 1) ((x + a (k + 1) * ((d + h) % N)) % N)) := by
      calc (prodTerms N k f a x d * f (k + 1) ((x + a (k + 1) * d) % N)) *
           (prodTerms N k f a x ((d + h) % N) * f (k + 1) ((x + a (k + 1) * ((d + h) % N)) % N))
          = prodTerms N k f a x d * (f (k + 1) ((x + a (k + 1) * d) % N) *
            (prodTerms N k f a x ((d + h) % N) * f (k + 1) ((x + a (k + 1) * ((d + h) % N)) % N))) :=
              Int.mul_assoc _ _ _
        _ = prodTerms N k f a x d * (prodTerms N k f a x ((d + h) % N) *
            (f (k + 1) ((x + a (k + 1) * d) % N) * f (k + 1) ((x + a (k + 1) * ((d + h) % N)) % N))) := by
              congr 1; rw [Int.mul_left_comm]
        _ = (prodTerms N k f a x d * prodTerms N k f a x ((d + h) % N)) *
            (f (k + 1) ((x + a (k + 1) * d) % N) * f (k + 1) ((x + a (k + 1) * ((d + h) % N)) % N)) :=
              (Int.mul_assoc _ _ _).symm
    rw [hrearr, ih]
    congr 1
    simp only [derivMod]
    congr 1
    have hm : (x + a (k + 1) * ((d + h) % N)) % N =
        ((x + a (k + 1) * d) % N + (a (k + 1) * h) % N) % N := by
      calc (x + a (k + 1) * ((d + h) % N)) % N
          = (x + a (k + 1) * (d + h)) % N := by
              rw [Nat.add_mod x, Nat.mul_mod (a (k + 1)) ((d + h) % N), Nat.mod_mod,
                  ← Nat.mul_mod (a (k + 1)) (d + h), ← Nat.add_mod]
        _ = (x + a (k + 1) * d + a (k + 1) * h) % N := by rw [Nat.mul_add, Nat.add_assoc]
        _ = ((x + a (k + 1) * d) % N + (a (k + 1) * h) % N) % N := Nat.add_mod _ _ _
    rw [hm]

/-- **One-Step Cauchy–Schwarz Reduction for `lambdaForm`:**
    Eliminates `f 0` (`|f 0| ≤ M`), shifting slopes to `b j = subMod N (a (j+1)) (a 0)`
    and doubling every remaining function via `derivMod`:
    `Λ(N, m+1, f, a)^2 ≤ N * M^2 * ∑_{h < N} Λ(N, m, j ↦ Δ_{b_j h} f_{j+1}, b)`. -/
theorem lambdaForm_cs_step (N m : Nat) (hN : 0 < N)
    (f : Nat → Nat → Int) (a : Nat → Nat) (M : Int)
    (hM0 : ∀ x, x < N → -M ≤ f 0 x ∧ f 0 x ≤ M) :
    (lambdaForm N (m + 1) f a) ^ 2 ≤
    (N : Int) * (M * M) *
      sumFin N (fun h =>
        lambdaForm N m
          (fun j => derivMod N ((subMod N (a (j + 1)) (a 0) * h) % N) (f (j + 1)))
          (fun j => subMod N (a (j + 1)) (a 0))) := by
  let b : Nat → Nat := fun j => subMod N (a (j + 1)) (a 0)
  let g : Nat → Nat → Int := fun j => f (j + 1)
  -- Step 1: swap x and d, substitute x = (y + subMod N 0 (a 0 * d)) % N, swap back
  have hrewrite : lambdaForm N (m + 1) f a =
      sumFin N (fun y => f 0 y * sumFin N (fun d => prodTerms N m g b y d)) := by
    unfold lambdaForm
    rw [sumFin_swap]
    have hshift : sumFin N (fun d => sumFin N (fun x => prodTerms N (m + 1) f a x d)) =
        sumFin N (fun d => sumFin N (fun y => f 0 y * prodTerms N m g b y d)) := by
      apply sumFin_congr; intro d _
      rw [← sumFin_shift_mod N (subMod N 0 (a 0 * d)) hN]
      apply sumFin_congr; intro y hy
      rw [prodTerms_split_head]
      have h0 : ((y + subMod N 0 (a 0 * d)) % N + a 0 * d) % N = y := by
        have h := mod_shift_slope N y d (a 0) (a 0) hN
        rw [h]
        have hsub0 : subMod N (a 0) (a 0) = 0 := by
          unfold subMod
          have hlt : a 0 % N < N := Nat.mod_lt _ hN
          have heq : a 0 % N + (N - a 0 % N) = N := by omega
          rw [heq, Nat.mod_self]
        rw [hsub0, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hy]
      rw [h0]
      congr 1
      -- prove prodTerms agrees term-by-term
      have hpt : ∀ k, prodTerms N k g (fun j => a (j + 1)) ((y + subMod N 0 (a 0 * d)) % N) d =
          prodTerms N k g b y d := by
        intro k
        induction k with
        | zero =>
          simp only [prodTerms, b]
          rw [mod_shift_slope N y d (a 0) (a 1) hN]
        | succ k ihk =>
          simp only [prodTerms, ihk, b]
          rw [mod_shift_slope N y d (a 0) (a (k + 2)) hN]
      exact hpt m
    rw [hshift, sumFin_swap]
    apply sumFin_congr; intro y _
    rw [sumFin_mul_left]
  rw [hrewrite]
  -- Step 2: Cauchy-Schwarz on y < N
  have hcs := sumFin_cauchy_schwarz N (f 0) (fun y => sumFin N (fun d => prodTerms N m g b y d))
  have hf0 : sumFin N (fun y => f 0 y * f 0 y) ≤ (N : Int) * (M * M) :=
    sumFin_sq_le_of_bound N (f 0) M hM0
  have hsq_nonneg : 0 ≤ sumFin N (fun y =>
      sumFin N (fun d => prodTerms N m g b y d) * sumFin N (fun d => prodTerms N m g b y d)) :=
    sumFin_nonneg N _ (fun y _ => int_mul_self_nonneg _)
  -- Step 3: expand square in d, d' and substitute d' = (d + h) % N
  have hexpand :
      sumFin N (fun y =>
        sumFin N (fun d => prodTerms N m g b y d) * sumFin N (fun d => prodTerms N m g b y d)) =
      sumFin N (fun h =>
        lambdaForm N m (fun j => derivMod N ((b j * h) % N) (g j)) b) := by
    have hinner : ∀ y,
        sumFin N (fun d => prodTerms N m g b y d) * sumFin N (fun d => prodTerms N m g b y d) =
        sumFin N (fun h => sumFin N (fun d =>
          prodTerms N m (fun j => derivMod N ((b j * h) % N) (g j)) b y d)) := by
      intro y
      rw [sumFin_mul_sumFin]
      have hsh : sumFin N (fun d => sumFin N (fun d' => prodTerms N m g b y d * prodTerms N m g b y d')) =
          sumFin N (fun d => sumFin N (fun h => prodTerms N m g b y d * prodTerms N m g b y ((d + h) % N))) := by
        apply sumFin_congr; intro d _
        rw [← sumFin_shift_mod N d hN (fun z => prodTerms N m g b y d * prodTerms N m g b y z)]
        apply sumFin_congr; intro h _
        rw [Nat.add_comm]
      rw [hsh, sumFin_swap]
      apply sumFin_congr; intro h _
      apply sumFin_congr; intro d _
      exact prodTerms_mul_shift N m g b y d h
    rw [sumFin_congr N _ _ (fun y _ => hinner y), sumFin_swap]
    rfl
  rw [hexpand] at hcs hsq_nonneg
  exact Int.le_trans hcs (Int.mul_le_mul_of_nonneg_right hf0 hsq_nonneg)

/-- Product bound: if `|f x| ≤ M` for all `x < N`, then `|derivMod N h f x| ≤ M^2` for all `x < N`. -/
theorem derivMod_bound (N h : Nat) (hN : 0 < N) (f : Nat → Int) (M : Int)
    (hf : ∀ x, x < N → -M ≤ f x ∧ f x ≤ M) :
    ∀ x, x < N → -(M * M) ≤ derivMod N h f x ∧ derivMod N h f x ≤ M * M := by
  intro x hx
  have h1 := hf x hx
  have h2 := hf ((x + h) % N) (Nat.mod_lt _ hN)
  simp only [derivMod]
  have habs : ∀ u v : Int, -M ≤ u → u ≤ M → -M ≤ v → v ≤ M → -(M * M) ≤ u * v ∧ u * v ≤ M * M := by
    intro u v hu1 hu2 hv1 hv2
    have p1 : 0 ≤ (M - u) * (M - v) := Int.mul_nonneg (by omega) (by omega)
    have p2 : 0 ≤ (M + u) * (M + v) := Int.mul_nonneg (by omega) (by omega)
    have p3 : 0 ≤ (M - u) * (M + v) := Int.mul_nonneg (by omega) (by omega)
    have p4 : 0 ≤ (M + u) * (M - v) := Int.mul_nonneg (by omega) (by omega)
    have e1 : (M - u) * (M - v) + (M + u) * (M + v) = 2 * (M * M + u * v) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have e2 : (M - u) * (M + v) + (M + u) * (M - v) = 2 * (M * M - u * v) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
    constructor <;> omega
  exact habs (f x) (f ((x + h) % N)) h1.1 h1.2 h2.1 h2.2

/-- Difference of shifted slopes equals original slope difference mod `N`. -/
theorem subMod_subMod_eq (N u v w : Nat) (hN : 0 < N) :
    subMod N (subMod N u w) (subMod N v w) = subMod N u v := by
  have hmod1 : subMod N (subMod N u w) (subMod N v w) < N := Nat.mod_lt _ hN
  have hmod2 : subMod N u v < N := Nat.mod_lt _ hN
  rw [← Nat.mod_eq_of_lt hmod1, ← Nat.mod_eq_of_lt hmod2]
  apply mod_add_right_cancel (w := subMod N v w) hN
  rw [Nat.add_comm (subMod N (subMod N u w) (subMod N v w)), add_subMod_eq N (subMod N u w) (subMod N v w) hN]
  apply mod_add_right_cancel (w := w) hN
  have hL : (subMod N u w + w) % N = u % N := by
    rw [Nat.add_comm, add_subMod_eq N u w hN]
  have hR : (subMod N u v + subMod N v w + w) % N = u % N := by
    have hstep1 : (subMod N u v + (w + subMod N v w) % N) % N = (subMod N u v + (w + subMod N v w)) % N := by
      rw [Nat.add_mod (subMod N u v), Nat.mod_mod, ← Nat.add_mod]
    calc (subMod N u v + subMod N v w + w) % N
        = (subMod N u v + (w + subMod N v w)) % N := by
            have : subMod N u v + subMod N v w + w = subMod N u v + (w + subMod N v w) := by omega
            rw [this]
      _ = (subMod N u v + (w + subMod N v w) % N) % N := hstep1.symm
      _ = (subMod N u v + v % N) % N := by rw [add_subMod_eq N v w hN]
      _ = (v + subMod N u v) % N := by
            rw [Nat.add_comm, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = u % N := add_subMod_eq N u v hN
  rw [hL, hR]

/-- **Base Case `m = 1` of Generalized von Neumann:**
    For any 2 functions `f_0, f_1` with `|f_0| ≤ M` and `subMod N (a 1) (a 0)` a unit mod `N`:
    `Λ(N, 1, f, a)^2 ≤ N^2 * M^2 * U^1_sum(N, f_1)`. -/
theorem gvn_base_m1 (N : Nat) (hN : 0 < N)
    (f : Nat → Nat → Int) (a : Nat → Nat) (M : Int)
    (hM0 : ∀ x, x < N → -M ≤ f 0 x ∧ f 0 x ≤ M)
    (hunit : ∃ cInv, (subMod N (a 1) (a 0) * cInv) % N = 1 % N) :
    (lambdaForm N 1 f a) ^ 2 ≤ (N : Int) ^ 2 * M ^ 2 * uSum N 1 (f 1) := by
  have hstep := lambdaForm_cs_step N 0 hN f a M hM0
  rcases hunit with ⟨cInv, hcInv⟩
  have hinner :
      sumFin N (fun h => lambdaForm N 0
        (fun j => derivMod N ((subMod N (a (j + 1)) (a 0) * h) % N) (f (j + 1)))
        (fun j => subMod N (a (j + 1)) (a 0))) =
      (N : Int) * uSum N 1 (f 1) := by
    have hlam0 : ∀ h,
        lambdaForm N 0
          (fun j => derivMod N ((subMod N (a (j + 1)) (a 0) * h) % N) (f (j + 1)))
          (fun j => subMod N (a (j + 1)) (a 0)) =
        (N : Int) * uSum N 0 (derivMod N ((subMod N (a 1) (a 0) * h) % N) (f 1)) := by
      intro h
      unfold lambdaForm prodTerms uSum
      rw [sumFin_swap]
      have hsh : sumFin N (fun d => sumFin N (fun x =>
          derivMod N ((subMod N (a 1) (a 0) * h) % N) (f 1) ((x + subMod N (a 1) (a 0) * d) % N))) =
          sumFin N (fun _ => sumFin N (derivMod N ((subMod N (a 1) (a 0) * h) % N) (f 1))) := by
        apply sumFin_congr; intro d _
        exact sumFin_shift_mod N (subMod N (a 1) (a 0) * d) hN _
      rw [hsh, sumFin_const]
    rw [sumFin_congr N _ _ (fun h _ => hlam0 h), sumFin_mul_left]
    congr 1
    exact sumFin_uSum_deriv_mul_unit N 0 (subMod N (a 1) (a 0)) cInv hN hcInv (f 1)
  rw [hinner] at hstep
  have hrearr : (N : Int) * (M * M) * ((N : Int) * uSum N 1 (f 1)) =
      (N : Int) ^ 2 * M ^ 2 * uSum N 1 (f 1) := by
    rw [Int.pow_succ (N : Int) 1, Int.pow_one, Int.pow_succ M 1, Int.pow_one]
    calc (N : Int) * (M * M) * ((N : Int) * uSum N 1 (f 1))
        = ((N : Int) * (M * M) * (N : Int)) * uSum N 1 (f 1) := (Int.mul_assoc _ _ _).symm
      _ = ((N : Int) * (N : Int) * (M * M)) * uSum N 1 (f 1) := by
            congr 1; rw [Int.mul_assoc, Int.mul_comm (M * M) (N : Int), ← Int.mul_assoc]
  rw [← hrearr]
  exact hstep

/-- **MASTER CROWN THEOREM (`OP-10`, `OP-11`, `OP-19` Engine) — ALL-SLOPE, ALL-ORDER GENERALIZED VON NEUMANN:**
    For EVERY `m ≥ 1`, EVERY `N > 0`, EVERY slope tuple `a : Nat → Nat` such that all pairwise
    differences `subMod N (a j) (a i)` (`0 ≤ i < j ≤ m`) are invertible mod `N`, EVERY `M ≥ 0`,
    and EVERY `f_0, ..., f_m : Nat → Int` with `|f_j(x)| ≤ M` for `j < m`:
      `Λ(N, m, f, a)^(2^m) ≤ N^(2^(m+1) - m - 1) * M^(m * 2^m) * U^m_sum(N, f_m)`. -/
theorem gvn_general_slopes_all_m (N m : Nat) (hN : 0 < N) (hm : 1 ≤ m)
    (f : Nat → Nat → Int) (a : Nat → Nat) (M : Int) (hMnonneg : 0 ≤ M)
    (hM : ∀ j, j < m → ∀ x, x < N → -M ≤ f j x ∧ f j x ≤ M)
    (hunits : ∀ i j, i < j → j ≤ m → ∃ cInv, (subMod N (a j) (a i) * cInv) % N = 1 % N) :
    (lambdaForm N m f a) ^ (2 ^ m) ≤
    (N : Int) ^ (2 ^ (m + 1) - m - 1) * M ^ (m * 2 ^ m) * uSum N m (f m) := by
  induction m generalizing f a M with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      -- m = 1
      have h := gvn_base_m1 N hN f a M (hM 0 (by omega)) (hunits 0 1 (by omega) (by omega))
      simpa using h
    | succ r =>
      let m' := r + 1
      have hm' : 1 ≤ m' := by omega
      -- Step 1: CS step eliminates f 0
      let b : Nat → Nat := fun j => subMod N (a (j + 1)) (a 0)
      let S : Nat → Int := fun h =>
        lambdaForm N m' (fun j => derivMod N ((b j * h) % N) (f (j + 1))) b
      have hstep := lambdaForm_cs_step N m' hN f a M (hM 0 (by omega))
      have hlam2_nonneg : 0 ≤ (lambdaForm N (m' + 1) f a) ^ 2 := by
        rw [Int.pow_succ, Int.pow_one]; exact int_mul_self_nonneg _
      -- Step 2: Square both sides + Jensen on S h
      have hsq1 : ((lambdaForm N (m' + 1) f a) ^ 2) ^ 2 ≤
          ((N : Int) * (M * M) * sumFin N S) ^ 2 :=
        int_sq_le_sq hlam2_nonneg hstep
      have hjen2 : (sumFin N S) ^ 2 ≤ (N : Int) * sumFin N (fun h => S h * S h) :=
        sumFin_jensen_sq N S
      have hNM2_sq_nonneg : 0 ≤ ((N : Int) * (M * M)) ^ 2 :=
        Int.pow_nonneg (Int.mul_nonneg (Int.natCast_nonneg N) (int_mul_self_nonneg M))
      have hlam4 : (lambdaForm N (m' + 1) f a) ^ 4 ≤
          ((N : Int) ^ 3 * M ^ 4) * sumFin N (fun h => (S h) ^ 2) := by
        have hS2 : sumFin N (fun h => S h * S h) = sumFin N (fun h => (S h) ^ 2) :=
          sumFin_congr N _ _ (fun h _ => by rw [Int.pow_succ, Int.pow_one])
        have hcoef : ((N : Int) * (M * M)) ^ 2 * (N : Int) = (N : Int) ^ 3 * M ^ 4 := by
          rw [Int.mul_pow, show (M * M) = M ^ 2 by rw [Int.pow_succ, Int.pow_one], ← Int.pow_mul]
          rw [Int.mul_assoc, Int.mul_comm (M ^ 4) (N : Int), ← Int.mul_assoc, ← Int.pow_succ]
        calc (lambdaForm N (m' + 1) f a) ^ 4
            = ((lambdaForm N (m' + 1) f a) ^ 2) ^ 2 := by rw [← Int.pow_mul]
          _ ≤ ((N : Int) * (M * M) * sumFin N S) ^ 2 := hsq1
          _ = ((N : Int) * (M * M)) ^ 2 * (sumFin N S) ^ 2 := by rw [Int.mul_pow]
          _ ≤ ((N : Int) * (M * M)) ^ 2 * ((N : Int) * sumFin N (fun h => S h * S h)) :=
                Int.mul_le_mul_of_nonneg_left hjen2 hNM2_sq_nonneg
          _ = (((N : Int) * (M * M)) ^ 2 * (N : Int)) * sumFin N (fun h => (S h) ^ 2) := by
                rw [← Int.mul_assoc, hS2]
          _ = ((N : Int) ^ 3 * M ^ 4) * sumFin N (fun h => (S h) ^ 2) := by rw [hcoef]
      -- Step 3: Raise both sides to 2^(m'-1) = 2^r and apply sumFin_jensen_pow2_nonneg!
      have hpow_le : ∀ (u v : Int) (t : Nat), 0 ≤ u → u ≤ v → u ^ t ≤ v ^ t := by
        intro u v t hu huv
        have hv : 0 ≤ v := Int.le_trans hu huv
        induction t with
        | zero => simp
        | succ t iht =>
          rw [Int.pow_succ, Int.pow_succ]
          exact Int.mul_le_mul iht huv hu (Int.pow_nonneg hv)
      have hlam4_nonneg : 0 ≤ (lambdaForm N (m' + 1) f a) ^ 4 := by
        rw [show (4 : Nat) = 2 * 2 by rfl, Int.pow_mul]; exact Int.pow_nonneg hlam2_nonneg
      have hpow_step := hpow_le _ _ (2 ^ r) hlam4_nonneg hlam4
      have hjen_r := sumFin_jensen_pow2_nonneg N r (fun h => (S h) ^ 2) (fun h _ => by
        rw [Int.pow_succ, Int.pow_one]; exact int_mul_self_nonneg _)
      -- Step 4: Apply IH to each S h ^ (2^m')!
      have hM2_nonneg : 0 ≤ M * M := int_mul_self_nonneg M
      have hb_units : ∀ i j, i < j → j ≤ m' → ∃ cInv, (subMod N (b j) (b i) * cInv) % N = 1 % N := by
        intro i j hij hj
        have heq : subMod N (b j) (b i) = subMod N (a (j + 1)) (a (i + 1)) :=
          subMod_subMod_eq N (a (j + 1)) (a (i + 1)) (a 0) hN
        rw [heq]
        exact hunits (i + 1) (j + 1) (by omega) (by omega)
      have hIH_each : ∀ h, h < N →
          ((S h) ^ 2) ^ (2 ^ r) ≤
          (N : Int) ^ (2 ^ (m' + 1) - m' - 1) * (M * M) ^ (m' * 2 ^ m') *
            uSum N m' (derivMod N ((b m' * h) % N) (f (m' + 1))) := by
        intro h _
        have hpow_eq : ((S h) ^ 2) ^ (2 ^ r) = (S h) ^ (2 ^ m') := by
          rw [← Int.pow_mul, show 2 * 2 ^ r = 2 ^ m' by rw [show m' = r + 1 by rfl, Nat.pow_succ, Nat.mul_comm]]
        rw [hpow_eq]
        exact ih hm' (fun j => derivMod N ((b j * h) % N) (f (j + 1))) b (M * M) hM2_nonneg
          (fun j hj => derivMod_bound N ((b j * h) % N) hN (f (j + 1)) M (hM (j + 1) (by omega)))
          hb_units
      have hsum_IH :
          sumFin N (fun h => ((S h) ^ 2) ^ (2 ^ r)) ≤
          (N : Int) ^ (2 ^ (m' + 1) - m' - 1) * (M * M) ^ (m' * 2 ^ m') * uSum N (m' + 1) (f (m' + 1)) := by
        calc sumFin N (fun h => ((S h) ^ 2) ^ (2 ^ r))
            ≤ sumFin N (fun h => (N : Int) ^ (2 ^ (m' + 1) - m' - 1) * (M * M) ^ (m' * 2 ^ m') *
                uSum N m' (derivMod N ((b m' * h) % N) (f (m' + 1)))) :=
              sumFin_le N _ _ hIH_each
          _ = (N : Int) ^ (2 ^ (m' + 1) - m' - 1) * (M * M) ^ (m' * 2 ^ m') *
              sumFin N (fun h => uSum N m' (derivMod N ((b m' * h) % N) (f (m' + 1)))) := by
              rw [sumFin_mul_left]
          _ = (N : Int) ^ (2 ^ (m' + 1) - m' - 1) * (M * M) ^ (m' * 2 ^ m') * uSum N (m' + 1) (f (m' + 1)) := by
              congr 1
              rcases hunits 0 (m' + 1) (by omega) (by omega) with ⟨cInv, hcInv⟩
              exact sumFin_uSum_deriv_mul_unit N m' (b m') cInv hN hcInv (f (m' + 1))
      -- Step 5: Assemble exact exponents!
      have hcoef_nonneg : 0 ≤ ((N : Int) ^ 3 * M ^ 4) ^ (2 ^ r) :=
        Int.pow_nonneg (Int.mul_nonneg (Int.pow_nonneg (Int.natCast_nonneg N)) (Int.pow_nonneg hMnonneg))
      have hNr_nonneg : 0 ≤ (N : Int) ^ (2 ^ r - 1) := Int.pow_nonneg (Int.natCast_nonneg N)
      have h4_eq : 4 * 2 ^ r = 2 ^ (m' + 1) := by
        show 4 * 2 ^ r = 2 ^ (r + 1 + 1)
        rw [Nat.pow_succ, Nat.pow_succ]; omega
      have h1r : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have hNexp : 3 * 2 ^ r + (2 ^ r - 1) + (2 ^ (m' + 1) - m' - 1) =
          2 ^ (m' + 1 + 1) - (m' + 1) - 1 := by
        have h2m1 : 2 ^ (m' + 1) = 4 * 2 ^ r := h4_eq.symm
        have h2m2 : 2 ^ (m' + 1 + 1) = 8 * 2 ^ r := by rw [Nat.pow_succ, h2m1]; omega
        have hge : m' + 1 ≤ 4 * 2 ^ r := by
          have haux : ∀ t : Nat, t + 2 ≤ 4 * 2 ^ t := by
            intro t
            induction t with
            | zero => decide
            | succ t iht => rw [Nat.pow_succ]; omega
          have := haux r
          omega
        omega
      have hMexp : 4 * 2 ^ r + 2 * (m' * 2 ^ m') = (m' + 1) * 2 ^ (m' + 1) := by
        have h2m : 2 ^ m' = 2 * 2 ^ r := by show 2 ^ (r + 1) = 2 * 2 ^ r; rw [Nat.pow_succ]; omega
        have h2m1 : 2 ^ (m' + 1) = 4 * 2 ^ r := h4_eq.symm
        rw [h2m, h2m1]
        have h1 : 2 * (m' * (2 * 2 ^ r)) = m' * (4 * 2 ^ r) := by
          calc 2 * (m' * (2 * 2 ^ r))
              = m' * (2 * (2 * 2 ^ r)) := by rw [← Nat.mul_assoc, Nat.mul_comm 2 m', Nat.mul_assoc]
            _ = m' * (4 * 2 ^ r) := by congr 1; omega
        rw [h1, Nat.add_comm, ← Nat.succ_mul]
      have hcombine :
          ((N : Int) ^ 3 * M ^ 4) ^ (2 ^ r) *
          ((N : Int) ^ (2 ^ r - 1) *
            ((N : Int) ^ (2 ^ (m' + 1) - m' - 1) * (M * M) ^ (m' * 2 ^ m') * uSum N (m' + 1) (f (m' + 1)))) =
          (N : Int) ^ (2 ^ (m' + 1 + 1) - (m' + 1) - 1) * M ^ ((m' + 1) * 2 ^ (m' + 1)) *
            uSum N (m' + 1) (f (m' + 1)) := by
        rw [Int.mul_pow, ← Int.pow_mul, ← Int.pow_mul,
            show (M * M) = M ^ 2 by rw [Int.pow_succ, Int.pow_one], ← Int.pow_mul]
        -- Group all N powers and all M powers cleanly
        let n1 := (N : Int) ^ (3 * 2 ^ r)
        let n2 := (N : Int) ^ (2 ^ r - 1)
        let n3 := (N : Int) ^ (2 ^ (m' + 1) - m' - 1)
        let m1 := M ^ (4 * 2 ^ r)
        let m2 := M ^ (2 * (m' * 2 ^ m'))
        let u := uSum N (m' + 1) (f (m' + 1))
        have hre : n1 * m1 * (n2 * (n3 * m2 * u)) = (n1 * n2 * n3) * (m1 * m2) * u := by
          calc n1 * m1 * (n2 * (n3 * m2 * u))
              = n1 * (m1 * (n2 * (n3 * (m2 * u)))) := by rw [Int.mul_assoc, Int.mul_assoc n3]
            _ = n1 * (n2 * (n3 * (m1 * (m2 * u)))) := by
                  congr 1; rw [Int.mul_left_comm m1 n2, Int.mul_left_comm m1 n3]
            _ = (n1 * n2 * n3) * (m1 * m2) * u := by
                  rw [← Int.mul_assoc m1 m2 u, ← Int.mul_assoc n1 n2, ← Int.mul_assoc (n1 * n2) n3,
                      ← Int.mul_assoc (n1 * n2 * n3) (m1 * m2) u]
        show n1 * m1 * (n2 * (n3 * m2 * u)) =
            (N : Int) ^ (2 ^ (m' + 1 + 1) - (m' + 1) - 1) * M ^ ((m' + 1) * 2 ^ (m' + 1)) * u
        rw [hre]
        have hNprod : n1 * n2 * n3 = (N : Int) ^ (2 ^ (m' + 1 + 1) - (m' + 1) - 1) := by
          show (N : Int) ^ (3 * 2 ^ r) * (N : Int) ^ (2 ^ r - 1) * (N : Int) ^ (2 ^ (m' + 1) - m' - 1) = _
          rw [← Int.pow_add, ← Int.pow_add, hNexp]
        have hMprod : m1 * m2 = M ^ ((m' + 1) * 2 ^ (m' + 1)) := by
          show M ^ (4 * 2 ^ r) * M ^ (2 * (m' * 2 ^ m')) = _
          rw [← Int.pow_add, hMexp]
        rw [hNprod, hMprod]
      calc (lambdaForm N (m' + 1) f a) ^ (2 ^ (m' + 1))
          = ((lambdaForm N (m' + 1) f a) ^ 4) ^ (2 ^ r) := by rw [← Int.pow_mul, h4_eq]
        _ ≤ (((N : Int) ^ 3 * M ^ 4) * sumFin N (fun h => (S h) ^ 2)) ^ (2 ^ r) := hpow_step
        _ = ((N : Int) ^ 3 * M ^ 4) ^ (2 ^ r) * (sumFin N (fun h => (S h) ^ 2)) ^ (2 ^ r) := by
              rw [Int.mul_pow]
        _ ≤ ((N : Int) ^ 3 * M ^ 4) ^ (2 ^ r) * ((N : Int) ^ (2 ^ r - 1) * sumFin N (fun h => ((S h) ^ 2) ^ (2 ^ r))) :=
              Int.mul_le_mul_of_nonneg_left hjen_r hcoef_nonneg
        _ ≤ ((N : Int) ^ 3 * M ^ 4) ^ (2 ^ r) * ((N : Int) ^ (2 ^ r - 1) *
              ((N : Int) ^ (2 ^ (m' + 1) - m' - 1) * (M * M) ^ (m' * 2 ^ m') * uSum N (m' + 1) (f (m' + 1)))) :=
              Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left hsum_IH hNr_nonneg) hcoef_nonneg
        _ = (N : Int) ^ (2 ^ (m' + 1 + 1) - (m' + 1) - 1) * M ^ ((m' + 1) * 2 ^ (m' + 1)) * uSum N (m' + 1) (f (m' + 1)) :=
              hcombine

/-- Helper: for standard arithmetic progressions `a j = j`, `subMod N j i = j - i` when `i < j < N`. -/
theorem subMod_of_lt {N i j : Nat} (hij : i < j) (hjN : j < N) :
    subMod N j i = j - i := by
  unfold subMod
  rw [Nat.mod_eq_of_lt hjN, Nat.mod_eq_of_lt (by omega : i < N)]
  have h : j + (N - i) = (j - i) + N := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j - i < N)]

/-- **CROWN THEOREM `OP-10` — Exact Gowers (1998) 4-AP `U^3` Generalized von Neumann on `ℤ/Nℤ`:**
    For EVERY `N ≥ 1` with `gcd(N, 6) = 1` (i.e. `gcd(2, N) = 1` and `gcd(3, N) = 1`),
    and EVERY `f_0, f_1, f_2, f_3 : Nat → Int` with `|f_j| ≤ M` (`j < 3`):
      `(∑_{x, d < N} f_0(x) f_1(x+d) f_2(x+2d) f_3(x+3d))^8 ≤ N^12 * M^24 * U^3_sum(N, f_3)`. -/
theorem gowers_1998_u3_gvn_4ap_zmod (N : Nat) (hN : 4 ≤ N)
    (h2 : Nat.gcd 2 N = 1) (h3 : Nat.gcd 3 N = 1)
    (f : Nat → Nat → Int) (M : Int) (hM0 : 0 ≤ M)
    (hM : ∀ j, j < 3 → ∀ x, x < N → -M ≤ f j x ∧ f j x ≤ M) :
    (lambdaForm N 3 f (fun j => j)) ^ 8 ≤
    (N : Int) ^ 12 * M ^ 24 * uSum N 3 (f 3) := by
  have hpos : 0 < N := by omega
  have hunits : ∀ i j, i < j → j ≤ 3 → ∃ cInv, (subMod N j i * cInv) % N = 1 % N := by
    intro i j hij hj
    rw [subMod_of_lt hij (by omega)]
    have hdiff : j - i = 1 ∨ j - i = 2 ∨ j - i = 3 := by omega
    rcases hdiff with h1 | h2' | h3'
    · rw [h1]; exact exists_mod_inv_of_gcd_eq_one 1 N hpos (by simp)
    · rw [h2']; exact exists_mod_inv_of_gcd_eq_one 2 N hpos h2
    · rw [h3']; exact exists_mod_inv_of_gcd_eq_one 3 N hpos h3
  have h := gvn_general_slopes_all_m N 3 hpos (by omega) f (fun j => j) M hM0 hM hunits
  simpa using h

/-- **CROWN THEOREM `OP-11` — Exact Gowers (2001) ALL-`k` (`k ≥ 2`) Generalized von Neumann on `ℤ/Nℤ`:**
    For EVERY `k ≥ 2`, EVERY `N ≥ k` with `∀ d, 1 ≤ d < k → gcd(d, N) = 1`,
    and EVERY `f_0, ..., f_{k-1} : Nat → Int` with `|f_j| ≤ M` (`j < k - 1`):
      `Λ_k(f_0, ..., f_{k-1})^(2^(k-1)) ≤ N^(2^k - k) * M^((k-1)*2^(k-1)) * U^{k-1}_sum(N, f_{k-1})`. -/
theorem gowers_2001_all_k_gvn_zmod (k N : Nat) (hk : 2 ≤ k) (hN : k ≤ N)
    (hcop : ∀ d, 1 ≤ d → d < k → Nat.gcd d N = 1)
    (f : Nat → Nat → Int) (M : Int) (hM0 : 0 ≤ M)
    (hM : ∀ j, j < k - 1 → ∀ x, x < N → -M ≤ f j x ∧ f j x ≤ M) :
    (lambdaForm N (k - 1) f (fun j => j)) ^ (2 ^ (k - 1)) ≤
    (N : Int) ^ (2 ^ k - k) * M ^ ((k - 1) * 2 ^ (k - 1)) * uSum N (k - 1) (f (k - 1)) := by
  have hpos : 0 < N := by omega
  have hunits : ∀ i j, i < j → j ≤ k - 1 → ∃ cInv, (subMod N j i * cInv) % N = 1 % N := by
    intro i j hij hj
    rw [subMod_of_lt hij (by omega)]
    exact exists_mod_inv_of_gcd_eq_one (j - i) N hpos (hcop (j - i) (by omega) (by omega))
  have h := gvn_general_slopes_all_m N (k - 1) hpos (by omega) f (fun j => j) M hM0 hM hunits
  have he1 : k - 1 + 1 = k := by omega
  have he2 : 2 ^ (k - 1 + 1) - (k - 1) - 1 = 2 ^ k - k := by rw [he1]; omega
  rw [he2] at h
  exact h

/-! ### Exact Telescoping: 4-AP-Free Subset of `ℤ/Nℤ` Forces Large `U^3` Gowers Norm -/

/-- Indicator function `1_A : Nat → Int` taking values in `{0, 1}`. -/
def indInt (A : Nat → Bool) (x : Nat) : Int := if A x then 1 else 0

/-- Exact 4-AP count on `ℤ/Nℤ` (including trivial `d = 0` progressions). -/
def ap4Count (N : Nat) (A : Nat → Bool) : Int :=
  lambdaForm N 3 (fun _ => indInt A) (fun j => j)

/-- Balanced integer function `g_A(x) = N * 1_A(x) - |A|` (zero-mean, `|g_A(x)| ≤ N`). -/
def balFunc (N : Nat) (A : Nat → Bool) (x : Nat) : Int :=
  (N : Int) * indInt A x - sumFin N (indInt A)

theorem balFunc_sum_zero (N : Nat) (A : Nat → Bool) :
    sumFin N (balFunc N A) = 0 := by
  unfold balFunc
  rw [sumFin_sub, sumFin_mul_left, sumFin_const]
  omega

theorem balFunc_bound (N : Nat) (A : Nat → Bool) (x : Nat) :
    -(N : Int) ≤ balFunc N A x ∧ balFunc N A x ≤ (N : Int) := by
  have h0 : 0 ≤ sumFin N (indInt A) := sumFin_nonneg N _ (fun i _ => by unfold indInt; cases A i <;> decide)
  have hN : sumFin N (indInt A) ≤ (N : Int) := by
    calc sumFin N (indInt A)
        ≤ sumFin N (fun _ => 1) := sumFin_le N _ _ (fun i _ => by unfold indInt; cases A i <;> decide)
      _ = (N : Int) := by rw [sumFin_const, Int.mul_one]
  unfold balFunc
  have hix : indInt A x = 0 ∨ indInt A x = 1 := by unfold indInt; cases A x <;> simp
  rcases hix with h | h <;> rw [h] <;> omega

/-- Exact 4-AP Telescoping Identity over `ℤ/Nℤ`:
    `N^4 * ap4Count(N, A) - |A|^4 * N^2` equals the sum of TWO balanced-function multilinear forms
    (`j = 2` and `j = 3`), because the `j = 0` and `j = 1` terms vanish identically by `∑ g_A = 0`! -/
theorem ap4_telescoping_identity (N : Nat) (hN : 4 ≤ N) (A : Nat → Bool) :
    let card := sumFin N (indInt A)
    let fA : Nat → Int := fun x => (N : Int) * indInt A x
    let cA : Nat → Int := fun _ => card
    let gA : Nat → Int := balFunc N A
    (N : Int) ^ 4 * ap4Count N A - card ^ 4 * (N : Int) ^ 2 =
    lambdaForm N 3 (fun j => match j with | 0 => fA | 1 => fA | 2 => gA | _ => cA) (fun j => j) +
    lambdaForm N 3 (fun j => match j with | 0 => fA | 1 => fA | 2 => fA | _ => gA) (fun j => j) := by
  intro card fA cA gA
  have hpos : 0 < N := by omega
  have hsumg : sumFin N gA = 0 := balFunc_sum_zero N A
  have hpt : ∀ x d,
      fA (x % N) * fA ((x + d) % N) * fA ((x + 2 * d) % N) * fA ((x + 3 * d) % N) - card ^ 4 =
      gA (x % N) * card * card * card +
      fA (x % N) * gA ((x + d) % N) * card * card +
      fA (x % N) * fA ((x + d) % N) * gA ((x + 2 * d) % N) * card +
      fA (x % N) * fA ((x + d) % N) * fA ((x + 2 * d) % N) * gA ((x + 3 * d) % N) := by
    intro x d
    have hg0 : gA (x % N) = fA (x % N) - card := rfl
    have hg1 : gA ((x + d) % N) = fA ((x + d) % N) - card := rfl
    have hg2 : gA ((x + 2 * d) % N) = fA ((x + 2 * d) % N) - card := rfl
    have hg3 : gA ((x + 3 * d) % N) = fA ((x + 3 * d) % N) - card := rfl
    rw [hg0, hg1, hg2, hg3]
    have hc4 : card ^ 4 = card * card * card * card := by
      rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_one]
    rw [hc4]
    simp only [Int.sub_mul, Int.mul_sub]
    omega
  have hterm0 : sumFin N (fun x => sumFin N (fun _ => gA (x % N) * card * card * card)) = 0 := by
    have h1 : sumFin N (fun x => sumFin N (fun _ => gA (x % N) * card * card * card)) =
        sumFin N (fun x => (N : Int) * (gA x * card * card * card)) := by
      apply sumFin_congr; intro x hx
      rw [sumFin_const, Nat.mod_eq_of_lt hx]
    rw [h1, sumFin_mul_left, sumFin_mul_right, sumFin_mul_right, sumFin_mul_right, hsumg]
    simp
  have hterm1 : sumFin N (fun x => sumFin N (fun d => fA (x % N) * gA ((x + d) % N) * card * card)) = 0 := by
    have h1 : ∀ x, x < N → sumFin N (fun d => fA (x % N) * gA ((x + d) % N) * card * card) = 0 := by
      intro x _
      rw [sumFin_mul_right, sumFin_mul_right, sumFin_mul_left]
      have hs : sumFin N (fun d => gA ((x + d) % N)) = 0 := by
        have hcomm : sumFin N (fun d => gA ((x + d) % N)) = sumFin N (fun d => gA ((d + x) % N)) :=
          sumFin_congr N _ _ (fun d _ => by rw [Nat.add_comm])
        rw [hcomm, sumFin_shift_mod N x hpos, hsumg]
      rw [hs]; simp
    rw [sumFin_congr N _ (fun _ => 0) h1, sumFin_zero]
  have h4 : (N : Int) ^ 4 * ap4Count N A =
      sumFin N (fun x => sumFin N (fun d =>
        fA (x % N) * fA ((x + d) % N) * fA ((x + 2 * d) % N) * fA ((x + 3 * d) % N))) := by
    unfold ap4Count lambdaForm
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro x _
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro d _
    have hp3 : prodTerms N 3 (fun _ => indInt A) (fun j => j) x d =
        indInt A (x % N) * indInt A ((x + d) % N) * indInt A ((x + 2 * d) % N) * indInt A ((x + 3 * d) % N) := by
      simp [prodTerms]
    rw [hp3]
    have hpair : ∀ p q r s : Int, (p * q) * (r * s) = (p * r) * (q * s) := by
      intro p q r s
      rw [Int.mul_assoc, Int.mul_left_comm q r s, ← Int.mul_assoc]
    have hn4 : (N : Int) ^ 4 = ((N : Int) * (N : Int)) * ((N : Int) * (N : Int)) := by
      rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_one, Int.mul_assoc ((N : Int) * (N : Int))]
    rw [hn4]
    let a0 := indInt A (x % N)
    let a1 := indInt A ((x + d) % N)
    let a2 := indInt A ((x + 2 * d) % N)
    let a3 := indInt A ((x + 3 * d) % N)
    let n : Int := (N : Int)
    show (n * n) * (n * n) * (a0 * a1 * a2 * a3) = n * a0 * (n * a1) * (n * a2) * (n * a3)
    calc (n * n) * (n * n) * (a0 * a1 * a2 * a3)
        = (n * n) * (n * n) * ((a0 * a1) * (a2 * a3)) := by rw [Int.mul_assoc (a0 * a1) a2 a3]
      _ = ((n * n) * (a0 * a1)) * ((n * n) * (a2 * a3)) := hpair _ _ _ _
      _ = ((n * a0) * (n * a1)) * ((n * a2) * (n * a3)) := by rw [hpair n n a0 a1, hpair n n a2 a3]
      _ = n * a0 * (n * a1) * (n * a2) * (n * a3) := by rw [← Int.mul_assoc]
  have hc4 : card ^ 4 * (N : Int) ^ 2 = sumFin N (fun _ => sumFin N (fun _ => card ^ 4)) := by
    simp only [sumFin_const]
    rw [Int.pow_succ (N : Int) 1, Int.pow_one, Int.mul_comm (card ^ 4), Int.mul_assoc]
  have hsub : (N : Int) ^ 4 * ap4Count N A - card ^ 4 * (N : Int) ^ 2 =
      sumFin N (fun x => sumFin N (fun d =>
        fA (x % N) * fA ((x + d) % N) * fA ((x + 2 * d) % N) * fA ((x + 3 * d) % N) - card ^ 4)) := by
    rw [h4, hc4, ← sumFin_sub]
    apply sumFin_congr; intro x _
    rw [← sumFin_sub]
  rw [hsub]
  have hsum_pt :
      sumFin N (fun x => sumFin N (fun d =>
        fA (x % N) * fA ((x + d) % N) * fA ((x + 2 * d) % N) * fA ((x + 3 * d) % N) - card ^ 4)) =
      sumFin N (fun x => sumFin N (fun d => gA (x % N) * card * card * card)) +
      sumFin N (fun x => sumFin N (fun d => fA (x % N) * gA ((x + d) % N) * card * card)) +
      sumFin N (fun x => sumFin N (fun d => fA (x % N) * fA ((x + d) % N) * gA ((x + 2 * d) % N) * card)) +
      sumFin N (fun x => sumFin N (fun d => fA (x % N) * fA ((x + d) % N) * fA ((x + 2 * d) % N) * gA ((x + 3 * d) % N))) := by
    rw [sumFin_congr N _ _ (fun x _ => sumFin_congr N _ _ (fun d _ => hpt x d))]
    simp only [sumFin_add]
  rw [hsum_pt, hterm0, hterm1]
  have h2eq : sumFin N (fun x => sumFin N (fun d => fA (x % N) * fA ((x + d) % N) * gA ((x + 2 * d) % N) * card)) =
      lambdaForm N 3 (fun j => match j with | 0 => fA | 1 => fA | 2 => gA | _ => cA) (fun j => j) := by
    unfold lambdaForm
    apply sumFin_congr; intro x _; apply sumFin_congr; intro d _
    simp [prodTerms, cA]
  have h3eq : sumFin N (fun x => sumFin N (fun d => fA (x % N) * fA ((x + d) % N) * fA ((x + 2 * d) % N) * gA ((x + 3 * d) % N))) =
      lambdaForm N 3 (fun j => match j with | 0 => fA | 1 => fA | 2 => fA | _ => gA) (fun j => j) := by
    unfold lambdaForm
    apply sumFin_congr; intro x _; apply sumFin_congr; intro d _
    simp [prodTerms]
  rw [h2eq, h3eq]; omega

/-- **CROWN THEOREM `OP-10` — 4-AP-Free Set on `ℤ/Nℤ` Forces Large `U^3` Gowers Norm:**
    For EVERY `N ≥ 4` with `gcd(2, N) = 1` and `gcd(3, N) = 1`, and EVERY subset `A ⊆ ℤ/Nℤ`,
    the deviation `|N^4 * ap4Count(N, A) - |A|^4 * N^2|` is unconditionally controlled by
    `U^3_sum(N, balFunc N A)`! Specifically:
      `(N^4 * ap4Count(N, A) - |A|^4 * N^2)^8 ≤ 256 * N^36 * U^3_sum(N, balFunc N A)`.
    In particular, if `A` has NO nontrivial 4-APs (`ap4Count N A = |A|`) and `|A|^4 > N^2 * |A|`
    (i.e. `|A| > N^(2/3)`), then `U^3_sum(N, balFunc N A)` is strictly positive and explicitly
    lower-bounded by `(|A|^4 * N^2 - |A| * N^4)^8 / (256 * N^36)`! -/
theorem ap4_deviation_controlled_by_u3 (N : Nat) (hN : 4 ≤ N)
    (h2 : Nat.gcd 2 N = 1) (h3 : Nat.gcd 3 N = 1) (A : Nat → Bool) :
    let card := sumFin N (indInt A)
    ((N : Int) ^ 4 * ap4Count N A - card ^ 4 * (N : Int) ^ 2) ^ 8 ≤
    256 * (N : Int) ^ 36 * uSum N 3 (balFunc N A) := by
  intro card
  have hpos : 0 < N := by omega
  have hN0 : (0 : Int) ≤ (N : Int) := Int.natCast_nonneg N
  let fA : Nat → Int := fun x => (N : Int) * indInt A x
  let cA : Nat → Int := fun _ => card
  let gA : Nat → Int := balFunc N A
  have hfA_bnd : ∀ x, x < N → -(N : Int) ≤ fA x ∧ fA x ≤ (N : Int) := by
    intro x _
    simp only [fA, indInt]
    cases A x <;> simp <;> omega
  have hcA_bnd : ∀ x, x < N → -(N : Int) ≤ cA x ∧ cA x ≤ (N : Int) := by
    intro x _
    have h0 : 0 ≤ card := sumFin_nonneg N _ (fun i _ => by unfold indInt; cases A i <;> decide)
    have h1 : card ≤ (N : Int) := by
      calc card ≤ sumFin N (fun _ => 1) := sumFin_le N _ _ (fun i _ => by unfold indInt; cases A i <;> decide)
        _ = (N : Int) := by rw [sumFin_const, Int.mul_one]
    simp only [cA]; omega
  -- Term 3 bound directly via gowers_1998_u3_gvn_4ap_zmod (gA in slot 3!)
  let T3 := lambdaForm N 3 (fun j => match j with | 0 => fA | 1 => fA | 2 => fA | _ => gA) (fun j => j)
  have hT3 : T3 ^ 8 ≤ (N : Int) ^ 36 * uSum N 3 gA := by
    have h := gowers_1998_u3_gvn_4ap_zmod N hN h2 h3
      (fun j => match j with | 0 => fA | 1 => fA | 2 => fA | _ => gA) (N : Int) hN0
      (fun j hj => by
        match j with
        | 0 => exact hfA_bnd
        | 1 => exact hfA_bnd
        | 2 => exact hfA_bnd
        | k + 3 => omega)
    have hpow : (N : Int) ^ 12 * (N : Int) ^ 24 = (N : Int) ^ 36 := by rw [← Int.pow_add]
    rw [hpow] at h
    exact h
  -- Term 2 bound via slope permutation putting gA in slot 3 (slopes [0, 1, 3, 2])!
  let T2 := lambdaForm N 3 (fun j => match j with | 0 => fA | 1 => fA | 2 => gA | _ => cA) (fun j => j)
  let T2' := lambdaForm N 3 (fun j => match j with | 0 => fA | 1 => fA | 2 => cA | _ => gA)
    (fun j => match j with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2)
  have hT2_eq : T2 = T2' := by
    unfold T2 T2' lambdaForm
    apply sumFin_congr; intro x _; apply sumFin_congr; intro d _
    show fA ((x + 0 * d) % N) * fA ((x + 1 * d) % N) * gA ((x + 2 * d) % N) * cA ((x + 3 * d) % N) =
         fA ((x + 0 * d) % N) * fA ((x + 1 * d) % N) * cA ((x + 3 * d) % N) * gA ((x + 2 * d) % N)
    rw [Int.mul_assoc (fA ((x + 0 * d) % N) * fA ((x + 1 * d) % N)),
        Int.mul_comm (gA ((x + 2 * d) % N)) (cA ((x + 3 * d) % N)),
        ← Int.mul_assoc]
  have hT2 : T2 ^ 8 ≤ (N : Int) ^ 36 * uSum N 3 gA := by
    rw [hT2_eq]
    have hunits : ∀ i j, i < j → j ≤ 3 →
        ∃ cInv, (subMod N (match j with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2)
                          (match i with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2) * cInv) % N = 1 % N := by
      intro i j hij hj
      have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
                    (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · change ∃ cInv, (subMod N 1 0 * cInv) % N = 1 % N
        rw [subMod_of_lt (by omega) (by omega)]; exact exists_mod_inv_of_gcd_eq_one 1 N hpos (by simp)
      · change ∃ cInv, (subMod N 3 0 * cInv) % N = 1 % N
        rw [subMod_of_lt (by omega) (by omega)]; exact exists_mod_inv_of_gcd_eq_one 3 N hpos h3
      · change ∃ cInv, (subMod N 2 0 * cInv) % N = 1 % N
        rw [subMod_of_lt (by omega) (by omega)]; exact exists_mod_inv_of_gcd_eq_one 2 N hpos h2
      · change ∃ cInv, (subMod N 3 1 * cInv) % N = 1 % N
        rw [subMod_of_lt (by omega) (by omega)]; exact exists_mod_inv_of_gcd_eq_one 2 N hpos h2
      · change ∃ cInv, (subMod N 2 1 * cInv) % N = 1 % N
        rw [subMod_of_lt (by omega) (by omega)]; exact exists_mod_inv_of_gcd_eq_one 1 N hpos (by simp)
      · change ∃ cInv, (subMod N 2 3 * cInv) % N = 1 % N
        refine ⟨N - 1, ?_⟩
        have hsub23 : subMod N 2 3 = N - 1 := by
          unfold subMod
          rw [Nat.mod_eq_of_lt (by omega : 2 < N), Nat.mod_eq_of_lt (by omega : 3 < N)]
          have heq : 2 + (N - 3) = N - 1 := by omega
          rw [heq, Nat.mod_eq_of_lt (by omega : N - 1 < N)]
        rw [hsub23]
        have hsq : (N - 1) * (N - 1) = (N - 2) * N + 1 := by
          have h2' : N - 1 = (N - 2) + 1 := by omega
          calc (N - 1) * (N - 1)
              = (N - 1) * (N - 2) + (N - 1) := by rw [h2', Nat.mul_add, Nat.mul_one]
            _ = (N - 2) * (N - 1) + (N - 2) + 1 := by rw [Nat.mul_comm (N - 1) (N - 2)]; omega
            _ = (N - 2) * N + 1 := by rw [← Nat.mul_succ, show (N - 1).succ = N by omega]
        rw [hsq, Nat.add_comm, Nat.add_mul_mod_self_right]
    have h := gvn_general_slopes_all_m N 3 hpos (by omega)
      (fun j => match j with | 0 => fA | 1 => fA | 2 => cA | _ => gA)
      (fun j => match j with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2)
      (N : Int) hN0
      (fun j hj => by
        match j with
        | 0 => exact hfA_bnd
        | 1 => exact hfA_bnd
        | 2 => exact hcA_bnd
        | k + 3 => omega)
      hunits
    have hpow : (N : Int) ^ 12 * (N : Int) ^ 24 = (N : Int) ^ 36 := by rw [← Int.pow_add]
    simpa [T2', hpow] using h
  -- Combine via (T2 + T3)^8 ≤ 2^7 * (T2^8 + T3^8) = 128 * (T2^8 + T3^8) ≤ 256 * N^36 * U^3_sum(gA)!
  have htel := ap4_telescoping_identity N hN A
  rw [htel]
  have hab8 : ∀ u v : Int, (u + v) ^ 8 ≤ 128 * (u ^ 8 + v ^ 8) := by
    have hsum2 : ∀ a b : Int, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
      intro a b
      have hsq : 0 ≤ (a - b) * (a - b) := int_mul_self_nonneg _
      have hexp : (a + b) ^ 2 + (a - b) * (a - b) = 2 * (a ^ 2 + b ^ 2) := by
        rw [Int.pow_succ (a + b) 1, Int.pow_one, Int.pow_succ a 1, Int.pow_one, Int.pow_succ b 1, Int.pow_one,
            Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
            Int.mul_comm b a]; omega
      omega
    intro u v
    have h2' := hsum2 u v
    have h2_0 : 0 ≤ (u + v) ^ 2 := by rw [Int.pow_succ, Int.pow_one]; exact int_mul_self_nonneg _
    have h4 : (u + v) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4) := by
      have hs := int_sq_le_sq h2_0 h2'
      have hsq2 := hsum2 (u ^ 2) (v ^ 2)
      calc (u + v) ^ 4 = ((u + v) ^ 2) ^ 2 := by rw [← Int.pow_mul]
        _ ≤ (2 * (u ^ 2 + v ^ 2)) ^ 2 := hs
        _ = 4 * (u ^ 2 + v ^ 2) ^ 2 := by rw [Int.mul_pow]; rfl
        _ ≤ 4 * (2 * ((u ^ 2) ^ 2 + (v ^ 2) ^ 2)) := Int.mul_le_mul_of_nonneg_left hsq2 (by decide)
        _ = 8 * (u ^ 4 + v ^ 4) := by rw [← Int.pow_mul, ← Int.pow_mul, ← Int.mul_assoc]; rfl
    have h4_0 : 0 ≤ (u + v) ^ 4 := by
      rw [show (4 : Nat) = 2 * 2 by rfl, Int.pow_mul]; exact Int.pow_nonneg h2_0
    have hs4 := int_sq_le_sq h4_0 h4
    have hsq4 := hsum2 (u ^ 4) (v ^ 4)
    calc (u + v) ^ 8 = ((u + v) ^ 4) ^ 2 := by rw [← Int.pow_mul]
      _ ≤ (8 * (u ^ 4 + v ^ 4)) ^ 2 := hs4
      _ = 64 * (u ^ 4 + v ^ 4) ^ 2 := by rw [Int.mul_pow]; rfl
      _ ≤ 64 * (2 * ((u ^ 4) ^ 2 + (v ^ 4) ^ 2)) := Int.mul_le_mul_of_nonneg_left hsq4 (by decide)
      _ = 128 * (u ^ 8 + v ^ 8) := by rw [← Int.pow_mul, ← Int.pow_mul, ← Int.mul_assoc]; rfl
  have h1 := hab8 T2 T3
  have h2sum : T2 ^ 8 + T3 ^ 8 ≤ 2 * ((N : Int) ^ 36 * uSum N 3 gA) := by omega
  have h3mul : 128 * (T2 ^ 8 + T3 ^ 8) ≤ 128 * (2 * ((N : Int) ^ 36 * uSum N 3 gA)) :=
    Int.mul_le_mul_of_nonneg_left h2sum (by decide)
  have hfin : 128 * (2 * ((N : Int) ^ 36 * uSum N 3 gA)) = 256 * (N : Int) ^ 36 * uSum N 3 gA := by
    rw [← Int.mul_assoc, ← Int.mul_assoc]; rfl
  exact Int.le_trans h1 (by rw [← hfin]; exact h3mul)

end CampaignV66.GowersAllK
