# Limitations & Honest Epistemic Boundaries — Campaign v67 (`OP-10`–`OP-21`)

**Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)  
**ORCID:** `0009-0006-8168-9648` · **Status:** Not peer reviewed.

---

## 1. Open Grand Problems That Remain OPEN Worldwide

Nothing in this repository claims to solve any of the following grand open problems:

1. **Erdős Problem #142** (\$10,000 prize: exact asymptotic formula for $r_k(N)$ for fixed $k \ge 3$, and Erdős #3 on whether $\sum_{a \in A} 1/a = \infty$ forces arbitrarily long APs) remains **OPEN WORLDWIDE**.
2. **Unconditional integer bounds** closing the gap between Behrend–Elkin–Green–Wolf / Rankin–O'Bryant–Lewis lower bounds and Kelley–Meka / Bloom–Sisask / Green–Tao / Leng–Sah–Sawhney upper bounds for $r_3(N)$, $r_4(N)$, $r_5(N)$, and general $r_k(N)$ remain **OPEN WORLDWIDE**.
3. **Rankin's asymptotic exponent** $1/\lceil \log_2 k \rceil$ (`M40` / `OP-16`): our Tier-7 machine-checked constants ($k = 65\dots 128$, $C_k < 29.602331$ and $C_{128} < 26.811531$) improve the *multiplicative leading constant* $C_k$ inside the classical Rankin (1961) / O'Bryant (2011) / Lewis (2026) multi-stage composition exponent $1/7$ by inheriting Campaign v65's certified $k = 62$ stages; breaking the $1/\lceil \log_2 k \rceil$ exponent remains **OPEN WORLDWIDE**.
4. **Non-Ackermann / exponential-tower 3D corner upper bounds** (`S1` / `OP-17`) and exact $c_2(\mathbb{Z}/N\mathbb{Z})$ for general $N \ge 8$ or $c_3(\mathbb{Z}/4\mathbb{Z})$ upper bound remain **OPEN WORLDWIDE**. (Here we prove exact $c_2(\mathbb{Z}/7\mathbb{Z}) = 22$, exact $c_3(\mathbb{Z}/2\mathbb{Z}) = 6$, and certified lower bound $c_3(\mathbb{Z}/4\mathbb{Z}) \ge 41$.)
5. **Torsion-free $\mathbb{Z}$-PFR** (`OP-18`) and **quasipolynomial/polynomial $U^{s+1}(\mathbb{Z}/N\mathbb{Z})$ inverse theorems** (`OP-10`, `OP-11`, `OP-15`, `OP-15B`) remain **OPEN WORLDWIDE**.
6. **Quasipolynomial $r_4(\mathbb{F}_5^n)$ (`M03`) and $r_5(\mathbb{F}_7^n)$ (`M04`)** remain **OPEN WORLDWIDE**: `m03_quasipoly_r4_f5_reduction` and `m04_r5_f7_reduction` are explicitly tagged **`REDUCTION_ONLY`** (conditional bridges whose hypothesis bundles are proved non-vacuous in `NonVacuity.lean`, NOT unconditional density-increment proofs).

## 2. Formalization Scope & Precision Notes

- **Peluse (2019, *Annals*) PET $U^3$ Control (`OP-19`):** `peluse_2019_annals_pet_u3_control_fp` proves the full quantitative power-saving $U^3$-control theorem for the polynomial configuration $(x, x + y, x + y^2)$ over every prime field $\mathbb{F}_p$ ($p \ge 5$) via exact integer Cauchy–Schwarz + change-of-variables + Pillar 1's all-slope Generalized von Neumann theorem. The full *degree-lowering* step to a $U^1$ / $L^\infty$ power-saving bound for $(x, x+y, x+y^2)$ (which requires the full $U^3(\mathbb{F}_p)$ inverse theorem / Bogolyubov–Ruzsa machinery) is NOT formalized here.
- **Pure-Integer Shannon Entropy (`OP-18`):** `shannon_mutual_information_nonneg`, `shannon_submodularity_conditional_mi_nonneg`, and `ggmt_sumset_entropy_fibring` prove the exact exponentiated identities $\prod_x c_X(x)^{c_X(x)} \prod_y c_Y(y)^{c_Y(y)} \le M^M \prod_{x,y} c(x,y)^{c(x,y)}$ (and fiber-by-fiber products for $I(X;Y|Z) \ge 0$) in exact natural numbers with zero logarithms or floating-point numbers. Real-valued Shannon entropy equivalence holds by taking $\log$ of both sides (outside the zero-Mathlib integer kernel).
- **Gowers (1998) Prop. 5.3 over $\mathbb{F}_5^n$ (`OP-10`/`OP-13`):** `gowers_1998_prop53_u3_energy_f5` proves the complete algebraic $E^4 \le_{\mathbb{Z}[\tau]} L_2^4 \cdot E_{\mathrm{add}}(\Gamma_\phi) \cdot 5^n \cdot U^3_{\mathrm{sum}}(\mathbb{F}_5^n, f)$ inequality inside the exact ordered golden-ratio ring $\mathbb{Z}[\tau] \subset \mathbb{R}$. The subsequent Balog–Szemerédi–Gowers + Freiman–Ruzsa + symmetry-argument steps of the full $U^3(\mathbb{F}_5^n)$ inverse theorem are NOT formalized here.
- **Upstream Attribution:** Prior results formalized or extended here — including Gowers (1998, 2001), Lovett (2019), Peluse (2019), Ajtai–Szemerédi (1974), Chandra–Furst–Lipton (1983), Rankin (1961), O'Bryant (2011), Bourgain (1999), Leibman (2005), Green–Gowers–Manners–Tao (2023), and Lewis (2026) — are explicitly credited throughout the Lean modules, `STATEMENT_FIDELITY.md`, and the AMS-LaTeX monograph.

## 3. AI-Assistance & Peer-Review Disclosure

- **Not Peer Reviewed:** This repository and monograph have not undergone formal journal peer review.
- **AI Assistance:** Portions of the Lean 4 tactic engineering, Python oracle scripting, and LaTeX typesetting were produced with AI assistance under the direction, mathematical curation, audit, and verification responsibility of Alexander Stephen Donahue. All Lean proofs are independently machine-checked by the Lean 4.36.0 kernel and `leanchecker --fresh` with standard axioms only.
