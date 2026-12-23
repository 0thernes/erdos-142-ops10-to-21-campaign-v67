# Erdős #142 Campaign v67 — Zero-Mathlib Lean 4.36.0 Frontier Formalization (`OP-10` through `OP-21`)

**Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Web:** <https://0thernes.art> · **Email:** `0_0@0thernes.art`  
**Toolchain:** Lean 4.36.0 (`leanprover/lean4:v4.36.0`) · **Zero Mathlib** · `autoImplicit = false` · `warningAsError = true`  
**Codebase:** 15 Lean files · 8,838 lines · 326 theorems/lemmas · 65 audited crown declarations · **Not peer reviewed**

---

## Executive Summary

Campaign v67 delivers a self-contained, zero-Mathlib, zero-floating-point Lean 4.36.0 formalization, Palomar Comparator package (`Challenge.lean` / `Solution.lean` / `comparator.json`), independent zero-float Python verification oracle (`scripts/verify_campaign_v67.py`), and AMS-LaTeX monograph (`paper/main.pdf`) targeting **all thirteen remaining open/WIP Battle Operations** (`OP-10, OP-11, OP-12, OP-13, OP-14, OP-14B, OP-15, OP-15B, OP-16, OP-17, OP-18, OP-19, OP-21`) of Erdős Problem #142:

| Pillar | Target Ops | Lean Module | Key Machine-Checked Theorems |
| :--- | :--- | :--- | :--- |
| **Base** | Engine | [`CampaignV66/RatLog.lean`](CampaignV66/RatLog.lean), [`CampaignV66/FinSumCore.lean`](CampaignV66/FinSumCore.lean) | Exact `QRat`, rational `atanh` envelopes (`geom_tail_nat_bound`), Bézout modular inverse, Cauchy–Schwarz, Jensen $p = 2, 2^r, 8$, integer Bernoulli, and weighted natural-number AM–GM (`nat_weighted_am_gm`). |
| **1** | `OP-10`, `OP-11` | [`CampaignV66/GowersAllKAndGvN.lean`](CampaignV66/GowersAllKAndGvN.lean) | Master all-slope, all-order ($m \ge 1$) Generalized von Neumann (`gvn_general_slopes_all_m`), Gowers (1998) 4-AP $U^3$ GvN, Gowers (2001) ALL-$k$ $U^{k-1}$ GvN, and unconditional 4-AP deviation controlled by $U^3$ (`ap4_deviation_controlled_by_u3`). |
| **2** | `OP-10`, `OP-12`, `OP-13` | [`CampaignV66/F5GoldenFourierAndM03.lean`](CampaignV66/F5GoldenFourierAndM03.lean) | **Pure-$\mathbb{Z}[\tau]$ Golden-Ratio Fourier Engine** ($\tau = (1+\sqrt{5})/2$, exact ordered ring + $\mathbb{Z}[\zeta_5]$ cyclotomic norm): Parseval, 4th-moment $= U^2$, **exact Gowers (1998) Prop. 5.3 $U^3$-energy theorem over $\mathbb{F}_5^n$** (`gowers_1998_prop53_u3_energy_f5`), odd-prime quadratic integration, exact $2dR$ quadratic-rank regularization (`quadratic_rank_regularization_2dR_codim`), and non-vacuous `M03` bridge (`REDUCTION_ONLY`). |
| **3** | `OP-12`, `OP-15`, `OP-15B` | [`CampaignV66/NilBohrAndUT4KillerABC.lean`](CampaignV66/NilBohrAndUT4KillerABC.lean) | **Exact sharp all-$k$ zero-wrap equivalence** ($P \ge 2N-1$, plus sharp counterexample at $P = 2N-2$), carry cocycle, bracket quadratic 3rd-derivative vanishing, one- and two-sided Bourgain regular Bohr shells, 3-step nilpotent $UT_4(\mathbb{Z})$, **exact integer-scaled Step-3 Baker–Campbell–Hausdorff identity** $12\log(e^X e^Y) = 12X + 12Y + 6[X,Y] + [X,[X,Y]] - [Y,[X,Y]]$, Leibman 4th-derivative vanishing, and Killer-A vs Killer-B rank-growth separation. |
| **4** | `OP-14`, `OP-14B` | [`CampaignV66/TensorRankAndCubicM04.lean`](CampaignV66/TensorRankAndCubicM04.lean) | **Lovett (2019) Order-3 $\mathrm{arank}(T) \le \mathrm{prank}(T)$** over ALL $(\mathbb{Z}/p\mathbb{Z})^n$ ($p \ge 2$, `lovett_2019_arank_le_prank_order3`), **infinite strict separation $\mathrm{arank} < 2 = \mathrm{prank}$ for every $p \ge 2$** (`infinite_strict_arank_lt_prank_separation`), exact cubic polarization $\Delta^3 P = 6T$, single-atom conditioned cubic rank bound (zero $d_3$ cascade), and non-vacuous `M04` bridge (`REDUCTION_ONLY`). |
| **5** | `OP-16` | [`CampaignV66/Tier7RankinAndErdos142Crown.lean`](CampaignV66/Tier7RankinAndErdos142Crown.lean) | **Pure-kernel Tier-7 Rankin constants for all 64 lengths $k = 65\dots 128$** inheriting Campaign v65 certified $k = 62$ stages ($C_k < 29.602331$ for $k = 65\dots 127$, $-47.14\%$ vs Rankin $56$; $C_{128} < 26.811531$, $-52.12\%$ vs Rankin, $-47.14\%$ vs O'Bryant $50.720525$), all-$p \ge 2$ separable convex $dM^2$ curvature-cancellation lock, **exact sharp dyadic Abel convergence $\sum_{j=1}^K 1/j^2 \le 2 - 1/K$ vs harmonic divergence $H(2^m) \ge 1 + m/2$**, and Kelley–Meka $\theta_3$ sifting-exponent collapse. |
| **6** | `OP-17` | [`CampaignV66/CornersZ7AndNOFBoxD.lean`](CampaignV66/CornersZ7AndNOFBoxD.lean) | **Pure-kernel exact $c_2(\mathbb{Z}/7\mathbb{Z}) = 22$** (`corners_z7_exact_22`: explicit 22-pt witness + proved-sound 321-node incremental domain-propagation B&B over all 3 $\mathrm{Aff}(\mathbb{F}_7)$ orbits, zero `native_decide`), certified $c_3(\mathbb{Z}/4\mathbb{Z}) \ge 41$, exact $c_3(\mathbb{Z}/2\mathbb{Z}) = 6$, **all-dimension $\square^d$ box-norm CS inequality** ($\forall d \ge 1$), Ajtai–Szemerédi $d$-corner projection, and Chandra–Furst–Lipton 4-player NOF communication lower bound $N^3 \le 2^c M$. |
| **7** | `OP-18`, `OP-19`, `OP-21` | [`CampaignV66/IntegerEntropyPFRAndPeluseDuality.lean`](CampaignV66/IntegerEntropyPFRAndPeluseDuality.lean) | **Pure-integer exponentiated Shannon mutual information $I(X;Y) \ge 0$ & strong subadditivity $I(X;Y\|Z) \ge 0$**, GGMT sumset-entropy fibring, $\mathbb{Z}$-Freiman doubling chain ($|A+A| \ge 2|A|-1$), **pure-kernel Peluse (2019, *Duke Math. J.*) quantitative PET $U^3$-control theorem for $(x, x+y, x+y^2)$ over every prime $p \ge 5$** (`peluse_2019_annals_pet_u3_control_fp`), all-order ($s \ge 1$) Gowers dual operator & self-dual pairing, all-order $\pm 1$ polynomial-phase gauge invariance, and exact Jacobi identity in $\mathfrak{ut}_4(\mathbb{Z})$. |
| **Audit** | Integrity | [`CampaignV66/NonVacuity.lean`](CampaignV66/NonVacuity.lean), [`CampaignV66/AdversarialTests.lean`](CampaignV66/AdversarialTests.lean), [`VerifyAxioms.lean`](VerifyAxioms.lean), [`Challenge.lean`](Challenge.lean), [`Solution.lean`](Solution.lean) | 8 non-vacuity witnesses, 7 adversarial sharpness/non-degeneracy controls, 65-theorem `#print axioms` audit, and Palomar Challenge/Solution bundle discharging all 7 pillars (`Solution.solve_all_13_ops`). |

---

## Honest Epistemic Boundaries

- **Open Grand Problems:** Erdős Problem #142 (\$10,000), Erdős Problem #3, unconditional integer asymptotics for $r_3(N), r_4(N), r_k(N)$, Rankin's asymptotic exponent $1/\lceil \log_2 k \rceil$, non-Ackermann 3D corners (`S1`), torsion-free $\mathbb{Z}$-PFR, quasipolynomial $r_4(\mathbb{F}_5^n)$ (`M03`) / $r_5(\mathbb{F}_7^n)$ (`M04`), and polynomial $U^{s+1}(\mathbb{Z}/N\mathbb{Z})$ inverse theorems remain **OPEN WORLDWIDE**.
- **Conditional Bridges:** `m03_quasipoly_r4_f5_reduction` and `m04_r5_f7_reduction` are explicitly classified **`REDUCTION_ONLY`** (hypothesis bundles verified non-vacuous in `NonVacuity.lean`).
- **Verification Ledger:** Every single one of the 65 declarations audited in [`VerifyAxioms.lean`](VerifyAxioms.lean) depends strictly on a subset of `[propext, Classical.choice, Quot.sound]` (recorded verbatim in [`audit_artifacts/verify_axioms_output.txt`](audit_artifacts/verify_axioms_output.txt)), with zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, independent `lake env leanchecker --fresh` replay (`CampaignV66` and `Solution`), and AST-audited zero-float Python cross-verification + live `sorry` tamper rejection (`scripts/verify_campaign_v67.py --with-lean`).

## Quick Verification

```bash
lake build
lake env lean -DwarningAsError=true VerifyAxioms.lean
lake env leanchecker --fresh CampaignV66
lake env leanchecker --fresh Solution
python3 scripts/verify_campaign_v67.py --with-lean
```

See [`paper/main.pdf`](paper/main.pdf) for the AMS-LaTeX monograph, [`CLAIMS.md`](CLAIMS.md) for the exact claim ledger, [`STATEMENT_FIDELITY.md`](STATEMENT_FIDELITY.md) for the statement-fidelity audit, [`LIMITATIONS.md`](LIMITATIONS.md) for explicit scope boundaries, and [`REPLICATION.md`](REPLICATION.md) for clean-room replay instructions.
