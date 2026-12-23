# Clean-Room Replication Guide — Campaign v67 (`OP-10`–`OP-21`)

**Author:** Alexander Stephen Donahue (`0009-0006-8168-9648`, Independent Researcher, Spokane, WA, USA)  
**Toolchain:** Lean `4.36.0` (`leanprover/lean4:v4.36.0`) · **Zero Mathlib** · Python `3.10+` (standard library only) · Tectonic (optional, for PDF rebuild)

---

## 1. Install Toolchain & Clone

```bash
git clone https://github.com/0thernes/erdos-142-ops10-to-21-campaign-v67.git
cd erdos-142-ops10-to-21-campaign-v67
elan toolchain install "$(cat lean-toolchain)"
```

## 2. Build All Zero-Mathlib Lean 4.36.0 Modules

```bash
lake build
```

Expected: zero errors, zero warnings (`autoImplicit = false`, `warningAsError = true`), all 34 Lake jobs succeed cleanly in ~25 seconds (no Mathlib download).

## 3. Audit Axioms (`VerifyAxioms.lean`)

```bash
lake env lean -DwarningAsError=true VerifyAxioms.lean
```

Expected: every audited crown theorem prints strictly a subset of `[propext, Classical.choice, Quot.sound]` (or `does not depend on any axioms`), with **zero** occurrences of `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms. Compare against the committed snapshot in `audit_artifacts/verify_axioms_output.txt`.

## 4. Independent Kernel Replay (`leanchecker --fresh`)

```bash
lake env leanchecker --fresh CampaignV66
lake env leanchecker --fresh Solution
```

Expected: both commands exit `0` with zero diagnostics.

## 5. Run Independent Zero-Float Python Oracle & Live Tamper Rejection

```bash
python3 scripts/verify_campaign_v67.py --with-lean
```

Expected: all 9 checks print `[PASS]`, including self-AST audit (zero `float`, zero `math`, zero `ast.Div`), exact rational Tier-7 Rankin constants, independent 3-orbit MRV B&B for $c_2(\mathbb{Z}/7\mathbb{Z}) = 22$, exact 3D corner witnesses, Peluse PET $U^3$ over $\mathbb{F}_5/\mathbb{F}_7$, Lovett exact zero-slice count $(2p-1)^2 > p^2$, Step-3 BCH & $\mathfrak{ut}_4(\mathbb{Z})$ Jacobi identity, pure-$\mathbb{Z}[\tau]$ Gowers Prop. 5.3, static zero-cheat scan across all `.lean` files, and live rejection of a tampered `sorry` proof by Lean 4.36.0.

## 6. Rebuild Monograph PDF (Optional)

```bash
tectonic -X compile paper/main.tex --outdir paper/build --keep-intermediates
```

## 7. Verify Frozen SHA-256 Checksums

```bash
sha256sum -c CHECKSUMS.sha256
```
