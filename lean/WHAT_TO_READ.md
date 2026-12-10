# What to Read — Proof Guide

This guide explains what `lean/` proves, how its Lean statements relate to the frozen `v1.05`
manuscript (*Effective and Quantitative Shafarevich Bounds for K3, Enriques, Hyperkähler, and
Two-Quadric Varieties*, Dave Goel, December 10, 2026, 32 pp.), and how the release is verified.

## 1. Standalone Compared Theorems (`RegistryChallenge.lean` / `RegistrySolution.lean`)

All `3` declarations in `comparator.json` are **100% unconditional**, checked with exact
definition matching (`"definition_names": []`), and depend strictly on Mathlib and Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`GeometricBounds.invariant_positive_of_isotropic`** (**Proposition 4.2, Step 2(b) isotropic
   branch**, `prop:enr-qpol`, lines `639–648`, proved in `GeometricBounds/FixedLattice.lean`):
   - A finite group `G` of isometries of an even unimodular torsion-free integral lattice
     `(L, B : L ≃ₗ[ℤ] Dual ℤ L)` fixing a primitive isotropic vector `w` (witnessed by a dual
     functional `ℓ` with `ℓ w = 1`) fixes a primitive positive vector `v` with
     `0 < B v v ≤ 2 * |G|`.
2. **`GeometricBounds.hyperbolic_spin_section`** (**Lemma 5.2, Step 1(ii) local Clifford
   spinor-norm section**, `lem:hk-ks`, lines `787–801`, proved in `GeometricBounds/Spin.lean`):
   - Over any commutative ring `R`, a hyperbolic pair `(e, f)` (`Q e = 0`, `Q f = 0`,
     `polar Q e f = -1`) in a quadratic `R`-module `(M, Q)` produces a multiplicative section
     `s : Rˣ →* (CliffordAlgebra Q)ˣ` with `s u = ι Q (e - f) * ι Q (e - u • f)`, lying in the
     even Lipschitz group, having reversion norm `u`, and satisfying `s u - 1 ∈ I • ⊤` whenever
     `u - 1 ∈ I` for every ideal `I ⊆ R`.
3. **`GeometricBounds.legendre_height`** (**Lemma 6.3 complete**, `lem:legendre-ht`, lines
   `913–918`, proved in `GeometricBounds/Legendre.lean`):
   - Over any number field `K` and any `x ∈ K \ {0, 1}` with `u = x * (x - 1)` and
     `j = 256 * (u + 1)^3 / u^2`, proves the exact absolute logarithmic height comparison
     `logHeight₁ x / [K : ℚ] ≤ (logHeight₁ j / [K : ℚ] + 19 * log 2) / 6`.

## 2. Supporting Library & Isolated `UNREFEREED` Companion (`GeometricBounds/`)

All `7` modules under `GeometricBounds/` (`6` unconditional + `1` isolated conditional companion),
root `GeometricBounds.lean`, and `RegistrySolution.lean` (`9` zero-sorry proof modules total)
compile with zero `sorry` on `[propext, Classical.choice, Quot.sound]`:

- **Unconditional supporting modules:**
  - `GeometricBounds/LegendreCurve.lean`: `legendre_discriminant`, `legendre_elliptic`, and
    `legendre_j` (exact Weierstrass Legendre discriminant `16 x^2(x - 1)^2` and `j`-invariant).
  - `GeometricBounds/Packing.lean`: `double_packing` (**Theorem 3.1, Steps 2–3** Haar-volume
    double-sphere-packing count yielding both printed exponents `8g^3` and `16g^4`).
  - `GeometricBounds/Projector.lean`: `scaled_gram_projector` (**Theorem 3.1, Step 3** adjugate
    Gram-projector matrix identities).
- **Isolated `UNREFEREED` companion (`GeometricBounds/Companion/ArithmeticInputs.lean`; NEVER
  imported by `GeometricBounds.lean`, `RegistryChallenge.lean`, or `RegistrySolution.lean`):**
  - Defines explicit named `Prop` interfaces `StableHeightInput` and `SharpSzpiroInput` (zero Lean
    axioms) restating the **UNREFEREED** December 7, 2026 inequalities, and proves
    `normalized_height_bound` and `cross_ratio_bound` conditionally.

## 3. Not Formalized

Recorded honestly in `CLAIM_MAP.tsv`:
- **Theorems 1.1–1.4** (full geometric effective Shafarevich bounds for K3, Enriques, `K3^[n]`,
  `Kum_n`, and Fano smooth `(2, 2)` complete intersections);
- Geometric Hodge-endomorphism identification and period-orbit reconstruction in **Theorem 3.1**;
- **Lemma 3.2**, **Lemma 4.1**, initial nonnegative vector and nef-cone descent in **Proposition
  4.2**, **Lemma 5.1**, global Shimura/reciprocity identification in **Lemma 5.2**, **Lemma 5.3**,
  and **Lemma 6.2** (Reid's smoothness criterion and simultaneous diagonalization).

## 4. Verification

Independently audited against the frozen `v1.05` manuscript and cold-verified on Lean `v4.35.0`
(`Mathlib v4.35.0`):

- **Cold build & axiom audit (`bash scripts/check.sh`):** PASS (`3,580` jobs, `0` errors and `0`
  warnings across all `9` zero-sorry proof modules / `11` `.lean` files total; `Audited 10 distinct
  declarations across 5 mapped rows (8 unmapped)`; `AUDIT.md` exact match).
- **Axiom reports (`PrintAxioms.lean` `3/3` + full public-theorem probe `10/10`):** Every compared
  target and public theorem across `GeometricBounds`, `RegistrySolution`, and isolated
  `GeometricBounds/Companion/ArithmeticInputs.lean` depends strictly on `[propext,
  Classical.choice, Quot.sound]`, with `0` custom axioms.
- **Whole-library kernel replay (`7/7` independent kernels):** `leanchecker` olean replay PASS (`7`
  modules + `1` declaration-free parent = `8` inventoried, `91 s`, `3.1 GB` peak RSS); `leanexport`
  PASS (`59,819` records, `439,513,535` bytes, SHA-256
  `ea0a3ae24be954fa057d1c90e4bd690bf32d2e51fd88d410fd0a58ab769cdcc1`, `0` skipped unsafe/partial,
  axioms strictly `propext, Quot.sound, Classical.choice`), accepted by all `6/6` export checkers
  (`leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import` `59,816`
  decls, bundled `nanoda` `62,019` decls, `con-leche --verified` `59,819` decls, `con-ron
  --verified` `59,819` decls) plus 7th kernel standalone `nanoda 0.4.32` (`62,019` decls, `0`
  errors).
- **Sandboxed `bwrap` `lake comparator` (`4/4` PASS across all `3` targets, `"definition_names": []`):**
  standard (`Your solution is okay!`), external `nanoda 0.4.32` (`Your solution is okay!`),
  `--paranoid` (all `6/6` kernels accepted on `59,695`/`59,692` decls -> `Your solution is okay!`),
  and negative control (mutating `19 * Real.log 2` to `18 * Real.log 2` in `legendre_height`)
  rejected (`exit 1`).
