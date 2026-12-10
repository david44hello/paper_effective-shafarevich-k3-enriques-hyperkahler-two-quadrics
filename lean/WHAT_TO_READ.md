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

Pending independent statement audit and cold verification receipts (`scripts/check.sh`,
`PrintAxioms.lean`, `scripts/kernel_replay.sh` + standalone `nanoda 0.4.32`, and sandboxed
`bwrap` `lake comparator`).
