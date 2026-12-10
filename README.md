# Fixed Lattices, Local Clifford Spinor-Norm Sections, and Legendre Heights — Lean 4 Formalization

**Author:** Dave Goel  
**Paper version:** v1.05 (December 10, 2026)  
**Paper:** *Effective and Quantitative Shafarevich Bounds for K3, Enriques, Hyperkähler, and Two-Quadric Varieties* (32 pp.)  
**Paper DOI:** https://doi.org/10.5281/zenodo.25066932 (v1.05: https://doi.org/10.5281/zenodo.25066933)  
**Hexagon:** https://hexagonmath.org/2612.01120

## Scope of the Lean 4 Formalization

This branch carries the pure Apache-2.0 Lean 4.35.0 formalization of three unconditional arithmetic
and algebraic engines (**Proposition 4.2 Step 2(b)**, **Lemma 5.2 Step 1(ii)**, and **Lemma 6.3**)
plus unconditional **Theorem 3.1** packing-exponent modules and an isolated `UNREFEREED` companion
from *Effective and Quantitative Shafarevich Bounds for K3, Enriques, Hyperkähler, and Two-Quadric
Varieties* (`v1.05`), built across `7` modules under `lean/GeometricBounds/` (`6` unconditional +
`1` isolated conditional companion), root `lean/GeometricBounds.lean`, and
`lean/RegistrySolution.lean` (`9` zero-sorry proof modules total across `11` `.lean` files):

- **Three standalone unconditional Palomar Comparator targets (`lean/RegistryChallenge.lean`, 63
  lines, pure Mathlib, zero external hypotheses, `"definition_names": []`, 3 deliberate
  statement-side `sorry` placeholders):**
  1. **`GeometricBounds.invariant_positive_of_isotropic`** (**Proposition 4.2, Step 2(b) isotropic
     branch**): any finite isometry group of an even unimodular torsion-free integral lattice
     fixing a primitive isotropic vector fixes a primitive positive vector of square `≤ 2 * |G|`.
  2. **`GeometricBounds.hyperbolic_spin_section`** (**Lemma 5.2, Step 1(ii) local spinor-norm
     section**): any hyperbolic pair in a quadratic module over a commutative ring `R` yields a
     multiplicative section `Rˣ →* (CliffordAlgebra Q)ˣ` into even Lipschitz units of reversion
     norm `u` preserving congruence to `1` modulo every ideal.
  3. **`GeometricBounds.legendre_height`** (**Lemma 6.3 complete**): over every number field `K`,
     for `x ≠ 0, 1`, `logHeight₁ x / [K : ℚ] ≤ (logHeight₁ j / [K : ℚ] + 19 * log 2) / 6`.

- **Unconditional supporting modules (`lean/GeometricBounds/*`):**
  - `LegendreCurve.lean`: exact Weierstrass discriminant `16 x^2(x - 1)^2` and `j`-invariant.
  - `Packing.lean` & `Projector.lean`: **Theorem 3.1 Steps 2–3** Haar-volume double-sphere-packing
    count yielding both printed exponents `8g^3` and `16g^4`, plus adjugate Gram-projector matrix
    identities.

- **Isolated `UNREFEREED` companion (`lean/GeometricBounds/Companion/ArithmeticInputs.lean`; NEVER
  imported by `GeometricBounds.lean`, `RegistryChallenge.lean`, or `RegistrySolution.lean`):**
  - Records explicit named `Prop` interfaces `StableHeightInput` and `SharpSzpiroInput` (zero Lean
    axioms) and proves `normalized_height_bound` and `cross_ratio_bound` conditionally.

All `9` proof modules build with **zero `sorry`, zero custom Lean axioms, and zero `native_decide`**,
depending strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
`lean/RegistryChallenge.lean` is statement-side Comparator scaffolding containing three deliberate
`sorry` placeholders.

**Not formalized in Lean:** Main geometric Shafarevich theorems (**Theorems 1.1–1.4**), geometric
Hodge/period reconstruction in **Theorem 3.1**, **Lemma 3.2**, **Lemma 4.1**, nef-cone descent in
**Proposition 4.2**, **Lemma 5.1**, global Shimura/reciprocity in **Lemma 5.2**, **Lemma 5.3**, and
**Lemma 6.2**.

## What is in this repository

- `lean/` — Lean 4.35.0 library (`GeometricBounds/`), standalone Palomar challenge and solution
  (`RegistryChallenge.lean`, `RegistrySolution.lean`), `comparator.json`, `formalization.yaml`,
  `PrintAxioms.lean`, claim maps (`CLAIM_MAP.tsv`, `PROOF_STEPS.tsv`), audit files (`AUDIT.md`,
  `AUDIT_NOTES.md`), proof guide (`WHAT_TO_READ.md`), and verification scripts (`scripts/`).
- `.github/workflows/palomar-preflight.yml` — Palomar mechanical preflight workflow.
- `LICENSE`, `NOTICE` — Apache License, Version 2.0.

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See `LICENSE` and `NOTICE`.
