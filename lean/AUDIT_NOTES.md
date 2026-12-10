# Audit Notes (Paper v1.05)

## Frozen Manuscript Reference

All theorem numbers, labels, and line ranges in `CLAIM_MAP.tsv` refer to the frozen `v1.05`
LaTeX source of *Effective and Quantitative Shafarevich Bounds for K3, Enriques, Hyperkähler,
and Two-Quadric Varieties* (Dave Goel, December 10, 2026, 32 pp.; Zenodo Concept DOI
`10.5281/zenodo.25066932`, v1.05 DOI `10.5281/zenodo.25066933`, Hexagon `2612.01120`):

| File | MD5 |
| --- | --- |
| `Goel_Effective_Shafarevich_K3_Enriques_Hyperkahler_Two_Quadrics_v1.05.tex` | `d9159863a02d0652d62a3d49c63ef107` |
| `Goel_Effective_Shafarevich_K3_Enriques_Hyperkahler_Two_Quadrics_v1.05.pdf` | `66c8b1f7510f78086c524b3ff3c403e4` |

## External Inputs & Scope Caveats

1. **100% Unconditional Palomar Comparator Triple (ZERO custom Lean axioms, ZERO external hypotheses in Comparator):**
   All three standalone Palomar Comparator targets in `lean/RegistryChallenge.lean` (`63` lines,
   pure Mathlib, `"definition_names": []`) and all `6` unconditional modules under
   `lean/GeometricBounds/` plus root `lean/GeometricBounds.lean` and `lean/RegistrySolution.lean`
   (`8` unconditional zero-sorry proof modules) are **100% unconditional**, depending strictly on
   Mathlib and Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
2. **Supporting Unconditional Modules:**
   - `GeometricBounds/LegendreCurve.lean`: exact Weierstrass discriminant `16 x^2(x - 1)^2` and
     `j`-invariant formula matching `legendre_height`.
   - `GeometricBounds/Packing.lean` & `GeometricBounds/Projector.lean`: **Theorem 3.1 Steps 2–3**
     Haar-volume double-sphere-packing count yielding both printed exponents `8g^3` and `16g^4`,
     plus adjugate Gram-projector matrix identities.
3. **Isolated `UNREFEREED` Companion (`GeometricBounds/Companion/ArithmeticInputs.lean`):**
   - **NEVER imported** by `GeometricBounds.lean`, `RegistryChallenge.lean`, or
     `RegistrySolution.lean` (verified disconnected from the Comparator import graph).
   - Declares ZERO Lean axioms; instead defines explicit named `Prop` interfaces
     (`StableHeightInput`, `SharpSzpiroInput`) restating the **UNREFEREED** statements-only
     December 7, 2026 stable-height and sharp Szpiro inequalities, and proves
     `normalized_height_bound` and `cross_ratio_bound` taking explicit proof arguments of those
     propositions.
4. **Honest Partial Scope Boundary:**
   The main geometric Shafarevich theorems (**Theorems 1.1–1.4**), geometric Hodge-endomorphism
   identification and period-orbit reconstruction in **Theorem 3.1**, **Lemma 3.2**, **Lemma 4.1**,
   initial nonnegative vector / nef-cone descent in **Proposition 4.2**, **Lemma 5.1**, global
   Shimura/reciprocity identification in **Lemma 5.2**, **Lemma 5.3**, and **Lemma 6.2** (Reid's
   smoothness criterion and simultaneous diagonalization) are NOT formalized in Lean and are
   recorded honestly in `CLAIM_MAP.tsv`.
5. **Kernel & Comparator Hygiene:**
   - All `11` `.lean` files use Lean 4.35 `module` mode (`module` + `public import` + `@[expose] public section`).
   - Zero `sorry`, `admit`, `native_decide`, custom Lean postulates, or bare `import Mathlib` in
     `GeometricBounds/` or `RegistrySolution.lean`.
   - `RegistryChallenge.lean` contains strictly the `3` deliberate statement-side `sorry`
     placeholders (`63` lines, lines `37, 52, 62`).
   - `AUDIT.md` is generated directly by `python3 scripts/audit.py --markdown > AUDIT.md`.
