# Lean 4 Formalization (`GeometricBounds`)

Lean 4.35.0 (`Mathlib v4.35.0`) formalization for *"Effective and Quantitative Shafarevich Bounds
for K3, Enriques, Hyperkähler, and Two-Quadric Varieties"* (Dave Goel, v1.05, 32 pp.; Zenodo
Concept DOI `10.5281/zenodo.25066932`, v1.05 DOI `10.5281/zenodo.25066933`, Hexagon `2612.01120`).

## Scope

- **Three standalone unconditional Palomar Comparator targets** (`RegistryChallenge.lean` /
  `RegistrySolution.lean` / `comparator.json`, 63-line pure Mathlib challenge, zero external
  hypotheses, `"definition_names": []`):
  1. `GeometricBounds.invariant_positive_of_isotropic` — **Proposition 4.2, Step 2(b)** isotropic
     branch primitive fixed positive vector of square `≤ 2 * |G|`.
  2. `GeometricBounds.hyperbolic_spin_section` — **Lemma 5.2, Step 1(ii)** multiplicative even
     Lipschitz spinor-norm section preserving all principal levels.
  3. `GeometricBounds.legendre_height` — **Lemma 6.3 complete** Legendre parameter height
     comparison `logHeight₁ x / [K : ℚ] ≤ (logHeight₁ j / [K : ℚ] + 19 * log 2) / 6`.
- **Supporting library (`6` unconditional modules + `1` isolated conditional companion under
  `GeometricBounds/`, plus root `GeometricBounds.lean` and `RegistrySolution.lean` = `9` zero-sorry
  proof modules total on `[propext, Classical.choice, Quot.sound]`):**
  - Unconditional supporting results: `legendre_discriminant`, `legendre_elliptic`, `legendre_j`
    (Weierstrass Legendre model); `double_packing` and `scaled_gram_projector` (**Theorem 3.1,
    Steps 2–3** packing exponents `8g^3` and `16g^4` and adjugate Gram projector).
  - Isolated `UNREFEREED` companion (`GeometricBounds/Companion/ArithmeticInputs.lean`, NEVER
    imported by `GeometricBounds.lean`, `RegistryChallenge.lean`, or `RegistrySolution.lean`):
    explicit named `Prop` interfaces (`StableHeightInput`, `SharpSzpiroInput`, zero Lean axioms)
    deriving `normalized_height_bound` and `cross_ratio_bound`.
- **Not formalized in Lean:** Main geometric Shafarevich theorems (**Theorems 1.1–1.4**), geometric
  Hodge/period reconstruction in **Theorem 3.1**, **Lemma 3.2**, **Lemma 4.1**, nef-cone descent in
  **Proposition 4.2**, **Lemma 5.1**, global Shimura/reciprocity in **Lemma 5.2**, **Lemma 5.3**,
  and **Lemma 6.2**.

## How to Verify

From `lean/`:

```bash
bash scripts/check.sh          # builds library + solution, runs hygiene & CLAIM_MAP axiom audit
lake env lean PrintAxioms.lean # prints types & standard-only axiom reports for all 3 targets
bash scripts/kernel_replay.sh  # replays all olean modules & 6 export checkers
```

See [WHAT_TO_READ.md](WHAT_TO_READ.md), [CLAIM_MAP.tsv](CLAIM_MAP.tsv), [PROOF_STEPS.tsv](PROOF_STEPS.tsv), [AUDIT.md](AUDIT.md), and [AUDIT_NOTES.md](AUDIT_NOTES.md) for full details.
