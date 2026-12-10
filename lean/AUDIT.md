# Kernel axiom audit

Lean reported dependencies for 10 distinct declarations in 5 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 8.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `GeometricBounds.Companion.cross_ratio_bound` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricBounds.Companion.normalized_height_bound` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricBounds.double_packing` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricBounds.hyperbolic_spin_section` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricBounds.invariant_positive_of_isotropic` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricBounds.legendre_discriminant` | 14 | `Quot.sound`, `propext` |
| `GeometricBounds.legendre_elliptic` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricBounds.legendre_height` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricBounds.legendre_j` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `GeometricBounds.scaled_gram_projector` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
