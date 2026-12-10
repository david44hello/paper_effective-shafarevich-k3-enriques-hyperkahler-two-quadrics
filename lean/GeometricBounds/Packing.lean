/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Real
namespace GeometricBounds

private theorem bounded_packing (d : ℕ) (L : AddSubgroup (EuclideanSpace ℝ (Fin d)))
    (r ρ : ℝ) (hr : 0 ≤ r) (hρ : 0 < ρ) (hmin : ∀ x ∈ L, x ≠ 0 → ρ ≤ ‖x‖) :
    let S := {x : EuclideanSpace ℝ (Fin d) | x ∈ L ∧ ‖x‖ ≤ r}
    S.Finite ∧ (Nat.card S : ℝ) ≤ (2*r/ρ+1)^d := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let S := {x : E | x ∈ L ∧ ‖x‖ ≤ r}
  let δ := ρ/2
  have hδ : 0 < δ := half_pos hρ
  let U := volume.real (ball (0:E) 1)
  have hU : 0 < U := ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  have vol (x : E) (a : ℝ) (ha : 0 < a) : volume.real (ball x a) = a^d * U := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume _ ha, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg ha.le _)]
    simp [E,U,measureReal_def]
  have bound (t : Finset E) (ht : ↑t ⊆ S) : (t.card : ℝ) ≤ (2*r/ρ+1)^d := by
    have hdis : (↑t : Set E).PairwiseDisjoint (fun x => ball x δ) := by
      intro x hx y hy hxy
      apply ball_disjoint_ball
      have h := hmin (x-y) (L.sub_mem (ht hx).1 (ht hy).1) (sub_ne_zero.mpr hxy)
      rwa [dist_eq_norm, show δ+δ=ρ by dsimp [δ]; ring]
    have inc : (⋃ x ∈ t, ball x δ) ⊆ ball 0 (r+δ) := by
      intro z hz
      obtain ⟨x,hx,hz⟩ := Set.mem_iUnion₂.mp hz
      apply lt_of_le_of_lt (dist_triangle z x 0)
      rw [dist_zero_right]
      have hzx : dist z x < δ := hz
      linarith [(ht hx).2]
    have h := measureReal_mono (μ := volume) inc measure_ball_lt_top.ne
    rw [measureReal_biUnion_finset hdis (fun _ _ => measurableSet_ball)
      (fun _ _ => measure_ball_lt_top.ne), vol _ _ (by linarith)] at h
    simp_rw [vol _ _ hδ] at h
    simp only [Finset.sum_const, nsmul_eq_mul] at h
    have h' : t.card * δ^d ≤ (r+δ)^d := (mul_le_mul_iff_left₀ hU).mp (by simpa [mul_assoc] using h)
    have he : (r+δ)/δ = 2*r/ρ+1 := by dsimp [δ]; field_simp
    rw [← he, div_pow]
    exact (le_div_iff₀ (pow_pos hδ d)).mpr h'
  have hs : S.Finite := by
    by_contra hs
    obtain ⟨n,hn⟩ := exists_nat_gt ((2*r/ρ+1)^d)
    obtain ⟨t,hsub,hcard⟩ := Set.Infinite.exists_subset_card_eq hs n
    exact (not_le_of_gt hn) (hcard ▸ bound t hsub)
  refine ⟨hs,?_⟩
  change (S.ncard : ℝ) ≤ _
  rw [Set.ncard_eq_toFinset_card S hs]
  exact bound hs.toFinset (by simp)

/-- The counting stage of the double-sphere-packing argument. Two sign choices,
2g bounded images and one bounded projector give the printed exponents. Scaled
integer squared norms on the additive subgroups imply the two separation radii. -/
theorem double_packing (g m : ℕ) (e R M : ℝ) (he : 0 < e) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (L : AddSubgroup (EuclideanSpace ℝ (Fin (4*g^2))))
    (P : AddSubgroup (EuclideanSpace ℝ (Fin (16*g^4))))
    (intL : ∀ x ∈ L, ∃ z : ℤ, e*‖x‖^2 = z)
    (intP : ∀ x ∈ P, ∃ z : ℤ, e^2*‖x‖^2 = z) :
    let X := {x : EuclideanSpace ℝ (Fin (4*g^2)) // x ∈ L ∧ ‖x‖ ≤ R}
    let Y := {x : EuclideanSpace ℝ (Fin (16*g^4)) // x ∈ P ∧ ‖x‖ ≤ M*sqrt (m+2)}
    let C := Bool × (Fin (2*g) → X) × Y
    Finite C ∧ (Nat.card C : ℝ) ≤ 2*(2*sqrt e*R+1)^(8*g^3)*(2*e*M*sqrt (m+2)+1)^(16*g^4) := by
  classical
  have se := sqrt_pos.mpr he
  have ss := sq_sqrt he.le
  have hL (x) (hx : x ∈ L) (hn : x ≠ 0) : (sqrt e)⁻¹ ≤ ‖x‖ := by
    obtain ⟨z,hz⟩ := intL x hx
    have hpos : 0 < e*‖x‖^2 := mul_pos he (sq_pos_of_pos (norm_pos_iff.mpr hn))
    have hp : (0:ℤ) < z := by exact_mod_cast hz ▸ hpos
    have h1 : (1:ℝ) ≤ z := by exact_mod_cast hp
    rw [inv_le_iff_one_le_mul₀ se]
    nlinarith [mul_self_nonneg (sqrt e * ‖x‖ - 1), mul_nonneg se.le (norm_nonneg x),
      show (sqrt e * ‖x‖)^2 = e * ‖x‖^2 by rw [mul_pow, ss]]
  have hP (x) (hx : x ∈ P) (hn : x ≠ 0) : e⁻¹ ≤ ‖x‖ := by
    obtain ⟨z,hz⟩ := intP x hx
    have hpos : 0 < e^2*‖x‖^2 := mul_pos (sq_pos_of_pos he) (sq_pos_of_pos (norm_pos_iff.mpr hn))
    have hp : (0:ℤ) < z := by exact_mod_cast hz ▸ hpos
    have h1 : (1:ℝ) ≤ z := by exact_mod_cast hp
    rw [inv_le_iff_one_le_mul₀ he]
    nlinarith [mul_nonneg he.le (norm_nonneg x), show (e*‖x‖)^2 = e^2*‖x‖^2 by ring]
  obtain ⟨fL,nL⟩ := bounded_packing _ L R _ hR (inv_pos.mpr se) hL
  obtain ⟨fP,nP⟩ := bounded_packing _ P _ _ (mul_nonneg hM (sqrt_nonneg _)) (inv_pos.mpr he) hP
  let X := {x : EuclideanSpace ℝ (Fin (4*g^2)) // x ∈ L ∧ ‖x‖ ≤ R}
  let Y := {x : EuclideanSpace ℝ (Fin (16*g^4)) // x ∈ P ∧ ‖x‖ ≤ M*sqrt (m+2)}
  have : Finite X := fL
  have : Finite Y := fP
  refine ⟨inferInstance,?_⟩
  change (Nat.card (Bool × (Fin (2*g) → X) × Y) : ℝ) ≤ _
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  simp only [div_inv_eq_mul] at nL nP
  change (Nat.card X : ℝ) ≤ _ at nL
  change (Nat.card Y : ℝ) ≤ _ at nP
  calc
    _ ≤ 2 * (((2*R*sqrt e+1)^(4*g^2))^(2*g) * (2*(M*sqrt (m+2))*e+1)^(16*g^4)) := by gcongr
    _ = _ := by rw [← pow_mul, show 4*g^2*(2*g) = 8*g^3 by ring]; ring
end GeometricBounds
