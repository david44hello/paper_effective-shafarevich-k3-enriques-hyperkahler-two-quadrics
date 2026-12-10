/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Order.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace GeometricBounds

/-- The isotropic branch of the Enriques fixed-lattice argument. A finite group of
isometries of an even perfect integral lattice fixing a primitive isotropic vector
has a primitive fixed positive vector of square at most twice the group order.
Primitivity of the input is expressed by a dual functional taking value one. -/
theorem invariant_positive_of_isotropic.{u,v} {L : Type u} [AddCommGroup L]
    [Module.IsTorsionFree ℤ L] {G : Type v} [Group G] [Fintype G]
    (B : L ≃ₗ[ℤ] Module.Dual ℤ L) (sym : ∀ x y, B x y = B y x)
    (even : ∀ x, Even (B x x)) (ρ : G →* L ≃ₗ[ℤ] L)
    (iso : ∀ g x y, B (ρ g x) (ρ g y) = B x y)
    (w : L) (hw : ∀ g, ρ g w = w) (null : B w w = 0)
    (prim : ∃ ℓ : Module.Dual ℤ L, ℓ w = 1) :
    ∃ v : L, (∀ g, ρ g v = v) ∧ 0 < B v v ∧ B v v ≤ 2 * (Fintype.card G : ℤ) ∧
      ∀ (n : ℤ) (y : L), n • y = v → IsUnit n := by
  classical
  obtain ⟨ℓ,hℓ⟩ := prim
  let u := B.symm ℓ
  let t := ∑ g : G, ρ g u
  let N : ℤ := Fintype.card G
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  have ht (g : G) : ρ g t = t := by
    unfold t
    rw [map_sum]
    simp_rw [← LinearEquiv.mul_apply, ← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun h => ρ h u)
  have pair : B t w = N := by
    have h (g : G) : B (ρ g u) w = 1 := by
      rw [← hw g, iso]
      simpa [u] using hℓ
    simp [t, N, map_sum, LinearMap.sum_apply, h]
  obtain ⟨a,ha⟩ := even t
  let k := -((a-1)/N)
  have rem := Int.emod_add_mul_ediv (a-1) N
  have lo := Int.emod_nonneg (a-1) hN.ne'
  have hi := Int.emod_lt_of_pos (a-1) hN
  let z := t + k • w
  have sq : B z z = 2 * (a + N*k) := by
    simp only [z, map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
      zsmul_eq_mul, sym w t, null, pair, ha]
    push_cast
    ring
  have hz : 0 < B z z ∧ B z z ≤ 2*N := by
    rw [sq]
    dsimp [k]
    constructor <;> linarith
  let P (n : ℕ) := ∃ x : L, (∀ g, ρ g x = x) ∧ B x x = (n : ℤ) ∧ 0 < n
  have hit : P (B z z).toNat := ⟨z, fun g => by simp [z,ht,hw],
    (Int.toNat_of_nonneg hz.1.le).symm, (by omega)⟩
  have ex : ∃ n, P n := ⟨_,hit⟩
  obtain ⟨v,hv,hnorm,hpos⟩ := Nat.find_spec ex
  have hvpos : 0 < B v v := hnorm ▸ Int.natCast_pos.mpr hpos
  have hvle : B v v ≤ B z z := by
    rw [hnorm, ← Int.toNat_of_nonneg hz.1.le]
    exact_mod_cast Nat.find_min' ex hit
  refine ⟨v,hv,hvpos,hvle.trans hz.2,?_⟩
  intro n y hny
  have hscale : B v v = n^2 * B y y := by
    rw [← hny]
    simp only [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
    push_cast
    ring
  have hn : n ≠ 0 := by intro h; simp [h] at hscale; omega
  have hypos : 0 < B y y := pos_of_mul_pos_right (hscale ▸ hvpos) (sq_nonneg n)
  have hyfixed (g : G) : ρ g y = y := by
    apply smul_right_injective L hn
    change n • (ρ g y) = n • y
    rw [← (ρ g).map_smul, hny, hv]
  have hmin := Nat.find_min' ex (show P (B y y).toNat from
    ⟨y,hyfixed,(Int.toNat_of_nonneg hypos.le).symm,(by omega)⟩)
  have hle : B v v ≤ B y y := by
    rw [hnorm, ← Int.toNat_of_nonneg hypos.le]
    exact_mod_cast hmin
  rw [Int.isUnit_iff]
  by_contra! h
  have hn' : 1 < n^2 := by
    rcases le_or_gt n 0 with hn0 | hn0
    · have : n ≤ -2 := by omega
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (show n+2 ≤ 0 by omega) (show n-2 ≤ 0 by omega)]
    · have : 2 ≤ n := by omega
      nlinarith [sq_nonneg (n-2)]
  nlinarith [mul_pos (sub_pos.mpr hn') hypos]
end GeometricBounds
