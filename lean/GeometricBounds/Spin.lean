/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.CliffordAlgebra.Inversion
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

@[expose] public section
namespace GeometricBounds
open CliffordAlgebra

/-- A hyperbolic pair gives a multiplicative section of the reversion norm
on even Clifford similitudes. Its elements are actual products of two vectors
in the Lipschitz group, and the section preserves every principal level condition. -/
theorem hyperbolic_spin_section.{u,v} {R : Type u} [CommRing R] {M : Type v}
    [AddCommGroup M] [Module R M] (Q : QuadraticForm R M) (e f : M)
    (he : Q e = 0) (hf : Q f = 0) (hef : QuadraticMap.polar Q e f = -1) :
    ∃ s : Rˣ →* (CliffordAlgebra Q)ˣ, ∀ u : Rˣ,
      (s u : CliffordAlgebra Q) = ι Q (e - f) * ι Q (e - (u:R) • f) ∧
      s u ∈ lipschitzGroup Q ∧ (s u : CliffordAlgebra Q) ∈ even Q ∧
      reverse (s u : CliffordAlgebra Q) * (s u : CliffordAlgebra Q) =
        algebraMap R _ (u : R) ∧
      ∀ I : Ideal R, (u : R) - 1 ∈ I →
        (s u : CliffordAlgebra Q) - 1 ∈ I • (⊤ : Submodule R (CliffordAlgebra Q)) := by
  let x (r : R) := e - r • f
  have qx (r : R) : Q (x r) = r := by
    change Q (e - r • f) = r
    rw [sub_eq_add_neg, ← neg_smul, QuadraticMap.map_add Q, Q.map_smul, he, hf,
      Q.polar_smul_right, hef]
    simp
  let A := ι Q (x 1)
  let F := ι Q f
  let p := -(A * F)
  have aa : A * A = 1 := by simp [A, ι_sq_scalar, qx]
  have ff : F * F = 0 := by simp [F, ι_sq_scalar, hf]
  have swap : F * A = -1 - A * F := by
    apply eq_sub_of_add_eq
    rw [add_comm]
    have h := ι_mul_ι_add_swap (Q := Q) e f
    rw [hef, map_neg, map_one] at h
    simpa [A,x,F,sub_mul,mul_sub,show ι Q f * ι Q f = 0 from ff] using h
  have pp : p * p = p := calc
    _ = A * (F * A) * F := by simp [p, mul_assoc]
    _ = p := by rw [swap]; simp [p, mul_sub, sub_mul, mul_assoc, ff]
  let l (r : R) := 1 + (r-1) • p
  have product (r : R) : l r = A * ι Q (x r) := by
    have h : ι Q (x r) = A - (r-1) • F := by
      simp only [A,x,F,map_sub,map_smul,one_smul,sub_smul]
      abel
    rw [h,mul_sub,aa,mul_smul_comm]
    simp [l,p,sub_eq_add_neg]
  let lift : R →* CliffordAlgebra Q := {
    toFun := l
    map_one' := by simp [l]
    map_mul' := by
      intro a b
      simp only [l, add_mul, mul_add, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm,
        pp, smul_smul]
      rw [show a*b-1 = (b-1)+(a-1)+(b-1)*(a-1) by ring]
      simp only [add_smul]
      abel
  }
  let s := Units.map lift
  refine ⟨s, fun u => ?_⟩
  have su : (s u : CliffordAlgebra Q) = A * ι Q (x (u:R)) := product _
  have hu' : IsUnit (ι Q (x (u:R))) := isUnit_ι_of_isUnit Q (by rw [qx]; exact u.isUnit)
  have hA : IsUnit A := isUnit_ι_of_isUnit Q (by rw [qx]; exact isUnit_one)
  have hm1 : hA.unit ∈ lipschitzGroup Q :=
    Subgroup.subset_closure (show ∃ m, ι Q m = (hA.unit : CliffordAlgebra Q) from ⟨x 1, hA.unit_spec.symm⟩)
  have hmu : hu'.unit ∈ lipschitzGroup Q :=
    Subgroup.subset_closure (show ∃ m, ι Q m = (hu'.unit : CliffordAlgebra Q) from ⟨_, hu'.unit_spec.symm⟩)
  refine ⟨by simpa [A,x] using su, ?_, ?_, ?_, ?_⟩
  · have : s u = hA.unit * hu'.unit := Units.ext (by simpa only [Units.val_mul, IsUnit.unit_spec] using su)
    exact this ▸ (lipschitzGroup Q).mul_mem hm1 hmu
  · rw [su]
    exact ι_mul_ι_mem_evenOdd_zero Q _ _
  · rw [su, reverse.map_mul, reverse_ι, show reverse A = A from reverse_ι _]
    calc
      _ = ι Q (x (u:R)) * (A*A) * ι Q (x (u:R)) := by simp only [mul_assoc]
      _ = _ := by rw [aa,mul_one,ι_sq_scalar,qx]
  · intro I h
    change 1 + ((u:R)-1) • p - 1 ∈ _
    rw [add_sub_cancel_left]
    exact Submodule.smul_mem_smul h Submodule.mem_top
end GeometricBounds
