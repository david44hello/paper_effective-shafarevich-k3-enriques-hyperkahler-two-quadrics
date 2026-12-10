/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GeometricBounds.Legendre
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace GeometricBounds
open WeierstrassCurve
variable {K : Type*} [Field K] [CharZero K]

/-- The equation y² = x(x−1)(x−t) in Weierstrass coordinates. -/
def legendreCurve (t : K) : WeierstrassCurve K := ⟨0,-(1+t),0,t,0⟩

omit [CharZero K] in
theorem legendre_discriminant (t : K) : (legendreCurve t).Δ = 16*t^2*(t-1)^2 := by
  simp [legendreCurve, WeierstrassCurve.Δ, b₂,b₄,b₆,b₈]
  ring

theorem legendre_elliptic (t : K) (ht : t ≠ 0) (ht' : t ≠ 1) : (legendreCurve t).IsElliptic := by
  constructor
  rw [legendre_discriminant, isUnit_iff_ne_zero]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ht)) (pow_ne_zero _ (sub_ne_zero.mpr ht'))

theorem legendre_j (t : K) (ht : t ≠ 0) (ht' : t ≠ 1) :
    letI := legendre_elliptic t ht ht'
    (legendreCurve t).j = 256*(t*(t-1)+1)^3/(t*(t-1))^2 := by
  let := legendre_elliptic t ht ht'
  rw [j_eq, legendre_discriminant]
  have ht1 := sub_ne_zero.mpr ht'
  have hc : (legendreCurve t).c₄ = 16*(t*(t-1)+1) := by
    simp [legendreCurve, c₄,b₂,b₄]
    ring
  rw [hc]
  field_simp
  ring
end GeometricBounds
