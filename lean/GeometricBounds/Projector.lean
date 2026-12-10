/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

@[expose] public section
open Matrix
namespace GeometricBounds

/-- Denominator clearing for the trace-dual projector in Theorem 3.1.
A is a family of integral columns with Gram matrix kG for the pairing B.
The integral matrix T scales the columns by k det(G), is self-adjoint for B,
and satisfies the corresponding scaled idempotency and trace identities. -/
theorem scaled_gram_projector {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℤ) (B : Matrix ι ι ℤ)
    (G : Matrix κ κ ℤ) (k : ℤ) (hB : B.IsSymm) (hG : G.IsSymm)
    (gram : Aᵀ * B * A = k • G) :
    let T := A * G.adjugate * (Aᵀ * B)
    let c := k * G.det
    T * A = c • A ∧ T*T = c • T ∧ Tᵀ * B = B*T ∧ T.trace = c * Fintype.card κ := by
  let C := Aᵀ * B
  let T := A * G.adjugate * C
  let c := k * G.det
  have eq : C*A = k • G := gram
  have h1 : G.adjugate * (C*A) = c • 1 := by
    rw [eq,Matrix.mul_smul,Matrix.adjugate_mul,smul_smul]
  have hA : T * A = c • A := by
    unfold T
    rw [Matrix.mul_assoc,Matrix.mul_assoc,h1,Matrix.mul_smul,Matrix.mul_one]
  refine ⟨hA, ?_, ?_, ?_⟩
  · change T*T = c • T
    calc
      _ = ((T*A)*G.adjugate)*C := by simp [T, Matrix.mul_assoc]
      _ = _ := by rw [hA, Matrix.smul_mul, Matrix.smul_mul]
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hB.eq, Matrix.adjugate_transpose,
      hG.eq, Matrix.mul_assoc]
  · change (A * G.adjugate * C).trace = _
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm A, Matrix.mul_assoc, h1, Matrix.trace_smul, Matrix.trace_one,
      smul_eq_mul]
end GeometricBounds
