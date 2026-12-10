/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import GeometricBounds.LegendreCurve
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.Computability.Ackermann
import Mathlib.Tactic.Linarith

/-! # UNREFEREED arithmetic inputs from the two announced inequalities
The stable-height formulation is parametrized by a family of abelian varieties
with its stable Faltings height and good reduction predicate. The local conductor
exponent for an elliptic curve is supplied by the geometric interpretation.
-/
@[expose] public section
noncomputable section
namespace GeometricBounds.Companion
open NumberField Real Height
variable {K : Type*} [Field K] [NumberField K]

def logDiscriminant (K : Type*) [Field K] [NumberField K] : ℝ := log |(discr K : ℝ)|

def conductorCost (S : Finset (FinitePlace K)) : ℝ :=
  (logDiscriminant K + ∑ v ∈ S, log (v.maximalIdeal.asIdeal.absNorm : ℝ)) / Module.finrank ℚ K

/-- UNREFEREED stable-height input, with the Faltings-normalized height. -/
def StableHeightInput {X : Type*} (g : ℕ) (height : X → ℝ)
    (good : X → Finset (FinitePlace K) → Prop) : Prop :=
  ∀ A S, good A S → ∀ n : ℕ, height A ≤
    ((g:ℝ)/2 + 1/((n:ℝ)+1)) * conductorCost S + ack 28 (g+n+Module.finrank ℚ K+5)

theorem normalized_height_bound {X : Type*} (g : ℕ) (height : X → ℝ)
    (good : X → Finset (FinitePlace K) → Prop) (input : StableHeightInput g height good)
    (A : X) (S : Finset (FinitePlace K)) (hA : good A S) (n : ℕ) :
    height A + (g:ℝ) / 2 * log π ≤ ((g:ℝ)/2+1/((n:ℝ)+1))*conductorCost S +
      ack 28 (g+n+Module.finrank ℚ K+5) + (g:ℝ) / 2 * log π :=
  add_le_add_left (input A S hA n) _

def szpiroConstant (D n : ℕ) : ℕ :=
  7 * 2 ^ (2 ^ ((D+3).factorial ^ 160 * (36*n+42)^2)) + 72

/-- UNREFEREED sharp Szpiro inequality for the j-height, with supplied tame conductor. -/
def SharpSzpiroInput (tame : WeierstrassCurve K → ℝ) : Prop :=
  ∀ (E : WeierstrassCurve K) [E.IsElliptic] (n : ℕ),
    logHeight₁ E.j / Module.finrank ℚ K ≤ ((6:ℝ)+1/((n:ℝ)+1)) *
      (tame E + logDiscriminant K / Module.finrank ℚ K) + szpiroConstant (Module.finrank ℚ K) n

/-- The cross-ratio step using the supplied sharp Szpiro inequality and the
unconditional Legendre comparison. -/
theorem cross_ratio_bound (tame : WeierstrassCurve K → ℝ) (input : SharpSzpiroInput tame)
    (x : K) (hx : x ≠ 0) (hx' : x ≠ 1) (n : ℕ) :
    logHeight₁ x / Module.finrank ℚ K ≤
      (((6:ℝ)+1/((n:ℝ)+1)) * (tame (legendreCurve x) +
        logDiscriminant K / Module.finrank ℚ K) + szpiroConstant (Module.finrank ℚ K) n + 19*log 2)/6 := by
  let := legendre_elliptic x hx hx'
  have h := input (legendreCurve x) n
  rw [legendre_j x hx hx'] at h
  exact (legendre_height x hx hx').trans (by gcongr)
end GeometricBounds.Companion
