/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace GeometricBounds
open NumberField Real Height

private lemma local_compare {K : Type*} [Field K] [CharZero K] (x : K) (hx : x ≠ 0) (hx' : x ≠ 1)
    (v : AbsoluteValue K ℝ) (arch : Bool)
    (hv : arch = false → IsNonarchimedean v)
    (h256 : if arch then v 256 = 256 else v 256 ≤ 1) :
    let u := x * (x-1)
    let j := 256*(u+1)^3/u^2
    let c := u^2/256
    6*log⁺ (v x) ≤ log⁺ (v j) + log (v c) + if arch then 19*log 2 else 0 := by
  let u := x*(x-1)
  let j : K := 256*(u+1)^3/u^2
  let c : K := u^2/256
  have hu : u ≠ 0 := mul_ne_zero hx (sub_ne_zero.mpr hx')
  have hc : c ≠ 0 := div_ne_zero (pow_ne_zero _ hu) (by norm_num)
  have hcpos := v.pos hc
  have c256 : v c * v 256 = v u ^ 2 := by
    rw [← v.map_mul, show c*256 = u^2 by dsimp [c]; field_simp, v.map_pow]
  have jc : v j * v c = v (u+1) ^ 3 := by
    rw [← v.map_mul, show j*c = (u+1)^3 by dsimp [j,c]; field_simp, v.map_pow]
  have mx : 1 ≤ max 1 (v x) := le_max_left ..
  have mu : 1 ≤ max 1 (v u) := le_max_left ..
  have hxc : v u = v x * v (x-1) := v.map_mul .. 
  let Z := max 1 (v j) * v c
  have zc : v c ≤ Z := le_mul_of_one_le_left hcpos.le (le_max_left ..)
  have zt : v (u+1)^3 ≤ Z := jc ▸ mul_le_mul_of_nonneg_right (le_max_right 1 (v j)) hcpos.le
  have hlocal : (max 1 (v x))^6 ≤ Z * (if arch then 2^19 else 1) := by
    cases arch with
    | false =>
      have ultr := hv rfl
      have hnormalize : (max 1 (v x))^2 ≤ max 1 (v u) := by
        rcases le_or_gt (v x) 1 with h | h
        · simp [max_eq_left h]
        · have vneg : v (-1 : K) < v x := by simpa using h
          have hs := ultr.add_eq_left_of_lt (map_neg_eq_map v) vneg
          rw [← sub_eq_add_neg] at hs
          rw [max_eq_right h.le, hxc, hs, sq]
          exact le_max_right .. 
      have hn : (max 1 (v u))^3 ≤ Z := by
        rcases lt_trichotomy (v u) 1 with h | h | h
        · have he := ultr.add_eq_right_of_lt (b := (1:K)) (map_neg_eq_map v) (show v u < v 1 by simpa)
          simpa [max_eq_left h.le, he] using zt
        · simp only [Bool.false_eq_true, ite_false] at h256
          have hh := mul_le_mul_of_nonneg_left h256 hcpos.le
          rw [c256, h, one_pow, mul_one] at hh
          simpa [h] using hh.trans zc
        · have he := ultr.add_eq_left_of_lt (b := u) (a := (1:K)) (map_neg_eq_map v) (show v 1 < v u by simpa)
          simpa [max_eq_right h.le, he] using zt
      have h := (pow_le_pow_left₀ (sq_nonneg _) hnormalize 3).trans hn
      simpa [← pow_mul] using h
    | true =>
      simp only [ite_true] at h256
      have triX : v x ≤ v (x-1)+1 := by simpa using v.add_le (x-1) 1
      have triU : v u ≤ v (u+1)+1 := by simpa using v.add_le (u+1) (-1)
      have tri1 : 1 ≤ v (u+1)+v u := by simpa using v.add_le (u+1) (-u)
      have hnormalize : (max 1 (v x))^2 ≤ 4 * max 1 (v u) := by
        by_cases h : 2 ≤ v x
        · rw [max_eq_right (by linarith : 1 ≤ v x)]
          nlinarith [mul_le_mul_of_nonneg_left triX (v.nonneg x), le_max_right 1 (v u),
            mul_nonneg (v.nonneg x) (show 0 ≤ v (x-1)-1 by linarith), hxc]
        · have hh : max 1 (v x) ≤ 2 := max_le (by norm_num) (le_of_not_ge h)
          nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ max 1 (v x)) hh 2]
      have hn : (max 1 (v u))^3 ≤ 8192*Z := by
        by_cases h : 2 ≤ v u
        · rw [max_eq_right (by linarith : 1 ≤ v u)]
          have hh : v u ≤ 2*v (u+1) := by linarith
          nlinarith [pow_le_pow_left₀ (v.nonneg u) hh 3, zt, v.nonneg (u+1),
            show 0 ≤ Z by linarith]
        · by_cases h' : (1:ℝ)/2 ≤ v u
          · have hh : max 1 (v u) ≤ 2 := max_le (by norm_num) (le_of_not_ge h)
            rw [h256] at c256
            nlinarith [pow_le_pow_left₀ (show 0 ≤ max 1 (v u) by linarith) hh 3,
              pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) h' 2]
          · rw [max_eq_left (by linarith : v u ≤ 1), one_pow]
            have hh : (1:ℝ)/2 ≤ v (u+1) := by linarith
            nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hh 3]
      have hh := pow_le_pow_left₀ (sq_nonneg _) hnormalize 3
      simp only [← pow_mul, mul_pow] at hh
      norm_num at hh ⊢
      linarith
  have hl := log_le_log (pow_pos (zero_lt_one.trans_le mx) _) hlocal
  rw [log_pow, log_mul (mul_pos (zero_lt_one.trans_le (le_max_left ..)) hcpos).ne' (by cases arch <;> norm_num),
    show log Z = log (max 1 (v j)) + log (v c) from log_mul (zero_lt_one.trans_le (le_max_left ..)).ne' hcpos.ne'] at hl
  change 6*log⁺ (v x) ≤ log⁺ (v j) + log (v c) + _
  rw [posLog_eq_log_max_one (v.nonneg _), posLog_eq_log_max_one (v.nonneg _)]
  cases arch <;> simpa [log_pow] using hl

private lemma finite_log_support {K : Type*} [Field K] [NumberField K]
    (z : K) (f : ℝ → ℝ) (h1 : f 1 = 0) (h0 : z = 0 → f 0 = 0) :
    (fun w : FinitePlace K => f (w z)).HasFiniteSupport := by
  by_cases hz : z = 0
  · simp [hz, h0 hz, Function.HasFiniteSupport]
  · apply (FinitePlace.hasFiniteMulSupport hz).subset
    intro w hw
    contrapose! hw
    simp only [Function.mem_mulSupport, not_not] at hw
    simp [Function.mem_support, hw, h1]

private lemma log_product_formula {K : Type*} [Field K] [NumberField K] {c : K} (hc : c ≠ 0) :
    (∑ w : InfinitePlace K, (w.mult : ℝ) * log (w c)) + ∑ᶠ w : FinitePlace K, log (w c) = 0 := by
  classical
  have pf := prod_abs_eq_one hc
  have hp : (∏ w : InfinitePlace K, w c ^ w.mult) ≠ 0 := left_ne_zero_of_mul (pf ▸ one_ne_zero)
  have hq : (∏ᶠ w : FinitePlace K, w c) ≠ 0 := right_ne_zero_of_mul (pf ▸ one_ne_zero)
  have h := congrArg log pf
  rw [log_mul hp hq, log_prod (fun w _ => (pow_pos (w.val.pos hc) _).ne'),
    log_finprod (fun w : FinitePlace K => FinitePlace.pos_iff.mpr hc), log_one] at h
  simpa only [log_pow] using h

/-- Lemma 6.3. The absolute logarithmic height of the Legendre parameter is
at most one sixth the height of its j-invariant plus (19/6) log 2. -/
theorem legendre_height.{u} {K : Type u} [Field K] [NumberField K] (x : K)
    (hx : x ≠ 0) (hx' : x ≠ 1) :
    let u := x*(x-1)
    let j := 256*(u+1)^3/u^2
    logHeight₁ x / Module.finrank ℚ K ≤
      (logHeight₁ j / Module.finrank ℚ K + 19*log 2) / 6 := by
  classical
  let u := x*(x-1)
  let j : K := 256*(u+1)^3/u^2
  let c : K := u^2/256
  have hc : c ≠ 0 := div_ne_zero (pow_ne_zero _ (mul_ne_zero hx (sub_ne_zero.mpr hx'))) (by norm_num)
  have inf (w : InfinitePlace K) : 6*log⁺ (w x) ≤ log⁺ (w j) + log (w c) + 19*log 2 := by
    apply local_compare x hx hx' w.val true (by simp)
    simpa [InfinitePlace.coe_apply] using w.map_natCast 256
  have fin (w : FinitePlace K) : 6*log⁺ (w x) ≤ log⁺ (w j) + log (w c) := by
    have h := local_compare x hx hx' w.val false (fun _ => w.add_le)
      (by simpa using IsNonarchimedean.apply_natCast_le_one (f := w.val) (n := 256)
            (by simp) (map_one _) w.add_le)
    simpa only [Bool.false_eq_true, ite_false, add_zero, FinitePlace.coe_apply, u,j,c] using h
  have a := Finset.sum_le_sum (s := (Finset.univ : Finset (InfinitePlace K)))
    (fun w _ => mul_le_mul_of_nonneg_left (inf w) (Nat.cast_nonneg w.mult))
  simp only [mul_add, Finset.sum_add_distrib] at a
  simp_rw [mul_left_comm _ (6:ℝ)] at a
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq] at a
  have sx := finite_log_support x (fun z => log⁺ z) (by simp) (by simp)
  have sj := finite_log_support j (fun z => log⁺ z) (by simp) (by simp)
  have sc := finite_log_support c log log_one (by simp)
  have hsum : (fun w : FinitePlace K => log⁺ (w j) + log (w c)).HasFiniteSupport := by
    apply (sj.union sc).subset
    intro w hw
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hw (by simp [h.1, h.2])
  have b := finsum_le_finsum (g := fun w => log⁺ (w j) + log (w c))
    (f := fun w : FinitePlace K => 6*log⁺ (w x)) (by
      apply sx.subset
      intro w hw
      exact right_ne_zero_of_mul hw) hsum fin
  rw [← mul_finsum, finsum_add_distrib sj sc] at b
  have pf := log_product_formula hc
  have bound : 6*logHeight₁ x ≤ logHeight₁ j + Module.finrank ℚ K * (19*log 2) := by
    rw [NumberField.logHeight₁_eq, NumberField.logHeight₁_eq]
    linarith only [a,b,pf]
  change logHeight₁ x / _ ≤ (logHeight₁ j / _ + _) / 6
  have hdeg : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  field_simp
  linarith only [bound]

end GeometricBounds
