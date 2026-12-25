module

public import Close
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The cutoff in Lemma 6 tests the lower endpoint of the band. -/
public section

namespace Audit

/-- Every side below one, or in a dyadic band starting before the
copying threshold, is less than twice the threshold. -/
theorem short_side {p r : ℝ} (hp : 32 ≤ p)
    (h : r < 1 ∨ ∃ b : ℝ, b ≤ r ∧ r < 2*b ∧ b < 4096*p) :
    r < 8192*p := by
  rcases h with hr | ⟨_, _, hr, hb⟩
  · linarith
  · linarith

/-- The area estimate supplies ∑ r ≤ H + F and H ≤ F for this subfamily.
This covers the whole band even when it straddles the threshold. -/
theorem small_charge {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    {p H F ε : ℝ} (hp : 32 ≤ p) (he : 0 ≤ ε) (he' : ε ≤ 1) (hh : H ≤ F)
    (hr : ∀ i ∈ s, 0 < r i)
    (ht : ∀ i ∈ s, r i < 1 ∨ ∃ b : ℝ, b ≤ r i ∧ r i < 2*b ∧ b < 4096*p)
    (hs : ∑ i ∈ s, r i ≤ H + F) :
    ∑ i ∈ s, (r i) ^ ((2:ℝ) - ε) ≤ 16384*p*F := by
  have hp' : 1 ≤ 8192*p := by linarith
  have hl : ∑ i ∈ s, r i ≤ 2*F := by linarith
  calc
    _ ≤ ∑ i ∈ s, 8192*p*r i := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hx := hr i hi
      have ha := Real.rpow_le_rpow hx.le (short_side hp (ht i hi)).le
        (show 0 ≤ 1-ε by linarith)
      have hb := Real.rpow_le_rpow_of_exponent_le hp' (show 1-ε ≤ 1 by linarith)
      rw [Real.rpow_one] at hb
      rw [show (2:ℝ) - ε = (1-ε)+1 by ring, Real.rpow_add hx, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (ha.trans hb) hx.le
    _ = 8192*p*(∑ i ∈ s, r i) := (Finset.mul_sum ..).symm
    _ ≤ 8192*p*(2*F) := mul_le_mul_of_nonneg_left hl (by linarith)
    _ = _ := by ring

/-- Explicit constants for the closing inequality, including the bands
whose upper endpoint lies above the cutoff. -/
theorem absorb_bands {p U F D : ℝ} (B : ℕ) (hp : 32 ≤ p) (hf : 0 ≤ F)
    (hd : D = 2^100*p^8)
    (hc : 96*U ≤ (4+16384*p)*F +
      (2^33*p^2) * ∑ n ∈ Finset.range (B+1), D^n * F) :
    U ≤ D^(B+1) * F := by
  have hp' : (1:ℝ) ≤ p := by linarith
  have h1 : p ≤ p^2 := by nlinarith
  have h2 : p^2 ≤ p^8 := pow_le_pow_right₀ hp' (by decide)
  have hD : 2 ≤ D := by linarith
  have hsum : 0 ≤ ∑ n ∈ Finset.range (B+1), D^n * F :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (by linarith) _) hf
  apply close_recurrence B hD hf
  have h3 := mul_le_mul_of_nonneg_right (show 4+16384*p ≤ 96*(D/2) by linarith) hf
  have h4 := mul_le_mul_of_nonneg_right (show 2^33*p^2 ≤ 96*(D/4) by linarith) hsum
  linarith only [hc, h3, h4]

end Audit
