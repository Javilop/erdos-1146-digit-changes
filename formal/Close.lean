module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! A finite geometric bound and the closing estimate for the scale induction. -/

public section

namespace Audit

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

/-- At growth factor at least two, the sum is bounded by twice the last
majorant. Only an upper estimate on each charge is required. -/
theorem charge_sum {D c F : α} (B : ℕ) (x : ℕ → α)
    (hD : 2 ≤ D) (hc : 0 ≤ c) (hF : 0 ≤ F)
    (hx : ∀ n ≤ B, x n ≤ c * D^n * F) :
    ∑ n ∈ Finset.range (B+1), x n ≤ 2 * c * D^B * F := by
  induction B with
  | zero =>
    have h := hx 0 le_rfl
    simp only [Nat.zero_add, Finset.sum_range_one, pow_zero] at h ⊢
    linarith only [h, mul_nonneg hc hF]
  | succ B ih =>
    have hp : 0 < D := by linarith only [hD]
    have h := ih (fun n hn => hx n (Nat.le_succ_of_le hn))
    have hg := mul_le_mul_of_nonneg_right hD (show 0 ≤ c * D^B * F by positivity)
    have ht := hx (B+1) le_rfl
    rw [Finset.sum_range_succ]
    rw [pow_succ] at ht ⊢
    linarith only [h, hg, ht]

/-- Absorb the initial term and all geometric charges into the next
power of D, including the endpoint B = 0. -/
theorem close_recurrence {D F U : α} (B : ℕ) (hD : 2 ≤ D) (hF : 0 ≤ F)
    (h : U ≤ D/2 * F + (D/4) * ∑ n ∈ Finset.range (B+1), D^n * F) :
    U ≤ D^(B+1) * F := by
  have hp : 0 < D := by linarith only [hD]
  have hs := charge_sum B (fun n => D^n * F) hD zero_le_one hF (by simp)
  have hg := mul_le_mul_of_nonneg_left hs (show 0 ≤ D/4 by positivity)
  have hb := mul_le_mul_of_nonneg_right (one_le_pow₀ (show 1 ≤ D by linarith only [hD]) (n := B))
    (show 0 ≤ D * F by positivity)
  rw [pow_succ]
  linarith only [h, hg, hb]

end Audit
