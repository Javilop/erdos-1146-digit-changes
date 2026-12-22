module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
The transfer at threshold 1/24 is entirely integral after clearing denominators.
The interval lemmas below apply to the real scale parameter, or more generally to
an ordered field. They take the comparison with a common valuation gap as input.
-/

public section

namespace Audit

/-- A power of two is never divisible by three. -/
theorem dyadic_mod_three (i : ℕ) : (2 : ℤ)^i % 3 ≠ 0 := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    rw [pow_succ]
    omega

/-- Clearing the threshold 1/24 at denominator 2^i leaves a full unit of slack. -/
theorem dyadic_gap (n : ℤ) (i : ℕ) (h : (2 : ℤ)^i ≤ 24 * |n|) :
    (2 : ℤ)^i + 1 ≤ 24 * |n| := by
  have hn := dyadic_mod_three i
  omega

/-- Transfer a single integer comparison after multiplying the denominator
by 2^u. The perturbation e is measured in units of the new numerator. -/
theorem numerator_transfer (n e : ℤ) (i u : ℕ)
    (h : (2 : ℤ)^i ≤ 24 * |n|) (he : 24 * |e| < (2 : ℤ)^u) :
    (2 : ℤ)^(u+i) ≤ 24 * |2^u * n + e| := by
  have hgap := mul_le_mul_of_nonneg_left (dyadic_gap n i h)
    (show (0 : ℤ) ≤ 2^u by positivity)
  have ht := abs_add_le ((2 : ℤ)^u * n + e) (-e)
  rw [add_neg_cancel_right, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2^u)] at ht
  rw [pow_add]
  linarith only [hgap, he, ht]

/-- Every counted site (i,j) for m gives a counted site (u+i,v+j) for a.
Both nearest-integer tests are expressed by comparison against every z.
No parity or positivity of a or m is needed for this implication. -/
theorem site_transfer (m a : ℤ) (i v j u : ℕ)
    (h : ∀ z : ℤ, 24 * |m * 3^j - z * 2^i| ≥ 2^i)
    (he : 32 * |a * 3^v - m * 2^u| * 3^j < 2^u) :
    ∀ z : ℤ, 24 * |a * 3^(v+j) - z * 2^(u+i)| ≥ 2^(u+i) := by
  intro z
  have herr : 24 * |(a * 3^v - m * 2^u) * 3^j| < 2^u := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 3^j)]
    have hp : (0 : ℤ) ≤ |a * 3^v - m * 2^u| * 3^j := by positivity
    linarith only [he, hp]
  have hid : a * 3^(v+j) - z * 2^(u+i) =
      2^u * (m * 3^j - z * 2^i) + (a * 3^v - m * 2^u) * 3^j := by
    rw [pow_add, pow_add]
    ring
  rw [hid]
  exact numerator_transfer _ _ i u (h z) herr

section Scales

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

/-- A common gap x (in logarithmic units) confines two scales to the
indicated factor, in this direction. Only one bound from each scale enters. -/
theorem scale_ratio {R S K x p : α} (hp : 32 ≤ p) (hk : 0 < K)
    (hs : S / (p*K) ≤ x) (hr : x ≤ (p+1)*R) : S ≤ (p+1)*p*K*R := by
  have hp' : 0 < p := by linarith only [hp]
  have h := (div_le_iff₀ (by positivity : 0 < p*K)).mp (hs.trans hr)
  linarith only [h]

/-- Dyadic indices for a fixed gap have bounded spread. Use L=1 and
e=0 for ordinary dyadic intervals, or L=K and any e with K ≤ 2^e
for enlarged bands. -/
theorem band_spread {R S K L x p : α} {i j d e : ℕ}
    (hp : 32 ≤ p) (hk : 0 < K) (hk' : p*(p+1)*K ≤ 2^d) (hl' : L ≤ 2^e)
    (hr : R ≤ 2*L*2^i) (hs : 2^j ≤ S)
    (hxs : S / (p*K) ≤ x) (hxr : x ≤ (p+1)*R) :
    j ≤ i + d + e + 1 := by
  have hp' : 0 < p := by linarith only [hp]
  have h1 : (2 : α)^j ≤ (p+1)*p*K*R := hs.trans (scale_ratio hp hk hxs hxr)
  have h2 : (2 : α)^j ≤ 2^(i+d+e+1) := calc
    (2 : α)^j ≤ (p+1)*p*K*(2*L*2^i) := h1.trans (mul_le_mul_of_nonneg_left hr (by positivity))
    _ = (2*2^i*(p*(p+1)*K))*L := by ring
    _ ≤ (2*2^i*(p*(p+1)*K))*2^e := mul_le_mul_of_nonneg_left hl' (by positivity)
    _ ≤ (2*2^i*2^d)*2^e :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk' (by positivity)) (by positivity)
    _ = 2^(i+d+e+1) := by
      rw [pow_add, pow_add, pow_add]
      ring
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : α) < 2)).mp h2

end Scales

end Audit
