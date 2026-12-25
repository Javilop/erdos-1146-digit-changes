module

public import Transfer
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat

/-! A rational dependence forces an exact gap, even with arbitrary signs.
No bound on the sizes of the coefficients is needed. -/
public section

namespace Audit
section Valuation
variable {q : ℕ} [Fact q.Prime]

private theorem large_sum {ι : Type*} (f : ι → ℚ) (a : ℚ) (s : Finset ι)
    (hi : ∀ i ∈ s, padicValRat q a < padicValRat q (f i)) :
    ∑ i ∈ s, f i = 0 ∨ padicValRat q a < padicValRat q (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl Finset.sum_empty
  | @insert i t hn ih =>
    rw [Finset.sum_insert hn]
    have he := hi i (Finset.mem_insert_self _ _)
    rcases ih (fun j hj => hi j (Finset.mem_insert_of_mem hj)) with hz | ht
    · rw [hz, add_zero]
      exact Or.inr he
    · by_cases hz : f i + ∑ j ∈ t, f j = 0
      · exact Or.inl hz
      exact Or.inr (padicValRat.lt_add_of_lt hz he ht)

/-- A finite zero sum of nonzero rationals has at least two summands
of minimum valuation. -/
theorem tied_minimum {ι : Type*} (f : ι → ℚ) (s : Finset ι) (hne : s.Nonempty)
    (hn : ∀ i ∈ s, f i ≠ 0) (hs : ∑ i ∈ s, f i = 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ padicValRat q (f i) = padicValRat q (f j) ∧
      ∀ k ∈ s, padicValRat q (f i) ≤ padicValRat q (f k) := by
  classical
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s (fun k => padicValRat q (f k)) hne
  refine ⟨i, hi, ?_⟩
  by_contra hb
  have high : ∀ j ∈ s.erase i, padicValRat q (f i) < padicValRat q (f j) := by
    intro j hj
    obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
    exact lt_of_le_of_ne (hmin j hj) (fun he => hb ⟨j, hj, hji.symm, he, hmin⟩)
  have he : ∑ j ∈ s.erase i, f j = -f i :=
    eq_neg_of_add_eq_zero_left ((Finset.sum_erase_add s f hi).trans hs)
  have hm := large_sum f (f i) _ high
  rw [he, padicValRat.neg] at hm
  exact hm.elim (fun h => hn i hi (neg_eq_zero.mp h)) (lt_irrefl _)

/-- Support s lists nonzero terms of the rational relation. x contains the
re-rooted coordinates and v the denominator exponents. A common shift c
is allowed, for example after clearing denominators. -/
theorem fixed_gap (q : ℕ) [Fact q.Prime] (s : Finset ℕ) (e x : ℕ → ℚ) (v : ℕ → ℤ)
    (c : ℤ) (hne : s.Nonempty) (he : ∀ i ∈ s, e i ≠ 0) (hx : ∀ i ∈ s, x i ≠ 0)
    (hv : ∀ i ∈ s, padicValRat q (x i) = c - v i)
    (hs : ∑ i ∈ s, e i * x i = 0) :
    ∃ i ∈ s, ∃ j ∈ s, j < i ∧
      v i - v j = padicValRat q (e i) - padicValRat q (e j) := by
  obtain ⟨i, hi, j, hj, hn, ht, _⟩ :=
    tied_minimum (q := q) (fun k => e k * x k) s hne
      (fun k hk => mul_ne_zero (he k hk) (hx k hk)) hs
  rw [padicValRat.mul (he i hi) (hx i hi), padicValRat.mul (he j hj) (hx j hj),
      hv i hi, hv j hj] at ht
  rcases lt_or_gt_of_ne hn with hl | hl
  · exact ⟨j, hj, i, hi, hl, by omega⟩
  · exact ⟨i, hi, j, hj, hl, by omega⟩

end Valuation

/-- A finite family of possible gaps bounds the number of bands over
all arrays simultaneously. No upper bound on the location of a gap is
used. The leftmost occurrence of each gap provides the interval anchor. -/
theorem cover_gaps {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {p K : α} {d e : ℕ} (hp : 32 ≤ p) (hk : 0 < K)
    (hk' : p*(p+1)*K ≤ 2^d) (he : K ≤ 2^e)
    (X : Finset α) (M : Set ℕ)
    (hit : ∀ i ∈ M, ∃ x ∈ X, ∃ R : α, 2^i ≤ R ∧ R ≤ 2*K*2^i ∧
        R/(p*K) ≤ x ∧ x ≤ (p+1)*R) :
    ∃ B : Finset ℕ, M ⊆ ↑B ∧ B.card ≤ X.card * (d+e+2) := by
  classical
  let ok (x : α) (i : ℕ) := ∃ R : α, 2^i ≤ R ∧ R ≤ 2*K*2^i ∧
        R/(p*K) ≤ x ∧ x ≤ (p+1)*R
  let head (x : α) := if h : ∃ i, ok x i then Nat.find h else 0
  let bands (x : α) := Finset.Icc (head x) (head x + d + e + 1)
  refine ⟨X.biUnion bands, ?_, ?_⟩
  · intro j hj
    obtain ⟨x, hx, S, hs, hs', hxs, hxs'⟩ := hit j hj
    have h : ok x j := ⟨S, hs, hs', hxs, hxs'⟩
    have hw : ∃ i, ok x i := ⟨j,h⟩
    obtain ⟨R, _, hr, _, hxr⟩ := Nat.find_spec hw
    refine Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_Icc.mpr ?_⟩
    simp only [head, dite_eq_left hw]
    exact ⟨Nat.find_min' hw h, band_spread hp hk hk' he hr hs hxs hxr⟩
  · refine Finset.card_biUnion_le_card_mul X bands (d+e+2) ?_
    intro x _
    rw [show bands x = Finset.Icc (head x) (head x + d + e + 1) from rfl, Nat.card_Icc]
    omega

end Audit
