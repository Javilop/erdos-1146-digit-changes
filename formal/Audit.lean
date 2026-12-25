module
public import Transfer
public import Close
public import Edge
public import Gap

public section
namespace Interface

theorem dyadic_mod_three (i : ℕ) : (2 : ℤ)^i % 3 ≠ 0 := Audit.dyadic_mod_three i

theorem dyadic_gap (n : ℤ) (i : ℕ) (h : (2 : ℤ)^i ≤ 24 * |n|) :
    (2 : ℤ)^i + 1 ≤ 24 * |n| := Audit.dyadic_gap n i h

theorem numerator_transfer (n e : ℤ) (i u : ℕ)
    (h : (2 : ℤ)^i ≤ 24 * |n|) (he : 24 * |e| < (2 : ℤ)^u) :
    (2 : ℤ)^(u+i) ≤ 24 * |2^u * n + e| := Audit.numerator_transfer n e i u h he

theorem site_transfer (m a : ℤ) (i v j u : ℕ)
    (h : ∀ z : ℤ, 24 * |m * 3^j - z * 2^i| ≥ 2^i)
    (he : 32 * |a * 3^v - m * 2^u| * 3^j < 2^u) :
    ∀ z : ℤ, 24 * |a * 3^(v+j) - z * 2^(u+i)| ≥ 2^(u+i) := Audit.site_transfer m a i v j u h he

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

theorem scale_ratio {R S K x p : α} (hp : 32 ≤ p) (hk : 0 < K)
    (hs : S / (p*K) ≤ x) (hr : x ≤ (p+1)*R) : S ≤ (p+1)*p*K*R := Audit.scale_ratio hp hk hs hr

theorem band_spread {R S K L x p : α} {i j d e : ℕ}
    (hp : 32 ≤ p) (hk : 0 < K) (hk' : p*(p+1)*K ≤ 2^d) (hl' : L ≤ 2^e)
    (hr : R ≤ 2*L*2^i) (hs : 2^j ≤ S)
    (hxs : S / (p*K) ≤ x) (hxr : x ≤ (p+1)*R) :
    j ≤ i + d + e + 1 := Audit.band_spread hp hk hk' hl' hr hs hxs hxr

theorem charge_sum {D c F : α} (B : ℕ) (x : ℕ → α)
    (hD : 2 ≤ D) (hc : 0 ≤ c) (hF : 0 ≤ F)
    (hx : ∀ n ≤ B, x n ≤ c * D^n * F) :
    ∑ n ∈ Finset.range (B+1), x n ≤ 2 * c * D^B * F := Audit.charge_sum B x hD hc hF hx

theorem close_recurrence {D F U : α} (B : ℕ) (hD : 2 ≤ D) (hF : 0 ≤ F)
    (h : U ≤ D/2 * F + (D/4) * ∑ n ∈ Finset.range (B+1), D^n * F) :
    U ≤ D^(B+1) * F := Audit.close_recurrence B hD hF h

theorem short_side {p r : ℝ} (hp : 32 ≤ p)
    (h : r < 1 ∨ ∃ b : ℝ, b ≤ r ∧ r < 2*b ∧ b < 4096*p) :
    r < 8192*p :=
  Audit.short_side hp h

theorem small_charge {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    {p H F ε : ℝ} (hp : 32 ≤ p) (he : 0 ≤ ε) (he' : ε ≤ 1) (hh : H ≤ F)
    (hr : ∀ i ∈ s, 0 < r i)
    (ht : ∀ i ∈ s, r i < 1 ∨ ∃ b : ℝ, b ≤ r i ∧ r i < 2*b ∧ b < 4096*p)
    (hs : ∑ i ∈ s, r i ≤ H + F) :
    ∑ i ∈ s, (r i) ^ ((2:ℝ) - ε) ≤ 16384*p*F :=
  Audit.small_charge s r hp he he' hh hr ht hs

theorem absorb_bands {p U F D : ℝ} (B : ℕ) (hp : 32 ≤ p) (hf : 0 ≤ F)
    (hd : D = 2^100*p^8)
    (hc : 96*U ≤ (4+16384*p)*F +
      (2^33*p^2) * ∑ n ∈ Finset.range (B+1), D^n * F) :
    U ≤ D ^ (B+1) * F :=
  Audit.absorb_bands B hp hf hd hc

theorem tied_minimum {q : ℕ} [Fact q.Prime] {ι : Type*} (f : ι → ℚ) (s : Finset ι) (hne : s.Nonempty)
    (hn : ∀ i ∈ s, f i ≠ 0) (hs : ∑ i ∈ s, f i = 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ padicValRat q (f i) = padicValRat q (f j) ∧
      ∀ k ∈ s, padicValRat q (f i) ≤ padicValRat q (f k) :=
  Audit.tied_minimum (q := q) f s hne hn hs

theorem fixed_gap (q : ℕ) [Fact q.Prime] (s : Finset ℕ) (e x : ℕ → ℚ) (v : ℕ → ℤ)
    (c : ℤ) (hne : s.Nonempty) (he : ∀ i ∈ s, e i ≠ 0) (hx : ∀ i ∈ s, x i ≠ 0)
    (hv : ∀ i ∈ s, padicValRat q (x i) = c - v i)
    (hs : ∑ i ∈ s, e i * x i = 0) :
    ∃ i ∈ s, ∃ j ∈ s, j < i ∧
      v i - v j = padicValRat q (e i) - padicValRat q (e j) :=
  Audit.fixed_gap q s e x v c hne he hx hv hs

theorem cover_gaps {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {p K : α} {d e : ℕ} (hp : 32 ≤ p) (hk : 0 < K)
    (hk' : p*(p+1)*K ≤ 2^d) (he : K ≤ 2^e)
    (X : Finset α) (M : Set ℕ)
    (hit : ∀ i ∈ M, ∃ x ∈ X, ∃ R : α, 2^i ≤ R ∧ R ≤ 2*K*2^i ∧
        R/(p*K) ≤ x ∧ x ≤ (p+1)*R) :
    ∃ B : Finset ℕ, M ⊆ ↑B ∧ B.card ≤ X.card * (d+e+2) :=
  Audit.cover_gaps hp hk hk' he X M hit

end Interface

#print axioms Audit.dyadic_mod_three
#print axioms Audit.dyadic_gap
#print axioms Audit.numerator_transfer
#print axioms Audit.site_transfer
#print axioms Audit.scale_ratio
#print axioms Audit.band_spread
#print axioms Audit.charge_sum
#print axioms Audit.close_recurrence
#print axioms Audit.short_side
#print axioms Audit.small_charge
#print axioms Audit.absorb_bands
#print axioms Audit.tied_minimum
#print axioms Audit.fixed_gap
#print axioms Audit.cover_gaps
