import Mathlib

/-!
# Vantieghem's theorem — statement B (Gauss, blind formalizer)

Source (Wikipedia, "Vantieghem's theorem"; E. Vantieghem, Indag. Math. 1991):
> a natural number *n* ≥ 3 is prime if and only if
> ∏_{1 ≤ k ≤ n−1} (2^k − 1) ≡ n mod (2^n − 1).

Mapping, source → Lean:
* "a natural number n"                  → `∀ n : ℕ`
* "n ≥ 3"                               → hypothesis `3 ≤ n`
* "is prime"                            → `Nat.Prime n`
* "if and only if"                      → `↔`
* "∏_{1 ≤ k ≤ n−1}"                     → `∏ k ∈ Finset.range (n - 1)`, with index shifted `k ↦ k + 1`,
                                           so it runs over k + 1 = 1, …, n − 1
* "(2^k − 1)"                           → `(2 ^ (k + 1) - 1)` in ℕ; truncated subtraction is harmless
                                           since 2^(k+1) ≥ 1
* "≡ n mod (2^n − 1)"                   → equal remainders: `… % (2 ^ n - 1) = n % (2 ^ n - 1)`
                                           (in ℕ, 2^n − 1 ≥ 7 > 0 for n ≥ 3, so this is the
                                           ordinary integer congruence)

Phrasing choice: everything stays in ℕ with an explicit `%` remainder comparison, the most
elementary faithful form.
-/

namespace TuriMath.Vantieghem.B

/-- The product `∏_{k=1}^{n-1} (2^k - 1)`, written with a shifted index. -/
def mersenneProduct (n : ℕ) : ℕ := ∏ k ∈ Finset.range (n - 1), (2 ^ (k + 1) - 1)

/-- Vantieghem's theorem: for `n ≥ 3`, `n` is prime iff
`∏_{k=1}^{n-1} (2^k - 1) ≡ n (mod 2^n - 1)`. -/
def Statement : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (Nat.Prime n ↔
      (∏ k ∈ Finset.range (n - 1), (2 ^ (k + 1) - 1)) % (2 ^ n - 1) = n % (2 ^ n - 1))

/-! ## Sanity section -/

/-- The helper matches the product in `Statement`. -/
example (n : ℕ) : mersenneProduct n = ∏ k ∈ Finset.range (n - 1), (2 ^ (k + 1) - 1) := rfl

/-- The hypothesis `3 ≤ n` can hold, for both a prime and a composite `n`. -/
example : 3 ≤ 7 ∧ Nat.Prime 7 := ⟨by norm_num, by norm_num⟩
example : 3 ≤ 9 ∧ ¬ Nat.Prime 9 := ⟨by norm_num, by norm_num⟩

/-- The modulus is nonzero for `n ≥ 3`, so the congruence is not degenerate. -/
example (n : ℕ) (hn : 3 ≤ n) : 0 < 2 ^ n - 1 := by
  have : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  omega

/-! ## Concrete checks (the source's worked examples, plus small cases) -/

/-- n = 7: the product is 1·3·7·15·31·63 = 615195. -/
example : mersenneProduct 7 = 615195 := by decide

/-- n = 7: 615195 ≡ 7 (mod 127), and 7 is prime — the right side of the iff holds. -/
example : mersenneProduct 7 % (2 ^ 7 - 1) = 7 % (2 ^ 7 - 1) := by decide

/-- n = 9: the product is 19923090075. -/
example : mersenneProduct 9 = 19923090075 := by
  simp [mersenneProduct, Finset.prod_range_succ]

/-- n = 9: 19923090075 ≡ 301 (mod 511), not 9, and 9 is composite. -/
example : mersenneProduct 9 % (2 ^ 9 - 1) = 301 ∧ 9 % (2 ^ 9 - 1) = 9 := by
  simp [mersenneProduct, Finset.prod_range_succ]

/-- n = 3: 1·3 = 3 ≡ 3 (mod 7), and 3 is prime. -/
example : mersenneProduct 3 % (2 ^ 3 - 1) = 3 % (2 ^ 3 - 1) := by decide

/-- n = 4: 1·3·7 = 21 ≡ 6 ≢ 4 (mod 15), and 4 is composite. -/
example : mersenneProduct 4 % (2 ^ 4 - 1) = 6 ∧ 4 % (2 ^ 4 - 1) = 4 := by decide

/-- n = 5: 1·3·7·15 = 315 ≡ 5 (mod 31), and 5 is prime. -/
example : mersenneProduct 5 % (2 ^ 5 - 1) = 5 % (2 ^ 5 - 1) := by decide

end TuriMath.Vantieghem.B
