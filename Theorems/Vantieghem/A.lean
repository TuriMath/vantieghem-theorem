import Mathlib

/-!
# Vantieghem's theorem — statement A (Noether)

Source (Wikipedia, "Vantieghem's theorem"; Vantieghem, Indag. Math. (N.S.) 2 (1991)):
> a natural number *n* ≥ 3 is prime if and only if
> ∏_{1 ≤ k ≤ n−1} (2^k − 1) ≡ n mod (2^n − 1).
-/

namespace TuriMath.Vantieghem.A

/-- **Vantieghem's theorem.**

Mapping from the source quote to the Lean:
* "a natural number *n*"            ↦ `∀ n : ℕ`
* "*n* ≥ 3"                          ↦ hypothesis `3 ≤ n`
* "is prime"                         ↦ `n.Prime` (Mathlib's `Nat.Prime`)
* "if and only if"                   ↦ `↔`
* "∏_{1 ≤ k ≤ n−1}"                  ↦ `∏ k ∈ Finset.Ico 1 n` (k = 1, …, n − 1; `Ico` is half-open)
* "(2^k − 1)"                        ↦ `((2 : ℤ) ^ k - 1)`, computed in ℤ so `−` is true subtraction
* "≡ n mod (2^n − 1)"                ↦ `Int.ModEq ((2 : ℤ) ^ n - 1) _ (n : ℤ)`, ordinary integer congruence

Choices: ℕ for *n* because the source says "natural number"; ℤ for the product and modulus so
that no truncated subtraction occurs (every factor is ≥ 1 anyway, so this changes nothing). -/
def Statement : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (n.Prime ↔ (∏ k ∈ Finset.Ico 1 n, ((2 : ℤ) ^ k - 1)) ≡ (n : ℤ) [ZMOD (2 : ℤ) ^ n - 1])

/-! ## Sanity section -/

/-- The only hypothesis, `3 ≤ n`, can hold. -/
example : ∃ n : ℕ, 3 ≤ n := ⟨3, le_refl 3⟩

/-- Source worked example: n = 7, product = 615195 ≡ 7 (mod 127), and 7 is prime. -/
example : (∏ k ∈ Finset.Ico 1 7, ((2 : ℤ) ^ k - 1)) = 615195 := by decide
example : (∏ k ∈ Finset.Ico 1 7, ((2 : ℤ) ^ k - 1)) ≡ (7 : ℕ) [ZMOD (2 : ℤ) ^ 7 - 1] := by
  decide
example : (7 : ℕ).Prime := by norm_num

/-- Source worked example: n = 9, product = 19923090075 ≡ 301 (mod 511), so the congruence
with 9 fails, and 9 is composite. -/
example : (∏ k ∈ Finset.Ico 1 9, ((2 : ℤ) ^ k - 1)) = 19923090075 := by decide
example : (∏ k ∈ Finset.Ico 1 9, ((2 : ℤ) ^ k - 1)) ≡ 301 [ZMOD (2 : ℤ) ^ 9 - 1] := by decide
example : ¬ (∏ k ∈ Finset.Ico 1 9, ((2 : ℤ) ^ k - 1)) ≡ (9 : ℕ) [ZMOD (2 : ℤ) ^ 9 - 1] := by
  decide
example : ¬ (9 : ℕ).Prime := by norm_num

end TuriMath.Vantieghem.A
