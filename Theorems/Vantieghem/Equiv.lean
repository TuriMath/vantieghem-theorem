import Mathlib
import Theorems.Vantieghem.A
import Theorems.Vantieghem.B

namespace TuriMath.Vantieghem

/-- The integer product of statement A is the cast of the natural product of statement B. -/
lemma prod_cast (n : ℕ) :
    (∏ k ∈ Finset.Ico 1 n, ((2 : ℤ) ^ k - 1)) =
      ((∏ k ∈ Finset.range (n - 1), (2 ^ (k + 1) - 1) : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.cast_prod, Nat.add_sub_cancel, Finset.range_eq_Ico]
  have h : ∀ i ∈ Finset.Ico 0 m, ((2 ^ (i + 1) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (i + 1) - 1 := by
    intro i _
    rw [Nat.cast_sub Nat.one_le_two_pow]
    simp
  rw [Finset.prod_congr rfl h,
    Finset.prod_Ico_add' (fun k : ℕ => ((2 : ℤ) ^ k - 1)) 0 m 1]

lemma mod_cast_iff (n : ℕ) (P : ℕ) :
    (P : ℤ) ≡ (n : ℤ) [ZMOD (2 : ℤ) ^ n - 1] ↔ P % (2 ^ n - 1) = n % (2 ^ n - 1) := by
  have : ((2 ^ n - 1 : ℕ) : ℤ) = (2 : ℤ) ^ n - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; simp
  rw [← this, Int.natCast_modEq_iff]
  rfl

/-- Statements A and B are equivalent: the integer congruence in A is the equality of
natural remainders in B, after identifying the two products. -/
theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro h n hn
    rw [← mod_cast_iff, ← prod_cast]
    exact h n hn
  · intro h n hn
    rw [prod_cast, mod_cast_iff]
    exact h n hn

end TuriMath.Vantieghem
