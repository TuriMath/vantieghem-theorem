import Mathlib
import Theorems.Vantieghem.A

/-!
# Vantieghem's theorem — proof (Euler)

* Prime direction: `∏_{k=1}^{p-1} (X^k - 1) - p` vanishes at a primitive `p`-th root of unity `ζ`
  (because `∏ (1 - ζ^k) = Φ_p(1) = p`), hence is divisible by `Φ_p` in `ℤ[X]` (minimal
  polynomial), and evaluating at `2` gives divisibility by `Φ_p(2) = 2^p - 1`.
* Composite direction: for a proper divisor `d > 1` of `n`, `2^d - 1` divides both the product and
  `2^n - 1`, so the congruence would force `2^d - 1 ∣ n`; taking `d = n / minFac n` is impossible.
-/

namespace TuriMath.Vantieghem

open Polynomial

lemma prod_one_sub_pow {p : ℕ} (hp : p.Prime) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    ∏ k ∈ Finset.Ico 1 p, (1 - ζ ^ k) = p := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 := eval_one_cyclotomic_prime (R := ℂ) (p := p)
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod] at h1
  simp only [eval_sub, eval_X, eval_C] at h1
  rw [← h1]
  refine Finset.prod_bij (fun k _ => ζ ^ k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Ico] at hk
    rw [mem_primitiveRoots hp.pos]
    exact hζ.pow_of_coprime k (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => by
      have := Nat.le_of_dvd (by omega) h; omega)))
  · intro a ha b hb h
    rw [Finset.mem_Ico] at ha hb
    exact hζ.pow_inj (by omega) (by omega) h
  · intro μ hμ
    rw [mem_primitiveRoots hp.pos] at hμ
    have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨k, hk, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ.pow_eq_one
    refine ⟨k, ?_, rfl⟩
    rw [Finset.mem_Ico]
    refine ⟨?_, hk⟩
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exfalso
      have := hμ.ne_one hp.one_lt
      simp at this
    · exact h
  · intro k _; rfl

lemma prime_dir {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    (∏ k ∈ Finset.Ico 1 p, ((2 : ℤ) ^ k - 1)) ≡ (p : ℤ) [ZMOD (2 : ℤ) ^ p - 1] := by
  have : Fact p.Prime := ⟨hp⟩
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p) with hζdef
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  set Q : ℤ[X] := (∏ k ∈ Finset.Ico 1 p, ((X : ℤ[X]) ^ k - 1)) - C (p : ℤ) with hQ
  have hodd : Even (p - 1) := by
    rcases hp.eq_two_or_odd' with h | h
    · omega
    · exact (Nat.Odd.sub_odd h odd_one)
  have hval : aeval ζ Q = 0 := by
    have : ∏ k ∈ Finset.Ico 1 p, (ζ ^ k - 1) = p := by
      have e : ∀ k ∈ Finset.Ico 1 p, ζ ^ k - 1 = -(1 - ζ ^ k) := fun k _ => by ring
      rw [Finset.prod_congr rfl e, Finset.prod_neg, prod_one_sub_pow hp hζ]
      simp [hodd.neg_one_pow]
    simp [hQ, map_prod, this]
  have hdvd : cyclotomic p ℤ ∣ Q := by
    rw [cyclotomic_eq_minpoly hζ hp.pos]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hp.pos) hval
  have h2 := eval_dvd (x := (2 : ℤ)) hdvd
  have hc : (cyclotomic p ℤ).eval 2 = 2 ^ p - 1 := by
    rw [cyclotomic_prime, eval_finsetSum]
    simp only [eval_pow, eval_X]
    have := Nat.geomSum_eq (m := 2) le_rfl p
    zify at this
    rw [Nat.cast_sub (Nat.one_le_two_pow)] at *
    · simpa using this
  rw [hc] at h2
  simp only [hQ, eval_sub, eval_prod, eval_pow, eval_X, eval_one, eval_C] at h2
  exact (Int.modEq_iff_dvd.2 (by simpa using h2)).symm

lemma composite_dir {n : ℕ} (hn : 3 ≤ n) (hnp : ¬ n.Prime) :
    ¬ (∏ k ∈ Finset.Ico 1 n, ((2 : ℤ) ^ k - 1)) ≡ (n : ℤ) [ZMOD (2 : ℤ) ^ n - 1] := by
  intro h
  set q := n.minFac with hq
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  obtain ⟨d, hd⟩ : q ∣ n := Nat.minFac_dvd n
  have hsq : q * q ≤ n := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using this
  have hqd : q ≤ d := by
    by_contra hlt
    push_neg at hlt
    nlinarith [hqp.two_le]
  have hd2 : 2 ≤ d := le_trans hqp.two_le hqd
  have hdn : d < n := by rw [hd]; nlinarith [hqp.two_le]
  -- 2^d - 1 divides the modulus
  have hmod : (2 : ℤ) ^ d - 1 ∣ (2 : ℤ) ^ n - 1 := by
    rw [hd, mul_comm, pow_mul]
    exact sub_one_dvd_pow_sub_one _ _
  have hprod : (2 : ℤ) ^ d - 1 ∣ ∏ k ∈ Finset.Ico 1 n, ((2 : ℤ) ^ k - 1) :=
    Finset.dvd_prod_of_mem (fun k => (2 : ℤ) ^ k - 1) (Finset.mem_Ico.2 ⟨by omega, hdn⟩)
  have h1 : (2 : ℤ) ^ d - 1 ∣ (n : ℤ) := by
    have := (Int.ModEq.of_dvd hmod h)
    have h0 : (∏ k ∈ Finset.Ico 1 n, ((2 : ℤ) ^ k - 1)) ≡ 0 [ZMOD (2 : ℤ) ^ d - 1] :=
      (Int.modEq_zero_iff_dvd.2 hprod)
    exact (Int.modEq_zero_iff_dvd).1 (this.symm.trans h0)
  have h2 : (2 ^ d - 1 : ℕ) ∣ n := by
    have : ((2 ^ d - 1 : ℕ) : ℤ) = (2 : ℤ) ^ d - 1 := by
      rw [Nat.cast_sub Nat.one_le_two_pow]; simp
    exact Int.natCast_dvd_natCast.1 (this ▸ h1)
  have hle : 2 ^ d - 1 ≤ n := Nat.le_of_dvd (by omega) h2
  -- bounds: 2^d - 1 ≤ q * d ≤ d * d forces d ≤ 4
  have hd4 : d ≤ 4 := by
    by_contra hgt
    push_neg at hgt
    have h5 : d * d + 1 < 2 ^ d := by
      clear h2 hle hmod hprod h1 h hd hdn hsq hqd hqp hq
      induction d, hgt using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        rw [pow_succ]; nlinarith [ih (by omega)]
    have : n ≤ d * d := by rw [hd]; exact Nat.mul_le_mul_right d hqd
    have h6 := h5
    generalize 2 ^ d = t at h6 hle
    omega
  have hq4 : q ≤ 4 := le_trans hqd hd4
  interval_cases d <;> interval_cases q <;> first | omega | (exfalso; revert hqp; decide) | skip
  all_goals (simp_all <;> omega)

theorem main : A.Statement := by
  intro n hn
  constructor
  · intro hp
    exact prime_dir hp hn
  · intro h
    by_contra hnp
    exact composite_dir hn hnp h

end TuriMath.Vantieghem
