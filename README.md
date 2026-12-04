# Vantieghem's theorem

For every natural number `n ≥ 3`, `n` is prime if and only if `∏_{k=1}^{n-1} (2^k − 1) ≡ n (mod 2^n − 1)`, as an ordinary congruence of integers. The two polynomial versions in the source are not part of this statement.

**Source:** Wikipedia, "Vantieghem's theorem"; E. Vantieghem, "On a congruence only holding for primes", *Indag. Math. (N.S.)* 2 (1991) 253–255.
**Status:** verified, Tier 3.

## What is checked

`Theorems/Vantieghem/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

**Prime direction:** for a prime `p` and a primitive `p`-th root of unity `ζ`, `∏_{k=1}^{p-1} (1 − ζ^k) = Φ_p(1) = p`. So `∏ (X^k − 1) − p` vanishes at `ζ`, hence is divisible by the cyclotomic polynomial `Φ_p` in `ℤ[X]` (via the minimal polynomial), and evaluating at `2` gives divisibility by `Φ_p(2) = 2^p − 1`. **Composite direction:** with `q = minFac n` and `d = n / q`, `2^d − 1` divides both the product and `2^n − 1`, so the congruence would force `2^d − 1 ∣ n`. This is impossible, since `2^d − 1 > d² ≥ n` for `d ≥ 5`, and `d ≤ 4` is checked by cases.

Main Mathlib lemmas: `Polynomial.cyclotomic_eq_minpoly`, `Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots`, `Polynomial.eval_one_cyclotomic_prime`, `minpoly.isIntegrallyClosed_dvd`, `Complex.isPrimitiveRoot_exp`, `IsPrimitiveRoot.pow_inj`, `IsPrimitiveRoot.eq_pow_of_pow_eq_one`, `Nat.minFac_sq_le_self`, `sub_one_dvd_pow_sub_one`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
