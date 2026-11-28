import Mathlib

/-!
# OEIS A037096: exact multiplicity of X + 1
The coefficients are the n-th binary digits of powers of 3, over F_2.
For n ≥ 3 the exact multiplicity is 3 * 2^(n-2) - 1.
Target: Lean 4 / Mathlib 4.36.0. Revised after first compiler diagnostics; kernel recheck required.
-/

namespace A037096
open Polynomial Finset
open scoped BigOperators

abbrev F := ZMod 2
abbrev R := Polynomial F

/-- Reduction into ZMod 2 takes the parity of the indicated quotient. -/
def bit (n k : ℕ) : F := ((3 ^ k / 2 ^ n : ℕ) : F)

/-- A polynomial of consecutive coefficients, starting at exponent zero. -/
noncomputable def block (b : ℕ → F) (s : ℕ) : ℕ → R
  | 0 => 0
  | l + 1 => block b s l + C (b (s + l)) * X ^ l

/-- The polynomial represented by the binary digits of A037096(n). -/
noncomputable def P (n : ℕ) : R := block (bit n) 0 (2 ^ n)

 theorem block_eq_sum (b : ℕ → F) (s l : ℕ) :
    block b s l = ∑ i ∈ range l, C (b (s + i)) * X ^ i := by
  induction l with
  | zero => simp [block]
  | succ l ih => rw [block, Finset.sum_range_succ, ih]

 theorem P_eq_sum (n : ℕ) :
    P n = ∑ k ∈ range (2 ^ n), C (bit n k) * X ^ k := by
  simpa only [P, zero_add] using block_eq_sum (bit n) 0 (2 ^ n)

 theorem block_add (b : ℕ → F) (s l m : ℕ) :
    block b s (l + m) = block b s l + X ^ l * block b (s + l) m := by
  induction m with
  | zero => simp [block]
  | succ m ih =>
      change block b s (l + m) + C (b (s + (l + m))) * X ^ (l + m) =
        block b s l + X ^ l * (block b (s + l) m + C (b ((s + l) + m)) * X ^ m)
      rw [ih, pow_add, Nat.add_assoc]
      ring

 theorem block_congr (b c : ℕ → F) (s t l : ℕ)
    (h : ∀ i < l, b (s+i) = c (t+i)) : block b s l = block c t l := by
  induction l with
  | zero => rfl
  | succ l ih =>
      simp only [block]
      rw [ih (fun i hi => h i (by omega)), h l (by omega)]

 noncomputable def geom : ℕ → R
  | 0 => 0
  | l + 1 => geom l + X ^ l

 theorem geom_add (l m : ℕ) :
    geom (l+m) = geom l + X ^ l * geom m := by
  induction m with
  | zero => simp [geom]
  | succ m ih =>
      change geom (l + m) + X ^ (l + m) =
        geom l + X ^ l * (geom m + X ^ m)
      rw [ih, pow_add]
      ring

 theorem block_flip (b : ℕ → F) (s t l : ℕ)
    (h : ∀ i < l, b (t+i) = b (s+i) + 1) :
    block b t l = block b s l + geom l := by
  induction l with
  | zero => simp [block, geom]
  | succ l ih =>
      simp only [block, geom]
      rw [ih (fun i hi => h i (by omega)), h l (by omega), map_add, map_one]
      ring

 theorem one_add_one_F : (1 : F) + 1 = 0 := by decide
 theorem one_add_one_R : (1 : R) + 1 = 0 := by
  have h := congrArg (C : F →+* R) one_add_one_F
  simpa only [map_add, map_one, map_zero] using h

/-- An elementary lifting-the-exponent identity, with explicit odd quotient. -/
 theorem power3_odd (t : ℕ) :
    ∃ a : ℕ, 3 ^ (2 ^ (t+1)) = 1 + 2 ^ (t+3) * (2*a+1) := by
  induction t with
  | zero => exact ⟨0, by decide⟩
  | succ t ih =>
      obtain ⟨a, ha⟩ := ih
      refine ⟨a + 2 ^ (t+1) * (2*a+1)^2, ?_⟩
      have hL : (2 : ℕ) ^ (t+1+1) = 2 ^ (t+1) * 2 := by rw [pow_succ]
      have hM : (2 : ℕ) ^ (t+1+3) = 2 ^ (t+3) * 2 := by
        rw [show t+1+3 = t+3+1 by omega, pow_succ]
      have hM' : (2 : ℕ) ^ (t+3) = 4 * 2 ^ (t+1) := by
        rw [show t+3 = (t+1)+2 by omega, pow_add]
        ring
      rw [hL, pow_mul (3 : ℕ) (2^(t+1)) 2, ha, hM, hM']
      ring

/-- The bit at distance 2^(n-2) is complemented, for n = t+3. -/
 theorem bit_shift (t k : ℕ) :
    bit (t+3) (k + 2 ^ (t+1)) = bit (t+3) k + 1 := by
  obtain ⟨a, ha⟩ := power3_odd t
  have he : 3^k * (1 + 2^(t+3)*(2*a+1)) =
      3^k + 2^(t+3)*(3^k*(2*a+1)) := by ring
  have hpos : 0 < (2 : ℕ)^(t+3) := by positivity
  unfold bit
  rw [pow_add, ha, he, Nat.add_mul_div_left _ _ hpos]
  push_cast
  simp [show (3 : F) = 1 by decide, show (2 : F) = 0 by decide]

 theorem bit_period (t k : ℕ) :
    bit (t+3) (k + 2 ^ (t+1) + 2 ^ (t+1)) = bit (t+3) k := by
  rw [bit_shift, bit_shift, add_assoc, one_add_one_F, add_zero]

/-- Frobenius in characteristic two, proved directly by repeated squaring. -/
 theorem frobenius (t : ℕ) : (X + 1 : R)^(2^t) = X^(2^t) + 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
      simp only [pow_succ (2 : ℕ) t, pow_mul, ih]
      calc
        (X^(2^t) + 1 : R)^2 = (X^(2^t))^2 + 1 + (1+1)*X^(2^t) := by ring
        _ = (X^(2^t))^2 + 1 := by rw [one_add_one_R, zero_mul, add_zero]

 theorem geom_pow (t : ℕ) : geom (2^t) = (X+1 : R)^(2^t-1) := by
  induction t with
  | zero => simp [geom]
  | succ t ih =>
      have hp : 0 < (2 : ℕ)^t := by positivity
      rw [pow_succ (2 : ℕ) t, Nat.mul_two, geom_add, ih]
      rw [show (2:ℕ)^t + 2^t - 1 = (2^t-1) + 2^t by omega, pow_add]
      rw [frobenius t]
      ring

/-- The exact cofactor has value one at X = 1. -/
 theorem factorization (t : ℕ) :
    ∃ Q : R, P (t+3) = (X+1)^(3 * 2^(t+1)-1) * Q ∧ Q.eval 1 = 1 := by
  let L : ℕ := 2^(t+1)
  let b : ℕ → F := bit (t+3)
  let B : R := block b 0 L
  let U : R := X+1
  have hL : 0 < L := by dsimp [L]; positivity
  have hsize : (2 : ℕ)^(t+3) = (L+L)+(L+L) := by
    dsimp [L]
    rw [show t+3 = (t+1)+2 by omega, pow_add]
    ring
  have hf (i : ℕ) : b (i+L) = b i + 1 := bit_shift t i
  have hp (i : ℕ) : b (i+L+L) = b i := bit_period t i
  have hflip : block b L L = B + geom L := by
    apply block_flip b 0 L L
    intro i _
    simpa only [Nat.add_comm L i, zero_add] using hf i
  have hrep : block b (L+L) (L+L) = block b 0 (L+L) := by
    apply block_congr b b (L+L) 0 (L+L)
    intro i _
    simpa only [zero_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp i
  have hP : P (t+3) = (1+X^(L+L)) * (B + X^L*(B+geom L)) := by
    change block b 0 (2^(t+3)) = _
    rw [hsize, block_add b 0 (L+L) (L+L), zero_add, hrep,
      block_add b 0 L L, zero_add, hflip]
    change (B + X^L*(B+geom L)) + X^(L+L)*(B + X^L*(B+geom L)) = _
    ring
  have hpow : X^L + 1 = U^L := (frobenius (t+1)).symm
  have hLL : L+L = 2^(t+2) := by
    dsimp [L]
    rw [pow_succ (2 : ℕ) (t+1), Nat.mul_two]
  have hpow2 : X^(L+L) + 1 = U^(L+L) := by
    rw [hLL]
    exact (frobenius (t+2)).symm
  have hg : geom L = U^(L-1) := geom_pow (t+1)
  have hs : U^L = U^(L-1)*U := by
    calc
      U^L = U^((L-1)+1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ L)]
      _ = U^(L-1)*U := pow_succ U (L-1)
  have he : 3*L-1 = (L+L)+(L-1) := by omega
  refine ⟨U*B + X^L, ?_, ?_⟩
  · change P (t+3) = U^(3*L-1) * (U*B + X^L)
    calc
      P (t+3) = (1+X^(L+L)) * (B + X^L*(B+geom L)) := hP
      _ = U^(L+L) * ((X^L+1)*B + X^L*U^(L-1)) := by
        rw [add_comm 1 (X^(L+L)), hpow2, hg]
        ring
      _ = U^(3*L-1) * (U*B + X^L) := by
        rw [hpow, hs, he, pow_add U (L+L) (L-1)]
        ring
  · dsimp [U]
    simp only [eval_add, eval_mul, eval_X, eval_one, eval_pow, one_pow,
      one_add_one_F, zero_mul, zero_add]

/-- The OEIS conjecture and the stronger claim of exact multiplicity. -/
 theorem exact_multiplicity (t : ℕ) :
    (X+1 : R)^(3*2^(t+1)-1) ∣ P (t+3) ∧
      ¬ (X+1 : R)^(3*2^(t+1)) ∣ P (t+3) := by
  let e : ℕ := 3*2^(t+1)-1
  have he : 3*2^(t+1) = e+1 := by
    dsimp [e]
    have hp : 0 < (2 : ℕ)^(t+1) := by positivity
    omega
  obtain ⟨Q, hQ, hval⟩ := factorization t
  change P (t+3) = (X+1 : R)^e * Q at hQ
  change (X+1 : R)^e ∣ P (t+3) ∧ ¬ (X+1 : R)^(3*2^(t+1)) ∣ P (t+3)
  rw [he]
  constructor
  · exact ⟨Q, hQ⟩
  · rintro ⟨S, hS⟩
    have hbase : (X+1 : R) ≠ 0 := by
      intro h
      have hc := congrArg (fun p : R => p.eval 0) h
      change (X+1 : R).eval 0 = (0 : R).eval 0 at hc
      rw [eval_add, eval_X, eval_one, zero_add, eval_zero] at hc
      exact one_ne_zero hc
    have hmul : (X+1 : R)^e * Q = (X+1)^e * ((X+1)*S) := by
      rw [← hQ, hS, pow_succ, mul_assoc]
    have hc : Q = (X+1)*S := mul_left_cancel₀ (pow_ne_zero _ hbase) hmul
    have hz := congrArg (fun p : R => p.eval 1) hc
    change Q.eval 1 = ((X+1)*S).eval 1 at hz
    rw [hval, eval_mul, eval_add, eval_X, eval_one, one_add_one_F, zero_mul] at hz
    exact one_ne_zero hz

 theorem oeis_conjecture (n : ℕ) (hn : 3 ≤ n) :
    (X+1 : R)^(3*2^(n-2)-1) ∣ P n ∧
      ¬ (X+1 : R)^(3*2^(n-2)) ∣ P n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = t+3 := ⟨n-3, by omega⟩
  rw [show t+3-2 = t+1 by omega]
  exact exact_multiplicity t

#print axioms factorization
#print axioms exact_multiplicity
#print axioms oeis_conjecture
end A037096
