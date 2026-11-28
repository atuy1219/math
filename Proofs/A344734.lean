import Mathlib

/-!
# OEIS A344734: divisibility checking numbers
Source: https://oeis.org/A344734
For m coprime to 10, f(m) is the least positive x such that m divides 10*x+1.
The residue classes 1, 3, 7, 9 have explicit affine formulas.
There is an initial exception at m=1 because x must be positive.
The indexing in `value` is zero-based: value n = OEIS a(n+1).
-/

namespace A344734

def IsLeastChecking (m x : ℕ) : Prop :=
  0 < x ∧ m ∣ (10*x+1) ∧
    ∀ y : ℕ, 0 < y → m ∣ (10*y+1) → x ≤ y

/-- The least multiplier s giving r*s = 1 modulo 10 yields the formula. -/
theorem formula_min (k r s c : ℕ)
    (hr : r < 10) (hx : 0 < s*k+c)
    (hsc : r*s = 10*c+1)
    (hs : ∀ q : ℕ, (r * (q % 10)) % 10 = 1 → s ≤ q) :
    IsLeastChecking (10*k+r) (s*k+c) := by
  have he : 10*(s*k+c)+1 = (10*k+r)*s := by
    calc
      10*(s*k+c)+1 = 10*k*s+(10*c+1) := by ring
      _ = 10*k*s+r*s := by rw [hsc]
      _ = (10*k+r)*s := by ring
  refine ⟨hx, ⟨s, he⟩, ?_⟩
  intro y hy hd
  obtain ⟨q, hq⟩ := hd
  have hm : (10*k+r) % 10 = r := by omega
  have hmod : (r * (q % 10)) % 10 = 1 := by
    have h := congrArg (fun z : ℕ => z % 10) hq
    change (10*y+1) % 10 = ((10*k+r)*q) % 10 at h
    rw [Nat.mul_mod (10*k+r) q 10, hm] at h
    omega
  have hle : (10*k+r)*s ≤ (10*k+r)*q :=
    Nat.mul_le_mul_left (10*k+r) (hs q hmod)
  omega

/-- The four affine formulas, with the exceptional first term handled below. -/
theorem residue_one (k : ℕ) (hk : 0 < k) :
    IsLeastChecking (10*k+1) k := by
  simpa using (formula_min k 1 1 0 (by decide) (by omega)
    (by decide) (by intro q h; omega))

theorem residue_three (k : ℕ) :
    IsLeastChecking (10*k+3) (7*k+2) := by
  exact formula_min k 3 7 2 (by decide) (by omega)
    (by decide) (by intro q h; omega)

theorem residue_seven (k : ℕ) :
    IsLeastChecking (10*k+7) (3*k+2) := by
  exact formula_min k 7 3 2 (by decide) (by omega)
    (by decide) (by intro q h; omega)

theorem residue_nine (k : ℕ) :
    IsLeastChecking (10*k+9) (9*k+8) := by
  exact formula_min k 9 9 8 (by decide) (by omega)
    (by decide) (by intro q h; omega)

theorem one_case : IsLeastChecking 1 1 := by
  refine ⟨by decide, ⟨11, by decide⟩, ?_⟩
  intro y hy _
  omega

/-- The zero-indexed list of positive integers coprime to 10. -/
def modulus (n : ℕ) : ℕ :=
  10*(n/4) + match n % 4 with
  | 0 => 1
  | 1 => 3
  | 2 => 7
  | _ => 9

/-- Closed form for the zero-indexed A344734 sequence. -/
def value (n : ℕ) : ℕ :=
  if n = 0 then 1 else
    match n % 4 with
    | 0 => n/4
    | 1 => 7*(n/4)+2
    | 2 => 3*(n/4)+2
    | _ => 9*(n/4)+8

/-- The formula really is the least positive checking number at every index. -/
theorem value_spec (n : ℕ) : IsLeastChecking (modulus n) (value n) := by
  by_cases hn : n = 0
  · subst n
    simpa [modulus, value] using one_case
  · have hc : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hc with h | h | h | h
    · have hk : 0 < n/4 := by omega
      simpa [modulus, value, hn, h] using (residue_one (n/4) hk)
    · simpa [modulus, value, hn, h] using (residue_three (n/4))
    · simpa [modulus, value, hn, h] using (residue_seven (n/4))
    · simpa [modulus, value, hn, h] using (residue_nine (n/4))

/-- Any number satisfying the original specification equals the closed form. -/
theorem spec_unique (m x y : ℕ)
    (hx : IsLeastChecking m x) (hy : IsLeastChecking m y) : x = y := by
  exact Nat.le_antisymm (hx.2.2 y hy.1 hy.2.1) (hy.2.2 x hx.1 hx.2.1)

/-- Chai Wah Wu's second-difference recurrence, for OEIS indices > 9. -/
theorem value_recurrence (n : ℕ) (hn : 0 < n) :
    value (n+8) + value n = 2 * value (n+4) := by
  have hn0 : n ≠ 0 := by omega
  have hn4 : n+4 ≠ 0 := by omega
  have hn8 : n+8 ≠ 0 := by omega
  have hm4 : (n+4) % 4 = n % 4 := by omega
  have hm8 : (n+8) % 4 = n % 4 := by omega
  have hd4 : (n+4) / 4 = n/4+1 := by omega
  have hd8 : (n+8) / 4 = n/4+2 := by omega
  have hc : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hc with h | h | h | h
  all_goals simp [value, hn0, hn4, hn8, hm4, hm8, hd4, hd8, h]
  all_goals omega

/-- Original recurrence in its subtraction form. -/
theorem value_recurrence_sub (n : ℕ) (hn : 0 < n) :
    value (n+8) = 2 * value (n+4) - value n := by
  have h := value_recurrence n hn
  omega

/-- Literal arithmetic progression including m=1 is false: 1,1,2. -/
theorem initial_exception :
    value 0 = 1 ∧ value 4 = 1 ∧ value 8 = 2 := by decide

/-- No common difference can include the exceptional initial term. -/
theorem not_arithmetic_from_start :
    ¬ ∃ d : ℕ, ∀ k : ℕ, value (4*(k+1)) = value (4*k)+d := by
  intro h
  obtain ⟨d, hd⟩ := h
  have h0 := hd 0
  have h1 := hd 1
  change value 4 = value 0+d at h0
  change value 8 = value 4+d at h1
  obtain ⟨v0, v4, v8⟩ := initial_exception
  omega

/-- Reproduce the first twelve values published in the OEIS. -/
example : (List.range 12).map value =
    [1,2,2,8,1,9,5,17,2,16,8,26] := by decide

#print axioms value_spec
#print axioms value_recurrence

end A344734
