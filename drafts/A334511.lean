import Mathlib

/-!
# Rule 9, OEIS A334511
Independent proof of the single-seed eventual period, n >= 11.
Coordinates increase to the left, so the standard (left, centre, right)
arguments of rule9 are read at i+1, i, i-1 respectively.
The infinite integer-indexed configurations below are n-periodic lifts
of configurations on a ring. No finite-width assumption is an axiom.
-/
namespace A334511

abbrev Config := ℤ → Bool

def rule9 (l c r : Bool) : Bool := !l && (c == r)

def step (c : Config) : Config := fun i => rule9 (c (i+1)) (c i) (c (i-1))

def shift (c : Config) (a : ℤ) : Config := fun i => c (i+a)

-- In coordinates moving one cell per step, there are six words.
-- Odd phases specify zeros; even phases specify ones.
def mask (k : ℕ) (r : ℤ) : Bool :=
  match k with
  | 0 => decide (r = 0)
  | 1 => !(decide (r = 0 ∨ r = 1 ∨ r = 2))
  | 2 => decide (r = 0 ∨ r = 2)
  | 3 => !(decide (r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4))
  | 4 => decide (r = 0 ∨ r = 2 ∨ r = 3 ∨ r = 4)
  | _ => !(decide (r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 6))

def word (n : ℕ) (k : ℕ) : Config := fun i => mask k (i % (n : ℤ))

def next (k : ℕ) : ℕ := if k = 5 then 4 else k+1

-- All residues outside the exceptional interval are interchangeable.
def clip (r : ℤ) : ℤ := if 0 ≤ r ∧ r ≤ 6 then r else 7

lemma mask_clip (k : ℕ) (hk : k ≤ 5) (r : ℤ) : mask k r = mask k (clip r) := by
  by_cases h : 0 ≤ r ∧ r ≤ 6
  · rw [clip, if_pos h]
  · have h0 : r ≠ 0 := by omega
    have h1 : r ≠ 1 := by omega
    have h2 : r ≠ 2 := by omega
    have h3 : r ≠ 3 := by omega
    have h4 : r ≠ 4 := by omega
    have h6 : r ≠ 6 := by omega
    rw [clip, if_neg h]
    interval_cases k <;> simp [mask, h0, h1, h2, h3, h4, h6]

lemma clip_mod_sub (n : ℕ) (hn : 11 ≤ n) (i d : ℤ)
    (hd : 0 ≤ d) (hd' : d ≤ 2) :
    clip ((i-d) % (n : ℤ)) = clip (i % (n : ℤ) - d) := by
  have hnz : (n : ℤ) ≠ 0 := by omega
  have hnpos : 0 < (n : ℤ) := by omega
  have h0 := Int.emod_nonneg i hnz
  have hlt := Int.emod_lt_of_pos i hnpos
  rw [← Int.emod_sub_emod i (n : ℤ) d]
  by_cases h : 0 ≤ i % (n : ℤ) - d
  · have he : (i % (n : ℤ) - d) % (n : ℤ) = i % (n : ℤ) - d :=
      Int.emod_eq_of_lt h (by omega)
    rw [he]
  · have he : (i % (n : ℤ) - d + (n : ℤ)) % (n : ℤ) =
        i % (n : ℤ) - d + (n : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    have hm : (i % (n : ℤ) - d) % (n : ℤ) = i % (n : ℤ) - d + (n : ℤ) :=
      (Int.emod_eq_add_self_emod).trans he
    rw [hm]
    have ha : ¬ (0 ≤ i % (n : ℤ) - d + (n : ℤ) ∧
        i % (n : ℤ) - d + (n : ℤ) ≤ 6) := by omega
    have hb : ¬ (0 ≤ i % (n : ℤ) - d ∧ i % (n : ℤ) - d ≤ 6) := by omega
    simp only [clip, if_neg ha, if_neg hb]

-- This is the only finite truth-table check. It covers all widths,
-- because clip_mod_sub reduces their boundary cells to the same table.
lemma local_table (k : ℕ) (hk : k ≤ 5) (r : ℤ) (hr : 0 ≤ r) :
    rule9 (mask k (clip r)) (mask k (clip (r-1))) (mask k (clip (r-2))) =
      mask (next k) (clip r) := by
  by_cases h : r ≤ 8
  · interval_cases k <;> interval_cases r <;> decide
  · have h0 : ¬ (0 ≤ r ∧ r ≤ 6) := by omega
    have h1 : ¬ (0 ≤ r-1 ∧ r-1 ≤ 6) := by omega
    have h2 : ¬ (0 ≤ r-2 ∧ r-2 ≤ 6) := by omega
    simp only [clip, if_neg h0, if_neg h1, if_neg h2]
    interval_cases k <;> decide

lemma next_le (k : ℕ) (hk : k ≤ 5) : next k ≤ 5 := by
  unfold next
  split <;> omega

lemma moving_step (n : ℕ) (hn : 11 ≤ n) (k : ℕ) (hk : k ≤ 5) (i : ℤ) :
    rule9 (word n k i) (word n k (i-1)) (word n k (i-2)) = word n (next k) i := by
  unfold word
  rw [mask_clip k hk (i % (n : ℤ)),
      mask_clip k hk ((i-1) % (n : ℤ)),
      mask_clip k hk ((i-2) % (n : ℤ)),
      mask_clip (next k) (next_le k hk) (i % (n : ℤ)),
      clip_mod_sub n hn i 1 (by decide) (by decide),
      clip_mod_sub n hn i 2 (by decide) (by decide)]
  exact local_table k hk _ (Int.emod_nonneg _ (by omega))

lemma step_shift (n : ℕ) (hn : 11 ≤ n) (k : ℕ) (hk : k ≤ 5) (a : ℤ) :
    step (shift (word n k) a) = shift (word n (next k)) (a+1) := by
  funext i
  change rule9 (word n k (i+1+a)) (word n k (i+a)) (word n k (i-1+a)) =
    word n (next k) (i+(a+1))
  have h := moving_step n hn k hk (i+(a+1))
  rw [show i+1+a = i+(a+1) by ring,
      show i+a = i+(a+1)-1 by ring,
      show i-1+a = i+(a+1)-2 by ring]
  exact h

def orbit (n : ℕ) : ℕ → Config
  | 0 => word n 0
  | t+1 => step (orbit n t)

lemma orbit_prefix (n : ℕ) (hn : 11 ≤ n) (t : ℕ) (ht : t ≤ 4) :
    orbit n t = shift (word n t) (t : ℤ) := by
  induction t with
  | zero => funext i; simp [orbit, shift]
  | succ t ih =>
    have ht' : t ≤ 4 := by omega
    have hk : t ≤ 5 := by omega
    have hne : t ≠ 5 := by omega
    change step (orbit n t) = shift (word n (t+1)) ((t+1 : ℕ) : ℤ)
    rw [ih ht', step_shift n hn t hk]
    simp [next, hne, Nat.cast_add]

lemma orbit_tail (n : ℕ) (hn : 11 ≤ n) (t : ℕ) :
    orbit n (4+t) = shift (word n (if t % 2 = 0 then 4 else 5)) ((4+t : ℕ) : ℤ) := by
  induction t with
  | zero => simpa using orbit_prefix n hn 4 (by decide)
  | succ t ih =>
    change step (orbit n (4+t)) =
      shift (word n (if (t+1) % 2 = 0 then 4 else 5)) ((4+(t+1) : ℕ) : ℤ)
    rw [ih]
    by_cases h : t % 2 = 0
    · have h' : ¬ (t+1) % 2 = 0 := by omega
      simp only [if_pos h, if_neg h']
      simpa [next, Nat.cast_add] using step_shift n hn 4 (by decide) ((4+t : ℕ) : ℤ)
    · have h' : (t+1) % 2 = 0 := by omega
      simp only [if_neg h, if_pos h']
      simpa [next, Nat.cast_add] using step_shift n hn 5 (by decide) ((4+t : ℕ) : ℤ)

-- Access a small position without a wrap, or reduce a displaced position.
lemma word_small (n k : ℕ) (r : ℤ) (hr : 0 ≤ r) (hr' : r < (n : ℤ)) :
    word n k r = mask k r := by
  unfold word
  rw [Int.emod_eq_of_lt hr hr']

lemma word_add_small (n k : ℕ) (i d : ℤ) (hd : 0 ≤ d)
    (hd' : d < (n : ℤ)) (hs : i % (n : ℤ) + d < (n : ℤ))
    (hn : 11 ≤ n) : word n k (i+d) = mask k (i % (n : ℤ)+d) := by
  have h0 := Int.emod_nonneg i (show (n : ℤ) ≠ 0 by omega)
  unfold word
  have he : (i+d) % (n : ℤ) = i % (n : ℤ) + d := by
    calc
      _ = (i % (n : ℤ) + d % (n : ℤ)) % (n : ℤ) := Int.add_emod _ _ _
      _ = _ := by rw [Int.emod_eq_of_lt hd hd', Int.emod_eq_of_lt (by omega) hs]
  rw [he]

lemma A_one (n : ℕ) (i : ℤ) (h : word n 4 i = true) :
    i % (n : ℤ) = 0 ∨ i % (n : ℤ) = 2 ∨ i % (n : ℤ) = 3 ∨ i % (n : ℤ) = 4 := by
  exact of_decide_eq_true h

-- The local word 101 occurs at exactly one residue in phase A.
lemma marker_unique (n : ℕ) (hn : 11 ≤ n) (i : ℤ)
    (h0 : word n 4 i = true) (h1 : word n 4 (i+1) = false)
    (h2 : word n 4 (i+2) = true) : i % (n : ℤ) = 0 := by
  rcases A_one n i h0 with h | h | h | h
  · exact h
  · rw [word_add_small n 4 i 1 (by decide) (by omega) (by omega) hn, h] at h1
    norm_num [mask] at h1
  · rw [word_add_small n 4 i 1 (by decide) (by omega) (by omega) hn, h] at h1
    norm_num [mask] at h1
  · rw [word_add_small n 4 i 2 (by decide) (by omega) (by omega) hn, h] at h2
    norm_num [mask] at h2

-- A contains no run of four ones, while B contains such a run.
lemma A_no_four (n : ℕ) (hn : 11 ≤ n) (i : ℤ)
    (h0 : word n 4 i = true) (h1 : word n 4 (i+1) = true)
    (h2 : word n 4 (i+2) = true) (h3 : word n 4 (i+3) = true) : False := by
  rcases A_one n i h0 with h | h | h | h
  · rw [word_add_small n 4 i 1 (by decide) (by omega) (by omega) hn, h] at h1
    norm_num [mask] at h1
  · rw [word_add_small n 4 i 3 (by decide) (by omega) (by omega) hn, h] at h3
    norm_num [mask] at h3
  · rw [word_add_small n 4 i 2 (by decide) (by omega) (by omega) hn, h] at h2
    norm_num [mask] at h2
  · rw [word_add_small n 4 i 1 (by decide) (by omega) (by omega) hn, h] at h1
    norm_num [mask] at h1

lemma B_run (n : ℕ) (hn : 11 ≤ n) (d : ℤ) (hd : 0 ≤ d) (hd' : d ≤ 3) :
    word n 5 (7+d) = true := by
  rw [word_small n 5 (7+d) (by omega) (by omega)]
  interval_cases d <;> decide

lemma shift_B_ne_A (n : ℕ) (hn : 11 ≤ n) (p : ℤ) :
    shift (word n 5) p ≠ word n 4 := by
  intro h
  have run (d : ℤ) (hd : 0 ≤ d) (hd' : d ≤ 3) : word n 4 (7-p+d) = true := by
    have hh := congrFun h (7-p+d)
    change word n 5 (7-p+d+p) = word n 4 (7-p+d) at hh
    rw [show 7-p+d+p = 7+d by ring] at hh
    exact hh.symm.trans (B_run n hn d hd hd')
  have h0 : word n 4 (7-p) = true := by simpa only [add_zero] using run 0 (by decide) (by decide)
  exact A_no_four n hn (7-p) h0 (run 1 (by decide) (by decide))
    (run 2 (by decide) (by decide)) (run 3 (by decide) (by decide))

lemma shift_A_iff (n : ℕ) (hn : 11 ≤ n) (p : ℤ) :
    shift (word n 4) p = word n 4 ↔ p % (n : ℤ) = 0 := by
  constructor
  · intro h
    have a0 : word n 4 0 = true := by rw [word_small n 4 0 (by decide) (by omega)]; decide
    have a1 : word n 4 1 = false := by rw [word_small n 4 1 (by decide) (by omega)]; decide
    have a2 : word n 4 2 = true := by rw [word_small n 4 2 (by decide) (by omega)]; decide
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    change word n 4 (0+p) = word n 4 0 at h0
    change word n 4 (1+p) = word n 4 1 at h1
    change word n 4 (2+p) = word n 4 2 at h2
    rw [zero_add, a0] at h0
    rw [add_comm 1 p, a1] at h1
    rw [add_comm 2 p, a2] at h2
    exact marker_unique n hn p h0 h1 h2
  · intro h
    funext i
    change mask 4 ((i+p) % (n : ℤ)) = mask 4 (i % (n : ℤ))
    rw [Int.add_emod, h, add_zero, Int.emod_emod]

lemma shift_cancel {f g : Config} (a b : ℤ)
    (h : shift f (a+b) = shift g a) : shift f b = g := by
  funext i
  have hh := congrFun h (i-a)
  change f (i-a+(a+b)) = g (i-a+a) at hh
  rw [show i-a+(a+b) = i+b by ring, show i-a+a = i by ring] at hh
  exact hh

lemma shift_word_periodic (n k : ℕ) (a b : ℤ) (h : b % (n : ℤ) = 0) :
    shift (word n k) (a+b) = shift (word n k) a := by
  funext i
  change mask k ((i+(a+b)) % (n : ℤ)) = mask k ((i+a) % (n : ℤ))
  rw [← add_assoc, Int.add_emod (i+a) b, h, add_zero, Int.emod_emod]

-- An eventual period is a positive return time after some threshold.
def EventualPeriod (n p : ℕ) : Prop :=
  0 < p ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t → orbit n (t+p) = orbit n t

lemma cast_mod_zero (n p : ℕ) : (p : ℤ) % (n : ℤ) = 0 ↔ p % n = 0 := by
  rw [← Int.natCast_emod]
  omega

-- Full characterization of all eventual periods, not just the minimum.
theorem eventual_period_iff (n p : ℕ) (hn : 11 ≤ n) :
    EventualPeriod n p ↔ 0 < p ∧ p % 2 = 0 ∧ p % n = 0 := by
  constructor
  · rintro ⟨hp, T, hT⟩
    have h := hT (4+2*T) (by omega)
    rw [show 4+2*T+p = 4+(2*T+p) by omega, orbit_tail n hn (2*T+p),
        orbit_tail n hn (2*T)] at h
    have he : (2*T) % 2 = 0 := by omega
    by_cases hp2 : p % 2 = 0
    · have he' : (2*T+p) % 2 = 0 := by omega
      simp only [if_pos he, if_pos he'] at h
      have hh : shift (word n 4) (((4+2*T : ℕ) : ℤ) + (p : ℤ)) =
          shift (word n 4) ((4+2*T : ℕ) : ℤ) := by
        have hc : ((4+(2*T+p) : ℕ) : ℤ) = ((4+2*T : ℕ) : ℤ) + (p : ℤ) := by
          push_cast <;> ring
        rw [hc] at h
        exact h
      have hm := (shift_A_iff n hn (p : ℤ)).mp (shift_cancel _ _ hh)
      exact ⟨hp, hp2, (cast_mod_zero n p).mp hm⟩
    · have he' : ¬ (2*T+p) % 2 = 0 := by omega
      simp only [if_pos he, if_neg he'] at h
      have hh : shift (word n 5) (((4+2*T : ℕ) : ℤ) + (p : ℤ)) =
          shift (word n 4) ((4+2*T : ℕ) : ℤ) := by
        have hc : ((4+(2*T+p) : ℕ) : ℤ) = ((4+2*T : ℕ) : ℤ) + (p : ℤ) := by
          push_cast <;> ring
        rw [hc] at h
        exact h
      exact False.elim (shift_B_ne_A n hn (p : ℤ) (shift_cancel _ _ hh))
  · rintro ⟨hp, he, hm⟩
    refine ⟨hp, 4, ?_⟩
    intro t ht
    obtain ⟨u, rfl⟩ : ∃ u : ℕ, t = 4+u := ⟨t-4, by omega⟩
    rw [show 4+u+p = 4+(u+p) by omega, orbit_tail n hn (u+p), orbit_tail n hn u]
    have hpar : (u+p) % 2 = u % 2 := by omega
    rw [hpar]
    have hh := shift_word_periodic n (if u % 2 = 0 then 4 else 5)
      ((4+u : ℕ) : ℤ) (p : ℤ) ((cast_mod_zero n p).mpr hm)
    have hc : ((4+(u+p) : ℕ) : ℤ) = ((4+u : ℕ) : ℤ) + (p : ℤ) := by
      push_cast <;> ring
    rw [hc]
    exact hh

def predictedPeriod (n : ℕ) : ℕ := if n % 2 = 0 then n else 2*n

-- Exact least eventual period of the single-seed orbit.
theorem oeis_conjecture (n : ℕ) (hn : 11 ≤ n) :
    EventualPeriod n (predictedPeriod n) ∧
      ∀ p : ℕ, EventualPeriod n p → predictedPeriod n ≤ p := by
  constructor
  · rw [eventual_period_iff n _ hn]
    by_cases h : n % 2 = 0
    · rw [predictedPeriod, if_pos h]
      exact ⟨by omega, h, Nat.mod_self n⟩
    · rw [predictedPeriod, if_neg h]
      refine ⟨by omega, by omega, Nat.mod_eq_zero_of_dvd ?_⟩
      exact ⟨2, by omega⟩
  · intro p hp
    obtain ⟨hp0, hp2, hpn⟩ := (eventual_period_iff n p hn).mp hp
    have hd : n ∣ p := Nat.dvd_of_mod_eq_zero hpn
    have hle : n ≤ p := Nat.le_of_dvd hp0 hd
    by_cases h : n % 2 = 0
    · simpa [predictedPeriod, h] using hle
    · rw [predictedPeriod, if_neg h]
      by_contra hlt
      have heq : p = n := Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega)
      omega

#print axioms moving_step
#print axioms orbit_tail
#print axioms eventual_period_iff
#print axioms oeis_conjecture

end A334511
