import Mathlib

/-!
# Rule 41: OEIS A334509
The single-seed orbit on a ring of width n ≥ 7 is periodic from time zero,
with least positive period lcm(4,n).  Integer-indexed periodic functions
represent rings; coordinates increase to the left (reflection of the
usual diagram convention).  All local truth tables are checked by `decide`.
-/
namespace A334509

abbrev Config := ℤ → Bool

-- Wolfram code 41 = 2^0 + 2^3 + 2^5.
def rule41 (l c r : Bool) : Bool :=
  (!l && !c && !r) || (!l && c && r) || (l && !c && r)

def step (c : Config) : Config := fun i => rule41 (c (i+1)) (c i) (c (i-1))
def shift (c : Config) (a : ℤ) : Config := fun i => c (i+a)

-- Four phases in a frame translating by one cell per step.
-- Odd phases describe zeros; even phases describe ones.
def mask (k : ℕ) (r : ℤ) : Bool :=
  match k with
  | 0 => decide (r = 0)
  | 1 => !(decide (r = 0 ∨ r = 1 ∨ r = 2))
  | 2 => decide (r = 0 ∨ r = 2)
  | _ => !(decide (r = 0 ∨ r = 1 ∨ r = 3 ∨ r = 4))

def word (n k : ℕ) : Config := fun i => mask k (i % (n : ℤ))
def next (k : ℕ) : ℕ := (k+1) % 4

def clip (r : ℤ) : ℤ := if 0 ≤ r ∧ r ≤ 4 then r else 5

lemma mask_clip (k : ℕ) (hk : k < 4) (r : ℤ) : mask k r = mask k (clip r) := by
  by_cases h : 0 ≤ r ∧ r ≤ 4
  · rw [clip, if_pos h]
  · have h0 : r ≠ 0 := by omega
    have h1 : r ≠ 1 := by omega
    have h2 : r ≠ 2 := by omega
    have h3 : r ≠ 3 := by omega
    have h4 : r ≠ 4 := by omega
    rw [clip, if_neg h]
    interval_cases k <;> simp_all [mask]

-- For n ≥ 7, a wrapped negative coordinate lies outside [0,4].
lemma clip_mod_sub (n : ℕ) (hn : 7 ≤ n) (i d : ℤ)
    (hd : 0 ≤ d) (hd' : d ≤ 2) :
    clip ((i-d) % (n : ℤ)) = clip (i % (n : ℤ)-d) := by
  have hnz : (n : ℤ) ≠ 0 := by omega
  have hnpos : 0 < (n : ℤ) := by omega
  have h0 := Int.emod_nonneg i hnz
  have hlt := Int.emod_lt_of_pos i hnpos
  have hmod : (i-d) % (n : ℤ) = (i % (n : ℤ)-d) % (n : ℤ) := by
    calc
      _ = (i % (n : ℤ)-d % (n : ℤ)) % (n : ℤ) := Int.sub_emod _ _ _
      _ = _ := by rw [Int.emod_eq_of_lt hd (by omega : d < (n : ℤ))]
  rw [hmod]
  by_cases h : 0 ≤ i % (n : ℤ)-d
  · rw [Int.emod_eq_of_lt h (by omega : i % (n : ℤ)-d < (n : ℤ))]
  · have he : (i % (n : ℤ)-d+(n : ℤ)) % (n : ℤ) =
        i % (n : ℤ)-d+(n : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    have hs : (i % (n : ℤ)-d+(n : ℤ)) % (n : ℤ) =
        (i % (n : ℤ)-d) % (n : ℤ) := by
      rw [Int.add_emod (i % (n : ℤ)-d) (n : ℤ), Int.emod_self, add_zero, Int.emod_emod]
    rw [← hs, he]
    have ha : ¬ (0 ≤ i % (n : ℤ)-d+(n : ℤ) ∧
        i % (n : ℤ)-d+(n : ℤ) ≤ 4) := by omega
    have hb : ¬ (0 ≤ i % (n : ℤ)-d ∧ i % (n : ℤ)-d ≤ 4) := by omega
    simp only [clip, if_neg ha, if_neg hb]

lemma next_lt (k : ℕ) : next k < 4 := Nat.mod_lt _ (by decide)

-- Seven exceptional positions and the constant exterior are sufficient.
lemma local_table (k : ℕ) (hk : k < 4) (r : ℤ) (hr : 0 ≤ r) :
    rule41 (mask k (clip r)) (mask k (clip (r-1))) (mask k (clip (r-2))) =
      mask (next k) (clip r) := by
  by_cases h : r ≤ 6
  · interval_cases k <;> interval_cases r <;> decide
  · have h0 : ¬ (0 ≤ r ∧ r ≤ 4) := by omega
    have h1 : ¬ (0 ≤ r-1 ∧ r-1 ≤ 4) := by omega
    have h2 : ¬ (0 ≤ r-2 ∧ r-2 ≤ 4) := by omega
    simp only [clip, if_neg h0, if_neg h1, if_neg h2]
    interval_cases k <;> decide

lemma moving_step (n : ℕ) (hn : 7 ≤ n) (k : ℕ) (hk : k < 4) (i : ℤ) :
    rule41 (word n k i) (word n k (i-1)) (word n k (i-2)) = word n (next k) i := by
  unfold word
  rw [mask_clip k hk (i % (n : ℤ)),
      mask_clip k hk ((i-1) % (n : ℤ)),
      mask_clip k hk ((i-2) % (n : ℤ)),
      mask_clip (next k) (next_lt k) (i % (n : ℤ)),
      clip_mod_sub n hn i 1 (by decide) (by decide),
      clip_mod_sub n hn i 2 (by decide) (by decide)]
  exact local_table k hk _ (Int.emod_nonneg _ (by omega))

lemma step_shift (n : ℕ) (hn : 7 ≤ n) (k : ℕ) (hk : k < 4) (a : ℤ) :
    step (shift (word n k) a) = shift (word n (next k)) (a+1) := by
  funext i
  change rule41 (word n k (i+1+a)) (word n k (i+a)) (word n k (i-1+a)) =
    word n (next k) (i+(a+1))
  rw [show i+1+a = i+(a+1) by ring,
      show i+a = i+(a+1)-1 by ring,
      show i-1+a = i+(a+1)-2 by ring]
  exact moving_step n hn k hk _

def orbit (n : ℕ) : ℕ → Config
  | 0 => word n 0
  | t+1 => step (orbit n t)

-- The entire orbit, with no transient, is given by four translating words.
theorem orbit_formula (n : ℕ) (hn : 7 ≤ n) (t : ℕ) :
    orbit n t = shift (word n (t % 4)) (t : ℤ) := by
  induction t with
  | zero => funext i; simp [orbit, shift]
  | succ t ih =>
    change step (orbit n t) = shift (word n ((t+1) % 4)) ((t+1 : ℕ) : ℤ)
    rw [ih, step_shift n hn (t % 4) (Nat.mod_lt _ (by decide))]
    have hm : next (t % 4) = (t+1) % 4 := by unfold next; omega
    rw [hm, Nat.cast_add, Nat.cast_one]

lemma word_small (n k : ℕ) (r : ℤ) (hr : 0 ≤ r) (hr' : r < (n : ℤ)) :
    word n k r = mask k r := by
  unfold word
  rw [Int.emod_eq_of_lt hr hr']

lemma shift_word_periodic (n k : ℕ) (a b : ℤ) (h : b % (n : ℤ) = 0) :
    shift (word n k) (a+b) = shift (word n k) a := by
  funext i
  change mask k ((i+(a+b)) % (n : ℤ)) = mask k ((i+a) % (n : ℤ))
  rw [← add_assoc, Int.add_emod (i+a) b, h, add_zero, Int.emod_emod]

lemma shift_cancel {f g : Config} (a b : ℤ)
    (h : shift f (a+b) = shift g a) : shift f b = g := by
  funext i
  have hh := congrFun h (i-a)
  change f (i-a+(a+b)) = g (i-a+a) at hh
  rw [show i-a+(a+b) = i+b by ring, show i-a+a = i by ring] at hh
  exact hh

lemma seed_true_iff (n : ℕ) (i : ℤ) : word n 0 i = true ↔ i % (n : ℤ) = 0 := by
  simp [word, mask]

lemma shift_seed_iff (n : ℕ) (p : ℤ) :
    shift (word n 0) p = word n 0 ↔ p % (n : ℤ) = 0 := by
  constructor
  · intro h
    have hh := congrFun h 0
    change word n 0 (0+p) = word n 0 0 at hh
    have hz : word n 0 0 = true := (seed_true_iff n 0).mpr (by simp)
    rw [zero_add, hz] at hh
    exact (seed_true_iff n p).mp hh
  · intro h
    funext i
    change mask 0 ((i+p) % (n : ℤ)) = mask 0 (i % (n : ℤ))
    rw [Int.add_emod, h, add_zero, Int.emod_emod]

-- Two distinct ON cells cannot be translated into the single seed.
lemma two_ones_ne_seed (n k : ℕ) (p a b : ℤ)
    (hab : a < b) (hd : b-a < (n : ℤ))
    (ha : word n k a = true) (hb : word n k b = true) :
    shift (word n k) p ≠ word n 0 := by
  intro h
  have one (r : ℤ) (hr : word n k r = true) : (r-p) % (n : ℤ) = 0 := by
    have hh := congrFun h (r-p)
    change word n k (r-p+p) = word n 0 (r-p) at hh
    rw [show r-p+p = r by ring, hr] at hh
    exact (seed_true_iff n (r-p)).mp hh.symm
  have h1 := one a ha
  have h2 := one b hb
  have hdiff := Int.sub_emod (b-p) (a-p) (n : ℤ)
  rw [h1, h2, sub_zero, Int.zero_emod,
      show b-p-(a-p) = b-a by ring, Int.emod_eq_of_lt (by omega : 0 ≤ b-a) hd] at hdiff
  omega

lemma other_phase_ne_seed (n k : ℕ) (hn : 7 ≤ n) (hk : k < 4)
    (hk0 : k ≠ 0) (p : ℤ) : shift (word n k) p ≠ word n 0 := by
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · apply two_ones_ne_seed n 1 p 3 4 (by decide) (by omega)
    · rw [word_small n 1 3 (by decide) (by omega)]; decide
    · rw [word_small n 1 4 (by decide) (by omega)]; decide
  · apply two_ones_ne_seed n 2 p 0 2 (by decide) (by omega)
    · rw [word_small n 2 0 (by decide) (by omega)]; decide
    · rw [word_small n 2 2 (by decide) (by omega)]; decide
  · apply two_ones_ne_seed n 3 p 2 5 (by decide) (by omega)
    · rw [word_small n 3 2 (by decide) (by omega)]; decide
    · rw [word_small n 3 5 (by decide) (by omega)]; decide

lemma shift_phase_iff (n k : ℕ) (hn : 7 ≤ n) (hk : k < 4) (p : ℤ) :
    shift (word n k) p = word n 0 ↔ k = 0 ∧ p % (n : ℤ) = 0 := by
  constructor
  · intro h
    have hk0 : k = 0 := by
      by_contra hne
      exact other_phase_ne_seed n k hn hk hne p h
    subst k
    exact ⟨rfl, (shift_seed_iff n p).mp h⟩
  · rintro ⟨rfl, hp⟩
    exact (shift_seed_iff n p).mpr hp

lemma cast_mod_zero (n p : ℕ) : (p : ℤ) % (n : ℤ) = 0 ↔ p % n = 0 := by
  rw [← Int.natCast_emod]
  omega

-- Characterizes even zero return time; the period definition excludes it.
theorem return_iff (n p : ℕ) (hn : 7 ≤ n) :
    orbit n p = orbit n 0 ↔ p % 4 = 0 ∧ p % n = 0 := by
  rw [orbit_formula n hn p]
  change shift (word n (p % 4)) (p : ℤ) = word n 0 ↔ _
  rw [shift_phase_iff n (p % 4) hn (Nat.mod_lt _ (by decide)), cast_mod_zero]

-- A period valid from the very first state.
def PurePeriod (n p : ℕ) : Prop := 0 < p ∧ ∀ t : ℕ, orbit n (t+p) = orbit n t

def EventualPeriod (n p : ℕ) : Prop :=
  0 < p ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t → orbit n (t+p) = orbit n t

-- In fact, every common multiple works at all times, including t = 0.
theorem pure_period_iff (n p : ℕ) (hn : 7 ≤ n) :
    PurePeriod n p ↔ 0 < p ∧ p % 4 = 0 ∧ p % n = 0 := by
  constructor
  · rintro ⟨hp, h⟩
    have hh : orbit n p = orbit n 0 := by simpa only [zero_add] using h 0
    exact ⟨hp, (return_iff n p hn).mp hh⟩
  · rintro ⟨hp, h4, hn'⟩
    refine ⟨hp, ?_⟩
    intro t
    rw [orbit_formula n hn (t+p), orbit_formula n hn t]
    have hm : (t+p) % 4 = t % 4 := by omega
    rw [hm, Nat.cast_add]
    exact shift_word_periodic n (t % 4) (t : ℤ) (p : ℤ) ((cast_mod_zero n p).mpr hn')

theorem eventual_period_iff (n p : ℕ) (hn : 7 ≤ n) :
    EventualPeriod n p ↔ 0 < p ∧ p % 4 = 0 ∧ p % n = 0 := by
  constructor
  · rintro ⟨hp, T, hT⟩
    have h := hT (4*T) (by omega)
    rw [orbit_formula n hn (4*T+p), orbit_formula n hn (4*T)] at h
    have h0 : (4*T) % 4 = 0 := by omega
    have h1 : (4*T+p) % 4 = p % 4 := by omega
    rw [h0, h1, Nat.cast_add] at h
    have hh := shift_cancel ((4*T : ℕ) : ℤ) (p : ℤ) h
    obtain ⟨h4, hn'⟩ := (shift_phase_iff n (p % 4) hn (Nat.mod_lt _ (by decide)) (p : ℤ)).mp hh
    exact ⟨hp, h4, (cast_mod_zero n p).mp hn'⟩
  · intro h
    obtain ⟨hp, hall⟩ := (pure_period_iff n p hn).mpr h
    exact ⟨hp, 0, fun t _ => hall t⟩

theorem no_transient (n p : ℕ) (hn : 7 ≤ n) : EventualPeriod n p ↔ PurePeriod n p := by
  rw [eventual_period_iff n p hn, pure_period_iff n p hn]

-- Stronger than the minimum: the complete set of positive eventual periods.
theorem eventual_period_dvd (n p : ℕ) (hn : 7 ≤ n) :
    EventualPeriod n p ↔ 0 < p ∧ Nat.lcm 4 n ∣ p := by
  rw [eventual_period_iff n p hn, Nat.lcm_dvd_iff]
  constructor
  · rintro ⟨hp, h4, hn'⟩
    exact ⟨hp, Nat.dvd_of_mod_eq_zero h4, Nat.dvd_of_mod_eq_zero hn'⟩
  · rintro ⟨hp, h4, hn'⟩
    exact ⟨hp, Nat.mod_eq_zero_of_dvd h4, Nat.mod_eq_zero_of_dvd hn'⟩

-- Exact least eventual period; A176895(n) = 4/gcd(n,4), hence the OEIS formula.
theorem oeis_conjecture (n : ℕ) (hn : 7 ≤ n) :
    EventualPeriod n (Nat.lcm 4 n) ∧
      ∀ p : ℕ, EventualPeriod n p → Nat.lcm 4 n ≤ p := by
  constructor
  · exact (eventual_period_dvd n _ hn).mpr ⟨Nat.lcm_pos (by decide) (by omega), dvd_rfl⟩
  · intro p h
    obtain ⟨hp, hd⟩ := (eventual_period_dvd n p hn).mp h
    exact Nat.le_of_dvd hp hd

-- The exact original OEIS expression, not merely an equivalent description.
theorem lcm_eq_oeis_formula (n : ℕ) : Nat.lcm 4 n = n * (4 / Nat.gcd n 4) := by
  calc
    Nat.lcm 4 n = Nat.lcm n 4 := Nat.lcm_comm _ _
    _ = n * 4 / Nat.gcd n 4 := Nat.lcm_eq_mul_div _ _
    _ = n * (4 / Nat.gcd n 4) := Nat.mul_div_assoc n (Nat.gcd_dvd_right n 4)

theorem oeis_original (n : ℕ) (hn : 7 ≤ n) :
    EventualPeriod n (n * (4 / Nat.gcd n 4)) ∧
      ∀ p : ℕ, EventualPeriod n p → n * (4 / Nat.gcd n 4) ≤ p := by
  rw [← lcm_eq_oeis_formula n]
  exact oeis_conjecture n hn

-- Numeric examples of the claimed period (not assumptions in the proof).
example : Nat.lcm 4 7 = 28 := by decide
example : Nat.lcm 4 8 = 8 := by decide
example : Nat.lcm 4 10 = 20 := by decide

#print axioms moving_step
#print axioms orbit_formula
#print axioms no_transient
#print axioms oeis_conjecture
#print axioms oeis_original

end A334509
