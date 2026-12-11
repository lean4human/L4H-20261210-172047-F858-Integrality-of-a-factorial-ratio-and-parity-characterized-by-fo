import Target

theorem f858_div_rel (N d c m : ℕ) (hm : 0 < m) (h : c * m = 30) :
    c * N / d = 30 * N / d / m := by
  rw [Nat.div_div_eq_div_mul, ← h,
    show c * m * N = m * (c * N) by ring, show d * m = m * d by ring,
    Nat.mul_div_mul_left _ _ hm]

theorem f858_div_rel_one (N d : ℕ) : N / d = 30 * N / d / 30 := by
  have := f858_div_rel N d 1 30 (by norm_num) (by norm_num)
  rwa [one_mul] at this

/-- The step function `⌊15x⌋+⌊2x⌋-⌊10x⌋-⌊6x⌋-⌊x⌋` is nonnegative on cells of length `1/30`. -/
theorem f858_key_le (j : ℕ) : j / 3 + j / 5 + j / 30 ≤ j / 2 + j / 15 := by
  obtain ⟨q, c, hc, rfl⟩ : ∃ q c, c < 30 ∧ j = 30 * q + c :=
    ⟨j / 30, j % 30, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod j 30).symm⟩
  interval_cases c <;> omega

/-- The step function vanishes exactly according to the residue cell. -/
theorem f858_key_eq (j : ℕ) : (j / 3 + j / 5 + j / 30 = j / 2 + j / 15) ↔
    ((j % 30) / 3 + (j % 30) / 5 = (j % 30) / 2 + (j % 30) / 15) := by
  obtain ⟨q, c, hc, rfl⟩ : ∃ q c, c < 30 ∧ j = 30 * q + c :=
    ⟨j / 30, j % 30, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod j 30).symm⟩
  interval_cases c <;> omega

def f858_cellGood (c : ℕ) : Prop := c / 3 + c / 5 = c / 2 + c / 15

theorem f858_cell_mod (n i : ℕ) : 30 * n / 2 ^ i % 30 = 30 * (n % 2 ^ i) / 2 ^ i := by
  have hp : 0 < 2 ^ i := by positivity
  have hdm := Nat.div_add_mod n (2 ^ i)
  have h1 : 30 * n = 30 * (n % 2 ^ i) + 2 ^ i * (30 * (n / 2 ^ i)) := by
    nth_rewrite 1 [← hdm]
    ring
  have h2 : 30 * (n % 2 ^ i) / 2 ^ i < 30 := by
    rw [Nat.div_lt_iff_lt_mul hp]
    have := Nat.mod_lt n hp
    omega
  rw [h1, Nat.add_mul_div_left _ _ hp]
  generalize 30 * (n % 2 ^ i) / 2 ^ i = d at h2 ⊢
  generalize n / 2 ^ i = e
  omega

theorem f858_term_le (n d : ℕ) :
    10 * n / d + 6 * n / d + n / d ≤ 15 * n / d + 2 * n / d := by
  rw [f858_div_rel n d 10 3 (by norm_num) (by norm_num), f858_div_rel n d 6 5 (by norm_num) (by norm_num),
    f858_div_rel n d 15 2 (by norm_num) (by norm_num), f858_div_rel n d 2 15 (by norm_num) (by norm_num),
    f858_div_rel_one n d]
  exact f858_key_le _

theorem f858_good_iff (n i : ℕ) :
    (10 * n / 2 ^ i + 6 * n / 2 ^ i + n / 2 ^ i = 15 * n / 2 ^ i + 2 * n / 2 ^ i) ↔
      f858_cellGood (30 * (n % 2 ^ i) / 2 ^ i) := by
  have hk := f858_key_eq (30 * n / 2 ^ i)
  rw [f858_cell_mod] at hk
  rw [f858_div_rel n (2 ^ i) 10 3 (by norm_num) (by norm_num),
    f858_div_rel n (2 ^ i) 6 5 (by norm_num) (by norm_num),
    f858_div_rel n (2 ^ i) 15 2 (by norm_num) (by norm_num),
    f858_div_rel n (2 ^ i) 2 15 (by norm_num) (by norm_num), f858_div_rel_one n (2 ^ i)]
  exact hk

def f858_S5 (c : ℕ) : Prop := c = 0 ∨ c = 1 ∨ c = 3 ∨ c = 7 ∨ c = 15

theorem f858_fourSep_mod {n : ℕ} (h : fourSeparated n) (k : ℕ) : fourSeparated (n % 2 ^ k) := by
  intro i j hij hi hj
  rw [Nat.testBit_mod_two_pow, Bool.and_eq_true] at hi hj
  exact h i j hij hi.2 hj.2

/-- Tail estimate: a four-separated `r < 2^i` has `30 r / 2^i ∈ {0,1,3,7,15}`. -/
theorem f858_tail (i : ℕ) : ∀ r, fourSeparated r → r < 2 ^ i → f858_S5 (30 * r / 2 ^ i) := by
  refine Nat.strong_induction_on
    (p := fun i => ∀ r, fourSeparated r → r < 2 ^ i → f858_S5 (30 * r / 2 ^ i)) i ?_
  intro i ih r hr hlt
  rcases i with _ | i
  · have : r = 0 := by simpa using hlt
    subst this
    simp [f858_S5]
  · have hp : 0 < 2 ^ i := by positivity
    have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
    have hdm := Nat.div_add_mod r (2 ^ i)
    have hq : r / 2 ^ i < 2 := by
      rw [Nat.div_lt_iff_lt_mul hp]; omega
    have hmod := Nat.mod_lt r hp
    rcases (show r / 2 ^ i = 0 ∨ r / 2 ^ i = 1 by
      generalize r / 2 ^ i = q at hq ⊢
      omega) with h0 | h1
    · have hr' : r < 2 ^ i := by rw [h0] at hdm; omega
      have hc := ih i (Nat.lt_succ_self i) r hr hr'
      have hdiv : 30 * r / 2 ^ (i + 1) = 30 * r / 2 ^ i / 2 := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
      rw [hdiv]
      unfold f858_S5 at hc ⊢
      rcases hc with hc | hc | hc | hc | hc <;> omega
    · have hbit : r.testBit i = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, h1] <;> decide
      obtain ⟨s, hs⟩ : ∃ s, s = r % 2 ^ i := ⟨_, rfl⟩
      rw [← hs] at hdm hmod
      have hrs : r = 2 ^ i + s := by rw [h1] at hdm; omega
      have hsmall : ∀ k, i ≤ k + 3 → s.testBit k = false := by
        intro k hk
        rw [hs, Nat.testBit_mod_two_pow]
        by_cases hki : k < i
        · cases hrk : r.testBit k
          · simp
          · have := hr k i hki hrk hbit
            omega
        · simp [hki]
      have h15 : 15 * s < 2 ^ i := by
        rcases Nat.lt_or_ge i 3 with hi3 | hi3
        · have h0' : s < 2 ^ 0 := Nat.lt_pow_two_of_testBit s (fun k _ => hsmall k (by omega))
          have : s = 0 := by simpa using h0'
          rw [this]
          omega
        · have hs' : s < 2 ^ (i - 3) :=
            Nat.lt_pow_two_of_testBit s (fun k hk => hsmall k (by omega))
          have hs4 : fourSeparated s := by rw [hs]; exact f858_fourSep_mod hr i
          have hc := ih (i - 3) (by omega) s hs4 hs'
          have hp' : 0 < 2 ^ (i - 3) := by positivity
          have hle : 30 * s / 2 ^ (i - 3) < 16 := by unfold f858_S5 at hc; omega
          rw [Nat.div_lt_iff_lt_mul hp'] at hle
          have h8 : 2 ^ i = 8 * 2 ^ (i - 3) := by
            rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
            congr 1
            omega
          omega
      unfold f858_S5
      right; right; right; right
      apply Nat.div_eq_of_lt_le
      · rw [hpow]; omega
      · rw [hpow]; omega

theorem f858_good_of_sep {n : ℕ} (h : fourSeparated n) (i : ℕ) :
    f858_cellGood (30 * (n % 2 ^ i) / 2 ^ i) := by
  have hc := f858_tail i (n % 2 ^ i) (f858_fourSep_mod h i) (Nat.mod_lt _ (by positivity))
  unfold f858_S5 at hc
  unfold f858_cellGood
  rcases hc with hc | hc | hc | hc | hc <;> omega

theorem f858_bad_of_not_sep {n : ℕ} (h : ¬ fourSeparated n) :
    ∃ j, j < n ∧ ¬ f858_cellGood (30 * (n % 2 ^ (j + 1)) / 2 ^ (j + 1)) := by
  classical
  have hex : ∃ j, n.testBit j = true ∧ ∃ i, i < j ∧ n.testBit i = true ∧ j < i + 4 := by
    unfold fourSeparated at h
    push Not at h
    obtain ⟨i, j, hij, hi, hj, hlt⟩ := h
    exact ⟨j, hj, i, hij, hi, hlt⟩
  have hspec := Nat.find_spec hex
  have hmin : ∀ j', j' < Nat.find hex →
      ¬ (n.testBit j' = true ∧ ∃ i, i < j' ∧ n.testBit i = true ∧ j' < i + 4) :=
    fun j' hj' => Nat.find_min hex hj'
  generalize Nat.find hex = j at hspec hmin
  obtain ⟨hj, i, hij, hi, hji⟩ := hspec
  have hp : 0 < 2 ^ j := by positivity
  have hs4 : fourSeparated (n % 2 ^ j) := by
    intro a b hab ha hb
    rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at ha hb
    by_contra hc
    push Not at hc
    exact hmin b hb.1 ⟨hb.2, a, hab, ha.2, hc⟩
  have hslt : n % 2 ^ j < 2 ^ j := Nat.mod_lt _ hp
  have hsi : n % 2 ^ j ≥ 2 ^ i := Nat.ge_two_pow_of_testBit (by
    rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hij, hi⟩)
  have hS := f858_tail j (n % 2 ^ j) hs4 hslt
  have hge : 3 ≤ 30 * (n % 2 ^ j) / 2 ^ j := by
    rw [Nat.le_div_iff_mul_le hp]
    have h1 : 2 ^ j ≤ 2 ^ (i + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (i + 3) = 8 * 2 ^ i := by rw [pow_add]; ring
    omega
  have hmod : n % 2 ^ (j + 1) = n % 2 ^ j + 2 ^ j := by
    have hb : n / 2 ^ j % 2 = 1 := by
      have := hj
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at this
      exact this
    rw [Nat.mod_pow_succ, hb, mul_one]
  have hcell : 30 * (n % 2 ^ (j + 1)) / 2 ^ (j + 1) = 15 + 30 * (n % 2 ^ j) / 2 ^ j / 2 := by
    rw [hmod, pow_succ, ← Nat.div_div_eq_div_mul,
      show 30 * (n % 2 ^ j + 2 ^ j) = 30 * (n % 2 ^ j) + 2 ^ j * 30 by ring,
      Nat.add_mul_div_left _ _ hp]
    omega
  refine ⟨j, ?_, ?_⟩
  · have h1 := Nat.ge_two_pow_of_testBit hj
    have h2 : j < 2 ^ j := Nat.lt_two_pow_self
    omega
  · rw [hcell]
    unfold f858_S5 at hS
    unfold f858_cellGood
    rcases hS with hc | hc | hc | hc | hc <;> omega

theorem f858_log_bound (p m n : ℕ) (h : m ≤ 15 * n) : Nat.log p m < 15 * n + 1 := by
  have := Nat.log_le_self p m
  omega

theorem f858_val_num (p n : ℕ) [Fact p.Prime] :
    padicValNat p (Nat.factorial (15 * n) * Nat.factorial (2 * n)) =
      ∑ i ∈ Finset.Ico 1 (15 * n + 1), (15 * n / p ^ i + 2 * n / p ^ i) := by
  rw [padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    padicValNat_factorial (f858_log_bound p (15 * n) n le_rfl),
    padicValNat_factorial (f858_log_bound p (2 * n) n (by omega)), Finset.sum_add_distrib]

theorem f858_val_den (p n : ℕ) [Fact p.Prime] :
    padicValNat p (Nat.factorial (10 * n) * Nat.factorial (6 * n) * Nat.factorial n) =
      ∑ i ∈ Finset.Ico 1 (15 * n + 1), (10 * n / p ^ i + 6 * n / p ^ i + n / p ^ i) := by
  rw [padicValNat.mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _),
    padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    padicValNat_factorial (f858_log_bound p (10 * n) n (by omega)),
    padicValNat_factorial (f858_log_bound p (6 * n) n (by omega)),
    padicValNat_factorial (f858_log_bound p n n (by omega)),
    Finset.sum_add_distrib, Finset.sum_add_distrib]

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  obtain ⟨A, hAdef⟩ : ∃ A, A = Nat.factorial (15 * n) * Nat.factorial (2 * n) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B,
      B = Nat.factorial (10 * n) * Nat.factorial (6 * n) * Nat.factorial n := ⟨_, rfl⟩
  have hA : A ≠ 0 := by rw [hAdef]; positivity
  have hB : B ≠ 0 := by rw [hBdef]; positivity
  have hvA : ∀ p, p.Prime → padicValNat p A =
      ∑ i ∈ Finset.Ico 1 (15 * n + 1), (15 * n / p ^ i + 2 * n / p ^ i) := by
    intro p hp
    have := Fact.mk hp
    rw [hAdef]
    exact f858_val_num p n
  have hvB : ∀ p, p.Prime → padicValNat p B =
      ∑ i ∈ Finset.Ico 1 (15 * n + 1), (10 * n / p ^ i + 6 * n / p ^ i + n / p ^ i) := by
    intro p hp
    have := Fact.mk hp
    rw [hBdef]
    exact f858_val_den p n
  have hle : ∀ p, p.Prime → padicValNat p B ≤ padicValNat p A := by
    intro p hp
    rw [hvA p hp, hvB p hp]
    exact Finset.sum_le_sum (fun i _ => f858_term_le n (p ^ i))
  have hdvd : B ∣ A := by
    rw [← Nat.factorization_prime_le_iff_dvd hB hA]
    intro p hp
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    exact hle p hp
  have hm0 : 0 < A / B :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hA) hdvd) (Nat.pos_of_ne_zero hB)
  refine ⟨A / B, hm0, ?_, ?_⟩
  · rw [Nat.cast_div hdvd (by exact_mod_cast hB), hAdef, hBdef, balaA]
    push_cast
    ring
  · have h2 : Odd (A / B) ↔ padicValNat 2 (A / B) = 0 := by
      rw [padicValNat.eq_zero_iff, Nat.odd_iff]
      omega
    rw [h2, padicValNat.div_of_dvd hdvd, hvA 2 Nat.prime_two, hvB 2 Nat.prime_two,
      Nat.sub_eq_zero_iff_le]
    have hterm : ∀ i ∈ Finset.Ico 1 (15 * n + 1),
        10 * n / 2 ^ i + 6 * n / 2 ^ i + n / 2 ^ i ≤ 15 * n / 2 ^ i + 2 * n / 2 ^ i :=
      fun i _ => f858_term_le n (2 ^ i)
    have hsum := Finset.sum_le_sum hterm
    have hiff := Finset.sum_eq_sum_iff_of_le hterm
    constructor
    · intro hle'
      have heq := hiff.1 (le_antisymm hsum hle')
      by_contra hns
      obtain ⟨j, hjn, hbad⟩ := f858_bad_of_not_sep hns
      have hmem : j + 1 ∈ Finset.Ico 1 (15 * n + 1) := by
        rw [Finset.mem_Ico]
        omega
      exact hbad ((f858_good_iff n (j + 1)).1 (heq (j + 1) hmem))
    · intro hsep
      exact (hiff.2 (fun i _ => (f858_good_iff n i).2 (f858_good_of_sep hsep i))).ge
