import Mathlib

-- a(n) = (15n)!(2n)!/((10n)!(6n)!n!), eq. (eq:a), as an exact rational number
noncomputable def balaA (n : ℕ) : ℚ :=
  ((Nat.factorial (15 * n) : ℚ) * (Nat.factorial (2 * n) : ℚ)) /
    ((Nat.factorial (10 * n) : ℚ) * (Nat.factorial (6 * n) : ℚ) * (Nat.factorial n : ℚ))

-- S(n) is four-separated: occupied binary positions i < j satisfy j - i ≥ 4
-- (the empty support is four-separated)
def fourSeparated (n : ℕ) : Prop :=
  ∀ i j : ℕ, i < j → n.testBit i = true → n.testBit j = true → i + 4 ≤ j

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, 0 < m ∧ (m : ℚ) = balaA n ∧ (Odd m ↔ fourSeparated n)
