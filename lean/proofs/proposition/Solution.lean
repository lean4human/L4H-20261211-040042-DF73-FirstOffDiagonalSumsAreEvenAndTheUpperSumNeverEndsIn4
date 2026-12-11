import Target

/-!
Proof outline.

* Upper diagonal: pairing the rows `2j+1, 2j+2` gives
  `Σ_{i=1}^{2k} M(n)_{i,i+1} = 2 n k^2`.  Hence for `n = 2p+2` the upper sum is
  `4p^3 + 8p^2 + 6p + 2` and for `n = 2m+1` it is `2(2m+1)m^2`.  Both are even, and a
  check of all residues in `ZMod 10` shows neither is `≡ 4 (mod 10)`.
* Lower diagonal: every term `M(n)_{i,i-1}` is even
  (`(n+1)(i-1)` for odd `i`, `(n-1)i + 2` for even `i`).
-/

lemma upper_partial (n k : ℕ) :
    ∑ i ∈ Finset.Icc 1 (2 * k), serpEntry n i (i + 1) = 2 * (n : ℤ) * (k : ℤ) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
      Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih]
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : ¬ ((2 * k + 1 + 1) % 2 = 1) := by omega
    simp only [serpEntry, if_pos h1, if_neg h2]
    push_cast
    ring

lemma upper_even_n (p : ℕ) :
    upperSum (2 * p + 2) = 4 * (p : ℤ) ^ 3 + 8 * (p : ℤ) ^ 2 + 6 * (p : ℤ) + 2 := by
  unfold upperSum
  rw [show 2 * p + 2 - 1 = 2 * p + 1 by omega, Finset.sum_Icc_succ_top (by omega),
    upper_partial]
  have h1 : (2 * p + 1) % 2 = 1 := by omega
  simp only [serpEntry, if_pos h1]
  push_cast
  ring

lemma upper_odd_n (m : ℕ) :
    upperSum (2 * m + 1) = 2 * (2 * (m : ℤ) + 1) * (m : ℤ) ^ 2 := by
  unfold upperSum
  rw [show 2 * m + 1 - 1 = 2 * m by omega, upper_partial]
  push_cast
  ring

lemma zmod10_even_case : ∀ a : ZMod 10, 4 * a ^ 3 + 8 * a ^ 2 + 6 * a + 2 ≠ 4 := by
  decide

lemma zmod10_odd_case : ∀ a : ZMod 10, 2 * (2 * a + 1) * a ^ 2 ≠ 4 := by
  decide

lemma mod10_even_case (p : ℤ) : (4 * p ^ 3 + 8 * p ^ 2 + 6 * p + 2) % 10 ≠ 4 := by
  intro h
  have h' : ((4 * p ^ 3 + 8 * p ^ 2 + 6 * p + 2 : ℤ) : ZMod 10) = ((4 : ℤ) : ZMod 10) := by
    rw [ZMod.intCast_eq_intCast_iff']
    push_cast
    rw [h]
  push_cast at h'
  exact zmod10_even_case _ h'

lemma mod10_odd_case (m : ℤ) : (2 * (2 * m + 1) * m ^ 2) % 10 ≠ 4 := by
  intro h
  have h' : ((2 * (2 * m + 1) * m ^ 2 : ℤ) : ZMod 10) = ((4 : ℤ) : ZMod 10) := by
    rw [ZMod.intCast_eq_intCast_iff']
    push_cast
    rw [h]
  push_cast at h'
  exact zmod10_odd_case _ h'

lemma lower_term_even (n i : ℕ) (hi : 2 ≤ i) : Even (serpEntry n i (i - 1)) := by
  unfold serpEntry
  split_ifs with h
  · obtain ⟨t, rfl⟩ : ∃ t, i = 2 * t + 1 := ⟨i / 2, by omega⟩
    rw [show 2 * t + 1 - 1 = 2 * t by omega]
    exact ⟨(t : ℤ) + (n : ℤ) * t, by push_cast; ring⟩
  · obtain ⟨s, rfl⟩ : ∃ s, i = 2 * s + 2 := ⟨i / 2 - 1, by omega⟩
    rw [show 2 * s + 2 - 1 = 2 * s + 1 by omega]
    exact ⟨(n : ℤ) * (s + 1) - s, by push_cast; ring⟩

lemma lower_even (n : ℕ) : Even (lowerSum n) := by
  unfold lowerSum
  apply Finset.even_sum
  intro i hi
  exact lower_term_even n i (Finset.mem_Icc.mp hi).1

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  refine ⟨lower_even n, ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
    rw [show 2 * (p + 1) = 2 * p + 2 by ring, upper_even_n]
    refine ⟨⟨2 * (p : ℤ) ^ 3 + 4 * (p : ℤ) ^ 2 + 3 * p + 1, by ring⟩, mod10_even_case _⟩
  · rw [upper_odd_n]
    refine ⟨⟨(2 * (k : ℤ) + 1) * (k : ℤ) ^ 2, by ring⟩, mod10_odd_case _⟩
