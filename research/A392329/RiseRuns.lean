import Std

namespace A392329

/-- Along a cofactor-five block the shifted states telescope. -/
theorem five_block (u : Nat → Nat) (k : Nat)
    (step : ∀ i, i < k → 5 * u (i+1) = 6 * u i + 1) :
    5^k * (u k + 1) = 6^k * (u 0 + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (fun i hi => step i (by omega))
    have now : 5 * (u (k+1) + 1) = 6 * (u k + 1) := by have := step k (by omega); omega
    rw [Nat.pow_succ, Nat.mul_assoc, now, ← Nat.mul_assoc,
      Nat.mul_comm (5^k) 6, Nat.mul_assoc, prev, ← Nat.mul_assoc,
      Nat.mul_comm 6 (6^k), ← Nat.pow_succ]

theorem five_block_divides (u : Nat → Nat) (k : Nat)
    (step : ∀ i, i < k → 5 * u (i+1) = 6 * u i + 1) :
    5^k ∣ u 0 + 1 :=
  ((by decide : Nat.Coprime 5 6).pow k k).dvd_of_dvd_mul_left
    ⟨u k + 1, (five_block u k step).symm⟩

/-- Among five successive applications of the unreduced branch, one output
is divisible by five. For a positive start each such output is greater than five. -/
theorem prime_branch_obstruction (u : Nat → Nat)
    (step : ∀ i, i < 5 → u (i+1) = 6*u i + 1) :
    ∃ i, 1 ≤ i ∧ i ≤ 5 ∧ 5 ∣ u i := by
  have shift (i : Nat) (hi : i < 5) :
      u (i+1) % 5 = (u i % 5 + 1) % 5 := by
    rw [step i hi, Nat.add_mod, Nat.mul_mod]
    simp
  have a := shift 0 (by decide)
  have b := shift 1 (by decide)
  have c := shift 2 (by decide)
  have d := shift 3 (by decide)
  have e := shift 4 (by decide)
  simp only [Nat.reduceAdd] at a b c d e
  have h : u 0 % 5 = 0 ∨ u 0 % 5 = 1 ∨ u 0 % 5 = 2 ∨ u 0 % 5 = 3 ∨ u 0 % 5 = 4 := by omega
  rcases h with h | h | h | h | h
  · exact ⟨5,by decide,by decide,Nat.dvd_of_mod_eq_zero (by simp [e,d,c,b,a,h])⟩
  · exact ⟨4,by decide,by decide,Nat.dvd_of_mod_eq_zero (by simp [d,c,b,a,h])⟩
  · exact ⟨3,by decide,by decide,Nat.dvd_of_mod_eq_zero (by simp [c,b,a,h])⟩
  · exact ⟨2,by decide,by decide,Nat.dvd_of_mod_eq_zero (by simp [b,a,h])⟩
  · exact ⟨1,by decide,by decide,Nat.dvd_of_mod_eq_zero (by simp [a,h])⟩

end A392329
