import OMAReductions.R_oeis_a025064_R1_H2_R2

-- Credit: @legendcapital45 using OpenAI Codex.
-- Original statement by @DomTheDeveloper. Parent reduction by @dogaozden.
namespace OMA.R_oeis_a025064_R1_H2_R2_H2_R1

open OMA.S_oeis_a025064

private theorem small_pair {m a b : Nat} (hm : 1849 < m) (ha : 0 < a)
    (hab : a < b) (hs : a+b ≤ 43) (hd : (a+b) ∣ (m-a*b)) : Representable m := by
  obtain ⟨c, hc⟩ := hd
  have cap : (a+b)*(a+b) ≤ 43*43 := Nat.mul_le_mul hs hs
  have ab_le : a*b ≤ (a+b)*(a+b) :=
    Nat.mul_le_mul (by omega) (by omega)
  have formula : m = a*b + (a+b)*c := by omega
  have hbc : b < c := by
    apply Nat.lt_of_not_ge
    intro h
    have bound := Nat.mul_le_mul_left (a+b) h
    have left : a*b ≤ (a+b)*a := by
      rw [Nat.mul_comm a b]
      exact Nat.mul_le_mul_right a (by omega)
    rw [Nat.mul_add] at cap
    omega
  exact ⟨a, b, c, ha, hab, hbc, by rw [formula, Nat.add_mul]; omega⟩

def H1 : Prop := ∀ m : Nat, 1848 < m → m % 4 = 2 →
  (¬ ∃ d : Nat, 1 < d ∧ d*d < m+1 ∧ d ∣ m+1) → (∀ a b : Nat, 0 < a → a < b → a + b ≤ 43 → ¬ (a + b) ∣ (m - a*b)) → Representable m

def H2 : Prop := ∀ m : Nat, 1848 < m → m % 16 = 8 →
  (¬ ∃ d : Nat, 1 < d ∧ d*d < m+1 ∧ d ∣ m+1) → (∀ a b : Nat, 0 < a → a < b → a + b ≤ 43 → ¬ (a + b) ∣ (m - a*b)) → Representable m

theorem main : H1 → H2 → OMA.R_oeis_a025064_R1_H2_R2.H2 := by
  intro h1 h2 m hm he hp
  by_cases hw : (∀ a b : Nat, 0 < a → a < b → a + b ≤ 43 → ¬ (a + b) ∣ (m - a*b))
  · by_cases h4 : m % 4 = 2
    · exact h1 m hm h4 hp hw
    by_cases h16 : m % 16 = 8
    · exact h2 m hm h16 hp hw
    by_cases h8 : m % 8 = 4
    · exact ⟨2, 6, (m-12)/8, by decide, by decide, by omega, by omega⟩
    · exact ⟨4, 12, (m-48)/16, by decide, by decide, by omega, by omega⟩
  · apply Classical.byContradiction
    intro hn
    exact hw (fun a b ha hab hs hd =>
      hn (small_pair (by omega) ha hab hs hd))

end OMA.R_oeis_a025064_R1_H2_R2_H2_R1
