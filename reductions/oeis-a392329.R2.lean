import OMAStatements.S_oeis_a392329

-- Credit: @legendcapital45 (Codex). Original statement by @luciusacarr.
-- The minimum on any cycle of length L is at most 7^L. Thus the first
-- obligation has a finite, effectively decidable search for each length.
namespace OMA.R_oeis_a392329_R2

open OMA.S_oeis_a392329

/-- A periodic prime in the bounded search range must descend before it returns. -/
def H1 : Prop :=
  ∀ L p : ℕ, 0 < L → 47 < p → Nat.Prime p → p ≤ 7^L →
    g^[L] p = p → ∃ j < L, g^[j] p < p

/-- The orbit of a large prime eventually returns to or below its starting level. -/
def H2 : Prop :=
  ∀ p : ℕ, 47 < p → Nat.Prime p → ∃ k : ℕ, 0 < k ∧ g^[k] p ≤ p

lemma step_factors {x : ℕ} (hx : 0 < x) :
    (g x).Prime ∧ g x ∣ 6*x+1 := by
  have h : (6*x+1).primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨q, hq, he⟩ := Finset.sup_mem_of_nonempty (f := id) h
  have eq : q = g x := he
  subst q
  exact ⟨(Nat.mem_primeFactors.mp hq).1, (Nat.mem_primeFactors.mp hq).2.1⟩

lemma iter_prime {p : ℕ} (hp : p.Prime) (j : ℕ) : (g^[j] p).Prime := by
  induction j with
  | zero => exact hp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (step_factors ih.pos).1

/-- If the first state is a positive minimum and the path closes after L
steps, its minimum is bounded explicitly, independently of the cofactors. -/
lemma cycle_minimum {x : ℕ → ℕ} {L : ℕ} (hL : 0 < L)
    (pos : 0 < x 0) (minimum : ∀ i ≤ L, x 0 ≤ x i)
    (step : ∀ i < L, x (i+1) ∣ 6*x i+1) (closed : x L = x 0) : x 0 ≤ 7^L := by
  have cert : ∀ j ≤ L, ∃ P S : ℕ, 0 < P ∧ (0 < j → 0 < S) ∧
      P*x j = 6^j*x 0 + S ∧ P*x j ≤ 7^j*x 0 ∧ S ≤ 7^j := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨1, 0, by decide, by omega, by simp, by simp, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨P, S, hP, _, hEq, hProd, hS⟩ := ih (by omega)
      obtain ⟨c, hc⟩ := step j (by omega)
      have hmin := minimum j (by omega)
      have hpos : 0 < x j := Nat.lt_of_lt_of_le pos hmin
      have hcpos : 0 < c := by by_contra! hn; simp [show c = 0 by omega] at hc
      have hPcap : P ≤ 7^j := Nat.le_of_mul_le_mul_right
        (le_trans (Nat.mul_le_mul_left P hmin) hProd) pos
      have next : (P*c)*x (j+1) = P*(6*x j+1) := by rw [hc]; ac_rfl
      refine ⟨P*c, 6*S+P, Nat.mul_pos hP hcpos, by omega, ?_, ?_, ?_⟩
      · calc
          (P*c)*x (j+1) = 6*(P*x j)+P := by rw [next]; ring
          _ = 6^(j+1)*x 0+(6*S+P) := by rw [hEq, pow_succ]; ring
      · calc
          (P*c)*x (j+1) ≤ P*(7*x j) := by
            rw [next]
            exact Nat.mul_le_mul_left P (by omega)
          _ = 7*(P*x j) := by ring
          _ ≤ 7*(7^j*x 0) := Nat.mul_le_mul_left 7 hProd
          _ = 7^(j+1)*x 0 := by rw [pow_succ]; ring
      · rw [pow_succ]
        omega
  obtain ⟨P,S,_,hs,hEq,_,hS⟩ := cert L (le_refl L)
  rw [closed] at hEq
  have hspos := hs hL
  have gap : 6^L < P := by
    by_contra! hn
    have h := Nat.mul_le_mul_right (x 0) hn
    omega
  have h := Nat.mul_le_mul_right (x 0) (show 6^L+1 ≤ P by omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

/-- A list of prime factors certifies the largest one by folding max. -/
lemma factor_list (l : List ℕ) (h : ∀ a ∈ l, Nat.Prime a) :
    gpf l.prod = l.foldr max 0 := by
  induction l with
  | nil => simp [gpf]
  | cons a l ih =>
    have ha := h a (by simp)
    have hl : ∀ b ∈ l, Nat.Prime b := fun b hb => h b (by simp [hb])
    have hn : l.prod ≠ 0 := by
      intro hz
      have hmem : 0 ∈ l := List.prod_eq_zero_iff.mp hz
      exact (hl 0 hmem).ne_zero rfl
    simp only [List.prod_cons, List.foldr_cons, gpf, Nat.primeFactors_mul ha.ne_zero hn,
      Finset.sup_union, ha.primeFactors, Finset.sup_singleton, id_eq]
    exact congrArg (max a) (ih hl)

lemma small (p : ℕ) (hp : p < 48) (prime : p.Prime) :
    ∃ k : ℕ, g^[k] p = 13 ∨ g^[k] p = 47 := by
  let hits := fun n : ℕ => ∃ k : ℕ, g^[k] n = 13 ∨ g^[k] n = 47
  have back (x q : ℕ) (l : List ℕ) (prod : 6*x+1 = l.prod)
      (pr : ∀ a ∈ l, Nat.Prime a) (largest : l.foldr max 0 = q) (hq : hits q) : hits x := by
    have step : g x = q := by unfold g; rw [prod, factor_list l pr, largest]
    obtain ⟨k,hk⟩ := hq
    exact ⟨k+1, by rwa [Function.iterate_succ_apply, step]⟩
  have v13 : hits 13 := ⟨0, Or.inl rfl⟩
  have v47 : hits 47 := ⟨0, Or.inr rfl⟩
  have v2 := back 2 13 [13] rfl (by norm_num [List.forall_mem_cons]) rfl v13
  have v743 := back 743 13 [7, 7, 7, 13] rfl (by norm_num [List.forall_mem_cons]) rfl v13
  have v619 := back 619 743 [5, 743] rfl (by norm_num [List.forall_mem_cons]) rfl v743
  have v103 := back 103 619 [619] rfl (by norm_num [List.forall_mem_cons]) rfl v619
  have v17 := back 17 103 [103] rfl (by norm_num [List.forall_mem_cons]) rfl v103
  have v223 := back 223 103 [13, 103] rfl (by norm_num [List.forall_mem_cons]) rfl v103
  have v31 := back 31 17 [11, 17] rfl (by norm_num [List.forall_mem_cons]) rfl v17
  have v37 := back 37 223 [223] rfl (by norm_num [List.forall_mem_cons]) rfl v223
  have v5 := back 5 31 [31] rfl (by norm_num [List.forall_mem_cons]) rfl v31
  have v43 := back 43 37 [7, 37] rfl (by norm_num [List.forall_mem_cons]) rfl v37
  have v67 := back 67 31 [13, 31] rfl (by norm_num [List.forall_mem_cons]) rfl v31
  have v7 := back 7 43 [43] rfl (by norm_num [List.forall_mem_cons]) rfl v43
  have v11 := back 11 67 [67] rfl (by norm_num [List.forall_mem_cons]) rfl v67
  have v547 := back 547 67 [7, 7, 67] rfl (by norm_num [List.forall_mem_cons]) rfl v67
  have v29 := back 29 7 [5, 5, 7] rfl (by norm_num [List.forall_mem_cons]) rfl v7
  have v13219 := back 13219 547 [5, 29, 547] rfl (by norm_num [List.forall_mem_cons]) rfl v547
  have v2203 := back 2203 13219 [13219] rfl (by norm_num [List.forall_mem_cons]) rfl v13219
  have v367 := back 367 2203 [2203] rfl (by norm_num [List.forall_mem_cons]) rfl v2203
  have v61 := back 61 367 [367] rfl (by norm_num [List.forall_mem_cons]) rfl v367
  have v71 := back 71 61 [7, 61] rfl (by norm_num [List.forall_mem_cons]) rfl v61
  have v59 := back 59 71 [5, 71] rfl (by norm_num [List.forall_mem_cons]) rfl v71
  have v167 := back 167 59 [17, 59] rfl (by norm_num [List.forall_mem_cons]) rfl v59
  have v139 := back 139 167 [5, 167] rfl (by norm_num [List.forall_mem_cons]) rfl v167
  have v23 := back 23 139 [139] rfl (by norm_num [List.forall_mem_cons]) rfl v139
  have v19 := back 19 23 [5, 23] rfl (by norm_num [List.forall_mem_cons]) rfl v23
  have v3 := back 3 19 [19] rfl (by norm_num [List.forall_mem_cons]) rfl v19
  have v41 := back 41 19 [13, 19] rfl (by norm_num [List.forall_mem_cons]) rfl v19
  change hits p
  interval_cases p <;> first | assumption | norm_num at prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392329.main := by
  intro cycles returns
  have hit : ∀ p : ℕ, p.Prime → ∃ k : ℕ, g^[k] p = 13 ∨ g^[k] p = 47 := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp
      by_cases sm : p < 48
      · exact small p sm hp
      have descend (j : ℕ) (hj : g^[j] p < p) :
          ∃ k : ℕ, g^[k] p = 13 ∨ g^[k] p = 47 := by
        obtain ⟨t,ht⟩ := ih _ hj (iter_prime hp j)
        exact ⟨t+j, by rwa [Function.iterate_add_apply]⟩
      obtain ⟨L,hL,hret⟩ := returns p (by omega) hp
      by_cases below : ∃ j < L, g^[j] p < p
      · obtain ⟨j,_,hj⟩ := below
        exact descend j hj
      by_cases strict : g^[L] p < p
      · exact descend L strict
      have closed : g^[L] p = p := by omega
      have bound := cycle_minimum (x := fun j => g^[j] p) hL hp.pos
        (by intro j hj; by_cases e : j = L
            · subst j; exact closed.ge
            · exact Nat.le_of_not_gt (fun hlt => below ⟨j, by omega, hlt⟩))
        (by intro i _; simpa only [Function.iterate_succ_apply'] using
              (step_factors (iter_prime hp i).pos).2) closed
      exact (below (cycles L p hL (by omega) hp bound closed)).elim
  intro n hn
  obtain ⟨k,hk⟩ := hit (g n) (step_factors hn).1
  exact ⟨k+1, by simpa only [Function.iterate_succ_apply] using hk⟩

end OMA.R_oeis_a392329_R2
