import Std

/-! Uniform divisibility depth from a finite first layer.

Apply this to doubling on an abelian group, with z its zero.
A depth-k preimage of x is a y satisfying d^[k](y) = x.
The proofs only need a map, a distinguished element and finite
coverage of the nonzero elements that map to it.
-/
namespace FiniteHeight

def steps (d : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => steps d n (d x)

theorem steps_add (d : α → α) (n m : Nat) (x : α) :
    steps d (n + m) x = steps d n (steps d m x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => exact ih (d x)

theorem obstruct_later {d : α → α} {x : α} {k n : Nat} (h : k ≤ n)
    (blocked : ∀ y, steps d k y ≠ x) : ∀ y, steps d n y ≠ x := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  intro y
  rw [steps_add]
  exact blocked _

theorem uniform_on_list (d : α → α) (xs : List α)
    (blocked : ∀ x ∈ xs, ∃ k, ∀ y, steps d k y ≠ x) :
    ∃ k, ∀ x ∈ xs, ∀ y, steps d k y ≠ x := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨k, hk⟩ := blocked x (by simp)
    obtain ⟨j, hj⟩ := ih (fun a ha => blocked a (List.mem_cons_of_mem _ ha))
    refine ⟨max k j, ?_⟩
    intro a ha
    cases List.mem_cons.mp ha with
    | inl h => exact h ▸ obstruct_later (Nat.le_max_left _ _) hk
    | inr h => exact obstruct_later (Nat.le_max_right _ _) (hj _ h)

theorem uniform_first_layer (d : α → α) (z : α) (xs : List α)
    (cover : ∀ x, x ∈ xs ↔ x ≠ z ∧ d x = z) :
    (¬ ∃ x, x ≠ z ∧ d x = z ∧ ∀ n, ∃ y, steps d n y = x) ↔
      ∃ k, ∀ x, x ≠ z → d x = z → ∀ y, steps d k y ≠ x := by
  classical
  constructor
  · intro h
    have B : ∀ x ∈ xs, ∃ k, ∀ y, steps d k y ≠ x := by
      intro x hx
      apply Classical.byContradiction
      intro hn
      apply h
      obtain ⟨hne, hz⟩ := (cover x).mp hx
      refine ⟨x, hne, hz, fun n => Classical.byContradiction ?_⟩
      intro hn'
      exact hn ⟨n, fun y hy => hn' ⟨y, hy⟩⟩
    obtain ⟨k, hk⟩ := uniform_on_list d xs B
    exact ⟨k, fun x hn hz => hk x ((cover x).mpr ⟨hn, hz⟩)⟩
  · rintro ⟨k, hk⟩ ⟨x, hn, hz, allDepths⟩
    obtain ⟨y, hy⟩ := allDepths k
    exact hk x hn hz y hy

theorem bounded_torsion {d : α → α} {z : α} {k : Nat}
    (blocked : ∀ x, x ≠ z → d x = z → ∀ y, steps d k y ≠ x)
    (r : Nat) (y : α) (h : steps d (k + r) y = z) : steps d k y = z := by
  induction r generalizing y with
  | zero => exact h
  | succ r ih =>
    have hdy : steps d k (d y) = z := ih (d y) h
    apply Classical.byContradiction
    intro hn
    have hz : d (steps d k y) = z := by
      have e := steps_add d 1 k y
      rw [Nat.add_comm] at e
      exact e.symm.trans hdy
    exact blocked _ hn hz y rfl

end FiniteHeight
