import Std

/-!
Exact cycle reconstruction for the map in OEIS A392329.
Set c i to (6 * x i + 1) / x (i+1) on an actual orbit.
These identities use only the equality c i * x (i+1) = 6 * x i + 1.
-/
namespace A392329.Cycle

def prod (c : Nat → Nat) : Nat → Nat
  | 0 => 1
  | j+1 => prod c j * c j

def offset (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => 6 * offset c j + prod c j

theorem reconstruct (x c : Nat → Nat) (n : Nat)
    (step : ∀ i < n, c i * x (i+1) = 6 * x i + 1) :
    prod c n * x n = 6^n * x 0 + offset c n := by
  induction n with
  | zero => simp [prod, offset]
  | succ j ih =>
    have prev := ih (fun i hi => step i (by omega))
    calc
      prod c (j+1) * x (j+1) = prod c j * (6 * x j + 1) := by
        rw [prod, Nat.mul_assoc, step j (by omega)]
      _ = 6 * (prod c j * x j) + prod c j := by
        rw [Nat.mul_add, Nat.mul_one]
        ac_rfl
      _ = 6^(j+1) * x 0 + offset c (j+1) := by
        rw [prev, Nat.mul_add, Nat.pow_succ, offset]
        ac_rfl

theorem closure (x c : Nat → Nat) (n : Nat)
    (step : ∀ i < n, c i * x (i+1) = 6 * x i + 1)
    (closed : x n = x 0) :
    (prod c n - 6^n) * x 0 = offset c n := by
  have h := reconstruct x c n step
  rw [closed] at h
  rw [Nat.sub_mul, h]
  omega

theorem start_of_product (x c : Nat → Nat) (n : Nat)
    (step : ∀ i < n, c i * x (i+1) = 6 * x i + 1)
    (closed : x n = x 0) (gap : 6^n < prod c n) :
    x 0 = offset c n / (prod c n - 6^n) := by
  rw [← closure x c n step closed, Nat.mul_div_cancel_left _ (by omega)]

/-- A denominator-free bound for prefix products on a path above B. -/
theorem scaled_prefix (x c : Nat → Nat) (B n : Nat)
    (step : ∀ i < n, c i * x (i+1) = 6 * x i + 1)
    (lower : ∀ i < n, B ≤ x i) :
    prod c n * x n * B^n ≤ (6*B + 1)^n * x 0 := by
  induction n with
  | zero => simp [prod]
  | succ j ih =>
    have prev := ih (fun i hi => step i (by omega)) (fun i hi => lower i (by omega))
    have localBound : (6 * x j + 1) * B ≤ x j * (6*B + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have e : 6 * x j * B = x j * (6 * B) := by ac_rfl
      rw [e]
      exact Nat.add_le_add_left (lower j (by omega)) _
    calc
      prod c (j+1) * x (j+1) * B^(j+1)
          = (prod c j * B^j) * ((6 * x j + 1) * B) := by
              rw [prod, Nat.mul_assoc (prod c j) (c j), step j (by omega), Nat.pow_succ]
              ac_rfl
      _ ≤ (prod c j * B^j) * (x j * (6*B + 1)) := Nat.mul_le_mul_left _ localBound
      _ = (prod c j * x j * B^j) * (6*B + 1) := by ac_rfl
      _ ≤ ((6*B+1)^j * x 0) * (6*B + 1) := Nat.mul_le_mul_right _ prev
      _ = (6*B+1)^(j+1) * x 0 := by rw [Nat.pow_succ]; ac_rfl

theorem prefix_bound (x c : Nat → Nat) (B n : Nat)
    (step : ∀ i < n, c i * x (i+1) = 6 * x i + 1)
    (lower : ∀ i < n, B ≤ x i) (min_at_start : x 0 ≤ x n) (positive : 0 < x 0) :
    prod c n * B^n ≤ (6*B + 1)^n := by
  have h := scaled_prefix x c B n step lower
  have h' : (prod c n * B^n) * x 0 ≤ (6*B + 1)^n * x 0 := calc
    _ ≤ (prod c n * B^n) * x n := Nat.mul_le_mul_left _ min_at_start
    _ = prod c n * x n * B^n := by ac_rfl
    _ ≤ _ := h
  exact Nat.le_of_mul_le_mul_right h' positive

/-- Integer form of (1 + 1/M)^j ≤ M/(M-j). -/
theorem linear_cap (M j : Nat) (hj : j < M) :
    (M-j) * (M+1)^j ≤ M^j * M := by
  induction j with
  | zero => simp
  | succ j ih =>
    have prev := ih (by omega)
    have inc : M - j = (M - (j+1)) + 1 := by omega
    have localBound : (M - (j+1)) * (M+1) ≤ (M-j)*M := by
      rw [Nat.mul_add, Nat.mul_one, inc, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left (Nat.sub_le _ _) _
    calc
      (M-(j+1))*(M+1)^(j+1) = ((M-(j+1))*(M+1))*(M+1)^j := by
        rw [Nat.pow_succ]; ac_rfl
      _ ≤ ((M-j)*M)*(M+1)^j := Nat.mul_le_mul_right _ localBound
      _ = ((M-j)*(M+1)^j)*M := by ac_rfl
      _ ≤ (M^j*M)*M := Nat.mul_le_mul_right _ prev
      _ = M^(j+1)*M := by rw [Nat.pow_succ]

/-- The same integer cap used by the loop over candidate cofactor products. -/
theorem search_cap (x c : Nat → Nat) (B j : Nat)
    (step : ∀ i < j, c i * x (i+1) = 6*x i + 1) (lower : ∀ i < j, B ≤ x i)
    (minimum : x 0 ≤ x j) (pos : 0 < x 0) (hB : 0 < B) (hj : j < 6*B) :
    (6*B-j) * prod c j ≤ 6^j * (6*B) := by
  have h := prefix_bound x c B j step lower minimum pos
  have h' := Nat.le_trans (Nat.mul_le_mul_left (6*B-j) h) (linear_cap (6*B) j hj)
  have e : (6*B)^j * (6*B) = (6^j * (6*B)) * B^j := by
    rw [Nat.mul_pow]; ac_rfl
  rw [e, ← Nat.mul_assoc] at h'
  exact Nat.le_of_mul_le_mul_right h' (Nat.pow_pos hB)

end A392329.Cycle
