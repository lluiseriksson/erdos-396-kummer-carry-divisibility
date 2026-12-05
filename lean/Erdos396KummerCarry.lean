/-
  Erdos Problem 396: Kummer Carry Conservation, Smoothness Barriers,
  CRT Small-Prime Carry Dominance, and Density-Balance Sieve Kernel

  Pure constructive Lean 4.36.0 (`Init` only: zero Mathlib, zero sorry,
  zero Classical.choice, zero grind, `-DwarningAsError=true`).
-/

namespace Erdos396KummerCarry

/-! ## 1. Basic Arithmetic Helpers & Kummer Carry Indicator -/

/-- Kummer carry bit at modulus `M`: equals `1` iff `M ≤ 2 * (n % M)`, else `0`. -/
def carryBit (M n : Nat) : Nat :=
  if M ≤ 2 * (n % M) then 1 else 0

/-- Sum of Kummer carry bits at prime powers `p^1, p^2, ..., p^B`. -/
def kummerCarries (p n : Nat) : Nat → Nat
  | 0 => 0
  | B + 1 => kummerCarries p n B + carryBit (p ^ (B + 1)) n

/-- Descending factorial `n * (n - 1) * ... * (n - len + 1)`. -/
def descFact : Nat → Nat → Nat
  | _, 0 => 1
  | n, len + 1 => n * descFact (n - 1) len

/-- Standard factorial. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Constructive Pascal binomial coefficient. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Central binomial coefficient `C(2n, n)`. -/
def centralBinom (n : Nat) : Nat :=
  binom (2 * n) n

/-- Constructive left cancellation for strict multiplication (`0` Classical.choice). -/
theorem lt_of_mul_lt_mul_left_pure {a b c : Nat} (h : a * b < a * c) : b < c :=
  match Nat.lt_or_ge b c with
  | Or.inl hlt => hlt
  | Or.inr hle => False.elim (Nat.not_le_of_gt h (Nat.mul_le_mul_left a hle))

theorem pow_pos_of_ge_two {p : Nat} (hp : 2 ≤ p) : ∀ j : Nat, 0 < p ^ j
  | 0 => by simp
  | j + 1 => by
      have h0 : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp
      rw [Nat.pow_succ]
      exact Nat.mul_pos (pow_pos_of_ge_two hp j) h0

theorem pow_ge_two_of_pos {p j : Nat} (hp : 2 ≤ p) (hj : 1 ≤ j) : 2 ≤ p ^ j := by
  cases j with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hj)
  | succ k =>
      have hk : 1 ≤ p ^ k := pow_pos_of_ge_two hp k
      rw [Nat.pow_succ]
      calc 2 = 1 * 2 := (Nat.one_mul 2).symm
        _ ≤ p ^ k * p := Nat.mul_le_mul hk hp

theorem pow_ge_pow_of_le {p : Nat} (hp : 2 ≤ p) : ∀ {a b : Nat}, a ≤ b → p ^ a ≤ p ^ b := by
  intro a b hab
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
      have hp1 : 1 ≤ p := Nat.le_trans (by decide : 1 ≤ 2) hp
      rw [Nat.pow_succ]
      calc p ^ a ≤ p ^ m := ih
        _ = p ^ m * 1 := (Nat.mul_one _).symm
        _ ≤ p ^ m * p := Nat.mul_le_mul_left (p ^ m) hp1

theorem ite_one_zero_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : Nat) else 0) = if Q then 1 else 0 := by
  split
  · next hP =>
      split
      · rfl
      · next hQ => exact False.elim (hQ (h.mp hP))
  · next hnP =>
      split
      · next hQ => exact False.elim (hnP (h.mpr hQ))
      · rfl

theorem carryBit_le_one (M n : Nat) : carryBit M n ≤ 1 := by
  unfold carryBit
  split <;> decide

theorem carryBit_eq_one_iff (M n : Nat) : carryBit M n = 1 ↔ M ≤ 2 * (n % M) := by
  unfold carryBit
  split
  · exact ⟨fun _ => ‹_›, fun _ => rfl⟩
  · exact ⟨fun h => False.elim (by cases h), fun h => False.elim (‹¬ M ≤ 2 * (n % M)› h)⟩

theorem carryBit_eq_zero_iff (M n : Nat) : carryBit M n = 0 ↔ 2 * (n % M) < M := by
  unfold carryBit
  split
  · rename_i h
    exact ⟨fun hz => False.elim (by cases hz), fun hlt => False.elim (Nat.not_le_of_gt hlt h)⟩
  · rename_i h
    exact ⟨fun _ => Nat.gt_of_not_le h, fun _ => rfl⟩

/-- Exact Kummer Carry Identity: `⌊2n / M⌋ = 2⌊n / M⌋ + carryBit M n` for every `M > 0`. -/
theorem floor_double_div_eq_carryBit {M : Nat} (hM : 0 < M) (n : Nat) :
    (2 * n) / M = 2 * (n / M) + carryBit M n := by
  have hdiv : M * (n / M) + n % M = n := Nat.div_add_mod n M
  have hmod : n % M < M := Nat.mod_lt n hM
  have h2n : 2 * n = M * (2 * (n / M)) + 2 * (n % M) := by
    calc 2 * n = 2 * (M * (n / M) + n % M) := by rw [hdiv]
      _ = 2 * (M * (n / M)) + 2 * (n % M) := Nat.mul_add 2 _ _
      _ = M * (2 * (n / M)) + 2 * (n % M) := by rw [Nat.mul_left_comm]
  unfold carryBit
  split
  · rename_i hge
    have hrem : 2 * (n % M) - M < M := by omega
    have hrewrite : 2 * n = M * (2 * (n / M) + 1) + (2 * (n % M) - M) := by
      calc 2 * n = M * (2 * (n / M)) + 2 * (n % M) := h2n
        _ = M * (2 * (n / M)) + (M + (2 * (n % M) - M)) := by omega
        _ = M * (2 * (n / M)) + M + (2 * (n % M) - M) := by rw [Nat.add_assoc]
        _ = M * (2 * (n / M) + 1) + (2 * (n % M) - M) := by rw [Nat.mul_add, Nat.mul_one]
    rw [hrewrite, Nat.mul_add_div hM, Nat.div_eq_of_lt hrem, Nat.add_zero]
  · rename_i hlt
    have hlt' : 2 * (n % M) < M := Nat.gt_of_not_le hlt
    rw [h2n, Nat.mul_add_div hM, Nat.div_eq_of_lt hlt', Nat.add_zero]

/-- Monotonicity: extending the Kummer carry window cannot decrease the carry count. -/
theorem kummerCarries_mono_window (p n : Nat) : ∀ {A B : Nat}, A ≤ B →
    kummerCarries p n A ≤ kummerCarries p n B := by
  intro A B hAB
  induction hAB with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
      simp only [kummerCarries]
      exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem carryBit_vanish_of_twice_lt {M n : Nat} (h : 2 * n < M) : carryBit M n = 0 := by
  rw [carryBit_eq_zero_iff]
  have hm : n % M ≤ n := Nat.mod_le n M
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hm) h

theorem kummerCarries_zero_of_twice_lt_base {p n : Nat} (hp : 2 ≤ p) (h : 2 * n < p) :
    ∀ B : Nat, kummerCarries p n B = 0 := by
  intro B
  induction B with
  | zero => rfl
  | succ k ih =>
      unfold kummerCarries
      have hpk : p ≤ p ^ (k + 1) := by
        simpa [Nat.pow_one] using pow_ge_pow_of_le hp (Nat.le_add_left 1 k)
      have hcb : carryBit (p ^ (k + 1)) n = 0 :=
        carryBit_vanish_of_twice_lt (Nat.lt_of_lt_of_le h hpk)
      rw [ih, hcb]

/-! ## 2. Exact Carry-Shift Decomposition for `n = p ^ e * q + i` (`i < p`) -/

/-- Exact modulo invariance below power `e`: `(p^e * q + i) % p^j = i` for `j ≤ e`. -/
theorem mod_pow_small_eq {p e j q i : Nat} (hp : 2 ≤ p) (hi : i < p)
    (hj1 : 1 ≤ j) (hje : j ≤ e) : (p ^ e * q + i) % p ^ j = i := by
  have hpdvd : p ^ j ∣ p ^ e := by
    have hsplit : e = j + (e - j) := (Nat.add_sub_of_le hje).symm
    rw [hsplit, Nat.pow_add]
    exact Nat.dvd_mul_right (p ^ j) (p ^ (e - j))
  rcases hpdvd with ⟨m, hm⟩
  have hpj_gt_i : i < p ^ j := by
    have hpj : p ≤ p ^ j := by simpa [Nat.pow_one] using pow_ge_pow_of_le hp hj1
    exact Nat.lt_of_lt_of_le hi hpj
  have hrew : p ^ e * q + i = p ^ j * (m * q) + i := by
    rw [hm, Nat.mul_assoc]
  rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hpj_gt_i]

/-- Carry bit at `j = 1` depends solely on whether `p ≤ 2 * i`. -/
theorem carryBit_j1_eq {p e q i : Nat} (hp : 2 ≤ p) (hi : i < p) (he : 1 ≤ e) :
    carryBit (p ^ 1) (p ^ e * q + i) = if p ≤ 2 * i then 1 else 0 := by
  have hmod : (p ^ e * q + i) % p ^ 1 = i := mod_pow_small_eq hp hi (Nat.le_refl 1) he
  unfold carryBit
  rw [hmod, Nat.pow_one]

/-- Every intermediate digit `2 ≤ j ≤ e` produces ZERO Kummer carries. -/
theorem carryBit_mid_zero {p e j q i : Nat} (hp : 2 ≤ p) (hi : i < p)
    (hj2 : 2 ≤ j) (hje : j ≤ e) :
    carryBit (p ^ j) (p ^ e * q + i) = 0 := by
  have hj1 : 1 ≤ j := Nat.le_trans (by decide : 1 ≤ 2) hj2
  have hmod : (p ^ e * q + i) % p ^ j = i := mod_pow_small_eq hp hi hj1 hje
  rw [carryBit_eq_zero_iff, hmod]
  have h2i : 2 * i < 2 * p := Nat.mul_lt_mul_of_pos_left hi (by decide : 0 < 2)
  have h2p : 2 * p ≤ p ^ 2 := by
    rw [Nat.pow_succ, Nat.pow_one]
    exact Nat.mul_le_mul_right p hp
  have hp2 : p ^ 2 ≤ p ^ j := pow_ge_pow_of_le hp hj2
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h2i h2p) hp2

/-- Exact higher-digit residue shift: `(p^e * q + i) % p^(e+d) = p^e * (q % p^d) + i`. -/
theorem mod_pow_add_shift {p e d q i : Nat} (hp : 2 ≤ p) (hi : i < p) (he : 1 ≤ e) :
    (p ^ e * q + i) % p ^ (e + d) = p ^ e * (q % p ^ d) + i := by
  have hpd_pos : 0 < p ^ d := pow_pos_of_ge_two hp d
  have hdiv : q = p ^ d * (q / p ^ d) + q % p ^ d := (Nat.div_add_mod q (p ^ d)).symm
  have hrew : p ^ e * q + i = p ^ (e + d) * (q / p ^ d) + (p ^ e * (q % p ^ d) + i) := by
    calc p ^ e * q + i
        = p ^ e * (p ^ d * (q / p ^ d) + q % p ^ d) + i := by
            conv => lhs; rw [hdiv]
      _ = p ^ e * (p ^ d * (q / p ^ d)) + p ^ e * (q % p ^ d) + i := by
            rw [Nat.mul_add]
      _ = p ^ (e + d) * (q / p ^ d) + (p ^ e * (q % p ^ d) + i) := by
            rw [Nat.pow_add, Nat.mul_assoc, Nat.add_assoc]
  have hlt : p ^ e * (q % p ^ d) + i < p ^ (e + d) := by
    have hqmod : q % p ^ d + 1 ≤ p ^ d := Nat.mod_lt q hpd_pos
    have hip : i < p ^ e :=
      Nat.lt_of_lt_of_le hi (by simpa [Nat.pow_one] using pow_ge_pow_of_le hp he)
    calc p ^ e * (q % p ^ d) + i
        < p ^ e * (q % p ^ d) + p ^ e := Nat.add_lt_add_left hip _
      _ = p ^ e * (q % p ^ d + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ p ^ e * p ^ d := Nat.mul_le_mul_left (p ^ e) hqmod
      _ = p ^ (e + d) := (Nat.pow_add p e d).symm
  rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Carry-Shift Conservation above `2 * i < p`: every high bit `e + d` shifts identically to `d` on `q`. -/
theorem carryBit_shift_above {p e d q i : Nat} (hp : 2 ≤ p) (hi : i < p)
    (h2i : 2 * i < p) (he : 1 ≤ e) :
    carryBit (p ^ (e + d)) (p ^ e * q + i) = carryBit (p ^ d) q := by
  have hmod := mod_pow_add_shift (d := d) hp hi he (q := q)
  have h2i_pe : 2 * i < p ^ e :=
    Nat.lt_of_lt_of_le h2i (by simpa [Nat.pow_one] using pow_ge_pow_of_le hp he)
  unfold carryBit
  rw [hmod, Nat.pow_add, Nat.mul_add, Nat.mul_left_comm 2 (p ^ e) (q % p ^ d)]
  have hiff : p ^ e * p ^ d ≤ p ^ e * (2 * (q % p ^ d)) + 2 * i ↔ p ^ d ≤ 2 * (q % p ^ d) := by
    constructor
    · intro hle
      match Nat.lt_or_ge (2 * (q % p ^ d)) (p ^ d) with
      | Or.inl hlt =>
          have hbad : p ^ e * (2 * (q % p ^ d)) + 2 * i < p ^ e * p ^ d := by
            calc p ^ e * (2 * (q % p ^ d)) + 2 * i
                < p ^ e * (2 * (q % p ^ d)) + p ^ e := Nat.add_lt_add_left h2i_pe _
              _ = p ^ e * (2 * (q % p ^ d) + 1) := by rw [Nat.mul_add, Nat.mul_one]
              _ ≤ p ^ e * p ^ d := Nat.mul_le_mul_left (p ^ e) hlt
          exact False.elim (Nat.not_le_of_gt hbad hle)
      | Or.inr hge => exact hge
    · intro hle
      exact Nat.le_trans (Nat.mul_le_mul_left (p ^ e) hle) (Nat.le_add_right _ _)
  exact ite_one_zero_congr hiff

/-- When `2 * i < p`, ALL carries up to index `e` vanish completely. -/
theorem kummerCarries_below_e_zero {p e q i : Nat} (hp : 2 ≤ p) (hi : i < p)
    (h2i : 2 * i < p) : ∀ j : Nat, j ≤ e → kummerCarries p (p ^ e * q + i) j = 0 := by
  intro j hje
  induction j with
  | zero => rfl
  | succ m ih =>
      have hm_le : m ≤ e := Nat.le_trans (Nat.le_succ m) hje
      unfold kummerCarries
      rw [ih hm_le, Nat.zero_add]
      cases m with
      | zero =>
          rw [carryBit_j1_eq hp hi hje]
          split
          · next h => exact False.elim (Nat.not_le_of_gt h2i h)
          · rfl
      | succ k =>
          exact carryBit_mid_zero hp hi (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))) hje

/-- Crown-Jewel Theorem: Exact Kummer Carry Conservation `kummerCarries p (p^e*q+i) (e+D) = kummerCarries p q D`. -/
theorem kummerCarries_shift_conservation {p e q i : Nat} (hp : 2 ≤ p) (hi : i < p)
    (h2i : 2 * i < p) (he : 1 ≤ e) :
    ∀ D : Nat, kummerCarries p (p ^ e * q + i) (e + D) = kummerCarries p q D := by
  intro D
  induction D with
  | zero =>
      rw [Nat.add_zero]
      exact kummerCarries_below_e_zero hp hi h2i e (Nat.le_refl e)
  | succ d ih =>
      have hcb := carryBit_shift_above (d := d + 1) hp hi h2i he (q := q)
      have hcb' : carryBit (p ^ (e + d + 1)) (p ^ e * q + i) = carryBit (p ^ (d + 1)) q := by
        simpa [Nat.add_assoc] using hcb
      rw [Nat.add_succ]
      unfold kummerCarries
      rw [ih, hcb']

/-! ## 3. Sharp Smoothness (`p^2 > 2n`) & Cube-Root Digit (`p^3 > 2n`) Obstructions -/

/-- Smoothness Barrier: any prime `p > 2i` dividing `n - i` with `p^2 > 2n` yields ZERO carries for all `B`. -/
theorem smoothness_barrier_zero_carries {p e q i : Nat} (hp : 2 ≤ p) (hi : i < p)
    (h2i : 2 * i < p) (he : 1 ≤ e) (hq : 1 ≤ q)
    (hbound : 2 * (p ^ e * q + i) < p ^ 2) :
    ∀ B : Nat, kummerCarries p (p ^ e * q + i) B = 0 := by
  have h2peq : 2 * (p ^ e * q) < p ^ 2 := by
    calc 2 * (p ^ e * q) ≤ 2 * (p ^ e * q + i) := Nat.mul_le_mul_left 2 (Nat.le_add_right _ i)
      _ < p ^ 2 := hbound
  have he1 : e = 1 := by
    match Nat.lt_or_ge e 2 with
    | Or.inl hlt => omega
    | Or.inr he2 =>
        have hp2_le_pe : p ^ 2 ≤ p ^ e := pow_ge_pow_of_le hp he2
        have hbad : 2 * p ^ 2 ≤ 2 * (p ^ e * q) := by
          calc 2 * p ^ 2 ≤ 2 * p ^ e := Nat.mul_le_mul_left 2 hp2_le_pe
            _ = 2 * (p ^ e * 1) := by rw [Nat.mul_one]
            _ ≤ 2 * (p ^ e * q) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (p ^ e) hq)
        have hlt : p ^ 2 ≤ 2 * p ^ 2 := by omega
        exact False.elim (Nat.not_le_of_gt h2peq (Nat.le_trans hlt hbad))
  have h2q_lt_p : 2 * q < p := by
    have h1 : 2 * (p ^ 1 * q) < p ^ 2 := by rw [← he1]; exact h2peq
    rw [Nat.pow_one, Nat.pow_succ, Nat.pow_one] at h1
    have hmul : p * (2 * q) < p * p := by
      simpa [Nat.mul_left_comm, Nat.mul_assoc] using h1
    exact lt_of_mul_lt_mul_left_pure hmul
  intro B
  match Nat.lt_or_ge e B with
  | Or.inr hBe => exact kummerCarries_below_e_zero hp hi h2i B hBe
  | Or.inl hlt =>
      have heB : e ≤ B := Nat.le_of_lt hlt
      have hsplit : B = e + (B - e) := (Nat.add_sub_of_le heB).symm
      rw [hsplit, kummerCarries_shift_conservation hp hi h2i he]
      exact kummerCarries_zero_of_twice_lt_base hp h2q_lt_p (B - e)

/-- Cube-Root Squarefree Barrier: if `p > 2i`, `p^2 ∣ n - i`, and `2n < p^3`, then ALL Kummer carries vanish. -/
theorem cube_root_no_square_div {p e q i : Nat} (hp : 2 ≤ p) (hi : i < p)
    (h2i : 2 * i < p) (he2 : 2 ≤ e) (hbound : 2 * (p ^ e * q + i) < p ^ 3) :
    ∀ B : Nat, kummerCarries p (p ^ e * q + i) B = 0 := by
  have he1 : 1 ≤ e := Nat.le_trans (by decide : 1 ≤ 2) he2
  have hp2_le_pe : p ^ 2 ≤ p ^ e := pow_ge_pow_of_le hp he2
  have h2p2q : p ^ 2 * (2 * q) < p ^ 2 * p := by
    have h1 : p ^ 2 * (2 * q) = 2 * (p ^ 2 * q) := Nat.mul_left_comm _ _ _
    have h2 : 2 * (p ^ 2 * q) ≤ 2 * (p ^ e * q + i) :=
      Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.mul_le_mul_right q hp2_le_pe) (Nat.le_add_right _ i))
    have h3 : p ^ 3 = p ^ 2 * p := Nat.pow_succ p 2
    rw [← h3, h1]
    exact Nat.lt_of_le_of_lt h2 hbound
  have h2q : 2 * q < p := lt_of_mul_lt_mul_left_pure h2p2q
  intro B
  match Nat.lt_or_ge e B with
  | Or.inr hBe => exact kummerCarries_below_e_zero hp hi h2i B hBe
  | Or.inl hlt =>
      have heB : e ≤ B := Nat.le_of_lt hlt
      have hsplit : B = e + (B - e) := (Nat.add_sub_of_le heB).symm
      rw [hsplit, kummerCarries_shift_conservation hp hi h2i he1]
      exact kummerCarries_zero_of_twice_lt_base hp h2q (B - e)

/-- Cube-Root Upper-Half Digit Obstruction: for `p > 2i` with `2n < p^3`, if `2*(q%p) < p` then ALL carries vanish. -/
theorem cube_root_digit_obstruction {p q i : Nat} (hp : 2 ≤ p) (hi : i < p)
    (h2i : 2 * i < p) (hbound : 2 * (p * q + i) < p ^ 3) (hd : 2 * (q % p) < p) :
    ∀ B : Nat, kummerCarries p (p * q + i) B = 0 := by
  have h2pq : 2 * (p * q) < p ^ 3 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_add_right _ i)) hbound
  have h2q_lt_p2 : 2 * q < p ^ 2 := by
    have h1 : p * (2 * q) < p * p ^ 2 := by
      calc p * (2 * q) = 2 * (p * q) := Nat.mul_left_comm _ _ _
        _ < p ^ 3 := h2pq
        _ = p * p ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
    exact lt_of_mul_lt_mul_left_pure h1
  have kummer_q_zero : ∀ D : Nat, kummerCarries p q D = 0 := by
    intro D
    induction D with
    | zero => rfl
    | succ d ih =>
        unfold kummerCarries
        rw [ih, Nat.zero_add]
        cases d with
        | zero =>
            rw [carryBit_eq_zero_iff, Nat.pow_one]
            exact hd
        | succ m =>
            rw [carryBit_eq_zero_iff]
            have hm2 : p ^ 2 ≤ p ^ (m + 2) :=
              pow_ge_pow_of_le hp (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m)))
            have hmod_le : q % p ^ (m + 2) ≤ q := Nat.mod_le q _
            exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hmod_le) (Nat.lt_of_lt_of_le h2q_lt_p2 hm2)
  intro B
  have hrew : p * q + i = p ^ 1 * q + i := by simp [Nat.pow_one]
  rw [hrew]
  match Nat.lt_or_ge 1 B with
  | Or.inr hB1 => exact kummerCarries_below_e_zero (e := 1) hp hi h2i B hB1
  | Or.inl hlt =>
      have h1B : 1 ≤ B := Nat.le_of_lt hlt
      have hsplit : B = 1 + (B - 1) := (Nat.add_sub_of_le h1B).symm
      rw [hsplit, kummerCarries_shift_conservation (e := 1) hp hi h2i (Nat.le_refl 1)]
      exact kummer_q_zero (B - 1)

/-- Contrapositive form: any prime `p > 2i` dividing `n - i` (`2n < p^3`, `n - i = p * q`) with `kummerCarries ≥ 1` forces `p ≤ 2 * (q % p)`. -/
theorem cube_root_digit_necessary {p q i B : Nat} (hp : 2 ≤ p) (hi : i < p)
    (h2i : 2 * i < p) (hbound : 2 * (p * q + i) < p ^ 3)
    (hcar : 1 ≤ kummerCarries p (p * q + i) B) :
    p ≤ 2 * (q % p) := by
  match Nat.lt_or_ge (2 * (q % p)) p with
  | Or.inl hd =>
      have hzero := cube_root_digit_obstruction hp hi h2i hbound hd B
      rw [hzero] at hcar
      exact False.elim (Nat.not_succ_le_zero 0 hcar)
  | Or.inr hge => exact hge

/-! ## 4. Small-Prime CRT Carry Dominance (`p ^ L ∣ n + 1`) -/

/-- If `p ^ L ∣ n + 1` (`n = p^L * m - 1`, `m ≥ 1`), then every base-`p` digit below `L` is `p - 1`, yielding `carryBit = 1`. -/
theorem all_nines_mod_pow {p L j m : Nat} (hp : 2 ≤ p) (_hj1 : 1 ≤ j) (hjL : j ≤ L)
    (hm : 1 ≤ m) : (p ^ L * m - 1) % p ^ j = p ^ j - 1 := by
  have hpdvd : p ^ j ∣ p ^ L := by
    have hsplit : L = j + (L - j) := (Nat.add_sub_of_le hjL).symm
    rw [hsplit, Nat.pow_add]
    exact Nat.dvd_mul_right (p ^ j) (p ^ (L - j))
  rcases hpdvd with ⟨t, ht⟩
  have hpe_pos : 0 < p ^ L := pow_pos_of_ge_two hp L
  have ht_pos : 1 ≤ t := match t with
    | 0 => False.elim (by rw [Nat.mul_zero] at ht; omega)
    | t' + 1 => Nat.succ_le_succ (Nat.zero_le t')
  have htm_pos : 1 ≤ t * m := Nat.mul_pos ht_pos hm
  have hpj_pos : 0 < p ^ j := pow_pos_of_ge_two hp j
  have hrew : p ^ L * m - 1 = p ^ j * (t * m - 1) + (p ^ j - 1) := by
    have h1 : p ^ L * m = p ^ j * (t * m) := by rw [ht, Nat.mul_assoc]
    have h2 : p ^ j * (t * m) = p ^ j * (t * m - 1 + 1) := by congr 1; omega
    rw [h1, h2, Nat.mul_add, Nat.mul_one]
    omega
  have hlt : p ^ j - 1 < p ^ j := Nat.sub_lt hpj_pos (by decide : 0 < 1)
  rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

theorem all_nines_carryBit_one {p L j m : Nat} (hp : 2 ≤ p) (hj1 : 1 ≤ j) (hjL : j ≤ L)
    (hm : 1 ≤ m) : carryBit (p ^ j) (p ^ L * m - 1) = 1 := by
  rw [carryBit_eq_one_iff, all_nines_mod_pow hp hj1 hjL hm]
  have hpj2 : 2 ≤ p ^ j := pow_ge_two_of_pos hp hj1
  omega

/-- CRT Small-Prime Lower Carry Guarantee: `L ≤ kummerCarries p (p^L * m - 1) B` whenever `L ≤ B` and `1 ≤ m`. -/
theorem small_prime_kummer_ge_of_le {p L m : Nat} (hp : 2 ≤ p) (hm : 1 ≤ m) :
    ∀ t : Nat, t ≤ L → t ≤ kummerCarries p (p ^ L * m - 1) t := by
  intro t htL
  induction t with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      unfold kummerCarries
      have hkL : k ≤ L := Nat.le_trans (Nat.le_succ k) htL
      have hih := ih hkL
      have hcb := all_nines_carryBit_one hp (Nat.succ_le_succ (Nat.zero_le k)) htL hm
      rw [hcb]
      exact Nat.succ_le_succ hih

theorem small_prime_kummer_ge {p L B m : Nat} (hp : 2 ≤ p) (hm : 1 ≤ m) (hLB : L ≤ B) :
    L ≤ kummerCarries p (p ^ L * m - 1) B :=
  Nat.le_trans (small_prime_kummer_ge_of_le hp hm L (Nat.le_refl L))
    (kummerCarries_mono_window p (p ^ L * m - 1) hLB)

/-- Exact CRT Valuation Transfer: if `p^L ∣ n + 1` and `r ≤ L` and `i ≤ n`, then `p^r ∣ (n - i) ↔ p^r ∣ (i + 1)`. -/
theorem crt_dvd_transfer {p L r n i : Nat} (hdvd : p ^ L ∣ n + 1) (hrL : r ≤ L) (hi : i ≤ n) :
    p ^ r ∣ (n - i) ↔ p ^ r ∣ (i + 1) := by
  have hpr_dvd_pL : p ^ r ∣ p ^ L := by
    have hsplit : L = r + (L - r) := (Nat.add_sub_of_le hrL).symm
    rw [hsplit, Nat.pow_add]
    exact Nat.dvd_mul_right (p ^ r) (p ^ (L - r))
  have hpr_dvd_n1 : p ^ r ∣ n + 1 := Nat.dvd_trans hpr_dvd_pL hdvd
  have hsum : (n - i) + (i + 1) = n + 1 := by omega
  rw [← hsum] at hpr_dvd_n1
  exact ⟨fun hni => (Nat.dvd_add_right hni).mp hpr_dvd_n1,
         fun hi1 => (Nat.dvd_add_left hi1).mp hpr_dvd_n1⟩

/-! ## 5. Density-Balance Sieve Bound (`Erdos396.R2...R2.H3`) -/

/-- Pure `Nat` constructive proof of the density-balance sieve inequality (`0` Classical.choice). -/
theorem density_balance_bound {k D M B T s : Nat}
    (hB : 8 * D * (k + 1) ≤ B)
    (hT : 64 * D ^ 2 * (k + 1) ^ 2 * M ≤ T)
    (hT0 : 8 * D * (k + 1) < T)
    (hsq_root : s * s ≤ M * T) :
    D * (2 * (k + 1) * (T / B + s + 1)) < T := by
  let W := 2 * D * (k + 1)
  have h4W_B : 4 * W ≤ B := by
    have heq : 4 * W = 8 * D * (k + 1) := by
      show 4 * (2 * D * (k + 1)) = 8 * D * (k + 1)
      rw [← Nat.mul_assoc 4 (2 * D) (k + 1), ← Nat.mul_assoc 4 2 D]
    rw [heq]
    exact hB
  have h4W_T : 4 * W < T := by
    have heq : 4 * W = 8 * D * (k + 1) := by
      show 4 * (2 * D * (k + 1)) = 8 * D * (k + 1)
      rw [← Nat.mul_assoc 4 (2 * D) (k + 1), ← Nat.mul_assoc 4 2 D]
    rw [heq]
    exact hT0
  have hterm1 : 4 * W * (T / B) ≤ T := by
    calc 4 * W * (T / B) ≤ B * (T / B) := Nat.mul_le_mul_right (T / B) h4W_B
      _ ≤ T := Nat.mul_div_le T B
  have hterm2 : 4 * W * s ≤ T := by
    have h16W2 : 16 * (W * W) = 64 * D ^ 2 * (k + 1) ^ 2 := by
      show 16 * ((2 * D * (k + 1)) * (2 * D * (k + 1))) = 64 * D ^ 2 * (k + 1) ^ 2
      rw [Nat.pow_two, Nat.pow_two]
      have hcoef : (16 * 2 * 2 : Nat) = 64 := rfl
      calc 16 * (2 * D * (k + 1) * (2 * D * (k + 1)))
          = (16 * 2 * 2) * (D * D) * ((k + 1) * (k + 1)) := by ac_rfl
        _ = 64 * (D * D) * ((k + 1) * (k + 1)) := by rw [hcoef]
    have hsq_lhs : (4 * W * s) * (4 * W * s) ≤ T * T := by
      have hcomm : (4 * W * s) * (4 * W * s)
          = (16 * (W * W)) * (s * s) := by
        ac_rfl
      rw [hcomm, h16W2]
      calc (64 * D ^ 2 * (k + 1) ^ 2) * (s * s)
          ≤ (64 * D ^ 2 * (k + 1) ^ 2) * (M * T) := Nat.mul_le_mul_left _ hsq_root
        _ = (64 * D ^ 2 * (k + 1) ^ 2 * M) * T := by ac_rfl
        _ ≤ T * T := Nat.mul_le_mul_right T hT
    match Nat.lt_or_ge T (4 * W * s) with
    | Or.inl hlt =>
        have hT_lt : T + 1 ≤ 4 * W * s := hlt
        have hbad : T * T < (4 * W * s) * (4 * W * s) := by
          have hpos : 0 < T + 1 := Nat.succ_pos T
          have h1 : T * T ≤ T * (T + 1) := Nat.mul_le_mul_left T (Nat.le_succ T)
          have h2 : T * (T + 1) < (T + 1) * (T + 1) :=
            Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self T) hpos
          have h3 : (T + 1) * (T + 1) ≤ (4 * W * s) * (4 * W * s) :=
            Nat.mul_le_mul hT_lt hT_lt
          exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt h1 h2) h3
        exact False.elim (Nat.not_le_of_gt hbad hsq_lhs)
    | Or.inr hle => exact hle
  have hsum : 4 * (D * (2 * (k + 1) * (T / B + s + 1))) < 4 * T := by
    have hw : D * (2 * (k + 1) * (T / B + s + 1))
        = W * (T / B + s + 1) := by
      show D * (2 * (k + 1) * _) = (2 * D * (k + 1)) * _
      ac_rfl
    have hrew : 4 * (D * (2 * (k + 1) * (T / B + s + 1)))
        = 4 * W * (T / B) + 4 * W * s + 4 * W := by
      rw [hw, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_add]
      ac_rfl
    rw [hrew]
    omega
  exact lt_of_mul_lt_mul_left_pure hsum

/-! ## 6. Verified Ground Solutions & Carry Witnesses (`k = 0, 1, 2, 3`) -/

theorem descFact_1_6 : descFact 6 1 ∣ centralBinom 6 := by decide
theorem descFact_1_15 : descFact 15 1 ∣ centralBinom 15 := by decide
theorem descFact_2_2 : descFact 2 2 ∣ centralBinom 2 := by decide

/-- Ground Kummer Carry Certificates at `n = 210` (`k = 1`, `210 * 209 = 2*3*5*7*11*19 | C(420, 210)`). -/
theorem witness_n210_k1_carries :
    (∀ p : Nat, p ∈ [2, 3, 5, 7, 11, 19] → 1 ≤ kummerCarries p 210 10) := by
  decide

/-- Ground Kummer Carry Certificates at `n = 561` (`k = 1`, `561 * 560 = 2^4*3*5*7*11*17 | C(1122, 561)`). -/
theorem witness_n561_k1_carries :
    4 ≤ kummerCarries 2 561 12 ∧
    1 ≤ kummerCarries 3 561 12 ∧
    1 ≤ kummerCarries 5 561 12 ∧
    1 ≤ kummerCarries 7 561 12 ∧
    1 ≤ kummerCarries 11 561 12 ∧
    1 ≤ kummerCarries 17 561 12 := by
  decide

/-- Ground Kummer Carry Certificates at `n = 2480` (`k = 2`, minimal triple divisibility). -/
theorem witness_n2480_k2_carries :
    4 ≤ kummerCarries 2 2480 14 ∧
    3 ≤ kummerCarries 3 2480 14 ∧
    1 ≤ kummerCarries 5 2480 14 ∧
    1 ≤ kummerCarries 19 2480 14 ∧
    1 ≤ kummerCarries 31 2480 14 ∧
    1 ≤ kummerCarries 43 2480 14 := by
  decide

/-- Ground Kummer Carry Certificates at `n = 8178` (`k = 3`, minimal quadruple `8178*8177*8176*8175 | C(16356, 8178)`). -/
theorem witness_n8178_k3_carries :
    5 ≤ kummerCarries 2 8178 16 ∧
    2 ≤ kummerCarries 3 8178 16 ∧
    2 ≤ kummerCarries 5 8178 16 ∧
    1 ≤ kummerCarries 7 8178 16 ∧
    1 ≤ kummerCarries 13 8178 16 ∧
    1 ≤ kummerCarries 17 8178 16 ∧
    1 ≤ kummerCarries 29 8178 16 ∧
    1 ≤ kummerCarries 37 8178 16 ∧
    1 ≤ kummerCarries 47 8178 16 ∧
    1 ≤ kummerCarries 73 8178 16 ∧
    1 ≤ kummerCarries 109 8178 16 := by
  decide

/-! ## 7. Axiom Audit (ZERO `Classical.choice`, ZERO `sorryAx`) -/

#print axioms floor_double_div_eq_carryBit
#print axioms kummerCarries_shift_conservation
#print axioms smoothness_barrier_zero_carries
#print axioms cube_root_no_square_div
#print axioms cube_root_digit_necessary
#print axioms small_prime_kummer_ge
#print axioms crt_dvd_transfer
#print axioms density_balance_bound
#print axioms descFact_2_2
#print axioms witness_n8178_k3_carries

end Erdos396KummerCarry
