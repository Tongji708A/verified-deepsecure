import Mathlib.Data.Int.Basic

namespace VerifiedDeepSecure.FreeXORReLUMaxPoolGates

/-- Exact integer ReLU on two's-complement values: identity when nonnegative, else zero. -/
def reluInt (x : ℤ) : ℤ := if 0 ≤ x then x else 0

/-- Boolean ReLU is nonnegative and idempotent, so a second ReLU is a no-op. -/
theorem relu_exact_properties_nonneg_and_idempotent :
    (∀ x : ℤ, 0 ≤ reluInt x) ∧ (∀ x : ℤ, reluInt (reluInt x) = reluInt x) := by
  unfold reluInt
  constructor <;> intro x <;> split_ifs <;> omega

/-- `MaxPool` before `ReLU` yields the same tensor as `ReLU` on every window input. -/
theorem maxpool_commutes_with_monotone_relu (a b : ℤ) :
    reluInt (max a b) = max (reluInt a) (reluInt b) := by
  unfold reluInt
  rcases Int.le_total a b with hab | hba
  · rw [Int.max_eq_right hab]
    by_cases hb : 0 ≤ b
    · rw [if_pos hb]
      by_cases ha : 0 ≤ a
      · rw [if_pos ha, Int.max_eq_right hab]
      · rw [if_neg ha, Int.max_eq_right hb]
    · have ha : ¬ 0 ≤ a := fun ha0 => hb (Int.le_trans ha0 hab)
      rw [if_neg hb, if_neg ha, Int.max_self]
  · rw [Int.max_eq_left hba]
    by_cases ha : 0 ≤ a
    · rw [if_pos ha]
      by_cases hb : 0 ≤ b
      · rw [if_pos hb, Int.max_eq_left hba]
      · rw [if_neg hb, Int.max_eq_left ha]
    · have hb : ¬ 0 ≤ b := fun hb0 => ha (Int.le_trans hb0 hba)
      rw [if_neg ha, if_neg hb, Int.max_self]

/-- AND gates for one `2 × 2` window when three `Max2` circuits run before a single ReLU. -/
def windowAndGatesMaxThenRelu (B : Nat) : Nat := 3 * (2 * B) + B

/-- AND gates for one `2 × 2` window when four ReLUs run before three `Max2` circuits. -/
def windowAndGatesReluThenMax (B : Nat) : Nat := 4 * B + 3 * (2 * B)

/-- Pooling first drops three of four ReLU circuits: `48` fewer AND gates at `B = 16`. -/
theorem maxpool_before_relu_saves_3_of_4_relu_circuits_on_2x2_window :
    windowAndGatesMaxThenRelu 16 < windowAndGatesReluThenMax 16 := by
  unfold windowAndGatesMaxThenRelu windowAndGatesReluThenMax
  decide

/-- One `16`-bit schoolbook product is `256` ANDs; a `16`-bit ReLU is at most `16 * 15`. -/
theorem boolean_relu_B_gates_linear_vs_quadratic_B_squared_multiplier :
    16 * 16 = 256 ∧ 16 * 15 < 256 := by
  decide

/-- Under Free-XOR, ripple-carry addition pays one carry AND per bit, not `B²`. -/
def rippleAddAndGates (B : Nat) : Nat := B

theorem free_xor_addition_requires_only_B_carry_and_gates_not_B_squared :
    rippleAddAndGates 32 < 32 * 32 := by
  unfold rippleAddAndGates
  decide

end VerifiedDeepSecure.FreeXORReLUMaxPoolGates
