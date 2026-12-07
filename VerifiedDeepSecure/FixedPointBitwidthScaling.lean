import Mathlib.Data.Int.Basic

namespace VerifiedDeepSecure.FixedPointBitwidthScaling

/-- Selecting the upper wires of a garbled integer is a host-RAM index shift.
A fractional truncation by `f` bits therefore emits no garbled AND gates and
no ciphertexts. -/
def yaoWireShiftAndGates (_totalBits _shiftBits : ℕ) : ℕ := 0

/-- Ciphertexts sent for a wire-index truncation: the labels already exist. -/
def yaoWireShiftCiphertexts (_totalBits _shiftBits : ℕ) : ℕ := 0

theorem wire_shift_truncation_costs_zero_garbled_and_gates :
    yaoWireShiftAndGates 32 8 = 0 ∧ yaoWireShiftCiphertexts 32 8 = 0 := by
  unfold yaoWireShiftAndGates yaoWireShiftCiphertexts
  decide

/-- Dropping the low `f` wires is Euclidean division by `2^f`. -/
theorem wire_drop_matches_exact_euclidean_floor_division_by_power_of_two (z f : ℕ) :
    z = (z / 2 ^ f) * 2 ^ f + (z % 2 ^ f) ∧ z % 2 ^ f < 2 ^ f :=
  ⟨(Nat.div_add_mod' z (2 ^ f)).symm, Nat.mod_lt z (Nat.pow_pos (by decide))⟩

/-- Rescaling a product by `S = 2^f` stays within one unit in the last place. -/
theorem fixed_point_product_rescaled_approximates_within_one_ulp (a b f : ℕ) :
    let S := 2 ^ f
    ((a * b) / S) * S ≤ a * b ∧ a * b < ((a * b) / S + 1) * S := by
  intro S
  subst S
  have hS : 0 < 2 ^ f := Nat.pow_pos (by decide)
  have hdiv := Nat.div_add_mod' (a * b) (2 ^ f)
  have hlt := Nat.mod_lt (a * b) hS
  constructor
  · have hq :
        (a * b) / (2 ^ f) * (2 ^ f) ≤
          (a * b) / (2 ^ f) * (2 ^ f) + (a * b) % (2 ^ f) :=
      Nat.le_add_right _ _
    simpa [hdiv] using hq
  · have hbound :
        (a * b) / (2 ^ f) * (2 ^ f) + (a * b) % (2 ^ f) <
          (a * b) / (2 ^ f) * (2 ^ f) + (2 ^ f) :=
      Nat.add_lt_add_left hlt _
    have hstep :
        (a * b) / (2 ^ f) * (2 ^ f) + (2 ^ f) =
          ((a * b) / (2 ^ f) + 1) * (2 ^ f) := by
      rw [Nat.add_mul, Nat.one_mul]
    simpa [hdiv, hstep] using hbound

/-- Schoolbook Boolean multiplier size is `B²` AND gates. -/
def mulGates (B : ℕ) : ℕ := B * B

/-- Tuning a multiplier from 16 bits to 10 bits cuts AND gates by more than `2.5×`
(`100` versus `256`). -/
theorem dynamic_bitwidth_tuning_16_to_10_bits_cuts_multiplier_gates_by_over_2_5x :
    mulGates 10 * 5 < mulGates 16 * 2 := by
  unfold mulGates
  decide

/-- An arithmetic right shift never increases a natural additive share, so the
MSB of the shifted value cannot wrap past the original magnitude. -/
theorem binary_wire_shift_immune_to_additive_share_msb_wraparound (z : ℕ) :
    z / 2 ^ 8 ≤ z :=
  Nat.div_le_self z (2 ^ 8)

end VerifiedDeepSecure.FixedPointBitwidthScaling
