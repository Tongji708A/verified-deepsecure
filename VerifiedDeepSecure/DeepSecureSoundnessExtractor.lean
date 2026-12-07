import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace VerifiedDeepSecure.DeepSecureSoundnessExtractor

/-- Without a wire-shift truncation, each multiplication doubles the fixed-point
bitwidth, so a schoolbook multiplier's AND-gate count quadruples every layer.
At 16 bits the fourth layer is `64×` a 16-bit multiplier (`16,384` versus `256`). -/
theorem omitting_wire_shift_truncation_quadruples_multiplier_and_gates_every_layer (B : ℕ) :
    (2 * B) * (2 * B) = 4 * (B * B) ∧ (8 * 16) * (8 * 16) = 64 * (16 * 16) := by
  constructor <;> [ring; decide]

/-- A server projection of `1` and a client projection of `2` are not inverses,
so the folded dot product is twice the plaintext product (`70` versus `35`). -/
theorem mismatched_client_server_svd_basis_corrupts_dot_product :
    (5 * 1) * (2 * 7) = (70 : ℤ) ∧ 5 * 7 = 35 ∧ (70 : ℤ) ≠ 35 := by
  decide

/-- Masking to 8 bits without an overflow check wraps `300` down to `44`. -/
theorem aggressive_overflow_clipping_without_sign_guard_wraps_two_complement :
    (300 : ℕ) % 256 = 44 ∧ 44 < 300 := by
  decide

/-- ReLU on every window entry costs three extra 16-gate blocks versus one ReLU
after the max, for the same selected output. -/
theorem executing_relu_before_maxpool_wastes_3x_extra_relu_gates_for_identical_output :
    (4 * 16) - (1 * 16) = 48 ∧ 0 < 48 := by
  decide

end VerifiedDeepSecure.DeepSecureSoundnessExtractor
