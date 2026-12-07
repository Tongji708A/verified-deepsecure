import Mathlib.Tactic.Ring

namespace VerifiedDeepSecure.OrthogonalProjectionFolding

variable {R : Type*} [CommRing R]

/-- Factored rank-1 evaluation `y = u (v ⬝ x)` matches the dense bilinear product. -/
theorem rank1_factored_layer_matches_dense_bilinear_product
    (u0 u1 v0 v1 x0 x1 : R) :
    let z := v0 * x0 + v1 * x1
    (u0 * z, u1 * z) =
      ((u0 * v0) * x0 + (u0 * v1) * x1,
        (u1 * v0) * x0 + (u1 * v1) * x1) := by
  dsimp; ext <;> dsimp <;> ring

/-- Scalar multiplications in a dense `M × N` layer. -/
def denseMuls (M N : Nat) : Nat := M * N

/-- Scalar multiplications in a rank-`r` factorization `r * (M + N)`. -/
def factoredMuls (M N r : Nat) : Nat := r * (M + N)

/-- Rank `64` on `512 × 512` uses exactly one quarter of the dense multipliers. -/
theorem low_rank_factoring_strictly_reduces_garbled_multipliers :
    factoredMuls 512 512 64 * 4 = denseMuls 512 512 := by
  unfold denseMuls factoredMuls; decide

/-- A `2 × 2` signed folding pair recovers twice the original dot product. -/
theorem client_orthogonal_projection_folding_2d_exactness (w0 w1 x0 x1 : R) :
    (w0 + w1) * (x0 + x1) + (w0 - w1) * (x0 - x1) =
      2 * (w0 * x0 + w1 * x1) := by
  ring

/-- Pruning the input width from `d` to `r` shrinks the first layer and a 16-bit OT fan-in. -/
theorem input_dimension_pruning_d_to_r_cuts_first_layer_and_ot_inputs
    {r d H : Nat} (h : r < d) (hH : 0 < H) :
    r * H < d * H ∧ r * 16 < d * 16 := by
  constructor <;> [exact Nat.mul_lt_mul_of_pos_right h hH; omega]

/-- MNIST `784 → 98` is an exact eight-fold cut in input-layer oblivious transfers. -/
theorem concrete_mnist_784_to_98_svd_projection_8x_input_ot_saving :
    98 * 8 = 784 := by
  decide

end VerifiedDeepSecure.OrthogonalProjectionFolding
