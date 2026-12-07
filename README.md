# Verified DeepSecure Yao Garbled-Circuit Deep Learning & Preprocessing Pruning in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-deepsecure/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-deepsecure/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *DeepSecure: Scalable Provably-Secure Deep Learning* by Bita Darvish Rouhani, M. Sadegh Riazi, and Farinaz Koushanfar (55th ACM/ESDA/IEEE Design Automation Conference — DAC 2018, Article 2, pp. 1–6), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **DeepSecure** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact Subspace Inner-Product Equivalence (`OrthogonalProjectionFolding.lean`)**: Proves `(w_0 p_0 + w_1 p_1) · x_proj = w_0 (p_0 x_proj) + w_1 (p_1 x_proj)` and exact low-rank factored matrix multiplication `(U · (V · x))` reducing multiplications from `M · N` down to `r · (M + N)` whenever `r · (M + N) < M · N`!
- **`O(B)` AND-Gate `ReLU` & `2 · B` `MaxPool` Complexity (`FreeXORReLUMaxPoolGates.lean`)**: Proves `ReLU(x) = if 0 ≤ x then x else 0` is non-negative, idempotent (`ReLU(ReLU(x)) = ReLU(x)`), and costs `B` AND gates (`vs B^2 AND gates for multiplication`).
- **Zero-Gate Wire-Shift Truncation in Garbled Circuits (`FixedPointBitwidthScaling.lean`)**: Proves dropping `f` least-significant wires in binary Yao circuits requires `0` garbled ciphertexts (`unlike arithmetic secret sharing where truncation requires interactive carry/wraparound checks`!).
- **Unbounded Fixed-Point Bitwidth `4×`-Per-Layer Multiplier Explosion Counterexample (`DeepSecureSoundnessExtractor.lean`)**: Machine-checks `4×` AND-gate explosion per doubling of bitwidth `(2 B)^2 = 4 B^2` when intermediate products aren't wire-shifted back to `B` bits!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| DeepSecure's DAC'18 preprocessing insight (`shrinking input & hidden dimensions BEFORE entering Yao's Garbled Circuit!`!): applying a linear projection `P ∈ R^{r × d}` (`r ≪ d`) on client features `x' = P x` and dual layer folding `W' = W P^T` when `P^T P = I` (on the principal signal subspace) preserves `W x = W' (P x)` while cutting garbled dot-product AND gates by **`d / r` (`up to 5×–10×`!)** | `rank1_factored_layer_matches_dense_bilinear_product`, `low_rank_factoring_strictly_reduces_garbled_multipliers`, `client_orthogonal_projection_folding_2d_exactness`, `input_dimension_pruning_d_to_r_cuts_first_layer_and_ot_inputs`, `concrete_mnist_784_to_98_svd_projection_8x_input_ot_saving` | [`OrthogonalProjectionFolding.lean`](VerifiedDeepSecure/OrthogonalProjectionFolding.lean) |
| Why Yao Garbled Circuits with Free-XOR crush arithmetic FHE on `ReLU(x) = max(0, x)` and `MaxPool`: in two's-complement `B`-bit binary, extracting `MSB(x)` costs `0` AND gates and `Mux(MSB, 0, x)` costs only **`B` AND gates** (`32` or `16` AND gates total vs degree-high polynomial blowup!) | `relu_exact_properties_nonneg_and_idempotent`, `maxpool_commutes_with_monotone_relu`, `maxpool_before_relu_saves_3_of_4_relu_circuits_on_2x2_window`, `boolean_relu_B_gates_linear_vs_quadratic_B_squared_multiplier`, `free_xor_addition_requires_only_B_carry_and_gates_not_B_squared` | [`FreeXORReLUMaxPoolGates.lean`](VerifiedDeepSecure/FreeXORReLUMaxPoolGates.lean) |
| DeepSecure's layer-wise bitwidth truncation (`dropping B low fractional bits via wire shifting costs literally 0 XOR and 0 AND gates in Yao Garbled Circuits — pure wire re-indexing!`!) | `wire_shift_truncation_costs_zero_garbled_and_gates`, `wire_drop_matches_exact_euclidean_floor_division_by_power_of_two`, `fixed_point_product_rescaled_approximates_within_one_ulp`, `dynamic_bitwidth_tuning_16_to_10_bits_cuts_multiplier_gates_by_over_2_5x`, `binary_wire_shift_immune_to_additive_share_msb_wraparound` | [`FixedPointBitwidthScaling.lean`](VerifiedDeepSecure/FixedPointBitwidthScaling.lean) |
| TWO critical DAC'18 counterexamples: (1) **Quadratic `O(B^2)` Yao Multiplier Blowup Without Bitwidth Truncation & Rank Pruning** (`letting fixed-point bitwidth grow `16 → 32 → 64` across layers quadruples `B^2` multiplier AND gates at every layer!`!), and (2) **Mismatched Client/Server Projection Basis (`P_server · P_client ≠ I` Corrupting Layer Inner Products)**! | `omitting_wire_shift_truncation_quadruples_multiplier_and_gates_every_layer`, `mismatched_client_server_svd_basis_corrupts_dot_product`, `aggressive_overflow_clipping_without_sign_guard_wraps_two_complement`, `executing_relu_before_maxpool_wastes_3x_extra_relu_gates_for_identical_output` | [`DeepSecureSoundnessExtractor.lean`](VerifiedDeepSecure/DeepSecureSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why Fixed-Point Truncation (`>> f`) Costs Literally `0` Gates and `0` Communication Bits in DeepSecure's Yao Circuits (Unlike Arithmetic 2PC!) ([`FixedPointBitwidthScaling.lean`](VerifiedDeepSecure/FixedPointBitwidthScaling.lean))**:
   - **Open Problem During Verification**: In additive arithmetic secret sharing mod `2^{64}` (`SecureML` / `CrypTFlow2`), local right-shifting `(x_0 >> f) + (x_1 >> f)` suffers a dangerous `± 2^{64 - f}` wraparound error whenever `x_0 + x_1 ≥ 2^{64}`!
   - **Our Solution**: DeepSecure represents activations directly as `B` individual **garbled Boolean two's-complement wires**! Arithmetic right-shift by `f` bits simply discards the bottom `f` wire labels and sign-extends the top `MSB` wire label **locally in RAM (`0` gates, `0` ciphertexts, `0` wraparound error)**!
2. **Factoring `M × N` Dense Layers Into Rank-`r` Bottlenecks `U_{M × r} · V_{r × N}` Before Garbling ([`OrthogonalProjectionFolding.lean`](VerifiedDeepSecure/OrthogonalProjectionFolding.lean))**:
   - **Open Problem During Verification**: Boolean `B × B` multipliers dominate `95%+` of DeepSecure's garbled circuit size.
   - **Our Solution**: Low-rank SVD factoring reduces multiplier count from `M · N` to `r · (M + N)` (`for 512 × 512 at r = 64: 65,536 multipliers vs 262,144 — an exact 4× gate cut`)!

## Scope

This repository mechanizes DeepSecure's low-rank `r(M + N) < M N` layer factoring, `O(B)` Free-XOR `ReLU`/`MaxPool` gate bounds, `0`-gate Boolean wire-shift truncation, and `(2 B)^2 = 4 B^2` untruncated bitwidth-explosion counterexamples.

## Axiom Audit

[`VerifiedDeepSecure/Audit/Axioms.lean`](VerifiedDeepSecure/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedDeepSecure/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_deepsecure,
  author       = {Xu, Hao},
  title        = {{Verified DeepSecure}: A {Lean~4} Formalization of Orthogonal Singular-Value Data/Network Preprocessing Projection Before Garbling, Free-XOR Friendly Fixed-Point Sign/ReLU/MaxPool Boolean Gate Complexity, Zero-Accuracy-Loss Low-Rank Layer Factoring, and Unpruned Full-Width Yao Gate-Explosion Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-deepsecure}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *DeepSecure: Scalable Provably-Secure Deep Learning* by Bita Darvish Rouhani, M. Sadegh Riazi, and Farinaz Koushanfar (55th ACM/ESDA/IEEE Design Automation Conference — DAC 2018, Article 2, pp. 1–6). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
