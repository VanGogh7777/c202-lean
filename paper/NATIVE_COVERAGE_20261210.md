# Lean coverage of the v1 manuscript, 2026-12-10

This note accompanies the unchanged 13-page *Predicting a central spin from a noisy cubic shell*, v1, SHA-256 `2016bb19334d9acd7994a0d1aade5055ea7ab0198ef5025d0b38d8d302b08577`. Page 13 describes the finite Lean sources available for that edition. The declarations below extend machine-checked coverage for the selected results.

| Printed result | Lean declaration |
| --- | --- |
| Sections 1 and 6, limit of the actual finite heat cylinders and the unconditioned periodic Gibbs spin cylinders | `C202.selectedPhysicalLaw` |
| Page 2, Theorem 1(1), weak-channel prediction bound | `C202.weakPrediction` |
| Page 2, Theorem 1(1), convergence to chance risk and vanishing Pearson divergence of the heat-retaining joint law | `C202.weakLimits` |
| Page 2, Theorem 1(1), equality of conditional Pearson divergence over heat patterns | `C202.conditionalPatternIndependence` |
| Page 2, Theorem 1(2), and Section 7, full-shell thermal floor and a decoder on the strictly open negative-y face | `C202.strongPrediction` |
| Page 2, Theorem 1(2), attained minimum squared bias for a prescribed error and its inverse-radius scale | `C202.inverseRadiusThreshold` |
| Pages 11–12, continuous opposite-panel risk profile, empirical law and arithmetic criterion | `C202.oppositePanelProfileLaw` |

The selected parts of Theorem 1 use all ordinary radii and finite decisions for the actual shell and center. The limiting law includes the coupled thermal correction, a uniform ground character on the packet's Laurent label span, and independent detector flips. The two-interaction Hamiltonian and unconditioned periodic Gibbs limit are included with the same law. The activity and strong-channel coefficient bounds in Lean are sufficient conditions. The minimum squared detector bias is attained for all sufficiently large radii at errors strictly between the thermal floor and chance risk.

For the opposite-panel result, the same center and heat law are used with only the two physical z-panels observed. The detector bias is fixed strictly between zero and one. One continuous profile supplies the ordinary-radius approximation and the normalized Haar pushforward. The empirical laws are uniform over positive radii up to their sample size. The profile has infinite range and upper box dimension zero. The limiting probability measure is singular with respect to Lebesgue measure, with the thermal floor in its support and zero mass at that point. The strict minimum at the zero two-adic germ characterizes convergence to the floor along every divergent radius sequence by divergence of the largest power of two dividing the radius.

Theorem 1(3), Theorem 2, the separate low-bias and perpendicular-panel contrasts, and the intermediate coefficient band are outside this selection.

Copyright (c) 2026 Mark Gladden and AbPh contributors. Licensed under Apache 2.0.
