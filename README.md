# Non-Vacuous Weak H^1 DKSU Curved Anisotropic 3D Calderon Uniqueness in Lean 4

Standalone Lean 4 (v4.36.0) + Mathlib formalization of the Dos Santos Ferreira-Kenig-Salo-Uhlmann (2009) curved conformally transversally anisotropic (CTA) 3D Calderon uniqueness theorem directly from non-vacuous weak H^1(Q_L) anisotropic DtN data, with proved Liouville volume invariance, geodesic-flow Poincare inequality, and strictly negatively curved (K < 0) witness.

## Verified Compared Theorems (`Palomar.Challenge` / `Palomar.Solution`)

- `DKSUAnisotropicCalderon3DChallenge.cta_bdry_value_determination_3D_H1`
- `DKSUAnisotropicCalderon3DChallenge.attenuated_geodesic_flow_transport_solution_of_vanishing_xray`
- `DKSUAnisotropicCalderon3DChallenge.liouville_flow_invariance_2D`
- `DKSUAnisotropicCalderon3DChallenge.geodesic_flow_poincare_2D`
- `DKSUAnisotropicCalderon3DChallenge.nonvacuous_dksu_curved_anisotropic_calderon_3D_H1`
- `DKSUAnisotropicCalderon3DChallenge.nonvacuous_dksu_curved_witness_3D`

## Verification

Built and audited under Lean `4.36.0` and Mathlib `v4.36.0` (`342` `MathlibExt` modules, zero `sorry`, strictly standard axioms `{propext, Classical.choice, Quot.sound}`):

```bash
python3 check.py
lake build Palomar.Challenge
```

## License & Attribution

Original work Copyright 2026 Skyler Niedzielski, licensed under the Apache License, Version 2.0 (`LICENSE`).
Upstream helper modules from `facebookresearch/atlas-lean` retain their original Apache-2.0 notices (`NOTICE`, `LICENSE.atlas`).
