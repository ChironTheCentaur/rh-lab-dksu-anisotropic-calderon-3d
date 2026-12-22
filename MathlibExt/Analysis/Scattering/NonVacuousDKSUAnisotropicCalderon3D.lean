/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
public import MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
public import MathlibExt.Analysis.Scattering.UnconditionalRoughCalderon3D

/-!
# Non-Vacuous Weak `H¹(Q_L)` Curved DKSU 3D Anisotropic Calderón Uniqueness (AH58)

Upgrades the curved-manifold Dos Santos Ferreira–Kenig–Salo–Uhlmann (*Invent. Math.* 2009)
3D anisotropic Calderón theorem (`DKSUAnisotropicCalderon3D`, AH34) to a completely non-vacuous
weak Sobolev `H¹(Q_L)` Dirichlet-to-Neumann and integral-data geodesic X-ray formulation:

1. **Section 1 (All-6-Face CTA Boundary Determination from Weak `H¹` DtN):**
   `ctaFaceMat`, `hasEqualWeakH1AnisoDtN_ctaFaceMat`, `cta_bdry_value_bottom_face_3D_H1`, and
   `cta_bdry_value_determination_3D_H1`: proves that equal weak `H¹(Q_L)` conormal DtN maps
   (`HasEqualWeakH1AnisoDtN`) on curved CTA tensors `ctaAnisoMatR μ c₁, ctaAnisoMatR μ c₂`
   recover `c₁ = c₂` pointwise on ALL 6 faces, 12 edges, and 8 corners of `∂Q_L`, eliminating
   both `hbdry` and every `C²` Dirichlet solver assumption on the cube.
2. **Section 2 (Attenuated Geodesic Flow–Integral Transport Passage):**
   `attenuated_geodesic_flow_transport_solution_of_vanishing_xray`: extends `AH53` to arbitrary
   attenuation `λ ∈ ℝ`, constructing `u(p) = χ_L(xy2 p) ∫₀ᵀ e^{λ t} F(φ_t(p)) dt` directly from
   vanishing attenuated geodesic X-ray integrals `∫_{-T}^T e^{λ t} F(φ_t(p)) dt = 0` and proving
   `ContDiff ℝ 3 u`, `IsPestovAdmissible L u`, vanishing outside `(-L/2, L/2)² × ℝ`, and the
   exact global attenuated transport equation `X_μ u + λ u = -F`.
3. **Section 3 (Automatic Geodesic-Flow Poincaré Inequality via Liouville Invariance):**
   `liouville_flow_invariance_2D` and `geodesic_flow_poincare_2D`: proves Liouville flow
   invariance of `smInner R μ (h ∘ φ_t) 1` directly from `smInner_X_skew` (zero Jacobian
   computation!) and deduces the exact geodesic-flow Poincaré inequality
   `smNormSq L μ w ≤ ((√2 T)² / 2) * smNormSq L μ (vfX μ w)` automatically for both `u` and
   `vfV u`, eliminating `hpoinU` and `hpoinV`.
4. **Section 4 (Non-Vacuous Curved DKSU Uniqueness, Strictly Curved Witness & Capstone):**
   - `nonvacuous_dksu_curved_anisotropic_calderon_3D_H1`: global uniqueness `c₁ = c₂` on `Q_L`
     from `HasEqualWeakH1AnisoDtN` + `K ≤ 0` + vanishing attenuated geodesic X-ray integrals for
     `|λ| < 1 / T`, with ZERO `C²` Dirichlet solver, ZERO `hbdry`, ZERO `IsPestovAdmissible`
     transport-existence, and ZERO Poincaré assumptions.
   - `boundedHypConfFactor`: globally bounded strictly negatively curved conformal factor
     `μ_ε(x, y) = -ε / (1 + x² + y²)` (`K < 0` everywhere on `[-L/2, L/2]²` for `L < √2`,
     globally uniformly elliptic `ctaAnisoMatR μ_ε c`, strict geodesic convexity of every square,
     and uniform escape time `T = 4 L + 1`).
   - `nonvacuous_dksu_curved_witness_3D` and `nonvacuous_dksu_curved_calderon_3D_capstone`:
     explicit non-constant `C^∞` conductivity on the strictly negatively curved CTA manifold
     satisfying `HasEqualWeakH1AnisoDtN`, all geodesic flow hypotheses, and
     `corner_trace_dirichlet_solvable`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.NonVacuousDKSUAnisotropicCalderon3D

open MeasureTheory Filter Topology Real Matrix
open scoped BigOperators RealInnerProductSpace ENNReal NNReal Matrix
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.NonVacuousAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.UnconditionalRoughCalderon3D
  (boxBdry3 openBox3 faceIso faceIso_apply faceIso_symm_apply faceIso_mem_openBox3_iff
   vanishesBoxBdryR_comp_faceIso vanishesBoxBdryR_comp_faceIso_symm)

@[simp] private lemma e2_apply_00 : e2 0 0 = 1 := by simp [e2]
@[simp] private lemma e2_apply_01 : e2 0 1 = 0 := by simp [e2]
@[simp] private lemma e2_apply_10 : e2 1 0 = 0 := by simp [e2]
@[simp] private lemma e2_apply_11 : e2 1 1 = 1 := by simp [e2]

private lemma b3_eq_single (j : Fin 3) : b3 j = EuclideanSpace.single j (1 : ℝ) := by
  ext i; simp [b3, EuclideanSpace.basisFun_apply]

private lemma inner_b3_eq (j : Fin 3) (x : R3) : ⟪b3 j, x⟫ = x j := by
  rw [b3_eq_single, real_inner_comm, EuclideanSpace.inner_single_right]
  simp

private lemma tendsto_R3_of_coords {f : ℕ → R3} {x : R3}
    (h0 : Tendsto (fun n => f n 0) atTop (𝓝 (x 0)))
    (h1 : Tendsto (fun n => f n 1) atTop (𝓝 (x 1)))
    (h2 : Tendsto (fun n => f n 2) atTop (𝓝 (x 2))) :
    Tendsto f atTop (𝓝 x) := by
  have heq : f = fun n => f n 0 • b3 0 + f n 1 • b3 1 + f n 2 • b3 2 :=
    funext fun n => by ext i; fin_cases i <;> simp [b3, EuclideanSpace.basisFun_apply]
  have hx : x = x 0 • b3 0 + x 1 • b3 1 + x 2 • b3 2 := by
    ext i; fin_cases i <;> simp [b3, EuclideanSpace.basisFun_apply]
  rw [heq, hx]
  exact ((h0.smul tendsto_const_nhds).add (h1.smul tendsto_const_nhds)).add
    (h2.smul tendsto_const_nhds)

private lemma mem_boxSetND_b3_iff {L : ℝ} {x : R3} :
    x ∈ boxSetND b3 L ↔ ∀ j : Fin 3, -L / 2 < x j ∧ x j ≤ L / 2 := by
  simp only [boxSetND, Set.mem_ofPred_eq, Set.mem_Ioc, inner_b3_eq]

private lemma mem_closedBox3_iff {L : ℝ} {x : R3} :
    x ∈ closedBox3 L ↔ ∀ j : Fin 3, -L / 2 ≤ x j ∧ x j ≤ L / 2 := by
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    have hj := hy j trivial
    have hcoord : (boxCoordEquiv b3 y) j = y j := by
      rw [← inner_b3_eq, boxCoordEquiv_apply]
      have h1 := b3.repr_apply_apply (b3.repr.symm (WithLp.toLp 2 y)) j
      rw [LinearIsometryEquiv.apply_symm_apply] at h1
      simpa using h1.symm
    rw [hcoord]; exact hj
  · intro hx
    refine ⟨fun j => x j, fun j _ => hx j, ?_⟩
    rw [boxCoordEquiv_apply]
    have hrepr : WithLp.toLp 2 (fun j => x j) = b3.repr x := by
      ext j; rw [b3.repr_apply_apply, inner_b3_eq]
    rw [hrepr, LinearIsometryEquiv.symm_apply_apply]

private lemma mem_closedBox3_abs_iff {L : ℝ} {x : R3} :
    x ∈ closedBox3 L ↔ ∀ j : Fin 3, |x j| ≤ L / 2 := by
  rw [mem_closedBox3_iff]
  exact forall_congr' fun j => by rw [abs_le, neg_div]

private lemma isOpen_openBox3 (L : ℝ) : IsOpen (openBox3 L) := by
  have heq : openBox3 L = ⋂ j : Fin 3, { x : R3 | |x j| < L / 2 } := by
    ext x; simp [openBox3]
  rw [heq]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt (EuclideanSpace.proj j).continuous.abs continuous_const

private lemma openBox3_ae_eq_boxSetND {L : ℝ} :
    (openBox3 L : Set R3) =ᵐ[volume] boxSetND b3 L := by
  have hsub_in : openBox3 L ⊆ boxSetND b3 L := fun x hx => by
    rw [mem_boxSetND_b3_iff]; intro j
    have hj := abs_lt.mp (hx j); exact ⟨by linarith, hj.2.le⟩
  refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
  · rw [Set.sdiff_eq_empty.mpr hsub_in, measure_empty]
  · have hsub : boxSetND b3 L \ openBox3 L ⊆ ⋃ j : Fin 3, { x : R3 | x j = L / 2 } := by
      intro x ⟨h1, h2⟩
      rw [mem_boxSetND_b3_iff] at h1
      simp only [openBox3, Set.mem_ofPred_eq, not_forall, not_lt] at h2
      obtain ⟨j, hj⟩ := h2
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      have h1j := h1 j
      rcases abs_cases (x j) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
        (rw [ha] at hj; change x j = L / 2; linarith)
    refine measure_mono_null hsub (measure_iUnion_null fun j => ?_)
    let f : R3 →ₗ[ℝ] ℝ := (EuclideanSpace.proj j).toLinearMap
    have hpre : { x : R3 | x j = L / 2 } =
        (fun x : R3 => x + (-(L / 2)) • b3 j) ⁻¹' (LinearMap.ker f : Set R3) := by
      ext x
      change x j = L / 2 ↔ (x + (-(L / 2)) • b3 j) j = 0
      have hb : (b3 j) j = 1 := by simp [b3, EuclideanSpace.basisFun_apply]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb, mul_one]
      constructor <;> intro h <;> linarith
    have hne : (LinearMap.ker f : Submodule ℝ R3) ≠ ⊤ := by
      intro htop
      have hmem : b3 j ∈ LinearMap.ker f := by rw [htop]; trivial
      have h0 : (b3 j) j = 0 := hmem
      have h1 : (b3 j) j = 1 := by simp [b3, EuclideanSpace.basisFun_apply]
      linarith
    rw [hpre, MeasureTheory.measure_preimage_add_right]
    exact MeasureTheory.Measure.addHaar_submodule volume (LinearMap.ker f) hne

/-! ## Section 1: All-6-Face CTA Boundary Determination from Weak `H¹(Q_L)` DtN Data -/

section CTABoundaryDeterminationH1

/-- Positive diagonal weight of `ctaAnisoMatR μ c`: `e^{2μ(x₁, x₂)}` at `i = 0`, and `1`
for `i = 1, 2`. -/
noncomputable def ctaDiagWeight (μ : R2 → ℝ) (x : R3) (i : Fin 3) : ℝ :=
  match i with
  | 0 => Real.exp (2 * μ (yz2 x))
  | 1 => 1
  | 2 => 1

lemma ctaDiagWeight_pos (μ : R2 → ℝ) (x : R3) (i : Fin 3) : 0 < ctaDiagWeight μ x i := by
  fin_cases i
  · exact Real.exp_pos _
  · exact zero_lt_one
  · exact zero_lt_one

lemma ctaAnisoMatR_apply_eq (μ : R2 → ℝ) (c : R3 → ℝ) (x : R3) (i k : Fin 3) :
    ctaAnisoMatR μ c x i k = if i = k then c x * ctaDiagWeight μ x i else 0 := by
  fin_cases i <;> fin_cases k <;> simp [ctaAnisoMatR, ctaDiagWeight]

/-- Pulled-back curved CTA tensor along the orthogonal cube-face symmetry `faceIso j neg`:
remains diagonal on `ℝ³` with positive entries `c (T x) * ctaDiagWeight μ (T x) (σ i)`. -/
noncomputable def ctaFaceMat (μ : R2 → ℝ) (c : R3 → ℝ) (j : Fin 3) (neg : Bool) : AnisoMatR 3 :=
  fun x => Matrix.of fun i k =>
    if i = k then
      ctaAnisoMatR μ c (faceIso j neg x) (Equiv.swap j 2 i) (Equiv.swap j 2 i)
    else 0

lemma ctaFaceMat_apply (μ : R2 → ℝ) (c : R3 → ℝ) (j : Fin 3) (neg : Bool) (x : R3)
    (i k : Fin 3) :
    ctaFaceMat μ c j neg x i k =
      if i = k then c (faceIso j neg x) * ctaDiagWeight μ (faceIso j neg x) (Equiv.swap j 2 i)
      else 0 := by
  simp only [ctaFaceMat, Matrix.of_apply, ctaAnisoMatR_apply_eq, ↓reduceIte]

lemma contDiff_ctaFaceMat {n : WithTop ℕ∞} {μ : R2 → ℝ} {c : R3 → ℝ}
    (hμ : ContDiff ℝ n μ) (hc : ContDiff ℝ n c) (j : Fin 3) (neg : Bool) (i k : Fin 3) :
    ContDiff ℝ n (fun x => ctaFaceMat μ c j neg x i k) := by
  have hT : ContDiff ℝ n (faceIso j neg) :=
    (faceIso j neg).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.of_le le_top
  by_cases hik : i = k
  · subst hik
    have hfun : (fun x => ctaFaceMat μ c j neg x i i) =
        fun x => ctaAnisoMatR μ c (faceIso j neg x) (Equiv.swap j 2 i) (Equiv.swap j 2 i) := by
      funext x; simp [ctaFaceMat]
    rw [hfun]
    exact (contDiff_ctaAnisoMatR hμ hc _ _).comp hT
  · have hfun : (fun x => ctaFaceMat μ c j neg x i k) = fun _ => 0 := by
      funext x; simp [ctaFaceMat, hik]
    rw [hfun]; exact contDiff_const

lemma continuous_ctaFaceMat {μ : R2 → ℝ} {c : R3 → ℝ}
    (hμ : Continuous μ) (hc : Continuous c) (j : Fin 3) (neg : Bool) (i k : Fin 3) :
    Continuous (fun x => ctaFaceMat μ c j neg x i k) := by
  have h := contDiff_ctaFaceMat (n := 0) (contDiff_zero.mpr hμ) (contDiff_zero.mpr hc) j neg i k
  exact h.continuous

lemma isAnisoElliptic_ctaFaceMat {c_min C_max : ℝ} {μ : R2 → ℝ} {c : R3 → ℝ}
    (hE : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c)) (j : Fin 3) (neg : Bool) :
    IsAnisoElliptic c_min C_max (ctaFaceMat μ c j neg) := by
  intro x
  refine ⟨?_, fun v => ?_⟩
  · ext i k
    by_cases hik : i = k
    · subst hik; simp [Matrix.transpose_apply, ctaFaceMat]
    · simp [Matrix.transpose_apply, ctaFaceMat, hik, Ne.symm hik]
  · let w : Fin 3 → ℝ := fun r => v (Equiv.swap j 2 r)
    have hw_sq : ∑ r : Fin 3, w r ^ 2 = ∑ i : Fin 3, v i ^ 2 :=
      Equiv.sum_comp (Equiv.swap j 2) (fun i => v i ^ 2)
    have hdot_w : dotProduct w ((ctaAnisoMatR μ c (faceIso j neg x)).mulVec w) =
        dotProduct v ((ctaFaceMat μ c j neg x).mulVec v) := by
      have hdiag_A : dotProduct w ((ctaAnisoMatR μ c (faceIso j neg x)).mulVec w) =
          ∑ r : Fin 3, ctaAnisoMatR μ c (faceIso j neg x) r r * w r ^ 2 := by
        simp only [dotProduct, Matrix.mulVec]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hrow : ∑ s : Fin 3, ctaAnisoMatR μ c (faceIso j neg x) r s * w s =
            ctaAnisoMatR μ c (faceIso j neg x) r r * w r := by
          rw [Finset.sum_eq_single r]
          · intro s _ hsr; simp [ctaAnisoMatR_apply_eq, hsr.symm]
          · intro hr; exact (hr (Finset.mem_univ r)).elim
        rw [hrow]; ring
      have hdiag_F : dotProduct v ((ctaFaceMat μ c j neg x).mulVec v) =
          ∑ i : Fin 3, ctaAnisoMatR μ c (faceIso j neg x)
            (Equiv.swap j 2 i) (Equiv.swap j 2 i) * v i ^ 2 := by
        simp only [dotProduct, Matrix.mulVec]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hrow : ∑ k : Fin 3, ctaFaceMat μ c j neg x i k * v k =
            ctaFaceMat μ c j neg x i i * v i := by
          rw [Finset.sum_eq_single i]
          · intro k _ hki; simp [ctaFaceMat, hki.symm]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        rw [hrow]; simp [ctaFaceMat]; ring
      rw [hdiag_A, hdiag_F]
      have hre := Equiv.sum_comp (Equiv.swap j 2)
        (fun r => ctaAnisoMatR μ c (faceIso j neg x) r r * v (Equiv.swap j 2 r) ^ 2)
      rw [← hre]
      refine Finset.sum_congr rfl fun i _ => by simp
    have hbd := (hE (faceIso j neg x)).2 w
    rw [hw_sq, hdot_w] at hbd
    exact hbd

private lemma faceIso_symm_single (j : Fin 3) (neg : Bool) (r : Fin 3) :
    (faceIso j neg).symm (EuclideanSpace.single r (1 : ℝ)) =
      (if Equiv.swap j 2 r = 2 then (if neg then (-1 : ℝ) else 1) else 1) •
        EuclideanSpace.single (Equiv.swap j 2 r) (1 : ℝ) := by
  ext i
  rw [faceIso_symm_apply, PiLp.smul_apply, smul_eq_mul, ← b3_eq_single, ← b3_eq_single]
  have hiff : Equiv.swap j 2 i = r ↔ i = Equiv.swap j 2 r := by
    constructor
    · intro h; have := congrArg (Equiv.swap j 2) h; simpa using this
    · rintro rfl; simp
  simp only [b3, EuclideanSpace.basisFun_apply]
  by_cases hi : i = Equiv.swap j 2 r
  · subst hi; simp
  · have hne : Equiv.swap j 2 i ≠ r := mt hiff.mp hi
    simp [hi, hne]

/-- Exact invariance of `HasEqualWeakH1AnisoDtN` for curved CTA tensors under all 6 orthogonal
cube-face symmetries `faceIso j neg`. -/
theorem hasEqualWeakH1AnisoDtN_ctaFaceMat {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (j : Fin 3) (neg : Bool) {μ : R2 → ℝ} {c₁ c₂ : R3 → ℝ}
    (hμ : Continuous μ) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (hE₁ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₁))
    (hE₂ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₂))
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min
      (fun i k => (contDiff_ctaAnisoMatR (n := 0) (contDiff_zero.mpr hμ)
        (contDiff_zero.mpr hc₁) i k).continuous)
      (fun i k => (contDiff_ctaAnisoMatR (n := 0) (contDiff_zero.mpr hμ)
        (contDiff_zero.mpr hc₂) i k).continuous)
      hE₁ hE₂) :
    HasEqualWeakH1AnisoDtN hL hc_min
      (continuous_ctaFaceMat hμ hc₁ j neg)
      (continuous_ctaFaceMat hμ hc₂ j neg)
      (isAnisoElliptic_ctaFaceMat hE₁ j neg)
      (isAnisoElliptic_ctaFaceMat hE₂ j neg) := by
  set T : R3 ≃ₗᵢ[ℝ] R3 := faceIso j neg
  have hT_c2 : ContDiff ℝ 2 T := T.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  have hTi_c2 : ContDiff ℝ 2 T.symm :=
    T.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  have hcov : ∀ (c : R3 → ℝ) (u : R3 → ℝ) (hu : ContDiff ℝ 1 u),
      anisoWeakBilin L (ctaFaceMat μ c j neg) u u =
        anisoWeakBilin L (ctaAnisoMatR μ c) (u ∘ T.symm) (u ∘ T.symm) := by
    intro c u hu
    unfold anisoWeakBilin anisoWeakEnergy
    rw [← setIntegral_congr_set openBox3_ae_eq_boxSetND,
        ← setIntegral_congr_set openBox3_ae_eq_boxSetND]
    have hpt : ∀ x : R3,
        dotProduct (gradVec (u ∘ T.symm) (T x))
          ((ctaAnisoMatR μ c (T x)).mulVec (gradVec (u ∘ T.symm) (T x))) =
        dotProduct (gradVec u x) ((ctaFaceMat μ c j neg x).mulVec (gradVec u x)) := fun x => by
      have hfd : fderiv ℝ (u ∘ T.symm) (T x) =
          (fderiv ℝ u x).comp T.symm.toContinuousLinearMap := by
        have h1 := (hu.differentiable one_ne_zero (T.symm (T x))).hasFDerivAt.comp (T x)
          T.symm.toContinuousLinearMap.hasFDerivAt
        rw [T.symm_apply_apply] at h1
        exact h1.fderiv
      have hgrad_sq : ∀ r : Fin 3,
          gradVec (u ∘ T.symm) (T x) r ^ 2 = gradVec u x (Equiv.swap j 2 r) ^ 2 := fun r => by
        unfold gradVec
        rw [hfd, ContinuousLinearMap.comp_apply]
        change (fderiv ℝ u x (T.symm (EuclideanSpace.single r 1))) ^ 2 = _
        rw [faceIso_symm_single j neg r, map_smul, smul_eq_mul, mul_pow]
        have hs1 : (if Equiv.swap j 2 r = 2 then (if neg then (-1 : ℝ) else 1) else 1) ^ 2 = 1 := by
          split_ifs <;> cases neg <;> norm_num
        rw [hs1, one_mul]
      have hlhs : dotProduct (gradVec (u ∘ T.symm) (T x))
            ((ctaAnisoMatR μ c (T x)).mulVec (gradVec (u ∘ T.symm) (T x))) =
          ∑ r : Fin 3, ctaAnisoMatR μ c (T x) r r * gradVec (u ∘ T.symm) (T x) r ^ 2 := by
        simp only [dotProduct, Matrix.mulVec]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hrow : ∑ s : Fin 3, ctaAnisoMatR μ c (T x) r s * gradVec (u ∘ T.symm) (T x) s =
            ctaAnisoMatR μ c (T x) r r * gradVec (u ∘ T.symm) (T x) r := by
          rw [Finset.sum_eq_single r]
          · intro s _ hsr; simp [ctaAnisoMatR_apply_eq, hsr.symm]
          · intro hr; exact (hr (Finset.mem_univ r)).elim
        rw [hrow]; ring
      have hrhs : dotProduct (gradVec u x) ((ctaFaceMat μ c j neg x).mulVec (gradVec u x)) =
          ∑ i : Fin 3, ctaAnisoMatR μ c (T x) (Equiv.swap j 2 i) (Equiv.swap j 2 i) *
            gradVec u x i ^ 2 := by
        simp only [dotProduct, Matrix.mulVec]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hrow : ∑ k : Fin 3, ctaFaceMat μ c j neg x i k * gradVec u x k =
            ctaFaceMat μ c j neg x i i * gradVec u x i := by
          rw [Finset.sum_eq_single i]
          · intro k _ hki; simp [ctaFaceMat, hki.symm]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        rw [hrow]; simp [ctaFaceMat, T]; ring
      rw [hlhs, hrhs]
      simp_rw [hgrad_sq]
      have hre := Equiv.sum_comp (Equiv.swap j 2)
        (fun r => ctaAnisoMatR μ c (T x) r r * gradVec u x (Equiv.swap j 2 r) ^ 2)
      rw [← hre]
      refine Finset.sum_congr rfl fun i _ => by simp
    have hmp : MeasurePreserving T volume volume := T.measurePreserving
    have hpre : T ⁻¹' openBox3 L = openBox3 L := by
      ext x; exact faceIso_mem_openBox3_iff j neg x
    have hemb : MeasurableEmbedding T := T.toHomeomorph.measurableEmbedding
    have hchg := hmp.setIntegral_preimage_emb hemb
      (fun y => dotProduct (gradVec (u ∘ T.symm) y)
        ((ctaAnisoMatR μ c y).mulVec (gradVec (u ∘ T.symm) y)))
      (openBox3 L)
    rw [hpre] at hchg
    rw [← hchg]
    exact setIntegral_congr_fun (isOpen_openBox3 L).measurableSet fun x _ => (hpt x).symm
  have hquad : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      weakAnisoDtNPairing hL hc_min (continuous_ctaFaceMat hμ hc₁ j neg)
        (isAnisoElliptic_ctaFaceMat hE₁ j neg)
        (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL g (hg.of_le (by norm_num))) =
      weakAnisoDtNPairing hL hc_min (continuous_ctaFaceMat hμ hc₂ j neg)
        (isAnisoElliptic_ctaFaceMat hE₂ j neg)
        (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL g (hg.of_le (by norm_num))) := by
    intro g hg
    have hquad_rel : ∀ (c : R3 → ℝ) (hc : Continuous c)
        (hE : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c)),
        weakAnisoDtNPairing hL hc_min (continuous_ctaFaceMat hμ hc j neg)
          (isAnisoElliptic_ctaFaceMat hE j neg)
          (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL g (hg.of_le (by norm_num))) =
        weakAnisoDtNPairing hL hc_min
          (fun i k => (contDiff_ctaAnisoMatR (n := 0) (contDiff_zero.mpr hμ)
            (contDiff_zero.mpr hc) i k).continuous) hE
          (embH1 L hL (g ∘ T.symm) ((hg.comp hTi_c2).of_le (by norm_num)))
          (embH1 L hL (g ∘ T.symm) ((hg.comp hTi_c2).of_le (by norm_num))) := by
      intro c hc hE
      rw [weakAnisoDtNQuad_eq_sInf_smooth hL hc_min _ _ hg,
          weakAnisoDtNQuad_eq_sInf_smooth hL hc_min _ _ (hg.comp hTi_c2)]
      congr 1; ext E; constructor
      · rintro ⟨e, he, hbe, rfl⟩
        refine ⟨e ∘ T.symm, he.comp hTi_c2,
          vanishesBoxBdryR_comp_faceIso_symm hL j neg hbe he.continuous, ?_⟩
        rw [hcov c (g + e) ((hg.add he).of_le (by norm_num))]; rfl
      · rintro ⟨e, he, hbe, rfl⟩
        refine ⟨e ∘ T, he.comp hT_c2,
          vanishesBoxBdryR_comp_faceIso hL j neg hbe he.continuous, ?_⟩
        rw [hcov c (g + e ∘ T) ((hg.add (he.comp hT_c2)).of_le (by norm_num))]
        have hcomp : (g + e ∘ T) ∘ T.symm = g ∘ T.symm + e := by
          ext y; simp [T.apply_symm_apply]
        rw [hcomp]
    rw [hquad_rel c₁ hc₁ hE₁, hquad_rel c₂ hc₂ hE₂]
    exact hdtn (g ∘ T.symm) (g ∘ T.symm) (hg.comp hTi_c2) (hg.comp hTi_c2)
  intro g h hg hh
  have hp1 := weakAnisoDtNPairing_polarize hL hc_min (continuous_ctaFaceMat hμ hc₁ j neg)
    (isAnisoElliptic_ctaFaceMat hE₁ j neg)
    (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))
  have hp2 := weakAnisoDtNPairing_polarize hL hc_min (continuous_ctaFaceMat hμ hc₂ j neg)
    (isAnisoElliptic_ctaFaceMat hE₂ j neg)
    (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))
  rw [← embH1_add hL (hg.of_le (by norm_num)) (hh.of_le (by norm_num)),
      ← embH1_sub hL (hg.of_le (by norm_num)) (hh.of_le (by norm_num))] at hp1 hp2
  have hadd := hquad (g + h) (hg.add hh)
  have hsub_q := hquad (g - h) (hg.sub hh)
  linarith

/-- **Bottom-Face CTA Boundary Value Determination from `HasEqualWeakH1AnisoDtN`:**
For any `C¹` conformal exponent `μ`, positive `C¹` conformal factors `c₁, c₂`, and any cube-face
symmetry `(j, neg)`, equal weak `H¹(Q_L)` conormal DtN maps on `ctaFaceMat μ c_k j neg` recover
`c₁ (faceIso j neg (pt3 x₀ (-L/2))) = c₂ (faceIso j neg (pt3 x₀ (-L/2)))` for every interior
point `x₀ ∈ (-L/2, L/2)²` via `rough_holder_aniso_bdry_energy_asymp_3D_H1`! -/
theorem cta_bdry_value_face_interior_3D_H1 {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (j : Fin 3) (neg : Bool) {μ : R2 → ℝ} {c₁ c₂ : R3 → ℝ}
    (hμ : ContDiff ℝ 1 μ) (hc₁ : ContDiff ℝ 1 c₁) (hc₂ : ContDiff ℝ 1 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hE₁ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₁))
    (hE₂ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₂))
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min
      (fun i k => (contDiff_ctaAnisoMatR (n := 0) (contDiff_zero.mpr hμ.continuous)
        (contDiff_zero.mpr hc₁.continuous) i k).continuous)
      (fun i k => (contDiff_ctaAnisoMatR (n := 0) (contDiff_zero.mpr hμ.continuous)
        (contDiff_zero.mpr hc₂.continuous) i k).continuous)
      hE₁ hE₂)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2) :
    c₁ (faceIso j neg (pt3 x₀ (-L / 2))) = c₂ (faceIso j neg (pt3 x₀ (-L / 2))) := by
  set p₀ : R3 := pt3 x₀ (-L / 2)
  set A₁ : AnisoMatR 3 := ctaFaceMat μ c₁ j neg
  set A₂ : AnisoMatR 3 := ctaFaceMat μ c₂ j neg
  have hA₁_c : ∀ i k : Fin 3, Continuous (fun x => A₁ x i k) :=
    continuous_ctaFaceMat hμ.continuous hc₁.continuous j neg
  have hA₂_c : ∀ i k : Fin 3, Continuous (fun x => A₂ x i k) :=
    continuous_ctaFaceMat hμ.continuous hc₂.continuous j neg
  have hEA₁ : IsAnisoElliptic c_min C_max A₁ := isAnisoElliptic_ctaFaceMat hE₁ j neg
  have hEA₂ : IsAnisoElliptic c_min C_max A₂ := isAnisoElliptic_ctaFaceMat hE₂ j neg
  have hdtnF : HasEqualWeakH1AnisoDtN hL hc_min hA₁_c hA₂_c hEA₁ hEA₂ :=
    hasEqualWeakH1AnisoDtN_ctaFaceMat hL hc_min j neg hμ.continuous hc₁.continuous hc₂.continuous
      hE₁ hE₂ hdtn
  have hp₀_cl : p₀ ∈ closedBox3 L := by
    rw [mem_closedBox3_abs_iff]; intro m; fin_cases m
    · simpa [p₀] using hx0.le
    · simpa [p₀] using hx1.le
    · change |(pt3 x₀ (-L / 2)) 2| ≤ L / 2
      rw [pt3_apply_2, neg_div, abs_neg, abs_of_pos (half_pos hL)]
  have hconv : Convex ℝ (closedBox3 L) := by
    intro x hx y hy a b ha hb hab
    rw [mem_closedBox3_iff] at hx hy ⊢; intro m
    have hxm := hx m; have hym := hy m
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    constructor <;> nlinarith
  have hlip_mat : ∀ {c : R3 → ℝ}, ContDiff ℝ 1 c →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ boxSetND b3 L, ∀ i k : Fin 3,
        |ctaFaceMat μ c j neg x i k - ctaFaceMat μ c j neg p₀ i k| ≤
          M * ‖x - p₀‖ ^ (1 : ℝ) := fun {c} hc => by
    have hcd : ∀ i k : Fin 3, ContDiff ℝ 1 (fun x => ctaFaceMat μ c j neg x i k) :=
      contDiff_ctaFaceMat hμ hc j neg
    have hex : ∀ i k : Fin 3, ∃ B : ℝ, ∀ z ∈ closedBox3 L,
        ‖fderiv ℝ (fun x => ctaFaceMat μ c j neg x i k) z‖ ≤ max B 0 := fun i k => by
      obtain ⟨B, hB⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn
        ((hcd i k).continuous_fderiv one_ne_zero).norm.continuousOn
      refine ⟨B, fun z hz => ?_⟩
      have h := hB z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
      exact h.trans (le_max_left _ _)
    choose B hB using hex
    set M : ℝ := ∑ i : Fin 3, ∑ k : Fin 3, max (B i k) 0
    have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
    refine ⟨M, hM, fun x hx i k => ?_⟩
    rw [Real.rpow_one]
    have hbd_ik : ∀ z ∈ closedBox3 L,
        ‖fderiv ℝ (fun x => ctaFaceMat μ c j neg x i k) z‖ ≤ M := fun z hz => by
      refine (hB i k z hz).trans ?_
      have h1 : max (B i k) 0 ≤ ∑ r : Fin 3, max (B i r) 0 :=
        Finset.single_le_sum (fun r _ => le_max_right _ _) (Finset.mem_univ k)
      have h2 : ∑ r : Fin 3, max (B i r) 0 ≤ M :=
        Finset.single_le_sum (fun m _ => Finset.sum_nonneg fun _ _ => le_max_right _ _)
          (Finset.mem_univ i)
      exact h1.trans h2
    have hmvt := hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hcd i k).differentiable one_ne_zero z) hbd_ik hp₀_cl
      (boxSetND_subset_closedBox3 L hx)
    simpa [Real.norm_eq_abs] using hmvt
  obtain ⟨L₁, hL₁, hhol₁⟩ := hlip_mat hc₁
  obtain ⟨L₂, hL₂, hhol₂⟩ := hlip_mat hc₂
  set L_A : ℝ := max L₁ L₂
  have hLA : 0 ≤ L_A := hL₁.trans (le_max_left _ _)
  have hhol₁' : ∀ x ∈ boxSetND b3 L, ∀ i k : Fin 3,
      |A₁ x i k - A₁ p₀ i k| ≤ L_A * ‖x - p₀‖ ^ (1 : ℝ) := fun x hx i k =>
    (hhol₁ x hx i k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hhol₂' : ∀ x ∈ boxSetND b3 L, ∀ i k : Fin 3,
      |A₂ x i k - A₂ p₀ i k| ≤ L_A * ‖x - p₀‖ ^ (1 : ℝ) := fun x hx i k =>
    (hhol₂ x hx i k).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  set w₀ : ℝ := ctaDiagWeight μ (faceIso j neg p₀) (Equiv.swap j 2 0)
  set w₂ : ℝ := ctaDiagWeight μ (faceIso j neg p₀) (Equiv.swap j 2 2)
  have hw₀ : 0 < w₀ := ctaDiagWeight_pos μ _ _
  have hw₂ : 0 < w₂ := ctaDiagWeight_pos μ _ _
  set ρ : ℝ := Real.sqrt (w₀ / w₂)
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (div_pos hw₀ hw₂)
  set ξ : R2 := WithLp.toLp 2 ![1, 0]
  have hξ0 : ξ 0 = 1 := rfl
  have hξ1 : ξ 1 = 0 := rfl
  set r₀ : ℝ := L / 2
  have hr₀ : 0 < r₀ := half_pos hL
  have hr₀L : r₀ < L := by dsimp only [r₀]; linarith
  set s_max : ℝ := min 1 (min (L / 2 - |x₀ 0|) (L / 2 - |x₀ 1|) / 2)
  have hs_max : 0 < s_max :=
    lt_min zero_lt_one (by have := lt_min (sub_pos.mpr hx0) (sub_pos.mpr hx1); positivity)
  have heik : ∀ (c : R3 → ℝ),
      ctaFaceMat μ c j neg p₀ 2 2 * ρ ^ 2 =
        ctaFaceMat μ c j neg p₀ 0 0 * ξ 0 ^ 2 +
        2 * ctaFaceMat μ c j neg p₀ 0 1 * ξ 0 * ξ 1 +
        ctaFaceMat μ c j neg p₀ 1 1 * ξ 1 ^ 2 := fun c => by
    simp only [ctaFaceMat_apply, ↓reduceIte, hξ0, hξ1]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    simp only [h01, ↓reduceIte]
    have hρ2 : ρ ^ 2 = w₀ / w₂ := Real.sq_sqrt (div_nonneg hw₀.le hw₂.le)
    rw [hρ2]
    change c (faceIso j neg p₀) * w₂ * (w₀ / w₂) =
      c (faceIso j neg p₀) * w₀ * 1 ^ 2 + 2 * 0 * 1 * 0 + _ * 0 ^ 2
    field_simp [hw₂.ne']; ring
  have hsqrt_val : ∀ (c : R3 → ℝ), (∀ x, 0 < c x) →
      Real.sqrt (ctaFaceMat μ c j neg p₀ 2 2 *
        (ctaFaceMat μ c j neg p₀ 0 0 * ξ 0 ^ 2 +
          2 * ctaFaceMat μ c j neg p₀ 0 1 * ξ 0 * ξ 1 +
          ctaFaceMat μ c j neg p₀ 1 1 * ξ 1 ^ 2)) =
      c (faceIso j neg p₀) * Real.sqrt (w₂ * w₀) := fun c hcpos => by
    simp only [ctaFaceMat_apply, ↓reduceIte, hξ0, hξ1]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    simp only [h01, ↓reduceIte]
    have hrew : c (faceIso j neg p₀) * w₂ *
          (c (faceIso j neg p₀) * w₀ * 1 ^ 2 + 2 * 0 * 1 * 0 +
            c (faceIso j neg p₀) * ctaDiagWeight μ (faceIso j neg p₀) (Equiv.swap j 2 1) * 0 ^ 2) =
        c (faceIso j neg p₀) ^ 2 * (w₂ * w₀) := by ring
    change Real.sqrt (c (faceIso j neg p₀) * w₂ *
      (c (faceIso j neg p₀) * w₀ * 1 ^ 2 + 2 * 0 * 1 * 0 +
        c (faceIso j neg p₀) * ctaDiagWeight μ (faceIso j neg p₀) (Equiv.swap j 2 1) * 0 ^ 2)) = _
    rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hcpos _).le]
  set W : ℝ := roughTanMass * Real.sqrt (w₂ * w₀)
  have hW_pos : 0 < W := mul_pos roughTanMass_pos (Real.sqrt_pos.mpr (mul_pos hw₂ hw₀))
  set K_err : ℝ := 4 * |roughBdryAsympC L r₀ c_min C_max L_A ρ ‖ξ‖| + 1
  have hK_pos : 0 < K_err := by positivity
  have hC_asymp : ∀ s : ℝ, 0 < s → s ≤ s_max →
      W * |c₁ (faceIso j neg p₀) - c₂ (faceIso j neg p₀)| ≤ K_err * s := fun s hs hss => by
    have hs1 : s ≤ 1 := hss.trans (min_le_left _ _)
    have hsm : s ≤ min (L / 2 - |x₀ 0|) (L / 2 - |x₀ 1|) / 2 := hss.trans (min_le_right _ _)
    have hx0s : |x₀ 0| + s < L / 2 := by
      have : s ≤ (L / 2 - |x₀ 0|) / 2 := hsm.trans (div_le_div_of_nonneg_right (min_le_left _ _)
        zero_le_two)
      linarith
    have hx1s : |x₀ 1| + s < L / 2 := by
      have : s ≤ (L / 2 - |x₀ 1|) / 2 := hsm.trans (div_le_div_of_nonneg_right (min_le_right _ _)
        zero_le_two)
      linarith
    have hBNG1 : A₁ p₀ 0 2 = 0 ∧ A₁ p₀ 1 2 = 0 :=
      ⟨by simp [A₁, ctaFaceMat], by simp [A₁, ctaFaceMat]⟩
    have hBNG2 : A₂ p₀ 0 2 = 0 ∧ A₂ p₀ 1 2 = 0 :=
      ⟨by simp [A₂, ctaFaceMat], by simp [A₂, ctaFaceMat]⟩
    have ha1 := rough_holder_aniso_bdry_energy_asymp_3D_H1 (ξ := ξ) hL hr₀ hr₀L hs hs1 zero_lt_one
      le_rfl hc_min hLA hA₁_c hEA₁ hx0s hx1s hBNG1 hhol₁' hρ (heik c₁)
    have ha2 := rough_holder_aniso_bdry_energy_asymp_3D_H1 (ξ := ξ) hL hr₀ hr₀L hs hs1 zero_lt_one
      le_rfl hc_min hLA hA₂_c hEA₂ hx0s hx1s hBNG2 hhol₂' hρ (heik c₂)
    dsimp only at ha1 ha2
    have hgc_eq := hdtnF (roughWkbCosBdry L r₀ x₀ ξ s) (roughWkbCosBdry L r₀ x₀ ξ s)
      (contDiff_roughWkbCosBdry L r₀ x₀ ξ s) (contDiff_roughWkbCosBdry L r₀ x₀ ξ s)
    have hgs_eq := hdtnF (roughWkbSinBdry L r₀ x₀ ξ s) (roughWkbSinBdry L r₀ x₀ ξ s)
      (contDiff_roughWkbSinBdry L r₀ x₀ ξ s) (contDiff_roughWkbSinBdry L r₀ x₀ ξ s)
    rw [hsqrt_val c₁ hc₁pos, Real.rpow_one] at ha1
    rw [hsqrt_val c₂ hc₂pos, Real.rpow_one, ← hgc_eq, ← hgs_eq] at ha2
    have hdiff : W * |c₁ (faceIso j neg p₀) - c₂ (faceIso j neg p₀)| =
        |roughTanMass * (c₁ (faceIso j neg p₀) * Real.sqrt (w₂ * w₀)) -
          roughTanMass * (c₂ (faceIso j neg p₀) * Real.sqrt (w₂ * w₀))| := by
      have halg : roughTanMass * (c₁ (faceIso j neg p₀) * Real.sqrt (w₂ * w₀)) -
            roughTanMass * (c₂ (faceIso j neg p₀) * Real.sqrt (w₂ * w₀)) =
          W * (c₁ (faceIso j neg p₀) - c₂ (faceIso j neg p₀)) := by dsimp only [W]; ring
      rw [halg, abs_mul, abs_of_pos hW_pos]
    rw [hdiff]
    have htri : |roughTanMass * (c₁ (faceIso j neg p₀) * Real.sqrt (w₂ * w₀)) -
          roughTanMass * (c₂ (faceIso j neg p₀) * Real.sqrt (w₂ * w₀))| ≤
        2 * roughBdryAsympC L r₀ c_min C_max L_A ρ ‖ξ‖ * (s + s) := by
      set E_dtn := weakAnisoDtNPairing hL hc_min hA₁_c hEA₁
          (embH1 L hL (roughWkbCosBdry L r₀ x₀ ξ s)
            ((contDiff_roughWkbCosBdry L r₀ x₀ ξ s).of_le (by norm_num)))
          (embH1 L hL (roughWkbCosBdry L r₀ x₀ ξ s)
            ((contDiff_roughWkbCosBdry L r₀ x₀ ξ s).of_le (by norm_num))) +
        weakAnisoDtNPairing hL hc_min hA₁_c hEA₁
          (embH1 L hL (roughWkbSinBdry L r₀ x₀ ξ s)
            ((contDiff_roughWkbSinBdry L r₀ x₀ ξ s).of_le (by norm_num)))
          (embH1 L hL (roughWkbSinBdry L r₀ x₀ ξ s)
            ((contDiff_roughWkbSinBdry L r₀ x₀ ξ s).of_le (by norm_num)))
      have halg : roughTanMass * (c₁ (faceIso j neg p₀) * Real.sqrt (w₂ * w₀)) -
            roughTanMass * (c₂ (faceIso j neg p₀) * Real.sqrt (w₂ * w₀)) =
          (E_dtn - roughTanMass * (c₂ (faceIso j neg p₀) * Real.sqrt (w₂ * w₀))) -
          (E_dtn - roughTanMass * (c₁ (faceIso j neg p₀) * Real.sqrt (w₂ * w₀))) := by ring
      rw [halg]
      exact (abs_sub _ _).trans (by linarith [ha1, ha2])
    have hle_abs := le_abs_self (roughBdryAsympC L r₀ c_min C_max L_A ρ ‖ξ‖)
    nlinarith [htri, hle_abs, hs]
  by_contra hne
  have hpos : 0 < W * |c₁ (faceIso j neg p₀) - c₂ (faceIso j neg p₀)| :=
    mul_pos hW_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  set s : ℝ := min s_max (W * |c₁ (faceIso j neg p₀) - c₂ (faceIso j neg p₀)| / (2 * K_err))
  have hs : 0 < s := lt_min hs_max (by positivity)
  have hle := hC_asymp s hs (min_le_left _ _)
  have hs_le : s ≤ W * |c₁ (faceIso j neg p₀) - c₂ (faceIso j neg p₀)| / (2 * K_err) :=
    min_le_right _ _
  have hKmul : K_err * s ≤ W * |c₁ (faceIso j neg p₀) - c₂ (faceIso j neg p₀)| / 2 := by
    calc K_err * s ≤ K_err * (W * |c₁ (faceIso j neg p₀) - c₂ (faceIso j neg p₀)| / (2 * K_err)) :=
          mul_le_mul_of_nonneg_left hs_le hK_pos.le
      _ = W * |c₁ (faceIso j neg p₀) - c₂ (faceIso j neg p₀)| / 2 := by field_simp [hK_pos.ne']
  linarith

/-- **Full All-6-Face CTA Boundary Value Determination from `HasEqualWeakH1AnisoDtN`:**
For any `C¹` conformal exponent `μ` and positive `C¹` conformal factors `c₁, c₂` whose curved CTA
tensors `ctaAnisoMatR μ c₁, ctaAnisoMatR μ c₂` are uniformly elliptic and share the same weak
`H¹(Q_L)` conormal DtN map, `c₁ = c₂` pointwise on ALL of `∂Q_L` (all 6 faces, 12 edges, and 8
corners), including the `hbdry` face-point hypothesis of
`dksu_curved_anisotropic_calderon_3D_uniqueness`. -/
theorem cta_bdry_value_determination_3D_H1 {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {μ : R2 → ℝ} {c₁ c₂ : R3 → ℝ}
    (hμ : ContDiff ℝ 1 μ) (hc₁ : ContDiff ℝ 1 c₁) (hc₂ : ContDiff ℝ 1 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hE₁ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₁))
    (hE₂ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₂))
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min
      (fun i k => (contDiff_ctaAnisoMatR (n := 0) (contDiff_zero.mpr hμ.continuous)
        (contDiff_zero.mpr hc₁.continuous) i k).continuous)
      (fun i k => (contDiff_ctaAnisoMatR (n := 0) (contDiff_zero.mpr hμ.continuous)
        (contDiff_zero.mpr hc₂.continuous) i k).continuous)
      hE₁ hE₂) :
    (∀ p ∈ boxBdry3 L, c₁ p = c₂ p) ∧
    (∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      c₁ (boxPoint b3 j (L / 2) y) = c₂ (boxPoint b3 j (L / 2) y) ∧
      c₁ (boxPoint b3 j (-L / 2) y) = c₂ (boxPoint b3 j (-L / 2) y)) := by
  have hall : ∀ p ∈ boxBdry3 L, c₁ p = c₂ p := by
    intro p ⟨hp_cl, j, hj⟩
    have hp_abs := mem_closedBox3_abs_iff.mp hp_cl
    have hσ : p j = L / 2 ∨ p j = -L / 2 := by
      rcases abs_cases (p j) with ⟨h, _⟩ | ⟨h, _⟩ <;> [left; right] <;> linarith
    let neg : Bool := decide (p j = L / 2)
    have hp_face : p j = (if neg then (1 : ℝ) else -1) * (L / 2) := by
      rcases hσ with h | h
      · simp [neg, h]
      · have hne : p j ≠ L / 2 := by linarith
        have hneg : neg = false := by simp [neg, hne]
        rw [hneg, h]; simp; ring
    set q : R3 := (faceIso j neg).symm p
    have hq2 : q 2 = -L / 2 := by
      dsimp only [q]; rw [faceIso_symm_apply]
      simp only [↓reduceIte, Equiv.swap_apply_right, hp_face]
      cases neg <;> simp <;> ring
    have hq_abs : ∀ m : Fin 3, |q m| ≤ L / 2 := fun m => by
      dsimp only [q]; rw [faceIso_symm_apply, abs_mul]
      have h1 : |if m = 2 then (if neg then (-1 : ℝ) else 1) else 1| = 1 := by
        split_ifs <;> cases neg <;> norm_num
      rw [h1, one_mul]; exact hp_abs _
    let xₙ : ℕ → R2 := fun n =>
      WithLp.toLp 2 ![(1 - 1 / ((n : ℝ) + 2)) * q 0, (1 - 1 / ((n : ℝ) + 2)) * q 1]
    have hxₙ_in : ∀ n : ℕ, |xₙ n 0| < L / 2 ∧ |xₙ n 1| < L / 2 := fun n => by
      have hf0 : 0 < 1 - 1 / ((n : ℝ) + 2) := by
        have h1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        linarith
      have hf1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
        have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      constructor
      · change |(1 - 1 / ((n : ℝ) + 2)) * q 0| < L / 2
        rw [abs_mul, abs_of_pos hf0]
        nlinarith [hq_abs 0, abs_nonneg (q 0)]
      · change |(1 - 1 / ((n : ℝ) + 2)) * q 1| < L / 2
        rw [abs_mul, abs_of_pos hf0]
        nlinarith [hq_abs 1, abs_nonneg (q 1)]
    have heq_n : ∀ n : ℕ,
        c₁ (faceIso j neg (pt3 (xₙ n) (-L / 2))) = c₂ (faceIso j neg (pt3 (xₙ n) (-L / 2))) :=
      fun n => cta_bdry_value_face_interior_3D_H1 hL hc_min j neg hμ hc₁ hc₂ hc₁pos hc₂pos
        hE₁ hE₂ hdtn (hxₙ_in n).1 (hxₙ_in n).2
    have hcoeff : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    have hpt_tend : Tendsto (fun n : ℕ => pt3 (xₙ n) (-L / 2)) atTop (𝓝 q) := by
      refine tendsto_R3_of_coords ?_ ?_ ?_
      · have h0 : (fun n : ℕ => (pt3 (xₙ n) (-L / 2)) 0) =
            fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * q 0 :=
          funext fun n => by rw [pt3_apply_0]; rfl
        rw [h0]; simpa using hcoeff.mul tendsto_const_nhds
      · have h1 : (fun n : ℕ => (pt3 (xₙ n) (-L / 2)) 1) =
            fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * q 1 :=
          funext fun n => by rw [pt3_apply_1]; rfl
        rw [h1]; simpa using hcoeff.mul tendsto_const_nhds
      · have h2 : (fun n : ℕ => (pt3 (xₙ n) (-L / 2)) 2) = fun _ => -L / 2 :=
          funext fun _ => pt3_apply_2 _ _
        rw [h2, hq2]; exact tendsto_const_nhds
    have hT_tend : Tendsto (fun n : ℕ => faceIso j neg (pt3 (xₙ n) (-L / 2))) atTop (𝓝 p) := by
      have h := (faceIso j neg).continuous.continuousAt.tendsto.comp hpt_tend
      simpa [Function.comp_def, q] using h
    have h1 : Tendsto (fun n : ℕ => c₁ (faceIso j neg (pt3 (xₙ n) (-L / 2)))) atTop (𝓝 (c₁ p)) :=
      hc₁.continuous.continuousAt.tendsto.comp hT_tend
    have h2 : Tendsto (fun n : ℕ => c₂ (faceIso j neg (pt3 (xₙ n) (-L / 2)))) atTop (𝓝 (c₂ p)) :=
      hc₂.continuous.continuousAt.tendsto.comp hT_tend
    have h1' : Tendsto (fun n : ℕ => c₂ (faceIso j neg (pt3 (xₙ n) (-L / 2)))) atTop (𝓝 (c₁ p)) :=
      h1.congr heq_n
    exact tendsto_nhds_unique h1' h2
  refine ⟨hall, fun j y hy => ?_⟩
  have hmem : ∀ σ : ℝ, |σ| = L / 2 → boxPoint b3 j σ y ∈ boxBdry3 L := fun σ hσ => by
    refine ⟨mem_closedBox3_abs_iff.mpr fun m => ?_, j, ?_⟩
    · rw [← inner_b3_eq]
      by_cases hm : m = j
      · subst hm; rw [boxPoint_inner_same, hσ]
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hm
        rw [boxPoint_inner_succAbove, abs_le]
        exact ⟨by linarith [(hy r trivial).1], (hy r trivial).2⟩
    · rw [← inner_b3_eq, boxPoint_inner_same, hσ]
  exact ⟨hall _ (hmem (L / 2) (abs_of_pos (half_pos hL))),
    hall _ (hmem (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (half_pos hL)]))⟩

end CTABoundaryDeterminationH1

/-! ## Section 2: Attenuated Geodesic Flow–Integral Transport Passage (`X_μ u + λ u = -F`) -/

section AttenuatedGeodesicFlowPassage

/-- **Attenuated Geodesic Flow–Integral Transport Passage Theorem:**
For any `λ ∈ ℝ`, if `F : R3 → ℝ` is `C³`, `2π`-periodic in `θ`, supported in `(-L/2, L/2)² × ℝ`,
and has vanishing attenuated geodesic X-ray integrals
`∫_{-T}^T e^{λ t} F(φ_t(p)) dt = 0` for all geodesics through `[-L, L]²`, then the explicit
flow-integral function `u(p) := χ_L(xy2 p) ∫₀ᵀ e^{λ t} F(φ_t(p)) dt` satisfies:
1. `ContDiff ℝ 3 u`,
2. `IsPestovAdmissible L u` (and `u` vanishes everywhere outside `(-L/2, L/2)² × ℝ`),
3. `∀ p : R3, vfX μ u p + lam * u p = -F p` globally on `ℝ³`! -/
theorem attenuated_geodesic_flow_transport_solution_of_vanishing_xray
    {L T : ℝ} (hL : 0 < L) (lam : ℝ) {μ : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW_c3 : IsBoundedContDiff 3 (geodesicVecField μ))
    (hconv : IsGeodesicallyConvexSquare (L / 2) hM hK)
    (hesc : HasUniformEscapeTime L T hM hK)
    {F : R3 → ℝ} (hF : ContDiff ℝ 3 F)
    (hF_per : ∀ p : R3, F (p + mk3 0 0 (2 * Real.pi)) = F p)
    (hF_supp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → F p = 0)
    (hxray : ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
      ∫ t in (-T)..T, Real.exp (lam * t) * F (geodesicFlow2D hM hK t p) = 0) :
    ∃ u : R3 → ℝ, ContDiff ℝ 3 u ∧ IsPestovAdmissible L u ∧
      (∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → u p = 0) ∧
      (∀ p : R3, vfX μ u p + lam * u p = -F p) := by
  have hflow_c3 : ContDiff ℝ 3 (fun q : R3 × ℝ => geodesicFlow2D hM hK q.2 q.1) :=
    odeGlobalFlow_contDiff 3 (by norm_num) hW_c3 hM hK
  let u₀ : R3 → ℝ := fun p =>
    ∫ t in (0 : ℝ)..T, Real.exp (lam * t) * F (geodesicFlow2D hM hK t p)
  let u : R3 → ℝ := fun p => boxCutoff2D hL (xy2 p) * u₀ p
  -- 1. Global C³ regularity via ContDiff.parametric_intervalIntegral
  have hint_c3 : ContDiff ℝ 3 (fun q : R3 × ℝ =>
      Real.exp (lam * q.2) * F (geodesicFlow2D hM hK q.2 q.1)) :=
    ((contDiff_const.mul contDiff_snd).exp).mul (hF.comp hflow_c3)
  have hu₀_c3 : ContDiff ℝ 3 u₀ := hint_c3.parametric_intervalIntegral
  have hu_c3 : ContDiff ℝ 3 u :=
    (((contDiff_boxCutoff2D hL).of_le (by simp)).comp (contDiff_xy2.of_le le_top)).mul hu₀_c3
  -- 2. Exact 2π-periodicity in θ
  have hu₀_per : ∀ p : R3, u₀ (p + mk3 0 0 (2 * Real.pi)) = u₀ p := fun p => by
    dsimp only [u₀]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hshift : geodesicFlow2D hM hK t (p + mk3 0 0 (2 * Real.pi)) =
        geodesicFlow2D hM hK t p + mk3 0 0 (2 * Real.pi) :=
      odeGlobalFlow_add_const hM hK (geodesicVecField_periodic μ) t p
    rw [hshift, hF_per]
  have hu_per : ∀ x y θ : ℝ, u (mk3 x y (θ + 2 * Real.pi)) = u (mk3 x y θ) := fun x y θ => by
    have hadd : mk3 x y (θ + 2 * Real.pi) = mk3 x y θ + mk3 0 0 (2 * Real.pi) := by
      ext j; fin_cases j <;> simp [mk3]
    have hxy : xy2 (mk3 x y (θ + 2 * Real.pi)) = xy2 (mk3 x y θ) := by
      ext j; fin_cases j <;> simp [xy2, mk2, mk3]
    dsimp only [u]; rw [hxy, hadd, hu₀_per]
  -- 3. Vanishing of u₀ on [-L, L]² \ (-L/2, L/2)² via geodesic convexity + vanishing X-ray
  have hu₀_zero_shell : ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
      ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → u₀ p = 0 := by
    intro p hp0 hp1 hp_out
    by_cases hpos : ∃ t₂ : ℝ, 0 < t₂ ∧
        (|xy2 (geodesicFlow2D hM hK t₂ p) 0| < L / 2 ∧
          |xy2 (geodesicFlow2D hM hK t₂ p) 1| < L / 2)
    · obtain ⟨t₂, ht₂_pos, ht₂_in0, ht₂_in1⟩ := hpos
      have hneg_out : ∀ t₁ : ℝ, t₁ ≤ 0 →
          ¬ (|xy2 (geodesicFlow2D hM hK t₁ p) 0| < L / 2 ∧
            |xy2 (geodesicFlow2D hM hK t₁ p) 1| < L / 2) := by
        intro t₁ ht₁ ⟨hin0, hin1⟩
        have hmid := hconv p t₁ t₂ 0 ht₁ ht₂_pos.le hin0 hin1 ht₂_in0 ht₂_in1
        rw [geodesicFlow2D, odeGlobalFlow_zero] at hmid
        exact hp_out ⟨hmid.1, hmid.2⟩
      have hint_neg : ∫ t in (-T)..(0 : ℝ),
          Real.exp (lam * t) * F (geodesicFlow2D hM hK t p) = 0 := by
        refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
        rw [Set.uIcc_of_le (by linarith [hesc.1])] at ht
        rw [hF_supp _ (hneg_out t ht.2), mul_zero]
      have hcont_t : Continuous (fun t : ℝ =>
          Real.exp (lam * t) * F (geodesicFlow2D hM hK t p)) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (hF.continuous.comp
            ((odeGlobalFlow_continuous hM hK).comp (continuous_const.prodMk continuous_id)))
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hcont_t.intervalIntegrable (μ := volume) (-T) 0)
        (hcont_t.intervalIntegrable (μ := volume) 0 T)
      rw [hint_neg, zero_add, hxray p hp0 hp1] at hadd
      exact hadd
    · push Not at hpos
      dsimp only [u₀]
      refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le hesc.1.le] at ht
      by_cases ht0 : t = 0
      · subst ht0; rw [geodesicFlow2D, odeGlobalFlow_zero, hF_supp p hp_out, mul_zero]
      · rw [hF_supp _ (fun ⟨h0, h1⟩ =>
          not_le_of_gt (by simpa [xy2_apply_1] using h1)
            (hpos t (lt_of_le_of_ne ht.1 (Ne.symm ht0)) (by simpa [xy2_apply_0] using h0))),
          mul_zero]
  -- 4. Vanishing of u everywhere outside (-L/2, L/2)² × ℝ
  have hu_zero_out : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → u p = 0 := by
    intro p hp_out
    dsimp only [u]
    by_cases hbox : |p 0| ≤ L ∧ |p 1| ≤ L
    · rw [hu₀_zero_shell p hbox.1 hbox.2 hp_out, mul_zero]
    · rw [not_and_or, not_le, not_le] at hbox
      rw [boxCutoff2D_eq_zero hL (hbox.imp le_of_lt le_of_lt), zero_mul]
  -- 5. IsPestovAdmissible L u
  have hadm : IsPestovAdmissible L u := by
    refine ⟨hu_per, fun y θ => ⟨?_, ?_⟩, fun x θ => ⟨?_, ?_⟩⟩
    · exact hu_zero_out (mk3 (L / 2) y θ) (by simp [mk3, abs_of_pos (half_pos hL)])
    · exact hu_zero_out (mk3 (-L / 2) y θ) (by simp [mk3, neg_div, abs_of_pos (half_pos hL)])
    · exact hu_zero_out (mk3 x (L / 2) θ) (by simp [mk3, abs_of_pos (half_pos hL)])
    · exact hu_zero_out (mk3 x (-L / 2) θ) (by simp [mk3, neg_div, abs_of_pos (half_pos hL)])
  -- 6. Global attenuated transport equation vfX μ u p + lam * u p = -F p
  have htrans : ∀ p : R3, vfX μ u p + lam * u p = -F p := by
    intro p
    by_cases hin : |p 0| ≤ L / 2 ∧ |p 1| ≤ L / 2
    · have hu_eq_u₀ : u p = u₀ p := by
        dsimp only [u]
        rw [boxCutoff2D_eq_one hL (by rw [xy2_apply_0]; linarith [hin.1])
          (by rw [xy2_apply_1]; linarith [hin.2]), one_mul]
      have hev : u =ᶠ[𝓝 p] u₀ := by
        let U : Set R3 := {q : R3 | |q 0| < 3 * L / 4 ∧ |q 1| < 3 * L / 4}
        have hU_open : IsOpen U :=
          (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)
            continuous_const).inter
          (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)
            continuous_const)
        filter_upwards [hU_open.mem_nhds ⟨by linarith [hin.1], by linarith [hin.2]⟩] with q hq
        dsimp only [u]
        rw [boxCutoff2D_eq_one hL (by rw [xy2_apply_0]; exact hq.1.le)
          (by rw [xy2_apply_1]; exact hq.2.le), one_mul]
      rw [← fderiv_geodesicVecField_eq_vfX, hev.fderiv_eq, hu_eq_u₀]
      have h1 : HasDerivAt (fun s : ℝ => u₀ (geodesicFlow2D hM hK s p))
          (fderiv ℝ u₀ p (geodesicVecField μ p)) 0 := by
        have h0 : HasDerivAt (fun s : ℝ => geodesicFlow2D hM hK s p) (geodesicVecField μ p) 0 := by
          have hd0 := odeGlobalFlow_hasDerivAt hM hK p 0
          rw [odeGlobalFlow_zero] at hd0; exact hd0
        have hfd : HasFDerivAt u₀ (fderiv ℝ u₀ p) (geodesicFlow2D hM hK 0 p) := by
          rw [geodesicFlow2D, odeGlobalFlow_zero]
          exact (hu₀_c3.differentiable (by norm_num) p).hasFDerivAt
        exact hfd.comp_hasDerivAt 0 h0
      let g_τ : ℝ → ℝ := fun τ => Real.exp (lam * τ) * F (geodesicFlow2D hM hK τ p)
      have hshift : (fun s : ℝ => u₀ (geodesicFlow2D hM hK s p)) =
          fun s : ℝ => Real.exp (-lam * s) * ∫ τ in s..(T + s), g_τ τ := by
        funext s; dsimp only [u₀, g_τ]
        have heq : (fun t : ℝ =>
              Real.exp (lam * t) * F (geodesicFlow2D hM hK t (geodesicFlow2D hM hK s p))) =
            fun t : ℝ =>
              Real.exp (-lam * s) * (Real.exp (lam * (t + s)) *
                F (geodesicFlow2D hM hK (t + s) p)) := by
          funext t
          simp only [geodesicFlow2D, ← odeGlobalFlow_add, ← mul_assoc, ← Real.exp_add]
          congr 2; ring
        rw [heq, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_add_right
            (f := fun τ => Real.exp (lam * τ) * F (geodesicFlow2D hM hK τ p)) s, zero_add]
      have hcont_τ : Continuous g_τ :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (hF.continuous.comp
            ((odeGlobalFlow_continuous hM hK).comp (continuous_const.prodMk continuous_id)))
      have hd_int : HasDerivAt (fun s : ℝ => ∫ τ in s..(T + s), g_τ τ)
          (g_τ T - g_τ 0) 0 := by
        have hsplit : (fun s : ℝ => ∫ τ in s..(T + s), g_τ τ) =
            fun s : ℝ => (∫ τ in (0 : ℝ)..(T + s), g_τ τ) - (∫ τ in (0 : ℝ)..s, g_τ τ) := by
          funext s
          have h := intervalIntegral.integral_add_adjacent_intervals
            (hcont_τ.intervalIntegrable (μ := volume) 0 s)
            (hcont_τ.intervalIntegrable (μ := volume) s (T + s))
          linarith
        rw [hsplit]
        have hd_top : HasDerivAt (fun s : ℝ => ∫ τ in (0 : ℝ)..(T + s), g_τ τ) (g_τ T) 0 := by
          have hftc : HasDerivAt (fun v : ℝ => ∫ x in (0 : ℝ)..v, g_τ x) (g_τ (T + 0)) (T + 0) :=
            intervalIntegral.integral_hasDerivAt_right
              (hcont_τ.intervalIntegrable 0 (T + 0))
              (hcont_τ.stronglyMeasurableAtFilter volume (𝓝 (T + 0))) hcont_τ.continuousAt
          simpa [Function.comp_def] using hftc.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add T)
        have hd_bot : HasDerivAt (fun s : ℝ => ∫ τ in (0 : ℝ)..s, g_τ τ) (g_τ 0) 0 :=
          intervalIntegral.integral_hasDerivAt_right
            (hcont_τ.intervalIntegrable 0 0)
            (hcont_τ.stronglyMeasurableAtFilter volume (𝓝 0)) hcont_τ.continuousAt
        exact hd_top.sub hd_bot
      have hd_exp : HasDerivAt (fun s : ℝ => Real.exp (-lam * s)) (-lam) 0 := by
        have hlin : HasDerivAt (fun s : ℝ => -lam * s) (-lam) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-lam)
        simpa using hlin.exp
      have h2 := hd_exp.mul hd_int
      rw [hshift] at h1
      have heq_d := h1.unique h2
      have hFT : g_τ T = 0 := by
        dsimp only [g_τ]
        rw [hF_supp _ (hesc.2 p (by linarith [hin.1]) (by linarith [hin.2]) T
          (by rw [abs_of_pos hesc.1])), mul_zero]
      have hF0 : g_τ 0 = F p := by
        simp [g_τ, geodesicFlow2D, odeGlobalFlow_zero]
      have hG0 : (∫ τ in (0 : ℝ)..(T + 0), g_τ τ) = u₀ p := by simp [u₀, g_τ]
      rw [hFT, hF0, hG0, mul_zero, Real.exp_zero] at heq_d
      linarith
    · rw [not_and_or, not_le, not_le] at hin
      let V : Set R3 := {q : R3 | L / 2 < |q 0| ∨ L / 2 < |q 1|}
      have hV_open : IsOpen V :=
        (isOpen_lt continuous_const
          (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)).union
        (isOpen_lt continuous_const
          (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous))
      have hev : u =ᶠ[𝓝 p] 0 := by
        filter_upwards [hV_open.mem_nhds hin] with q hq
        exact hu_zero_out q fun ⟨h0, h1⟩ => by rcases hq with hq0 | hq1 <;> linarith
      have hup0 : u p = 0 := hu_zero_out p fun ⟨h0, h1⟩ => by rcases hin with h0' | h1' <;> linarith
      have hFp0 : F p = 0 := hF_supp p fun ⟨h0, h1⟩ => by rcases hin with h0' | h1' <;> linarith
      have h0c : (0 : R3 → ℝ) = Function.const R3 (0 : ℝ) := rfl
      rw [← fderiv_geodesicVecField_eq_vfX, hev.fderiv_eq, h0c, fderiv_const, hup0, hFp0]
      simp
  exact ⟨u, hu_c3, hadm, hu_zero_out, htrans⟩

end AttenuatedGeodesicFlowPassage

/-! ## Section 3: Automatic Geodesic-Flow Poincaré Inequality via Liouville Invariance -/

section GeodesicFlowPoincare2D

/-- Differentiating under a compact interval integral for jointly continuous `F` and `∂_t F`. -/
private lemma hasDerivAt_intervalIntegral_of_continuous {a b : ℝ} {F F' : ℝ → ℝ → ℝ} {t₀ : ℝ}
    (hFc : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hF'c : Continuous (fun p : ℝ × ℝ => F' p.1 p.2))
    (hdiff : ∀ t x, HasDerivAt (fun s => F s x) (F' t x) t) :
    HasDerivAt (fun t => ∫ x in a..b, F t x) (∫ x in a..b, F' t₀ x) t₀ := by
  let s : Set ℝ := Set.Icc (t₀ - 1) (t₀ + 1)
  have hs : s ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hcomp : IsCompact (s ×ˢ Set.uIcc a b) := isCompact_Icc.prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hF'c.continuousOn
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := a) (b := b) (F := F) (F' := F') (bound := fun _ => max M 0) hs
    (Filter.Eventually.of_forall fun t =>
      (hFc.comp ((continuous_const (y := t)).prodMk continuous_id)).aestronglyMeasurable)
    ((hFc.comp ((continuous_const (y := t₀)).prodMk continuous_id)).intervalIntegrable a b)
    (hF'c.comp ((continuous_const (y := t₀)).prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x hx t ht =>
      (hM (t, x) ⟨ht, Set.uIoc_subset_uIcc hx⟩).trans (le_max_left _ _))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun x _ t _ => hdiff t x)
  exact hres.2

/-- Fubini swap for iterated interval integrals of jointly continuous real functions. -/
private lemma intervalIntegral_swap_of_continuous {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ → ℝ → ℝ} (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hinner1 : (fun x => ∫ y in c..d, F x y) = fun x => ∫ y in Set.Ioc c d, F x y :=
    funext fun x => intervalIntegral.integral_of_le hcd
  have hinner2 : (fun y => ∫ x in a..b, F x y) = fun y => ∫ x in Set.Ioc a b, F x y :=
    funext fun y => intervalIntegral.integral_of_le hab
  rw [hinner1, hinner2]
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact (hF.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

/-- 1D Cauchy–Schwarz inequality `(∫_0^T ψ)² ≤ T ∫_0^T ψ²` for continuous `ψ` and `T > 0`. -/
private lemma sq_intervalIntegral_le_mul_sq {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) :
    (∫ t in (0 : ℝ)..T, ψ t) ^ 2 ≤ T * ∫ t in (0 : ℝ)..T, ψ t ^ 2 := by
  set I : ℝ := ∫ t in (0 : ℝ)..T, ψ t
  set c : ℝ := I / T
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, (ψ t - c) ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun t _ => sq_nonneg _
  have hfn : (fun t => (ψ t - c) ^ 2) = fun t => ψ t ^ 2 + (-(2 * c * ψ t) + c ^ 2) := by
    funext t; ring
  have hi1 : IntervalIntegrable (fun t => ψ t ^ 2) volume 0 T :=
    (hψ.pow 2).intervalIntegrable 0 T
  have hi2 : IntervalIntegrable (fun t => -(2 * c * ψ t)) volume 0 T :=
    ((continuous_const.mul hψ).neg).intervalIntegrable 0 T
  have hi3 : IntervalIntegrable (fun _ => c ^ 2) volume 0 T :=
    intervalIntegrable_const
  rw [hfn, intervalIntegral.integral_add hi1 (hi2.add hi3),
    intervalIntegral.integral_add hi2 hi3, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at hnn
  have hcT : c * T = I := div_mul_cancel₀ I hT.ne'
  have hmul := mul_nonneg hT.le hnn
  have halg : T * ((∫ t in (0 : ℝ)..T, ψ t ^ 2) + (-(2 * c * I) + T * c ^ 2)) =
      T * (∫ t in (0 : ℝ)..T, ψ t ^ 2) - I ^ 2 := by
    have h1 : T * c = I := by linarith
    calc T * ((∫ t in (0 : ℝ)..T, ψ t ^ 2) + (-(2 * c * I) + T * c ^ 2))
        = T * (∫ t in (0 : ℝ)..T, ψ t ^ 2) - 2 * (T * c) * I + (T * c) ^ 2 := by ring
      _ = T * (∫ t in (0 : ℝ)..T, ψ t ^ 2) - I ^ 2 := by rw [h1]; ring
  linarith

/-- **Liouville Geodesic-Flow Invariance on `(S M₀, e^{2μ} dx dy dθ)`:**
For any `C¹`, `2π`-periodic function `h : R3 → ℝ` vanishing outside `(-L/2, L/2)² × ℝ`,
setting `R := L + 2 M T + 2`, the Liouville integral
`I(t) := smInner R μ (fun p => h (φ_t p)) (fun _ => 1)` is CONSTANT on `[0, T]` and equals
`smInner L μ h (fun _ => 1)`! Proved directly via `smInner_X_skew` (zero Jacobian needed). -/
theorem liouville_flow_invariance_2D {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ) {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW_c1 : IsBoundedContDiff 1 (geodesicVecField μ))
    {h : R3 → ℝ} (hh : ContDiff ℝ 1 h)
    (hh_per : ∀ p : R3, h (p + mk3 0 0 (2 * Real.pi)) = h p)
    (hh_supp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → h p = 0)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    let R : ℝ := L + 2 * (M : ℝ) * T + 2
    smInner R μ (fun p => h (geodesicFlow2D hM hK t p)) (fun _ => 1) =
      smInner L μ h (fun _ => 1) := by
  intro R
  have hR_gt : L < R := by
    have hMT : 0 ≤ 2 * (M : ℝ) * T := by positivity
    dsimp only [R]; linarith
  have hR_pos : 0 < R := hL.trans hR_gt
  have hflow_c1 : ContDiff ℝ 1 (fun q : R3 × ℝ => geodesicFlow2D hM hK q.2 q.1) :=
    odeGlobalFlow_contDiff 1 (by norm_num) hW_c1 hM hK
  have hflow_t_c1 : ∀ s : ℝ, ContDiff ℝ 1 (fun p : R3 => geodesicFlow2D hM hK s p) := fun s =>
    hflow_c1.comp (contDiff_id.prodMk contDiff_const)
  have hmk3_c : Continuous (fun q : (ℝ × ℝ) × ℝ => mk3 q.1.1 q.1.2 q.2) := by
    have heq : (fun q : (ℝ × ℝ) × ℝ => mk3 q.1.1 q.1.2 q.2) =
        fun q => q.1.1 • b3 0 + q.1.2 • b3 1 + q.2 • b3 2 := by
      funext q; ext i; fin_cases i <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
    rw [heq]; fun_prop
  have hE_c : Continuous (fun q : ℝ × ℝ => Real.exp (2 * μ (mk2 q.1 q.2))) := by
    have hmk2 : Continuous (fun q : ℝ × ℝ => mk2 q.1 q.2) := by
      have h : (fun q : ℝ × ℝ => mk2 q.1 q.2) = fun q => q.1 • e2 0 + q.2 • e2 1 := by
        funext q; ext i
        fin_cases i <;> simp [mk2, e2_apply_00, e2_apply_01, e2_apply_10, e2_apply_11]
      rw [h]; fun_prop
    exact Real.continuous_exp.comp (continuous_const.mul (hμ.continuous.comp hmk2))
  -- Exact time derivative of h(φ_s p) = vfX μ (h ∘ φ_s) p!
  have hdt_pt : ∀ (s : ℝ) (p : R3),
      HasDerivAt (fun τ => h (geodesicFlow2D hM hK τ p))
        (vfX μ (fun q => h (geodesicFlow2D hM hK s q)) p) s := fun s p => by
    have h1 : HasDerivAt (fun τ => h (geodesicFlow2D hM hK τ p))
        (fderiv ℝ h (geodesicFlow2D hM hK s p) (geodesicVecField μ (geodesicFlow2D hM hK s p))) s :=
      (hh.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s
        (odeGlobalFlow_hasDerivAt hM hK p s)
    -- Also compute (d/du)|_{u=0} (h ∘ φ_s)(φ_u p) in two ways!
    have hcomp_eq : (fun u : ℝ => h (geodesicFlow2D hM hK s (geodesicFlow2D hM hK u p))) =
        fun u : ℝ => h (geodesicFlow2D hM hK (u + s) p) := by
      funext u
      simp only [geodesicFlow2D, ← odeGlobalFlow_add, add_comm s u]
    have hd_lhs : HasDerivAt (fun u : ℝ => h (geodesicFlow2D hM hK s (geodesicFlow2D hM hK u p)))
        (vfX μ (fun q => h (geodesicFlow2D hM hK s q)) p) 0 := by
      rw [← fderiv_geodesicVecField_eq_vfX]
      have h0 : HasDerivAt (fun u : ℝ => geodesicFlow2D hM hK u p) (geodesicVecField μ p) 0 := by
        have hd0 := odeGlobalFlow_hasDerivAt hM hK p 0
        rw [odeGlobalFlow_zero] at hd0; exact hd0
      have hfd : HasFDerivAt (fun q => h (geodesicFlow2D hM hK s q))
          (fderiv ℝ (fun q => h (geodesicFlow2D hM hK s q)) p) (geodesicFlow2D hM hK 0 p) := by
        rw [geodesicFlow2D, odeGlobalFlow_zero]
        exact ((hh.comp (hflow_t_c1 s)).differentiable one_ne_zero p).hasFDerivAt
      exact hfd.comp_hasDerivAt 0 h0
    have hd_rhs : HasDerivAt (fun u : ℝ => h (geodesicFlow2D hM hK (u + s) p))
        (fderiv ℝ h (geodesicFlow2D hM hK s p)
          (geodesicVecField μ (geodesicFlow2D hM hK s p))) 0 := by
      have h1' : HasDerivAt (fun τ => h (geodesicFlow2D hM hK τ p))
          (fderiv ℝ h (geodesicFlow2D hM hK s p) (geodesicVecField μ (geodesicFlow2D hM hK s p)))
          (id (0 : ℝ) + s) := by simpa using h1
      have ha := h1'.comp 0 ((hasDerivAt_id (0 : ℝ)).add_const s)
      simpa [Function.comp_def] using ha
    rw [hcomp_eq] at hd_lhs
    rw [hd_lhs.unique hd_rhs]
    exact h1
  -- Joint continuity of the time derivative (s, p) ↦ fderiv h (φ_s p) (W (φ_s p))
  have hdt_eq : ∀ (s : ℝ) (p : R3),
      vfX μ (fun q => h (geodesicFlow2D hM hK s q)) p =
        fderiv ℝ h (geodesicFlow2D hM hK s p) (geodesicVecField μ (geodesicFlow2D hM hK s p)) :=
    fun s p => (hdt_pt s p).unique
      ((hh.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s
        (odeGlobalFlow_hasDerivAt hM hK p s))
  let F : ℝ → ℝ → ℝ → ℝ → ℝ := fun s x y θ =>
    h (geodesicFlow2D hM hK s (mk3 x y θ)) * 1 * Real.exp (2 * μ (mk2 x y))
  let F' : ℝ → ℝ → ℝ → ℝ → ℝ := fun s x y θ =>
    vfX μ (fun q => h (geodesicFlow2D hM hK s q)) (mk3 x y θ) * 1 * Real.exp (2 * μ (mk2 x y))
  have hFc_all : Continuous (fun q : (ℝ × ℝ × ℝ) × ℝ => F q.1.1 q.1.2.1 q.1.2.2 q.2) := by
    have hfl : Continuous (fun q : (ℝ × ℝ × ℝ) × ℝ =>
        geodesicFlow2D hM hK q.1.1 (mk3 q.1.2.1 q.1.2.2 q.2)) := by
      have hp : Continuous (fun q : (ℝ × ℝ × ℝ) × ℝ => (q.1.2.1, q.1.2.2)) :=
        (continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_fst))
      exact (odeGlobalFlow_continuous hM hK).comp
        ((hmk3_c.comp (hp.prodMk continuous_snd)).prodMk (continuous_fst.comp continuous_fst))
    exact ((hh.continuous.comp hfl).mul continuous_const).mul
      (hE_c.comp (((continuous_fst.comp continuous_snd).comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_snd).comp continuous_fst)))
  have hF'c_all : Continuous (fun q : (ℝ × ℝ × ℝ) × ℝ => F' q.1.1 q.1.2.1 q.1.2.2 q.2) := by
    have heq : (fun q : (ℝ × ℝ × ℝ) × ℝ => F' q.1.1 q.1.2.1 q.1.2.2 q.2) =
        fun q => fderiv ℝ h (geodesicFlow2D hM hK q.1.1 (mk3 q.1.2.1 q.1.2.2 q.2))
          (geodesicVecField μ (geodesicFlow2D hM hK q.1.1 (mk3 q.1.2.1 q.1.2.2 q.2))) *
          1 * Real.exp (2 * μ (mk2 q.1.2.1 q.1.2.2)) := by
      funext q; dsimp only [F']; rw [hdt_eq]
    rw [heq]
    have hfl : Continuous (fun q : (ℝ × ℝ × ℝ) × ℝ =>
        geodesicFlow2D hM hK q.1.1 (mk3 q.1.2.1 q.1.2.2 q.2)) := by
      have hp : Continuous (fun q : (ℝ × ℝ × ℝ) × ℝ => (q.1.2.1, q.1.2.2)) :=
        (continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_fst))
      exact (odeGlobalFlow_continuous hM hK).comp
        ((hmk3_c.comp (hp.prodMk continuous_snd)).prodMk (continuous_fst.comp continuous_fst))
    have heval : Continuous (fun p : R3 => fderiv ℝ h p (geodesicVecField μ p)) :=
      (hh.continuous_fderiv one_ne_zero).clm_apply hK.continuous
    exact ((heval.comp hfl).mul continuous_const).mul
      (hE_c.comp (((continuous_fst.comp continuous_snd).comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_snd).comp continuous_fst)))
  -- Parametric differentiation across θ, then y, then x!
  have h1_c : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      ∫ θ in (-Real.pi)..Real.pi, F q.1.1 q.1.2 q.2 θ) := by
    have harg : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => F q.1.1.1 q.1.1.2 q.1.2 q.2) :=
      hFc_all.comp ((((continuous_fst.comp continuous_fst).comp continuous_fst).prodMk
        (((continuous_snd.comp continuous_fst).comp continuous_fst).prodMk
          (continuous_snd.comp continuous_fst))).prodMk continuous_snd)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      harg (-Real.pi) Real.pi
  have h1'_c : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      ∫ θ in (-Real.pi)..Real.pi, F' q.1.1 q.1.2 q.2 θ) := by
    have harg : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => F' q.1.1.1 q.1.1.2 q.1.2 q.2) :=
      hF'c_all.comp ((((continuous_fst.comp continuous_fst).comp continuous_fst).prodMk
        (((continuous_snd.comp continuous_fst).comp continuous_fst).prodMk
          (continuous_snd.comp continuous_fst))).prodMk continuous_snd)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      harg (-Real.pi) Real.pi
  have h2_c : Continuous (fun q : ℝ × ℝ =>
      ∫ y in (-R / 2)..(R / 2), ∫ θ in (-Real.pi)..Real.pi, F q.1 q.2 y θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1_c (-R / 2) (R / 2)
  have h2'_c : Continuous (fun q : ℝ × ℝ =>
      ∫ y in (-R / 2)..(R / 2), ∫ θ in (-Real.pi)..Real.pi, F' q.1 q.2 y θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1'_c (-R / 2) (R / 2)
  let I : ℝ → ℝ := fun s => smInner R μ (fun p => h (geodesicFlow2D hM hK s p)) (fun _ => 1)
  have hId : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivAt I 0 s := fun s hs => by
    have hd_θ : ∀ x y τ, HasDerivAt (fun u => ∫ θ in (-Real.pi)..Real.pi, F u x y θ)
        (∫ θ in (-Real.pi)..Real.pi, F' τ x y θ) τ := fun x y τ =>
      hasDerivAt_intervalIntegral_of_continuous
        (F := fun u θ => F u x y θ) (F' := fun u θ => F' u x y θ)
        (hFc_all.comp
          ((continuous_fst.prodMk (continuous_const (y := (x, y)))).prodMk continuous_snd))
        (hF'c_all.comp
          ((continuous_fst.prodMk (continuous_const (y := (x, y)))).prodMk continuous_snd))
        (fun u θ => ((hdt_pt u (mk3 x y θ)).mul_const 1).mul_const _)
    have hd_y : ∀ x τ,
        HasDerivAt (fun u => ∫ y in (-R / 2)..(R / 2), ∫ θ in (-Real.pi)..Real.pi, F u x y θ)
          (∫ y in (-R / 2)..(R / 2), ∫ θ in (-Real.pi)..Real.pi, F' τ x y θ) τ := fun x τ =>
      hasDerivAt_intervalIntegral_of_continuous
        (F := fun u y => ∫ θ in (-Real.pi)..Real.pi, F u x y θ)
        (F' := fun u y => ∫ θ in (-Real.pi)..Real.pi, F' u x y θ)
        (h1_c.comp ((continuous_fst.prodMk (continuous_const (y := x))).prodMk continuous_snd))
        (h1'_c.comp ((continuous_fst.prodMk (continuous_const (y := x))).prodMk continuous_snd))
        (fun u y => hd_θ x y u)
    have hd_x : HasDerivAt I
        (smInner R μ (vfX μ (fun q => h (geodesicFlow2D hM hK s q))) (fun _ => 1)) s :=
      hasDerivAt_intervalIntegral_of_continuous
        (F := fun u x => ∫ y in (-R / 2)..(R / 2), ∫ θ in (-Real.pi)..Real.pi, F u x y θ)
        (F' := fun u x => ∫ y in (-R / 2)..(R / 2), ∫ θ in (-Real.pi)..Real.pi, F' u x y θ)
        h2_c h2'_c (fun u x => hd_y x u)
    -- Boundary vanishing of h ∘ φ_s at |p 0| ≥ R/2 or |p 1| ≥ R/2 for s ∈ [0, T]:
    have hbdry_out : ∀ p : R3, (R / 2 ≤ |p 0| ∨ R / 2 ≤ |p 1|) →
        h (geodesicFlow2D hM hK s p) = 0 := fun p hp => by
      have hdist : ‖geodesicFlow2D hM hK s p - p‖ ≤ M * T := by
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun u _ => (odeGlobalFlow_hasDerivAt hM hK p u).hasDerivWithinAt)
          (fun u _ => hM (odeGlobalFlow hM hK u p)) (convex_Icc 0 s)
          ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩
        rw [odeGlobalFlow_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hs.1] at hmv
        exact hmv.trans (mul_le_mul_of_nonneg_left hs.2 M.coe_nonneg)
      refine hh_supp _ fun ⟨h0, h1⟩ => ?_
      have hd0 : |(geodesicFlow2D hM hK s p) 0 - p 0| ≤ M * T := by
        have h := PiLp.norm_apply_le (geodesicFlow2D hM hK s p - p) (0 : Fin 3)
        simpa [Real.norm_eq_abs] using h.trans hdist
      have hd1 : |(geodesicFlow2D hM hK s p) 1 - p 1| ≤ M * T := by
        have h := PiLp.norm_apply_le (geodesicFlow2D hM hK s p - p) (1 : Fin 3)
        simpa [Real.norm_eq_abs] using h.trans hdist
      have htri0 := abs_sub_abs_le_abs_sub (p 0) ((geodesicFlow2D hM hK s p) 0)
      have htri1 := abs_sub_abs_le_abs_sub (p 1) ((geodesicFlow2D hM hK s p) 1)
      rw [abs_sub_comm] at htri0 htri1
      rcases hp with hp0 | hp1
      · dsimp only [R] at hp0; linarith
      · dsimp only [R] at hp1; linarith
    have hskew := smInner_X_skew R hμ (hh.comp (hflow_t_c1 s)) (contDiff_const (c := (1 : ℝ)))
      (fun x y θ => by
        have hadd : mk3 x y (θ + 2 * Real.pi) = mk3 x y θ + mk3 0 0 (2 * Real.pi) := by
          ext j; fin_cases j <;> simp [mk3]
        simp only [Function.comp_apply]
        rw [hadd, geodesicFlow2D, odeGlobalFlow_add_const hM hK (geodesicVecField_periodic μ)]
        exact congrArg (· * 1) (hh_per _))
      (fun y θ => ⟨by
          simp only [Function.comp_apply]
          rw [hbdry_out (mk3 (R / 2) y θ) (Or.inl (by simp [mk3, abs_of_pos (half_pos hR_pos)])),
            zero_mul],
        by
          simp only [Function.comp_apply]
          rw [hbdry_out (mk3 (-R / 2) y θ)
              (Or.inl (by simp [mk3, neg_div, abs_of_pos (half_pos hR_pos)])), zero_mul]⟩)
      (fun x θ => ⟨by
          simp only [Function.comp_apply]
          rw [hbdry_out (mk3 x (R / 2) θ) (Or.inr (by simp [mk3, abs_of_pos (half_pos hR_pos)])),
            zero_mul],
        by
          simp only [Function.comp_apply]
          rw [hbdry_out (mk3 x (-R / 2) θ)
              (Or.inr (by simp [mk3, neg_div, abs_of_pos (half_pos hR_pos)])), zero_mul]⟩)
    have hX1 : vfX μ (fun _ : R3 => (1 : ℝ)) = fun _ => 0 := funext fun p => by
      rw [← fderiv_geodesicVecField_eq_vfX]
      change fderiv ℝ (Function.const R3 (1 : ℝ)) p (geodesicVecField μ p) = 0
      rw [fderiv_const]; rfl
    have hzero : smInner R μ (vfX μ (fun q => h (geodesicFlow2D hM hK s q))) (fun _ => 1) = 0 := by
      have hcomp : (fun q => h (geodesicFlow2D hM hK s q)) =
          h ∘ fun p => geodesicFlow2D hM hK s p := rfl
      rw [hcomp, hskew, hX1]; unfold smInner; simp
    rwa [hzero] at hd_x
  -- Hence I t = I 0 by MVT on [0, t]
  have hIt_eq : I t = I 0 := by
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · rfl
    · have hcont : ContinuousOn I (Set.Icc 0 t) := fun s hs =>
        (hId s ⟨hs.1, hs.2.trans htT⟩).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope I (fun _ => 0) ht_pos hcont
        (fun s hs => hId s ⟨hs.1.le, hs.2.le.trans htT⟩)
      have hsub : (I t - I 0) / (t - 0) = 0 := hmv.symm
      rw [sub_zero, div_eq_zero_iff] at hsub
      exact sub_eq_zero.mp (hsub.resolve_right ht_pos.ne')
  -- Identify I 0 = smInner L μ h 1 since h vanishes outside (-L/2, L/2)² × ℝ
  have hI0_eq : I 0 = smInner L μ h (fun _ => 1) := by
    have h0 : (fun p : R3 => h (geodesicFlow2D hM hK 0 p)) = h := funext fun p => by
      simp [geodesicFlow2D, odeGlobalFlow_zero]
    dsimp only [I]; rw [h0]
    unfold smInner
    have hsplit_int : ∀ {g : ℝ → ℝ}, Continuous g →
        (∀ u : ℝ, L / 2 ≤ |u| → g u = 0) →
        ∫ u in (-R / 2)..(R / 2), g u = ∫ u in (-L / 2)..(L / 2), g u := by
      intro g hg hgv
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable (μ := volume) (-R / 2) (-L / 2))
        (hg.intervalIntegrable (μ := volume) (-L / 2) (L / 2))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable (μ := volume) (-R / 2) (L / 2))
        (hg.intervalIntegrable (μ := volume) (L / 2) (R / 2))
      have hleft : ∫ u in (-R / 2)..(-L / 2), g u = 0 :=
        (intervalIntegral.integral_congr fun u hu => by
          rw [Set.uIcc_of_le (by linarith)] at hu
          exact hgv u (by rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.2])).trans
          intervalIntegral.integral_zero
      have hright : ∫ u in (L / 2)..(R / 2), g u = 0 :=
        (intervalIntegral.integral_congr fun u hu => by
          rw [Set.uIcc_of_le (by linarith)] at hu
          exact hgv u (by rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.1])).trans
          intervalIntegral.integral_zero
      linarith
    have hG_c : Continuous (fun q : (ℝ × ℝ) × ℝ =>
        h (mk3 q.1.1 q.1.2 q.2) * 1 * Real.exp (2 * μ (mk2 q.1.1 q.1.2))) :=
      ((hh.continuous.comp hmk3_c).mul continuous_const).mul (hE_c.comp continuous_fst)
    have hy_c : Continuous (fun q : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi,
        h (mk3 q.1 q.2 θ) * 1 * Real.exp (2 * μ (mk2 q.1 q.2))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG_c (-Real.pi) Real.pi
    have hx_c : Continuous (fun x : ℝ => ∫ y in (-R / 2)..(R / 2), ∫ θ in (-Real.pi)..Real.pi,
        h (mk3 x y θ) * 1 * Real.exp (2 * μ (mk2 x y))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hy_c (-R / 2) (R / 2)
    rw [hsplit_int hx_c (fun x hx => by
      refine (intervalIntegral.integral_congr fun y _ => ?_).trans intervalIntegral.integral_zero
      refine (intervalIntegral.integral_congr fun θ _ => ?_).trans intervalIntegral.integral_zero
      rw [hh_supp (mk3 x y θ) (fun ⟨h0, _⟩ => by simp [mk3] at h0; linarith), zero_mul, zero_mul])]
    refine intervalIntegral.integral_congr fun x _ => ?_
    exact hsplit_int (hy_c.comp ((continuous_const (y := x)).prodMk continuous_id)) fun y hy => by
      refine (intervalIntegral.integral_congr fun θ _ => ?_).trans intervalIntegral.integral_zero
      rw [hh_supp (mk3 x y θ) (fun ⟨_, h1⟩ => by simp [mk3] at h1; linarith), zero_mul, zero_mul]
  exact hIt_eq.trans hI0_eq

/-- Fubini swap moving a time integral `∫ t in 0..T` outside `∫ x ∫ y ∫ θ` for a continuous
4-variable integrand `G : ℝ → ℝ → ℝ → ℝ → ℝ`. -/
private lemma quad_integral_swap_time {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hG : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => G q.2 q.1.1.1 q.1.1.2 q.1.2)) :
    (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
      ∫ t in (0 : ℝ)..T, G t x y θ) =
    ∫ t in (0 : ℝ)..T, ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
      ∫ θ in (-Real.pi)..Real.pi, G t x y θ := by
  have hL_le : -L / 2 ≤ L / 2 := by linarith
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hsw1 : ∀ x y : ℝ,
      (∫ θ in (-Real.pi)..Real.pi, ∫ t in (0 : ℝ)..T, G t x y θ) =
        ∫ t in (0 : ℝ)..T, ∫ θ in (-Real.pi)..Real.pi, G t x y θ := fun x y =>
    intervalIntegral_swap_of_continuous (F := fun θ t => G t x y θ) hpi_le hT.le
      (hG.comp (((continuous_const (y := (x, y))).prodMk continuous_fst).prodMk continuous_snd))
  simp_rw [hsw1]
  have hGθ_c : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      ∫ θ in (-Real.pi)..Real.pi, G q.1.1 q.1.2 q.2 θ) := by
    have harg : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => G q.1.1.1 q.1.1.2 q.1.2 q.2) :=
      hG.comp ((((continuous_snd.comp continuous_fst).comp continuous_fst).prodMk
        (continuous_snd.comp continuous_fst) |>.prodMk continuous_snd).prodMk
        ((continuous_fst.comp continuous_fst).comp continuous_fst))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' harg
      (-Real.pi) Real.pi
  have hsw2 : ∀ x : ℝ,
      (∫ y in (-L / 2)..(L / 2), ∫ t in (0 : ℝ)..T, ∫ θ in (-Real.pi)..Real.pi, G t x y θ) =
        ∫ t in (0 : ℝ)..T, ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi, G t x y θ :=
    fun x => intervalIntegral_swap_of_continuous
      (F := fun y t => ∫ θ in (-Real.pi)..Real.pi, G t x y θ) hL_le hT.le
      (hGθ_c.comp ((continuous_snd.prodMk (continuous_const (y := x))).prodMk continuous_fst))
  simp_rw [hsw2]
  have harg2 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      ∫ θ in (-Real.pi)..Real.pi, G q.1.2 q.1.1 q.2 θ) :=
    hGθ_c.comp (((continuous_snd.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_fst)).prodMk continuous_snd)
  have hGyθ_c : Continuous (fun q : ℝ × ℝ =>
      ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi, G q.2 q.1 y θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' harg2 (-L / 2) (L / 2)
  exact intervalIntegral_swap_of_continuous
    (F := fun x t => ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi, G t x y θ)
    hL_le hT.le hGyθ_c

/-- Monotonicity of triple box integrals `[-L/2, L/2]² × [-π, π] ⊆ [-R/2, R/2]² × [-π, π]`
for nonnegative continuous integrands. -/
private lemma triple_integral_mono_box {L R : ℝ} (hL : 0 < L) (hLR : L < R)
    {F : ℝ → ℝ → ℝ → ℝ} (hFc : Continuous (fun q : (ℝ × ℝ) × ℝ => F q.1.1 q.1.2 q.2))
    (hFnn : ∀ x y θ, 0 ≤ F x y θ) :
    (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi, F x y θ) ≤
    ∫ x in (-R / 2)..(R / 2), ∫ y in (-R / 2)..(R / 2), ∫ θ in (-Real.pi)..Real.pi, F x y θ := by
  have hL_le : -L / 2 ≤ L / 2 := by linarith
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hsub_int : ∀ {g : ℝ → ℝ}, Continuous g → (∀ u, 0 ≤ g u) →
      ∫ u in (-L / 2)..(L / 2), g u ≤ ∫ u in (-R / 2)..(R / 2), g u := by
    intro g hg hnn
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) (-R / 2) (-L / 2))
      (hg.intervalIntegrable (μ := volume) (-L / 2) (L / 2))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) (-R / 2) (L / 2))
      (hg.intervalIntegrable (μ := volume) (L / 2) (R / 2))
    have ha : 0 ≤ ∫ u in (-R / 2)..(-L / 2), g u :=
      intervalIntegral.integral_nonneg (by linarith) fun u _ => hnn u
    have hb : 0 ≤ ∫ u in (L / 2)..(R / 2), g u :=
      intervalIntegral.integral_nonneg (by linarith) fun u _ => hnn u
    linarith
  have hθ_c : Continuous (fun q : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi, F q.1 q.2 θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFc (-Real.pi) Real.pi
  have hθ_nn : ∀ x y : ℝ, 0 ≤ ∫ θ in (-Real.pi)..Real.pi, F x y θ := fun x y =>
    intervalIntegral.integral_nonneg hpi_le fun θ _ => hFnn x y θ
  have hx_L : Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2),
      ∫ θ in (-Real.pi)..Real.pi, F x y θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hθ_c (-L / 2) (L / 2)
  have hx_R : Continuous (fun x : ℝ => ∫ y in (-R / 2)..(R / 2),
      ∫ θ in (-Real.pi)..Real.pi, F x y θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hθ_c (-R / 2) (R / 2)
  calc ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi, F x y θ
      ≤ ∫ x in (-L / 2)..(L / 2), ∫ y in (-R / 2)..(R / 2), ∫ θ in (-Real.pi)..Real.pi, F x y θ :=
        intervalIntegral.integral_mono_on hL_le (hx_L.intervalIntegrable _ _)
          (hx_R.intervalIntegrable _ _) fun x _ =>
            hsub_int (hθ_c.comp ((continuous_const (y := x)).prodMk continuous_id))
              (fun y => hθ_nn x y)
    _ ≤ ∫ x in (-R / 2)..(R / 2), ∫ y in (-R / 2)..(R / 2), ∫ θ in (-Real.pi)..Real.pi, F x y θ :=
        hsub_int hx_R fun x =>
          intervalIntegral.integral_nonneg (by linarith) fun y _ => hθ_nn x y

/-- Exterior vanishing of `(X_μ w)²` inherited from exterior vanishing of `C²` function `w`. -/
private lemma vfX_sq_supp_of_supp {L : ℝ} {μ : R2 → ℝ} {w : R3 → ℝ}
    (hXw_c : Continuous (fun p => vfX μ w p ^ 2))
    (hw_supp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → w p = 0) :
    ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → vfX μ w p ^ 2 = 0 := by
  let h : R3 → ℝ := fun p => vfX μ w p ^ 2
  have hopen_zero : ∀ q : R3, (L / 2 < |q 0| ∨ L / 2 < |q 1|) → h q = 0 := fun q hq => by
    let V : Set R3 := {z : R3 | L / 2 < |z 0| ∨ L / 2 < |z 1|}
    have hV_open : IsOpen V :=
      (isOpen_lt continuous_const
        (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)).union
      (isOpen_lt continuous_const
        (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous))
    have hev : w =ᶠ[𝓝 q] 0 := by
      filter_upwards [hV_open.mem_nhds hq] with z hz
      exact hw_supp z fun ⟨h0, h1⟩ => by rcases hz with hz0 | hz1 <;> linarith
    have h0c : (0 : R3 → ℝ) = Function.const R3 (0 : ℝ) := rfl
    dsimp only [h]
    rw [← fderiv_geodesicVecField_eq_vfX, hev.fderiv_eq, h0c, fderiv_const]; simp
  intro p hp
  rw [not_and_or, not_lt, not_lt] at hp
  let pₙ : ℕ → R3 := fun n =>
    let δ : ℝ := 1 / ((n : ℝ) + 1)
    mk3 (if L / 2 ≤ |p 0| then (if 0 ≤ p 0 then p 0 + δ else p 0 - δ) else p 0)
        (if L / 2 ≤ |p 1| then (if 0 ≤ p 1 then p 1 + δ else p 1 - δ) else p 1)
        (p 2)
  have hpₙ_out : ∀ n : ℕ, L / 2 < |(pₙ n) 0| ∨ L / 2 < |(pₙ n) 1| := fun n => by
    have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rcases hp with h0 | h1
    · left; simp only [pₙ, mk3_apply_0, h0, ↓reduceIte]
      split_ifs with hsign
      · rw [abs_of_nonneg (by linarith)]; rw [abs_of_nonneg hsign] at h0; linarith
      · push Not at hsign
        rw [abs_of_neg (by linarith)]; rw [abs_of_neg hsign] at h0; linarith
    · right; simp only [pₙ, mk3_apply_1, h1, ↓reduceIte]
      split_ifs with hsign
      · rw [abs_of_nonneg (by linarith)]; rw [abs_of_nonneg hsign] at h1; linarith
      · push Not at hsign
        rw [abs_of_neg (by linarith)]; rw [abs_of_neg hsign] at h1; linarith
  have hpₙ_tend : Tendsto pₙ atTop (𝓝 p) := by
    have hδ0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine tendsto_R3_of_coords ?_ ?_ ?_
    · simp only [pₙ, mk3_apply_0]
      split_ifs
      · simpa using tendsto_const_nhds.add hδ0
      · simpa using tendsto_const_nhds.sub hδ0
      · exact tendsto_const_nhds
    · simp only [pₙ, mk3_apply_1]
      split_ifs
      · simpa using tendsto_const_nhds.add hδ0
      · simpa using tendsto_const_nhds.sub hδ0
      · exact tendsto_const_nhds
    · simp only [pₙ, mk3_apply_2]; exact tendsto_const_nhds
  exact tendsto_nhds_unique (hXw_c.continuousAt.tendsto.comp hpₙ_tend)
    (tendsto_const_nhds.congr fun n => (hopen_zero (pₙ n) (hpₙ_out n)).symm)

private lemma continuous_mk3_triple :
    Continuous (fun q : (ℝ × ℝ) × ℝ => mk3 q.1.1 q.1.2 q.2) := by
  have heq : (fun q : (ℝ × ℝ) × ℝ => mk3 q.1.1 q.1.2 q.2) =
      fun q => q.1.1 • b3 0 + q.1.2 • b3 1 + q.2 • b3 2 := by
    funext q; ext i; fin_cases i <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
  rw [heq]; fun_prop

private lemma continuous_exp_two_mu_pair {μ : R2 → ℝ} (hμ : Continuous μ) :
    Continuous (fun q : ℝ × ℝ => Real.exp (2 * μ (mk2 q.1 q.2))) := by
  have hmk2 : Continuous (fun q : ℝ × ℝ => mk2 q.1 q.2) := by
    have h : (fun q : ℝ × ℝ => mk2 q.1 q.2) = fun q => q.1 • e2 0 + q.2 • e2 1 := by
      funext q; ext i
      fin_cases i <;> simp [mk2, e2_apply_00, e2_apply_01, e2_apply_10, e2_apply_11]
    rw [h]; fun_prop
  exact Real.continuous_exp.comp (continuous_const.mul (hμ.comp hmk2))

private lemma smNormSq_le_time_avg_of_pt {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {μ : R2 → ℝ} (hμ : Continuous μ) {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    {w h : R3 → ℝ} (hw : Continuous w) (hh : Continuous h)
    (hpt : ∀ p : R3, |p 0| ≤ L / 2 → |p 1| ≤ L / 2 →
      w p ^ 2 ≤ T * ∫ t in (0 : ℝ)..T, h (geodesicFlow2D hM hK t p)) :
    smNormSq L μ w ≤ T * ∫ t in (0 : ℝ)..T,
      smInner L μ (fun p => h (geodesicFlow2D hM hK t p)) (fun _ => 1) := by
  have hmk3_c := continuous_mk3_triple
  have hE_c := continuous_exp_two_mu_pair hμ
  let G : ℝ → ℝ → ℝ → ℝ → ℝ := fun t x y θ =>
    h (geodesicFlow2D hM hK t (mk3 x y θ)) * Real.exp (2 * μ (mk2 x y))
  have hGc_all : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => G q.2 q.1.1.1 q.1.1.2 q.1.2) := by
    have hfl : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
        geodesicFlow2D hM hK q.2 (mk3 q.1.1.1 q.1.1.2 q.1.2)) :=
      (odeGlobalFlow_continuous hM hK).comp
        ((hmk3_c.comp continuous_fst).prodMk continuous_snd)
    exact (hh.comp hfl).mul (hE_c.comp (continuous_fst.comp continuous_fst))
  have hL_le : -L / 2 ≤ L / 2 := by linarith
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hw_c3 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      w (mk3 q.1.1 q.1.2 q.2) * w (mk3 q.1.1 q.1.2 q.2) * Real.exp (2 * μ (mk2 q.1.1 q.1.2))) :=
    ((hw.comp hmk3_c).mul (hw.comp hmk3_c)).mul (hE_c.comp continuous_fst)
  have hwy_c : Continuous (fun q : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi,
      w (mk3 q.1 q.2 θ) * w (mk3 q.1 q.2 θ) * Real.exp (2 * μ (mk2 q.1 q.2))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hw_c3 (-Real.pi) Real.pi
  have hwx_c : Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
      w (mk3 x y θ) * w (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hwy_c (-L / 2) (L / 2)
  have hGt_c : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      T * ∫ t in (0 : ℝ)..T, G t q.1.1 q.1.2 q.2) :=
    continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hGc_all 0 T)
  have hGy_c : Continuous (fun q : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi,
      T * ∫ t in (0 : ℝ)..T, G t q.1 q.2 θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hGt_c (-Real.pi) Real.pi
  have hGx_c : Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
      T * ∫ t in (0 : ℝ)..T, G t x y θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hGy_c (-L / 2) (L / 2)
  have hstep1 : smNormSq L μ w ≤
      ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        T * ∫ t in (0 : ℝ)..T, G t x y θ := by
    unfold smNormSq smInner
    refine intervalIntegral.integral_mono_on hL_le (hwx_c.intervalIntegrable _ _)
      (hGx_c.intervalIntegrable _ _) fun x hx => ?_
    refine intervalIntegral.integral_mono_on hL_le
      ((hwy_c.comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable _ _)
      ((hGy_c.comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable _ _)
      fun y hy => ?_
    refine intervalIntegral.integral_mono_on hpi_le
      ((hw_c3.comp ((continuous_const (y := (x, y))).prodMk continuous_id)).intervalIntegrable _ _)
      ((hGt_c.comp ((continuous_const (y := (x, y))).prodMk continuous_id)).intervalIntegrable _ _)
      fun θ _ => ?_
    dsimp only [G]
    have hx_abs : |(mk3 x y θ) 0| ≤ L / 2 := by
      simp only [mk3_apply_0]; exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    have hy_abs : |(mk3 x y θ) 1| ≤ L / 2 := by
      simp only [mk3_apply_1]; exact abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
    have hmul := mul_le_mul_of_nonneg_right (hpt (mk3 x y θ) hx_abs hy_abs)
      (Real.exp_pos (2 * μ (mk2 x y))).le
    rw [intervalIntegral.integral_mul_const, ← sq]
    linarith
  have hswap_all : (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        T * ∫ t in (0 : ℝ)..T, G t x y θ) =
      T * ∫ t in (0 : ℝ)..T,
        smInner L μ (fun p => h (geodesicFlow2D hM hK t p)) (fun _ => 1) := by
    simp_rw [intervalIntegral.integral_const_mul]
    congr 1
    rw [quad_integral_swap_time hL hT hGc_all]
    refine intervalIntegral.integral_congr fun t _ => ?_
    unfold smInner; dsimp only [G]
    refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ =>
      intervalIntegral.integral_congr fun θ _ => by ring
  rwa [hswap_all] at hstep1

private lemma smInner_flow_le_big_box {L R : ℝ} (hL : 0 < L) (hLR : L < R)
    {μ : R2 → ℝ} (hμ : Continuous μ) {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    {h : R3 → ℝ} (hh : Continuous h) (hh_nn : ∀ p, 0 ≤ h p) (t : ℝ) :
    smInner L μ (fun p => h (geodesicFlow2D hM hK t p)) (fun _ => 1) ≤
      smInner R μ (fun p => h (geodesicFlow2D hM hK t p)) (fun _ => 1) := by
  let G : ℝ → ℝ → ℝ → ℝ := fun x y θ =>
    h (geodesicFlow2D hM hK t (mk3 x y θ)) * Real.exp (2 * μ (mk2 x y))
  have hGc : Continuous (fun q : (ℝ × ℝ) × ℝ => G q.1.1 q.1.2 q.2) := by
    have hfl : Continuous (fun q : (ℝ × ℝ) × ℝ =>
        geodesicFlow2D hM hK t (mk3 q.1.1 q.1.2 q.2)) :=
      (odeGlobalFlow_continuous hM hK).comp
        (continuous_mk3_triple.prodMk (continuous_const (y := t)))
    exact (hh.comp hfl).mul ((continuous_exp_two_mu_pair hμ).comp continuous_fst)
  have hrwL : smInner L μ (fun p => h (geodesicFlow2D hM hK t p)) (fun _ => 1) =
      ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
        ∫ θ in (-Real.pi)..Real.pi, G x y θ := by
    unfold smInner; dsimp only [G]
    refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ =>
      intervalIntegral.integral_congr fun θ _ => by ring
  have hrwR : smInner R μ (fun p => h (geodesicFlow2D hM hK t p)) (fun _ => 1) =
      ∫ x in (-R / 2)..(R / 2), ∫ y in (-R / 2)..(R / 2),
        ∫ θ in (-Real.pi)..Real.pi, G x y θ := by
    unfold smInner; dsimp only [G]
    refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ =>
      intervalIntegral.integral_congr fun θ _ => by ring
  rw [hrwL, hrwR]
  exact triple_integral_mono_box hL hLR hGc fun x y θ =>
    mul_nonneg (hh_nn _) (Real.exp_pos _).le

private lemma continuous_smInner_flow_one {L : ℝ}
    {μ : R2 → ℝ} (hμ : Continuous μ) {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    {h : R3 → ℝ} (hh : Continuous h) :
    Continuous (fun t : ℝ =>
      smInner L μ (fun p => h (geodesicFlow2D hM hK t p)) (fun _ => 1)) := by
  let G : ℝ → ℝ → ℝ → ℝ → ℝ := fun t x y θ =>
    h (geodesicFlow2D hM hK t (mk3 x y θ)) * Real.exp (2 * μ (mk2 x y))
  have harg : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => G q.1.1.1 q.1.1.2 q.1.2 q.2) := by
    have hmk : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => mk3 q.1.1.2 q.1.2 q.2) :=
      continuous_mk3_triple.comp
        (((continuous_snd.comp continuous_fst).comp continuous_fst).prodMk
          (continuous_snd.comp continuous_fst) |>.prodMk continuous_snd)
    have ht : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.1.1) :=
      (continuous_fst.comp continuous_fst).comp continuous_fst
    have hfl : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
        geodesicFlow2D hM hK q.1.1.1 (mk3 q.1.1.2 q.1.2 q.2)) :=
      (odeGlobalFlow_continuous hM hK).comp (hmk.prodMk ht)
    have hE : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => Real.exp (2 * μ (mk2 q.1.1.2 q.1.2))) :=
      (continuous_exp_two_mu_pair hμ).comp
        (((continuous_snd.comp continuous_fst).comp continuous_fst).prodMk
          (continuous_snd.comp continuous_fst))
    exact (hh.comp hfl).mul hE
  have hrw : (fun t : ℝ => smInner L μ (fun p => h (geodesicFlow2D hM hK t p)) (fun _ => 1)) =
      fun t => ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
        ∫ θ in (-Real.pi)..Real.pi, G t x y θ := by
    funext t; unfold smInner; dsimp only [G]
    refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ =>
      intervalIntegral.integral_congr fun θ _ => by ring
  rw [hrw]
  have hc1 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      ∫ θ in (-Real.pi)..Real.pi, G q.1.1 q.1.2 q.2 θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      harg (-Real.pi) Real.pi
  have hc2 : Continuous (fun q : ℝ × ℝ =>
      ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi, G q.1 q.2 y θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hc1 (-L / 2) (L / 2)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc2 (-L / 2) (L / 2)

/-- **Automatic Geodesic-Flow Poincaré Inequality (`D = √2 * T`):**
For ANY `C²`, `2π`-periodic function `w : R3 → ℝ` vanishing outside `(-L/2, L/2)² × ℝ`,
`smNormSq L μ w ≤ ((Real.sqrt 2 * T) ^ 2 / 2) * smNormSq L μ (vfX μ w)`!
Eliminates both `hpoinU` and `hpoinV` from `dksu_curved_anisotropic_calderon_3D_uniqueness`! -/
theorem geodesic_flow_poincare_2D {L T : ℝ} (hL : 0 < L)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ) {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW_c1 : IsBoundedContDiff 1 (geodesicVecField μ))
    (hesc : HasUniformEscapeTime L T hM hK)
    {w : R3 → ℝ} (hw : ContDiff ℝ 2 w)
    (hw_per : ∀ p : R3, w (p + mk3 0 0 (2 * Real.pi)) = w p)
    (hw_supp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → w p = 0) :
    smNormSq L μ w ≤ ((Real.sqrt 2 * T) ^ 2 / 2) * smNormSq L μ (vfX μ w) := by
  have hT : 0 < T := hesc.1
  have hcoeff : (Real.sqrt 2 * T) ^ 2 / 2 = T ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  rw [hcoeff]
  let h : R3 → ℝ := fun p => vfX μ w p ^ 2
  have hXw_c1 : ContDiff ℝ 1 (vfX μ w) := by
    have hfn : vfX μ w = fun p => fderiv ℝ w p (geodesicVecField μ p) :=
      funext fun p => (fderiv_geodesicVecField_eq_vfX p).symm
    rw [hfn]
    have hw' : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) w := hw
    have hfd : ContDiff ℝ (1 : ℕ) (fderiv ℝ w) := (contDiff_succ_iff_fderiv.mp hw').2.2
    exact hfd.clm_apply hW_c1.1
  have hh_c1 : ContDiff ℝ 1 h := hXw_c1.pow 2
  have hh_per : ∀ p : R3, h (p + mk3 0 0 (2 * Real.pi)) = h p := fun p => by
    have hshift : (fun q : R3 => w (q + mk3 0 0 (2 * Real.pi))) = w := funext hw_per
    have hfd : fderiv ℝ w (p + mk3 0 0 (2 * Real.pi)) = fderiv ℝ w p := by
      have h1 : fderiv ℝ (fun q : R3 => w (q + mk3 0 0 (2 * Real.pi))) p =
          fderiv ℝ w (p + mk3 0 0 (2 * Real.pi)) :=
        ((hw.differentiable (by norm_num) _).hasFDerivAt.comp p
          ((hasFDerivAt_id p).add_const (mk3 0 0 (2 * Real.pi)))).fderiv
      rw [hshift] at h1; exact h1.symm
    dsimp only [h]
    rw [← fderiv_geodesicVecField_eq_vfX, ← fderiv_geodesicVecField_eq_vfX,
      hfd, geodesicVecField_periodic]
  have hh_supp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → h p = 0 :=
    vfX_sq_supp_of_supp hh_c1.continuous hw_supp
  have hpt : ∀ p : R3, |p 0| ≤ L / 2 → |p 1| ≤ L / 2 →
      w p ^ 2 ≤ T * ∫ t in (0 : ℝ)..T, h (geodesicFlow2D hM hK t p) := fun p hp0 hp1 => by
    have hd : ∀ t : ℝ, HasDerivAt (fun s => w (geodesicFlow2D hM hK s p))
        (vfX μ w (geodesicFlow2D hM hK t p)) t := fun t => by
      rw [← fderiv_geodesicVecField_eq_vfX]
      exact (hw.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
        (odeGlobalFlow_hasDerivAt hM hK p t)
    have hcont : Continuous (fun t : ℝ => vfX μ w (geodesicFlow2D hM hK t p)) :=
      hXw_c1.continuous.comp
        ((odeGlobalFlow_continuous hM hK).comp (continuous_const.prodMk continuous_id))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd t) (hcont.intervalIntegrable 0 T)
    have hwT : w (geodesicFlow2D hM hK T p) = 0 :=
      hw_supp _ (hesc.2 p (by linarith) (by linarith) T (by rw [abs_of_pos hT]))
    rw [hwT, geodesicFlow2D, odeGlobalFlow_zero, zero_sub] at hftc
    have hsq : w p ^ 2 = (∫ t in (0 : ℝ)..T, vfX μ w (geodesicFlow2D hM hK t p)) ^ 2 := by
      rw [hftc]; ring
    rw [hsq]
    exact sq_intervalIntegral_le_mul_sq hT hcont
  have hstep1 := smNormSq_le_time_avg_of_pt hL hT hμ.continuous hM hK
    hw.continuous hh_c1.continuous hpt
  set R : ℝ := L + 2 * (M : ℝ) * T + 2
  have hR_gt : L < R := by
    have hMT : 0 ≤ 2 * (M : ℝ) * T := by positivity
    dsimp only [R]; linarith
  have hsm_eq : smInner L μ h (fun _ => 1) = smNormSq L μ (vfX μ w) := by
    unfold smNormSq smInner; dsimp only [h]
    refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ =>
      intervalIntegral.integral_congr fun θ _ => by ring
  have hsm_le : ∀ t ∈ Set.Icc (0 : ℝ) T,
      smInner L μ (fun p => h (geodesicFlow2D hM hK t p)) (fun _ => 1) ≤
        smNormSq L μ (vfX μ w) := fun t ht => by
    have hinv := liouville_flow_invariance_2D hL hT hμ hM hK hW_c1 hh_c1 hh_per hh_supp ht.1 ht.2
    rw [← hsm_eq, ← hinv]
    exact smInner_flow_le_big_box hL hR_gt hμ.continuous hM hK hh_c1.continuous
      (fun p => sq_nonneg _) t
  have hI_cont := continuous_smInner_flow_one (L := L) hμ.continuous hM hK hh_c1.continuous
  have hint_le : ∫ t in (0 : ℝ)..T,
        smInner L μ (fun p => h (geodesicFlow2D hM hK t p)) (fun _ => 1) ≤
      T * smNormSq L μ (vfX μ w) := by
    have hconst : T * smNormSq L μ (vfX μ w) =
        ∫ _t in (0 : ℝ)..T, smNormSq L μ (vfX μ w) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [hconst]
    exact intervalIntegral.integral_mono_on hT.le (hI_cont.intervalIntegrable 0 T)
      intervalIntegrable_const hsm_le
  calc smNormSq L μ w
      ≤ T * ∫ t in (0 : ℝ)..T,
          smInner L μ (fun p => h (geodesicFlow2D hM hK t p)) (fun _ => 1) := hstep1
    _ ≤ T * (T * smNormSq L μ (vfX μ w)) := mul_le_mul_of_nonneg_left hint_le hT.le
    _ = T ^ 2 * smNormSq L μ (vfX μ w) := by ring

end GeodesicFlowPoincare2D

/-! ## Section 4: Non-Vacuous Curved DKSU Uniqueness, Strictly Curved Witness & Capstone -/

section NonVacuousCurvedDKSU

private lemma contDiff_dirDeriv_of_succ_C {n : ℕ} (j : Fin 3) {f : R3 → ℂ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) :
    ContDiff ℝ (n : ℕ) (dirDeriv b3 j f) := by
  have hf1 : ContDiff ℝ (n : ℕ) (fderiv ℝ f) := (contDiff_succ_iff_fderiv.mp hf).2.2
  exact (ContinuousLinearMap.apply ℝ ℂ (b3 j)).contDiff.comp hf1

private lemma contDiff_ctaPotential_three {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    {c : R3 → ℝ} (hc : ContDiff ℝ 5 c) (hcpos : ∀ x, 0 < c x) :
    ContDiff ℝ 3 (ctaPotential μ c) := by
  have hsqrt : ContDiff ℝ 5 (realCondSqrt c) := by
    have hr : ContDiff ℝ 5 (fun x => Real.sqrt (c x)) := hc.sqrt (fun x => (hcpos x).ne')
    exact Complex.ofRealCLM.contDiff.comp hr
  have h00 : ContDiff ℝ 3 (dirDeriv b3 0 (dirDeriv b3 0 (realCondSqrt c))) :=
    contDiff_dirDeriv_of_succ_C (n := 3) 0 (contDiff_dirDeriv_of_succ_C (n := 4) 0 hsqrt)
  have h11 : ContDiff ℝ 3 (dirDeriv b3 1 (dirDeriv b3 1 (realCondSqrt c))) :=
    contDiff_dirDeriv_of_succ_C (n := 3) 1 (contDiff_dirDeriv_of_succ_C (n := 4) 1 hsqrt)
  have h22 : ContDiff ℝ 3 (dirDeriv b3 2 (dirDeriv b3 2 (realCondSqrt c))) :=
    contDiff_dirDeriv_of_succ_C (n := 3) 2 (contDiff_dirDeriv_of_succ_C (n := 4) 2 hsqrt)
  have hexp : ContDiff ℝ 3 (fun x : R3 => ((Real.exp (-2 * μ (yz2 x)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.mul (hμ.comp (contDiff_yz2.of_le le_top))).exp)
  have hlap : ContDiff ℝ 3 (ctaLaplacian μ (realCondSqrt c)) :=
    h00.add (hexp.mul (h11.add h22))
  have hsinv : ContDiff ℝ 3 (fun x => (realCondSqrt c x)⁻¹) := by
    rw [contDiff_iff_contDiffAt]; intro x
    exact (contDiffAt_inv ℝ (realCondSqrt_ne_zero hcpos x)).comp x
      ((hsqrt.of_le (by norm_num)).contDiffAt)
  have heq : ctaPotential μ c = fun x => ctaLaplacian μ (realCondSqrt c) x * (realCondSqrt c x)⁻¹ :=
    funext fun x => by unfold ctaPotential; exact div_eq_mul_inv _ _
  rw [heq]
  exact hlap.mul hsinv

/-- **MAIN THEOREM — Non-Vacuous Weak `H¹(Q_L)` Curved DKSU 3D Anisotropic Calderón Uniqueness:**
On a curved 3D CTA manifold `g = dx₀² + e^{2 μ(x₁, x₂)} (dx₁² + dx₂²)` with non-positive
transversal Gaussian curvature `K = -e^{-2μ} Δμ ≤ 0` and regular geodesic flow (`hW_c3`, `hconv`,
`hesc`):
if two positive `C⁵` conformal factors `c₁, c₂` agree on the transversal exterior
`{x | L/2 < |x₁| ∨ L/2 < |x₂|}` (NO assumption on the endcap faces `x₀ = ±L/2`!), satisfy
uniform ellipticity and **equal weak `H¹(Q_L)` conormal DtN maps** (`HasEqualWeakH1AnisoDtN`),
and have vanishing attenuated geodesic X-ray integrals
`∫_{-T}^T e^{λ t} (partialFourierX0 L (q₁ - q₂) λ) (γ(t)) dt = 0` for all `|λ| < 1 / T`,
then **`c₁(x) = c₂(x)` identically for EVERY `x ∈ Q_L`**!

Eliminates ALL FOUR prior hypotheses from `dksu_curved_anisotropic_calderon_3D_uniqueness`:
1. ZERO `C²` Dirichlet solvability assumption on the cube,
2. ZERO `hbdry` assumption (all 6 faces are recovered directly from `HasEqualWeakH1AnisoDtN`),
3. ZERO assumed `IsPestovAdmissible` transport solution `u` (constructed from vanishing X-ray data),
4. ZERO assumed geodesic-flow Poincaré inequalities `hpoinU`/`hpoinV` (proved with `D = √2 T`). -/
theorem nonvacuous_dksu_curved_anisotropic_calderon_3D_H1 {L T c_min C_max : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK_curv : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW_c3 : IsBoundedContDiff 3 (geodesicVecField μ))
    (hconv : IsGeodesicallyConvexSquare (L / 2) hM hK)
    (hesc : HasUniformEscapeTime L T hM hK)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 5 c₁) (hc₂ : ContDiff ℝ 5 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hext_trans : ∀ x : R3, (L / 2 < |x 1| ∨ L / 2 < |x 2|) → c₁ x = c₂ x)
    (hE₁ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₁))
    (hE₂ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₂))
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min
      (fun i k => (contDiff_ctaAnisoMatR (n := 0) (contDiff_zero.mpr hμ.continuous)
        (contDiff_zero.mpr hc₁.continuous) i k).continuous)
      (fun i k => (contDiff_ctaAnisoMatR (n := 0) (contDiff_zero.mpr hμ.continuous)
        (contDiff_zero.mpr hc₂.continuous) i k).continuous)
      hE₁ hE₂)
    (hxray : ∀ lam : ℝ, |lam| < 1 / T → ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
      ∫ t in (-T)..T, ((Real.exp (lam * t) : ℝ) : ℂ) *
        partialFourierX0 L (fun x => ctaPotential μ c₁ x - ctaPotential μ c₂ x) lam
          (xy2 (geodesicFlow2D hM hK t p)) = 0) :
    ∀ x ∈ boxSetND b3 L, c₁ x = c₂ x := by
  have hT : 0 < T := hesc.1
  -- Step 1: Recover c₁ = c₂ on ALL 6 faces of ∂Q_L directly from HasEqualWeakH1AnisoDtN!
  have hbdry := (cta_bdry_value_determination_3D_H1 hL hc_min
    (hμ.of_le (by norm_num)) (hc₁.of_le (by norm_num)) (hc₂.of_le (by norm_num))
    hc₁pos hc₂pos hE₁ hE₂ hdtn).2
  -- Step 2: Regularity & transversal support of dq = ctaPotential μ c₁ - ctaPotential μ c₂
  let dq : R3 → ℂ := fun x => ctaPotential μ c₁ x - ctaPotential μ c₂ x
  have hdq_c3 : ContDiff ℝ 3 dq :=
    (contDiff_ctaPotential_three hμ hc₁ hc₁pos).sub (contDiff_ctaPotential_three hμ hc₂ hc₂pos)
  have hdq_out : ∀ x : R3, ¬ (|x 1| < L / 2 ∧ |x 2| < L / 2) → dq x = 0 := by
    have hopen : ∀ z : R3, (L / 2 < |z 1| ∨ L / 2 < |z 2|) → dq z = 0 := fun z hz => by
      let U : Set R3 := {w : R3 | L / 2 < |w 1| ∨ L / 2 < |w 2|}
      have hU : IsOpen U :=
        (isOpen_lt continuous_const
          (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).union
        (isOpen_lt continuous_const
          (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
      have hev_c : c₁ =ᶠ[𝓝 z] c₂ := Filter.eventually_of_mem (hU.mem_nhds hz) hext_trans
      have hev_s : realCondSqrt c₁ =ᶠ[𝓝 z] realCondSqrt c₂ :=
        hev_c.mono fun w hw => by simp [realCondSqrt, hw]
      have hdir_ev : ∀ j : Fin 3, dirDeriv b3 j (realCondSqrt c₁) =ᶠ[𝓝 z]
          dirDeriv b3 j (realCondSqrt c₂) := fun j =>
        hev_s.eventuallyEq_nhds.mono fun w hw => by unfold dirDeriv; rw [hw.fderiv_eq]
      have hdir2 : ∀ j : Fin 3, dirDeriv b3 j (dirDeriv b3 j (realCondSqrt c₁)) z =
          dirDeriv b3 j (dirDeriv b3 j (realCondSqrt c₂)) z := fun j => by
        change fderiv ℝ (dirDeriv b3 j (realCondSqrt c₁)) z (b3 j) =
          fderiv ℝ (dirDeriv b3 j (realCondSqrt c₂)) z (b3 j)
        rw [(hdir_ev j).fderiv_eq]
      dsimp only [dq]; unfold ctaPotential ctaLaplacian
      rw [hdir2 0, hdir2 1, hdir2 2, hev_s.eq_of_nhds, sub_self]
    intro x hx
    rw [not_and_or, not_lt, not_lt] at hx
    let xₙ : ℕ → R3 := fun n =>
      let δ : ℝ := 1 / ((n : ℝ) + 1)
      mk3 (x 0)
        (if L / 2 ≤ |x 1| then (if 0 ≤ x 1 then x 1 + δ else x 1 - δ) else x 1)
        (if L / 2 ≤ |x 2| then (if 0 ≤ x 2 then x 2 + δ else x 2 - δ) else x 2)
    have hxₙ_out : ∀ n : ℕ, L / 2 < |(xₙ n) 1| ∨ L / 2 < |(xₙ n) 2| := fun n => by
      have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rcases hx with h1 | h2
      · left; simp only [xₙ, mk3_apply_1, h1, ↓reduceIte]
        split_ifs with hsign
        · rw [abs_of_nonneg (by linarith)]; rw [abs_of_nonneg hsign] at h1; linarith
        · push Not at hsign
          rw [abs_of_neg (by linarith)]; rw [abs_of_neg hsign] at h1; linarith
      · right; simp only [xₙ, mk3_apply_2, h2, ↓reduceIte]
        split_ifs with hsign
        · rw [abs_of_nonneg (by linarith)]; rw [abs_of_nonneg hsign] at h2; linarith
        · push Not at hsign
          rw [abs_of_neg (by linarith)]; rw [abs_of_neg hsign] at h2; linarith
    have hxₙ_tend : Tendsto xₙ atTop (𝓝 x) := by
      have hδ0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine tendsto_R3_of_coords ?_ ?_ ?_
      · simp only [xₙ, mk3_apply_0]; exact tendsto_const_nhds
      · simp only [xₙ, mk3_apply_1]
        split_ifs
        · simpa using tendsto_const_nhds.add hδ0
        · simpa using tendsto_const_nhds.sub hδ0
        · exact tendsto_const_nhds
      · simp only [xₙ, mk3_apply_2]
        split_ifs
        · simpa using tendsto_const_nhds.add hδ0
        · simpa using tendsto_const_nhds.sub hδ0
        · exact tendsto_const_nhds
    exact tendsto_nhds_unique (hdq_c3.continuous.continuousAt.tendsto.comp hxₙ_tend)
      (tendsto_const_nhds.congr fun n => (hopen (xₙ n) (hxₙ_out n)).symm)
  -- Step 3: Build transport solutions + automatic geodesic-flow Poincaré for |λ| < 1 / T!
  have hW_c1 : IsBoundedContDiff 1 (geodesicVecField μ) :=
    ⟨hW_c3.1.of_le (by norm_num), fun k hk => hW_c3.2 k (hk.trans (by norm_num))⟩
  have hpot_trans : ∀ lam : ℝ, |lam| < 1 / T →
      (∃ u_re : R3 → ℝ, ContDiff ℝ 3 u_re ∧ IsPestovAdmissible L u_re ∧
        smNormSq L μ (vfV u_re) ≤ ((Real.sqrt 2 * T) ^ 2 / 2) * smNormSq L μ (vfX μ (vfV u_re)) ∧
        smNormSq L μ u_re ≤ ((Real.sqrt 2 * T) ^ 2 / 2) * smNormSq L μ (vfX μ u_re) ∧
        ∀ p : R3, vfX μ u_re p + lam * u_re p = -(partialFourierX0 L dq lam (xy2 p)).re) ∧
      (∃ u_im : R3 → ℝ, ContDiff ℝ 3 u_im ∧ IsPestovAdmissible L u_im ∧
        smNormSq L μ (vfV u_im) ≤ ((Real.sqrt 2 * T) ^ 2 / 2) * smNormSq L μ (vfX μ (vfV u_im)) ∧
        smNormSq L μ u_im ≤ ((Real.sqrt 2 * T) ^ 2 / 2) * smNormSq L μ (vfX μ u_im) ∧
        ∀ p : R3, vfX μ u_im p + lam * u_im p = -(partialFourierX0 L dq lam (xy2 p)).im) := by
    intro lam hlam
    -- partialFourierX0 L dq lam is ContDiff ℝ 3 on R2
    have hpf_c3 : ContDiff ℝ 3 (fun y : R2 => partialFourierX0 L dq lam y) := by
      have harg : ContDiff ℝ 3 (fun q : R2 × ℝ =>
          Complex.exp (Complex.I * ((lam * q.2 : ℝ) : ℂ)) * dq (mk3 q.2 (q.1 0) (q.1 1))) := by
        have hmk : ContDiff ℝ 3 (fun q : R2 × ℝ => mk3 q.2 (q.1 0) (q.1 1)) := by
          have heq : (fun q : R2 × ℝ => mk3 q.2 (q.1 0) (q.1 1)) =
              fun q => q.2 • b3 0 + q.1 0 • b3 1 + q.1 1 • b3 2 := by
            funext q; ext i; fin_cases i <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]
          rw [heq]
          exact ((contDiff_snd.smul contDiff_const).add
            (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp
              contDiff_fst).smul contDiff_const)).add
            (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp
              contDiff_fst).smul contDiff_const)
        have hexp : ContDiff ℝ 3 (fun q : R2 × ℝ =>
            Complex.exp (Complex.I * ((lam * q.2 : ℝ) : ℂ))) :=
          (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
            (contDiff_const.mul contDiff_snd))).cexp
        exact hexp.mul (hdq_c3.comp hmk)
      exact harg.parametric_intervalIntegral
    have hpf_supp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) →
        partialFourierX0 L dq lam (xy2 p) = 0 := fun p hp => by
      unfold partialFourierX0
      refine (intervalIntegral.integral_congr fun x₀ _ => ?_).trans intervalIntegral.integral_zero
      rw [hdq_out (mk3 x₀ (xy2 p 0) (xy2 p 1)) (by simpa [mk3, xy2] using hp), mul_zero]
    -- Helper: lift any linear projection (re or im) through flow-integral passage + Poincaré
    have hbuild : ∀ (proj : ℂ →L[ℝ] ℝ),
        ∃ u : R3 → ℝ, ContDiff ℝ 3 u ∧ IsPestovAdmissible L u ∧
          smNormSq L μ (vfV u) ≤ ((Real.sqrt 2 * T) ^ 2 / 2) * smNormSq L μ (vfX μ (vfV u)) ∧
          smNormSq L μ u ≤ ((Real.sqrt 2 * T) ^ 2 / 2) * smNormSq L μ (vfX μ u) ∧
          ∀ p : R3, vfX μ u p + lam * u p = -proj (partialFourierX0 L dq lam (xy2 p)) := by
      intro proj
      let F : R3 → ℝ := fun p => proj (partialFourierX0 L dq lam (xy2 p))
      have hF : ContDiff ℝ 3 F := proj.contDiff.comp (hpf_c3.comp (contDiff_xy2.of_le le_top))
      have hF_per : ∀ p : R3, F (p + mk3 0 0 (2 * Real.pi)) = F p := fun p => by
        dsimp only [F]; congr 2; ext i; fin_cases i <;> simp [xy2, mk2, mk3]
      have hF_supp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → F p = 0 := fun p hp => by
        dsimp only [F]; rw [hpf_supp p hp, map_zero]
      have hFxray : ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
          ∫ t in (-T)..T, Real.exp (lam * t) * F (geodesicFlow2D hM hK t p) = 0 := by
        intro p hp0 hp1
        have hC := hxray lam hlam p hp0 hp1
        have hcontC : Continuous (fun t : ℝ => ((Real.exp (lam * t) : ℝ) : ℂ) *
            partialFourierX0 L dq lam (xy2 (geodesicFlow2D hM hK t p))) :=
          (Complex.continuous_ofReal.comp
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
            ((hpf_c3.continuous.comp contDiff_xy2.continuous).comp
              ((odeGlobalFlow_continuous hM hK).comp (continuous_const.prodMk continuous_id)))
        have hcomm := proj.intervalIntegral_comp_comm
          (hcontC.intervalIntegrable (μ := volume) (-T) T)
        rw [hC, map_zero] at hcomm
        have hfun : (fun t : ℝ => proj (((Real.exp (lam * t) : ℝ) : ℂ) *
              partialFourierX0 L dq lam (xy2 (geodesicFlow2D hM hK t p)))) =
            fun t : ℝ => Real.exp (lam * t) * F (geodesicFlow2D hM hK t p) := by
          funext t; dsimp only [F]
          have : ((Real.exp (lam * t) : ℝ) : ℂ) *
              partialFourierX0 L dq lam (xy2 (geodesicFlow2D hM hK t p)) =
            (Real.exp (lam * t)) •
              partialFourierX0 L dq lam (xy2 (geodesicFlow2D hM hK t p)) := by
            rw [Complex.real_smul]
          rw [this, map_smul, smul_eq_mul]
        rwa [hfun] at hcomm
      obtain ⟨u, hu, hadm, hu_supp, htrans⟩ :=
        attenuated_geodesic_flow_transport_solution_of_vanishing_xray hL lam hM hK hW_c3 hconv hesc
          hF hF_per hF_supp hFxray
      have hu_per : ∀ p : R3, u (p + mk3 0 0 (2 * Real.pi)) = u p := fun p => by
        have hp : p = mk3 (p 0) (p 1) (p 2) := by ext i; fin_cases i <;> simp [mk3]
        have hpa : p + mk3 0 0 (2 * Real.pi) = mk3 (p 0) (p 1) (p 2 + 2 * Real.pi) := by
          ext i; fin_cases i <;> simp [mk3]
        rw [hpa, hadm.1, ← hp]
      have hpoinU := geodesic_flow_poincare_2D hL (hμ.of_le (by norm_num)) hM hK hW_c1 hesc
        (hu.of_le (by norm_num)) hu_per hu_supp
      -- For vfV u: ContDiff ℝ 2, 2π-periodic, vanishes outside (-L/2, L/2)² × ℝ!
      have hu' : ContDiff ℝ ((2 : ℕ) + 1 : ℕ) u := hu
      have hVu_c2 : ContDiff ℝ 2 (vfV u) :=
        (ContinuousLinearMap.apply ℝ ℝ (b3 2)).contDiff.comp
          (contDiff_succ_iff_fderiv.mp hu').2.2
      have hVu_per : ∀ p : R3, vfV u (p + mk3 0 0 (2 * Real.pi)) = vfV u p := fun p => by
        have hshift : (fun q : R3 => u (q + mk3 0 0 (2 * Real.pi))) = u := funext hu_per
        have hfd : fderiv ℝ u (p + mk3 0 0 (2 * Real.pi)) = fderiv ℝ u p := by
          have h1 : fderiv ℝ (fun q : R3 => u (q + mk3 0 0 (2 * Real.pi))) p =
              fderiv ℝ u (p + mk3 0 0 (2 * Real.pi)) :=
            ((hu.differentiable (by norm_num) _).hasFDerivAt.comp p
              ((hasFDerivAt_id p).add_const (mk3 0 0 (2 * Real.pi)))).fderiv
          rw [hshift] at h1; exact h1.symm
        unfold vfV dR; rw [hfd]
      have hVu_supp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → vfV u p = 0 := fun p hp => by
        have hline0 : (fun t : ℝ => u (p + t • b3 2)) = fun _ => 0 := funext fun t =>
          hu_supp (p + t • b3 2) (by simpa [b3, EuclideanSpace.basisFun_apply] using hp)
        have hd1 : HasDerivAt (fun t : ℝ => u (p + t • b3 2)) (vfV u p) 0 := by
          have hl : HasDerivAt (fun t : ℝ => p + t • b3 2) (b3 2) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 2)).const_add p
          have hfd : HasFDerivAt u (fderiv ℝ u p) (p + (0 : ℝ) • b3 2) := by
            simpa using (hu.differentiable (by norm_num) p).hasFDerivAt
          exact hfd.comp_hasDerivAt 0 hl
        have hd2 : HasDerivAt (fun t : ℝ => u (p + t • b3 2)) 0 0 := by
          rw [hline0]; exact hasDerivAt_const 0 0
        exact hd1.unique hd2
      have hpoinV := geodesic_flow_poincare_2D hL (hμ.of_le (by norm_num)) hM hK hW_c1 hesc
        hVu_c2 hVu_per hVu_supp
      exact ⟨u, hu, hadm, hpoinV, hpoinU, htrans⟩
    exact ⟨hbuild Complex.reCLM, hbuild Complex.imCLM⟩
  -- Step 4: Invoke dksu_curved_anisotropic_calderon_3D_uniqueness with ε = 1 / T, D = √2 T!
  have hεD : (1 / T) ^ 2 * (Real.sqrt 2 * T) ^ 2 ≤ 2 := by
    have heq : (1 / T) ^ 2 * (Real.sqrt 2 * T) ^ 2 = 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [hT.ne']
    linarith
  exact dksu_curved_anisotropic_calderon_3D_uniqueness (D := Real.sqrt 2 * T) (ε := 1 / T)
    hL (div_pos one_pos hT) hεD hμ hK_curv
    (hc₁.of_le (by norm_num)) (hc₂.of_le (by norm_num)) hc₁pos hc₂pos hbdry hpot_trans

/-! ### Globally Bounded Strictly Negatively Curved Conformal Factor & Non-Vacuity Witness -/

/-- Globally bounded smooth conformal factor `μ_ε(x, y) = -ε / (1 + x² + y²)` on `ℝ²`:
satisfies `-ε ≤ μ_ε ≤ 0` globally (yielding global uniform ellipticity of `ctaAnisoMatR μ_ε c`!),
strictly negative Gaussian curvature `K(x, y) = -4 ε e^{-2μ_ε} (1 - r²) / (1 + r²)³ < 0`
everywhere on `{x² + y² < 1}` (in particular on `[-L/2, L/2]²` for all `0 < L < √2`), strict
geodesic convexity of every square `(-a, a)²`, and uniform escape time `T = 4 L + 1`! -/
noncomputable def boundedHypConfFactor (ε : ℝ) (q : R2) : ℝ :=
  -ε / (1 + (q 0) ^ 2 + (q 1) ^ 2)

lemma boundedHypConfFactor_contDiff (ε : ℝ) : ContDiff ℝ ⊤ (boundedHypConfFactor ε) := by
  have hpos : ∀ q : R2, 1 + (q 0) ^ 2 + (q 1) ^ 2 ≠ 0 := fun q => by
    nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  exact contDiff_const.div
    ((contDiff_const.add
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.pow 2)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.pow 2))
    hpos

lemma boundedHypConfFactor_bounds {ε : ℝ} (hε : 0 ≤ ε) (q : R2) :
    -ε ≤ boundedHypConfFactor ε q ∧ boundedHypConfFactor ε q ≤ 0 := by
  have h1 : 1 ≤ 1 + (q 0) ^ 2 + (q 1) ^ 2 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  unfold boundedHypConfFactor
  constructor
  · rw [neg_div, neg_le_neg_iff]
    exact div_le_self hε h1
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

lemma d2_boundedHypConfFactor_0 (ε : ℝ) (q : R2) :
    d2 0 (boundedHypConfFactor ε) q = 2 * ε * q 0 / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2 := by
  have hpos : 0 < 1 + (q 0) ^ 2 + (q 1) ^ 2 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  have hline : HasDerivAt (fun t : ℝ => boundedHypConfFactor ε (q + t • e2 0))
      (2 * ε * q 0 / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2) 0 := by
    have heq : (fun t : ℝ => boundedHypConfFactor ε (q + t • e2 0)) =
        fun t : ℝ => -ε / (1 + (q 0 + t) ^ 2 + (q 1) ^ 2) := by
      funext t; simp [boundedHypConfFactor, e2_apply_00]
    rw [heq]
    have hden : HasDerivAt (fun t : ℝ => 1 + (q 0 + t) ^ 2 + (q 1) ^ 2) (2 * q 0) 0 := by
      have ha : HasDerivAt (fun t : ℝ => q 0 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 0)
      simpa [add_zero, pow_one, mul_one] using ((ha.pow 2).const_add 1).add_const (q 1 ^ 2)
    refine ((hasDerivAt_const (0 : ℝ) (-ε)).div hden (by simpa using hpos.ne')).congr_deriv ?_
    simp only [add_zero]; ring
  have h2 : HasDerivAt (fun t : ℝ => boundedHypConfFactor ε (q + t • e2 0))
      (d2 0 (boundedHypConfFactor ε) q) 0 := by
    have hl : HasDerivAt (fun t : ℝ => q + t • e2 0) (e2 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 0)).const_add q
    have hfd : HasFDerivAt (boundedHypConfFactor ε)
        (fderiv ℝ (boundedHypConfFactor ε) (q + (0 : ℝ) • e2 0)) (q + (0 : ℝ) • e2 0) :=
      ((boundedHypConfFactor_contDiff ε).differentiable (by simp) _).hasFDerivAt
    simpa [Function.comp_def, d2] using hfd.comp_hasDerivAt 0 hl
  exact h2.unique hline

lemma d2_boundedHypConfFactor_1 (ε : ℝ) (q : R2) :
    d2 1 (boundedHypConfFactor ε) q = 2 * ε * q 1 / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2 := by
  have hpos : 0 < 1 + (q 0) ^ 2 + (q 1) ^ 2 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  have hline : HasDerivAt (fun t : ℝ => boundedHypConfFactor ε (q + t • e2 1))
      (2 * ε * q 1 / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2) 0 := by
    have heq : (fun t : ℝ => boundedHypConfFactor ε (q + t • e2 1)) =
        fun t : ℝ => -ε / (1 + (q 0) ^ 2 + (q 1 + t) ^ 2) := by
      funext t; simp [boundedHypConfFactor, e2_apply_11]
    rw [heq]
    have hden : HasDerivAt (fun t : ℝ => 1 + (q 0) ^ 2 + (q 1 + t) ^ 2) (2 * q 1) 0 := by
      have ha : HasDerivAt (fun t : ℝ => q 1 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 1)
      simpa [add_zero, pow_one, mul_one] using (ha.pow 2).const_add (1 + q 0 ^ 2)
    refine ((hasDerivAt_const (0 : ℝ) (-ε)).div hden (by simpa using hpos.ne')).congr_deriv ?_
    simp only [add_zero]; ring
  have h2 : HasDerivAt (fun t : ℝ => boundedHypConfFactor ε (q + t • e2 1))
      (d2 1 (boundedHypConfFactor ε) q) 0 := by
    have hl : HasDerivAt (fun t : ℝ => q + t • e2 1) (e2 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 1)).const_add q
    have hfd : HasFDerivAt (boundedHypConfFactor ε)
        (fderiv ℝ (boundedHypConfFactor ε) (q + (0 : ℝ) • e2 1)) (q + (0 : ℝ) • e2 1) :=
      ((boundedHypConfFactor_contDiff ε).differentiable (by simp) _).hasFDerivAt
    simpa [Function.comp_def, d2] using hfd.comp_hasDerivAt 0 hl
  exact h2.unique hline

/-- Exact strictly negative Gaussian curvature of `boundedHypConfFactor ε` on `{x² + y² < 1}`:
`K(x, y) = -e^{-2μ_ε} * 4 ε (1 - x² - y²) / (1 + x² + y²)³ < 0`! -/
theorem gaussCurv2D_boundedHypConfFactor_neg {ε : ℝ} (hε : 0 < ε) {q : R2}
    (hq : (q 0) ^ 2 + (q 1) ^ 2 < 1) :
    gaussCurv2D (boundedHypConfFactor ε) q < 0 := by
  have hpos : 0 < 1 + (q 0) ^ 2 + (q 1) ^ 2 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  have hd00 : d2 0 (d2 0 (boundedHypConfFactor ε)) q =
      2 * ε * (1 - 3 * (q 0) ^ 2 + (q 1) ^ 2) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 3 := by
    have heq : d2 0 (boundedHypConfFactor ε) =
        fun z : R2 => 2 * ε * z 0 / (1 + (z 0) ^ 2 + (z 1) ^ 2) ^ 2 :=
      funext (d2_boundedHypConfFactor_0 ε)
    have hline : HasDerivAt (fun t : ℝ => d2 0 (boundedHypConfFactor ε) (q + t • e2 0))
        (2 * ε * (1 - 3 * (q 0) ^ 2 + (q 1) ^ 2) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 3) 0 := by
      have hfn : (fun t : ℝ => d2 0 (boundedHypConfFactor ε) (q + t • e2 0)) =
          fun t : ℝ => 2 * ε * (q 0 + t) / (1 + (q 0 + t) ^ 2 + (q 1) ^ 2) ^ 2 := by
        funext t; rw [heq]; simp [e2_apply_00]
      rw [hfn]
      have hnum : HasDerivAt (fun t : ℝ => 2 * ε * (q 0 + t)) (2 * ε) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (q 0)).const_mul (2 * ε)
      have hden0 : HasDerivAt (fun t : ℝ => 1 + (q 0 + t) ^ 2 + (q 1) ^ 2) (2 * q 0) 0 := by
        have ha : HasDerivAt (fun t : ℝ => q 0 + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 0)
        simpa [add_zero, pow_one, mul_one] using ((ha.pow 2).const_add 1).add_const (q 1 ^ 2)
      have hden : HasDerivAt (fun t : ℝ => (1 + (q 0 + t) ^ 2 + (q 1) ^ 2) ^ 2)
          (2 * (1 + (q 0) ^ 2 + (q 1) ^ 2) * (2 * q 0)) 0 := by
        have h := (hasDerivAt_pow 2 (1 + (q 0 + 0) ^ 2 + (q 1) ^ 2)).comp 0 hden0
        refine h.congr_deriv ?_; simp only [add_zero]; ring
      refine (hnum.div hden (by simpa using pow_ne_zero 2 hpos.ne')).congr_deriv ?_
      simp only [add_zero]
      field_simp [hpos.ne']; ring
    have hcd : ContDiff ℝ 1 (d2 0 (boundedHypConfFactor ε)) := by
      rw [heq]
      refine ((contDiff_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff).div
        (((contDiff_const.add
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.pow 2)).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.pow 2)).pow 2)
        (fun z => pow_ne_zero 2 (by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]))).of_le le_top
    have h2 : HasDerivAt (fun t : ℝ => d2 0 (boundedHypConfFactor ε) (q + t • e2 0))
        (d2 0 (d2 0 (boundedHypConfFactor ε)) q) 0 := by
      have hl : HasDerivAt (fun t : ℝ => q + t • e2 0) (e2 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 0)).const_add q
      have hfd : HasFDerivAt (d2 0 (boundedHypConfFactor ε))
          (fderiv ℝ (d2 0 (boundedHypConfFactor ε)) (q + (0 : ℝ) • e2 0)) (q + (0 : ℝ) • e2 0) :=
        (hcd.differentiable one_ne_zero _).hasFDerivAt
      simpa [Function.comp_def, d2] using hfd.comp_hasDerivAt 0 hl
    exact h2.unique hline
  have hd11 : d2 1 (d2 1 (boundedHypConfFactor ε)) q =
      2 * ε * (1 + (q 0) ^ 2 - 3 * (q 1) ^ 2) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 3 := by
    have heq : d2 1 (boundedHypConfFactor ε) =
        fun z : R2 => 2 * ε * z 1 / (1 + (z 0) ^ 2 + (z 1) ^ 2) ^ 2 :=
      funext (d2_boundedHypConfFactor_1 ε)
    have hline : HasDerivAt (fun t : ℝ => d2 1 (boundedHypConfFactor ε) (q + t • e2 1))
        (2 * ε * (1 + (q 0) ^ 2 - 3 * (q 1) ^ 2) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 3) 0 := by
      have hfn : (fun t : ℝ => d2 1 (boundedHypConfFactor ε) (q + t • e2 1)) =
          fun t : ℝ => 2 * ε * (q 1 + t) / (1 + (q 0) ^ 2 + (q 1 + t) ^ 2) ^ 2 := by
        funext t; rw [heq]; simp [e2_apply_11]
      rw [hfn]
      have hnum : HasDerivAt (fun t : ℝ => 2 * ε * (q 1 + t)) (2 * ε) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (q 1)).const_mul (2 * ε)
      have hden0 : HasDerivAt (fun t : ℝ => 1 + (q 0) ^ 2 + (q 1 + t) ^ 2) (2 * q 1) 0 := by
        have ha : HasDerivAt (fun t : ℝ => q 1 + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 1)
        simpa [add_zero, pow_one, mul_one] using (ha.pow 2).const_add (1 + q 0 ^ 2)
      have hden : HasDerivAt (fun t : ℝ => (1 + (q 0) ^ 2 + (q 1 + t) ^ 2) ^ 2)
          (2 * (1 + (q 0) ^ 2 + (q 1) ^ 2) * (2 * q 1)) 0 := by
        have h := (hasDerivAt_pow 2 (1 + (q 0) ^ 2 + (q 1 + 0) ^ 2)).comp 0 hden0
        refine h.congr_deriv ?_; simp only [add_zero]; ring
      refine (hnum.div hden (by simpa using pow_ne_zero 2 hpos.ne')).congr_deriv ?_
      simp only [add_zero]
      field_simp [hpos.ne']; ring
    have hcd : ContDiff ℝ 1 (d2 1 (boundedHypConfFactor ε)) := by
      rw [heq]
      refine ((contDiff_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff).div
        (((contDiff_const.add
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.pow 2)).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.pow 2)).pow 2)
        (fun z => pow_ne_zero 2 (by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]))).of_le le_top
    have h2 : HasDerivAt (fun t : ℝ => d2 1 (boundedHypConfFactor ε) (q + t • e2 1))
        (d2 1 (d2 1 (boundedHypConfFactor ε)) q) 0 := by
      have hl : HasDerivAt (fun t : ℝ => q + t • e2 1) (e2 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 1)).const_add q
      have hfd : HasFDerivAt (d2 1 (boundedHypConfFactor ε))
          (fderiv ℝ (d2 1 (boundedHypConfFactor ε)) (q + (0 : ℝ) • e2 1)) (q + (0 : ℝ) • e2 1) :=
        (hcd.differentiable one_ne_zero _).hasFDerivAt
      simpa [Function.comp_def, d2] using hfd.comp_hasDerivAt 0 hl
    exact h2.unique hline
  unfold gaussCurv2D
  rw [hd00, hd11]
  have hsum : 2 * ε * (1 - 3 * (q 0) ^ 2 + (q 1) ^ 2) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 3 +
      2 * ε * (1 + (q 0) ^ 2 - 3 * (q 1) ^ 2) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 3 =
      4 * ε * (1 - ((q 0) ^ 2 + (q 1) ^ 2)) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 3 := by ring
  rw [hsum]
  have hpos_div : 0 < 4 * ε * (1 - ((q 0) ^ 2 + (q 1) ^ 2)) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 3 :=
    div_pos (mul_pos (by positivity) (sub_pos.mpr hq)) (pow_pos hpos 3)
  have hexp : 0 < Real.exp (-2 * boundedHypConfFactor ε q) := Real.exp_pos _
  nlinarith

/-- Helper: `R''(t)` algebraic identity for radial conformal factor `μ_x = α x, μ_y = α y`. -/
private lemma radial_Rdd_alg (E α x y c s : ℝ) (hsc : c ^ 2 + s ^ 2 = 1) :
    E * -(E * (α * x * c + α * y * s)) * (x * c + y * s) +
      E * (E * c * c + x * (-s * (E * (-(α * x) * s + α * y * c))) +
          (E * s * s + y * (c * (E * (-(α * x) * s + α * y * c))))) =
      (E * E) * (1 + α * ((-x * s + y * c) ^ 2 - (x * c + y * s) ^ 2)) := by
  linear_combination E ^ 2 * hsc

/-- Strict geodesic convexity of every square `(-a, a)²` for `boundedHypConfFactor ε` (`ε > 0`). -/
theorem boundedHypConfFactor_convex_square {ε : ℝ} (hε : 0 < ε) (a : ℝ) (ha : 0 < a)
    {M K : ℝ≥0} (hM : ∀ p, ‖geodesicVecField (boundedHypConfFactor ε) p‖ ≤ M)
    (hK : LipschitzWith K (geodesicVecField (boundedHypConfFactor ε))) :
    IsGeodesicallyConvexSquare a hM hK := by
  intro p t₁ t₂ t ht1 ht2 h10 h11 h20 h21
  let γ : ℝ → R3 := fun s => geodesicFlow2D hM hK s p
  let x : ℝ → ℝ := fun s => (γ s) 0
  let y : ℝ → ℝ := fun s => (γ s) 1
  let θ : ℝ → ℝ := fun s => (γ s) 2
  have hxd : ∀ s, HasDerivAt x
      (Real.exp (-boundedHypConfFactor ε (xy2 (γ s))) * Real.cos (θ s)) s := fun s => by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (odeGlobalFlow_hasDerivAt hM hK p s)
    simpa [Function.comp_def, x, γ, θ, geodesicFlow2D, geodesicVecField, mk3] using hd
  have hyd : ∀ s, HasDerivAt y
      (Real.exp (-boundedHypConfFactor ε (xy2 (γ s))) * Real.sin (θ s)) s := fun s => by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (odeGlobalFlow_hasDerivAt hM hK p s)
    simpa [Function.comp_def, y, γ, θ, geodesicFlow2D, geodesicVecField, mk3] using hd
  have hθd : ∀ s, HasDerivAt θ (Real.exp (-boundedHypConfFactor ε (xy2 (γ s))) *
      (-d2 0 (boundedHypConfFactor ε) (xy2 (γ s)) * Real.sin (θ s) +
        d2 1 (boundedHypConfFactor ε) (xy2 (γ s)) * Real.cos (θ s))) s := fun s => by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (odeGlobalFlow_hasDerivAt hM hK p s)
    simpa [Function.comp_def, γ, θ, geodesicFlow2D, geodesicVecField, mk3] using hd
  have hμd : ∀ s, HasDerivAt (fun τ => boundedHypConfFactor ε (xy2 (γ τ)))
      (Real.exp (-boundedHypConfFactor ε (xy2 (γ s))) *
        (d2 0 (boundedHypConfFactor ε) (xy2 (γ s)) * Real.cos (θ s) +
          d2 1 (boundedHypConfFactor ε) (xy2 (γ s)) * Real.sin (θ s))) s := fun s => by
    have hxy_lin : (fun τ => xy2 (γ τ)) = fun τ => x τ • e2 0 + y τ • e2 1 := by
      funext τ; ext j; fin_cases j <;> simp [xy2, mk2, x, y, e2_apply_00, e2_apply_01,
        e2_apply_10, e2_apply_11]
    have hxy_d : HasDerivAt (fun τ => xy2 (γ τ))
        ((Real.exp (-boundedHypConfFactor ε (xy2 (γ s))) * Real.cos (θ s)) • e2 0 +
          (Real.exp (-boundedHypConfFactor ε (xy2 (γ s))) * Real.sin (θ s)) • e2 1) s := by
      rw [hxy_lin]; exact ((hxd s).smul_const (e2 0)).add ((hyd s).smul_const (e2 1))
    have hcomp :=
      ((boundedHypConfFactor_contDiff ε).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
      s hxy_d
    refine hcomp.congr_deriv ?_
    rw [map_add, map_smul, map_smul]; unfold d2; simp only [smul_eq_mul]; ring
  have hmax_princ : ∀ (f f' : ℝ → ℝ),
      (∀ s, HasDerivAt f (f' s) s) →
      (∀ s, f' s = 0 → (0 < f s → ∃ d > 0, HasDerivAt f' d s) ∧
        (f s < 0 → ∃ d < 0, HasDerivAt f' d s)) →
      |f t₁| < a → |f t₂| < a → |f t| < a := by
    intro f f' hfd hcrit hf1 hf2
    have hfc : Continuous f := continuous_iff_continuousAt.mpr fun s => (hfd s).continuousAt
    rw [abs_lt]; constructor
    · obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := (isCompact_Icc (a := t₁) (b := t₂)).exists_isMinOn
        ⟨t, ht1, ht2⟩ hfc.continuousOn
      have hmin_le : f s₀ ≤ f t := hs₀_min ⟨ht1, ht2⟩
      by_contra hle; push Not at hle
      have hfs₀_neg : f s₀ < 0 := by linarith
      have hs₀_ne1 : s₀ ≠ t₁ := fun h => by subst h; linarith [(abs_lt.mp hf1).1]
      have hs₀_ne2 : s₀ ≠ t₂ := fun h => by subst h; linarith [(abs_lt.mp hf2).1]
      have hs₀_int : s₀ ∈ Set.Ioo t₁ t₂ :=
        ⟨lt_of_le_of_ne hs₀_mem.1 (Ne.symm hs₀_ne1), lt_of_le_of_ne hs₀_mem.2 hs₀_ne2⟩
      have hloc_min : IsLocalMin f s₀ :=
        hs₀_min.isLocalMin (Icc_mem_nhds hs₀_int.1 hs₀_int.2)
      have hderiv0 : f' s₀ = 0 := hloc_min.hasDerivAt_eq_zero (hfd s₀)
      obtain ⟨d, hd_neg, hdd⟩ := (hcrit s₀ hderiv0).2 hfs₀_neg
      have hev_neg : ∀ᶠ s in 𝓝[>] s₀, f' s < 0 := by
        have htend := hasDerivAt_iff_tendsto_slope.mp hdd
        have hlt := (tendsto_order.mp htend).2 0 hd_neg
        filter_upwards [hlt.filter_mono (nhdsWithin_mono s₀ fun s hs => ne_of_gt hs),
          self_mem_nhdsWithin] with s hs_sl hs_gt
        have hsub : 0 < s - s₀ := sub_pos.mpr hs_gt
        simp only [slope_def_field, hderiv0, sub_zero] at hs_sl
        exact (div_neg_iff.mp hs_sl).resolve_left (fun ⟨_, h⟩ => by linarith) |>.1
      obtain ⟨δ', hδ', hδ'_prop⟩ := Metric.mem_nhdsWithin_iff.mp hev_neg
      obtain ⟨r, hr, hr_min⟩ := Metric.mem_nhds_iff.mp hloc_min
      set h := min (δ' / 2) (r / 2)
      have hh : 0 < h := lt_min (half_pos hδ') (half_pos hr)
      have hanti : StrictAntiOn f (Set.Icc s₀ (s₀ + h)) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc s₀ (s₀ + h)) hfc.continuousOn fun s hs => ?_
        rw [interior_Icc] at hs; rw [(hfd s).deriv]
        refine hδ'_prop ⟨?_, hs.1⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
        exact (by linarith [hs.2] : s - s₀ < h).trans_le ((min_le_left _ _).trans (by linarith))
      have hlt_min : f (s₀ + h) < f s₀ :=
        hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      have hge_min : f s₀ ≤ f (s₀ + h) := hr_min (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh]
        exact (min_le_right _ _).trans_lt (half_lt_self hr))
      linarith
    · obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := (isCompact_Icc (a := t₁) (b := t₂)).exists_isMaxOn
        ⟨t, ht1, ht2⟩ hfc.continuousOn
      have hle_max : f t ≤ f s₀ := hs₀_max ⟨ht1, ht2⟩
      by_contra hge; push Not at hge
      have hfs₀_pos : 0 < f s₀ := by linarith
      have hs₀_ne1 : s₀ ≠ t₁ := fun h => by subst h; linarith [(abs_lt.mp hf1).2]
      have hs₀_ne2 : s₀ ≠ t₂ := fun h => by subst h; linarith [(abs_lt.mp hf2).2]
      have hs₀_int : s₀ ∈ Set.Ioo t₁ t₂ :=
        ⟨lt_of_le_of_ne hs₀_mem.1 (Ne.symm hs₀_ne1), lt_of_le_of_ne hs₀_mem.2 hs₀_ne2⟩
      have hloc_max : IsLocalMax f s₀ :=
        hs₀_max.isLocalMax (Icc_mem_nhds hs₀_int.1 hs₀_int.2)
      have hderiv0 : f' s₀ = 0 := hloc_max.hasDerivAt_eq_zero (hfd s₀)
      obtain ⟨d, hd_pos, hdd⟩ := (hcrit s₀ hderiv0).1 hfs₀_pos
      have hev_pos : ∀ᶠ s in 𝓝[>] s₀, 0 < f' s := by
        have htend := hasDerivAt_iff_tendsto_slope.mp hdd
        have hgt := (tendsto_order.mp htend).1 0 hd_pos
        filter_upwards [hgt.filter_mono (nhdsWithin_mono s₀ fun s hs => ne_of_gt hs),
          self_mem_nhdsWithin] with s hs_sl hs_gt
        have hsub : 0 < s - s₀ := sub_pos.mpr hs_gt
        simp only [slope_def_field, hderiv0, sub_zero] at hs_sl
        exact (div_pos_iff.mp hs_sl).resolve_right (fun ⟨_, h⟩ => by linarith) |>.1
      obtain ⟨δ', hδ', hδ'_prop⟩ := Metric.mem_nhdsWithin_iff.mp hev_pos
      obtain ⟨r, hr, hr_max⟩ := Metric.mem_nhds_iff.mp hloc_max
      set h := min (δ' / 2) (r / 2)
      have hh : 0 < h := lt_min (half_pos hδ') (half_pos hr)
      have hmono : StrictMonoOn f (Set.Icc s₀ (s₀ + h)) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc s₀ (s₀ + h)) hfc.continuousOn fun s hs => ?_
        rw [interior_Icc] at hs; rw [(hfd s).deriv]
        refine hδ'_prop ⟨?_, hs.1⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
        exact (by linarith [hs.2] : s - s₀ < h).trans_le ((min_le_left _ _).trans (by linarith))
      have hgt_max : f s₀ < f (s₀ + h) :=
        hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      have hle_max' : f (s₀ + h) ≤ f s₀ := hr_max (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh]
        exact (min_le_right _ _).trans_lt (half_lt_self hr))
      linarith
  constructor
  · refine hmax_princ x (fun s => Real.exp (-boundedHypConfFactor ε (xy2 (γ s))) * Real.cos (θ s))
      hxd ?_ h10 h20
    intro s h0
    have hcos0 : Real.cos (θ s) = 0 := (mul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
    have hsin2 : Real.sin (θ s) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (θ s); rw [hcos0] at this; linarith
    have hdd : HasDerivAt (fun τ => Real.exp (-boundedHypConfFactor ε (xy2 (γ τ))) * Real.cos (θ τ))
        (Real.exp (-2 * boundedHypConfFactor ε (xy2 (γ s))) *
          d2 0 (boundedHypConfFactor ε) (xy2 (γ s))) s := by
      have hd1 := ((hμd s).neg.exp).mul ((Real.hasDerivAt_cos (θ s)).comp s (hθd s))
      refine hd1.congr_deriv ?_
      simp only [Pi.neg_apply, Function.comp_apply]; rw [hcos0]
      have hexp2 : Real.exp (-boundedHypConfFactor ε (xy2 (γ s))) *
          Real.exp (-boundedHypConfFactor ε (xy2 (γ s))) =
          Real.exp (-2 * boundedHypConfFactor ε (xy2 (γ s))) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination (d2 0 (boundedHypConfFactor ε) (xy2 (γ s)) * Real.sin (θ s) ^ 2) * hexp2 +
        (Real.exp (-2 * boundedHypConfFactor ε (xy2 (γ s))) *
          d2 0 (boundedHypConfFactor ε) (xy2 (γ s))) * hsin2
    rw [d2_boundedHypConfFactor_0] at hdd
    have hden : 0 < (1 + (xy2 (γ s) 0) ^ 2 + (xy2 (γ s) 1) ^ 2) ^ 2 := by
      have : 0 < 1 + (xy2 (γ s) 0) ^ 2 + (xy2 (γ s) 1) ^ 2 := by
        nlinarith [sq_nonneg (xy2 (γ s) 0), sq_nonneg (xy2 (γ s) 1)]
      positivity
    refine ⟨fun hpos => ⟨_, mul_pos (Real.exp_pos _) (div_pos (mul_pos (by positivity) hpos) hden),
      hdd⟩, fun hneg => ⟨_, mul_neg_of_pos_of_neg (Real.exp_pos _)
        (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hneg) hden), hdd⟩⟩
  · refine hmax_princ y (fun s => Real.exp (-boundedHypConfFactor ε (xy2 (γ s))) * Real.sin (θ s))
      hyd ?_ h11 h21
    intro s h0
    have hsin0 : Real.sin (θ s) = 0 := (mul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
    have hcos2 : Real.cos (θ s) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (θ s); rw [hsin0] at this; linarith
    have hdd : HasDerivAt (fun τ => Real.exp (-boundedHypConfFactor ε (xy2 (γ τ))) * Real.sin (θ τ))
        (Real.exp (-2 * boundedHypConfFactor ε (xy2 (γ s))) *
          d2 1 (boundedHypConfFactor ε) (xy2 (γ s))) s := by
      have hd1 := ((hμd s).neg.exp).mul ((Real.hasDerivAt_sin (θ s)).comp s (hθd s))
      refine hd1.congr_deriv ?_
      simp only [Pi.neg_apply, Function.comp_apply]; rw [hsin0]
      have hexp2 : Real.exp (-boundedHypConfFactor ε (xy2 (γ s))) *
          Real.exp (-boundedHypConfFactor ε (xy2 (γ s))) =
          Real.exp (-2 * boundedHypConfFactor ε (xy2 (γ s))) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination (d2 1 (boundedHypConfFactor ε) (xy2 (γ s)) * Real.cos (θ s) ^ 2) * hexp2 +
        (Real.exp (-2 * boundedHypConfFactor ε (xy2 (γ s))) *
          d2 1 (boundedHypConfFactor ε) (xy2 (γ s))) * hcos2
    rw [d2_boundedHypConfFactor_1] at hdd
    have hden : 0 < (1 + (xy2 (γ s) 0) ^ 2 + (xy2 (γ s) 1) ^ 2) ^ 2 := by
      have : 0 < 1 + (xy2 (γ s) 0) ^ 2 + (xy2 (γ s) 1) ^ 2 := by
        nlinarith [sq_nonneg (xy2 (γ s) 0), sq_nonneg (xy2 (γ s) 1)]
      positivity
    refine ⟨fun hpos => ⟨_, mul_pos (Real.exp_pos _) (div_pos (mul_pos (by positivity) hpos) hden),
      hdd⟩, fun hneg => ⟨_, mul_neg_of_pos_of_neg (Real.exp_pos _)
        (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hneg) hden), hdd⟩⟩

/-- Uniform escape time `T = 4 L + 1` for `boundedHypConfFactor ε` (`0 < ε ≤ 1`), using the
global uniform convexity bound `R''(s) ≥ 1/2`! -/
theorem boundedHypConfFactor_uniform_escape {ε L : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1) (hL : 0 < L)
    {M K : ℝ≥0} (hM : ∀ p, ‖geodesicVecField (boundedHypConfFactor ε) p‖ ≤ M)
    (hK : LipschitzWith K (geodesicVecField (boundedHypConfFactor ε))) :
    HasUniformEscapeTime L (4 * L + 1) hM hK := by
  refine ⟨by linarith, fun p hp0 hp1 t ht ⟨hin0, hin1⟩ => ?_⟩
  let γ : ℝ → R3 := fun s => geodesicFlow2D hM hK s p
  let x : ℝ → ℝ := fun s => (γ s) 0
  let y : ℝ → ℝ := fun s => (γ s) 1
  let θ : ℝ → ℝ := fun s => (γ s) 2
  let R : ℝ → ℝ := fun s => (1 / 2) * (x s ^ 2 + y s ^ 2)
  let R' : ℝ → ℝ := fun s => Real.exp (-boundedHypConfFactor ε (xy2 (γ s))) *
    (x s * Real.cos (θ s) + y s * Real.sin (θ s))
  have hxd : ∀ s, HasDerivAt x
      (Real.exp (-boundedHypConfFactor ε (xy2 (γ s))) * Real.cos (θ s)) s := fun s => by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (odeGlobalFlow_hasDerivAt hM hK p s)
    simpa [Function.comp_def, x, γ, θ, geodesicFlow2D, geodesicVecField, mk3] using hd
  have hyd : ∀ s, HasDerivAt y
      (Real.exp (-boundedHypConfFactor ε (xy2 (γ s))) * Real.sin (θ s)) s := fun s => by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (odeGlobalFlow_hasDerivAt hM hK p s)
    simpa [Function.comp_def, y, γ, θ, geodesicFlow2D, geodesicVecField, mk3] using hd
  have hθd : ∀ s, HasDerivAt θ (Real.exp (-boundedHypConfFactor ε (xy2 (γ s))) *
      (-d2 0 (boundedHypConfFactor ε) (xy2 (γ s)) * Real.sin (θ s) +
        d2 1 (boundedHypConfFactor ε) (xy2 (γ s)) * Real.cos (θ s))) s := fun s => by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (odeGlobalFlow_hasDerivAt hM hK p s)
    simpa [Function.comp_def, γ, θ, geodesicFlow2D, geodesicVecField, mk3] using hd
  have hμd : ∀ s, HasDerivAt (fun τ => boundedHypConfFactor ε (xy2 (γ τ)))
      (Real.exp (-boundedHypConfFactor ε (xy2 (γ s))) *
        (d2 0 (boundedHypConfFactor ε) (xy2 (γ s)) * Real.cos (θ s) +
          d2 1 (boundedHypConfFactor ε) (xy2 (γ s)) * Real.sin (θ s))) s := fun s => by
    have hxy_lin : (fun τ => xy2 (γ τ)) = fun τ => x τ • e2 0 + y τ • e2 1 := by
      funext τ; ext j; fin_cases j <;> simp [xy2, mk2, x, y, e2_apply_00, e2_apply_01,
        e2_apply_10, e2_apply_11]
    have hxy_d : HasDerivAt (fun τ => xy2 (γ τ))
        ((Real.exp (-boundedHypConfFactor ε (xy2 (γ s))) * Real.cos (θ s)) • e2 0 +
          (Real.exp (-boundedHypConfFactor ε (xy2 (γ s))) * Real.sin (θ s)) • e2 1) s := by
      rw [hxy_lin]; exact ((hxd s).smul_const (e2 0)).add ((hyd s).smul_const (e2 1))
    have hcomp :=
      ((boundedHypConfFactor_contDiff ε).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
      s hxy_d
    refine hcomp.congr_deriv ?_
    rw [map_add, map_smul, map_smul]; unfold d2; simp only [smul_eq_mul]; ring
  have hRd : ∀ s, HasDerivAt R (R' s) s := fun s => by
    have h := (((hxd s).pow 2).add ((hyd s).pow 2)).const_mul (1 / 2)
    refine h.congr_deriv ?_; dsimp only [R']; ring
  -- Global lower bound R''(s) ≥ 1/2 everywhere!
  have hRdd_ge : ∀ s : ℝ, ∃ d : ℝ, (1 / 2 : ℝ) ≤ d ∧ HasDerivAt R' d s := fun s => by
    have h1 := ((hμd s).neg.exp).mul
      (((hxd s).mul ((Real.hasDerivAt_cos (θ s)).comp s (hθd s))).add
        ((hyd s).mul ((Real.hasDerivAt_sin (θ s)).comp s (hθd s))))
    set r2 : ℝ := x s ^ 2 + y s ^ 2
    set α : ℝ := 2 * ε / (1 + r2) ^ 2
    set u_par : ℝ := x s * Real.cos (θ s) + y s * Real.sin (θ s)
    set u_perp : ℝ := -x s * Real.sin (θ s) + y s * Real.cos (θ s)
    have hval : HasDerivAt R'
        (Real.exp (-2 * boundedHypConfFactor ε (xy2 (γ s))) *
          (1 + α * (u_perp ^ 2 - u_par ^ 2))) s := by
      refine h1.congr_deriv ?_
      simp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply]
      rw [d2_boundedHypConfFactor_0, d2_boundedHypConfFactor_1]
      simp only [xy2_apply_0, xy2_apply_1]
      have hexp2 : Real.exp (-boundedHypConfFactor ε (xy2 (γ s))) *
          Real.exp (-boundedHypConfFactor ε (xy2 (γ s))) =
          Real.exp (-2 * boundedHypConfFactor ε (xy2 (γ s))) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← hexp2]
      have hαx : 2 * ε * (γ s) 0 / (1 + (γ s) 0 ^ 2 + (γ s) 1 ^ 2) ^ 2 = α * x s := by
        dsimp only [α, r2, x, y]; ring
      have hαy : 2 * ε * (γ s) 1 / (1 + (γ s) 0 ^ 2 + (γ s) 1 ^ 2) ^ 2 = α * y s := by
        dsimp only [α, r2, x, y]; ring
      rw [hαx, hαy]
      exact radial_Rdd_alg _ α (x s) (y s) (Real.cos (θ s)) (Real.sin (θ s))
        (Real.cos_sq_add_sin_sq (θ s))
    refine ⟨_, ?_, hval⟩
    have hpar_le : u_par ^ 2 ≤ r2 := by
      have hlag : u_par ^ 2 + u_perp ^ 2 = r2 := by
        dsimp only [r2, u_par, u_perp]
        linear_combination (x s ^ 2 + y s ^ 2) * Real.cos_sq_add_sin_sq (θ s)
      nlinarith [sq_nonneg u_perp]
    have hr2_nn : 0 ≤ r2 := by dsimp only [r2]; positivity
    have hpos_r : 0 < (1 + r2) ^ 2 := by positivity
    have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
    have hαr : α * r2 ≤ 1 / 2 := by
      dsimp only [α]
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos_r]
      nlinarith [sq_nonneg (1 - r2)]
    have hbrack : 1 / 2 ≤ 1 + α * (u_perp ^ 2 - u_par ^ 2) := by
      have h1' : -r2 ≤ u_perp ^ 2 - u_par ^ 2 := by linarith [sq_nonneg u_perp]
      have h2' := mul_le_mul_of_nonneg_left h1' hα_nn
      linarith
    have hexp_ge : 1 ≤ Real.exp (-2 * boundedHypConfFactor ε (xy2 (γ s))) := by
      rw [Real.one_le_exp_iff]
      linarith [(boundedHypConfFactor_bounds hε.le (xy2 (γ s))).2]
    nlinarith
  -- Convexity of g(s) = R(s) - (1/4) s (s - t) ⇒ g(t/2) ≤ ½(g(0) + g(t)) ≤ L² ⇒ t² ≤ 16 L²!
  let g : ℝ → ℝ := fun s => R s - (1 / 4) * s * (s - t)
  let g' : ℝ → ℝ := fun s => R' s - (1 / 4) * (2 * s - t)
  have hgd : ∀ s, HasDerivAt g (g' s) s := fun s => by
    have hq : HasDerivAt (fun τ : ℝ => (1 / 4 : ℝ) * τ * (τ - t)) ((1 / 4) * (2 * s - t)) s := by
      have h := ((hasDerivAt_id s).const_mul (1 / 4 : ℝ)).mul ((hasDerivAt_id s).sub_const t)
      refine h.congr_deriv ?_; simp only [id_eq]; ring
    exact (hRd s).sub hq
  have hg'_mono : Monotone g' := monotone_of_deriv_nonneg
    (fun s => by
      obtain ⟨_, _, hd⟩ := hRdd_ge s
      have hsub := ((hasDerivAt_id s).const_mul 2 |>.sub_const t).const_mul (1 / 4)
      exact (hd.sub hsub).differentiableAt)
    (fun s => by
      obtain ⟨d, hd_ge, hd⟩ := hRdd_ge s
      have hdd : HasDerivAt g' (d - (1 / 4) * (2 * 1)) s :=
        hd.sub (((hasDerivAt_id s).const_mul 2 |>.sub_const t).const_mul (1 / 4))
      rw [hdd.deriv]; linarith)
  have hg_mid : g (t / 2) ≤ (1 / 2) * (g 0 + g t) := by
    have hgc : Continuous g := continuous_iff_continuousAt.mpr fun s => (hgd s).continuousAt
    rcases lt_trichotomy 0 t with h0t | rfl | ht0
    · obtain ⟨c₁, hc₁, hmv1⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : (0 : ℝ) < t / 2)
        hgc.continuousOn (fun s _ => hgd s)
      obtain ⟨c₂, hc₂, hmv2⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : t / 2 < t)
        hgc.continuousOn (fun s _ => hgd s)
      have hle : g' c₁ ≤ g' c₂ := hg'_mono (hc₁.2.trans hc₂.1).le
      rw [hmv1, hmv2] at hle
      have h1 : (g (t / 2) - g 0) / (t / 2) ≤ (g t - g (t / 2)) / (t / 2) := by
        simpa [show t / 2 - 0 = t / 2 by ring, show t - t / 2 = t / 2 by ring] using hle
      rw [div_le_div_iff_of_pos_right (half_pos h0t)] at h1; linarith
    · simp; linarith
    · obtain ⟨c₁, hc₁, hmv1⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : t < t / 2)
        hgc.continuousOn (fun s _ => hgd s)
      obtain ⟨c₂, hc₂, hmv2⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : t / 2 < 0)
        hgc.continuousOn (fun s _ => hgd s)
      have hle : g' c₁ ≤ g' c₂ := hg'_mono (hc₁.2.trans hc₂.1).le
      rw [hmv1, hmv2] at hle
      have h1 : (g (t / 2) - g t) / (-(t / 2)) ≤ (g 0 - g (t / 2)) / (-(t / 2)) := by
        simpa [show t / 2 - t = -(t / 2) by ring, show 0 - t / 2 = -(t / 2) by ring] using hle
      rw [div_le_div_iff_of_pos_right (by linarith)] at h1; linarith
  have hg0 : g 0 ≤ L ^ 2 := by
    have hx0 : x 0 ^ 2 ≤ L ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_pos hL]; simpa [x, γ, geodesicFlow2D, odeGlobalFlow_zero] using hp0)
    have hy0 : y 0 ^ 2 ≤ L ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_pos hL]; simpa [y, γ, geodesicFlow2D, odeGlobalFlow_zero] using hp1)
    dsimp only [g, R]; linarith
  have hgt : g t ≤ L ^ 2 := by
    have hxt : x t ^ 2 ≤ (L / 2) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos (half_pos hL)]; exact hin0.le)
    have hyt : y t ^ 2 ≤ (L / 2) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos (half_pos hL)]; exact hin1.le)
    dsimp only [g, R]; nlinarith
  have hR_nn : 0 ≤ R (t / 2) := by dsimp only [R]; positivity
  have ht2_le : t ^ 2 ≤ 16 * L ^ 2 := by
    have heq : g (t / 2) = R (t / 2) + t ^ 2 / 16 := by dsimp only [g]; ring
    linarith
  have hge : (4 * L + 1) ^ 2 ≤ t ^ 2 :=
    sq_le_sq.mpr ((abs_of_pos (by linarith : (0 : ℝ) < 4 * L + 1)).trans_le ht)
  nlinarith

/-- Helper: closure of `IsBoundedContDiff` under addition, scalar mult, product, and `R3` succ. -/
private lemma isBoundedContDiff_R3_succ' {n : ℕ} {f : R3 → ℝ}
    (hf_cd : ContDiff ℝ (n + 1 : ℕ) f) (hf_bd : ∃ C : ℝ, ∀ p : R3, |f p| ≤ C)
    (hd0 : IsBoundedContDiff n (dR 0 f)) (hd1 : IsBoundedContDiff n (dR 1 f))
    (hd2 : IsBoundedContDiff n (dR 2 f)) : IsBoundedContDiff (n + 1) f := by
  refine ⟨hf_cd, fun k hk => ?_⟩
  cases k with
  | zero =>
    obtain ⟨C, hC⟩ := hf_bd
    exact ⟨C, fun p => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hC p⟩
  | succ j =>
    have hj : j ≤ n := Nat.le_of_succ_le_succ hk
    obtain ⟨C0, hC0⟩ := hd0.2 j hj
    obtain ⟨C1, hC1⟩ := hd1.2 j hj
    obtain ⟨C2, hC2⟩ := hd2.2 j hj
    have hfd_eq : fderiv ℝ f =
        fun p : R3 =>
          dR 0 f p • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ) +
          dR 1 f p • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : R3 →L[ℝ] ℝ) +
          dR 2 f p • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ) := by
      funext p; ext v
      have hv : v = v 0 • b3 0 + v 1 • b3 1 + v 2 • b3 2 := by
        ext i; fin_cases i <;> simp [b3]
      conv_lhs => rw [hv]
      simp [map_add, map_smul, dR, smul_eq_mul, mul_comm]
    let smL : (Fin 3) → ℝ →L[ℝ] (R3 →L[ℝ] ℝ) := fun i =>
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (EuclideanSpace.proj (𝕜 := ℝ) i : R3 →L[ℝ] ℝ)
    refine ⟨‖smL 0‖ * max C0 0 + ‖smL 1‖ * max C1 0 + ‖smL 2‖ * max C2 0, fun p => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, hfd_eq]
    have hterm : ∀ i : Fin 3,
        (fun q : R3 => dR i f q • (EuclideanSpace.proj (𝕜 := ℝ) i : R3 →L[ℝ] ℝ)) =
        (smL i) ∘ (dR i f) := fun i => funext fun q => by
      simp [smL, ContinuousLinearMap.smulRight_apply]
    have h0cd : ContDiff ℝ j ((smL 0) ∘ dR 0 f) :=
      (smL 0).contDiff.comp (hd0.1.of_le (by exact_mod_cast hj))
    have h1cd : ContDiff ℝ j ((smL 1) ∘ dR 1 f) :=
      (smL 1).contDiff.comp (hd1.1.of_le (by exact_mod_cast hj))
    have h2cd : ContDiff ℝ j ((smL 2) ∘ dR 2 f) :=
      (smL 2).contDiff.comp (hd2.1.of_le (by exact_mod_cast hj))
    have h01cd : ContDiff ℝ j (((smL 0) ∘ dR 0 f) + ((smL 1) ∘ dR 1 f)) := h0cd.add h1cd
    have hrw : (fun q : R3 =>
          dR 0 f q • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ) +
          dR 1 f q • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : R3 →L[ℝ] ℝ) +
          dR 2 f q • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ)) =
        (((smL 0) ∘ dR 0 f) + ((smL 1) ∘ dR 1 f)) + ((smL 2) ∘ dR 2 f) := by
      funext q; simp only [Pi.add_apply, ← hterm 0, ← hterm 1, ← hterm 2]
    rw [hrw, iteratedFDeriv_add_apply h01cd.contDiffAt h2cd.contDiffAt,
      iteratedFDeriv_add_apply h0cd.contDiffAt h1cd.contDiffAt]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact ((smL 0).norm_iteratedFDeriv_comp_left
        ((hd0.1.of_le (by exact_mod_cast hj)).contDiffAt (x := p)) le_rfl).trans
        (mul_le_mul_of_nonneg_left ((hC0 p).trans (le_max_left _ _)) (norm_nonneg _))
    · exact ((smL 1).norm_iteratedFDeriv_comp_left
        ((hd1.1.of_le (by exact_mod_cast hj)).contDiffAt (x := p)) le_rfl).trans
        (mul_le_mul_of_nonneg_left ((hC1 p).trans (le_max_left _ _)) (norm_nonneg _))
    · exact ((smL 2).norm_iteratedFDeriv_comp_left
        ((hd2.1.of_le (by exact_mod_cast hj)).contDiffAt (x := p)) le_rfl).trans
        (mul_le_mul_of_nonneg_left ((hC2 p).trans (le_max_left _ _)) (norm_nonneg _))

private lemma isBoundedContDiff_R3_add' {n : ℕ} {f g : R3 → ℝ}
    (hf : IsBoundedContDiff n f) (hg : IsBoundedContDiff n g) :
    IsBoundedContDiff n (fun p => f p + g p) := by
  refine ⟨hf.1.add hg.1, fun k hk => ?_⟩
  obtain ⟨Cf, hCf⟩ := hf.2 k hk
  obtain ⟨Cg, hCg⟩ := hg.2 k hk
  refine ⟨Cf + Cg, fun p => ?_⟩
  have h : (fun q => f q + g q) = f + g := rfl
  rw [h, iteratedFDeriv_add_apply (hf.1.of_le (by exact_mod_cast hk)).contDiffAt
    (hg.1.of_le (by exact_mod_cast hk)).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (hCf p) (hCg p))

private lemma isBoundedContDiff_R3_const_mul' {n : ℕ} (c : ℝ) {f : R3 → ℝ}
    (hf : IsBoundedContDiff n f) : IsBoundedContDiff n (fun p => c * f p) := by
  refine ⟨contDiff_const.mul hf.1, fun k hk => ?_⟩
  obtain ⟨Cf, hCf⟩ := hf.2 k hk
  refine ⟨|c| * max Cf 0, fun p => ?_⟩
  have h : (fun q => c * f q) = c • f := funext fun q => by simp [smul_eq_mul]
  rw [h, iteratedFDeriv_const_smul_apply (hf.1.contDiffAt.of_le (by exact_mod_cast hk)),
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hCf p).trans (le_max_left _ _)) (abs_nonneg _)

private lemma isBoundedContDiff_R3_mul' {n : ℕ} {f g : R3 → ℝ}
    (hf : IsBoundedContDiff n f) (hg : IsBoundedContDiff n g) :
    IsBoundedContDiff n (fun p => f p * g p) := by
  refine ⟨hf.1.mul hg.1, fun k hk => ?_⟩
  let Cf : ℕ → ℝ := fun i => if h : i ≤ k then (hf.2 i (h.trans hk)).choose else 0
  let Cg : ℕ → ℝ := fun i => if h : i ≤ k then (hg.2 i (h.trans hk)).choose else 0
  have hCf : ∀ i (hi : i ≤ k), ∀ p, ‖iteratedFDeriv ℝ i f p‖ ≤ Cf i := by
    intro i hi p; simp only [Cf, hi, ↓reduceDIte]; exact (hf.2 i (hi.trans hk)).choose_spec p
  have hCg : ∀ i (hi : i ≤ k), ∀ p, ‖iteratedFDeriv ℝ i g p‖ ≤ Cg i := by
    intro i hi p; simp only [Cg, hi, ↓reduceDIte]; exact (hg.2 i (hi.trans hk)).choose_spec p
  set Bf : ℝ := ∑ i ∈ Finset.range (k + 1), max (Cf i) 0
  set Bg : ℝ := ∑ i ∈ Finset.range (k + 1), max (Cg i) 0
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
      (‖ContinuousLinearMap.mul ℝ ℝ‖ * Bf) * Bg, fun p => ?_⟩
  have hmulL : ContDiff ℝ n (fun q : R3 => ContinuousLinearMap.mul ℝ ℝ (f q)) :=
    (ContinuousLinearMap.mul ℝ ℝ).contDiff.comp hf.1
  have hle := norm_iteratedFDeriv_clm_apply hmulL hg.1 p (by exact_mod_cast hk)
  refine hle.trans (Finset.sum_le_sum fun i hi => ?_)
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hki : k - i ≤ k := Nat.sub_le k i
  have h1 : ‖iteratedFDeriv ℝ i (fun q : R3 => ContinuousLinearMap.mul ℝ ℝ (f q)) p‖ ≤
      ‖ContinuousLinearMap.mul ℝ ℝ‖ * Bf :=
    ((ContinuousLinearMap.mul ℝ ℝ).norm_iteratedFDeriv_comp_left (hf.1.contDiffAt (x := p))
      (by exact_mod_cast (hik.trans hk))).trans
      (mul_le_mul_of_nonneg_left (((hCf i hik p).trans (le_max_left _ _)).trans
        (Finset.single_le_sum (fun r _ => le_max_right _ _) hi)) (norm_nonneg _))
  have h2 : ‖iteratedFDeriv ℝ (k - i) g p‖ ≤ Bg :=
    ((hCg (k - i) hki p).trans (le_max_left _ _)).trans
      (Finset.single_le_sum (fun r _ => le_max_right _ _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hki)))
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (norm_nonneg (ContinuousLinearMap.mul ℝ ℝ))
        (Finset.sum_nonneg fun _ _ => le_max_right _ _)))

/-- All 6 closed differential generators `{u, v₀, v₁, e^{-μ_ε}, cos θ, sin θ}` of
`geodesicVecField (boundedHypConfFactor ε)` satisfy `IsBoundedContDiff n` for EVERY `n : ℕ`! -/
private lemma boundedHyp_generators_boundedContDiff {ε : ℝ} (hε : 0 < ε) : ∀ (n : ℕ),
    let u : R3 → ℝ := fun p => (1 + p 0 ^ 2 + p 1 ^ 2)⁻¹
    let v₀ : R3 → ℝ := fun p => p 0 * u p
    let v₁ : R3 → ℝ := fun p => p 1 * u p
    let w : R3 → ℝ := fun p => Real.exp (-boundedHypConfFactor ε (xy2 p))
    let c : R3 → ℝ := fun p => Real.cos (p 2)
    let s : R3 → ℝ := fun p => Real.sin (p 2)
    IsBoundedContDiff n u ∧ IsBoundedContDiff n v₀ ∧ IsBoundedContDiff n v₁ ∧
    IsBoundedContDiff n w ∧ IsBoundedContDiff n c ∧ IsBoundedContDiff n s := by
  let u : R3 → ℝ := fun p => (1 + p 0 ^ 2 + p 1 ^ 2)⁻¹
  let v₀ : R3 → ℝ := fun p => p 0 * u p
  let v₁ : R3 → ℝ := fun p => p 1 * u p
  let w : R3 → ℝ := fun p => Real.exp (-boundedHypConfFactor ε (xy2 p))
  let c : R3 → ℝ := fun p => Real.cos (p 2)
  let s : R3 → ℝ := fun p => Real.sin (p 2)
  have hpos : ∀ p : R3, 0 < 1 + p 0 ^ 2 + p 1 ^ 2 := fun p => by
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  have hp0 : ContDiff ℝ ⊤ (fun p : R3 => p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ ⊤ (fun p : R3 => p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : R3 →L[ℝ] ℝ).contDiff
  have hp2 : ContDiff ℝ ⊤ (fun p : R3 => p 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff
  have hu_cd : ContDiff ℝ ⊤ u :=
    ((contDiff_const.add (hp0.pow 2)).add (hp1.pow 2)).inv (fun p => (hpos p).ne')
  have hv0_cd : ContDiff ℝ ⊤ v₀ := hp0.mul hu_cd
  have hv1_cd : ContDiff ℝ ⊤ v₁ := hp1.mul hu_cd
  have hw_cd : ContDiff ℝ ⊤ w := ((boundedHypConfFactor_contDiff ε).comp contDiff_xy2).neg.exp
  have hc_cd : ContDiff ℝ ⊤ c := Real.contDiff_cos.comp hp2
  have hs_cd : ContDiff ℝ ⊤ s := Real.contDiff_sin.comp hp2
  have hu_bd : ∃ C, ∀ p, |u p| ≤ C := ⟨1, fun p => by
    rw [abs_of_pos (inv_pos.mpr (hpos p))]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)])⟩
  have hv0_bd : ∃ C, ∀ p, |v₀ p| ≤ C := ⟨1, fun p => by
    dsimp only [v₀, u]
    rw [abs_mul, abs_of_pos (inv_pos.mpr (hpos p)), ← div_eq_mul_inv, div_le_one (hpos p)]
    nlinarith [sq_abs (p 0), sq_nonneg (|p 0| - 1), sq_nonneg (p 1)]⟩
  have hv1_bd : ∃ C, ∀ p, |v₁ p| ≤ C := ⟨1, fun p => by
    dsimp only [v₁, u]
    rw [abs_mul, abs_of_pos (inv_pos.mpr (hpos p)), ← div_eq_mul_inv, div_le_one (hpos p)]
    nlinarith [sq_abs (p 1), sq_nonneg (|p 1| - 1), sq_nonneg (p 0)]⟩
  have hw_bd : ∃ C, ∀ p, |w p| ≤ C := ⟨Real.exp ε, fun p => by
    dsimp only [w]; rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by linarith [(boundedHypConfFactor_bounds hε.le (xy2 p)).1])⟩
  have hc_bd : ∃ C, ∀ p, |c p| ≤ C := ⟨1, fun p => Real.abs_cos_le_one (p 2)⟩
  have hs_bd : ∃ C, ∀ p, |s p| ≤ C := ⟨1, fun p => Real.abs_sin_le_one (p 2)⟩
  have hd_line : ∀ {f : R3 → ℝ} (hf : ContDiff ℝ ⊤ f) (j : Fin 3) (g : R3 → ℝ),
      (∀ p, HasDerivAt (fun t : ℝ => f (p + t • b3 j)) (g p) 0) → dR j f = g := by
    intro f hf j g hhd; funext p
    have h1 : HasDerivAt (fun t : ℝ => f (p + t • b3 j)) (dR j f p) 0 := by
      have hl : HasDerivAt (fun t : ℝ => p + t • b3 j) (b3 j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add p
      have hfd : HasFDerivAt f (fderiv ℝ f (p + (0 : ℝ) • b3 j)) (p + (0 : ℝ) • b3 j) :=
        (hf.differentiable (by simp) _).hasFDerivAt
      simpa [Function.comp_def, dR] using hfd.comp_hasDerivAt 0 hl
    exact h1.unique (hhd p)
  have hdu0 : dR 0 u = fun p => (-2 : ℝ) * (v₀ p * u p) := hd_line hu_cd 0 _ fun p => by
    have heq : (fun t : ℝ => u (p + t • b3 0)) = fun t => (1 + (p 0 + t) ^ 2 + p 1 ^ 2)⁻¹ := by
      funext t; simp [u, b3]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => 1 + (p 0 + t) ^ 2 + p 1 ^ 2) (2 * p 0) 0 := by
      have ha : HasDerivAt (fun t : ℝ => p 0 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 0)
      simpa [add_zero, pow_one, mul_one] using ((ha.pow 2).const_add 1).add_const (p 1 ^ 2)
    refine (h1.inv (by simpa using (hpos p).ne')).congr_deriv ?_
    dsimp only [v₀, u]; simp only [add_zero]; field_simp [(hpos p).ne']
  have hdu1 : dR 1 u = fun p => (-2 : ℝ) * (v₁ p * u p) := hd_line hu_cd 1 _ fun p => by
    have heq : (fun t : ℝ => u (p + t • b3 1)) = fun t => (1 + p 0 ^ 2 + (p 1 + t) ^ 2)⁻¹ := by
      funext t; simp [u, b3]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => 1 + p 0 ^ 2 + (p 1 + t) ^ 2) (2 * p 1) 0 := by
      have ha : HasDerivAt (fun t : ℝ => p 1 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 1)
      simpa [add_zero, pow_one, mul_one] using (ha.pow 2).const_add (1 + p 0 ^ 2)
    refine (h1.inv (by simpa using (hpos p).ne')).congr_deriv ?_
    dsimp only [v₁, u]; simp only [add_zero]; field_simp [(hpos p).ne']
  have hdu2 : dR 2 u = fun _ => 0 := hd_line hu_cd 2 _ fun p => by
    have heq : (fun t : ℝ => u (p + t • b3 2)) = fun _ => u p := by funext t; simp [u, b3]
    rw [heq]; exact hasDerivAt_const 0 _
  have hdv0_0 : dR 0 v₀ = fun p => u p + (-2 : ℝ) * (v₀ p * v₀ p) := hd_line hv0_cd 0 _ fun p => by
    have heq : (fun t : ℝ => v₀ (p + t • b3 0)) = fun t => (p 0 + t) * u (p + t • b3 0) := by
      funext t; simp [v₀, b3]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => p 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 0)
    have h2 : HasDerivAt (fun t : ℝ => u (p + t • b3 0)) ((-2 : ℝ) * (v₀ p * u p)) 0 := by
      rw [← congrFun hdu0 p]
      have hl : HasDerivAt (fun t : ℝ => p + t • b3 0) (b3 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 0)).const_add p
      have hfd := (hu_cd.differentiable (by simp) _).hasFDerivAt (x := p + (0 : ℝ) • b3 0)
      simpa [Function.comp_def, dR] using hfd.comp_hasDerivAt 0 hl
    refine (h1.mul h2).congr_deriv ?_
    simp only [zero_smul, add_zero, one_mul]; dsimp only [v₀]; ring
  have hdv0_1 : dR 1 v₀ = fun p => (-2 : ℝ) * (v₁ p * v₀ p) := hd_line hv0_cd 1 _ fun p => by
    have heq : (fun t : ℝ => v₀ (p + t • b3 1)) = fun t => p 0 * u (p + t • b3 1) := by
      funext t; simp [v₀, b3]
    rw [heq]
    have h2 : HasDerivAt (fun t : ℝ => u (p + t • b3 1)) ((-2 : ℝ) * (v₁ p * u p)) 0 := by
      rw [← congrFun hdu1 p]
      have hl : HasDerivAt (fun t : ℝ => p + t • b3 1) (b3 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 1)).const_add p
      have hfd := (hu_cd.differentiable (by simp) _).hasFDerivAt (x := p + (0 : ℝ) • b3 1)
      simpa [Function.comp_def, dR] using hfd.comp_hasDerivAt 0 hl
    refine (h2.const_mul (p 0)).congr_deriv ?_; dsimp only [v₀]; ring
  have hdv0_2 : dR 2 v₀ = fun _ => 0 := hd_line hv0_cd 2 _ fun p => by
    have heq : (fun t : ℝ => v₀ (p + t • b3 2)) = fun _ => v₀ p := by funext t; simp [v₀, u, b3]
    rw [heq]; exact hasDerivAt_const 0 _
  have hdv1_0 : dR 0 v₁ = fun p => (-2 : ℝ) * (v₀ p * v₁ p) := hd_line hv1_cd 0 _ fun p => by
    have heq : (fun t : ℝ => v₁ (p + t • b3 0)) = fun t => p 1 * u (p + t • b3 0) := by
      funext t; simp [v₁, b3]
    rw [heq]
    have h2 : HasDerivAt (fun t : ℝ => u (p + t • b3 0)) ((-2 : ℝ) * (v₀ p * u p)) 0 := by
      rw [← congrFun hdu0 p]
      have hl : HasDerivAt (fun t : ℝ => p + t • b3 0) (b3 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 0)).const_add p
      have hfd := (hu_cd.differentiable (by simp) _).hasFDerivAt (x := p + (0 : ℝ) • b3 0)
      simpa [Function.comp_def, dR] using hfd.comp_hasDerivAt 0 hl
    refine (h2.const_mul (p 1)).congr_deriv ?_; dsimp only [v₁]; ring
  have hdv1_1 : dR 1 v₁ = fun p => u p + (-2 : ℝ) * (v₁ p * v₁ p) := hd_line hv1_cd 1 _ fun p => by
    have heq : (fun t : ℝ => v₁ (p + t • b3 1)) = fun t => (p 1 + t) * u (p + t • b3 1) := by
      funext t; simp [v₁, b3]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => p 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 1)
    have h2 : HasDerivAt (fun t : ℝ => u (p + t • b3 1)) ((-2 : ℝ) * (v₁ p * u p)) 0 := by
      rw [← congrFun hdu1 p]
      have hl : HasDerivAt (fun t : ℝ => p + t • b3 1) (b3 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 1)).const_add p
      have hfd := (hu_cd.differentiable (by simp) _).hasFDerivAt (x := p + (0 : ℝ) • b3 1)
      simpa [Function.comp_def, dR] using hfd.comp_hasDerivAt 0 hl
    refine (h1.mul h2).congr_deriv ?_
    simp only [zero_smul, add_zero, one_mul]; dsimp only [v₁]; ring
  have hdv1_2 : dR 2 v₁ = fun _ => 0 := hd_line hv1_cd 2 _ fun p => by
    have heq : (fun t : ℝ => v₁ (p + t • b3 2)) = fun _ => v₁ p := by funext t; simp [v₁, u, b3]
    rw [heq]; exact hasDerivAt_const 0 _
  have hdw0 : dR 0 w = fun p => (-2 * ε) * ((v₀ p * u p) * w p) := hd_line hw_cd 0 _ fun p => by
    have heq : (fun t : ℝ => w (p + t • b3 0)) = fun t => Real.exp (ε * u (p + t • b3 0)) := by
      funext t; simp [w, u, boundedHypConfFactor, xy2, mk2, b3, div_eq_mul_inv]
    rw [heq]
    have h2 : HasDerivAt (fun t : ℝ => u (p + t • b3 0)) ((-2 : ℝ) * (v₀ p * u p)) 0 := by
      rw [← congrFun hdu0 p]
      have hl : HasDerivAt (fun t : ℝ => p + t • b3 0) (b3 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 0)).const_add p
      have hfd := (hu_cd.differentiable (by simp) _).hasFDerivAt (x := p + (0 : ℝ) • b3 0)
      simpa [Function.comp_def, dR] using hfd.comp_hasDerivAt 0 hl
    refine ((h2.const_mul ε).exp).congr_deriv ?_
    simp only [zero_smul, add_zero]
    have hw_eq : Real.exp (ε * u p) = w p := by
      simp [w, u, boundedHypConfFactor, xy2, mk2, div_eq_mul_inv]
    rw [hw_eq]; ring
  have hdw1 : dR 1 w = fun p => (-2 * ε) * ((v₁ p * u p) * w p) := hd_line hw_cd 1 _ fun p => by
    have heq : (fun t : ℝ => w (p + t • b3 1)) = fun t => Real.exp (ε * u (p + t • b3 1)) := by
      funext t; simp [w, u, boundedHypConfFactor, xy2, mk2, b3, div_eq_mul_inv]
    rw [heq]
    have h2 : HasDerivAt (fun t : ℝ => u (p + t • b3 1)) ((-2 : ℝ) * (v₁ p * u p)) 0 := by
      rw [← congrFun hdu1 p]
      have hl : HasDerivAt (fun t : ℝ => p + t • b3 1) (b3 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 1)).const_add p
      have hfd := (hu_cd.differentiable (by simp) _).hasFDerivAt (x := p + (0 : ℝ) • b3 1)
      simpa [Function.comp_def, dR] using hfd.comp_hasDerivAt 0 hl
    refine ((h2.const_mul ε).exp).congr_deriv ?_
    simp only [zero_smul, add_zero]
    have hw_eq : Real.exp (ε * u p) = w p := by
      simp [w, u, boundedHypConfFactor, xy2, mk2, div_eq_mul_inv]
    rw [hw_eq]; ring
  have hdw2 : dR 2 w = fun _ => 0 := hd_line hw_cd 2 _ fun p => by
    have heq : (fun t : ℝ => w (p + t • b3 2)) = fun _ => w p := by
      funext t; simp [w, boundedHypConfFactor, xy2, mk2, b3]
    rw [heq]; exact hasDerivAt_const 0 _
  have hdc0 : dR 0 c = fun _ => 0 := hd_line hc_cd 0 _ fun p => by
    have heq : (fun t : ℝ => c (p + t • b3 0)) = fun _ => c p := by funext t; simp [c, b3]
    rw [heq]; exact hasDerivAt_const 0 _
  have hdc1 : dR 1 c = fun _ => 0 := hd_line hc_cd 1 _ fun p => by
    have heq : (fun t : ℝ => c (p + t • b3 1)) = fun _ => c p := by funext t; simp [c, b3]
    rw [heq]; exact hasDerivAt_const 0 _
  have hdc2 : dR 2 c = fun p => (-1 : ℝ) * s p := hd_line hc_cd 2 _ fun p => by
    have heq : (fun t : ℝ => c (p + t • b3 2)) = fun t => Real.cos (p 2 + t) := by
      funext t; simp [c, b3]
    rw [heq]
    have h := (Real.hasDerivAt_cos (p 2 + 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (p 2))
    refine h.congr_deriv ?_; dsimp only [s]; simp only [add_zero]; ring
  have hds0 : dR 0 s = fun _ => 0 := hd_line hs_cd 0 _ fun p => by
    have heq : (fun t : ℝ => s (p + t • b3 0)) = fun _ => s p := by funext t; simp [s, b3]
    rw [heq]; exact hasDerivAt_const 0 _
  have hds1 : dR 1 s = fun _ => 0 := hd_line hs_cd 1 _ fun p => by
    have heq : (fun t : ℝ => s (p + t • b3 1)) = fun _ => s p := by funext t; simp [s, b3]
    rw [heq]; exact hasDerivAt_const 0 _
  have hds2 : dR 2 s = c := hd_line hs_cd 2 _ fun p => by
    have heq : (fun t : ℝ => s (p + t • b3 2)) = fun t => Real.sin (p 2 + t) := by
      funext t; simp [s, b3]
    rw [heq]
    have h := (Real.hasDerivAt_sin (p 2 + 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (p 2))
    refine h.congr_deriv ?_; dsimp only [c]; simp only [add_zero]; ring
  have hzero_bd : ∀ k : ℕ, IsBoundedContDiff k (fun _ : R3 => (0 : ℝ)) := fun k =>
    ⟨contDiff_const, fun j _ => ⟨0, fun p => by
      have hz : iteratedFDeriv ℝ j (fun _ : R3 => (0 : ℝ)) p = 0 := by
        cases j with
        | zero => ext m; simp
        | succ m => exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m) (0 : ℝ)) p
      rw [hz, norm_zero]⟩⟩
  intro n
  induction n with
  | zero =>
    have h0 : ∀ {f : R3 → ℝ}, ContDiff ℝ ⊤ f → (∃ C, ∀ p, |f p| ≤ C) → IsBoundedContDiff 0 f :=
      fun hf ⟨C, hC⟩ => ⟨hf.of_le le_top, fun k hk => by
        have hk0 : k = 0 := Nat.le_zero.mp hk; subst hk0
        exact ⟨C, fun p => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hC p⟩⟩
    exact ⟨h0 hu_cd hu_bd, h0 hv0_cd hv0_bd, h0 hv1_cd hv1_bd, h0 hw_cd hw_bd,
      h0 hc_cd hc_bd, h0 hs_cd hs_bd⟩
  | succ m ih =>
    obtain ⟨ihu, ihv0, ihv1, ihw, ihc, ihs⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact isBoundedContDiff_R3_succ' (hu_cd.of_le le_top) hu_bd
        (hdu0 ▸ isBoundedContDiff_R3_const_mul' _ (isBoundedContDiff_R3_mul' ihv0 ihu))
        (hdu1 ▸ isBoundedContDiff_R3_const_mul' _ (isBoundedContDiff_R3_mul' ihv1 ihu))
        (hdu2 ▸ hzero_bd m)
    · exact isBoundedContDiff_R3_succ' (hv0_cd.of_le le_top) hv0_bd
        (hdv0_0 ▸ isBoundedContDiff_R3_add' ihu
          (isBoundedContDiff_R3_const_mul' _ (isBoundedContDiff_R3_mul' ihv0 ihv0)))
        (hdv0_1 ▸ isBoundedContDiff_R3_const_mul' _ (isBoundedContDiff_R3_mul' ihv1 ihv0))
        (hdv0_2 ▸ hzero_bd m)
    · exact isBoundedContDiff_R3_succ' (hv1_cd.of_le le_top) hv1_bd
        (hdv1_0 ▸ isBoundedContDiff_R3_const_mul' _ (isBoundedContDiff_R3_mul' ihv0 ihv1))
        (hdv1_1 ▸ isBoundedContDiff_R3_add' ihu
          (isBoundedContDiff_R3_const_mul' _ (isBoundedContDiff_R3_mul' ihv1 ihv1)))
        (hdv1_2 ▸ hzero_bd m)
    · exact isBoundedContDiff_R3_succ' (hw_cd.of_le le_top) hw_bd
        (hdw0 ▸ isBoundedContDiff_R3_const_mul' _
          (isBoundedContDiff_R3_mul' (isBoundedContDiff_R3_mul' ihv0 ihu) ihw))
        (hdw1 ▸ isBoundedContDiff_R3_const_mul' _
          (isBoundedContDiff_R3_mul' (isBoundedContDiff_R3_mul' ihv1 ihu) ihw))
        (hdw2 ▸ hzero_bd m)
    · exact isBoundedContDiff_R3_succ' (hc_cd.of_le le_top) hc_bd
        (hdc0 ▸ hzero_bd m) (hdc1 ▸ hzero_bd m)
        (hdc2 ▸ isBoundedContDiff_R3_const_mul' _ ihs)
    · exact isBoundedContDiff_R3_succ' (hs_cd.of_le le_top) hs_bd
        (hds0 ▸ hzero_bd m) (hds1 ▸ hzero_bd m) (hds2 ▸ ihc)

/-- `boundedHypConfFactor ε` (`0 < ε ≤ 1`, `0 < L`, `L ^ 2 < 2`) satisfies ALL geodesic flow
hypotheses AND strict negative curvature `K < 0` everywhere on `[-L/2, L/2]²`! -/
theorem boundedHypConfFactor_satisfies_flow_hypotheses {ε L : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1)
    (hL : 0 < L) (hL2 : L ^ 2 < 2) :
    ∃ (M K : ℝ≥0) (hM : ∀ p, ‖geodesicVecField (boundedHypConfFactor ε) p‖ ≤ M)
      (hK : LipschitzWith K (geodesicVecField (boundedHypConfFactor ε))),
      IsBoundedContDiff 3 (geodesicVecField (boundedHypConfFactor ε)) ∧
      (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        gaussCurv2D (boundedHypConfFactor ε) (mk2 x y) < 0) ∧
      IsGeodesicallyConvexSquare (L / 2) hM hK ∧
      HasUniformEscapeTime L (4 * L + 1) hM hK := by
  obtain ⟨hu, hv0, hv1, hw, hc, hs⟩ := boundedHyp_generators_boundedContDiff hε 3
  have hcomp0 : IsBoundedContDiff 3
      (fun p : R3 => Real.exp (-boundedHypConfFactor ε (xy2 p)) * Real.cos (p 2)) :=
    isBoundedContDiff_R3_mul' hw hc
  have hcomp1 : IsBoundedContDiff 3
      (fun p : R3 => Real.exp (-boundedHypConfFactor ε (xy2 p)) * Real.sin (p 2)) :=
    isBoundedContDiff_R3_mul' hw hs
  have hcomp2 : IsBoundedContDiff 3 (fun p : R3 =>
      Real.exp (-boundedHypConfFactor ε (xy2 p)) *
        (-d2 0 (boundedHypConfFactor ε) (xy2 p) * Real.sin (p 2) +
          d2 1 (boundedHypConfFactor ε) (xy2 p) * Real.cos (p 2))) := by
    have heq : (fun p : R3 =>
        Real.exp (-boundedHypConfFactor ε (xy2 p)) *
          (-d2 0 (boundedHypConfFactor ε) (xy2 p) * Real.sin (p 2) +
            d2 1 (boundedHypConfFactor ε) (xy2 p) * Real.cos (p 2))) =
        fun p : R3 =>
          (-2 * ε) * (((p 0 * (1 + p 0 ^ 2 + p 1 ^ 2)⁻¹) * (1 + p 0 ^ 2 + p 1 ^ 2)⁻¹) *
            (Real.exp (-boundedHypConfFactor ε (xy2 p)) * Real.sin (p 2))) +
          (2 * ε) * (((p 1 * (1 + p 0 ^ 2 + p 1 ^ 2)⁻¹) * (1 + p 0 ^ 2 + p 1 ^ 2)⁻¹) *
            (Real.exp (-boundedHypConfFactor ε (xy2 p)) * Real.cos (p 2))) := by
      funext p
      rw [d2_boundedHypConfFactor_0, d2_boundedHypConfFactor_1]
      simp only [xy2_apply_0, xy2_apply_1, div_eq_mul_inv, ← inv_pow]; ring
    rw [heq]
    exact isBoundedContDiff_R3_add'
      (isBoundedContDiff_R3_const_mul' _
        (isBoundedContDiff_R3_mul' (isBoundedContDiff_R3_mul' hv0 hu) hcomp1))
      (isBoundedContDiff_R3_const_mul' _
        (isBoundedContDiff_R3_mul' (isBoundedContDiff_R3_mul' hv1 hu) hcomp0))
  have hW_bd : IsBoundedContDiff 3 (geodesicVecField (boundedHypConfFactor ε)) := by
    let smB : Fin 3 → ℝ →L[ℝ] R3 := fun i =>
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b3 i)
    let g0 : R3 → R3 := (smB 0) ∘
      (fun p : R3 => Real.exp (-boundedHypConfFactor ε (xy2 p)) * Real.cos (p 2))
    let g1 : R3 → R3 := (smB 1) ∘
      (fun p : R3 => Real.exp (-boundedHypConfFactor ε (xy2 p)) * Real.sin (p 2))
    let g2 : R3 → R3 := (smB 2) ∘ (fun p : R3 => Real.exp (-boundedHypConfFactor ε (xy2 p)) *
        (-d2 0 (boundedHypConfFactor ε) (xy2 p) * Real.sin (p 2) +
          d2 1 (boundedHypConfFactor ε) (xy2 p) * Real.cos (p 2)))
    have hsplit : geodesicVecField (boundedHypConfFactor ε) = (g0 + g1) + g2 := by
      funext p; ext j
      fin_cases j <;>
        simp [geodesicVecField, mk3, g0, g1, g2, smB, ContinuousLinearMap.smulRight_apply, b3]
    rw [hsplit]
    have hcd0 : ContDiff ℝ (3 : ℕ) g0 := (smB 0).contDiff.comp hcomp0.1
    have hcd1 : ContDiff ℝ (3 : ℕ) g1 := (smB 1).contDiff.comp hcomp1.1
    have hcd2 : ContDiff ℝ (3 : ℕ) g2 := (smB 2).contDiff.comp hcomp2.1
    have hcd01 : ContDiff ℝ (3 : ℕ) (g0 + g1) := hcd0.add hcd1
    refine ⟨hcd01.add hcd2, fun k hk => ?_⟩
    obtain ⟨C0, hC0⟩ := hcomp0.2 k hk
    obtain ⟨C1, hC1⟩ := hcomp1.2 k hk
    obtain ⟨C2, hC2⟩ := hcomp2.2 k hk
    refine ⟨‖smB 0‖ * max C0 0 + ‖smB 1‖ * max C1 0 + ‖smB 2‖ * max C2 0, fun p => ?_⟩
    rw [iteratedFDeriv_add_apply (hcd01.of_le (by exact_mod_cast hk)).contDiffAt
        (hcd2.of_le (by exact_mod_cast hk)).contDiffAt,
      iteratedFDeriv_add_apply (hcd0.of_le (by exact_mod_cast hk)).contDiffAt
        (hcd1.of_le (by exact_mod_cast hk)).contDiffAt]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact ((smB 0).norm_iteratedFDeriv_comp_left
        ((hcomp0.1.of_le (by exact_mod_cast hk)).contDiffAt (x := p)) le_rfl).trans
        (mul_le_mul_of_nonneg_left ((hC0 p).trans (le_max_left _ _)) (norm_nonneg _))
    · exact ((smB 1).norm_iteratedFDeriv_comp_left
        ((hcomp1.1.of_le (by exact_mod_cast hk)).contDiffAt (x := p)) le_rfl).trans
        (mul_le_mul_of_nonneg_left ((hC1 p).trans (le_max_left _ _)) (norm_nonneg _))
    · exact ((smB 2).norm_iteratedFDeriv_comp_left
        ((hcomp2.1.of_le (by exact_mod_cast hk)).contDiffAt (x := p)) le_rfl).trans
        (mul_le_mul_of_nonneg_left ((hC2 p).trans (le_max_left _ _)) (norm_nonneg _))
  obtain ⟨M0, hM0⟩ := hW_bd.2 0 (by norm_num)
  obtain ⟨K0, hK0⟩ := hW_bd.2 1 (by norm_num)
  set M : ℝ≥0 := Real.toNNReal (max M0 0)
  set K : ℝ≥0 := Real.toNNReal (max K0 0)
  have hM : ∀ p : R3, ‖geodesicVecField (boundedHypConfFactor ε) p‖ ≤ M := fun p => by
    have h := hM0 p
    rw [norm_iteratedFDeriv_zero] at h
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    exact h.trans (le_max_left _ _)
  have hK : LipschitzWith K (geodesicVecField (boundedHypConfFactor ε)) := by
    refine lipschitzWith_of_nnNorm_fderiv_le (hW_bd.1.differentiable (by norm_num)) fun p => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _)]
    have h := hK0 p
    rw [norm_iteratedFDeriv_one] at h
    exact h.trans (le_max_left _ _)
  refine ⟨M, K, hM, hK, hW_bd, fun x hx y hy => ?_,
    boundedHypConfFactor_convex_square hε (L / 2) (half_pos hL) hM hK,
    boundedHypConfFactor_uniform_escape hε hε_le hL hM hK⟩
  have hx2 : x ^ 2 ≤ (L / 2) ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_pos (half_pos hL), abs_le]; exact ⟨by linarith [hx.1], hx.2⟩)
  have hy2 : y ^ 2 ≤ (L / 2) ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_pos (half_pos hL), abs_le]; exact ⟨by linarith [hy.1], hy.2⟩)
  exact gaussCurv2D_boundedHypConfFactor_neg hε (by simp [mk2]; nlinarith)

/-- **Explicit Strictly Negatively Curved Non-Vacuity Witness (AH58):**
On `Q₁` (`L = 1`) with strictly negatively curved conformal factor
`μ(x₁, x₂) = -(1/4) / (1 + x₁² + x₂²)` (`K < 0` everywhere on `[-1/2, 1/2]²`) and non-constant
`C^∞` conformal factor `c(x) = 1 + ½ χ_{1/2}(x₁, x₂) cos(x₀)` (which is **non-constant even on
the endcap faces `x₀ = ±1/2`**!):
1. `ctaAnisoMatR μ c` is globally uniformly elliptic `IsAnisoElliptic (1/4) 2`,
2. ALL hypotheses of `nonvacuous_dksu_curved_anisotropic_calderon_3D_H1` hold simultaneously
   (including `HasEqualWeakH1AnisoDtN`, strict negative curvature `K < 0`, geodesic convexity,
   uniform escape time `T = 5`, and vanishing attenuated X-ray integrals),
3. `c` is genuinely non-constant on `Q₁` (`c(0, 0, 0) = 3/2 ≠ 1 = c(0, 1/2, 0)`),
4. `ctaAnisoMatR μ c` admits a unique weak `H¹(Q₁)` Dirichlet solution for the smooth corner
   trace `‖x - (1/2, 1/2, 1/2)‖²` (`corner_trace_dirichlet_solvable`)! -/
theorem nonvacuous_dksu_curved_witness_3D :
    let L : ℝ := 1
    let hL : 0 < L := zero_lt_one
    let μ : R2 → ℝ := boundedHypConfFactor (1 / 4)
    let c : R3 → ℝ := fun x => 1 + (1 / 2) * boxCutoff2D (half_pos hL) (yz2 x) * Real.cos (x 0)
    let hμ_c3 : ContDiff ℝ 3 μ := (boundedHypConfFactor_contDiff (1 / 4)).of_le le_top
    let hc_c5 : ContDiff ℝ 5 c :=
      contDiff_const.add
        ((contDiff_const.mul
          (((contDiff_boxCutoff2D (half_pos hL)).of_le (by simp)).comp
            (contDiff_yz2.of_le le_top))).mul
          (Real.contDiff_cos.comp
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff |>.of_le le_top))
    ∃ (c_min C_max : ℝ) (hc_min : 0 < c_min)
      (hE : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c))
      (M K : ℝ≥0) (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M)
      (hK : LipschitzWith K (geodesicVecField μ)),
      (c (mk3 0 0 0) ≠ c (mk3 0 (1 / 2) 0)) ∧
      (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        gaussCurv2D μ (mk2 x y) < 0) ∧
      IsBoundedContDiff 3 (geodesicVecField μ) ∧
      IsGeodesicallyConvexSquare (L / 2) hM hK ∧
      HasUniformEscapeTime L 5 hM hK ∧
      HasEqualWeakH1AnisoDtN hL hc_min
        (fun i k => (contDiff_ctaAnisoMatR (n := 0) (contDiff_zero.mpr hμ_c3.continuous)
          (contDiff_zero.mpr hc_c5.continuous) i k).continuous)
        (fun i k => (contDiff_ctaAnisoMatR (n := 0) (contDiff_zero.mpr hμ_c3.continuous)
          (contDiff_zero.mpr hc_c5.continuous) i k).continuous)
        hE hE ∧
      (∃! u : H1Box3 L,
        u - embH1 L hL (cornerSqTrace L) ((contDiff_cornerSqTrace L).of_le (by simp)) ∈
          H10Box3 L hL ∧
        ∀ e ∈ H10Box3 L hL, h1AnisoBilin L (ctaAnisoMatR μ c) u e = 0) := by
  intro L hL μ c hμ_c3 hc_c5
  have hbox_mem : ∀ q : R2, 0 ≤ boxCutoff2D (half_pos hL) q ∧ boxCutoff2D (half_pos hL) q ≤ 1 := by
    intro q
    let b : ContDiffBump (0 : ℝ) := ⟨3 * (L / 2) / 4, L / 2, by positivity, by linarith⟩
    change 0 ≤ b (q 0) * b (q 1) ∧ b (q 0) * b (q 1) ≤ 1
    exact ⟨mul_nonneg b.nonneg b.nonneg,
      by nlinarith [b.nonneg (x := q 0), b.nonneg (x := q 1),
        b.le_one (x := q 0), b.le_one (x := q 1)]⟩
  have hc_bd : ∀ x : R3, (1 / 2 : ℝ) ≤ c x ∧ c x ≤ 3 / 2 := fun x => by
    obtain ⟨hb0, hb1⟩ := hbox_mem (yz2 x)
    have hcos := abs_le.mp (Real.abs_cos_le_one (x 0))
    dsimp only [c]; constructor <;> nlinarith
  have hexp_lo : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have h1 := Real.add_one_le_exp (1 / 2 : ℝ)
    have h2 : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by rw [← Real.exp_add]; simp
    have h3 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      have he4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    nlinarith [Real.exp_pos (-(1 / 2 : ℝ))]
  have hE : IsAnisoElliptic (1 / 4) 2 (ctaAnisoMatR μ c) := fun x => by
    refine ⟨?_, fun v => ?_⟩
    · ext i k
      by_cases hik : i = k
      · subst hik; simp [Matrix.transpose_apply, ctaAnisoMatR_apply_eq]
      · simp [Matrix.transpose_apply, ctaAnisoMatR_apply_eq, hik, Ne.symm hik]
    · have hdot : dotProduct v ((ctaAnisoMatR μ c x).mulVec v) =
          c x * Real.exp (2 * μ (yz2 x)) * v 0 ^ 2 + c x * v 1 ^ 2 + c x * v 2 ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, ctaAnisoMatR]; ring
      have hsum : ∑ i : Fin 3, v i ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := Fin.sum_univ_three _
      rw [hdot, hsum]
      obtain ⟨hμ_lo, hμ_hi⟩ := boundedHypConfFactor_bounds (by norm_num : (0 : ℝ) ≤ 1 / 4) (yz2 x)
      have he_lo : (1 / 2 : ℝ) ≤ Real.exp (2 * μ (yz2 x)) :=
        hexp_lo.trans (Real.exp_le_exp.mpr (by linarith))
      have he_hi : Real.exp (2 * μ (yz2 x)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      obtain ⟨hc_lo, hc_hi⟩ := hc_bd x
      have hce_lo : (1 / 4 : ℝ) ≤ c x * Real.exp (2 * μ (yz2 x)) := by nlinarith
      have hce_hi : c x * Real.exp (2 * μ (yz2 x)) ≤ 2 := by nlinarith
      constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  obtain ⟨M, K, hM, hK, hW_c3, hK_neg, hconv, hesc⟩ :=
    boundedHypConfFactor_satisfies_flow_hypotheses (ε := 1 / 4) (L := 1)
      (by norm_num) (by norm_num) zero_lt_one (by norm_num)
  have hesc5 : HasUniformEscapeTime L 5 hM hK := by
    rw [show (4 : ℝ) * 1 + 1 = 5 by norm_num] at hesc
    exact hesc
  have hne : c (mk3 0 0 0) ≠ c (mk3 0 (1 / 2) 0) := by
    have h0 : c (mk3 0 0 0) = 3 / 2 := by
      dsimp only [c]
      have h1 : boxCutoff2D (half_pos hL) (yz2 (mk3 0 0 0)) = 1 :=
        boxCutoff2D_eq_one (half_pos hL) (by simp [L, yz2, mk2, mk3]; norm_num)
          (by simp [L, yz2, mk2, mk3]; norm_num)
      rw [h1]; simp [mk3]; norm_num
    have h1 : c (mk3 0 (1 / 2) 0) = 1 := by
      dsimp only [c]
      have hz : boxCutoff2D (half_pos hL) (yz2 (mk3 0 (1 / 2) 0)) = 0 :=
        boxCutoff2D_eq_zero (half_pos hL) (Or.inl (by simp [L, yz2, mk2, mk3]))
      rw [hz]; ring
    rw [h0, h1]; norm_num
  refine ⟨1 / 4, 2, by norm_num, hE, M, K, hM, hK, hne, hK_neg, hW_c3, hconv, hesc5,
    hasEqualWeakH1AnisoDtN_refl hL (by norm_num) _ hE,
    corner_trace_dirichlet_solvable hL (by norm_num)
      (fun i k => (contDiff_ctaAnisoMatR (n := 0) (contDiff_zero.mpr hμ_c3.continuous)
        (contDiff_zero.mpr hc_c5.continuous) i k).continuous) hE⟩

/-- **AH58 CAPSTONE — Non-Vacuous Weak `H¹(Q_L)` Curved DKSU 3D Anisotropic Calderón:**
Bundles all five pillars:
1. All-6-face curved CTA boundary determination directly from `HasEqualWeakH1AnisoDtN`
   (`cta_bdry_value_determination_3D_H1`),
2. Attenuated geodesic flow–integral transport passage
   (`attenuated_geodesic_flow_transport_solution_of_vanishing_xray`),
3. Automatic geodesic-flow Poincaré inequality with `D = √2 T` (`geodesic_flow_poincare_2D`),
4. Full non-vacuous weak `H¹(Q_L)` curved DKSU conformal uniqueness
   (`nonvacuous_dksu_curved_anisotropic_calderon_3D_H1`),
5. Explicit strictly negatively curved (`K < 0`) non-constant smooth witness with corner-trace
   weak `H¹(Q₁)` Dirichlet solvability (`nonvacuous_dksu_curved_witness_3D`). -/
theorem nonvacuous_dksu_curved_calderon_3D_capstone :
    (∀ {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
      {μ : R2 → ℝ} {c₁ c₂ : R3 → ℝ}
      (hμ : ContDiff ℝ 1 μ) (hc₁ : ContDiff ℝ 1 c₁) (hc₂ : ContDiff ℝ 1 c₂),
      (∀ x, 0 < c₁ x) → (∀ x, 0 < c₂ x) →
      ∀ (hE₁ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₁))
        (hE₂ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₂)),
      HasEqualWeakH1AnisoDtN hL hc_min
        (fun i k => (contDiff_ctaAnisoMatR (n := 0) (contDiff_zero.mpr hμ.continuous)
          (contDiff_zero.mpr hc₁.continuous) i k).continuous)
        (fun i k => (contDiff_ctaAnisoMatR (n := 0) (contDiff_zero.mpr hμ.continuous)
          (contDiff_zero.mpr hc₂.continuous) i k).continuous)
        hE₁ hE₂ →
      ∀ p ∈ boxBdry3 L, c₁ p = c₂ p) ∧
    (∀ {L T : ℝ} (hL : 0 < L) {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ) {M K : ℝ≥0}
      (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ)),
      IsBoundedContDiff 1 (geodesicVecField μ) →
      HasUniformEscapeTime L T hM hK →
      ∀ {w : R3 → ℝ}, ContDiff ℝ 2 w →
      (∀ p : R3, w (p + mk3 0 0 (2 * Real.pi)) = w p) →
      (∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → w p = 0) →
      smNormSq L μ w ≤ ((Real.sqrt 2 * T) ^ 2 / 2) * smNormSq L μ (vfX μ w)) ∧
    (∀ {L T c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
      {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ),
      (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        gaussCurv2D μ (mk2 x y) ≤ 0) →
      ∀ {M K : ℝ≥0} (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M)
        (hK : LipschitzWith K (geodesicVecField μ)),
      IsBoundedContDiff 3 (geodesicVecField μ) →
      IsGeodesicallyConvexSquare (L / 2) hM hK →
      HasUniformEscapeTime L T hM hK →
      ∀ {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 5 c₁) (hc₂ : ContDiff ℝ 5 c₂),
      (∀ x, 0 < c₁ x) → (∀ x, 0 < c₂ x) →
      (∀ x : R3, (L / 2 < |x 1| ∨ L / 2 < |x 2|) → c₁ x = c₂ x) →
      ∀ (hE₁ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₁))
        (hE₂ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₂)),
      HasEqualWeakH1AnisoDtN hL hc_min
        (fun i k => (contDiff_ctaAnisoMatR (n := 0) (contDiff_zero.mpr hμ.continuous)
          (contDiff_zero.mpr hc₁.continuous) i k).continuous)
        (fun i k => (contDiff_ctaAnisoMatR (n := 0) (contDiff_zero.mpr hμ.continuous)
          (contDiff_zero.mpr hc₂.continuous) i k).continuous)
        hE₁ hE₂ →
      (∀ lam : ℝ, |lam| < 1 / T → ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
        ∫ t in (-T)..T, ((Real.exp (lam * t) : ℝ) : ℂ) *
          partialFourierX0 L (fun x => ctaPotential μ c₁ x - ctaPotential μ c₂ x) lam
            (xy2 (geodesicFlow2D hM hK t p)) = 0) →
      ∀ x ∈ boxSetND b3 L, c₁ x = c₂ x) ∧
    (∃ (c_min C_max : ℝ) (_ : 0 < c_min)
      (_ : IsAnisoElliptic c_min C_max
        (ctaAnisoMatR (boundedHypConfFactor (1 / 4))
          (fun x => 1 + (1 / 2) * boxCutoff2D (half_pos zero_lt_one) (yz2 x) * Real.cos (x 0))))
      (M K : ℝ≥0)
      (hM : ∀ p, ‖geodesicVecField (boundedHypConfFactor (1 / 4)) p‖ ≤ M)
      (hK : LipschitzWith K (geodesicVecField (boundedHypConfFactor (1 / 4)))),
      (∀ x ∈ Set.Icc (-(1 : ℝ) / 2) (1 / 2), ∀ y ∈ Set.Icc (-(1 : ℝ) / 2) (1 / 2),
        gaussCurv2D (boundedHypConfFactor (1 / 4)) (mk2 x y) < 0) ∧
      IsBoundedContDiff 3 (geodesicVecField (boundedHypConfFactor (1 / 4))) ∧
      IsGeodesicallyConvexSquare ((1 : ℝ) / 2) hM hK ∧
      HasUniformEscapeTime 1 5 hM hK ∧
      ∃! u : H1Box3 1,
        u - embH1 1 zero_lt_one (cornerSqTrace 1) ((contDiff_cornerSqTrace 1).of_le (by simp)) ∈
          H10Box3 1 zero_lt_one ∧
        ∀ e ∈ H10Box3 1 zero_lt_one,
          h1AnisoBilin 1 (ctaAnisoMatR (boundedHypConfFactor (1 / 4))
            (fun x => 1 + (1 / 2) * boxCutoff2D (half_pos zero_lt_one) (yz2 x) * Real.cos (x 0)))
            u e = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ hL hc_min _ _ _ hμ hc₁ hc₂ h1 h2 hE₁ hE₂ hdtn
    exact (cta_bdry_value_determination_3D_H1 hL hc_min hμ hc₁ hc₂ h1 h2 hE₁ hE₂ hdtn).1
  · intro _ _ hL _ hμ _ _ hM hK hW hesc _ hw hper hsupp
    exact geodesic_flow_poincare_2D hL hμ hM hK hW hesc hw hper hsupp
  · intro _ _ _ _ hL hc_min _ hμ hKc _ _ hM hK hW hconv hesc _ _ hc₁ hc₂ h1 h2 hext hE₁ hE₂
      hdtn hxray
    exact nonvacuous_dksu_curved_anisotropic_calderon_3D_H1 hL hc_min hμ hKc hM hK hW hconv hesc
      hc₁ hc₂ h1 h2 hext hE₁ hE₂ hdtn hxray
  · obtain ⟨c_min, C_max, hc_min, hE, M, K, hM, hK, _, hK_neg, hW, hconv, hesc, _, hcorner⟩ :=
      nonvacuous_dksu_curved_witness_3D
    exact ⟨c_min, C_max, hc_min, hE, M, K, hM, hK, hK_neg, hW, hconv, hesc, hcorner⟩

end NonVacuousCurvedDKSU

end MathlibExt.Analysis.Scattering.NonVacuousDKSUAnisotropicCalderon3D
