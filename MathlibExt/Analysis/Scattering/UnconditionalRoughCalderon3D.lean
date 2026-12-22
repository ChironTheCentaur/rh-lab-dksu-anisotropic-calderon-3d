/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import MathlibExt.Analysis.Scattering.NonVacuousAnisotropicCalderon3D
public import MathlibExt.Analysis.Scattering.RoughCalderonEndToEnd3D

/-!
# Full Unconditional 3D Calderón Uniqueness on `Q_L` without Boundary Normalization (AH56)

Removes the `γ₁ = γ₂ = 1` near `∂Q_L` (`tsupport (γ_j - 1) ⊆ X Subset Q_L`) hypothesis from our
non-vacuous end-to-end 3D Calderón theorems (`AH54`, `AH55`), proving global uniqueness on
`closedBox3 L` directly from the Hilbert-space weak conormal DtN pairing `HasEqualWeakH1AnisoDtN`
for **arbitrary** positive `C^{1,α}` (`1 / 2 < α ≤ 1`) and `C²` isotropic conductivities on `ℝ³`.

## Architecture
1. **Section 1 (Smooth Quintic Cutoff, Cube-Face Isometries & Domain Extension of Weak `H¹` DtN):**
   - `quinticRamp`, `boxCutoff1D`, `boxCutoff3D`: explicit `C²` cutoffs via `clamp01`.
   - `hasEqualWeakH1AnisoDtN_extend_domain`: domain monotonicity — equal weak `H¹(Q_L)` DtN plus
     agreement outside `Q_L` implies equal weak `H¹(Q_{L'})` DtN on every larger cube `L' > L`.
   - `faceIso` & `hasEqualWeakH1AnisoDtN_comp_faceIso`: invariance of `HasEqualWeakH1AnisoDtN`
     under all 6 orthogonal cube-face symmetries.
2. **Section 2 (Full `C^{1,α}` Boundary Value & Gradient Determination on All of `∂Q_L`):**
   - Value determination `γ₁ = γ₂` on all 6 faces (via `rough_holder_aniso_bdry_energy_asymp_3D_H1`
     + `faceIso`) and on all of `boxBdry3 L` (including edges and corners) by continuity.
   - Weighted 1D Hardy inequality `h10_weighted_exp_hardy_3D`, `C¹`-coefficient weighted weak `H¹`
     a priori bound, and harmonic exponential probe `normProbe3D` proving `∂_ν γ₁ = ∂_ν γ₂` and
     full Fréchet derivative equality `fderiv ℝ γ₁ = fderiv ℝ γ₂` on all of `boxBdry3 L` with ZERO
     second derivatives on `γ₁, γ₂`.
3. **Section 3 (Corner-Safe `C^{1,α}` Gluing, Unconditional 3D Uniqueness & Non-Vacuity):**
   - `gluedCond3D`: glues `γ₂` inside `closedBox3 L` to `1 + ψ · (γ₁ - 1)` outside, proving exact
     `C^{1,α}(ℝ³)` regularity across faces, edges, and corners via a line-segment boundary crossing
     lemma.
   - `unconditional_rough_c1_alpha_calderon_3D_H1`, `unconditional_c2_calderon_3D_H1`, explicit
     non-vacuity witness `unconditional_calderon_3D_nonvacuous` (`γ(x) = 2 + cos(x₀)` with `γ ≠ 1`
     on `∂Q_L`), and `unconditional_rough_calderon_3D_capstone`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.UnconditionalRoughCalderon3D

open MeasureTheory Filter Topology Real Matrix Laplacian
open scoped BigOperators RealInnerProductSpace ENNReal Matrix ComplexConjugate
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.NonVacuousAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.RoughCalderonEndToEnd3D

/-- Two-dimensional Euclidean space `ℝ²` for tangential box coordinates. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-! ## Section 1: Smooth Quintic Cutoff, Cube-Face Isometries & Domain Extension of Weak `H¹` DtN -/

section CutoffAndDomainExtension

/-- Closed boundary of the cube `[-L/2, L/2]³` (including all 6 faces, 12 edges, and 8 corners). -/
def boxBdry3 (L : ℝ) : Set R3 :=
  { x : R3 | x ∈ closedBox3 L ∧ ∃ j : Fin 3, |x j| = L / 2 }

/-- Open interior cube `(-L/2, L/2)³`. -/
def openBox3 (L : ℝ) : Set R3 :=
  { x : R3 | ∀ j : Fin 3, |x j| < L / 2 }

private lemma b3_eq_single (j : Fin 3) : b3 j = EuclideanSpace.single j (1 : ℝ) := by
  ext i; simp [b3, EuclideanSpace.basisFun_apply]

private lemma b3_coord (j i : Fin 3) : (b3 j) i = if i = j then 1 else 0 := by
  simp [b3, EuclideanSpace.basisFun_apply]

private lemma single_coord (j i : Fin 3) :
    (EuclideanSpace.single j (1 : ℝ) : R3) i = if i = j then 1 else 0 := by
  rw [← b3_eq_single]; exact b3_coord j i

private lemma inner_b3_eq (j : Fin 3) (x : R3) : ⟪b3 j, x⟫ = x j := by
  rw [b3_eq_single, real_inner_comm, EuclideanSpace.inner_single_right]
  simp

private lemma integrableOn_boxSetND_real_3D (L : ℝ) {f : R3 → ℝ} (hf : Continuous f) :
    IntegrableOn f (boxSetND b3 L) volume :=
  (integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp hf)).re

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
  refine forall_congr' fun j => ?_
  rw [abs_le, neg_div]

private lemma isOpen_openBox3 (L : ℝ) : IsOpen (openBox3 L) := by
  have heq : openBox3 L = ⋂ j : Fin 3, { x : R3 | |x j| < L / 2 } := by
    ext x; simp [openBox3]
  rw [heq]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt (EuclideanSpace.proj j).continuous.abs continuous_const

private lemma openBox3_subset_boxSetND {L : ℝ} : openBox3 L ⊆ boxSetND b3 L := by
  intro x hx
  rw [mem_boxSetND_b3_iff]
  intro j
  have hj := abs_lt.mp (hx j)
  exact ⟨by linarith, hj.2.le⟩

private lemma openBox3_ae_eq_boxSetND {L : ℝ} :
    (openBox3 L : Set R3) =ᵐ[volume] boxSetND b3 L := by
  refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
  · rw [Set.sdiff_eq_empty.mpr openBox3_subset_boxSetND, measure_empty]
  · have hsub : boxSetND b3 L \ openBox3 L ⊆ ⋃ j : Fin 3, { x : R3 | x j = L / 2 } := by
      intro x ⟨h1, h2⟩
      rw [mem_boxSetND_b3_iff] at h1
      simp only [openBox3, Set.mem_ofPred_eq, not_forall, not_lt] at h2
      obtain ⟨j, hj⟩ := h2
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      have h1j := h1 j
      rcases abs_cases (x j) with ⟨ha, _⟩ | ⟨ha, _⟩
      · rw [ha] at hj; change x j = L / 2; linarith
      · rw [ha] at hj; change x j = L / 2; linarith
    refine measure_mono_null hsub (measure_iUnion_null fun j => ?_)
    let f : R3 →ₗ[ℝ] ℝ := (EuclideanSpace.proj j).toLinearMap
    have hpre : { x : R3 | x j = L / 2 } =
        (fun x : R3 => x + (-(L / 2)) • b3 j) ⁻¹' (LinearMap.ker f : Set R3) := by
      ext x
      change x j = L / 2 ↔ (x + (-(L / 2)) • b3 j) j = 0
      have hb : (b3 j) j = 1 := by rw [b3_coord]; simp
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb, mul_one]
      constructor <;> intro h <;> linarith
    have hne : (LinearMap.ker f : Submodule ℝ R3) ≠ ⊤ := by
      intro htop
      have hmem : b3 j ∈ LinearMap.ker f := by rw [htop]; trivial
      have h0 : (b3 j) j = 0 := hmem
      have h1 : (b3 j) j = 1 := by rw [b3_coord]; simp
      linarith
    rw [hpre, MeasureTheory.measure_preimage_add_right]
    exact MeasureTheory.Measure.addHaar_submodule volume (LinearMap.ker f) hne

private lemma volume_real_boxSetND_b3 {L : ℝ} (hL : 0 < L) :
    volume.real (boxSetND b3 L) = L ^ 3 := by
  let e := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hpre : boxSetND b3 L = e '' boxCube 3 L := by
    ext x; constructor
    · intro hx; refine ⟨fun j => x j, fun j _ => ?_, rfl⟩
      have hxj := hx j
      simpa [b3, boxSetND, boxCube, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_left] using hxj
    · rintro ⟨y, hy, rfl⟩ j
      have hyj := hy j (Set.mem_univ j)
      simpa [b3, boxSetND, boxCube, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_left, e] using hyj
  rw [Measure.real, hpre, e.image_eq_preimage_symm,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage_emb
      e.symm.measurableEmbedding]
  unfold boxCube
  rw [MeasureTheory.volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [Real.volume_Ioc, ENNReal.toReal_pow]
  rw [show L / 2 - -L / 2 = L by ring, ENNReal.toReal_ofReal hL.le]

private lemma anisoWeakBilin_isoMat3_eq {L : ℝ} (γ : R3 → ℝ) (u v : R3 → ℝ) :
    anisoWeakBilin L (isoMat3 γ) u v =
      ∫ x in boxSetND b3 L, γ x * ∑ i : Fin 3, gradVec u x i * gradVec v x i := by
  unfold anisoWeakBilin anisoWeakEnergy
  refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
  simp only [isoMat3, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Clamping `t` onto `[0, 1]`. -/
def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

lemma clamp01_mem_Icc (t : ℝ) : 0 ≤ clamp01 t ∧ clamp01 t ≤ 1 := by
  unfold clamp01
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma clamp01_of_le_zero {t : ℝ} (ht : t ≤ 0) : clamp01 t = 0 := by
  unfold clamp01
  rw [min_eq_right (ht.trans zero_le_one), max_eq_left ht]

lemma clamp01_of_one_le {t : ℝ} (ht : 1 ≤ t) : clamp01 t = 1 := by
  unfold clamp01
  rw [min_eq_left ht, max_eq_right zero_le_one]

lemma clamp01_of_mem_Icc {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : clamp01 t = t := by
  unfold clamp01
  rw [min_eq_right h1, max_eq_right h0]

/-- `C²` quintic Hermite ramp from `0` (for `t ≤ 0`) to `1` (for `t ≥ 1`). -/
def quinticRamp (t : ℝ) : ℝ :=
  let u := clamp01 t
  u ^ 3 * (10 - 15 * u + 6 * u ^ 2)

/-- First derivative of `quinticRamp`. -/
def quinticRampDeriv (t : ℝ) : ℝ :=
  let u := clamp01 t
  30 * u ^ 2 * (1 - u) ^ 2

/-- Second derivative of `quinticRamp`. -/
def quinticRampDeriv2 (t : ℝ) : ℝ :=
  let u := clamp01 t
  60 * u * (1 - u) * (1 - 2 * u)

lemma quinticRamp_of_le_zero {t : ℝ} (ht : t ≤ 0) : quinticRamp t = 0 := by
  simp [quinticRamp, clamp01_of_le_zero ht]

lemma quinticRamp_of_one_le {t : ℝ} (ht : 1 ≤ t) : quinticRamp t = 1 := by
  simp [quinticRamp, clamp01_of_one_le ht]; norm_num

lemma quinticRamp_mem_Icc (t : ℝ) : 0 ≤ quinticRamp t ∧ quinticRamp t ≤ 1 := by
  unfold quinticRamp
  set u := clamp01 t
  obtain ⟨hu0, hu1⟩ := clamp01_mem_Icc t
  have h1 : 0 ≤ 1 - u := by linarith
  constructor
  · have hpos : 0 ≤ 10 - 15 * u + 6 * u ^ 2 := by
      have : 10 - 15 * u + 6 * u ^ 2 = 6 * (u - 5 / 4) ^ 2 + 5 / 8 := by ring
      nlinarith [sq_nonneg (u - 5 / 4)]
    positivity
  · have hdiff : 1 - u ^ 3 * (10 - 15 * u + 6 * u ^ 2) =
        (1 - u) ^ 3 * (1 + 3 * u + 6 * u ^ 2) := by ring
    have hnn : 0 ≤ (1 - u) ^ 3 * (1 + 3 * u + 6 * u ^ 2) := by positivity
    linarith

lemma continuous_quinticRampDeriv2 : Continuous quinticRampDeriv2 := by
  unfold quinticRampDeriv2
  exact (((continuous_const.mul continuous_clamp01).mul
    (continuous_const.sub continuous_clamp01)).mul
    (continuous_const.sub (continuous_const.mul continuous_clamp01)))

/-- Helper: global `HasDerivAt` for piecewise functions clamped to `[0, 1]` whose polynomial
derivative vanishes at both endpoints `0` and `1`. -/
private lemma hasDerivAt_clamped_poly {f f' p p' : ℝ → ℝ}
    (hleft : ∀ t ≤ 0, f t = p 0) (hmid : ∀ t, 0 ≤ t → t ≤ 1 → f t = p t)
    (hright : ∀ t, 1 ≤ t → f t = p 1)
    (hfp : ∀ t, HasDerivAt p (p' t) t) (hp'0 : p' 0 = 0) (hp'1 : p' 1 = 0)
    (hf'0 : ∀ t ≤ 0, f' t = 0) (hf'm : ∀ t, 0 ≤ t → t ≤ 1 → f' t = p' t)
    (hf'1 : ∀ t, 1 ≤ t → f' t = 0) (t : ℝ) :
    HasDerivAt f (f' t) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · rw [hf'0 t ht0.le]
    refine (hasDerivAt_const t (p 0)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht0] with s hs using hleft s hs.le
  · rw [hf'0 0 le_rfl]
    have hL : HasDerivWithinAt f 0 (Set.Iic 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (p 0)).hasDerivWithinAt.congr
        (fun s hs => hleft s hs) (hleft 0 le_rfl)
    have hR : HasDerivWithinAt f 0 (Set.Ici 0) 0 := by
      have hp0 : HasDerivWithinAt p 0 (Set.Ici 0) 0 := by
        simpa [hp'0] using (hfp 0).hasDerivWithinAt (s := Set.Ici 0)
      refine hp0.congr_of_eventuallyEq ?_ (hmid 0 le_rfl zero_le_one)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin]
        with s hs1 hs0 using hmid s hs0 (le_of_lt hs1)
    have hU : HasDerivWithinAt f 0 (Set.Iic 0 ∪ Set.Ici 0) 0 := hL.union hR
    rw [Set.Iic_union_Ici] at hU
    exact hU.hasDerivAt Filter.univ_mem
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · rw [hf'm t ht0.le ht1.le]
      refine (hfp t).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs using hmid s hs.1.le hs.2.le
    · rw [hf'1 1 le_rfl]
      have hL : HasDerivWithinAt f 0 (Set.Iic 1) 1 := by
        have hp1 : HasDerivWithinAt p 0 (Set.Iic 1) 1 := by
          simpa [hp'1] using (hfp 1).hasDerivWithinAt (s := Set.Iic 1)
        refine hp1.congr_of_eventuallyEq ?_ (hmid 1 zero_le_one le_rfl)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
          with s hs0 hs1 using hmid s (le_of_lt hs0) hs1
      have hR : HasDerivWithinAt f 0 (Set.Ici 1) 1 :=
        (hasDerivAt_const (1 : ℝ) (p 1)).hasDerivWithinAt.congr
          (fun s hs => hright s hs) (hright 1 le_rfl)
      have hU : HasDerivWithinAt f 0 (Set.Iic 1 ∪ Set.Ici 1) 1 := hL.union hR
      rw [Set.Iic_union_Ici] at hU
      exact hU.hasDerivAt Filter.univ_mem
    · rw [hf'1 t ht1.le]
      refine (hasDerivAt_const t (p 1)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht1] with s hs using hright s hs.le

lemma hasDerivAt_quinticRamp (t : ℝ) : HasDerivAt quinticRamp (quinticRampDeriv t) t := by
  refine hasDerivAt_clamped_poly
    (p := fun u => u ^ 3 * (10 - 15 * u + 6 * u ^ 2))
    (p' := fun u => 30 * u ^ 2 * (1 - u) ^ 2)
    (fun s hs => by simp [quinticRamp, clamp01_of_le_zero hs])
    (fun s h0 h1 => by simp [quinticRamp, clamp01_of_mem_Icc h0 h1])
    (fun s hs => by simp [quinticRamp, clamp01_of_one_le hs])
    (fun u => by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * u ^ 2) u := by
        simpa using hasDerivAt_pow 3 u
      have h2 : HasDerivAt (fun x : ℝ => 10 - 15 * x + 6 * x ^ 2) (-15 + 12 * u) u := by
        have ha := ((hasDerivAt_const u (10 : ℝ)).fun_sub
          ((hasDerivAt_id u).const_mul (15 : ℝ))).fun_add
          ((hasDerivAt_pow 2 u).const_mul (6 : ℝ))
        exact ha.congr_deriv (by ring)
      exact (h1.fun_mul h2).congr_deriv (by ring))
    (by ring) (by ring)
    (fun s hs => by simp [quinticRampDeriv, clamp01_of_le_zero hs])
    (fun s h0 h1 => by simp [quinticRampDeriv, clamp01_of_mem_Icc h0 h1])
    (fun s hs => by simp [quinticRampDeriv, clamp01_of_one_le hs]) t

lemma hasDerivAt_quinticRampDeriv (t : ℝ) :
    HasDerivAt quinticRampDeriv (quinticRampDeriv2 t) t := by
  refine hasDerivAt_clamped_poly
    (p := fun u => 30 * u ^ 2 * (1 - u) ^ 2)
    (p' := fun u => 60 * u * (1 - u) * (1 - 2 * u))
    (fun s hs => by simp [quinticRampDeriv, clamp01_of_le_zero hs])
    (fun s h0 h1 => by simp [quinticRampDeriv, clamp01_of_mem_Icc h0 h1])
    (fun s hs => by simp [quinticRampDeriv, clamp01_of_one_le hs])
    (fun u => by
      have h1 : HasDerivAt (fun x : ℝ => 30 * x ^ 2) (60 * u) u :=
        ((hasDerivAt_pow 2 u).const_mul 30).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (-2 * (1 - u)) u := by
        have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
          simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
        exact ((hasDerivAt_pow 2 (1 - u)).comp u hb).congr_deriv (by ring)
      exact (h1.fun_mul h2).congr_deriv (by ring))
    (by ring) (by ring)
    (fun s hs => by simp [quinticRampDeriv2, clamp01_of_le_zero hs])
    (fun s h0 h1 => by simp [quinticRampDeriv2, clamp01_of_mem_Icc h0 h1])
    (fun s hs => by simp [quinticRampDeriv2, clamp01_of_one_le hs]) t

lemma contDiff_quinticRamp : ContDiff ℝ 2 quinticRamp := by
  have hd1 : deriv quinticRamp = quinticRampDeriv :=
    funext fun t => (hasDerivAt_quinticRamp t).deriv
  have hd2 : deriv quinticRampDeriv = quinticRampDeriv2 :=
    funext fun t => (hasDerivAt_quinticRampDeriv t).deriv
  have h1 : ContDiff ℝ 1 quinticRampDeriv := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ∞) + 1) by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hasDerivAt_quinticRampDeriv t).differentiableAt, by simp, ?_⟩
    rw [hd2]
    exact contDiff_zero.mpr continuous_quinticRampDeriv2
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) + 1) by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t => (hasDerivAt_quinticRamp t).differentiableAt, by simp, ?_⟩
  rw [hd1]
  exact h1

lemma abs_quinticRampDeriv_le (t : ℝ) : |quinticRampDeriv t| ≤ 2 := by
  unfold quinticRampDeriv
  set u := clamp01 t
  obtain ⟨hu0, hu1⟩ := clamp01_mem_Icc t
  have hnn : 0 ≤ 30 * u ^ 2 * (1 - u) ^ 2 := by positivity
  rw [abs_of_nonneg hnn]
  have hsq : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hsq2 : (u * (1 - u)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsq 2
  nlinarith

/-- Symmetric `C²` 1D cutoff equal to `1` on `[-a, a]` and `0` outside `(-b, b)` (`0 < a < b`). -/
noncomputable def boxCutoff1D (a b t : ℝ) : ℝ :=
  quinticRamp ((t + b) / (b - a)) * quinticRamp ((b - t) / (b - a))

lemma contDiff_boxCutoff1D (a b : ℝ) : ContDiff ℝ 2 (boxCutoff1D a b) := by
  unfold boxCutoff1D
  have h1 : ContDiff ℝ 2 (fun t : ℝ => (t + b) / (b - a)) :=
    (contDiff_id.add contDiff_const).div_const (b - a)
  have h2 : ContDiff ℝ 2 (fun t : ℝ => (b - t) / (b - a)) :=
    (contDiff_const.sub contDiff_id).div_const (b - a)
  exact (contDiff_quinticRamp.comp h1).mul (contDiff_quinticRamp.comp h2)

lemma boxCutoff1D_mem_Icc (a b t : ℝ) : 0 ≤ boxCutoff1D a b t ∧ boxCutoff1D a b t ≤ 1 := by
  unfold boxCutoff1D
  obtain ⟨h10, h11⟩ := quinticRamp_mem_Icc ((t + b) / (b - a))
  obtain ⟨h20, h21⟩ := quinticRamp_mem_Icc ((b - t) / (b - a))
  exact ⟨mul_nonneg h10 h20, by nlinarith⟩

lemma boxCutoff1D_eq_one {a b t : ℝ} (hab : a < b) (ht : |t| ≤ a) : boxCutoff1D a b t = 1 := by
  unfold boxCutoff1D
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨hlo, hhi⟩ := abs_le.mp ht
  have h1 : 1 ≤ (t + b) / (b - a) := (one_le_div hba).mpr (by linarith)
  have h2 : 1 ≤ (b - t) / (b - a) := (one_le_div hba).mpr (by linarith)
  rw [quinticRamp_of_one_le h1, quinticRamp_of_one_le h2, mul_one]

lemma boxCutoff1D_eq_zero {a b t : ℝ} (hab : a < b) (ht : b ≤ |t|) : boxCutoff1D a b t = 0 := by
  unfold boxCutoff1D
  have hba : 0 < b - a := sub_pos.mpr hab
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at ht
    have h2 : (b - t) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le
    rw [quinticRamp_of_le_zero h2, mul_zero]
  · rw [abs_of_neg ht0] at ht
    have h1 : (t + b) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le
    rw [quinticRamp_of_le_zero h1, zero_mul]

lemma hasDerivAt_boxCutoff1D (a b t : ℝ) :
    HasDerivAt (boxCutoff1D a b)
      (quinticRampDeriv ((t + b) / (b - a)) * (1 / (b - a)) * quinticRamp ((b - t) / (b - a)) +
        quinticRamp ((t + b) / (b - a)) *
          (quinticRampDeriv ((b - t) / (b - a)) * (-1 / (b - a)))) t := by
  have hd1 : HasDerivAt (fun s => quinticRamp ((s + b) / (b - a)))
      (quinticRampDeriv ((t + b) / (b - a)) * (1 / (b - a))) t := by
    have ha : HasDerivAt (fun s : ℝ => (s + b) / (b - a)) (1 / (b - a)) t :=
      ((hasDerivAt_id t).add_const b).div_const (b - a)
    exact (hasDerivAt_quinticRamp _).comp t ha
  have hd2 : HasDerivAt (fun s => quinticRamp ((b - s) / (b - a)))
      (quinticRampDeriv ((b - t) / (b - a)) * (-1 / (b - a))) t := by
    have ha : HasDerivAt (fun s : ℝ => (b - s) / (b - a)) (-1 / (b - a)) t := by
      simpa using ((hasDerivAt_id t).const_sub b).div_const (b - a)
    exact (hasDerivAt_quinticRamp _).comp t ha
  exact hd1.fun_mul hd2

lemma deriv_boxCutoff1D_eq_zero_of_abs_le {a b t : ℝ} (hab : a < b) (ht : |t| ≤ a) :
    deriv (boxCutoff1D a b) t = 0 := by
  rw [(hasDerivAt_boxCutoff1D a b t).deriv]
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨hlo, hhi⟩ := abs_le.mp ht
  have h1 : 1 ≤ (t + b) / (b - a) := (one_le_div hba).mpr (by linarith)
  have h2 : 1 ≤ (b - t) / (b - a) := (one_le_div hba).mpr (by linarith)
  simp [quinticRampDeriv, clamp01_of_one_le h1, clamp01_of_one_le h2]

lemma abs_deriv_boxCutoff1D_le {a b : ℝ} (hab : a < b) (t : ℝ) :
    |deriv (boxCutoff1D a b) t| ≤ 4 / (b - a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [(hasDerivAt_boxCutoff1D a b t).deriv]
  obtain ⟨h10, h11⟩ := quinticRamp_mem_Icc ((t + b) / (b - a))
  obtain ⟨h20, h21⟩ := quinticRamp_mem_Icc ((b - t) / (b - a))
  have hq1 := abs_quinticRampDeriv_le ((t + b) / (b - a))
  have hq2 := abs_quinticRampDeriv_le ((b - t) / (b - a))
  calc |quinticRampDeriv ((t + b) / (b - a)) * (1 / (b - a)) * quinticRamp ((b - t) / (b - a)) +
        quinticRamp ((t + b) / (b - a)) *
          (quinticRampDeriv ((b - t) / (b - a)) * (-1 / (b - a)))|
      ≤ |quinticRampDeriv ((t + b) / (b - a)) * (1 / (b - a)) * quinticRamp ((b - t) / (b - a))| +
        |quinticRamp ((t + b) / (b - a)) *
          (quinticRampDeriv ((b - t) / (b - a)) * (-1 / (b - a)))| := abs_add_le _ _
    _ = |quinticRampDeriv ((t + b) / (b - a))| * (1 / (b - a)) * quinticRamp ((b - t) / (b - a)) +
        quinticRamp ((t + b) / (b - a)) *
          (|quinticRampDeriv ((b - t) / (b - a))| * (1 / (b - a))) := by
        simp only [abs_mul, abs_div, abs_neg, abs_one, abs_of_pos hba, abs_of_nonneg h10,
          abs_of_nonneg h20]
    _ ≤ 2 * (1 / (b - a)) * 1 + 1 * (2 * (1 / (b - a))) := by
        have hi : 0 ≤ 1 / (b - a) := by positivity
        have t1 : |quinticRampDeriv ((t + b) / (b - a))| * (1 / (b - a)) *
            quinticRamp ((b - t) / (b - a)) ≤ 2 * (1 / (b - a)) * 1 := by
          have ha := mul_le_mul_of_nonneg_right hq1 hi
          exact mul_le_mul ha h21 h20 (by positivity)
        have t2 : quinticRamp ((t + b) / (b - a)) *
            (|quinticRampDeriv ((b - t) / (b - a))| * (1 / (b - a))) ≤ 1 * (2 * (1 / (b - a))) := by
          have ha := mul_le_mul_of_nonneg_right hq2 hi
          exact mul_le_mul h11 ha (by positivity) zero_le_one
        linarith
    _ = 4 / (b - a) := by ring

/-- Tensor-product `C²` 3D cube cutoff equal to `1` on `[-a, a]³` and `0` outside `(-b, b)³`. -/
noncomputable def boxCutoff3D (a b : ℝ) (x : R3) : ℝ :=
  ∏ k : Fin 3, boxCutoff1D a b (x k)

lemma contDiff_boxCutoff3D (a b : ℝ) : ContDiff ℝ 2 (boxCutoff3D a b) := by
  have heq : boxCutoff3D a b = fun x =>
      boxCutoff1D a b (x 0) * (boxCutoff1D a b (x 1) * boxCutoff1D a b (x 2)) := by
    funext x; simp [boxCutoff3D, Fin.prod_univ_three, mul_assoc]
  rw [heq]
  have hc : ∀ k : Fin 3, ContDiff ℝ 2 (fun x : R3 => boxCutoff1D a b (x k)) := fun k =>
    (contDiff_boxCutoff1D a b).comp (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  exact (hc 0).mul ((hc 1).mul (hc 2))

lemma boxCutoff3D_mem_Icc (a b : ℝ) (x : R3) : 0 ≤ boxCutoff3D a b x ∧ boxCutoff3D a b x ≤ 1 := by
  unfold boxCutoff3D
  rw [Fin.prod_univ_three]
  obtain ⟨h00, h01⟩ := boxCutoff1D_mem_Icc a b (x 0)
  obtain ⟨h10, h11⟩ := boxCutoff1D_mem_Icc a b (x 1)
  obtain ⟨h20, h21⟩ := boxCutoff1D_mem_Icc a b (x 2)
  exact ⟨by positivity, by nlinarith [mul_nonneg h00 h10, mul_le_mul h01 h11 h10 zero_le_one]⟩

lemma boxCutoff3D_eq_one {a b : ℝ} (hab : a < b) {x : R3} (hx : ∀ k : Fin 3, |x k| ≤ a) :
    boxCutoff3D a b x = 1 := by
  unfold boxCutoff3D
  exact Finset.prod_eq_one fun k _ => boxCutoff1D_eq_one hab (hx k)

lemma boxCutoff3D_eq_zero {a b : ℝ} (hab : a < b) {x : R3} (hx : ∃ k : Fin 3, b ≤ |x k|) :
    boxCutoff3D a b x = 0 := by
  obtain ⟨k, hk⟩ := hx
  unfold boxCutoff3D
  exact Finset.prod_eq_zero (Finset.mem_univ k) (boxCutoff1D_eq_zero hab hk)

lemma gradVec_boxCutoff3D_eq (a b : ℝ) (x : R3) (i : Fin 3) :
    gradVec (boxCutoff3D a b) x i =
      deriv (boxCutoff1D a b) (x i) *
        ∏ k ∈ Finset.univ.erase i, boxCutoff1D a b (x k) := by
  have hl : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    have hsm : HasDerivAt (fun t : ℝ => t • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))
    simpa using hsm.const_add x
  have h1 : HasDerivAt (fun t : ℝ => boxCutoff3D a b (x + t • EuclideanSpace.single i (1 : ℝ)))
      (gradVec (boxCutoff3D a b) x i) 0 := by
    have hf : HasFDerivAt (boxCutoff3D a b) (fderiv ℝ (boxCutoff3D a b) x)
        (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
      rw [zero_smul, add_zero]
      exact ((contDiff_boxCutoff3D a b).differentiable (by norm_num) x).hasFDerivAt
    exact hf.comp_hasDerivAt 0 hl
  have hfun : (fun t : ℝ => boxCutoff3D a b (x + t • EuclideanSpace.single i (1 : ℝ))) =
      fun t : ℝ => boxCutoff1D a b (x i + t) *
        ∏ k ∈ Finset.univ.erase i, boxCutoff1D a b (x k) := by
    funext t
    unfold boxCutoff3D
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · congr 1; simp
    · refine Finset.prod_congr rfl fun k hk => ?_
      have hne : k ≠ i := Finset.ne_of_mem_erase hk
      congr 1; simp [hne]
  have h2 : HasDerivAt (fun t : ℝ => boxCutoff1D a b (x i + t) *
        ∏ k ∈ Finset.univ.erase i, boxCutoff1D a b (x k))
      (deriv (boxCutoff1D a b) (x i) *
        ∏ k ∈ Finset.univ.erase i, boxCutoff1D a b (x k)) 0 := by
    have hcomp : HasDerivAt (fun t : ℝ => boxCutoff1D a b (x i + t))
        (deriv (boxCutoff1D a b) (x i)) 0 := by
      have hadd : HasDerivAt (fun t : ℝ => x i + t) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add (x i)
      have hdi : HasDerivAt (boxCutoff1D a b) (deriv (boxCutoff1D a b) (x i)) (x i + 0) := by
        rw [add_zero]
        exact ((contDiff_boxCutoff1D a b).differentiable (by norm_num) (x i)).hasDerivAt
      have hc := hdi.comp 0 hadd
      rw [mul_one] at hc
      exact hc
    exact hcomp.mul_const _
  rw [hfun] at h1
  exact h1.unique h2

lemma abs_gradVec_boxCutoff3D_le {a b : ℝ} (hab : a < b) (x : R3) (i : Fin 3) :
    |gradVec (boxCutoff3D a b) x i| ≤ 4 / (b - a) := by
  rw [gradVec_boxCutoff3D_eq, abs_mul]
  have hprod0 : 0 ≤ ∏ k ∈ Finset.univ.erase i, boxCutoff1D a b (x k) :=
    Finset.prod_nonneg fun k _ => (boxCutoff1D_mem_Icc a b (x k)).1
  have hprod1 : ∏ k ∈ Finset.univ.erase i, boxCutoff1D a b (x k) ≤ 1 := by
    have hle : ∀ s : Finset (Fin 3), ∏ k ∈ s, boxCutoff1D a b (x k) ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih =>
        rw [Finset.prod_insert hk]
        obtain ⟨h0, h1⟩ := boxCutoff1D_mem_Icc a b (x k)
        have hs0 : 0 ≤ ∏ m ∈ s, boxCutoff1D a b (x m) :=
          Finset.prod_nonneg fun m _ => (boxCutoff1D_mem_Icc a b (x m)).1
        nlinarith
    exact hle _
  rw [abs_of_nonneg hprod0]
  have hd := abs_deriv_boxCutoff1D_le hab (x i)
  have hba : 0 < b - a := sub_pos.mpr hab
  exact (mul_le_mul hd hprod1 hprod0 (by positivity)).trans_eq (mul_one _)

private lemma gradVec_mul_eq {f g : R3 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (x : R3) (i : Fin 3) :
    gradVec (fun y => f y * g y) x i = f x * gradVec g x i + gradVec f x i * g x := by
  unfold gradVec
  have h1 := ((hf.differentiable one_ne_zero x).hasFDerivAt.fun_mul
    (hg.differentiable one_ne_zero x).hasFDerivAt).fderiv
  rw [h1]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma gradVec_add_eq {f g : R3 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (x : R3) (i : Fin 3) :
    gradVec (f + g) x i = gradVec f x i + gradVec g x i := by
  unfold gradVec
  rw [fderiv_add (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)]
  rfl

private lemma vanishes_on_boxBdry3_of_vanishesBoxBdryR {L : ℝ} (hL : 0 < L) {e : R3 → ℝ}
    (he : VanishesBoxBdryR L e) (hcont : Continuous e) {p : R3} (hp : p ∈ boxBdry3 L) :
    e p = 0 := by
  obtain ⟨hp_cl, k, hk⟩ := hp
  have hσ : p k = L / 2 ∨ p k = -L / 2 := by
    rcases abs_cases (p k) with ⟨h, _⟩ | ⟨h, _⟩ <;> [left; right] <;> linarith
  set σ := p k
  have htend : Tendsto (fun n : ℕ =>
      (1 - 1 / ((n : ℝ) + 2)) • (p - σ • b3 k) + σ • b3 k) atTop (𝓝 p) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop))
    simpa using (h1.smul_const (p - σ • b3 k)).add_const (σ • b3 k)
  have hzero : ∀ n : ℕ, e ((1 - 1 / ((n : ℝ) + 2)) • (p - σ • b3 k) + σ • b3 k) = 0 := by
    intro n
    let c : ℝ := 1 - 1 / ((n : ℝ) + 2)
    have hc0 : 0 < c := by dsimp only [c]; rw [sub_pos, div_lt_one (by positivity)]; linarith
    have hc1 : c < 1 := by dsimp only [c]; rw [sub_lt_self_iff]; positivity
    let y : Fin 2 → ℝ := fun r => c * p (k.succAbove r)
    have hy : y ∈ boxCube 2 L := fun r _ => by
      have hpr : |p (k.succAbove r)| ≤ L / 2 := mem_closedBox3_abs_iff.mp hp_cl _
      have habs : |y r| < L / 2 := by
        dsimp only [y]; rw [abs_mul, abs_of_pos hc0]
        nlinarith [abs_nonneg (p (k.succAbove r))]
      have hlt := abs_lt.mp habs
      exact ⟨by linarith, hlt.2.le⟩
    have heq : boxPoint b3 k σ y = (1 - 1 / ((n : ℝ) + 2)) • (p - σ • b3 k) + σ • b3 k := by
      ext m
      have hbp : (boxPoint b3 k σ y) m = if m = k then σ else c * p m := by
        rw [← inner_b3_eq]
        by_cases hm : m = k
        · subst hm; rw [boxPoint_inner_same]; simp
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hm
          rw [boxPoint_inner_succAbove]; simp [y, Fin.succAbove_ne]
      rw [hbp]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, b3_coord]
      by_cases hm : m = k
      · subst hm; simp [σ]
      · simp [hm, c]
    rw [← heq]
    rcases hσ with hpos | hneg
    · rw [hpos]; exact (he k y hy).1
    · rw [hneg]; exact (he k y hy).2
  have hlim : Tendsto (fun n : ℕ => e ((1 - 1 / ((n : ℝ) + 2)) • (p - σ • b3 k) + σ • b3 k))
      atTop (𝓝 (e p)) := (hcont.tendsto p).comp htend
  have hlim0 : Tendsto (fun n : ℕ => e ((1 - 1 / ((n : ℝ) + 2)) • (p - σ • b3 k) + σ • b3 k))
      atTop (𝓝 0) := (tendsto_const_nhds (x := (0 : ℝ))).congr fun n => (hzero n).symm
  exact tendsto_nhds_unique hlim hlim0

private lemma abs_val_le_dist_bdry_of_vanishes {L M : ℝ} (hL : 0 < L)
    {v : R3 → ℝ} (hv : ContDiff ℝ 1 v) (hb : VanishesBoxBdryR L v)
    (hgrad : ∀ x ∈ closedBox3 L, ∀ j : Fin 3, |gradVec v x j| ≤ M)
    {x : R3} (hx : x ∈ closedBox3 L) (i : Fin 3) :
    |v x| ≤ M * (L / 2 - |x i|) := by
  have hline : ∀ s ∈ Set.Icc (-L / 2) (L / 2),
      x + (s - x i) • b3 i ∈ closedBox3 L := fun s hs => by
    rw [mem_closedBox3_iff]
    intro j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b3_coord]
    by_cases hji : j = i
    · subst hji; simp [hs.1, hs.2]
    · simp [hji, (mem_closedBox3_iff.mp hx j).1, (mem_closedBox3_iff.mp hx j).2]
  have hbdry_face : ∀ (σ : ℝ), σ = L / 2 ∨ σ = -L / 2 →
      v (x + (σ - x i) • b3 i) = 0 := fun σ hσ => by
    refine vanishes_on_boxBdry3_of_vanishesBoxBdryR hL hb hv.continuous ⟨?_, i, ?_⟩
    · exact hline σ (by rcases hσ with rfl | rfl <;> constructor <;> linarith)
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b3_coord, ↓reduceIte, mul_one,
        add_sub_cancel]
      rcases hσ with rfl | rfl
      · exact abs_of_pos (by linarith)
      · rw [neg_div, abs_neg, abs_of_pos (by linarith)]
  let g : ℝ → ℝ := fun s => v (x + (s - x i) • b3 i)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (gradVec v (x + (s - x i) • b3 i) i) s := fun s => by
    have hl : HasDerivAt (fun τ : ℝ => x + (τ - x i) • b3 i) (b3 i) s := by
      have h1 : HasDerivAt (fun τ : ℝ => τ - x i) 1 s := (hasDerivAt_id s).sub_const (x i)
      have h2 : HasDerivAt (fun τ : ℝ => (τ - x i) • b3 i) (b3 i) s := by
        simpa using h1.smul_const (b3 i)
      exact h2.const_add x
    have hf := (hv.differentiable one_ne_zero (x + (s - x i) • b3 i)).hasFDerivAt
    have hc := hf.comp_hasDerivAt s hl
    change HasDerivAt g ((fderiv ℝ v (x + (s - x i) • b3 i)) (b3 i)) s at hc
    simpa [gradVec, b3_eq_single] using hc
  have hgx : g (x i) = v x := by simp [g]
  rcases le_or_gt 0 (x i) with hxi | hxi
  · have hxa : |x i| = x i := abs_of_nonneg hxi
    have hle : x i ≤ L / 2 := (mem_closedBox3_iff.mp hx i).2
    have hbd : ∀ s ∈ Set.Icc (x i) (L / 2), ‖deriv g s‖ ≤ M := fun s hs => by
      rw [(hg_deriv s).deriv, Real.norm_eq_abs]
      exact hgrad _ (hline s ⟨by linarith [hs.1, (mem_closedBox3_iff.mp hx i).1], hs.2⟩) i
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun s _ => (hg_deriv s).differentiableAt) hbd (convex_Icc (x i) (L / 2))
      (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle)
    have hg1 : g (L / 2) = 0 := hbdry_face (L / 2) (Or.inl rfl)
    rw [hgx, hg1, zero_sub, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hle)] at hmvt
    simpa [hxa] using hmvt
  · have hxa : |x i| = -(x i) := abs_of_neg hxi
    have hle : -L / 2 ≤ x i := (mem_closedBox3_iff.mp hx i).1
    have hbd : ∀ s ∈ Set.Icc (-L / 2) (x i), ‖deriv g s‖ ≤ M := fun s hs => by
      rw [(hg_deriv s).deriv, Real.norm_eq_abs]
      exact hgrad _ (hline s ⟨hs.1, by linarith [hs.2, (mem_closedBox3_iff.mp hx i).2]⟩) i
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun s _ => (hg_deriv s).differentiableAt) hbd (convex_Icc (-L / 2) (x i))
      (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle)
    have hg0 : g (-L / 2) = 0 := hbdry_face (-L / 2) (Or.inr rfl)
    rw [hgx, hg0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hle)] at hmvt
    have heq : x i - -L / 2 = L / 2 - |x i| := by linarith
    rwa [heq] at hmvt

/-- **Smooth Interior `H¹` Approximation of `C²₀(Q_L)` Functions:**
Every `C²` function `v` vanishing on `∂Q_L` can be approximated arbitrarily closely in Dirichlet
gradient energy on `Q_L` by `v_δ = boxCutoff3D (L/2 - 2δ) (L/2 - δ) * v`, which is `C²` on `ℝ³`
and vanishes identically outside `Q_L` (hence vanishes on `∂Q_{L'}` for every `L' > L`). -/
theorem exists_compact_box_approx_H1 {L : ℝ} (hL : 0 < L) {v : R3 → ℝ}
    (hv : ContDiff ℝ 2 v) (hb : VanishesBoxBdryR L v) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : R3 → ℝ, ContDiff ℝ 2 w ∧ (∀ x, x ∉ boxSetND b3 L → w x = 0) ∧
      (∀ x, x ∉ boxSetND b3 L → ∀ i : Fin 3, gradVec w x i = 0) ∧
      ∫ x in boxSetND b3 L, ∑ i : Fin 3, (gradVec w x i - gradVec v x i) ^ 2 ≤ ε := by
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn
    (continuous_finsetSum Finset.univ fun j _ =>
      (continuous_gradVec_coord_h1 hv1 j).abs).continuousOn
  set M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hgrad : ∀ x ∈ closedBox3 L, ∀ j : Fin 3, |gradVec v x j| ≤ M := fun x hx j => by
    have h1 : |gradVec v x j| ≤ ∑ k : Fin 3, |gradVec v x k| :=
      Finset.single_le_sum (f := fun k => |gradVec v x k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
    have h2 := hM₀ x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h2
    exact h1.trans (h2.trans (le_max_left _ _))
  set C_bd : ℝ := 3 * (9 * M) ^ 2
  have hCbd : 0 ≤ C_bd := by positivity
  set δ : ℝ := min (L / 8) (ε / (12 * L ^ 2 * (C_bd + 1)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le : δ ≤ L / 8 := min_le_left _ _
  set a : ℝ := L / 2 - 2 * δ
  set b : ℝ := L / 2 - δ
  have ha0 : 0 < a := by dsimp only [a]; linarith
  have hab : a < b := by dsimp only [a, b]; linarith
  have hbL : b < L / 2 := by dsimp only [b]; linarith
  let χ : R3 → ℝ := boxCutoff3D a b
  let w : R3 → ℝ := fun x => χ x * v x
  have hχ : ContDiff ℝ 2 χ := contDiff_boxCutoff3D a b
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have hw : ContDiff ℝ 2 w := hχ.mul hv
  have hw_out : ∀ x, x ∉ boxSetND b3 L → w x = 0 := fun x hx => by
    have hne : ∃ k : Fin 3, b ≤ |x k| := by
      by_contra hall; push Not at hall
      exact hx (openBox3_subset_boxSetND fun k => lt_trans (hall k) hbL)
    dsimp only [w, χ]; rw [boxCutoff3D_eq_zero hab hne, zero_mul]
  have hgw_out : ∀ x, x ∉ boxSetND b3 L → ∀ i : Fin 3, gradVec w x i = 0 := fun x hx i => by
    have hopen : IsOpen (⋃ k : Fin 3, { y : R3 | b < |y k| }) :=
      isOpen_iUnion fun k => isOpen_lt continuous_const (EuclideanSpace.proj k).continuous.abs
    have hmem : x ∈ ⋃ k : Fin 3, { y : R3 | b < |y k| } := by
      by_contra hall
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hall
      exact hx (openBox3_subset_boxSetND fun k => lt_of_le_of_lt (hall k) hbL)
    have hev : w =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen.mem_nhds hmem] with y hy
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hy
      obtain ⟨k, hk⟩ := hy
      dsimp only [w, χ, Pi.zero_apply]
      rw [boxCutoff3D_eq_zero hab ⟨k, hk.le⟩, zero_mul]
    unfold gradVec
    rw [hev.fderiv_eq]
    change (fderiv ℝ (fun _ : R3 => (0 : ℝ)) x) (EuclideanSpace.single i 1) = 0
    simp
  refine ⟨w, hw, hw_out, hgw_out, ?_⟩
  set strip : Set R3 := boxSetND b3 L \ closedBox3 (2 * a)
  have hpt : ∀ x ∈ boxSetND b3 L,
      ∑ i : Fin 3, (gradVec w x i - gradVec v x i) ^ 2 ≤
        strip.indicator (fun _ => C_bd) x := by
    intro x hx
    have hx_cl : x ∈ closedBox3 L := boxSetND_subset_closedBox3 L hx
    by_cases hxa : x ∈ closedBox3 (2 * a)
    · have hnotin : x ∉ strip := fun h => h.2 hxa
      rw [Set.indicator_of_notMem hnotin]
      have hxk : ∀ k : Fin 3, |x k| ≤ a := fun k => by
        have := mem_closedBox3_abs_iff.mp hxa k; linarith
      have hχ1x : χ x = 1 := boxCutoff3D_eq_one hab hxk
      have hgχ0 : ∀ i : Fin 3, gradVec χ x i = 0 := fun i => by
        rw [gradVec_boxCutoff3D_eq, deriv_boxCutoff1D_eq_zero_of_abs_le hab (hxk i), zero_mul]
      have hsum0 : ∑ i : Fin 3, (gradVec w x i - gradVec v x i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [gradVec_mul_eq hχ1 hv1 x i, hχ1x, hgχ0 i]; ring
      rw [hsum0]
    · have hmem : x ∈ strip := ⟨hx, hxa⟩
      rw [Set.indicator_of_mem hmem]
      have hterm : ∀ i : Fin 3, (gradVec w x i - gradVec v x i) ^ 2 ≤ (9 * M) ^ 2 := fun i => by
        rw [gradVec_mul_eq hχ1 hv1 x i]
        have hχb := boxCutoff3D_mem_Icc a b x
        have hgv := hgrad x hx_cl i
        have hprod : |gradVec χ x i * v x| ≤ 8 * M := by
          by_cases hxi : |x i| ≤ a
          · rw [gradVec_boxCutoff3D_eq, deriv_boxCutoff1D_eq_zero_of_abs_le hab hxi,
              zero_mul, zero_mul, abs_zero]; linarith
          · push Not at hxi
            have hvx : |v x| ≤ M * (2 * δ) := by
              refine (abs_val_le_dist_bdry_of_vanishes hL hv1 hb hgrad hx_cl i).trans ?_
              exact mul_le_mul_of_nonneg_left (by dsimp only [a] at hxi; linarith) hM
            have hgx : |gradVec χ x i| ≤ 4 / δ := by
              have hba : b - a = δ := by dsimp only [a, b]; ring
              simpa [hba] using abs_gradVec_boxCutoff3D_le hab x i
            rw [abs_mul]
            calc |gradVec χ x i| * |v x| ≤ (4 / δ) * (M * (2 * δ)) :=
                  mul_le_mul hgx hvx (abs_nonneg _) (by positivity)
              _ = 8 * M := by field_simp [hδ.ne']; ring
        have hdiff : |χ x * gradVec v x i + gradVec χ x i * v x - gradVec v x i| ≤ 9 * M := by
          have h1 : χ x * gradVec v x i + gradVec χ x i * v x - gradVec v x i =
              (χ x - 1) * gradVec v x i + gradVec χ x i * v x := by ring
          rw [h1]
          have ha1 : |(χ x - 1) * gradVec v x i| ≤ M := by
            rw [abs_mul, abs_of_nonpos (by linarith [hχb.2])]
            nlinarith [hχb.1, hgv, abs_nonneg (gradVec v x i)]
          exact (abs_add_le _ _).trans (by linarith)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      calc ∑ i : Fin 3, (gradVec w x i - gradVec v x i) ^ 2
          ≤ ∑ _i : Fin 3, (9 * M) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
        _ = C_bd := by simp [C_bd]
  have hclosed_2a : IsClosed (closedBox3 (2 * a)) := (isCompact_closedBox3 (2 * a)).isClosed
  have hstrip_m : MeasurableSet strip :=
    (measurableSet_boxSetND b3 L).diff hclosed_2a.measurableSet
  have hcont_lhs : Continuous (fun x => ∑ i : Fin 3, (gradVec w x i - gradVec v x i) ^ 2) :=
    continuous_finsetSum Finset.univ fun i _ =>
      ((continuous_gradVec_coord_h1 (hw.of_le (by norm_num)) i).sub
        (continuous_gradVec_coord_h1 hv1 i)).pow 2
  have hi_lhs : IntegrableOn (fun x => ∑ i : Fin 3, (gradVec w x i - gradVec v x i) ^ 2)
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_real_3D L hcont_lhs
  have hi_rhs : IntegrableOn (strip.indicator (fun _ => C_bd)) (boxSetND b3 L) volume :=
    (integrableOn_boxSetND_real_3D L continuous_const).indicator hstrip_m
  have hint_le : ∫ x in boxSetND b3 L, ∑ i : Fin 3, (gradVec w x i - gradVec v x i) ^ 2 ≤
      C_bd * volume.real strip := by
    have h1 := setIntegral_mono_on hi_lhs hi_rhs (measurableSet_boxSetND b3 L) hpt
    have h2 : ∫ x in boxSetND b3 L, strip.indicator (fun _ => C_bd) x =
        C_bd * volume.real strip := by
      rw [setIntegral_indicator hstrip_m, Set.inter_eq_right.mpr Set.sdiff_subset,
        setIntegral_const, smul_eq_mul, mul_comm]
    linarith
  have hvol_strip : volume.real strip ≤ 12 * L ^ 2 * δ := by
    have hsub_in : boxSetND b3 (2 * a) ⊆ boxSetND b3 L := fun x hx => by
      rw [mem_boxSetND_b3_iff] at hx ⊢
      intro j; have := hx j; constructor <;> linarith
    have hstrip_sub : strip ⊆ boxSetND b3 L \ boxSetND b3 (2 * a) := fun x ⟨h1, h2⟩ =>
      ⟨h1, fun h => h2 (boxSetND_subset_closedBox3 (2 * a) h)⟩
    have hvol_diff : volume.real (boxSetND b3 L \ boxSetND b3 (2 * a)) = L ^ 3 - (2 * a) ^ 3 := by
      have hm1 : MeasurableSet (boxSetND b3 (2 * a)) := measurableSet_boxSetND b3 (2 * a)
      have hfin : volume (boxSetND b3 (2 * a)) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono (boxSetND_subset_closedBox3 (2 * a)))
          (isCompact_closedBox3 (2 * a)).measure_lt_top).ne
      have hfinL : volume (boxSetND b3 L) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono (boxSetND_subset_closedBox3 L))
          (isCompact_closedBox3 L).measure_lt_top).ne
      rw [Measure.real, MeasureTheory.measure_sdiff hsub_in hm1.nullMeasurableSet hfin,
        ENNReal.toReal_sub_of_le (measure_mono hsub_in) hfinL]
      have hL3 : (volume (boxSetND b3 L)).toReal = L ^ 3 := volume_real_boxSetND_b3 hL
      have ha3 : (volume (boxSetND b3 (2 * a))).toReal = (2 * a) ^ 3 :=
        volume_real_boxSetND_b3 (by linarith)
      rw [hL3, ha3]
    have hfinL : volume (boxSetND b3 L \ boxSetND b3 (2 * a)) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (Set.sdiff_subset.trans (boxSetND_subset_closedBox3 L)))
        (isCompact_closedBox3 L).measure_lt_top).ne
    have hmono := measureReal_mono hstrip_sub hfinL
    rw [hvol_diff] at hmono
    have h2a : 2 * a = L - 4 * δ := by dsimp only [a]; ring
    rw [h2a] at hmono
    have halg : L ^ 3 - (L - 4 * δ) ^ 3 = 12 * L ^ 2 * δ - 48 * L * δ ^ 2 + 64 * δ ^ 3 := by ring
    have hneg : 64 * δ ^ 3 ≤ 48 * L * δ ^ 2 := by nlinarith
    linarith [hmono, halg, hneg]
  have hδ_eps : δ ≤ ε / (12 * L ^ 2 * (C_bd + 1)) := min_le_right _ _
  have hfinal : C_bd * (12 * L ^ 2 * δ) ≤ ε := by
    have h1 : 12 * L ^ 2 * (C_bd + 1) * δ ≤ ε :=
      (le_div_iff₀' (by positivity : 0 < 12 * L ^ 2 * (C_bd + 1))).mp hδ_eps
    nlinarith [sq_nonneg L]
  exact hint_le.trans ((mul_le_mul_of_nonneg_left hvol_strip hCbd).trans hfinal)

/-- **Domain Monotonicity of Equal Weak `H¹` DtN Maps:**
If two continuous uniformly elliptic isotropic conductivities `γ₁, γ₂` have equal weak `H¹(Q_L)`
DtN maps, and `γ₁_ext, γ₂_ext` agree with `γ₁, γ₂` on `Q_L` and agree with each other outside
`Q_L`, then `γ₁_ext, γ₂_ext` have equal weak `H¹(Q_{L'})` DtN maps on every larger cube `L' > L`! -/
theorem hasEqualWeakH1AnisoDtN_extend_domain {L L' c_min C_max : ℝ}
    (hL : 0 < L) (hLL' : L < L') (hc_min : 0 < c_min)
    {γ₁ γ₂ γ₁_ext γ₂_ext : R3 → ℝ}
    (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hγ₁e : Continuous γ₁_ext) (hγ₂e : Continuous γ₂_ext)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hbnd₁e : ∀ x, c_min ≤ γ₁_ext x ∧ γ₁_ext x ≤ C_max)
    (hbnd₂e : ∀ x, c_min ≤ γ₂_ext x ∧ γ₂_ext x ≤ C_max)
    (hin₁ : ∀ x ∈ boxSetND b3 L, γ₁_ext x = γ₁ x)
    (hin₂ : ∀ x ∈ boxSetND b3 L, γ₂_ext x = γ₂ x)
    (hout : ∀ x, x ∉ boxSetND b3 L → γ₁_ext x = γ₂_ext x)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min (continuous_isoMat3 hγ₁) (continuous_isoMat3 hγ₂)
      (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂)) :
    HasEqualWeakH1AnisoDtN (by linarith : 0 < L') hc_min
      (continuous_isoMat3 hγ₁e) (continuous_isoMat3 hγ₂e)
      (isAnisoElliptic_isoMat3 hbnd₁e) (isAnisoElliptic_isoMat3 hbnd₂e) := by
  have hL' : 0 < L' := by linarith
  have hCpos : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd₁ 0).1.trans (hbnd₁ 0).2)
  have hsub : boxSetND b3 L ⊆ boxSetND b3 L' := fun x hx => by
    rw [mem_boxSetND_b3_iff] at hx ⊢
    intro j; exact ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩
  have hquad_le : ∀ {a₁ a₂ a₁e a₂e : R3 → ℝ}
      (ha₁ : Continuous a₁) (ha₂ : Continuous a₂)
      (ha₁e : Continuous a₁e) (ha₂e : Continuous a₂e)
      (hb₁ : ∀ x, c_min ≤ a₁ x ∧ a₁ x ≤ C_max) (hb₂ : ∀ x, c_min ≤ a₂ x ∧ a₂ x ≤ C_max)
      (hb₁e : ∀ x, c_min ≤ a₁e x ∧ a₁e x ≤ C_max) (hb₂e : ∀ x, c_min ≤ a₂e x ∧ a₂e x ≤ C_max)
      (_ : ∀ x ∈ boxSetND b3 L, a₁e x = a₁ x) (_ : ∀ x ∈ boxSetND b3 L, a₂e x = a₂ x)
      (_ : ∀ x, x ∉ boxSetND b3 L → a₁e x = a₂e x)
      (_ : HasEqualWeakH1AnisoDtN hL hc_min (continuous_isoMat3 ha₁) (continuous_isoMat3 ha₂)
        (isAnisoElliptic_isoMat3 hb₁) (isAnisoElliptic_isoMat3 hb₂))
      (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      weakAnisoDtNPairing hL' hc_min (continuous_isoMat3 ha₁e) (isAnisoElliptic_isoMat3 hb₁e)
        (embH1 L' hL' g (hg.of_le (by norm_num))) (embH1 L' hL' g (hg.of_le (by norm_num))) ≤
      weakAnisoDtNPairing hL' hc_min (continuous_isoMat3 ha₂e) (isAnisoElliptic_isoMat3 hb₂e)
        (embH1 L' hL' g (hg.of_le (by norm_num))) (embH1 L' hL' g (hg.of_le (by norm_num))) := by
    intro a₁ a₂ a₁e a₂e ha₁ ha₂ ha₁e ha₂e hb₁ hb₂ hb₁e hb₂e hi₁ hi₂ ho hd g hg
    rw [weakAnisoDtNQuad_eq_sInf_smooth hL' hc_min (continuous_isoMat3 ha₂e)
      (isAnisoElliptic_isoMat3 hb₂e) hg]
    refine le_csInf ⟨anisoWeakBilin L' (isoMat3 a₂e) (g + 0) (g + 0), 0, contDiff_const,
      fun _ _ _ => ⟨rfl, rfl⟩, rfl⟩ ?_
    rintro _ ⟨e, he, hbe, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set u : R3 → ℝ := g + e
    have hu : ContDiff ℝ 2 u := hg.add he
    have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
    have hq_eq := hd u u hu hu
    have hq2_le : weakAnisoDtNPairing hL hc_min (continuous_isoMat3 ha₂)
        (isAnisoElliptic_isoMat3 hb₂)
        (embH1 L hL u hu1) (embH1 L hL u hu1) ≤ anisoWeakBilin L (isoMat3 a₂) u u := by
      rw [weakAnisoDtNQuad_eq_sInf_smooth hL hc_min (continuous_isoMat3 ha₂)
        (isAnisoElliptic_isoMat3 hb₂) hu]
      have hbdd : BddBelow { E : ℝ | ∃ v : R3 → ℝ, ContDiff ℝ 2 v ∧ VanishesBoxBdryR L v ∧
          E = anisoWeakBilin L (isoMat3 a₂) (u + v) (u + v) } := by
        refine ⟨0, ?_⟩
        rintro _ ⟨v, _, _, rfl⟩
        rw [anisoWeakBilin_isoMat3_eq]
        exact setIntegral_nonneg (measurableSet_boxSetND b3 L) fun x _ =>
          mul_nonneg (le_trans hc_min.le (hb₂ x).1)
            (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      exact csInf_le hbdd ⟨0, contDiff_const, fun _ _ _ => ⟨rfl, rfl⟩, by simp⟩
    have hq1_eq := weakAnisoDtNQuad_eq_sInf_smooth hL hc_min (continuous_isoMat3 ha₁)
      (isAnisoElliptic_isoMat3 hb₁) hu
    have hS1_ne : { E : ℝ | ∃ v : R3 → ℝ, ContDiff ℝ 2 v ∧ VanishesBoxBdryR L v ∧
        E = anisoWeakBilin L (isoMat3 a₁) (u + v) (u + v) }.Nonempty :=
      ⟨anisoWeakBilin L (isoMat3 a₁) (u + 0) (u + 0), 0, contDiff_const,
        fun _ _ _ => ⟨rfl, rfl⟩, rfl⟩
    obtain ⟨_, ⟨v, hv, hbv, rfl⟩, hv_lt⟩ := exists_lt_of_csInf_lt hS1_ne
      (show sInf _ < anisoWeakBilin L (isoMat3 a₂) u u + ε / 2 by linarith [hq1_eq, hq_eq, hq2_le])
    have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
    set E_uv : ℝ := ∫ x in boxSetND b3 L, ∑ i : Fin 3, (gradVec (u + v) x i) ^ 2
    have hEuv_nn : 0 ≤ E_uv :=
      setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
    set η : ℝ := min 1 (ε / (4 * C_max * (1 + 2 * Real.sqrt E_uv))) ^ 2
    have hη : 0 < η := by positivity
    obtain ⟨w, hw, hw_out, hgw_out, hw_err⟩ := exists_compact_box_approx_H1 hL hv hbv hη
    have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
    have hbw' : VanishesBoxBdryR L' w := fun j y _ => by
      refine ⟨hw_out _ fun h => ?_, hw_out _ fun h => ?_⟩
      · have h1 := (mem_boxSetND_b3_iff.mp h j).2
        rw [← inner_b3_eq, boxPoint_inner_same] at h1; linarith
      · have h1 := (mem_boxSetND_b3_iff.mp h j).1
        rw [← inner_b3_eq, boxPoint_inner_same] at h1; linarith
    have hQ1_le : weakAnisoDtNPairing hL' hc_min (continuous_isoMat3 ha₁e)
        (isAnisoElliptic_isoMat3 hb₁e)
        (embH1 L' hL' g (hg.of_le (by norm_num))) (embH1 L' hL' g (hg.of_le (by norm_num))) ≤
        anisoWeakBilin L' (isoMat3 a₁e) (g + (e + w)) (g + (e + w)) := by
      rw [weakAnisoDtNQuad_eq_sInf_smooth hL' hc_min (continuous_isoMat3 ha₁e)
        (isAnisoElliptic_isoMat3 hb₁e) hg]
      have hbdd : BddBelow { E : ℝ | ∃ f : R3 → ℝ, ContDiff ℝ 2 f ∧ VanishesBoxBdryR L' f ∧
          E = anisoWeakBilin L' (isoMat3 a₁e) (g + f) (g + f) } := by
        refine ⟨0, ?_⟩
        rintro _ ⟨f, _, _, rfl⟩
        rw [anisoWeakBilin_isoMat3_eq]
        exact setIntegral_nonneg (measurableSet_boxSetND b3 L') fun x _ =>
          mul_nonneg (le_trans hc_min.le (hb₁e x).1)
            (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      exact csInf_le hbdd ⟨e + w, he.add hw, fun j y hy =>
        ⟨by simp [(hbe j y hy).1, (hbw' j y hy).1], by simp [(hbe j y hy).2, (hbw' j y hy).2]⟩,
        rfl⟩
    have hge_eq : g + (e + w) = u + w := by ext x; dsimp only [u]; simp [add_assoc]
    rw [hge_eq] at hQ1_le
    have hsplit : ∀ {a : R3 → ℝ} (ha : Continuous a) {f : R3 → ℝ} (hf : ContDiff ℝ 1 f),
        anisoWeakBilin L' (isoMat3 a) f f =
          anisoWeakBilin L (isoMat3 a) f f +
          ∫ x in boxSetND b3 L' \ boxSetND b3 L,
            a x * ∑ i : Fin 3, gradVec f x i * gradVec f x i := fun {a} ha {f} hf => by
      rw [anisoWeakBilin_isoMat3_eq, anisoWeakBilin_isoMat3_eq]
      have hcont : Continuous (fun x => a x * ∑ i : Fin 3, gradVec f x i * gradVec f x i) :=
        ha.mul (continuous_finsetSum Finset.univ fun i _ =>
          (continuous_gradVec_coord_h1 hf i).mul (continuous_gradVec_coord_h1 hf i))
      have hint : IntegrableOn (fun x => a x * ∑ i : Fin 3, gradVec f x i * gradVec f x i)
          (boxSetND b3 L') volume := integrableOn_boxSetND_real_3D L' hcont
      have hunion : boxSetND b3 L ∪ (boxSetND b3 L' \ boxSetND b3 L) = boxSetND b3 L' :=
        Set.union_sdiff_cancel hsub
      have hint1 : IntegrableOn (fun x => a x * ∑ i : Fin 3, gradVec f x i * gradVec f x i)
          (boxSetND b3 L) volume := hint.mono_set hsub
      have hint2 : IntegrableOn (fun x => a x * ∑ i : Fin 3, gradVec f x i * gradVec f x i)
          (boxSetND b3 L' \ boxSetND b3 L) volume := hint.mono_set Set.sdiff_subset
      conv_lhs => rw [← hunion]
      exact setIntegral_union disjoint_sdiff_self_right
        ((measurableSet_boxSetND b3 L').diff (measurableSet_boxSetND b3 L)) hint1 hint2
    have huw1 : ContDiff ℝ 1 (u + w) := hu1.add hw1
    rw [hsplit ha₁e huw1] at hQ1_le
    rw [hsplit ha₂e hu1]
    have houter : (∫ x in boxSetND b3 L' \ boxSetND b3 L,
          a₁e x * ∑ i : Fin 3, gradVec (u + w) x i * gradVec (u + w) x i) =
        ∫ x in boxSetND b3 L' \ boxSetND b3 L,
          a₂e x * ∑ i : Fin 3, gradVec u x i * gradVec u x i := by
      refine setIntegral_congr_fun
        ((measurableSet_boxSetND b3 L').diff (measurableSet_boxSetND b3 L)) fun x hx => ?_
      rw [ho x hx.2]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [gradVec_add_eq hu1 hw1 x i, hgw_out x hx.2 i, add_zero]
    have hin_eq1 : anisoWeakBilin L (isoMat3 a₁e) (u + w) (u + w) =
        anisoWeakBilin L (isoMat3 a₁) (u + w) (u + w) := by
      rw [anisoWeakBilin_isoMat3_eq, anisoWeakBilin_isoMat3_eq]
      exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => by rw [hi₁ x hx]
    have hin_eq2 : anisoWeakBilin L (isoMat3 a₂e) u u = anisoWeakBilin L (isoMat3 a₂) u u := by
      rw [anisoWeakBilin_isoMat3_eq, anisoWeakBilin_isoMat3_eq]
      exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => by rw [hi₂ x hx]
    have hdiff_in : anisoWeakBilin L (isoMat3 a₁) (u + w) (u + w) -
        anisoWeakBilin L (isoMat3 a₁) (u + v) (u + v) ≤ ε / 2 := by
      rw [anisoWeakBilin_isoMat3_eq, anisoWeakBilin_isoMat3_eq]
      have hci : ∀ {f : R3 → ℝ}, ContDiff ℝ 1 f →
          IntegrableOn (fun x => a₁ x * ∑ i : Fin 3, gradVec f x i * gradVec f x i)
            (boxSetND b3 L) volume := fun hf =>
        integrableOn_boxSetND_real_3D L (ha₁.mul (continuous_finsetSum Finset.univ fun i _ =>
          (continuous_gradVec_coord_h1 hf i).mul (continuous_gradVec_coord_h1 hf i)))
      have huv1 : ContDiff ℝ 1 (u + v) := hu1.add hv1
      rw [← integral_sub (hci huw1) (hci huv1)]
      set d_sq : R3 → ℝ := fun x => ∑ i : Fin 3, (gradVec w x i - gradVec v x i) ^ 2
      set g_sq : R3 → ℝ := fun x => ∑ i : Fin 3, (gradVec (u + v) x i) ^ 2
      have hd_cont : Continuous d_sq := continuous_finsetSum Finset.univ fun i _ =>
        ((continuous_gradVec_coord_h1 hw1 i).sub (continuous_gradVec_coord_h1 hv1 i)).pow 2
      have hg_cont : Continuous g_sq := continuous_finsetSum Finset.univ fun i _ =>
        (continuous_gradVec_coord_h1 huv1 i).pow 2
      have hpt_bd : ∀ x ∈ boxSetND b3 L,
          a₁ x * (∑ i : Fin 3, gradVec (u + w) x i * gradVec (u + w) x i) -
            a₁ x * (∑ i : Fin 3, gradVec (u + v) x i * gradVec (u + v) x i) ≤
          C_max * d_sq x + 2 * C_max * (Real.sqrt (d_sq x) * Real.sqrt (g_sq x)) := fun x _ => by
        have hsum_alg : (∑ i : Fin 3, gradVec (u + w) x i * gradVec (u + w) x i) -
            (∑ i : Fin 3, gradVec (u + v) x i * gradVec (u + v) x i) =
            d_sq x + 2 * ∑ i : Fin 3, (gradVec w x i - gradVec v x i) * gradVec (u + v) x i := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [gradVec_add_eq hu1 hw1 x i, gradVec_add_eq hu1 hv1 x i]; ring
        have hcs : ∑ i : Fin 3, (gradVec w x i - gradVec v x i) * gradVec (u + v) x i ≤
            Real.sqrt (d_sq x) * Real.sqrt (g_sq x) := by
          have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun i => gradVec w x i - gradVec v x i) (fun i => gradVec (u + v) x i)
          have hsq := Real.sqrt_le_sqrt h1
          rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq_eq_abs] at hsq
          exact (le_abs_self _).trans hsq
        have hdiff_nn : 0 ≤ d_sq x + 2 * (Real.sqrt (d_sq x) * Real.sqrt (g_sq x)) :=
          add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        have ha1_nn : 0 ≤ a₁ x := le_trans hc_min.le (hb₁ x).1
        have hstep1 : a₁ x * (∑ i : Fin 3, gradVec (u + w) x i * gradVec (u + w) x i) -
            a₁ x * (∑ i : Fin 3, gradVec (u + v) x i * gradVec (u + v) x i) =
            a₁ x * (d_sq x + 2 * ∑ i : Fin 3,
              (gradVec w x i - gradVec v x i) * gradVec (u + v) x i) := by
          rw [← mul_sub, hsum_alg]
        rw [hstep1]
        calc a₁ x * (d_sq x + 2 * ∑ i : Fin 3,
                (gradVec w x i - gradVec v x i) * gradVec (u + v) x i)
            ≤ a₁ x * (d_sq x + 2 * (Real.sqrt (d_sq x) * Real.sqrt (g_sq x))) :=
              mul_le_mul_of_nonneg_left (by linarith) ha1_nn
          _ ≤ C_max * (d_sq x + 2 * (Real.sqrt (d_sq x) * Real.sqrt (g_sq x))) :=
              mul_le_mul_of_nonneg_right (hb₁ x).2 hdiff_nn
          _ = C_max * d_sq x + 2 * C_max * (Real.sqrt (d_sq x) * Real.sqrt (g_sq x)) := by ring
      have hi_d : IntegrableOn d_sq (boxSetND b3 L) volume :=
        integrableOn_boxSetND_real_3D L hd_cont
      have hi_g : IntegrableOn g_sq (boxSetND b3 L) volume :=
        integrableOn_boxSetND_real_3D L hg_cont
      have hi_cross : IntegrableOn (fun x => Real.sqrt (d_sq x) * Real.sqrt (g_sq x))
          (boxSetND b3 L) volume :=
        integrableOn_boxSetND_real_3D L (hd_cont.sqrt.mul hg_cont.sqrt)
      have hmono := setIntegral_mono_on ((hci huw1).sub (hci huv1))
        ((hi_d.const_mul C_max).add (hi_cross.const_mul (2 * C_max)))
        (measurableSet_boxSetND b3 L) hpt_bd
      dsimp only [Pi.add_apply, Pi.sub_apply] at hmono
      rw [integral_add (hi_d.const_mul C_max) (hi_cross.const_mul (2 * C_max)),
        integral_const_mul, integral_const_mul] at hmono
      have hI_cross : ∫ x in boxSetND b3 L, Real.sqrt (d_sq x) * Real.sqrt (g_sq x) ≤
          Real.sqrt η * Real.sqrt E_uv := by
        set A := Real.sqrt η
        set B := Real.sqrt E_uv
        by_cases hB0 : B = 0
        · have hE0 : E_uv = 0 := (Real.sqrt_eq_zero hEuv_nn).mp hB0
          have hae : g_sq =ᵐ[volume.restrict (boxSetND b3 L)] 0 :=
            (integral_eq_zero_iff_of_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              hi_g).mp hE0
          have h0 : (fun x => Real.sqrt (d_sq x) * Real.sqrt (g_sq x)) =ᵐ[
              volume.restrict (boxSetND b3 L)] fun _ => (0 : ℝ) := by
            filter_upwards [hae] with x hx
            simp [hx]
          rw [integral_congr_ae h0, integral_zero, hB0, mul_zero]
        · have hAp : 0 < A := Real.sqrt_pos.mpr hη
          have hBp : 0 < B := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hB0)
          have hpt_am : ∀ x ∈ boxSetND b3 L,
              Real.sqrt (d_sq x) * Real.sqrt (g_sq x) ≤
                (B / (2 * A)) * d_sq x + (A / (2 * B)) * g_sq x := fun x _ => by
            have h1 := sq_nonneg (B * Real.sqrt (d_sq x) - A * Real.sqrt (g_sq x))
            have hsd : Real.sqrt (d_sq x) ^ 2 = d_sq x :=
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            have hsg : Real.sqrt (g_sq x) ^ 2 = g_sq x :=
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            have h2 : 2 * A * B * (Real.sqrt (d_sq x) * Real.sqrt (g_sq x)) ≤
                B ^ 2 * d_sq x + A ^ 2 * g_sq x := by nlinarith [h1, hsd, hsg]
            have h3 := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr (by positivity : 0 < 2 * A * B)).le
            have hL1 : (2 * A * B)⁻¹ * (2 * A * B * (Real.sqrt (d_sq x) * Real.sqrt (g_sq x))) =
                Real.sqrt (d_sq x) * Real.sqrt (g_sq x) := by field_simp [hAp.ne', hBp.ne']
            have hR1 : (2 * A * B)⁻¹ * (B ^ 2 * d_sq x + A ^ 2 * g_sq x) =
                (B / (2 * A)) * d_sq x + (A / (2 * B)) * g_sq x := by field_simp [hAp.ne', hBp.ne']
            linarith
          have hm := setIntegral_mono_on hi_cross
            ((hi_d.const_mul (B / (2 * A))).add (hi_g.const_mul (A / (2 * B))))
            (measurableSet_boxSetND b3 L) hpt_am
          dsimp only [Pi.add_apply] at hm
          rw [integral_add (hi_d.const_mul _) (hi_g.const_mul _),
            integral_const_mul, integral_const_mul] at hm
          have hA2 : A ^ 2 = η := Real.sq_sqrt hη.le
          have hB2 : B ^ 2 = E_uv := Real.sq_sqrt hEuv_nn
          have hbound : (B / (2 * A)) * (∫ x in boxSetND b3 L, d_sq x) +
              (A / (2 * B)) * E_uv ≤ A * B := by
            have h1 : (B / (2 * A)) * (∫ x in boxSetND b3 L, d_sq x) ≤ (B / (2 * A)) * η :=
              mul_le_mul_of_nonneg_left hw_err (by positivity)
            have h2 : (B / (2 * A)) * A ^ 2 + (A / (2 * B)) * B ^ 2 = A * B := by
              field_simp [hAp.ne', hBp.ne']; ring
            rw [hA2, hB2] at h2
            linarith [h1, h2]
          exact hm.trans hbound
      set r : ℝ := min 1 (ε / (4 * C_max * (1 + 2 * Real.sqrt E_uv)))
      have hr0 : 0 ≤ r := le_min zero_le_one (by positivity)
      have hr1 : r ≤ 1 := min_le_left _ _
      have hr_eps : r ≤ ε / (4 * C_max * (1 + 2 * Real.sqrt E_uv)) := min_le_right _ _
      have hsq_η : Real.sqrt η = r := Real.sqrt_sq hr0
      have hη_le_r : η ≤ r := by dsimp only [η]; nlinarith
      have hfin : C_max * η + 2 * C_max * (Real.sqrt η * Real.sqrt E_uv) ≤ ε / 2 := by
        rw [hsq_η]
        have h1 : C_max * η + 2 * C_max * (r * Real.sqrt E_uv) ≤
            C_max * (1 + 2 * Real.sqrt E_uv) * r := by nlinarith [hη_le_r, hCpos]
        have h2 : 4 * C_max * (1 + 2 * Real.sqrt E_uv) * r ≤ ε :=
          (le_div_iff₀' (by positivity : 0 < 4 * C_max * (1 + 2 * Real.sqrt E_uv))).mp hr_eps
        linarith
      calc ∫ x in boxSetND b3 L, _
          ≤ C_max * (∫ x in boxSetND b3 L, d_sq x) +
            2 * C_max * (∫ x in boxSetND b3 L, Real.sqrt (d_sq x) * Real.sqrt (g_sq x)) := hmono
        _ ≤ C_max * η + 2 * C_max * (Real.sqrt η * Real.sqrt E_uv) := by
            have h1 := mul_le_mul_of_nonneg_left hw_err hCpos.le
            have h2 := mul_le_mul_of_nonneg_left hI_cross (by positivity : 0 ≤ 2 * C_max)
            linarith
        _ ≤ ε / 2 := hfin
    linarith [hQ1_le, houter, hin_eq1, hin_eq2, hdiff_in, hv_lt]
  have hquad_eq : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      weakAnisoDtNPairing hL' hc_min (continuous_isoMat3 hγ₁e) (isAnisoElliptic_isoMat3 hbnd₁e)
        (embH1 L' hL' g (hg.of_le (by norm_num))) (embH1 L' hL' g (hg.of_le (by norm_num))) =
      weakAnisoDtNPairing hL' hc_min (continuous_isoMat3 hγ₂e) (isAnisoElliptic_isoMat3 hbnd₂e)
        (embH1 L' hL' g (hg.of_le (by norm_num))) (embH1 L' hL' g (hg.of_le (by norm_num))) :=
    fun g hg => le_antisymm
      (hquad_le hγ₁ hγ₂ hγ₁e hγ₂e hbnd₁ hbnd₂ hbnd₁e hbnd₂e hin₁ hin₂ hout hdtn g hg)
      (hquad_le hγ₂ hγ₁ hγ₂e hγ₁e hbnd₂ hbnd₁ hbnd₂e hbnd₁e hin₂ hin₁
        (fun x hx => (hout x hx).symm) (hasEqualWeakH1AnisoDtN_symm hL hc_min hdtn) g hg)
  intro g h hg hh
  have hp1 := weakAnisoDtNPairing_polarize hL' hc_min (continuous_isoMat3 hγ₁e)
    (isAnisoElliptic_isoMat3 hbnd₁e)
    (embH1 L' hL' g (hg.of_le (by norm_num))) (embH1 L' hL' h (hh.of_le (by norm_num)))
  have hp2 := weakAnisoDtNPairing_polarize hL' hc_min (continuous_isoMat3 hγ₂e)
    (isAnisoElliptic_isoMat3 hbnd₂e)
    (embH1 L' hL' g (hg.of_le (by norm_num))) (embH1 L' hL' h (hh.of_le (by norm_num)))
  rw [← embH1_add hL' (hg.of_le (by norm_num)) (hh.of_le (by norm_num)),
      ← embH1_sub hL' (hg.of_le (by norm_num)) (hh.of_le (by norm_num))] at hp1 hp2
  have hadd := hquad_eq (g + h) (hg.add hh)
  have hsub_q := hquad_eq (g - h) (hg.sub hh)
  linarith

/-- Orthogonal coordinate-signed swap mapping the bottom face `{x₂ = -L/2}` onto any of the 6
faces `{x_j = ±L/2}` of `Q_L` (`neg = false` → `-L/2`, `neg = true` → `+L/2`). -/
noncomputable def faceIso (j : Fin 3) (neg : Bool) : R3 ≃ₗᵢ[ℝ] R3 :=
  { toFun := fun x => WithLp.toLp 2 fun i =>
      (if i = j then (if neg then (-1 : ℝ) else 1) else 1) * x (Equiv.swap j 2 i)
    invFun := fun y => WithLp.toLp 2 fun i =>
      (if i = 2 then (if neg then (-1 : ℝ) else 1) else 1) * y (Equiv.swap j 2 i)
    map_add' := fun x y => by ext i; simp [mul_add]
    map_smul' := fun c x => by ext i; simp [mul_left_comm]
    left_inv := fun x => by
      ext i
      change (if i = 2 then (if neg then (-1 : ℝ) else 1) else 1) *
          ((if Equiv.swap j 2 i = j then (if neg then (-1 : ℝ) else 1) else 1) *
            x (Equiv.swap j 2 (Equiv.swap j 2 i))) = x i
      rw [Equiv.swap_apply_self]
      have hiff : Equiv.swap j 2 i = j ↔ i = 2 := by
        constructor
        · intro h; have := congrArg (Equiv.swap j 2) h; simpa using this
        · rintro rfl; simp
      by_cases hi : i = 2
      · subst hi; cases neg <;> simp
      · have hsi : Equiv.swap j 2 i ≠ j := mt hiff.mp hi
        simp [hi, hsi]
    right_inv := fun y => by
      ext i
      change (if i = j then (if neg then (-1 : ℝ) else 1) else 1) *
          ((if Equiv.swap j 2 i = 2 then (if neg then (-1 : ℝ) else 1) else 1) *
            y (Equiv.swap j 2 (Equiv.swap j 2 i))) = y i
      rw [Equiv.swap_apply_self]
      have hiff : Equiv.swap j 2 i = 2 ↔ i = j := by
        constructor
        · intro h; have := congrArg (Equiv.swap j 2) h; simpa using this
        · rintro rfl; simp
      by_cases hi : i = j
      · subst hi; cases neg <;> simp
      · have hsi : Equiv.swap j 2 i ≠ 2 := mt hiff.mp hi
        simp [hi, hsi]
    norm_map' := fun x => by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      have hsq : ∀ i : Fin 3,
          ‖(if i = j then (if neg then (-1 : ℝ) else 1) else 1) * x (Equiv.swap j 2 i)‖ ^ 2 =
            ‖x (Equiv.swap j 2 i)‖ ^ 2 := fun i => by
        rw [norm_mul, mul_pow]
        have hs1 : ‖if i = j then (if neg then (-1 : ℝ) else 1) else 1‖ ^ 2 = 1 := by
          split_ifs <;> cases neg <;> norm_num
        rw [hs1, one_mul]
      change ∑ i : Fin 3,
          ‖(if i = j then (if neg then (-1 : ℝ) else 1) else 1) * x (Equiv.swap j 2 i)‖ ^ 2 =
        ∑ i : Fin 3, ‖x i‖ ^ 2
      simp_rw [hsq]
      exact Equiv.sum_comp (Equiv.swap j 2) (fun k => ‖x k‖ ^ 2) }

lemma faceIso_apply (j : Fin 3) (neg : Bool) (x : R3) (i : Fin 3) :
    faceIso j neg x i = (if i = j then (if neg then -1 else 1) else 1) * x (Equiv.swap j 2 i) :=
  rfl

lemma faceIso_symm_apply (j : Fin 3) (neg : Bool) (y : R3) (i : Fin 3) :
    (faceIso j neg).symm y i =
      (if i = 2 then (if neg then -1 else 1) else 1) * y (Equiv.swap j 2 i) :=
  rfl

lemma faceIso_mem_openBox3_iff {L : ℝ} (j : Fin 3) (neg : Bool) (x : R3) :
    faceIso j neg x ∈ openBox3 L ↔ x ∈ openBox3 L := by
  simp only [openBox3, Set.mem_ofPred_eq, faceIso_apply]
  have habs : ∀ i : Fin 3,
      |(if i = j then (if neg then (-1 : ℝ) else 1) else 1) * x (Equiv.swap j 2 i)| =
        |x (Equiv.swap j 2 i)| := fun i => by
    rw [abs_mul]
    have h1 : |if i = j then (if neg then (-1 : ℝ) else 1) else 1| = 1 := by
      split_ifs <;> cases neg <;> norm_num
    rw [h1, one_mul]
  simp_rw [habs]
  exact ⟨fun h k => by simpa using h (Equiv.swap j 2 k), fun h k => h _⟩

lemma vanishesBoxBdryR_comp_faceIso {L : ℝ} (hL : 0 < L) (j : Fin 3) (neg : Bool) {e : R3 → ℝ}
    (he : VanishesBoxBdryR L e) (hcont : Continuous e) :
    VanishesBoxBdryR L (e ∘ faceIso j neg) := by
  intro k y hy
  have hmap : ∀ σ : ℝ, |σ| = L / 2 → faceIso j neg (boxPoint b3 k σ y) ∈ boxBdry3 L := by
    intro σ hσ
    have hbp_abs : ∀ m : Fin 3, |(boxPoint b3 k σ y) m| ≤ L / 2 := fun m => by
      rw [← inner_b3_eq]
      by_cases hm : m = k
      · subst hm; rw [boxPoint_inner_same, hσ]
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hm
        rw [boxPoint_inner_succAbove, abs_le]
        exact ⟨by linarith [(hy r trivial).1], (hy r trivial).2⟩
    refine ⟨mem_closedBox3_abs_iff.mpr fun m => ?_, Equiv.swap j 2 k, ?_⟩
    · rw [faceIso_apply, abs_mul]
      have h1 : |if m = j then (if neg then (-1 : ℝ) else 1) else 1| = 1 := by
        split_ifs <;> cases neg <;> norm_num
      rw [h1, one_mul]; exact hbp_abs _
    · rw [faceIso_apply, abs_mul, Equiv.swap_apply_self]
      have h1 : |if Equiv.swap j 2 k = j then (if neg then (-1 : ℝ) else 1) else 1| = 1 := by
        split_ifs <;> cases neg <;> norm_num
      rw [h1, one_mul, ← inner_b3_eq, boxPoint_inner_same, hσ]
  exact ⟨vanishes_on_boxBdry3_of_vanishesBoxBdryR hL he hcont
      (hmap (L / 2) (abs_of_pos (by linarith))),
    vanishes_on_boxBdry3_of_vanishesBoxBdryR hL he hcont
      (hmap (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (by linarith)]))⟩

lemma vanishesBoxBdryR_comp_faceIso_symm {L : ℝ} (hL : 0 < L) (j : Fin 3) (neg : Bool) {e : R3 → ℝ}
    (he : VanishesBoxBdryR L e) (hcont : Continuous e) :
    VanishesBoxBdryR L (e ∘ (faceIso j neg).symm) := by
  intro k y hy
  have hmap : ∀ σ : ℝ, |σ| = L / 2 → (faceIso j neg).symm (boxPoint b3 k σ y) ∈ boxBdry3 L := by
    intro σ hσ
    have hbp_abs : ∀ m : Fin 3, |(boxPoint b3 k σ y) m| ≤ L / 2 := fun m => by
      rw [← inner_b3_eq]
      by_cases hm : m = k
      · subst hm; rw [boxPoint_inner_same, hσ]
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hm
        rw [boxPoint_inner_succAbove, abs_le]
        exact ⟨by linarith [(hy r trivial).1], (hy r trivial).2⟩
    refine ⟨mem_closedBox3_abs_iff.mpr fun m => ?_, Equiv.swap j 2 k, ?_⟩
    · rw [faceIso_symm_apply, abs_mul]
      have h1 : |if m = 2 then (if neg then (-1 : ℝ) else 1) else 1| = 1 := by
        split_ifs <;> cases neg <;> norm_num
      rw [h1, one_mul]; exact hbp_abs _
    · rw [faceIso_symm_apply, abs_mul, Equiv.swap_apply_self]
      have h1 : |if Equiv.swap j 2 k = 2 then (if neg then (-1 : ℝ) else 1) else 1| = 1 := by
        split_ifs <;> cases neg <;> norm_num
      rw [h1, one_mul, ← inner_b3_eq, boxPoint_inner_same, hσ]
  exact ⟨vanishes_on_boxBdry3_of_vanishesBoxBdryR hL he hcont
      (hmap (L / 2) (abs_of_pos (by linarith))),
    vanishes_on_boxBdry3_of_vanishesBoxBdryR hL he hcont
      (hmap (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (by linarith)]))⟩

/-- **Cube-Face Symmetry Invariance of `HasEqualWeakH1AnisoDtN`:**
For every face `(j : Fin 3, neg : Bool)`, precomposing isotropic conductivities with `faceIso j neg`
preserves `HasEqualWeakH1AnisoDtN`. -/
theorem hasEqualWeakH1AnisoDtN_comp_faceIso {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (j : Fin 3) (neg : Bool) {γ₁ γ₂ : R3 → ℝ}
    (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min (continuous_isoMat3 hγ₁) (continuous_isoMat3 hγ₂)
      (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂)) :
    HasEqualWeakH1AnisoDtN hL hc_min
      (continuous_isoMat3 (hγ₁.comp (faceIso j neg).continuous))
      (continuous_isoMat3 (hγ₂.comp (faceIso j neg).continuous))
      (isAnisoElliptic_isoMat3 fun x => hbnd₁ (faceIso j neg x))
      (isAnisoElliptic_isoMat3 fun x => hbnd₂ (faceIso j neg x)) := by
  set T : R3 ≃ₗᵢ[ℝ] R3 := faceIso j neg
  have hT_c2 : ContDiff ℝ 2 T := T.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  have hTi_c2 : ContDiff ℝ 2 T.symm :=
    T.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  have hcov : ∀ (γ : R3 → ℝ) (u : R3 → ℝ) (hu : ContDiff ℝ 1 u),
      anisoWeakBilin L (isoMat3 (γ ∘ T)) u u =
        anisoWeakBilin L (isoMat3 γ) (u ∘ T.symm) (u ∘ T.symm) := by
    intro γ u hu
    rw [anisoWeakBilin_isoMat3_eq, anisoWeakBilin_isoMat3_eq,
      ← setIntegral_congr_set openBox3_ae_eq_boxSetND,
      ← setIntegral_congr_set openBox3_ae_eq_boxSetND]
    have hgrad_norm : ∀ x : R3,
        ∑ i : Fin 3, gradVec (u ∘ T.symm) (T x) i * gradVec (u ∘ T.symm) (T x) i =
          ∑ i : Fin 3, gradVec u x i * gradVec u x i := fun x => by
      have hfd : fderiv ℝ (u ∘ T.symm) (T x) =
          (fderiv ℝ u x).comp T.symm.toContinuousLinearMap := by
        have h1 := (hu.differentiable one_ne_zero (T.symm (T x))).hasFDerivAt.comp (T x)
          T.symm.toContinuousLinearMap.hasFDerivAt
        rw [T.symm_apply_apply] at h1
        exact h1.fderiv
      have hsum_eq : ∀ (f : R3 →L[ℝ] ℝ),
          ∑ i : Fin 3, f (EuclideanSpace.single i 1) * f (EuclideanSpace.single i 1) =
            ‖(InnerProductSpace.toDual ℝ R3).symm f‖ ^ 2 := fun f => by
        set v := (InnerProductSpace.toDual ℝ R3).symm f
        have hv : ∀ w : R3, f w = ⟪v, w⟫ := fun w => by
          have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := R3) (x := w) (y := f)
          exact h.symm
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hv, ← b3_eq_single, real_inner_comm, inner_b3_eq, Real.norm_eq_abs, sq_abs, sq]
      change ∑ i : Fin 3, fderiv ℝ (u ∘ T.symm) (T x) (EuclideanSpace.single i 1) *
          fderiv ℝ (u ∘ T.symm) (T x) (EuclideanSpace.single i 1) =
        ∑ i : Fin 3, fderiv ℝ u x (EuclideanSpace.single i 1) *
          fderiv ℝ u x (EuclideanSpace.single i 1)
      rw [hsum_eq, hsum_eq, hfd]
      set v := (InnerProductSpace.toDual ℝ R3).symm (fderiv ℝ u x)
      have hdual : (InnerProductSpace.toDual ℝ R3).symm
          ((fderiv ℝ u x).comp T.symm.toContinuousLinearMap) = T v := by
        apply (InnerProductSpace.toDual ℝ R3).injective
        ext w
        rw [LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply,
          InnerProductSpace.toDual_apply_apply]
        have hv : fderiv ℝ u x (T.symm w) = ⟪v, T.symm w⟫ := by
          have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := R3)
            (x := T.symm w) (y := fderiv ℝ u x)
          exact h.symm
        change fderiv ℝ u x (T.symm w) = ⟪T v, w⟫
        rw [hv, ← T.inner_map_map v (T.symm w), T.apply_symm_apply]
      rw [hdual, T.norm_map]
    have hmp : MeasurePreserving T volume volume := T.measurePreserving
    have hpre : T ⁻¹' openBox3 L = openBox3 L := by
      ext x; exact faceIso_mem_openBox3_iff j neg x
    have hemb : MeasurableEmbedding T := T.toHomeomorph.measurableEmbedding
    have hchg := hmp.setIntegral_preimage_emb hemb
      (fun y => γ y * ∑ i : Fin 3, gradVec (u ∘ T.symm) y i * gradVec (u ∘ T.symm) y i)
      (openBox3 L)
    rw [hpre] at hchg
    rw [← hchg]
    refine setIntegral_congr_fun (isOpen_openBox3 L).measurableSet fun x _ => ?_
    simp only [Function.comp_apply, hgrad_norm x]
  have hquad : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      weakAnisoDtNPairing hL hc_min (continuous_isoMat3 (hγ₁.comp T.continuous))
        (isAnisoElliptic_isoMat3 fun x => hbnd₁ (T x))
        (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL g (hg.of_le (by norm_num))) =
      weakAnisoDtNPairing hL hc_min (continuous_isoMat3 (hγ₂.comp T.continuous))
        (isAnisoElliptic_isoMat3 fun x => hbnd₂ (T x))
        (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL g (hg.of_le (by norm_num))) := by
    intro g hg
    have hquad_rel : ∀ (γ : R3 → ℝ) (hγ : Continuous γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max),
        weakAnisoDtNPairing hL hc_min (continuous_isoMat3 (hγ.comp T.continuous))
          (isAnisoElliptic_isoMat3 fun x => hbnd (T x))
          (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL g (hg.of_le (by norm_num))) =
        weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hbnd)
          (embH1 L hL (g ∘ T.symm) ((hg.comp hTi_c2).of_le (by norm_num)))
          (embH1 L hL (g ∘ T.symm) ((hg.comp hTi_c2).of_le (by norm_num))) := by
      intro γ hγ hbnd
      rw [weakAnisoDtNQuad_eq_sInf_smooth hL hc_min _ _ hg,
        weakAnisoDtNQuad_eq_sInf_smooth hL hc_min _ _ (hg.comp hTi_c2)]
      congr 1; ext E; constructor
      · rintro ⟨e, he, hbe, rfl⟩
        refine ⟨e ∘ T.symm, he.comp hTi_c2,
          vanishesBoxBdryR_comp_faceIso_symm hL j neg hbe he.continuous, ?_⟩
        rw [hcov γ (g + e) ((hg.add he).of_le (by norm_num))]; rfl
      · rintro ⟨e, he, hbe, rfl⟩
        refine ⟨e ∘ T, he.comp hT_c2,
          vanishesBoxBdryR_comp_faceIso hL j neg hbe he.continuous, ?_⟩
        rw [hcov γ (g + e ∘ T) ((hg.add (he.comp hT_c2)).of_le (by norm_num))]
        have hcomp : (g + e ∘ T) ∘ T.symm = g ∘ T.symm + e := by
          ext y; simp [T.apply_symm_apply]
        rw [hcomp]
    rw [hquad_rel γ₁ hγ₁ hbnd₁, hquad_rel γ₂ hγ₂ hbnd₂]
    exact hdtn (g ∘ T.symm) (g ∘ T.symm) (hg.comp hTi_c2) (hg.comp hTi_c2)
  intro g h hg hh
  have hp1 := weakAnisoDtNPairing_polarize hL hc_min (continuous_isoMat3 (hγ₁.comp T.continuous))
    (isAnisoElliptic_isoMat3 fun x => hbnd₁ (T x))
    (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))
  have hp2 := weakAnisoDtNPairing_polarize hL hc_min (continuous_isoMat3 (hγ₂.comp T.continuous))
    (isAnisoElliptic_isoMat3 fun x => hbnd₂ (T x))
    (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))
  rw [← embH1_add hL (hg.of_le (by norm_num)) (hh.of_le (by norm_num)),
      ← embH1_sub hL (hg.of_le (by norm_num)) (hh.of_le (by norm_num))] at hp1 hp2
  have hadd := hquad (g + h) (hg.add hh)
  have hsub_q := hquad (g - h) (hg.sub hh)
  linarith

end CutoffAndDomainExtension

/-! ## Section 2: Full `C^{1,α}` Boundary Value & Fréchet Derivative Determination on `∂Q_L` -/

section BoundaryDetermination3D

/-- Helper: real 1D box IBP from complex `box_ibp_C1_3D`. -/
private lemma box_ibp_C1_3D_real {L : ℝ} (hL : 0 < L) (j : Fin 3) {u v : R3 → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hvb : VanishesBoxBdryR L v) :
    ∫ x in boxSetND b3 L, u x * gradVec v x j =
      -∫ x in boxSetND b3 L, gradVec u x j * v x := by
  have huc : ContDiff ℝ 1 (fun x => (u x : ℂ)) := Complex.ofRealCLM.contDiff.comp hu
  have hvc : ContDiff ℝ 1 (fun x => (v x : ℂ)) := Complex.ofRealCLM.contDiff.comp hv
  have hdir : ∀ {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) (x : R3),
      dirDeriv b3 j (fun z => (f z : ℂ)) x = (gradVec f x j : ℂ) := fun {f} hf x => by
    unfold dirDeriv gradVec
    have hc : HasFDerivAt (fun z : R3 => (f z : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ f x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (hf.differentiable one_ne_zero x).hasFDerivAt
    rw [hc.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, b3_eq_single]
  have hibp := box_ibp_C1_3D hL j huc hvc (fun k y hy => by
    obtain ⟨h1, h2⟩ := hvb k y hy
    exact ⟨by simp [h1], by simp [h2]⟩)
  have h1 : (∫ x in boxSetND b3 L, (u x : ℂ) * dirDeriv b3 j (fun z => (v z : ℂ)) x) =
      ((∫ x in boxSetND b3 L, u x * gradVec v x j : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
      rw [hdir hv x]; push_cast; rfl
  have h2 : (∫ x in boxSetND b3 L, dirDeriv b3 j (fun z => (u z : ℂ)) x * (v x : ℂ)) =
      ((∫ x in boxSetND b3 L, gradVec u x j * v x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
      rw [hdir hu x]; push_cast; rfl
  rw [h1, h2] at hibp
  have hre := congrArg Complex.re hibp
  simpa using hre

/-- **Bottom-Face Boundary Value Determination for Arbitrary `C¹` Isotropic Conductivities:**
Direct corollary of `rough_holder_aniso_bdry_energy_asymp_3D_H1` (AH52) with `ξ = (1, 0)` and
`ρ = 1`. -/
theorem iso_bdry_value_bottom_face_3D_H1 {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min
      (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂))
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2) :
    γ₁ (pt3 x₀ (-L / 2)) = γ₂ (pt3 x₀ (-L / 2)) := by
  set p₀ : R3 := pt3 x₀ (-L / 2)
  have hp₀_cl : p₀ ∈ closedBox3 L := by
    rw [mem_closedBox3_abs_iff]
    intro j; fin_cases j
    · simpa [p₀] using hx0.le
    · simpa [p₀] using hx1.le
    · change |(pt3 x₀ (-L / 2)) 2| ≤ L / 2
      rw [pt3_apply_2, neg_div, abs_neg, abs_of_pos (by linarith : 0 < L / 2)]
  have hconv : Convex ℝ (closedBox3 L) := by
    intro x hx y hy a b ha hb hab
    rw [mem_closedBox3_iff] at hx hy ⊢
    intro j
    have hxj := hx j; have hyj := hy j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    constructor <;> nlinarith
  have hlip_of_c1 : ∀ {γ : R3 → ℝ}, ContDiff ℝ 1 γ →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3,
        |isoMat3 γ x i j - isoMat3 γ p₀ i j| ≤ M * ‖x - p₀‖ ^ (1 : ℝ) := fun {γ} hγ => by
    obtain ⟨B, hB⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn
      (hγ.continuous_fderiv one_ne_zero).norm.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun x hx i j => ?_⟩
    by_cases hij : i = j
    · subst hij
      simp only [isoMat3_apply, ↓reduceIte, Real.rpow_one]
      have hfd_bd : ∀ z ∈ closedBox3 L, ‖fderiv ℝ γ z‖ ≤ max B 0 := fun z hz => by
        have h := hB z hz
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
        exact h.trans (le_max_left _ _)
      have hmvt := hconv.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hγ.differentiable one_ne_zero z) hfd_bd hp₀_cl (boxSetND_subset_closedBox3 L hx)
      simpa [Real.norm_eq_abs] using hmvt
    · simp only [isoMat3_apply, hij, ↓reduceIte, sub_self, abs_zero]
      positivity
  obtain ⟨L₁, hL₁, hhol₁⟩ := hlip_of_c1 hγ₁
  obtain ⟨L₂, hL₂, hhol₂⟩ := hlip_of_c1 hγ₂
  set L_A : ℝ := max L₁ L₂
  have hLA : 0 ≤ L_A := le_trans hL₁ (le_max_left _ _)
  have hhol₁' : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3,
      |isoMat3 γ₁ x i j - isoMat3 γ₁ p₀ i j| ≤ L_A * ‖x - p₀‖ ^ (1 : ℝ) := fun x hx i j =>
    (hhol₁ x hx i j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hhol₂' : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3,
      |isoMat3 γ₂ x i j - isoMat3 γ₂ p₀ i j| ≤ L_A * ‖x - p₀‖ ^ (1 : ℝ) := fun x hx i j =>
    (hhol₂ x hx i j).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  set ξ : R2 := WithLp.toLp 2 ![1, 0]
  have hξ0 : ξ 0 = 1 := rfl
  have hξ1 : ξ 1 = 0 := rfl
  set r₀ : ℝ := L / 2
  have hr₀ : 0 < r₀ := by positivity
  have hr₀L : r₀ < L := by dsimp only [r₀]; linarith
  set s_max : ℝ := min 1 (min (L / 2 - |x₀ 0|) (L / 2 - |x₀ 1|) / 2)
  have hs_max : 0 < s_max :=
    lt_min zero_lt_one (by have := lt_min (sub_pos.mpr hx0) (sub_pos.mpr hx1); positivity)
  have hC_asymp : ∀ s : ℝ, 0 < s → s ≤ s_max →
      roughTanMass * |γ₁ p₀ - γ₂ p₀| ≤
        (4 * |roughBdryAsympC L r₀ c_min C_max L_A 1 ‖ξ‖| + 1) * s := fun s hs hss => by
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
    have ha1 := rough_holder_aniso_bdry_energy_asymp_3D_H1 (ξ := ξ) hL hr₀ hr₀L hs hs1 zero_lt_one
      le_rfl hc_min hLA (continuous_isoMat3 hγ₁.continuous) (isAnisoElliptic_isoMat3 hbnd₁)
      hx0s hx1s ⟨by simp [isoMat3_apply], by simp [isoMat3_apply]⟩ hhol₁' zero_lt_one
      (by simp [isoMat3_apply, hξ0, hξ1])
    have ha2 := rough_holder_aniso_bdry_energy_asymp_3D_H1 (ξ := ξ) hL hr₀ hr₀L hs hs1 zero_lt_one
      le_rfl hc_min hLA (continuous_isoMat3 hγ₂.continuous) (isAnisoElliptic_isoMat3 hbnd₂)
      hx0s hx1s ⟨by simp [isoMat3_apply], by simp [isoMat3_apply]⟩ hhol₂' zero_lt_one
      (by simp [isoMat3_apply, hξ0, hξ1])
    dsimp only at ha1 ha2
    have hgc_eq := hdtn (roughWkbCosBdry L r₀ x₀ ξ s) (roughWkbCosBdry L r₀ x₀ ξ s)
      (contDiff_roughWkbCosBdry L r₀ x₀ ξ s) (contDiff_roughWkbCosBdry L r₀ x₀ ξ s)
    have hgs_eq := hdtn (roughWkbSinBdry L r₀ x₀ ξ s) (roughWkbSinBdry L r₀ x₀ ξ s)
      (contDiff_roughWkbSinBdry L r₀ x₀ ξ s) (contDiff_roughWkbSinBdry L r₀ x₀ ξ s)
    have hsq1 : Real.sqrt (isoMat3 γ₁ p₀ 2 2 * (isoMat3 γ₁ p₀ 0 0 * ξ 0 ^ 2 +
        2 * isoMat3 γ₁ p₀ 0 1 * ξ 0 * ξ 1 + isoMat3 γ₁ p₀ 1 1 * ξ 1 ^ 2)) = γ₁ p₀ := by
      simp only [isoMat3_apply, hξ0, hξ1, ↓reduceIte]
      norm_num
      exact Real.sqrt_mul_self (le_trans hc_min.le (hbnd₁ p₀).1)
    have hsq2 : Real.sqrt (isoMat3 γ₂ p₀ 2 2 * (isoMat3 γ₂ p₀ 0 0 * ξ 0 ^ 2 +
        2 * isoMat3 γ₂ p₀ 0 1 * ξ 0 * ξ 1 + isoMat3 γ₂ p₀ 1 1 * ξ 1 ^ 2)) = γ₂ p₀ := by
      simp only [isoMat3_apply, hξ0, hξ1, ↓reduceIte]
      norm_num
      exact Real.sqrt_mul_self (le_trans hc_min.le (hbnd₂ p₀).1)
    rw [hsq1, Real.rpow_one] at ha1
    rw [hsq2, Real.rpow_one, ← hgc_eq, ← hgs_eq] at ha2
    have hdiff : roughTanMass * |γ₁ p₀ - γ₂ p₀| =
        |(roughTanMass * γ₁ p₀ - roughTanMass * γ₂ p₀)| := by
      rw [← mul_sub, abs_mul, abs_of_pos roughTanMass_pos]
    rw [hdiff]
    have htri : |roughTanMass * γ₁ p₀ - roughTanMass * γ₂ p₀| ≤
        2 * roughBdryAsympC L r₀ c_min C_max L_A 1 ‖ξ‖ * (s + s) := by
      have halg : roughTanMass * γ₁ p₀ - roughTanMass * γ₂ p₀ =
          (weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₁.continuous)
              (isAnisoElliptic_isoMat3 hbnd₁)
              (embH1 L hL (roughWkbCosBdry L r₀ x₀ ξ s)
                ((contDiff_roughWkbCosBdry L r₀ x₀ ξ s).of_le (by norm_num)))
              (embH1 L hL (roughWkbCosBdry L r₀ x₀ ξ s)
                ((contDiff_roughWkbCosBdry L r₀ x₀ ξ s).of_le (by norm_num))) +
            weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₁.continuous)
              (isAnisoElliptic_isoMat3 hbnd₁)
              (embH1 L hL (roughWkbSinBdry L r₀ x₀ ξ s)
                ((contDiff_roughWkbSinBdry L r₀ x₀ ξ s).of_le (by norm_num)))
              (embH1 L hL (roughWkbSinBdry L r₀ x₀ ξ s)
                ((contDiff_roughWkbSinBdry L r₀ x₀ ξ s).of_le (by norm_num))) -
            roughTanMass * γ₂ p₀) -
          (weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₁.continuous)
              (isAnisoElliptic_isoMat3 hbnd₁)
              (embH1 L hL (roughWkbCosBdry L r₀ x₀ ξ s)
                ((contDiff_roughWkbCosBdry L r₀ x₀ ξ s).of_le (by norm_num)))
              (embH1 L hL (roughWkbCosBdry L r₀ x₀ ξ s)
                ((contDiff_roughWkbCosBdry L r₀ x₀ ξ s).of_le (by norm_num))) +
            weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₁.continuous)
              (isAnisoElliptic_isoMat3 hbnd₁)
              (embH1 L hL (roughWkbSinBdry L r₀ x₀ ξ s)
                ((contDiff_roughWkbSinBdry L r₀ x₀ ξ s).of_le (by norm_num)))
              (embH1 L hL (roughWkbSinBdry L r₀ x₀ ξ s)
                ((contDiff_roughWkbSinBdry L r₀ x₀ ξ s).of_le (by norm_num))) -
            roughTanMass * γ₁ p₀) := by ring
      rw [halg]
      exact (abs_sub _ _).trans (by linarith [ha1, ha2])
    have hle_abs : roughBdryAsympC L r₀ c_min C_max L_A 1 ‖ξ‖ ≤
        |roughBdryAsympC L r₀ c_min C_max L_A 1 ‖ξ‖| := le_abs_self _
    nlinarith [htri, hle_abs, hs]
  by_contra hne
  have hpos : 0 < roughTanMass * |γ₁ p₀ - γ₂ p₀| :=
    mul_pos roughTanMass_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  set K : ℝ := 4 * |roughBdryAsympC L r₀ c_min C_max L_A 1 ‖ξ‖| + 1
  have hK : 0 < K := by positivity
  set s : ℝ := min s_max (roughTanMass * |γ₁ p₀ - γ₂ p₀| / (2 * K))
  have hs : 0 < s := lt_min hs_max (by positivity)
  have hbd := hC_asymp s hs (min_le_left _ _)
  have hs_le : s ≤ roughTanMass * |γ₁ p₀ - γ₂ p₀| / (2 * K) := min_le_right _ _
  have hKs : K * s ≤ roughTanMass * |γ₁ p₀ - γ₂ p₀| / 2 := by
    calc K * s ≤ K * (roughTanMass * |γ₁ p₀ - γ₂ p₀| / (2 * K)) :=
          mul_le_mul_of_nonneg_left hs_le hK.le
      _ = roughTanMass * |γ₁ p₀ - γ₂ p₀| / 2 := by field_simp [hK.ne']
  linarith

/-- **Full Boundary Value Determination on All of `∂Q_L` (Faces, Edges, and Corners):**
Any two `C¹` uniformly elliptic isotropic conductivities with equal weak `H¹(Q_L)` DtN maps agree
everywhere on `boxBdry3 L`. -/
theorem iso_bdry_value_determination_3D_H1 {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min
      (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂)) :
    ∀ p ∈ boxBdry3 L, γ₁ p = γ₂ p := by
  have hopen_face : ∀ (j : Fin 3) (neg : Bool) (x₀ : R2),
      |x₀ 0| < L / 2 → |x₀ 1| < L / 2 →
      γ₁ (faceIso j neg (pt3 x₀ (-L / 2))) = γ₂ (faceIso j neg (pt3 x₀ (-L / 2))) := by
    intro j neg x₀ hx0 hx1
    set T := faceIso j neg
    have hT : ContDiff ℝ 1 T := T.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
    exact iso_bdry_value_bottom_face_3D_H1 hL hc_min (hγ₁.comp hT) (hγ₂.comp hT)
      (fun x => hbnd₁ (T x)) (fun x => hbnd₂ (T x))
      (hasEqualWeakH1AnisoDtN_comp_faceIso hL hc_min j neg hγ₁.continuous hγ₂.continuous
        hbnd₁ hbnd₂ hdtn) hx0 hx1
  -- Extend from all 6 open faces to all of `boxBdry3 L` by continuity!
  intro p ⟨hp_cl, j, hj⟩
  have hσ : p j = L / 2 ∨ p j = -L / 2 := by
    rcases abs_cases (p j) with ⟨h, _⟩ | ⟨h, _⟩ <;> [left; right] <;> linarith
  set neg : Bool := decide (p j = L / 2)
  set σ : ℝ := p j
  have hneg_val : (if neg then (-1 : ℝ) else 1) * (-L / 2) = σ := by
    rcases hσ with hpos | hneg
    · have : neg = true := decide_eq_true hpos
      rw [this]; simp only [↓reduceIte, σ, hpos]; ring
    · have : neg = false := decide_eq_false (by linarith)
      rw [this]; simp [σ, hneg]
  have htend : Tendsto (fun n : ℕ =>
      (1 - 1 / ((n : ℝ) + 2)) • (p - σ • b3 j) + σ • b3 j) atTop (𝓝 p) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop))
    simpa using (h1.smul_const (p - σ • b3 j)).add_const (σ • b3 j)
  have heq_n : ∀ n : ℕ,
      γ₁ ((1 - 1 / ((n : ℝ) + 2)) • (p - σ • b3 j) + σ • b3 j) =
      γ₂ ((1 - 1 / ((n : ℝ) + 2)) • (p - σ • b3 j) + σ • b3 j) := by
    intro n
    set c : ℝ := 1 - 1 / ((n : ℝ) + 2)
    have hc0 : 0 < c := by dsimp only [c]; rw [sub_pos, div_lt_one (by positivity)]; linarith
    have hc1 : c < 1 := by dsimp only [c]; rw [sub_lt_self_iff]; positivity
    set q : R3 := c • (p - σ • b3 j) + σ • b3 j
    set y : R3 := (faceIso j neg).symm q
    set x₀ : R2 := WithLp.toLp 2 ![y 0, y 1]
    have hq_j : q j = σ := by
      simp [q, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, σ]
    have hq_other : ∀ m : Fin 3, m ≠ j → q m = c * p m := fun m hm => by
      simp [q, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hm]
    have hy2 : y 2 = -L / 2 := by
      simp only [y, faceIso_symm_apply, ↓reduceIte, Equiv.swap_apply_right, hq_j]
      cases hneg_b : neg
      · simp [hneg_b] at hneg_val; simp; linarith
      · simp [hneg_b] at hneg_val; simp; linarith
    have hpt3 : pt3 x₀ (-L / 2) = y := by
      ext m; fin_cases m
      · simp [x₀]
      · simp [x₀]
      · simp [hy2]
    have hx_lt : ∀ k : Fin 2, |x₀ k| < L / 2 := fun k => by
      have hxk : x₀ k = y k.castSucc := by fin_cases k <;> rfl
      rw [hxk]
      have hne2 : (k.castSucc : Fin 3) ≠ 2 := by fin_cases k <;> decide
      have hsw_ne : Equiv.swap j 2 k.castSucc ≠ j := by
        intro h; have := congrArg (Equiv.swap j 2) h
        simp only [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
        exact hne2 this
      rw [faceIso_symm_apply]
      simp only [hne2, ↓reduceIte, one_mul, hq_other _ hsw_ne, abs_mul, abs_of_pos hc0]
      have hpb : |p (Equiv.swap j 2 k.castSucc)| ≤ L / 2 := mem_closedBox3_abs_iff.mp hp_cl _
      nlinarith [abs_nonneg (p (Equiv.swap j 2 k.castSucc))]
    have hmap : faceIso j neg (pt3 x₀ (-L / 2)) = q := by
      rw [hpt3]; exact (faceIso j neg).apply_symm_apply q
    rw [← hmap]
    exact hopen_face j neg x₀ (hx_lt 0) (hx_lt 1)
  have h1 := (hγ₁.continuous.tendsto p).comp htend
  have h2 := ((hγ₂.continuous.tendsto p).comp htend).congr fun n => (heq_n n).symm
  exact tendsto_nhds_unique h1 h2

/-! ### 1D Exponential Integral Bounds & Weighted Hardy Inequality on `H¹₀(Q_L)` -/

private lemma integral_pow_mul_exp_neg_unit (k : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ u in (0 : ℝ)..R, u ^ k * Real.exp (-u) ≤ (Nat.factorial k : ℝ) := by
  induction k with
  | zero =>
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) R,
        HasDerivAt (fun t : ℝ => -Real.exp (-t)) (u ^ 0 * Real.exp (-u)) u := fun u _ => by
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-u)) u :=
        ((hasDerivAt_id u).fun_neg.exp).congr_deriv (by simp only [id_eq]; ring)
      exact h1.fun_neg.congr_deriv (by ring)
    have hint : IntervalIntegrable (fun u : ℝ => u ^ 0 * Real.exp (-u)) volume 0 R :=
      ((continuous_pow 0).mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 R
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [Nat.factorial_zero, Nat.cast_one, neg_zero, Real.exp_zero, sub_neg_eq_add]
    linarith [Real.exp_pos (-R)]
  | succ k ih =>
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) R,
        HasDerivAt (fun t : ℝ => -(t ^ (k + 1) * Real.exp (-t)))
          (u ^ (k + 1) * Real.exp (-u) - ((k + 1 : ℕ) : ℝ) * (u ^ k * Real.exp (-u))) u :=
      fun u _ => by
        have h1 : HasDerivAt (fun t : ℝ => t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * u ^ k) u :=
          hasDerivAt_pow (k + 1) u
        have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-u)) u :=
          ((hasDerivAt_id u).fun_neg.exp).congr_deriv (by simp only [id_eq]; ring)
        exact (h1.fun_mul h2).fun_neg.congr_deriv (by ring)
    have hint1 : IntervalIntegrable (fun u : ℝ => u ^ (k + 1) * Real.exp (-u)) volume 0 R :=
      ((continuous_pow (k + 1)).mul
        (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 R
    have hint2 : IntervalIntegrable
        (fun u : ℝ => ((k + 1 : ℕ) : ℝ) * (u ^ k * Real.exp (-u))) volume 0 R :=
      (continuous_const.mul ((continuous_pow k).mul
        (Real.continuous_exp.comp continuous_neg))).intervalIntegrable 0 R
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hftc
    have h0 : -((0 : ℝ) ^ (k + 1) * Real.exp (-0)) = 0 := by simp
    have hRnn : 0 ≤ R ^ (k + 1) * Real.exp (-R) := mul_nonneg (pow_nonneg hR _) (Real.exp_pos _).le
    have hfac : ((Nat.factorial (k + 1) : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [h0, sub_zero] at hftc
    rw [hfac]
    have hmul := mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (k + 1))
    linarith

private lemma integral_pow_mul_exp_neg_le (k : ℕ) {c L : ℝ} (hc : 0 < c) (hL : 0 ≤ L) :
    ∫ t in (0 : ℝ)..L, t ^ k * Real.exp (-c * t) ≤ (Nat.factorial k : ℝ) / c ^ (k + 1) := by
  have hchg := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ => u ^ k * Real.exp (-u)) hc.ne' (a := (0 : ℝ)) (b := L)
  simp only [mul_zero, mul_pow] at hchg
  have hpull : (∫ t in (0 : ℝ)..L, c ^ k * t ^ k * Real.exp (-(c * t))) =
      c ^ k * ∫ t in (0 : ℝ)..L, t ^ k * Real.exp (-c * t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by
      rw [show -(c * t) = -c * t by ring]; ring
  rw [hpull] at hchg
  have h1 := integral_pow_mul_exp_neg_unit k (mul_nonneg hc.le hL)
  have hck : 0 < c ^ k := pow_pos hc k
  have h2 : c ^ k * ∫ t in (0 : ℝ)..L, t ^ k * Real.exp (-c * t) ≤
      c⁻¹ * (Nat.factorial k : ℝ) := by
    rw [hchg]; exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
  have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hck.le)
  have hL_eq : (c ^ k)⁻¹ * (c ^ k * ∫ t in (0 : ℝ)..L, t ^ k * Real.exp (-c * t)) =
      ∫ t in (0 : ℝ)..L, t ^ k * Real.exp (-c * t) := by field_simp [hck.ne']
  have hR_eq : (c ^ k)⁻¹ * (c⁻¹ * (Nat.factorial k : ℝ)) = (Nat.factorial k : ℝ) / c ^ (k + 1) := by
    rw [pow_succ]; field_simp [hc.ne', hck.ne']
  linarith

private lemma integral_t_mul_exp_neg_ge {s R : ℝ} (hs : 0 < s) (hR : 2 * s ≤ R) :
    s ^ 2 / 8 ≤ ∫ t in (0 : ℝ)..R, t * Real.exp (-2 * t / s) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt (fun τ : ℝ => -(s / 2) * (τ + s / 2) * Real.exp (-2 * τ / s))
        (t * Real.exp (-2 * t / s)) t := fun t _ => by
    have h1 : HasDerivAt (fun τ : ℝ => -(s / 2) * (τ + s / 2)) (-(s / 2)) t := by
      simpa using ((hasDerivAt_id t).add_const (s / 2)).const_mul (-(s / 2))
    have h2 : HasDerivAt (fun τ : ℝ => Real.exp (-2 * τ / s))
        (Real.exp (-2 * t / s) * (-2 / s)) t := by
      have ha : HasDerivAt (fun τ : ℝ => -2 * τ / s) (-2 / s) t := by
        simpa using ((hasDerivAt_id t).const_mul (-2 : ℝ)).div_const s
      exact ha.exp
    refine (h1.fun_mul h2).congr_deriv ?_
    field_simp [hs.ne']; ring
  have hint : IntervalIntegrable (fun t : ℝ => t * Real.exp (-2 * t / s)) volume 0 R :=
    (continuous_id.mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).div_const s))).intervalIntegrable 0 R
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  set u : ℝ := 2 * R / s
  have hu : 4 ≤ u := by
    dsimp only [u]; rw [le_div_iff₀ hs]; linarith
  have hexp_lb : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    have h := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ u) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have htail : (1 + u) * Real.exp (-u) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
    nlinarith [hexp_lb, hu]
  have halg : -(s / 2) * (R + s / 2) * Real.exp (-2 * R / s) -
      -(s / 2) * (0 + s / 2) * Real.exp (-2 * 0 / s) =
      (s ^ 2 / 4) * (1 - (1 + u) * Real.exp (-u)) := by
    have hneg : -2 * R / s = -u := by dsimp only [u]; ring
    rw [hneg, mul_zero, zero_div, Real.exp_zero]
    dsimp only [u]; field_simp [hs.ne']; ring
  rw [halg]
  nlinarith [htail, sq_pos_of_pos hs]

private lemma integral_rpow_one_add_mul_exp_neg_le {α s L : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hs : 0 < s) (hL : 0 ≤ L) :
    ∫ t in (0 : ℝ)..L, t ^ (1 + α) * Real.exp (-2 * t / s) ≤ (5 / 4) * s ^ (2 + α) := by
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) L,
      t ^ (1 + α) * Real.exp (-2 * t / s) ≤
        ((s / 2) ^ α * (t * Real.exp (-(2 / s) * t)) +
          (s / 2) ^ (α - 1) * (t ^ 2 * Real.exp (-(2 / s) * t))) := fun t ht => by
    have ht0 : 0 ≤ t := ht.1
    have hs2 : 0 < s / 2 := by positivity
    set u : ℝ := 2 * t / s
    have hu0 : 0 ≤ u := by positivity
    have hu_le : u ^ (1 + α) ≤ u + u ^ 2 := by
      rcases le_or_gt u 1 with hu1 | hu1
      · have h1 : u ^ (1 + α) ≤ u ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' hu0 hu1 (by positivity) (by linarith)
        rw [Real.rpow_one] at h1; linarith [sq_nonneg u]
      · have h1 : u ^ (1 + α) ≤ u ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith)
        rw [Real.rpow_two] at h1; linarith
    have ht_eq : t = (s / 2) * u := by dsimp only [u]; field_simp [hs.ne']
    have ht_pow : t ^ (1 + α) ≤ (s / 2) ^ α * t + (s / 2) ^ (α - 1) * t ^ 2 := by
      rw [ht_eq, Real.mul_rpow hs2.le hu0]
      have hmul := mul_le_mul_of_nonneg_left hu_le (Real.rpow_nonneg hs2.le (1 + α))
      have h1 : (s / 2) ^ (1 + α) * u = (s / 2) ^ α * ((s / 2) * u) := by
        rw [Real.rpow_add hs2, Real.rpow_one]; ring
      have h2 : (s / 2) ^ (1 + α) * u ^ 2 = (s / 2) ^ (α - 1) * ((s / 2) * u) ^ 2 := by
        have hsub : (s / 2) ^ (1 + α) = (s / 2) ^ (α - 1) * (s / 2) ^ 2 := by
          rw [← Real.rpow_natCast (s / 2) 2, ← Real.rpow_add hs2]; congr 1; ring
        rw [hsub]; ring
      rw [mul_add, h1, h2] at hmul
      exact hmul
    have hexp_eq : -2 * t / s = -(2 / s) * t := by ring
    rw [hexp_eq]
    have h2 := mul_le_mul_of_nonneg_right ht_pow (Real.exp_pos (-(2 / s) * t)).le
    linarith
  have hi_l : IntervalIntegrable (fun t : ℝ => t ^ (1 + α) * Real.exp (-2 * t / s)) volume 0 L :=
    ((continuous_id.rpow_const fun _ => Or.inr (by linarith)).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).div_const s))).intervalIntegrable 0 L
  have hi_1 : IntervalIntegrable (fun t : ℝ => t * Real.exp (-(2 / s) * t)) volume 0 L :=
    (continuous_id.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 L
  have hi_2 : IntervalIntegrable (fun t : ℝ => t ^ 2 * Real.exp (-(2 / s) * t)) volume 0 L :=
    ((continuous_pow 2).mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 L
  have hmono := intervalIntegral.integral_mono_on hL hi_l
    ((hi_1.const_mul _).add (hi_2.const_mul _)) hpt
  rw [intervalIntegral.integral_add (hi_1.const_mul _) (hi_2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hb1 : ∫ t in (0 : ℝ)..L, t * Real.exp (-(2 / s) * t) ≤ 1 / (2 / s) ^ 2 := by
    simpa [Nat.factorial] using integral_pow_mul_exp_neg_le 1 (by positivity : 0 < 2 / s) hL
  have hb2 : ∫ t in (0 : ℝ)..L, t ^ 2 * Real.exp (-(2 / s) * t) ≤ 2 / (2 / s) ^ 3 := by
    simpa [Nat.factorial] using integral_pow_mul_exp_neg_le 2 (by positivity : 0 < 2 / s) hL
  have hs2 : 0 < s / 2 := by positivity
  have hterm1 : (s / 2) ^ α * (1 / (2 / s) ^ 2) ≤ (1 / 4) * s ^ (2 + α) := by
    have hpow : (s / 2) ^ α ≤ s ^ α := Real.rpow_le_rpow hs2.le (by linarith) hα0.le
    have heq : 1 / (2 / s) ^ 2 = (1 / 4) * s ^ 2 := by field_simp [hs.ne']; ring
    rw [heq, Real.rpow_add hs, Real.rpow_two]
    nlinarith [hpow, sq_nonneg s]
  have hterm2 : (s / 2) ^ (α - 1) * (2 / (2 / s) ^ 3) ≤ s ^ (2 + α) := by
    have hpow : (s / 2) ^ (α - 1) = 2 ^ (1 - α) * s ^ (α - 1) := by
      rw [div_eq_mul_inv, Real.mul_rpow hs.le (by positivity), Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two, show -(α - 1) = 1 - α by ring, mul_comm]
    have h2le : (2 : ℝ) ^ (1 - α) ≤ 2 := by
      calc (2 : ℝ) ^ (1 - α) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        _ = 2 := Real.rpow_one 2
    have heq : 2 / (2 / s) ^ 3 = (1 / 4) * s ^ 3 := by field_simp [hs.ne']; ring
    have hs3 : s ^ (α - 1) * s ^ 3 = s ^ (2 + α) := by
      rw [← Real.rpow_natCast s 3, ← Real.rpow_add hs]; congr 1; ring
    rw [hpow, heq]
    calc 2 ^ (1 - α) * s ^ (α - 1) * (1 / 4 * s ^ 3)
        = (1 / 4) * 2 ^ (1 - α) * (s ^ (α - 1) * s ^ 3) := by ring
      _ ≤ (1 / 4) * 2 * (s ^ (α - 1) * s ^ 3) := by
            have hnn : 0 ≤ s ^ (α - 1) * s ^ 3 := by positivity
            nlinarith
      _ ≤ s ^ (2 + α) := by rw [hs3]; linarith [Real.rpow_pos_of_pos hs (2 + α)]
  have h1 := mul_le_mul_of_nonneg_left hb1 (Real.rpow_nonneg hs2.le α)
  have h2 := mul_le_mul_of_nonneg_left hb2 (Real.rpow_nonneg hs2.le (α - 1))
  linarith

/-- **Weighted 1D Exponential Hardy Pairing Inequality on `H¹₀(Q_L)`:**
For any continuous `F : R3 → ℝ`, `s > 0`, and `r ∈ H10Box3 L hL`,
`|⟪F, r⟫_{L²(Q_L)}| ≤ s * (∫_{Q_L} exp((x₂ + L/2)/s) F(x)² dx)^{1/2} * ‖∇r‖_{L²(Q_L)}`. -/
theorem h10_weighted_exp_pairing_le {L s : ℝ} (hL : 0 < L) (hs : 0 < s)
    {F : R3 → ℝ} (hF : Continuous F) {r : H1Box3 L} (hr : r ∈ H10Box3 L hL) :
    |inner ℝ ((memLp_two_μBox3_of_continuous L hF).toLp F) (h1ValLp L r)| ≤
      s * Real.sqrt (∫ x in boxSetND b3 L, Real.exp ((x 2 + L / 2) / s) * (F x) ^ 2) *
        Real.sqrt (h1GradNormSq L r) := by
  set C_F : ℝ := s * Real.sqrt (∫ x in boxSetND b3 L, Real.exp ((x 2 + L / 2) / s) * (F x) ^ 2)
  have hcl : IsClosed { u : H1Box3 L |
      |inner ℝ ((memLp_two_μBox3_of_continuous L hF).toLp F) (h1ValLp L u)| ≤
        C_F * Real.sqrt (h1GradNormSq L u) } :=
    isClosed_le
      ((continuous_inner.comp (continuous_const.prodMk (h1ValLp L).continuous)).abs)
      (continuous_const.mul (continuous_h1GradNormSq L).sqrt)
  refine H10Box3_closed_prop hL hcl (fun e he hb => ?_) r hr
  have he1 : ContDiff ℝ 1 e := he.of_le (by norm_num)
  have hinner_eq : inner ℝ ((memLp_two_μBox3_of_continuous L hF).toLp F)
      (h1ValLp L (embH1 L hL e he1)) = ∫ x in boxSetND b3 L, F x * e x := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    have hv := valProjCLM.coeFn_compLp (embH1 L hL e he1).1
    filter_upwards [(memLp_two_μBox3_of_continuous L hF).coeFn_toLp, hv,
      (memLp_two_μBox3_of_continuous L (continuous_jet4 he1)).coeFn_toLp] with x hFx hvx hjx
    change inner ℝ ((memLp_two_μBox3_of_continuous L hF).toLp F x)
      ((h1ValLp L (embH1 L hL e he1)) x) = F x * e x
    have hval : (h1ValLp L (embH1 L hL e he1)) x = e x := by
      have h1 : (h1ValLp L (embH1 L hL e he1)) x = valProjCLM ((embH1 L hL e he1).1 x) := hvx
      rw [h1]
      change ((((memLp_two_μBox3_of_continuous L (continuous_jet4 he1)).toLp (jet4 e)) x) :
        EuclideanSpace ℝ (Fin 4)) 0 = e x
      rw [hjx]; simp [jet4]
    rw [hFx, hval, real_inner_eq_re_inner, RCLike.re_to_real]; simp [mul_comm]
  rw [hinner_eq, h1GradNormSq_embH1 hL he1]
  -- 1D weighted Hardy inequality on `e ∈ C²₀(Q_L)`:
  -- `∫_{Q_L} exp(-(x₂ + L/2)/s) e(x)² dx ≤ s² ∫_{Q_L} (∂₂ e(x))² dx ≤ s² ∫_{Q_L} |∇e(x)|² dx`
  have hhardy : ∫ x in boxSetND b3 L, Real.exp (-(x 2 + L / 2) / s) * (e x) ^ 2 ≤
      s ^ 2 * ∫ x in boxSetND b3 L, ∑ i : Fin 3, (gradVec e x i) ^ 2 := by
    have hcont_l : Continuous (fun x : R3 => Real.exp (-(x 2 + L / 2) / s) * (e x) ^ 2) :=
      (Real.continuous_exp.comp
        ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add
          continuous_const).neg).div_const s)).mul (he1.continuous.pow 2)
    have hcont_g2 : Continuous (fun x : R3 => (gradVec e x 2) ^ 2) :=
      (continuous_gradVec_coord_h1 he1 2).pow 2
    have hiter_real : ∀ {g : R3 → ℝ}, Continuous g →
        ∫ x in boxSetND b3 L, g x =
          ∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), g (boxPoint b3 2 t y) := fun {g} hg => by
      have hc := integral_boxSetND_eq_iterated (m := 2) b3 hL 2 (Complex.continuous_ofReal.comp hg)
      have hre := congrArg Complex.re hc
      dsimp only [Function.comp_apply] at hre
      have h1 : (∫ x in boxSetND b3 L, (g x : ℂ)).re = ∫ x in boxSetND b3 L, g x := by
        rw [integral_complex_ofReal]; simp
      have h2 : (∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), (g (boxPoint b3 2 t y) : ℂ)).re =
          ∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), g (boxPoint b3 2 t y) := by
        have hinner : (fun y : Fin 2 → ℝ =>
            ∫ t in (-L / 2)..(L / 2), (g (boxPoint b3 2 t y) : ℂ)) =
            fun y => ((∫ t in (-L / 2)..(L / 2), g (boxPoint b3 2 t y) : ℝ) : ℂ) :=
          funext fun y => intervalIntegral.integral_ofReal
        rw [hinner, integral_complex_ofReal]; simp
      rw [← h1, ← h2]
      exact hre
    have hbp_t : ∀ y : Fin 2 → ℝ, Continuous (fun t : ℝ => boxPoint b3 2 t y) := fun y => by
      have heq : (fun t : ℝ => boxPoint b3 2 t y) = fun t => boxPoint b3 2 0 y + t • b3 2 :=
        funext fun t => boxPoint_eq_add_smul b3 2 t y
      rw [heq]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hbp_prod : Continuous (fun p : (Fin 2 → ℝ) × ℝ => boxPoint b3 2 p.2 p.1) := by
      have heq : (fun p : (Fin 2 → ℝ) × ℝ => boxPoint b3 2 p.2 p.1) =
          fun p => boxPoint b3 2 0 p.1 + p.2 • b3 2 :=
        funext fun p => boxPoint_eq_add_smul b3 2 p.2 p.1
      rw [heq]
      exact ((continuous_boxPoint b3 2 0).comp continuous_fst).add
        (continuous_snd.smul continuous_const)
    have hslice_int : ∀ {g : R3 → ℝ}, Continuous g →
        IntegrableOn (fun y : Fin 2 → ℝ => ∫ t in (-L / 2)..(L / 2), g (boxPoint b3 2 t y))
          (boxCube 2 L) volume := fun {g} hg => by
      have hsc : Continuous (fun y : Fin 2 → ℝ =>
          ∫ t in (-L / 2)..(L / 2), g (boxPoint b3 2 t y)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun y t => g (boxPoint b3 2 t y)) (hg.comp hbp_prod) (-L / 2) (L / 2)
      exact (hsc.continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set
        (Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self)
    have hle_g2 : ∫ x in boxSetND b3 L, Real.exp (-(x 2 + L / 2) / s) * (e x) ^ 2 ≤
        s ^ 2 * ∫ x in boxSetND b3 L, (gradVec e x 2) ^ 2 := by
      have hfl := hiter_real hcont_l
      have hfg := hiter_real hcont_g2
      rw [hfl, hfg, ← integral_const_mul]
      have h1d : ∀ y ∈ boxCube 2 L,
          (∫ t in (-L / 2)..(L / 2),
            Real.exp (-((boxPoint b3 2 t y) 2 + L / 2) / s) * (e (boxPoint b3 2 t y)) ^ 2) ≤
          s ^ 2 * ∫ t in (-L / 2)..(L / 2), (gradVec e (boxPoint b3 2 t y) 2) ^ 2 := by
        intro y hy
        set G : ℝ := ∫ τ in (-L / 2)..(L / 2), (gradVec e (boxPoint b3 2 τ y) 2) ^ 2
        have hG_nn : 0 ≤ G := intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
        have hpt_t : ∀ t ∈ Set.Icc (-L / 2) (L / 2),
            Real.exp (-((boxPoint b3 2 t y) 2 + L / 2) / s) * (e (boxPoint b3 2 t y)) ^ 2 ≤
              G * ((t + L / 2) * Real.exp (-(t + L / 2) / s)) := fun t ht => by
          have hbp2 : (boxPoint b3 2 t y) 2 = t := by rw [← inner_b3_eq, boxPoint_inner_same]
          rw [hbp2]
          have hderiv : ∀ τ ∈ Set.uIcc (-L / 2) t,
              HasDerivAt (fun r => e (boxPoint b3 2 r y)) (gradVec e (boxPoint b3 2 τ y) 2) τ :=
            fun τ _ => by
              have hf := (he1.differentiable one_ne_zero (boxPoint b3 2 τ y)).hasFDerivAt
              have hc := hf.comp_hasDerivAt τ (hasDerivAt_boxPoint b3 2 y τ)
              simpa [Function.comp_def, gradVec, b3_eq_single] using hc
          have hcont_d : Continuous (fun τ : ℝ => gradVec e (boxPoint b3 2 τ y) 2) :=
            (continuous_gradVec_coord_h1 he1 2).comp (hbp_t y)
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            (hcont_d.intervalIntegrable _ _)
          have h0 : e (boxPoint b3 2 (-L / 2) y) = 0 := (hb 2 y hy).2
          rw [h0, sub_zero] at hftc
          -- Cauchy–Schwarz on `(-L/2)..t`: `(∫ 1 * f)² ≤ (t + L/2) * ∫ f²`
          have he_sq : (e (boxPoint b3 2 t y)) ^ 2 ≤ (t + L / 2) * G := by
            rw [← hftc]
            have hle_t : -L / 2 ≤ t := ht.1
            have hcs_1d : (∫ τ in (-L / 2)..t, gradVec e (boxPoint b3 2 τ y) 2) ^ 2 ≤
                (t - (-L / 2)) * ∫ τ in (-L / 2)..t, (gradVec e (boxPoint b3 2 τ y) 2) ^ 2 := by
              set I1 := ∫ τ in (-L / 2)..t, gradVec e (boxPoint b3 2 τ y) 2
              set I2 := ∫ τ in (-L / 2)..t, (gradVec e (boxPoint b3 2 τ y) 2) ^ 2
              have hquad : ∀ c : ℝ, 0 ≤ c ^ 2 * (t - (-L / 2)) + 2 * c * I1 + I2 := fun c => by
                have hnn : 0 ≤ ∫ τ in (-L / 2)..t, (c + gradVec e (boxPoint b3 2 τ y) 2) ^ 2 :=
                  intervalIntegral.integral_nonneg hle_t fun _ _ => sq_nonneg _
                have hexp : (∫ τ in (-L / 2)..t, (c + gradVec e (boxPoint b3 2 τ y) 2) ^ 2) =
                    c ^ 2 * (t - (-L / 2)) + 2 * c * I1 + I2 := by
                  have hc1 : IntervalIntegrable (fun _ : ℝ => c ^ 2) volume (-L / 2) t :=
                    intervalIntegrable_const
                  have hc2 : IntervalIntegrable
                      (fun τ : ℝ => 2 * c * gradVec e (boxPoint b3 2 τ y) 2) volume (-L / 2) t :=
                    (continuous_const.mul hcont_d).intervalIntegrable _ _
                  have hc3 : IntervalIntegrable
                      (fun τ : ℝ => (gradVec e (boxPoint b3 2 τ y) 2) ^ 2) volume (-L / 2) t :=
                    (hcont_d.pow 2).intervalIntegrable _ _
                  have heq : (fun τ : ℝ => (c + gradVec e (boxPoint b3 2 τ y) 2) ^ 2) =
                      fun τ => (c ^ 2 + 2 * c * gradVec e (boxPoint b3 2 τ y) 2) +
                        (gradVec e (boxPoint b3 2 τ y) 2) ^ 2 := funext fun τ => by ring
                  rw [heq, intervalIntegral.integral_add (hc1.add hc2) hc3,
                    intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_const,
                    smul_eq_mul, mul_comm (t - (-L / 2)), intervalIntegral.integral_const_mul]
                linarith
              by_cases hlen : t - (-L / 2) = 0
              · have hte : t = -L / 2 := by linarith
                simp [I1, hte]
              · set len : ℝ := t - (-L / 2)
                have hlen_pos : 0 < len :=
                  lt_of_le_of_ne (by dsimp only [len]; linarith) (Ne.symm hlen)
                have hq := hquad (-I1 / len)
                have hmul := mul_le_mul_of_nonneg_left hq hlen_pos.le
                have halg : len * ((-I1 / len) ^ 2 * len + 2 * (-I1 / len) * I1 + I2) =
                    len * I2 - I1 ^ 2 := by
                  field_simp [hlen_pos.ne']; ring
                linarith
            have hmono_int : ∫ τ in (-L / 2)..t, (gradVec e (boxPoint b3 2 τ y) 2) ^ 2 ≤ G := by
              have hi_1 := (hcont_d.pow 2).intervalIntegrable (μ := volume) (-L / 2) t
              have hi_2 := (hcont_d.pow 2).intervalIntegrable (μ := volume) t (L / 2)
              have hadd : (∫ τ in (-L / 2)..t, (gradVec e (boxPoint b3 2 τ y) 2) ^ 2) +
                  (∫ τ in t..(L / 2), (gradVec e (boxPoint b3 2 τ y) 2) ^ 2) = G :=
                intervalIntegral.integral_add_adjacent_intervals hi_1 hi_2
              have hnn2 : 0 ≤ ∫ τ in t..(L / 2), (gradVec e (boxPoint b3 2 τ y) 2) ^ 2 :=
                intervalIntegral.integral_nonneg ht.2 fun _ _ => sq_nonneg _
              linarith only [hadd, hnn2]
            have hlen_eq : t - (-L / 2) = t + L / 2 := by ring
            rw [hlen_eq] at hcs_1d
            exact hcs_1d.trans (mul_le_mul_of_nonneg_left hmono_int (by linarith))
          have h1 := mul_le_mul_of_nonneg_left he_sq (Real.exp_pos (-(t + L / 2) / s)).le
          linarith
        have hi_a : IntervalIntegrable
            (fun t : ℝ => Real.exp (-((boxPoint b3 2 t y) 2 + L / 2) / s) *
              (e (boxPoint b3 2 t y)) ^ 2) volume (-L / 2) (L / 2) :=
          (hcont_l.comp (hbp_t y)).intervalIntegrable _ _
        have hi_b : IntervalIntegrable
            (fun t : ℝ => G * ((t + L / 2) * Real.exp (-(t + L / 2) / s)))
            volume (-L / 2) (L / 2) :=
          (continuous_const.mul ((continuous_id.add continuous_const).mul
            (Real.continuous_exp.comp
              (((continuous_id.add continuous_const).neg).div_const s)))).intervalIntegrable _ _
        have hmono := intervalIntegral.integral_mono_on (by linarith) hi_a hi_b hpt_t
        rw [intervalIntegral.integral_const_mul] at hmono
        have hshift : (∫ t in (-L / 2)..(L / 2), (t + L / 2) * Real.exp (-(t + L / 2) / s)) =
            ∫ u in (0 : ℝ)..L, u * Real.exp (-(1 / s) * u) := by
          have h1 := intervalIntegral.integral_comp_add_right
            (fun u : ℝ => u * Real.exp (-(1 / s) * u)) (L / 2) (a := -L / 2) (b := L / 2)
          rw [show -L / 2 + L / 2 = 0 by ring, show L / 2 + L / 2 = L by ring] at h1
          rw [← h1]
          exact intervalIntegral.integral_congr fun t _ => by congr 2; ring
        have hs2_bd : ∫ u in (0 : ℝ)..L, u * Real.exp (-(1 / s) * u) ≤ s ^ 2 := by
          have h := integral_pow_mul_exp_neg_le 1 (by positivity : 0 < 1 / s) hL.le
          have hsimp : (Nat.factorial 1 : ℝ) / (1 / s) ^ (1 + 1) = s ^ 2 := by
            simp [Nat.factorial]
          simpa [hsimp] using h
        rw [hshift] at hmono
        exact hmono.trans ((mul_le_mul_of_nonneg_left hs2_bd hG_nn).trans_eq (mul_comm _ _))
      have hi_outer_l : IntegrableOn (fun y : Fin 2 → ℝ => ∫ t in (-L / 2)..(L / 2),
          Real.exp (-((boxPoint b3 2 t y) 2 + L / 2) / s) * (e (boxPoint b3 2 t y)) ^ 2)
          (boxCube 2 L) volume :=
        hslice_int hcont_l
      have hi_outer_r : IntegrableOn (fun y : Fin 2 → ℝ =>
          s ^ 2 * ∫ t in (-L / 2)..(L / 2), (gradVec e (boxPoint b3 2 t y) 2) ^ 2)
          (boxCube 2 L) volume :=
        (hslice_int hcont_g2).const_mul (s ^ 2)
      exact setIntegral_mono_on hi_outer_l hi_outer_r (measurableSet_boxCube 2 L) h1d
    have hg2_le_sum : ∫ x in boxSetND b3 L, (gradVec e x 2) ^ 2 ≤
        ∫ x in boxSetND b3 L, ∑ i : Fin 3, (gradVec e x i) ^ 2 :=
      setIntegral_mono_on (integrableOn_boxSetND_real_3D L hcont_g2)
        (integrableOn_boxSetND_real_3D L (continuous_finsetSum Finset.univ fun i _ =>
          (continuous_gradVec_coord_h1 he1 i).pow 2))
        (measurableSet_boxSetND b3 L) fun x _ =>
          Finset.single_le_sum (f := fun i => (gradVec e x i) ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ (2 : Fin 3))
    exact hle_g2.trans (mul_le_mul_of_nonneg_left hg2_le_sum (sq_nonneg s))
  -- Cauchy–Schwarz on `∫ F * e = ∫ (e^{(x₂+L/2)/(2s)} F) * (e^{-(x₂+L/2)/(2s)} e)`:
  let aF : R3 → ℝ := fun x => Real.exp ((x 2 + L / 2) / (2 * s)) * F x
  let be : R3 → ℝ := fun x => Real.exp (-(x 2 + L / 2) / (2 * s)) * e x
  have haF_c : Continuous aF :=
    (Real.continuous_exp.comp (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add
      continuous_const).div_const (2 * s))).mul hF
  have hbe_c : Continuous be :=
    (Real.continuous_exp.comp
      ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add
        continuous_const).neg).div_const (2 * s))).mul he1.continuous
  have hprod : ∀ x : R3, F x * e x = aF x * be x := fun x => by
    dsimp only [aF, be]
    calc F x * e x = (Real.exp ((x 2 + L / 2) / (2 * s)) *
            Real.exp (-(x 2 + L / 2) / (2 * s))) * (F x * e x) := by
          rw [← Real.exp_add, show (x 2 + L / 2) / (2 * s) + -(x 2 + L / 2) / (2 * s) = 0 by ring,
            Real.exp_zero, one_mul]
      _ = (Real.exp ((x 2 + L / 2) / (2 * s)) * F x) *
            (Real.exp (-(x 2 + L / 2) / (2 * s)) * e x) := by ring
  have hcs_lp : |∫ x in boxSetND b3 L, F x * e x| ≤
      Real.sqrt (∫ x in boxSetND b3 L, (aF x) ^ 2) *
        Real.sqrt (∫ x in boxSetND b3 L, (be x) ^ 2) := by
    have hinner : ∫ x in boxSetND b3 L, F x * e x =
        inner ℝ ((memLp_two_μBox3_of_continuous L haF_c).toLp aF)
          ((memLp_two_μBox3_of_continuous L hbe_c).toLp be) := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_two_μBox3_of_continuous L haF_c).coeFn_toLp,
        (memLp_two_μBox3_of_continuous L hbe_c).coeFn_toLp] with x ha hb
      rw [ha, hb, real_inner_eq_re_inner, RCLike.re_to_real]
      simpa [mul_comm] using hprod x
    have hnorm_sq : ∀ {g : R3 → ℝ} (hg : Continuous g),
        ‖(memLp_two_μBox3_of_continuous L hg).toLp g‖ =
          Real.sqrt (∫ x in boxSetND b3 L, (g x) ^ 2) := fun {g} hg => by
      have h1 : ‖(memLp_two_μBox3_of_continuous L hg).toLp g‖ ^ 2 =
          ∫ x in boxSetND b3 L, (g x) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_two_μBox3_of_continuous L hg).coeFn_toLp] with x hx
        rw [hx, real_inner_eq_re_inner, RCLike.re_to_real]; simp [sq]
      rw [← h1, Real.sqrt_sq (norm_nonneg _)]
    rw [hinner, ← hnorm_sq haF_c, ← hnorm_sq hbe_c]
    exact abs_real_inner_le_norm _ _
  have haF_sq : (∫ x in boxSetND b3 L, (aF x) ^ 2) =
      ∫ x in boxSetND b3 L, Real.exp ((x 2 + L / 2) / s) * (F x) ^ 2 :=
    setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
      dsimp only [aF]; rw [mul_pow, ← Real.exp_nat_mul]
      congr 2; ring
  have hbe_sq : (∫ x in boxSetND b3 L, (be x) ^ 2) =
      ∫ x in boxSetND b3 L, Real.exp (-(x 2 + L / 2) / s) * (e x) ^ 2 :=
    setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
      dsimp only [be]; rw [mul_pow, ← Real.exp_nat_mul]
      congr 2; ring
  rw [haF_sq, hbe_sq] at hcs_lp
  have hsqrt_hardy : Real.sqrt (∫ x in boxSetND b3 L, Real.exp (-(x 2 + L / 2) / s) * (e x) ^ 2) ≤
      s * Real.sqrt (∫ x in boxSetND b3 L, ∑ i : Fin 3, (gradVec e x i) ^ 2) := by
    calc _ ≤ Real.sqrt (s ^ 2 * ∫ x in boxSetND b3 L, ∑ i : Fin 3, (gradVec e x i) ^ 2) :=
          Real.sqrt_le_sqrt hhardy
      _ = Real.sqrt (s ^ 2) * Real.sqrt (∫ x in boxSetND b3 L, ∑ i : Fin 3, (gradVec e x i) ^ 2) :=
          Real.sqrt_mul (sq_nonneg s) _
      _ = s * Real.sqrt (∫ x in boxSetND b3 L, ∑ i : Fin 3, (gradVec e x i) ^ 2) := by
          rw [Real.sqrt_sq hs.le]
  calc |∫ x in boxSetND b3 L, F x * e x|
      ≤ Real.sqrt (∫ x in boxSetND b3 L, Real.exp ((x 2 + L / 2) / s) * (F x) ^ 2) *
          (s * Real.sqrt (∫ x in boxSetND b3 L, ∑ i : Fin 3, (gradVec e x i) ^ 2)) :=
        hcs_lp.trans (mul_le_mul_of_nonneg_left hsqrt_hardy (Real.sqrt_nonneg _))
    _ = C_F * Real.sqrt (∫ x in boxSetND b3 L, ∑ i : Fin 3, (gradVec e x i) ^ 2) := by
        dsimp only [C_F]; ring

/-- **Weighted `C¹`-Coefficient Weak `H¹` Elliptic A Priori Residual Bound (ZERO `C²` on `γ`!):**
For any `γ ∈ C¹` (`c_min ≤ γ ≤ C_max`), `w ∈ C²`, and `s > 0`, the weak Dirichlet lift residual
`r = weakAnisoDirichletLift (isoMat3 γ) (embH1 w) - embH1 w ∈ H¹₀(Q_L)` obeys
`‖∇r‖_{L²(Q_L)} ≤ (s / c_min) * (∫_{Q_L} exp((x₂ + L/2)/s) (γ Δw + ∇γ · ∇w)² dx)^{1/2}`. -/
theorem h1_c1_weighted_apriori_est {L c_min C_max s : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (hs : 0 < s) {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ)
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) {w : R3 → ℝ} (hw : ContDiff ℝ 2 w) :
    let W := embH1 L hL w (hw.of_le (by norm_num))
    let u := weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ.continuous)
      (isAnisoElliptic_isoMat3 hbnd) W
    let F : R3 → ℝ := fun x =>
      γ x * (∑ k : Fin 3, gradVec (fun y => gradVec w y k) x k) +
        ∑ k : Fin 3, gradVec γ x k * gradVec w x k
    Real.sqrt (h1GradNormSq L (u - W)) ≤
      (s / c_min) * Real.sqrt (∫ x in boxSetND b3 L, Real.exp ((x 2 + L / 2) / s) * (F x) ^ 2) := by
  intro W u F
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hgw_c1 : ∀ k : Fin 3, ContDiff ℝ 1 (fun y => gradVec w y k) := fun k =>
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).contDiff.comp
      ((contDiff_succ_iff_fderiv.mp hw).2.2)
  have hF_c : Continuous F :=
    (hγ.continuous.mul (continuous_finsetSum Finset.univ fun k _ =>
      continuous_gradVec_coord_h1 (hgw_c1 k) k)).add
    (continuous_finsetSum Finset.univ fun k _ =>
      (continuous_gradVec_coord_h1 hγ k).mul (continuous_gradVec_coord_h1 hw1 k))
  -- Weak IBP identity on `H¹₀(Q_L)`: `h1AnisoBilin (isoMat3 γ) W r = -⟪F, r⟫_{L²(Q_L)}`
  have hibp_H10 : ∀ r ∈ H10Box3 L hL,
      h1AnisoBilin L (isoMat3 γ) W r =
        -inner ℝ ((memLp_two_μBox3_of_continuous L hF_c).toLp F) (h1ValLp L r) := by
    have hcl : IsClosed { r : H1Box3 L |
        h1AnisoBilin L (isoMat3 γ) W r =
          -inner ℝ ((memLp_two_μBox3_of_continuous L hF_c).toLp F) (h1ValLp L r) } :=
      isClosed_eq
        (continuous_h1AnisoBilin_right hc_min (continuous_isoMat3 hγ.continuous)
          (isAnisoElliptic_isoMat3 hbnd) W)
        (continuous_inner.comp (continuous_const.prodMk (h1ValLp L).continuous)).neg
    refine H10Box3_closed_prop hL hcl (fun e he hb => ?_)
    have he1 : ContDiff ℝ 1 e := he.of_le (by norm_num)
    rw [h1AnisoBilin_embH1 hL (isoMat3 γ) hw1 he1, anisoWeakBilin_isoMat3_eq]
    have hinner_eq : inner ℝ ((memLp_two_μBox3_of_continuous L hF_c).toLp F)
        (h1ValLp L (embH1 L hL e he1)) = ∫ x in boxSetND b3 L, F x * e x := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      have hv := valProjCLM.coeFn_compLp (embH1 L hL e he1).1
      filter_upwards [(memLp_two_μBox3_of_continuous L hF_c).coeFn_toLp, hv,
        (memLp_two_μBox3_of_continuous L (continuous_jet4 he1)).coeFn_toLp] with x hFx hvx hjx
      change inner ℝ ((memLp_two_μBox3_of_continuous L hF_c).toLp F x)
        ((h1ValLp L (embH1 L hL e he1)) x) = F x * e x
      have hval : (h1ValLp L (embH1 L hL e he1)) x = e x := by
        have h1 : (h1ValLp L (embH1 L hL e he1)) x = valProjCLM ((embH1 L hL e he1).1 x) := hvx
        rw [h1]
        change ((((memLp_two_μBox3_of_continuous L (continuous_jet4 he1)).toLp (jet4 e)) x) :
          EuclideanSpace ℝ (Fin 4)) 0 = e x
        rw [hjx]; simp [jet4]
      rw [hFx, hval, real_inner_eq_re_inner, RCLike.re_to_real]; simp [mul_comm]
    rw [hinner_eq]
    have hsum_l : (∫ x in boxSetND b3 L, γ x * ∑ k : Fin 3, gradVec w x k * gradVec e x k) =
        ∑ k : Fin 3, ∫ x in boxSetND b3 L, (γ x * gradVec w x k) * gradVec e x k := by
      have hi : ∀ k : Fin 3, IntegrableOn (fun x => (γ x * gradVec w x k) * gradVec e x k)
          (boxSetND b3 L) volume := fun k =>
        integrableOn_boxSetND_real_3D L
          ((hγ.continuous.mul (continuous_gradVec_coord_h1 hw1 k)).mul
            (continuous_gradVec_coord_h1 he1 k))
      have hi01 : IntegrableOn (fun x => (γ x * gradVec w x 0) * gradVec e x 0 +
          (γ x * gradVec w x 1) * gradVec e x 1) (boxSetND b3 L) volume := (hi 0).add (hi 1)
      rw [Fin.sum_univ_three, ← integral_add (hi 0) (hi 1), ← integral_add hi01 (hi 2)]
      exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
        rw [Fin.sum_univ_three]; ring
    have hterm_ibp : ∀ k : Fin 3,
        (∫ x in boxSetND b3 L, (γ x * gradVec w x k) * gradVec e x k) =
        -∫ x in boxSetND b3 L,
          (γ x * gradVec (fun y => gradVec w y k) x k + gradVec γ x k * gradVec w x k) * e x :=
      fun k => by
        rw [box_ibp_C1_3D_real hL k (hγ.mul (hgw_c1 k)) he1 hb]
        congr 1
        exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
          rw [gradVec_mul_eq hγ (hgw_c1 k) x k]
    rw [hsum_l]
    simp_rw [hterm_ibp]
    have hi2 : ∀ k : Fin 3, IntegrableOn (fun x =>
        (γ x * gradVec (fun y => gradVec w y k) x k + gradVec γ x k * gradVec w x k) * e x)
        (boxSetND b3 L) volume := fun k =>
      integrableOn_boxSetND_real_3D L
        (((hγ.continuous.mul (continuous_gradVec_coord_h1 (hgw_c1 k) k)).add
          ((continuous_gradVec_coord_h1 hγ k).mul (continuous_gradVec_coord_h1 hw1 k))).mul
          he1.continuous)
    have hi2_01 : IntegrableOn (fun x =>
        (γ x * gradVec (fun y => gradVec w y 0) x 0 + gradVec γ x 0 * gradVec w x 0) * e x +
        (γ x * gradVec (fun y => gradVec w y 1) x 1 + gradVec γ x 1 * gradVec w x 1) * e x)
        (boxSetND b3 L) volume := (hi2 0).add (hi2 1)
    rw [Finset.sum_neg_distrib, Fin.sum_univ_three, ← integral_add (hi2 0) (hi2 1),
      ← integral_add hi2_01 (hi2 2)]
    congr 1
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    dsimp only [F]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]; ring
  -- Now apply ellipticity + `weakAnisoDirichletLift_harmonic` + `h10_weighted_exp_pairing_le`!
  set r : H1Box3 L := u - W
  have hr_mem : r ∈ H10Box3 L hL :=
    weakAnisoDirichletLift_sub_mem hL hc_min (continuous_isoMat3 hγ.continuous)
      (isAnisoElliptic_isoMat3 hbnd) W
  have hharm : h1AnisoBilin L (isoMat3 γ) u r = 0 :=
    weakAnisoDirichletLift_harmonic hL hc_min (continuous_isoMat3 hγ.continuous)
      (isAnisoElliptic_isoMat3 hbnd) W r hr_mem
  have hrr : h1AnisoBilin L (isoMat3 γ) r r = -h1AnisoBilin L (isoMat3 γ) W r := by
    have hsub := h1AnisoBilin_sub_left hc_min (continuous_isoMat3 hγ.continuous)
      (isAnisoElliptic_isoMat3 hbnd) u W r
    dsimp only [r]; rw [hsub, hharm, zero_sub]
  have hell : c_min * h1GradNormSq L r ≤ h1AnisoBilin L (isoMat3 γ) r r :=
    h1AnisoBilin_ge_elliptic hc_min (continuous_isoMat3 hγ.continuous)
      (isAnisoElliptic_isoMat3 hbnd) r
  have hpair := h10_weighted_exp_pairing_le hL hs hF_c hr_mem
  have hle : c_min * (Real.sqrt (h1GradNormSq L r)) ^ 2 ≤
      s * Real.sqrt (∫ x in boxSetND b3 L, Real.exp ((x 2 + L / 2) / s) * (F x) ^ 2) *
        Real.sqrt (h1GradNormSq L r) := by
    have hsq : (Real.sqrt (h1GradNormSq L r)) ^ 2 = h1GradNormSq L r :=
      Real.sq_sqrt (sq_nonneg _)
    rw [hsq]
    have h1 := hibp_H10 r hr_mem
    have h2 : -h1AnisoBilin L (isoMat3 γ) W r ≤
        |inner ℝ ((memLp_two_μBox3_of_continuous L hF_c).toLp F) (h1ValLp L r)| := by
      rw [h1, neg_neg]; exact le_abs_self _
    linarith
  by_cases h0 : Real.sqrt (h1GradNormSq L r) = 0
  · rw [h0]; positivity
  · have hpos : 0 < Real.sqrt (h1GradNormSq L r) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    have h1 : c_min * Real.sqrt (h1GradNormSq L r) ≤
        s * Real.sqrt (∫ x in boxSetND b3 L, Real.exp ((x 2 + L / 2) / s) * (F x) ^ 2) := by
      nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hc_min]; linarith

/-- **Weighted Cross-Term Cauchy–Schwarz Bound for `h1AnisoBilin L (isoMat3 d)`:**
Works for ANY continuous scalar field `d : R3 → ℝ` (not required to be positive or elliptic!). -/
private lemma h1AnisoBilin_isoMat3_cross_bound {L : ℝ} (hL : 0 < L)
    {d : R3 → ℝ} (hd : Continuous d) {w : R3 → ℝ} (hw : ContDiff ℝ 1 w) (r : H1Box3 L) :
    |h1AnisoBilin L (isoMat3 d) r (embH1 L hL w hw)| ≤
      Real.sqrt (h1GradNormSq L r) *
        Real.sqrt (∫ x in boxSetND b3 L, (d x) ^ 2 * ∑ k : Fin 3, (gradVec w x k) ^ 2) := by
  let V : R3 → EuclideanSpace ℝ (Fin 3) := fun x =>
    WithLp.toLp 2 fun k : Fin 3 => d x * gradVec w x k
  have hV_c : Continuous V :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k =>
      hd.mul (continuous_gradVec_coord_h1 hw k))
  have hinner : h1AnisoBilin L (isoMat3 d) r (embH1 L hL w hw) =
      inner ℝ (h1GradLp L r) ((memLp_two_μBox3_of_continuous L hV_c).toLp V) := by
    rw [MeasureTheory.L2.inner_def]
    unfold h1AnisoBilin
    refine integral_congr_ae ?_
    filter_upwards [gradProjCLM.coeFn_compLp r.1,
      (memLp_two_μBox3_of_continuous L (continuous_jet4 hw)).coeFn_toLp,
      (memLp_two_μBox3_of_continuous L hV_c).coeFn_toLp] with x hrx hjx hVx
    have hrx' : (h1GradLp L r) x = gradProjCLM (r.1 x) := hrx
    rw [hrx', hVx, EuclideanSpace.inner_eq_star_dotProduct]
    change dotProduct (fun i : Fin 3 => (r.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)
        ((isoMat3 d x).mulVec (fun j : Fin 3 =>
          ((memLp_two_μBox3_of_continuous L (continuous_jet4 hw)).toLp (jet4 w) x) j.succ)) =
        dotProduct (V x) (star (gradProjCLM (r.1 x)))
    rw [hjx, dotProduct_comm (V x)]
    simp only [isoMat3, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply,
      smul_eq_mul, star_trivial, jet4, V, WithLp.ofLp_toLp]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (r.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * (d x * gradVec w x i) =
      (r.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * (d x * gradVec w x i)
    rfl
  have hnorm_V : ‖(memLp_two_μBox3_of_continuous L hV_c).toLp V‖ =
      Real.sqrt (∫ x in boxSetND b3 L, (d x) ^ 2 * ∑ k : Fin 3, (gradVec w x k) ^ 2) := by
    have hsq : ‖(memLp_two_μBox3_of_continuous L hV_c).toLp V‖ ^ 2 =
        ∫ x in boxSetND b3 L, (d x) ^ 2 * ∑ k : Fin 3, (gradVec w x k) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_two_μBox3_of_continuous L hV_c).coeFn_toLp] with x hx
      rw [hx, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, V, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hnorm_r : ‖h1GradLp L r‖ = Real.sqrt (h1GradNormSq L r) := by
    unfold h1GradNormSq; rw [Real.sqrt_sq (norm_nonneg _)]
  rw [hinner, ← hnorm_r, ← hnorm_V]
  exact abs_real_inner_le_norm _ _

/-! ### `C²` Polynomial Bump `polyBump1D` & Normal Derivative Determination -/

/-- `C²` compactly supported 1D polynomial bump `(1 - u²)³` on `[-1, 1]`, zero outside. -/
def polyBump1D (u : ℝ) : ℝ := (1 - min (u ^ 2) 1) ^ 3

/-- First derivative of `polyBump1D`. -/
def polyBump1D' (u : ℝ) : ℝ := -6 * u * (1 - min (u ^ 2) 1) ^ 2

/-- Second derivative of `polyBump1D`. -/
def polyBump1D'' (u : ℝ) : ℝ :=
  -6 * (1 - min (u ^ 2) 1) ^ 2 + 24 * u ^ 2 * (1 - min (u ^ 2) 1)

lemma polyBump1D_mem_Icc (u : ℝ) : 0 ≤ polyBump1D u ∧ polyBump1D u ≤ 1 := by
  unfold polyBump1D
  have h0 : 0 ≤ 1 - min (u ^ 2) 1 := sub_nonneg.mpr (min_le_right _ _)
  have h1 : 1 - min (u ^ 2) 1 ≤ 1 := by
    have : 0 ≤ min (u ^ 2) 1 := le_min (sq_nonneg u) zero_le_one
    linarith
  exact ⟨pow_nonneg h0 3, by nlinarith [pow_nonneg h0 2]⟩

lemma polyBump1D_eq_zero {u : ℝ} (hu : 1 ≤ |u|) : polyBump1D u = 0 := by
  have hsq : 1 ≤ u ^ 2 := by rw [← sq_abs]; nlinarith
  simp [polyBump1D, min_eq_right hsq]

lemma polyBump1D'_eq_zero {u : ℝ} (hu : 1 ≤ |u|) : polyBump1D' u = 0 := by
  have hsq : 1 ≤ u ^ 2 := by rw [← sq_abs]; nlinarith
  simp [polyBump1D', min_eq_right hsq]

lemma polyBump1D''_eq_zero {u : ℝ} (hu : 1 ≤ |u|) : polyBump1D'' u = 0 := by
  have hsq : 1 ≤ u ^ 2 := by rw [← sq_abs]; nlinarith
  simp [polyBump1D'', min_eq_right hsq]

lemma polyBump1D_ge_on_half {u : ℝ} (hu : |u| ≤ 1 / 2) : (3 / 4 : ℝ) ^ 3 ≤ polyBump1D u := by
  have hsq : u ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
  have hmin : min (u ^ 2) 1 = u ^ 2 := min_eq_left (by linarith)
  unfold polyBump1D; rw [hmin]
  exact pow_le_pow_left₀ (by norm_num) (by linarith) 3

lemma abs_polyBump1D'_le_mul_abs (u : ℝ) : |polyBump1D' u| ≤ 6 * |u| := by
  unfold polyBump1D'
  have h0 : 0 ≤ 1 - min (u ^ 2) 1 := sub_nonneg.mpr (min_le_right _ _)
  have h1 : 1 - min (u ^ 2) 1 ≤ 1 := by linarith [le_min (sq_nonneg u) zero_le_one]
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6),
    abs_of_nonneg (pow_nonneg h0 2)]
  nlinarith [abs_nonneg u, pow_le_one₀ h0 h1 (n := 2)]

lemma abs_polyBump1D'_le (u : ℝ) : |polyBump1D' u| ≤ 6 := by
  rcases le_or_gt 1 |u| with hu | hu
  · rw [polyBump1D'_eq_zero hu, abs_zero]; norm_num
  · exact (abs_polyBump1D'_le_mul_abs u).trans (by linarith)

lemma abs_polyBump1D''_le (u : ℝ) : |polyBump1D'' u| ≤ 30 := by
  rcases le_or_gt 1 |u| with hu | hu
  · rw [polyBump1D''_eq_zero hu, abs_zero]; norm_num
  · have hsq : u ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
    have h0 : 0 ≤ 1 - min (u ^ 2) 1 := sub_nonneg.mpr (min_le_right _ _)
    have h1 : 1 - min (u ^ 2) 1 ≤ 1 := by linarith [le_min (sq_nonneg u) zero_le_one]
    unfold polyBump1D''
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_of_nonneg (pow_nonneg h0 2), abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 24), abs_of_nonneg (sq_nonneg u), abs_of_nonneg h0]
    nlinarith [pow_le_one₀ h0 h1 (n := 2)]

private lemma hasDerivAt_symm_bump {f f' p p' : ℝ → ℝ}
    (hmid : ∀ u, |u| ≤ 1 → f u = p u) (hout : ∀ u, 1 ≤ |u| → f u = 0)
    (hfp : ∀ u, HasDerivAt p (p' u) u) (hp'm : p' (-1) = 0) (hp'p : p' 1 = 0)
    (hf'm : ∀ u, |u| ≤ 1 → f' u = p' u) (hf'o : ∀ u, 1 ≤ |u| → f' u = 0) (u : ℝ) :
    HasDerivAt f (f' u) u := by
  rcases lt_trichotomy u (-1) with hm | rfl | hm
  · rw [hf'o u (by rw [abs_of_neg (by linarith)]; linarith)]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hm] with s hs
    have hs' : s < -1 := Set.mem_Iio.mp hs
    exact hout s (by rw [abs_of_neg (by linarith)]; linarith)
  · rw [hf'o (-1) (by norm_num)]
    have hL : HasDerivWithinAt f 0 (Set.Iic (-1)) (-1) := by
      refine (hasDerivAt_const (-1 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr ?_ (hout (-1) (by norm_num))
      intro s hs
      have hs' : s ≤ -1 := Set.mem_Iic.mp hs
      exact hout s (by rw [abs_of_neg (by linarith)]; linarith)
    have hR : HasDerivWithinAt f 0 (Set.Ici (-1)) (-1) := by
      have hp0 : HasDerivWithinAt p 0 (Set.Ici (-1)) (-1) := by
        simpa [hp'm] using (hfp (-1)).hasDerivWithinAt (s := Set.Ici (-1))
      refine hp0.congr_of_eventuallyEq ?_ (hmid (-1) (by norm_num))
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1)),
        self_mem_nhdsWithin] with s hs1 hs0
      exact hmid s (abs_le.mpr ⟨hs0, le_of_lt hs1⟩)
    have hU : HasDerivWithinAt f 0 (Set.Iic (-1) ∪ Set.Ici (-1)) (-1) := hL.union hR
    rw [Set.Iic_union_Ici] at hU
    exact hU.hasDerivAt Filter.univ_mem
  · rcases lt_trichotomy u 1 with hp | rfl | hp
    · rw [hf'm u (abs_le.mpr ⟨hm.le, hp.le⟩)]
      refine (hfp u).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hm hp] with s hs
      exact hmid s (abs_le.mpr ⟨hs.1.le, hs.2.le⟩)
    · rw [hf'o 1 (by norm_num)]
      have hL : HasDerivWithinAt f 0 (Set.Iic 1) 1 := by
        have hp1 : HasDerivWithinAt p 0 (Set.Iic 1) 1 := by
          simpa [hp'p] using (hfp 1).hasDerivWithinAt (s := Set.Iic 1)
        refine hp1.congr_of_eventuallyEq ?_ (hmid 1 (by norm_num))
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1)),
          self_mem_nhdsWithin] with s hs0 hs1
        exact hmid s (abs_le.mpr ⟨le_of_lt hs0, hs1⟩)
      have hR : HasDerivWithinAt f 0 (Set.Ici 1) 1 := by
        refine (hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr ?_ (hout 1 (by norm_num))
        intro s hs
        have hs' : 1 ≤ s := Set.mem_Ici.mp hs
        exact hout s (by rw [abs_of_pos (by linarith)]; exact hs')
      have hU : HasDerivWithinAt f 0 (Set.Iic 1 ∪ Set.Ici 1) 1 := hL.union hR
      rw [Set.Iic_union_Ici] at hU
      exact hU.hasDerivAt Filter.univ_mem
    · rw [hf'o u (by rw [abs_of_pos (by linarith)]; linarith)]
      refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hp] with s hs
      have hs' : 1 < s := Set.mem_Ioi.mp hs
      exact hout s (by rw [abs_of_pos (by linarith)]; linarith)

lemma hasDerivAt_polyBump1D (u : ℝ) : HasDerivAt polyBump1D (polyBump1D' u) u := by
  refine hasDerivAt_symm_bump
    (p := fun t => (1 - t ^ 2) ^ 3) (p' := fun t => -6 * t * (1 - t ^ 2) ^ 2)
    (fun s hs => by
      have hsq : s ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
      simp [polyBump1D, min_eq_left hsq])
    (fun s hs => polyBump1D_eq_zero hs)
    (fun t => by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t := by
        simpa [mul_comm] using (hasDerivAt_pow 2 t).const_sub (1 : ℝ)
      exact (h1.pow 3).congr_deriv (by ring))
    (by ring) (by ring)
    (fun s hs => by
      have hsq : s ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
      simp [polyBump1D', min_eq_left hsq])
    (fun s hs => polyBump1D'_eq_zero hs) u

lemma hasDerivAt_polyBump1D' (u : ℝ) : HasDerivAt polyBump1D' (polyBump1D'' u) u := by
  refine hasDerivAt_symm_bump
    (p := fun t => -6 * t * (1 - t ^ 2) ^ 2)
    (p' := fun t => -6 * (1 - t ^ 2) ^ 2 + 24 * t ^ 2 * (1 - t ^ 2))
    (fun s hs => by
      have hsq : s ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
      simp [polyBump1D', min_eq_left hsq])
    (fun s hs => polyBump1D'_eq_zero hs)
    (fun t => by
      have h1 : HasDerivAt (fun x : ℝ => -6 * x) (-6) t := by
        simpa using (hasDerivAt_id t).const_mul (-6 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ => (1 - x ^ 2) ^ 2) (-4 * t * (1 - t ^ 2)) t := by
        have hb : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t := by
          simpa [mul_comm] using (hasDerivAt_pow 2 t).const_sub (1 : ℝ)
        exact (hb.pow 2).congr_deriv (by ring)
      exact (h1.fun_mul h2).congr_deriv (by ring))
    (by ring) (by ring)
    (fun s hs => by
      have hsq : s ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
      simp [polyBump1D'', min_eq_left hsq])
    (fun s hs => polyBump1D''_eq_zero hs) u

lemma contDiff_polyBump1D : ContDiff ℝ 2 polyBump1D := by
  have hd1 : deriv polyBump1D = polyBump1D' := funext fun u => (hasDerivAt_polyBump1D u).deriv
  have hd2 : deriv polyBump1D' = polyBump1D'' := funext fun u => (hasDerivAt_polyBump1D' u).deriv
  have hc2 : Continuous polyBump1D'' := by
    unfold polyBump1D''
    have hm : Continuous (fun u : ℝ => 1 - min (u ^ 2) 1) :=
      continuous_const.sub ((continuous_pow 2).min continuous_const)
    exact (continuous_const.mul (hm.pow 2)).add
      ((continuous_const.mul (continuous_pow 2)).mul hm)
  have h1 : ContDiff ℝ 1 polyBump1D' := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ∞) + 1) by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun u => (hasDerivAt_polyBump1D' u).differentiableAt, by simp, ?_⟩
    rw [hd2]; exact contDiff_zero.mpr hc2
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) + 1) by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun u => (hasDerivAt_polyBump1D u).differentiableAt, by simp, ?_⟩
  rw [hd1]; exact h1

/-- Cosine component of the localized harmonic exponential boundary probe on `{x₂ = -L/2}`
at tangential width `a = s^{1/3}` and oscillation/decay scale `s > 0`. -/
noncomputable def normProbeCos (L : ℝ) (x₀ : R2) (s : ℝ) (x : R3) : ℝ :=
  let a := s ^ (1 / 3 : ℝ)
  a⁻¹ * Real.sqrt s *
    polyBump1D ((x 0 - x₀ 0) / a) *
    polyBump1D ((x 1 - x₀ 1) / a) *
    polyBump1D ((x 2 + L / 2) / (L / 2)) *
    Real.exp (-(x 2 + L / 2) / s) *
    Real.cos (x 0 / s)

/-- Sine component of the localized harmonic exponential boundary probe on `{x₂ = -L/2}`. -/
noncomputable def normProbeSin (L : ℝ) (x₀ : R2) (s : ℝ) (x : R3) : ℝ :=
  let a := s ^ (1 / 3 : ℝ)
  a⁻¹ * Real.sqrt s *
    polyBump1D ((x 0 - x₀ 0) / a) *
    polyBump1D ((x 1 - x₀ 1) / a) *
    polyBump1D ((x 2 + L / 2) / (L / 2)) *
    Real.exp (-(x 2 + L / 2) / s) *
    Real.sin (x 0 / s)

private lemma contDiff_normProbeCos (L : ℝ) (x₀ : R2) (s : ℝ) :
    ContDiff ℝ 2 (normProbeCos L x₀ s) := by
  unfold normProbeCos
  have hp0 : ContDiff ℝ 2 (fun x : R3 => polyBump1D ((x 0 - x₀ 0) / s ^ (1 / 3 : ℝ))) :=
    contDiff_polyBump1D.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.sub
      contDiff_const).div_const _)
  have hp1 : ContDiff ℝ 2 (fun x : R3 => polyBump1D ((x 1 - x₀ 1) / s ^ (1 / 3 : ℝ))) :=
    contDiff_polyBump1D.comp (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.sub
      contDiff_const).div_const _)
  have hp2 : ContDiff ℝ 2 (fun x : R3 => polyBump1D ((x 2 + L / 2) / (L / 2))) :=
    contDiff_polyBump1D.comp (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.add
      contDiff_const).div_const _)
  have hex : ContDiff ℝ 2 (fun x : R3 => Real.exp (-(x 2 + L / 2) / s)) :=
    Real.contDiff_exp.comp
      ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.add contDiff_const).neg).div_const s)
  have hco : ContDiff ℝ 2 (fun x : R3 => Real.cos (x 0 / s)) :=
    Real.contDiff_cos.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.div_const s)
  exact (((((contDiff_const.mul hp0).mul hp1).mul hp2).mul hex).mul hco)

private lemma contDiff_normProbeSin (L : ℝ) (x₀ : R2) (s : ℝ) :
    ContDiff ℝ 2 (normProbeSin L x₀ s) := by
  unfold normProbeSin
  have hp0 : ContDiff ℝ 2 (fun x : R3 => polyBump1D ((x 0 - x₀ 0) / s ^ (1 / 3 : ℝ))) :=
    contDiff_polyBump1D.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.sub
      contDiff_const).div_const _)
  have hp1 : ContDiff ℝ 2 (fun x : R3 => polyBump1D ((x 1 - x₀ 1) / s ^ (1 / 3 : ℝ))) :=
    contDiff_polyBump1D.comp (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.sub
      contDiff_const).div_const _)
  have hp2 : ContDiff ℝ 2 (fun x : R3 => polyBump1D ((x 2 + L / 2) / (L / 2))) :=
    contDiff_polyBump1D.comp (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.add
      contDiff_const).div_const _)
  have hex : ContDiff ℝ 2 (fun x : R3 => Real.exp (-(x 2 + L / 2) / s)) :=
    Real.contDiff_exp.comp
      ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.add contDiff_const).neg).div_const s)
  have hsi : ContDiff ℝ 2 (fun x : R3 => Real.sin (x 0 / s)) :=
    Real.contDiff_sin.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.div_const s)
  exact (((((contDiff_const.mul hp0).mul hp1).mul hp2).mul hex).mul hsi)

private lemma gradVec_eq_deriv_coord {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) (x : R3) (k : Fin 3)
    {d : ℝ} (hd : HasDerivAt (fun t : ℝ => f (x + t • EuclideanSpace.single k 1)) d 0) :
    gradVec f x k = d := by
  have hl : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single k (1 : ℝ))
      (EuclideanSpace.single k (1 : ℝ)) 0 := by
    have hsm : HasDerivAt (fun t : ℝ => t • EuclideanSpace.single k (1 : ℝ))
        (EuclideanSpace.single k (1 : ℝ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))
    simpa using hsm.const_add x
  have h1 : HasDerivAt (fun t : ℝ => f (x + t • EuclideanSpace.single k 1))
      (gradVec f x k) 0 := by
    have hfd : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single k 1) := by
      rw [zero_smul, add_zero]; exact (hf.differentiable one_ne_zero x).hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hl
  exact h1.unique hd

/-- Explicit first and second partial derivatives of a separable product
`f(x) = C * f₀(x₀) * f₁(x₁) * f₂(x₂)`. -/
private lemma gradVec_sep3 {C : ℝ} {f0 f1 f2 f0' f1' f2' : ℝ → ℝ}
    (hf0 : ContDiff ℝ 1 f0) (hf1 : ContDiff ℝ 1 f1) (hf2 : ContDiff ℝ 1 f2)
    (hd0 : ∀ u, HasDerivAt f0 (f0' u) u) (hd1 : ∀ u, HasDerivAt f1 (f1' u) u)
    (hd2 : ∀ u, HasDerivAt f2 (f2' u) u) (x : R3) :
    let g : R3 → ℝ := fun y => C * f0 (y 0) * f1 (y 1) * f2 (y 2)
    gradVec g x 0 = C * f0' (x 0) * f1 (x 1) * f2 (x 2) ∧
    gradVec g x 1 = C * f0 (x 0) * f1' (x 1) * f2 (x 2) ∧
    gradVec g x 2 = C * f0 (x 0) * f1 (x 1) * f2' (x 2) := by
  intro g
  have hg : ContDiff ℝ 1 g :=
    ((contDiff_const.mul (hf0.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)).mul
      (hf1.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).mul
      (hf2.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)
  refine ⟨?_, ?_, ?_⟩
  · refine gradVec_eq_deriv_coord hg x 0 ?_
    have hfun : (fun t : ℝ => g (x + t • EuclideanSpace.single 0 1)) =
        fun t => C * f0 (x 0 + t) * f1 (x 1) * f2 (x 2) := funext fun t => by
      simp [g]
    rw [hfun]
    have hcomp : HasDerivAt (fun t : ℝ => f0 (x 0 + t)) (f0' (x 0)) 0 := by
      have h := (hd0 (x 0 + 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (x 0))
      simpa [Function.comp_def] using h
    exact (((hcomp.const_mul C).mul_const (f1 (x 1))).mul_const (f2 (x 2)))
  · refine gradVec_eq_deriv_coord hg x 1 ?_
    have hfun : (fun t : ℝ => g (x + t • EuclideanSpace.single 1 1)) =
        fun t => C * f0 (x 0) * f1 (x 1 + t) * f2 (x 2) := funext fun t => by
      simp [g]
    rw [hfun]
    have hcomp : HasDerivAt (fun t : ℝ => f1 (x 1 + t)) (f1' (x 1)) 0 := by
      have h := (hd1 (x 1 + 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (x 1))
      simpa [Function.comp_def] using h
    exact ((hcomp.const_mul (C * f0 (x 0))).mul_const (f2 (x 2))).congr_deriv (by ring)
  · refine gradVec_eq_deriv_coord hg x 2 ?_
    have hfun : (fun t : ℝ => g (x + t • EuclideanSpace.single 2 1)) =
        fun t => C * f0 (x 0) * f1 (x 1) * f2 (x 2 + t) := funext fun t => by
      simp [g]
    rw [hfun]
    have hcomp : HasDerivAt (fun t : ℝ => f2 (x 2 + t)) (f2' (x 2)) 0 := by
      have h := (hd2 (x 2 + 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (x 2))
      simpa [Function.comp_def] using h
    exact (hcomp.const_mul (C * f0 (x 0) * f1 (x 1))).congr_deriv (by ring)

/-- **Fubini Factorization of a Separable Integral on `boxSetND b3 L`:** -/
private lemma integral_boxSetND_sep3 {L : ℝ} (hL : 0 < L) (f0 f1 f2 : ℝ → ℝ) :
    (∫ x in boxSetND b3 L, f0 (x 0) * f1 (x 1) * f2 (x 2)) =
      (∫ u in (-L / 2)..(L / 2), f0 u) *
      (∫ v in (-L / 2)..(L / 2), f1 v) *
      (∫ w in (-L / 2)..(L / 2), f2 w) := by
  let e := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hpre : boxSetND b3 L = e '' boxCube 3 L := by
    ext x; constructor
    · intro hx; refine ⟨fun j => x j, fun j _ => ?_, rfl⟩
      have hxj := hx j
      simpa [b3, boxSetND, boxCube, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_left] using hxj
    · rintro ⟨y, hy, rfl⟩ j
      have hyj := hy j (Set.mem_univ j)
      simpa [b3, boxSetND, boxCube, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_left, e] using hyj
  have hmp : MeasurePreserving e.symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hchg := hmp.setIntegral_preimage_emb e.symm.measurableEmbedding
    (fun y : Fin 3 → ℝ => f0 (y 0) * f1 (y 1) * f2 (y 2)) (boxCube 3 L)
  rw [← e.image_eq_preimage_symm, ← hpre] at hchg
  have hLHS : (∫ x in boxSetND b3 L, f0 (x 0) * f1 (x 1) * f2 (x 2)) =
      ∫ y in boxCube 3 L, f0 (y 0) * f1 (y 1) * f2 (y 2) := hchg
  rw [hLHS]
  let g : Fin 3 → ℝ → ℝ := ![f0, f1, f2]
  have hprod : (fun y : Fin 3 → ℝ => f0 (y 0) * f1 (y 1) * f2 (y 2)) =
      fun y => ∏ j : Fin 3, g j (y j) := funext fun y => by
    simp [g, Fin.prod_univ_three]
  rw [hprod]
  have hres : (volume : Measure (Fin 3 → ℝ)).restrict (boxCube 3 L) =
      Measure.pi (fun _ : Fin 3 => volume.restrict (Set.Ioc (-L / 2) (L / 2))) := by
    change (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)).restrict
      (Set.univ.pi fun _ : Fin 3 => Set.Ioc (-L / 2) (L / 2)) = _
    exact MeasureTheory.Measure.restrict_pi_pi
      (μ := fun _ : Fin 3 => (volume : Measure ℝ))
      (fun _ : Fin 3 => Set.Ioc (-L / 2) (L / 2))
  rw [hres, MeasureTheory.integral_fintype_prod_eq_prod (f := g)
    (μ := fun _ : Fin 3 => volume.restrict (Set.Ioc (-L / 2) (L / 2))),
    Fin.prod_univ_three]
  simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons,
    ← intervalIntegral.integral_of_le (by linarith : -L / 2 ≤ L / 2)]

/-- Helper: integral over `boxSetND b3 L` supported in the tangential strip
`|x₀ - x₀ 0| ≤ a`, `|x₁ - x₀ 1| ≤ a` is bounded by `4 a² * ∫_0^L g(t) dt`. -/
private lemma normProbe_int_box_strip {L a : ℝ} (hL : 0 < L) (ha : 0 < a) {x₀ : R2}
    (ha_x0 : |x₀ 0| + a < L / 2) (ha_x1 : |x₀ 1| + a < L / 2)
    {F : R3 → ℝ} {g : ℝ → ℝ} (hFc : Continuous F) (hgc : Continuous g)
    (hFbd : ∀ x ∈ boxSetND b3 L, |x 0 - x₀ 0| ≤ a → |x 1 - x₀ 1| ≤ a → F x ≤ g (x 2 + L / 2))
    (hF0 : ∀ x ∈ boxSetND b3 L, (a ≤ |x 0 - x₀ 0| ∨ a ≤ |x 1 - x₀ 1|) → F x = 0)
    (hgnn : ∀ t ∈ Set.Icc (0 : ℝ) L, 0 ≤ g t) :
    ∫ x in boxSetND b3 L, F x ≤ 4 * a ^ 2 * ∫ t in (0 : ℝ)..L, g t := by
  let ind0 : ℝ → ℝ := (Set.Icc (x₀ 0 - a) (x₀ 0 + a)).indicator (fun _ => (1 : ℝ))
  let ind1 : ℝ → ℝ := (Set.Icc (x₀ 1 - a) (x₀ 1 + a)).indicator (fun _ => (1 : ℝ))
  have hpt_ind : ∀ x ∈ boxSetND b3 L,
      F x ≤ ind0 (x 0) * ind1 (x 1) * g (x 2 + L / 2) := fun x hx => by
    by_cases h0 : |x 0 - x₀ 0| ≤ a
    · by_cases h1 : |x 1 - x₀ 1| ≤ a
      · have hm0 : x 0 ∈ Set.Icc (x₀ 0 - a) (x₀ 0 + a) := by
          obtain ⟨hl, hr⟩ := abs_le.mp h0; exact ⟨by linarith, by linarith⟩
        have hm1 : x 1 ∈ Set.Icc (x₀ 1 - a) (x₀ 1 + a) := by
          obtain ⟨hl, hr⟩ := abs_le.mp h1; exact ⟨by linarith, by linarith⟩
        dsimp only [ind0, ind1]
        rw [Set.indicator_of_mem hm0, Set.indicator_of_mem hm1, one_mul, one_mul]
        exact hFbd x hx h0 h1
      · push Not at h1
        rw [hF0 x hx (Or.inr h1.le)]
        have hnn0 : 0 ≤ ind0 (x 0) := Set.indicator_nonneg (fun _ _ => zero_le_one) _
        have hnn1 : 0 ≤ ind1 (x 1) := Set.indicator_nonneg (fun _ _ => zero_le_one) _
        have ht : x 2 + L / 2 ∈ Set.Icc (0 : ℝ) L := by
          have h2 := mem_boxSetND_b3_iff.mp hx 2; exact ⟨by linarith, by linarith⟩
        exact mul_nonneg (mul_nonneg hnn0 hnn1) (hgnn _ ht)
    · push Not at h0
      rw [hF0 x hx (Or.inl h0.le)]
      have hnn0 : 0 ≤ ind0 (x 0) := Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have hnn1 : 0 ≤ ind1 (x 1) := Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have ht : x 2 + L / 2 ∈ Set.Icc (0 : ℝ) L := by
        have h2 := mem_boxSetND_b3_iff.mp hx 2; exact ⟨by linarith, by linarith⟩
      exact mul_nonneg (mul_nonneg hnn0 hnn1) (hgnn _ ht)
  set subBox : Set R3 := { x : R3 | x 0 ∈ Set.Icc (x₀ 0 - a) (x₀ 0 + a) ∧
    x 1 ∈ Set.Icc (x₀ 1 - a) (x₀ 1 + a) ∧ x 2 ∈ Set.Ioc (-L / 2) (L / 2) }
  have hsub_meas : MeasurableSet subBox :=
    (isClosed_Icc.measurableSet.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.measurable).inter
    ((isClosed_Icc.measurableSet.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.measurable).inter
    (measurableSet_Ioc.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable))
  have hsub_in : subBox ⊆ boxSetND b3 L := fun x ⟨h0, h1, h2⟩ => by
    rw [mem_boxSetND_b3_iff]; intro j; fin_cases j
    · change -L / 2 < x 0 ∧ x 0 ≤ L / 2
      exact ⟨by linarith [h0.1, neg_abs_le (x₀ 0), ha_x0],
        by linarith [h0.2, le_abs_self (x₀ 0), ha_x0]⟩
    · change -L / 2 < x 1 ∧ x 1 ≤ L / 2
      exact ⟨by linarith [h1.1, neg_abs_le (x₀ 1), ha_x1],
        by linarith [h1.2, le_abs_self (x₀ 1), ha_x1]⟩
    · exact h2
  have hind_eq : ∀ x ∈ boxSetND b3 L,
      ind0 (x 0) * ind1 (x 1) * g (x 2 + L / 2) =
        subBox.indicator (fun y => g (y 2 + L / 2)) x := fun x hx => by
    by_cases hm : x ∈ subBox
    · rw [Set.indicator_of_mem hm]
      dsimp only [ind0, ind1]
      rw [Set.indicator_of_mem hm.1, Set.indicator_of_mem hm.2.1, one_mul, one_mul]
    · rw [Set.indicator_of_notMem hm]
      have h2 : x 2 ∈ Set.Ioc (-L / 2) (L / 2) := mem_boxSetND_b3_iff.mp hx 2
      by_cases h0 : x 0 ∈ Set.Icc (x₀ 0 - a) (x₀ 0 + a)
      · have h1 : x 1 ∉ Set.Icc (x₀ 1 - a) (x₀ 1 + a) := fun h => hm ⟨h0, h, h2⟩
        dsimp only [ind1]
        rw [Set.indicator_of_notMem h1, mul_zero, zero_mul]
      · dsimp only [ind0]
        rw [Set.indicator_of_notMem h0, zero_mul, zero_mul]
  have hgc3 : Continuous (fun y : R3 => g (y 2 + L / 2)) :=
    hgc.comp ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const)
  have hi_ind : IntegrableOn (subBox.indicator (fun y => g (y 2 + L / 2)))
      (boxSetND b3 L) volume :=
    (integrableOn_boxSetND_real_3D L hgc3).indicator hsub_meas
  have hmono := setIntegral_mono_on (integrableOn_boxSetND_real_3D L hFc) hi_ind
    (measurableSet_boxSetND b3 L) (fun x hx => by rw [← hind_eq x hx]; exact hpt_ind x hx)
  rw [setIntegral_indicator hsub_meas, Set.inter_eq_right.mpr hsub_in] at hmono
  have heval : ∫ x in subBox, g (x 2 + L / 2) = 4 * a ^ 2 * ∫ t in (0 : ℝ)..L, g t := by
    let e := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
    let S_arr : Fin 3 → Set ℝ := ![Set.Icc (x₀ 0 - a) (x₀ 0 + a),
      Set.Icc (x₀ 1 - a) (x₀ 1 + a), Set.Ioc (-L / 2) (L / 2)]
    let S : Set (Fin 3 → ℝ) := Set.univ.pi S_arr
    have hpre : subBox = e '' S := by
      ext x; constructor
      · intro ⟨h0, h1, h2⟩
        refine ⟨fun k => x k, fun k _ => ?_, rfl⟩
        fin_cases k
        · exact h0
        · exact h1
        · exact h2
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hy 0 trivial, hy 1 trivial, hy 2 trivial⟩
    have hmp : MeasurePreserving e.symm volume volume :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
    have hchg := hmp.setIntegral_preimage_emb e.symm.measurableEmbedding
      (fun y : Fin 3 → ℝ => g (y 2 + L / 2)) S
    rw [← e.image_eq_preimage_symm, ← hpre] at hchg
    have hLHS : (∫ x in subBox, g (x 2 + L / 2)) = ∫ y in S, g (y 2 + L / 2) := hchg
    rw [hLHS]
    have hres : (volume : Measure (Fin 3 → ℝ)).restrict S =
        Measure.pi (fun k : Fin 3 => (volume : Measure ℝ).restrict (S_arr k)) := by
      change (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)).restrict (Set.univ.pi S_arr) = _
      exact MeasureTheory.Measure.restrict_pi_pi
        (μ := fun _ : Fin 3 => (volume : Measure ℝ)) S_arr
    rw [hres]
    have hprod := MeasureTheory.integral_fintype_prod_eq_prod
      (f := ![fun _ : ℝ => (1 : ℝ), fun _ : ℝ => (1 : ℝ), fun w : ℝ => g (w + L / 2)])
      (μ := fun k : Fin 3 => (volume : Measure ℝ).restrict (S_arr k))
    have hfun_eq : (fun y : Fin 3 → ℝ => g (y 2 + L / 2)) =
        fun y => ∏ k : Fin 3,
          (![fun _ : ℝ => (1 : ℝ), fun _ : ℝ => (1 : ℝ), fun w : ℝ => g (w + L / 2)] :
            Fin 3 → ℝ → ℝ) k (y k) := funext fun y => by
      simp [Fin.prod_univ_three]
    rw [hfun_eq, hprod, Fin.prod_univ_three]
    simp only [S_arr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ x₀ 0 + a - (x₀ 0 - a)),
      ENNReal.toReal_ofReal (by linarith : 0 ≤ x₀ 1 + a - (x₀ 1 - a)),
      ← intervalIntegral.integral_of_le (by linarith : -L / 2 ≤ L / 2)]
    have hsh : (∫ w in (-L / 2)..(L / 2), g (w + L / 2)) = ∫ t in (0 : ℝ)..L, g t := by
      have h := intervalIntegral.integral_comp_add_right g (L / 2) (a := -L / 2) (b := L / 2)
      rwa [show -L / 2 + L / 2 = 0 by ring, show L / 2 + L / 2 = L by ring] at h
    rw [hsh]; ring
  exact hmono.trans_eq heval

/-- Exact first-derivative formulas, phase-free gradient-sum identity, pointwise upper bound,
and tangential support vanishing for the localized harmonic exponential probes
`(normProbeCos, normProbeSin)`. -/
private lemma normProbe_grad_sum_and_bound {L s : ℝ} (hL : 0 < L) (hs : 0 < s) (hs1 : s ≤ 1)
    (x₀ : R2) :
    let a := s ^ (1 / 3 : ℝ)
    let r₀ := L / 2
    let φ0 : ℝ → ℝ := fun u => polyBump1D ((u - x₀ 0) / a)
    let φ1 : ℝ → ℝ := fun u => polyBump1D ((u - x₀ 1) / a)
    let η : ℝ → ℝ := fun u => polyBump1D ((u + L / 2) / r₀)
    let φ0' : ℝ → ℝ := fun u => a⁻¹ * polyBump1D' ((u - x₀ 0) / a)
    let φ1' : ℝ → ℝ := fun u => a⁻¹ * polyBump1D' ((u - x₀ 1) / a)
    let η' : ℝ → ℝ := fun u => r₀⁻¹ * polyBump1D' ((u + L / 2) / r₀)
    let G : R3 → ℝ := fun x =>
      (∑ k : Fin 3, (gradVec (normProbeCos L x₀ s) x k) ^ 2) +
      (∑ k : Fin 3, (gradVec (normProbeSin L x₀ s) x k) ^ 2)
    (∀ x : R3, G x = a⁻¹ ^ 2 * s⁻¹ * Real.exp (-2 * (x 2 + L / 2) / s) *
      (((φ0 (x 0)) ^ 2 + s ^ 2 * (φ0' (x 0)) ^ 2) * (φ1 (x 1)) ^ 2 * (η (x 2)) ^ 2 +
        s ^ 2 * (φ0 (x 0)) ^ 2 * (φ1' (x 1)) ^ 2 * (η (x 2)) ^ 2 +
        (φ0 (x 0)) ^ 2 * (φ1 (x 1)) ^ 2 * (η (x 2) - s * η' (x 2)) ^ 2)) ∧
    (∀ x : R3, G x ≤ a⁻¹ ^ 2 * s⁻¹ * Real.exp (-2 * (x 2 + L / 2) / s) *
      (64 * (2 + 1 / r₀) ^ 2)) ∧
    (∀ x : R3, (a ≤ |x 0 - x₀ 0| ∨ a ≤ |x 1 - x₀ 1|) → G x = 0) := by
  intro a r₀ φ0 φ1 η φ0' φ1' η' G
  have ha : 0 < a := Real.rpow_pos_of_pos hs _
  have hr₀ : 0 < r₀ := by positivity
  have hs_le_a : s ≤ a := by
    calc s = s ^ (1 : ℝ) := (Real.rpow_one s).symm
      _ ≤ s ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hs hs1 (by norm_num)
  set C_sc : ℝ := a⁻¹ * Real.sqrt s
  let f0c : ℝ → ℝ := fun u => φ0 u * Real.cos (u / s)
  let f0s : ℝ → ℝ := fun u => φ0 u * Real.sin (u / s)
  let f2e : ℝ → ℝ := fun u => η u * Real.exp (-(u + L / 2) / s)
  let f0c' : ℝ → ℝ := fun u => φ0' u * Real.cos (u / s) - s⁻¹ * φ0 u * Real.sin (u / s)
  let f0s' : ℝ → ℝ := fun u => φ0' u * Real.sin (u / s) + s⁻¹ * φ0 u * Real.cos (u / s)
  let f2e' : ℝ → ℝ := fun u => (η' u - s⁻¹ * η u) * Real.exp (-(u + L / 2) / s)
  have hd_φ0 : ∀ u, HasDerivAt φ0 (φ0' u) u := fun u => by
    have h1 : HasDerivAt (fun τ => (τ - x₀ 0) / a) a⁻¹ u := by
      simpa [one_div] using ((hasDerivAt_id u).sub_const (x₀ 0)).div_const a
    exact ((hasDerivAt_polyBump1D _).comp u h1).congr_deriv (by dsimp only [φ0']; ring)
  have hd_φ1 : ∀ u, HasDerivAt φ1 (φ1' u) u := fun u => by
    have h1 : HasDerivAt (fun τ => (τ - x₀ 1) / a) a⁻¹ u := by
      simpa [one_div] using ((hasDerivAt_id u).sub_const (x₀ 1)).div_const a
    exact ((hasDerivAt_polyBump1D _).comp u h1).congr_deriv (by dsimp only [φ1']; ring)
  have hd_η : ∀ u, HasDerivAt η (η' u) u := fun u => by
    have h1 : HasDerivAt (fun τ => (τ + L / 2) / r₀) r₀⁻¹ u := by
      simpa [one_div] using ((hasDerivAt_id u).add_const (L / 2)).div_const r₀
    exact ((hasDerivAt_polyBump1D _).comp u h1).congr_deriv (by dsimp only [η']; ring)
  have hd_f0c : ∀ u, HasDerivAt f0c (f0c' u) u := fun u => by
    have hc : HasDerivAt (fun τ => Real.cos (τ / s)) (-Real.sin (u / s) * s⁻¹) u :=
      ((hasDerivAt_id u).div_const s).cos.congr_deriv (by simp only [id_eq]; ring)
    exact ((hd_φ0 u).fun_mul hc).congr_deriv (by dsimp only [f0c']; ring)
  have hd_f0s : ∀ u, HasDerivAt f0s (f0s' u) u := fun u => by
    have hs' : HasDerivAt (fun τ => Real.sin (τ / s)) (Real.cos (u / s) * s⁻¹) u :=
      ((hasDerivAt_id u).div_const s).sin.congr_deriv (by simp only [id_eq]; ring)
    exact ((hd_φ0 u).fun_mul hs').congr_deriv (by dsimp only [f0s']; ring)
  have hd_f2e : ∀ u, HasDerivAt f2e (f2e' u) u := fun u => by
    have ha' : HasDerivAt (fun τ => -(τ + L / 2) / s) (-s⁻¹) u :=
      ((((hasDerivAt_id u).add_const (L / 2)).fun_neg).div_const s).congr_deriv (by ring)
    exact ((hd_η u).fun_mul ha'.exp).congr_deriv (by dsimp only [f2e']; ring)
  have hc1_φ0 : ContDiff ℝ 1 φ0 := (contDiff_polyBump1D.of_le (by norm_num)).comp
    ((contDiff_id.sub contDiff_const).div_const a)
  have hc1_φ1 : ContDiff ℝ 1 φ1 := (contDiff_polyBump1D.of_le (by norm_num)).comp
    ((contDiff_id.sub contDiff_const).div_const a)
  have hc1_η : ContDiff ℝ 1 η := (contDiff_polyBump1D.of_le (by norm_num)).comp
    ((contDiff_id.add contDiff_const).div_const r₀)
  have hc1_f0c : ContDiff ℝ 1 f0c :=
    hc1_φ0.mul (Real.contDiff_cos.comp (contDiff_id.div_const s))
  have hc1_f0s : ContDiff ℝ 1 f0s :=
    hc1_φ0.mul (Real.contDiff_sin.comp (contDiff_id.div_const s))
  have hc1_f2e : ContDiff ℝ 1 f2e :=
    hc1_η.mul (Real.contDiff_exp.comp (((contDiff_id.add contDiff_const).neg).div_const s))
  have hwc_sep : normProbeCos L x₀ s = fun x => C_sc * f0c (x 0) * φ1 (x 1) * f2e (x 2) :=
    funext fun x => by dsimp only [normProbeCos, C_sc, f0c, φ0, φ1, f2e, η, a, r₀]; ring
  have hws_sep : normProbeSin L x₀ s = fun x => C_sc * f0s (x 0) * φ1 (x 1) * f2e (x 2) :=
    funext fun x => by dsimp only [normProbeSin, C_sc, f0s, φ0, φ1, f2e, η, a, r₀]; ring
  have hgw_c : ∀ x : R3,
      gradVec (normProbeCos L x₀ s) x 0 = C_sc * f0c' (x 0) * φ1 (x 1) * f2e (x 2) ∧
      gradVec (normProbeCos L x₀ s) x 1 = C_sc * f0c (x 0) * φ1' (x 1) * f2e (x 2) ∧
      gradVec (normProbeCos L x₀ s) x 2 = C_sc * f0c (x 0) * φ1 (x 1) * f2e' (x 2) := fun x => by
    rw [hwc_sep]; exact gradVec_sep3 hc1_f0c hc1_φ1 hc1_f2e hd_f0c hd_φ1 hd_f2e x
  have hgw_s : ∀ x : R3,
      gradVec (normProbeSin L x₀ s) x 0 = C_sc * f0s' (x 0) * φ1 (x 1) * f2e (x 2) ∧
      gradVec (normProbeSin L x₀ s) x 1 = C_sc * f0s (x 0) * φ1' (x 1) * f2e (x 2) ∧
      gradVec (normProbeSin L x₀ s) x 2 = C_sc * f0s (x 0) * φ1 (x 1) * f2e' (x 2) := fun x => by
    rw [hws_sep]; exact gradVec_sep3 hc1_f0s hc1_φ1 hc1_f2e hd_f0s hd_φ1 hd_f2e x
  have hgrad_sum : ∀ x : R3,
      G x = a⁻¹ ^ 2 * s⁻¹ * Real.exp (-2 * (x 2 + L / 2) / s) *
        (((φ0 (x 0)) ^ 2 + s ^ 2 * (φ0' (x 0)) ^ 2) * (φ1 (x 1)) ^ 2 * (η (x 2)) ^ 2 +
          s ^ 2 * (φ0 (x 0)) ^ 2 * (φ1' (x 1)) ^ 2 * (η (x 2)) ^ 2 +
          (φ0 (x 0)) ^ 2 * (φ1 (x 1)) ^ 2 * (η (x 2) - s * η' (x 2)) ^ 2) := fun x => by
    dsimp only [G]
    rw [Fin.sum_univ_three, Fin.sum_univ_three,
      (hgw_c x).1, (hgw_c x).2.1, (hgw_c x).2.2,
      (hgw_s x).1, (hgw_s x).2.1, (hgw_s x).2.2]
    dsimp only [C_sc, f0c, f0s, f0c', f0s', f2e, f2e']
    have hcs : Real.cos (x 0 / s) ^ 2 + Real.sin (x 0 / s) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hexp2 : Real.exp (-(x 2 + L / 2) / s) ^ 2 = Real.exp (-2 * (x 2 + L / 2) / s) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
    calc _ = a⁻¹ ^ 2 * Real.sqrt s ^ 2 * Real.exp (-(x 2 + L / 2) / s) ^ 2 *
            (((φ0' (x 0)) ^ 2 + s⁻¹ ^ 2 * (φ0 (x 0)) ^ 2) *
                (Real.cos (x 0 / s) ^ 2 + Real.sin (x 0 / s) ^ 2) *
                (φ1 (x 1)) ^ 2 * (η (x 2)) ^ 2 +
              (φ0 (x 0)) ^ 2 * (Real.cos (x 0 / s) ^ 2 + Real.sin (x 0 / s) ^ 2) *
                (φ1' (x 1)) ^ 2 * (η (x 2)) ^ 2 +
              (φ0 (x 0)) ^ 2 * (Real.cos (x 0 / s) ^ 2 + Real.sin (x 0 / s) ^ 2) *
                (φ1 (x 1)) ^ 2 * (η' (x 2) - s⁻¹ * η (x 2)) ^ 2) := by ring
      _ = _ := by rw [hcs, hexp2, hsq]; field_simp [hs.ne', ha.ne']; ring
  refine ⟨hgrad_sum, ?_, ?_⟩
  · intro x
    have hφ0b := polyBump1D_mem_Icc ((x 0 - x₀ 0) / a)
    have hφ1b := polyBump1D_mem_Icc ((x 1 - x₀ 1) / a)
    have hηb := polyBump1D_mem_Icc ((x 2 + L / 2) / r₀)
    have hsφ0' : s * |φ0' (x 0)| ≤ 6 := by
      dsimp only [φ0']; rw [abs_mul, abs_of_pos (inv_pos.mpr ha)]
      have h1 : s * a⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ ha, one_mul]; exact hs_le_a
      have h2 := abs_polyBump1D'_le ((x 0 - x₀ 0) / a)
      calc s * (a⁻¹ * |polyBump1D' ((x 0 - x₀ 0) / a)|)
          = (s * a⁻¹) * |polyBump1D' ((x 0 - x₀ 0) / a)| := by ring
        _ ≤ 1 * 6 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = 6 := one_mul 6
    have hsφ1' : s * |φ1' (x 1)| ≤ 6 := by
      dsimp only [φ1']; rw [abs_mul, abs_of_pos (inv_pos.mpr ha)]
      have h1 : s * a⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ ha, one_mul]; exact hs_le_a
      have h2 := abs_polyBump1D'_le ((x 1 - x₀ 1) / a)
      calc s * (a⁻¹ * |polyBump1D' ((x 1 - x₀ 1) / a)|)
          = (s * a⁻¹) * |polyBump1D' ((x 1 - x₀ 1) / a)| := by ring
        _ ≤ 1 * 6 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = 6 := one_mul 6
    have hsη' : s * |η' (x 2)| ≤ 6 / r₀ := by
      dsimp only [η']; rw [abs_mul, abs_of_pos (inv_pos.mpr hr₀)]
      have h2 := abs_polyBump1D'_le ((x 2 + L / 2) / r₀)
      calc s * (r₀⁻¹ * |polyBump1D' ((x 2 + L / 2) / r₀)|)
          ≤ 1 * (r₀⁻¹ * 6) :=
            mul_le_mul hs1 (mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hr₀).le)
              (by positivity) zero_le_one
        _ = 6 / r₀ := by ring
    have hbrack : ((φ0 (x 0)) ^ 2 + s ^ 2 * (φ0' (x 0)) ^ 2) * (φ1 (x 1)) ^ 2 * (η (x 2)) ^ 2 +
        s ^ 2 * (φ0 (x 0)) ^ 2 * (φ1' (x 1)) ^ 2 * (η (x 2)) ^ 2 +
        (φ0 (x 0)) ^ 2 * (φ1 (x 1)) ^ 2 * (η (x 2) - s * η' (x 2)) ^ 2 ≤
        64 * (2 + 1 / r₀) ^ 2 := by
      have h0_2 : (φ0 (x 0)) ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ hφ0b.1 hφ0b.2 2
      have h1_2 : (φ1 (x 1)) ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ hφ1b.1 hφ1b.2 2
      have hη_2 : (η (x 2)) ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ hηb.1 hηb.2 2
      have ha_2 : s ^ 2 * (φ0' (x 0)) ^ 2 ≤ 36 := by
        have := pow_le_pow_left₀ (by positivity) hsφ0' 2
        rw [mul_pow, sq_abs] at this; linarith
      have hb_2 : s ^ 2 * (φ1' (x 1)) ^ 2 ≤ 36 := by
        have := pow_le_pow_left₀ (by positivity) hsφ1' 2
        rw [mul_pow, sq_abs] at this; linarith
      have hc_2 : (η (x 2) - s * η' (x 2)) ^ 2 ≤ (1 + 6 / r₀) ^ 2 := by
        rw [← sq_abs]
        have hab : |η (x 2) - s * η' (x 2)| ≤ 1 + 6 / r₀ := by
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · rw [abs_of_nonneg hηb.1]; exact hηb.2
          · rw [abs_mul, abs_of_pos hs]; exact hsη'
        exact pow_le_pow_left₀ (abs_nonneg _) hab 2
      have t1 : ((φ0 (x 0)) ^ 2 + s ^ 2 * (φ0' (x 0)) ^ 2) * (φ1 (x 1)) ^ 2 *
          (η (x 2)) ^ 2 ≤ 37 := by
        have h_in : (φ0 (x 0)) ^ 2 + s ^ 2 * (φ0' (x 0)) ^ 2 ≤ 37 := by linarith only [h0_2, ha_2]
        have h_prod : (φ1 (x 1)) ^ 2 * (η (x 2)) ^ 2 ≤ 1 :=
          (mul_le_mul h1_2 hη_2 (sq_nonneg _) zero_le_one).trans_eq (mul_one _)
        rw [mul_assoc]
        exact (mul_le_mul h_in h_prod (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (by norm_num)).trans_eq (mul_one _)
      have t2 : s ^ 2 * (φ0 (x 0)) ^ 2 * (φ1' (x 1)) ^ 2 * (η (x 2)) ^ 2 ≤ 36 := by
        have h_p : (φ0 (x 0)) ^ 2 * (η (x 2)) ^ 2 ≤ 1 :=
          (mul_le_mul h0_2 hη_2 (sq_nonneg _) zero_le_one).trans_eq (mul_one _)
        calc s ^ 2 * (φ0 (x 0)) ^ 2 * (φ1' (x 1)) ^ 2 * (η (x 2)) ^ 2
            = (s ^ 2 * (φ1' (x 1)) ^ 2) * ((φ0 (x 0)) ^ 2 * (η (x 2)) ^ 2) := by ring
          _ ≤ 36 * 1 := mul_le_mul hb_2 h_p (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
          _ = 36 := mul_one _
      have t3 : (φ0 (x 0)) ^ 2 * (φ1 (x 1)) ^ 2 * (η (x 2) - s * η' (x 2)) ^ 2 ≤
          (1 + 6 / r₀) ^ 2 := by
        have h_p : (φ0 (x 0)) ^ 2 * (φ1 (x 1)) ^ 2 ≤ 1 :=
          (mul_le_mul h0_2 h1_2 (sq_nonneg _) zero_le_one).trans_eq (mul_one _)
        exact (mul_le_mul h_p hc_2 (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hu : 0 ≤ 1 / r₀ := (div_pos one_pos hr₀).le
      have hnum : 37 + 36 + (1 + 6 / r₀) ^ 2 ≤ 64 * (2 + 1 / r₀) ^ 2 := by
        have h6 : 6 / r₀ = 6 * (1 / r₀) := by ring
        rw [h6]; nlinarith only [hu, sq_nonneg (1 / r₀)]
      linarith only [t1, t2, t3, hnum]
    rw [hgrad_sum x]
    exact mul_le_mul_of_nonneg_left hbrack (by positivity)
  · intro x hdisj
    rw [hgrad_sum x]
    rcases hdisj with h0 | h1
    · have ha1 : 1 ≤ |(x 0 - x₀ 0) / a| := by
        rw [abs_div, abs_of_pos ha, one_le_div ha]; exact h0
      have hz0 : φ0 (x 0) = 0 := polyBump1D_eq_zero ha1
      have hz0' : φ0' (x 0) = 0 := by dsimp only [φ0']; rw [polyBump1D'_eq_zero ha1, mul_zero]
      rw [hz0, hz0']; ring
    · have ha1 : 1 ≤ |(x 1 - x₀ 1) / a| := by
        rw [abs_div, abs_of_pos ha, one_le_div ha]; exact h1
      have hz1 : φ1 (x 1) = 0 := polyBump1D_eq_zero ha1
      have hz1' : φ1' (x 1) = 0 := by dsimp only [φ1']; rw [polyBump1D'_eq_zero ha1, mul_zero]
      rw [hz1, hz1']; ring

/-- **Pointwise Source Bound and Tangential Support for `div(γ ∇w)` on
`normProbeCos`/`normProbeSin`:**
Separates the explicit Laplacian/gradient cancellation from the `L²` integration to keep proof
elaboration well within default heartbeat limits. -/
private lemma normProbe_source_pointwise_bound {L c_min C_max M₁ s : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hM₁ : 0 ≤ M₁) (hs : 0 < s)
    {x₀ : R2} {γ : R3 → ℝ} (_hγ : ContDiff ℝ 1 γ)
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hgrad_bd : ∀ x ∈ closedBox3 L, ∀ k : Fin 3, |gradVec γ x k| ≤ M₁)
    {w : R3 → ℝ} (hw_or : w = normProbeCos L x₀ s ∨ w = normProbeSin L x₀ s) :
    let r₀ := L / 2
    let a := s ^ (1 / 3 : ℝ)
    let C_sc := a⁻¹ * Real.sqrt s
    let F_src : R3 → ℝ := fun x =>
      γ x * (∑ k : Fin 3, gradVec (fun y => gradVec w y k) x k) +
        ∑ k : Fin 3, gradVec γ x k * gradVec w x k
    (∀ x ∈ boxSetND b3 L, |x 0 - x₀ 0| ≤ a → |x 1 - x₀ 1| ≤ a →
      |F_src x| ≤ C_sc * Real.exp (-(x 2 + L / 2) / s) *
        (C_max * (60 * a⁻¹ ^ 2 + 12 * a⁻¹ * s⁻¹ + 30 * r₀⁻¹ ^ 2 +
          12 * (x 2 + L / 2) * r₀⁻¹ ^ 2 * s⁻¹) +
         M₁ * (12 * a⁻¹ + 2 * s⁻¹ + 6 * r₀⁻¹))) ∧
    (∀ x ∈ boxSetND b3 L, (a ≤ |x 0 - x₀ 0| ∨ a ≤ |x 1 - x₀ 1|) → F_src x = 0) := by
  intro r₀ a C_sc F_src
  have hr₀ : 0 < r₀ := by positivity
  have hCpos : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd 0).1.trans (hbnd 0).2)
  have ha : 0 < a := Real.rpow_pos_of_pos hs _
  have hCsc_pos : 0 < C_sc := by positivity
  let φ0 : ℝ → ℝ := fun u => polyBump1D ((u - x₀ 0) / a)
  let φ1 : ℝ → ℝ := fun u => polyBump1D ((u - x₀ 1) / a)
  let η : ℝ → ℝ := fun u => polyBump1D ((u + L / 2) / r₀)
  let φ0' : ℝ → ℝ := fun u => a⁻¹ * polyBump1D' ((u - x₀ 0) / a)
  let φ1' : ℝ → ℝ := fun u => a⁻¹ * polyBump1D' ((u - x₀ 1) / a)
  let η' : ℝ → ℝ := fun u => r₀⁻¹ * polyBump1D' ((u + L / 2) / r₀)
  let φ0'' : ℝ → ℝ := fun u => a⁻¹ ^ 2 * polyBump1D'' ((u - x₀ 0) / a)
  let φ1'' : ℝ → ℝ := fun u => a⁻¹ ^ 2 * polyBump1D'' ((u - x₀ 1) / a)
  let η'' : ℝ → ℝ := fun u => r₀⁻¹ ^ 2 * polyBump1D'' ((u + L / 2) / r₀)
  let f0c : ℝ → ℝ := fun u => φ0 u * Real.cos (u / s)
  let f0s : ℝ → ℝ := fun u => φ0 u * Real.sin (u / s)
  let f2e : ℝ → ℝ := fun u => η u * Real.exp (-(u + L / 2) / s)
  let f0c' : ℝ → ℝ := fun u => φ0' u * Real.cos (u / s) - s⁻¹ * φ0 u * Real.sin (u / s)
  let f0s' : ℝ → ℝ := fun u => φ0' u * Real.sin (u / s) + s⁻¹ * φ0 u * Real.cos (u / s)
  let f2e' : ℝ → ℝ := fun u => (η' u - s⁻¹ * η u) * Real.exp (-(u + L / 2) / s)
  let f0c'' : ℝ → ℝ := fun u =>
    (φ0'' u - s⁻¹ ^ 2 * φ0 u) * Real.cos (u / s) - 2 * s⁻¹ * φ0' u * Real.sin (u / s)
  let f0s'' : ℝ → ℝ := fun u =>
    (φ0'' u - s⁻¹ ^ 2 * φ0 u) * Real.sin (u / s) + 2 * s⁻¹ * φ0' u * Real.cos (u / s)
  let f2e'' : ℝ → ℝ := fun u =>
    (η'' u - 2 * s⁻¹ * η' u + s⁻¹ ^ 2 * η u) * Real.exp (-(u + L / 2) / s)
  have hd_φ0 : ∀ u, HasDerivAt φ0 (φ0' u) u := fun u => by
    have h1 : HasDerivAt (fun τ => (τ - x₀ 0) / a) a⁻¹ u := by
      simpa [one_div] using ((hasDerivAt_id u).sub_const (x₀ 0)).div_const a
    exact ((hasDerivAt_polyBump1D _).comp u h1).congr_deriv (by dsimp only [φ0']; ring)
  have hd_φ1 : ∀ u, HasDerivAt φ1 (φ1' u) u := fun u => by
    have h1 : HasDerivAt (fun τ => (τ - x₀ 1) / a) a⁻¹ u := by
      simpa [one_div] using ((hasDerivAt_id u).sub_const (x₀ 1)).div_const a
    exact ((hasDerivAt_polyBump1D _).comp u h1).congr_deriv (by dsimp only [φ1']; ring)
  have hd_η : ∀ u, HasDerivAt η (η' u) u := fun u => by
    have h1 : HasDerivAt (fun τ => (τ + L / 2) / r₀) r₀⁻¹ u := by
      simpa [one_div] using ((hasDerivAt_id u).add_const (L / 2)).div_const r₀
    exact ((hasDerivAt_polyBump1D _).comp u h1).congr_deriv (by dsimp only [η']; ring)
  have hd_φ0' : ∀ u, HasDerivAt φ0' (φ0'' u) u := fun u => by
    have h1 : HasDerivAt (fun τ => (τ - x₀ 0) / a) a⁻¹ u := by
      simpa [one_div] using ((hasDerivAt_id u).sub_const (x₀ 0)).div_const a
    exact (((hasDerivAt_polyBump1D' _).comp u h1).const_mul a⁻¹).congr_deriv
      (by dsimp only [φ0'']; ring)
  have hd_φ1' : ∀ u, HasDerivAt φ1' (φ1'' u) u := fun u => by
    have h1 : HasDerivAt (fun τ => (τ - x₀ 1) / a) a⁻¹ u := by
      simpa [one_div] using ((hasDerivAt_id u).sub_const (x₀ 1)).div_const a
    exact (((hasDerivAt_polyBump1D' _).comp u h1).const_mul a⁻¹).congr_deriv
      (by dsimp only [φ1'']; ring)
  have hd_η' : ∀ u, HasDerivAt η' (η'' u) u := fun u => by
    have h1 : HasDerivAt (fun τ => (τ + L / 2) / r₀) r₀⁻¹ u := by
      simpa [one_div] using ((hasDerivAt_id u).add_const (L / 2)).div_const r₀
    exact (((hasDerivAt_polyBump1D' _).comp u h1).const_mul r₀⁻¹).congr_deriv
      (by dsimp only [η'']; ring)
  have hd_f0c : ∀ u, HasDerivAt f0c (f0c' u) u := fun u => by
    have hc : HasDerivAt (fun τ => Real.cos (τ / s)) (-Real.sin (u / s) * s⁻¹) u :=
      ((hasDerivAt_id u).div_const s).cos.congr_deriv (by simp only [id_eq]; ring)
    exact ((hd_φ0 u).fun_mul hc).congr_deriv (by dsimp only [f0c']; ring)
  have hd_f0s : ∀ u, HasDerivAt f0s (f0s' u) u := fun u => by
    have hs' : HasDerivAt (fun τ => Real.sin (τ / s)) (Real.cos (u / s) * s⁻¹) u :=
      ((hasDerivAt_id u).div_const s).sin.congr_deriv (by simp only [id_eq]; ring)
    exact ((hd_φ0 u).fun_mul hs').congr_deriv (by dsimp only [f0s']; ring)
  have hd_f2e : ∀ u, HasDerivAt f2e (f2e' u) u := fun u => by
    have ha' : HasDerivAt (fun τ => -(τ + L / 2) / s) (-s⁻¹) u :=
      ((((hasDerivAt_id u).add_const (L / 2)).fun_neg).div_const s).congr_deriv (by ring)
    exact ((hd_η u).fun_mul ha'.exp).congr_deriv (by dsimp only [f2e']; ring)
  have hd_f0c' : ∀ u, HasDerivAt f0c' (f0c'' u) u := fun u => by
    have hc : HasDerivAt (fun τ => Real.cos (τ / s)) (-Real.sin (u / s) * s⁻¹) u :=
      ((hasDerivAt_id u).div_const s).cos.congr_deriv (by simp only [id_eq]; ring)
    have hs' : HasDerivAt (fun τ => Real.sin (τ / s)) (Real.cos (u / s) * s⁻¹) u :=
      ((hasDerivAt_id u).div_const s).sin.congr_deriv (by simp only [id_eq]; ring)
    exact (((hd_φ0' u).fun_mul hc).fun_sub (((hd_φ0 u).const_mul s⁻¹).fun_mul hs')).congr_deriv
      (by dsimp only [f0c'']; ring)
  have hd_f0s' : ∀ u, HasDerivAt f0s' (f0s'' u) u := fun u => by
    have hc : HasDerivAt (fun τ => Real.cos (τ / s)) (-Real.sin (u / s) * s⁻¹) u :=
      ((hasDerivAt_id u).div_const s).cos.congr_deriv (by simp only [id_eq]; ring)
    have hs' : HasDerivAt (fun τ => Real.sin (τ / s)) (Real.cos (u / s) * s⁻¹) u :=
      ((hasDerivAt_id u).div_const s).sin.congr_deriv (by simp only [id_eq]; ring)
    exact (((hd_φ0' u).fun_mul hs').fun_add (((hd_φ0 u).const_mul s⁻¹).fun_mul hc)).congr_deriv
      (by dsimp only [f0s'']; ring)
  have hd_f2e' : ∀ u, HasDerivAt f2e' (f2e'' u) u := fun u => by
    have ha' : HasDerivAt (fun τ => -(τ + L / 2) / s) (-s⁻¹) u :=
      ((((hasDerivAt_id u).add_const (L / 2)).fun_neg).div_const s).congr_deriv (by ring)
    exact (((hd_η' u).fun_sub ((hd_η u).const_mul s⁻¹)).fun_mul ha'.exp).congr_deriv
      (by dsimp only [f2e'']; ring)
  have hc1_pb' : ContDiff ℝ 1 polyBump1D' := by
    have hd1 : deriv polyBump1D = polyBump1D' := funext fun u => (hasDerivAt_polyBump1D u).deriv
    rw [← hd1]; exact (contDiff_succ_iff_deriv.mp contDiff_polyBump1D).2.2
  have hc1_φ0 : ContDiff ℝ 1 φ0 := (contDiff_polyBump1D.of_le (by norm_num)).comp
    ((contDiff_id.sub contDiff_const).div_const a)
  have hc1_φ1 : ContDiff ℝ 1 φ1 := (contDiff_polyBump1D.of_le (by norm_num)).comp
    ((contDiff_id.sub contDiff_const).div_const a)
  have hc1_η : ContDiff ℝ 1 η := (contDiff_polyBump1D.of_le (by norm_num)).comp
    ((contDiff_id.add contDiff_const).div_const r₀)
  have hc1_f0c : ContDiff ℝ 1 f0c :=
    hc1_φ0.mul (Real.contDiff_cos.comp (contDiff_id.div_const s))
  have hc1_f0s : ContDiff ℝ 1 f0s :=
    hc1_φ0.mul (Real.contDiff_sin.comp (contDiff_id.div_const s))
  have hc1_f2e : ContDiff ℝ 1 f2e :=
    hc1_η.mul (Real.contDiff_exp.comp (((contDiff_id.add contDiff_const).neg).div_const s))
  have hc1_φ0' : ContDiff ℝ 1 φ0' :=
    contDiff_const.mul (hc1_pb'.comp ((contDiff_id.sub contDiff_const).div_const a))
  have hc1_φ1' : ContDiff ℝ 1 φ1' :=
    contDiff_const.mul (hc1_pb'.comp ((contDiff_id.sub contDiff_const).div_const a))
  have hc1_η' : ContDiff ℝ 1 η' :=
    contDiff_const.mul (hc1_pb'.comp ((contDiff_id.add contDiff_const).div_const r₀))
  have hc1_f0c' : ContDiff ℝ 1 f0c' :=
    (hc1_φ0'.mul (Real.contDiff_cos.comp (contDiff_id.div_const s))).sub
      ((contDiff_const.mul hc1_φ0).mul (Real.contDiff_sin.comp (contDiff_id.div_const s)))
  have hc1_f0s' : ContDiff ℝ 1 f0s' :=
    (hc1_φ0'.mul (Real.contDiff_sin.comp (contDiff_id.div_const s))).add
      ((contDiff_const.mul hc1_φ0).mul (Real.contDiff_cos.comp (contDiff_id.div_const s)))
  have hc1_f2e' : ContDiff ℝ 1 f2e' :=
    (hc1_η'.sub (contDiff_const.mul hc1_η)).mul
      (Real.contDiff_exp.comp (((contDiff_id.add contDiff_const).neg).div_const s))
  have hwc_sep : normProbeCos L x₀ s = fun x => C_sc * f0c (x 0) * φ1 (x 1) * f2e (x 2) :=
    funext fun x => by dsimp only [normProbeCos, C_sc, f0c, φ0, φ1, f2e, η, a, r₀]; ring
  have hws_sep : normProbeSin L x₀ s = fun x => C_sc * f0s (x 0) * φ1 (x 1) * f2e (x 2) :=
    funext fun x => by dsimp only [normProbeSin, C_sc, f0s, φ0, φ1, f2e, η, a, r₀]; ring
  have hgw_c : ∀ x : R3,
      gradVec (normProbeCos L x₀ s) x 0 = C_sc * f0c' (x 0) * φ1 (x 1) * f2e (x 2) ∧
      gradVec (normProbeCos L x₀ s) x 1 = C_sc * f0c (x 0) * φ1' (x 1) * f2e (x 2) ∧
      gradVec (normProbeCos L x₀ s) x 2 = C_sc * f0c (x 0) * φ1 (x 1) * f2e' (x 2) := fun x => by
    rw [hwc_sep]; exact gradVec_sep3 hc1_f0c hc1_φ1 hc1_f2e hd_f0c hd_φ1 hd_f2e x
  have hgw_s : ∀ x : R3,
      gradVec (normProbeSin L x₀ s) x 0 = C_sc * f0s' (x 0) * φ1 (x 1) * f2e (x 2) ∧
      gradVec (normProbeSin L x₀ s) x 1 = C_sc * f0s (x 0) * φ1' (x 1) * f2e (x 2) ∧
      gradVec (normProbeSin L x₀ s) x 2 = C_sc * f0s (x 0) * φ1 (x 1) * f2e' (x 2) := fun x => by
    rw [hws_sep]; exact gradVec_sep3 hc1_f0s hc1_φ1 hc1_f2e hd_f0s hd_φ1 hd_f2e x
  have hlap_c : ∀ x : R3,
      ∑ k : Fin 3, gradVec (fun y => gradVec (normProbeCos L x₀ s) y k) x k =
        C_sc * (f0c'' (x 0) * φ1 (x 1) * f2e (x 2) +
          f0c (x 0) * φ1'' (x 1) * f2e (x 2) +
          f0c (x 0) * φ1 (x 1) * f2e'' (x 2)) := fun x => by
    rw [Fin.sum_univ_three]
    have h0 : (fun y => gradVec (normProbeCos L x₀ s) y 0) =
        fun y => C_sc * f0c' (y 0) * φ1 (y 1) * f2e (y 2) := funext fun y => (hgw_c y).1
    have h1 : (fun y => gradVec (normProbeCos L x₀ s) y 1) =
        fun y => C_sc * f0c (y 0) * φ1' (y 1) * f2e (y 2) := funext fun y => (hgw_c y).2.1
    have h2 : (fun y => gradVec (normProbeCos L x₀ s) y 2) =
        fun y => C_sc * f0c (y 0) * φ1 (y 1) * f2e' (y 2) := funext fun y => (hgw_c y).2.2
    rw [h0, h1, h2, (gradVec_sep3 hc1_f0c' hc1_φ1 hc1_f2e hd_f0c' hd_φ1 hd_f2e x).1,
      (gradVec_sep3 hc1_f0c hc1_φ1' hc1_f2e hd_f0c hd_φ1' hd_f2e x).2.1,
      (gradVec_sep3 hc1_f0c hc1_φ1 hc1_f2e' hd_f0c hd_φ1 hd_f2e' x).2.2]
    ring
  have hlap_s : ∀ x : R3,
      ∑ k : Fin 3, gradVec (fun y => gradVec (normProbeSin L x₀ s) y k) x k =
        C_sc * (f0s'' (x 0) * φ1 (x 1) * f2e (x 2) +
          f0s (x 0) * φ1'' (x 1) * f2e (x 2) +
          f0s (x 0) * φ1 (x 1) * f2e'' (x 2)) := fun x => by
    rw [Fin.sum_univ_three]
    have h0 : (fun y => gradVec (normProbeSin L x₀ s) y 0) =
        fun y => C_sc * f0s' (y 0) * φ1 (y 1) * f2e (y 2) := funext fun y => (hgw_s y).1
    have h1 : (fun y => gradVec (normProbeSin L x₀ s) y 1) =
        fun y => C_sc * f0s (y 0) * φ1' (y 1) * f2e (y 2) := funext fun y => (hgw_s y).2.1
    have h2 : (fun y => gradVec (normProbeSin L x₀ s) y 2) =
        fun y => C_sc * f0s (y 0) * φ1 (y 1) * f2e' (y 2) := funext fun y => (hgw_s y).2.2
    rw [h0, h1, h2, (gradVec_sep3 hc1_f0s' hc1_φ1 hc1_f2e hd_f0s' hd_φ1 hd_f2e x).1,
      (gradVec_sep3 hc1_f0s hc1_φ1' hc1_f2e hd_f0s hd_φ1' hd_f2e x).2.1,
      (gradVec_sep3 hc1_f0s hc1_φ1 hc1_f2e' hd_f0s hd_φ1 hd_f2e' x).2.2]
    ring
  have hsupp_0 : ∀ u : ℝ, a ≤ |u - x₀ 0| → φ0 u = 0 ∧ φ0' u = 0 ∧ φ0'' u = 0 := fun u hu => by
    have h1 : 1 ≤ |(u - x₀ 0) / a| := by
      rw [abs_div, abs_of_pos ha, one_le_div ha]; exact hu
    exact ⟨polyBump1D_eq_zero h1,
      by dsimp only [φ0']; rw [polyBump1D'_eq_zero h1, mul_zero],
      by dsimp only [φ0'']; rw [polyBump1D''_eq_zero h1, mul_zero]⟩
  have hsupp_1 : ∀ u : ℝ, a ≤ |u - x₀ 1| → φ1 u = 0 ∧ φ1' u = 0 ∧ φ1'' u = 0 := fun u hu => by
    have h1 : 1 ≤ |(u - x₀ 1) / a| := by
      rw [abs_div, abs_of_pos ha, one_le_div ha]; exact hu
    exact ⟨polyBump1D_eq_zero h1,
      by dsimp only [φ1']; rw [polyBump1D'_eq_zero h1, mul_zero],
      by dsimp only [φ1'']; rw [polyBump1D''_eq_zero h1, mul_zero]⟩
  refine ⟨?_, ?_⟩
  · intro x hx _ _
    have hx_cl : x ∈ closedBox3 L := boxSetND_subset_closedBox3 L hx
    have ht0 : 0 ≤ x 2 + L / 2 := by linarith [(mem_boxSetND_b3_iff.mp hx 2).1]
    have hφ0b := polyBump1D_mem_Icc ((x 0 - x₀ 0) / a)
    have hφ1b := polyBump1D_mem_Icc ((x 1 - x₀ 1) / a)
    have hηb := polyBump1D_mem_Icc ((x 2 + L / 2) / r₀)
    have hφ0'b : |φ0' (x 0)| ≤ 6 * a⁻¹ := by
      dsimp only [φ0']; rw [abs_mul, abs_of_pos (inv_pos.mpr ha)]
      linarith [mul_le_mul_of_nonneg_left (abs_polyBump1D'_le ((x 0 - x₀ 0) / a))
        (inv_pos.mpr ha).le]
    have hφ1'b : |φ1' (x 1)| ≤ 6 * a⁻¹ := by
      dsimp only [φ1']; rw [abs_mul, abs_of_pos (inv_pos.mpr ha)]
      linarith [mul_le_mul_of_nonneg_left (abs_polyBump1D'_le ((x 1 - x₀ 1) / a))
        (inv_pos.mpr ha).le]
    have hη'b : |η' (x 2)| ≤ 6 * r₀⁻¹ := by
      dsimp only [η']; rw [abs_mul, abs_of_pos (inv_pos.mpr hr₀)]
      linarith [mul_le_mul_of_nonneg_left (abs_polyBump1D'_le ((x 2 + L / 2) / r₀))
        (inv_pos.mpr hr₀).le]
    have hη't : |η' (x 2)| ≤ 6 * (x 2 + L / 2) * r₀⁻¹ ^ 2 := by
      dsimp only [η']; rw [abs_mul, abs_of_pos (inv_pos.mpr hr₀)]
      have h1 := abs_polyBump1D'_le_mul_abs ((x 2 + L / 2) / r₀)
      rw [abs_div, abs_of_nonneg ht0, abs_of_pos hr₀] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hr₀).le
      have h3 : r₀⁻¹ * (6 * ((x 2 + L / 2) / r₀)) = 6 * (x 2 + L / 2) * r₀⁻¹ ^ 2 := by
        field_simp [hr₀.ne']
      linarith only [h2, h3]
    have hφ0''b : |φ0'' (x 0)| ≤ 30 * a⁻¹ ^ 2 := by
      dsimp only [φ0'']; rw [abs_mul, abs_of_pos (sq_pos_of_pos (inv_pos.mpr ha))]
      linarith [mul_le_mul_of_nonneg_left (abs_polyBump1D''_le ((x 0 - x₀ 0) / a))
        (sq_nonneg a⁻¹)]
    have hφ1''b : |φ1'' (x 1)| ≤ 30 * a⁻¹ ^ 2 := by
      dsimp only [φ1'']; rw [abs_mul, abs_of_pos (sq_pos_of_pos (inv_pos.mpr ha))]
      linarith [mul_le_mul_of_nonneg_left (abs_polyBump1D''_le ((x 1 - x₀ 1) / a))
        (sq_nonneg a⁻¹)]
    have hη''b : |η'' (x 2)| ≤ 30 * r₀⁻¹ ^ 2 := by
      dsimp only [η'']; rw [abs_mul, abs_of_pos (sq_pos_of_pos (inv_pos.mpr hr₀))]
      linarith [mul_le_mul_of_nonneg_left (abs_polyBump1D''_le ((x 2 + L / 2) / r₀))
        (sq_nonneg r₀⁻¹)]
    have hcos : |Real.cos (x 0 / s)| ≤ 1 := Real.abs_cos_le_one _
    have hsin : |Real.sin (x 0 / s)| ≤ 1 := Real.abs_sin_le_one _
    have hprod1 : ∀ {u v : ℝ}, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → u * v ≤ 1 :=
      fun hu0 hu1 hv0 hv1 => (mul_le_mul hu1 hv1 hv0 zero_le_one).trans_eq (mul_one _)
    have hmul1 : ∀ {z M u : ℝ}, 0 ≤ z → z ≤ M → 0 ≤ u → u ≤ 1 → z * u ≤ M :=
      fun hz hM hu0 hu1 => (mul_le_mul hM hu1 hu0 (hz.trans hM)).trans_eq (mul_one _)
    have hmul1_left : ∀ {u z M : ℝ}, 0 ≤ u → u ≤ 1 → 0 ≤ z → z ≤ M → u * z ≤ M :=
      fun hu0 hu1 hz hM => (mul_le_mul hu1 hM hz zero_le_one).trans_eq (one_mul _)
    have hsi_pos : 0 ≤ s⁻¹ := (inv_pos.mpr hs).le
    have h2s_φ0' : 2 * s⁻¹ * |φ0' (x 0)| ≤ 12 * a⁻¹ * s⁻¹ :=
      (mul_le_mul_of_nonneg_left hφ0'b (mul_nonneg zero_le_two hsi_pos)).trans_eq (by ring)
    have h2s_η' : 2 * s⁻¹ * |η' (x 2)| ≤ 12 * (x 2 + L / 2) * r₀⁻¹ ^ 2 * s⁻¹ :=
      (mul_le_mul_of_nonneg_left hη't (mul_nonneg zero_le_two hsi_pos)).trans_eq (by ring)
    have h0c_nn : 0 ≤ φ0 (x 0) * |Real.cos (x 0 / s)| := mul_nonneg hφ0b.1 (abs_nonneg _)
    have h0s_nn : 0 ≤ φ0 (x 0) * |Real.sin (x 0 / s)| := mul_nonneg hφ0b.1 (abs_nonneg _)
    have h0c1_nn : 0 ≤ φ0 (x 0) * |Real.cos (x 0 / s)| * φ1 (x 1) := mul_nonneg h0c_nn hφ1b.1
    have h0s1_nn : 0 ≤ φ0 (x 0) * |Real.sin (x 0 / s)| * φ1 (x 1) := mul_nonneg h0s_nn hφ1b.1
    have hsi_φ0_nn : 0 ≤ s⁻¹ * φ0 (x 0) := mul_nonneg hsi_pos hφ0b.1
    have hlap_bd : |∑ k : Fin 3, gradVec (fun y => gradVec w y k) x k| ≤
        C_sc * Real.exp (-(x 2 + L / 2) / s) *
          (60 * a⁻¹ ^ 2 + 12 * a⁻¹ * s⁻¹ + 30 * r₀⁻¹ ^ 2 +
            12 * (x 2 + L / 2) * r₀⁻¹ ^ 2 * s⁻¹) := by
      rcases hw_or with rfl | rfl
      · rw [hlap_c x]; dsimp only [f0c, f0c'', f2e, f2e'']
        have hcancel : C_sc * (((φ0'' (x 0) - s⁻¹ ^ 2 * φ0 (x 0)) * Real.cos (x 0 / s) -
            2 * s⁻¹ * φ0' (x 0) * Real.sin (x 0 / s)) * φ1 (x 1) *
              (η (x 2) * Real.exp (-(x 2 + L / 2) / s)) +
            φ0 (x 0) * Real.cos (x 0 / s) * φ1'' (x 1) *
              (η (x 2) * Real.exp (-(x 2 + L / 2) / s)) +
            φ0 (x 0) * Real.cos (x 0 / s) * φ1 (x 1) *
              ((η'' (x 2) - 2 * s⁻¹ * η' (x 2) + s⁻¹ ^ 2 * η (x 2)) *
                Real.exp (-(x 2 + L / 2) / s))) =
          (C_sc * Real.exp (-(x 2 + L / 2) / s)) *
            ((φ0'' (x 0) * Real.cos (x 0 / s) - 2 * s⁻¹ * φ0' (x 0) * Real.sin (x 0 / s)) *
                φ1 (x 1) * η (x 2) +
              φ0 (x 0) * Real.cos (x 0 / s) * φ1'' (x 1) * η (x 2) +
              φ0 (x 0) * Real.cos (x 0 / s) * φ1 (x 1) * (η'' (x 2) - 2 * s⁻¹ * η' (x 2))) := by
          ring
        rw [hcancel, abs_mul, abs_of_pos (mul_pos hCsc_pos (Real.exp_pos _))]
        refine mul_le_mul_of_nonneg_left ?_ (mul_pos hCsc_pos (Real.exp_pos _)).le
        have t1 : |(φ0'' (x 0) * Real.cos (x 0 / s) -
            2 * s⁻¹ * φ0' (x 0) * Real.sin (x 0 / s)) * φ1 (x 1) * η (x 2)| ≤
            30 * a⁻¹ ^ 2 + 12 * a⁻¹ * s⁻¹ := by
          rw [abs_mul, abs_mul, abs_of_nonneg hφ1b.1, abs_of_nonneg hηb.1]
          have h1 : |φ0'' (x 0) * Real.cos (x 0 / s) -
              2 * s⁻¹ * φ0' (x 0) * Real.sin (x 0 / s)| ≤
              30 * a⁻¹ ^ 2 + 12 * a⁻¹ * s⁻¹ := by
            refine (abs_sub _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]
              exact hmul1 (abs_nonneg _) hφ0''b (abs_nonneg _) hcos
            · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_pos (inv_pos.mpr hs)]
              exact hmul1 (by positivity) h2s_φ0' (abs_nonneg _) hsin
          exact hmul1 (mul_nonneg (abs_nonneg _) hφ1b.1)
            (hmul1 (abs_nonneg _) h1 hφ1b.1 hφ1b.2) hηb.1 hηb.2
        have t2 : |φ0 (x 0) * Real.cos (x 0 / s) * φ1'' (x 1) * η (x 2)| ≤ 30 * a⁻¹ ^ 2 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hφ0b.1, abs_of_nonneg hηb.1]
          have h1 := hprod1 hφ0b.1 hφ0b.2 (abs_nonneg _) hcos
          exact hmul1 (mul_nonneg h0c_nn (abs_nonneg _))
            (hmul1_left h0c_nn h1 (abs_nonneg _) hφ1''b) hηb.1 hηb.2
        have t3 : |φ0 (x 0) * Real.cos (x 0 / s) * φ1 (x 1) *
            (η'' (x 2) - 2 * s⁻¹ * η' (x 2))| ≤
            30 * r₀⁻¹ ^ 2 + 12 * (x 2 + L / 2) * r₀⁻¹ ^ 2 * s⁻¹ := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hφ0b.1, abs_of_nonneg hφ1b.1]
          have h1 := hprod1 h0c_nn (hprod1 hφ0b.1 hφ0b.2 (abs_nonneg _) hcos) hφ1b.1 hφ1b.2
          have h2 : |η'' (x 2) - 2 * s⁻¹ * η' (x 2)| ≤
              30 * r₀⁻¹ ^ 2 + 12 * (x 2 + L / 2) * r₀⁻¹ ^ 2 * s⁻¹ := by
            refine (abs_sub _ _).trans (add_le_add hη''b ?_)
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos (inv_pos.mpr hs)]
            exact h2s_η'
          exact hmul1_left h0c1_nn h1 (abs_nonneg _) h2
        refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
        linarith only [t1, t2, t3]
      · rw [hlap_s x]; dsimp only [f0s, f0s'', f2e, f2e'']
        have hcancel : C_sc * (((φ0'' (x 0) - s⁻¹ ^ 2 * φ0 (x 0)) * Real.sin (x 0 / s) +
            2 * s⁻¹ * φ0' (x 0) * Real.cos (x 0 / s)) * φ1 (x 1) *
              (η (x 2) * Real.exp (-(x 2 + L / 2) / s)) +
            φ0 (x 0) * Real.sin (x 0 / s) * φ1'' (x 1) *
              (η (x 2) * Real.exp (-(x 2 + L / 2) / s)) +
            φ0 (x 0) * Real.sin (x 0 / s) * φ1 (x 1) *
              ((η'' (x 2) - 2 * s⁻¹ * η' (x 2) + s⁻¹ ^ 2 * η (x 2)) *
                Real.exp (-(x 2 + L / 2) / s))) =
          (C_sc * Real.exp (-(x 2 + L / 2) / s)) *
            ((φ0'' (x 0) * Real.sin (x 0 / s) + 2 * s⁻¹ * φ0' (x 0) * Real.cos (x 0 / s)) *
                φ1 (x 1) * η (x 2) +
              φ0 (x 0) * Real.sin (x 0 / s) * φ1'' (x 1) * η (x 2) +
              φ0 (x 0) * Real.sin (x 0 / s) * φ1 (x 1) * (η'' (x 2) - 2 * s⁻¹ * η' (x 2))) := by
          ring
        rw [hcancel, abs_mul, abs_of_pos (mul_pos hCsc_pos (Real.exp_pos _))]
        refine mul_le_mul_of_nonneg_left ?_ (mul_pos hCsc_pos (Real.exp_pos _)).le
        have t1 : |(φ0'' (x 0) * Real.sin (x 0 / s) +
            2 * s⁻¹ * φ0' (x 0) * Real.cos (x 0 / s)) * φ1 (x 1) * η (x 2)| ≤
            30 * a⁻¹ ^ 2 + 12 * a⁻¹ * s⁻¹ := by
          rw [abs_mul, abs_mul, abs_of_nonneg hφ1b.1, abs_of_nonneg hηb.1]
          have h1 : |φ0'' (x 0) * Real.sin (x 0 / s) +
              2 * s⁻¹ * φ0' (x 0) * Real.cos (x 0 / s)| ≤
              30 * a⁻¹ ^ 2 + 12 * a⁻¹ * s⁻¹ := by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]
              exact hmul1 (abs_nonneg _) hφ0''b (abs_nonneg _) hsin
            · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_pos (inv_pos.mpr hs)]
              exact hmul1 (by positivity) h2s_φ0' (abs_nonneg _) hcos
          exact hmul1 (mul_nonneg (abs_nonneg _) hφ1b.1)
            (hmul1 (abs_nonneg _) h1 hφ1b.1 hφ1b.2) hηb.1 hηb.2
        have t2 : |φ0 (x 0) * Real.sin (x 0 / s) * φ1'' (x 1) * η (x 2)| ≤ 30 * a⁻¹ ^ 2 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hφ0b.1, abs_of_nonneg hηb.1]
          have h1 := hprod1 hφ0b.1 hφ0b.2 (abs_nonneg _) hsin
          exact hmul1 (mul_nonneg h0s_nn (abs_nonneg _))
            (hmul1_left h0s_nn h1 (abs_nonneg _) hφ1''b) hηb.1 hηb.2
        have t3 : |φ0 (x 0) * Real.sin (x 0 / s) * φ1 (x 1) *
            (η'' (x 2) - 2 * s⁻¹ * η' (x 2))| ≤
            30 * r₀⁻¹ ^ 2 + 12 * (x 2 + L / 2) * r₀⁻¹ ^ 2 * s⁻¹ := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hφ0b.1, abs_of_nonneg hφ1b.1]
          have h1 := hprod1 h0s_nn (hprod1 hφ0b.1 hφ0b.2 (abs_nonneg _) hsin) hφ1b.1 hφ1b.2
          have h2 : |η'' (x 2) - 2 * s⁻¹ * η' (x 2)| ≤
              30 * r₀⁻¹ ^ 2 + 12 * (x 2 + L / 2) * r₀⁻¹ ^ 2 * s⁻¹ := by
            refine (abs_sub _ _).trans (add_le_add hη''b ?_)
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos (inv_pos.mpr hs)]
            exact h2s_η'
          exact hmul1_left h0s1_nn h1 (abs_nonneg _) h2
        refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
        linarith only [t1, t2, t3]
    have hgw_bd : |∑ k : Fin 3, gradVec γ x k * gradVec w x k| ≤
        M₁ * (C_sc * Real.exp (-(x 2 + L / 2) / s) * (12 * a⁻¹ + 2 * s⁻¹ + 6 * r₀⁻¹)) := by
      have hg0 : |gradVec w x 0| ≤ C_sc * Real.exp (-(x 2 + L / 2) / s) * (6 * a⁻¹ + s⁻¹) := by
        rcases hw_or with rfl | rfl
        · rw [(hgw_c x).1]; dsimp only [f0c', f2e]
          have heq : C_sc * (φ0' (x 0) * Real.cos (x 0 / s) - s⁻¹ * φ0 (x 0) * Real.sin (x 0 / s))
              * φ1 (x 1) * (η (x 2) * Real.exp (-(x 2 + L / 2) / s)) =
            (C_sc * Real.exp (-(x 2 + L / 2) / s)) *
              ((φ0' (x 0) * Real.cos (x 0 / s) - s⁻¹ * φ0 (x 0) * Real.sin (x 0 / s)) *
                φ1 (x 1) * η (x 2)) := by ring
          rw [heq, abs_mul, abs_of_pos (mul_pos hCsc_pos (Real.exp_pos _))]
          refine mul_le_mul_of_nonneg_left ?_ (mul_pos hCsc_pos (Real.exp_pos _)).le
          rw [abs_mul, abs_mul, abs_of_nonneg hφ1b.1, abs_of_nonneg hηb.1]
          have h1 : |φ0' (x 0) * Real.cos (x 0 / s) - s⁻¹ * φ0 (x 0) * Real.sin (x 0 / s)| ≤
              6 * a⁻¹ + s⁻¹ := by
            refine (abs_sub _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]; exact hmul1 (abs_nonneg _) hφ0'b (abs_nonneg _) hcos
            · rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hs), abs_of_nonneg hφ0b.1]
              exact hmul1 hsi_φ0_nn (hmul1 hsi_pos le_rfl hφ0b.1 hφ0b.2) (abs_nonneg _) hsin
          exact hmul1 (mul_nonneg (abs_nonneg _) hφ1b.1)
            (hmul1 (abs_nonneg _) h1 hφ1b.1 hφ1b.2) hηb.1 hηb.2
        · rw [(hgw_s x).1]; dsimp only [f0s', f2e]
          have heq : C_sc * (φ0' (x 0) * Real.sin (x 0 / s) + s⁻¹ * φ0 (x 0) * Real.cos (x 0 / s))
              * φ1 (x 1) * (η (x 2) * Real.exp (-(x 2 + L / 2) / s)) =
            (C_sc * Real.exp (-(x 2 + L / 2) / s)) *
              ((φ0' (x 0) * Real.sin (x 0 / s) + s⁻¹ * φ0 (x 0) * Real.cos (x 0 / s)) *
                φ1 (x 1) * η (x 2)) := by ring
          rw [heq, abs_mul, abs_of_pos (mul_pos hCsc_pos (Real.exp_pos _))]
          refine mul_le_mul_of_nonneg_left ?_ (mul_pos hCsc_pos (Real.exp_pos _)).le
          rw [abs_mul, abs_mul, abs_of_nonneg hφ1b.1, abs_of_nonneg hηb.1]
          have h1 : |φ0' (x 0) * Real.sin (x 0 / s) + s⁻¹ * φ0 (x 0) * Real.cos (x 0 / s)| ≤
              6 * a⁻¹ + s⁻¹ := by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]; exact hmul1 (abs_nonneg _) hφ0'b (abs_nonneg _) hsin
            · rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hs), abs_of_nonneg hφ0b.1]
              exact hmul1 hsi_φ0_nn (hmul1 hsi_pos le_rfl hφ0b.1 hφ0b.2) (abs_nonneg _) hcos
          exact hmul1 (mul_nonneg (abs_nonneg _) hφ1b.1)
            (hmul1 (abs_nonneg _) h1 hφ1b.1 hφ1b.2) hηb.1 hηb.2
      have hg1 : |gradVec w x 1| ≤ C_sc * Real.exp (-(x 2 + L / 2) / s) * (6 * a⁻¹) := by
        rcases hw_or with rfl | rfl
        · rw [(hgw_c x).2.1]; dsimp only [f0c, f2e]
          have heq : C_sc * (φ0 (x 0) * Real.cos (x 0 / s)) * φ1' (x 1) *
              (η (x 2) * Real.exp (-(x 2 + L / 2) / s)) =
            (C_sc * Real.exp (-(x 2 + L / 2) / s)) *
              (φ0 (x 0) * Real.cos (x 0 / s) * φ1' (x 1) * η (x 2)) := by ring
          rw [heq, abs_mul, abs_of_pos (mul_pos hCsc_pos (Real.exp_pos _))]
          refine mul_le_mul_of_nonneg_left ?_ (mul_pos hCsc_pos (Real.exp_pos _)).le
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hφ0b.1, abs_of_nonneg hηb.1]
          have h1 := hprod1 hφ0b.1 hφ0b.2 (abs_nonneg _) hcos
          exact hmul1 (mul_nonneg h0c_nn (abs_nonneg _))
            (hmul1_left h0c_nn h1 (abs_nonneg _) hφ1'b) hηb.1 hηb.2
        · rw [(hgw_s x).2.1]; dsimp only [f0s, f2e]
          have heq : C_sc * (φ0 (x 0) * Real.sin (x 0 / s)) * φ1' (x 1) *
              (η (x 2) * Real.exp (-(x 2 + L / 2) / s)) =
            (C_sc * Real.exp (-(x 2 + L / 2) / s)) *
              (φ0 (x 0) * Real.sin (x 0 / s) * φ1' (x 1) * η (x 2)) := by ring
          rw [heq, abs_mul, abs_of_pos (mul_pos hCsc_pos (Real.exp_pos _))]
          refine mul_le_mul_of_nonneg_left ?_ (mul_pos hCsc_pos (Real.exp_pos _)).le
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hφ0b.1, abs_of_nonneg hηb.1]
          have h1 := hprod1 hφ0b.1 hφ0b.2 (abs_nonneg _) hsin
          exact hmul1 (mul_nonneg h0s_nn (abs_nonneg _))
            (hmul1_left h0s_nn h1 (abs_nonneg _) hφ1'b) hηb.1 hηb.2
      have hg2 : |gradVec w x 2| ≤ C_sc * Real.exp (-(x 2 + L / 2) / s) * (6 * r₀⁻¹ + s⁻¹) := by
        rcases hw_or with rfl | rfl
        · rw [(hgw_c x).2.2]; dsimp only [f0c, f2e']
          have heq : C_sc * (φ0 (x 0) * Real.cos (x 0 / s)) * φ1 (x 1) *
              ((η' (x 2) - s⁻¹ * η (x 2)) * Real.exp (-(x 2 + L / 2) / s)) =
            (C_sc * Real.exp (-(x 2 + L / 2) / s)) *
              (φ0 (x 0) * Real.cos (x 0 / s) * φ1 (x 1) * (η' (x 2) - s⁻¹ * η (x 2))) := by
            ring
          rw [heq, abs_mul, abs_of_pos (mul_pos hCsc_pos (Real.exp_pos _))]
          refine mul_le_mul_of_nonneg_left ?_ (mul_pos hCsc_pos (Real.exp_pos _)).le
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hφ0b.1, abs_of_nonneg hφ1b.1]
          have h1 := hprod1 h0c_nn (hprod1 hφ0b.1 hφ0b.2 (abs_nonneg _) hcos) hφ1b.1 hφ1b.2
          have h2 : |η' (x 2) - s⁻¹ * η (x 2)| ≤ 6 * r₀⁻¹ + s⁻¹ := by
            refine (abs_sub _ _).trans (add_le_add hη'b ?_)
            rw [abs_mul, abs_of_pos (inv_pos.mpr hs), abs_of_nonneg hηb.1]
            exact hmul1 hsi_pos le_rfl hηb.1 hηb.2
          exact hmul1_left h0c1_nn h1 (abs_nonneg _) h2
        · rw [(hgw_s x).2.2]; dsimp only [f0s, f2e']
          have heq : C_sc * (φ0 (x 0) * Real.sin (x 0 / s)) * φ1 (x 1) *
              ((η' (x 2) - s⁻¹ * η (x 2)) * Real.exp (-(x 2 + L / 2) / s)) =
            (C_sc * Real.exp (-(x 2 + L / 2) / s)) *
              (φ0 (x 0) * Real.sin (x 0 / s) * φ1 (x 1) * (η' (x 2) - s⁻¹ * η (x 2))) := by
            ring
          rw [heq, abs_mul, abs_of_pos (mul_pos hCsc_pos (Real.exp_pos _))]
          refine mul_le_mul_of_nonneg_left ?_ (mul_pos hCsc_pos (Real.exp_pos _)).le
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hφ0b.1, abs_of_nonneg hφ1b.1]
          have h1 := hprod1 h0s_nn (hprod1 hφ0b.1 hφ0b.2 (abs_nonneg _) hsin) hφ1b.1 hφ1b.2
          have h2 : |η' (x 2) - s⁻¹ * η (x 2)| ≤ 6 * r₀⁻¹ + s⁻¹ := by
            refine (abs_sub _ _).trans (add_le_add hη'b ?_)
            rw [abs_mul, abs_of_pos (inv_pos.mpr hs), abs_of_nonneg hηb.1]
            exact hmul1 hsi_pos le_rfl hηb.1 hηb.2
          exact hmul1_left h0s1_nn h1 (abs_nonneg _) h2
      calc |∑ k : Fin 3, gradVec γ x k * gradVec w x k|
          ≤ ∑ k : Fin 3, |gradVec γ x k * gradVec w x k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin 3, M₁ * |gradVec w x k| := Finset.sum_le_sum fun k _ => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hgrad_bd x hx_cl k) (abs_nonneg _)
        _ = M₁ * (|gradVec w x 0| + |gradVec w x 1| + |gradVec w x 2|) := by
            rw [← Finset.mul_sum, Fin.sum_univ_three]
        _ ≤ M₁ * (C_sc * Real.exp (-(x 2 + L / 2) / s) * (12 * a⁻¹ + 2 * s⁻¹ + 6 * r₀⁻¹)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hg0, hg1, hg2]) hM₁
    dsimp only [F_src]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (lt_of_lt_of_le hc_min (hbnd x).1)]
    have h1 := mul_le_mul (hbnd x).2 hlap_bd (abs_nonneg _) hCpos.le
    linarith only [h1, hgw_bd]
  · intro x _ hdisj
    dsimp only [F_src]
    rcases hdisj with h0 | h1
    · obtain ⟨hz0, hz0', hz0''⟩ := hsupp_0 (x 0) h0
      rcases hw_or with rfl | rfl
      · rw [hlap_c x, Fin.sum_univ_three, (hgw_c x).1, (hgw_c x).2.1, (hgw_c x).2.2]
        dsimp only [f0c, f0c', f0c'']; rw [hz0, hz0', hz0'']; ring
      · rw [hlap_s x, Fin.sum_univ_three, (hgw_s x).1, (hgw_s x).2.1, (hgw_s x).2.2]
        dsimp only [f0s, f0s', f0s'']; rw [hz0, hz0', hz0'']; ring
    · obtain ⟨hz1, hz1', hz1''⟩ := hsupp_1 (x 1) h1
      rcases hw_or with rfl | rfl
      · rw [hlap_c x, Fin.sum_univ_three, (hgw_c x).1, (hgw_c x).2.1, (hgw_c x).2.2]
        rw [hz1, hz1', hz1'']; ring
      · rw [hlap_s x, Fin.sum_univ_three, (hgw_s x).1, (hgw_s x).2.1, (hgw_s x).2.2]
        rw [hz1, hz1', hz1'']; ring

/-- **Weighted `H¹` Residual Bound for `normProbeCos` and `normProbeSin`:**
For any `C¹` uniformly elliptic `γ` (`c_min ≤ γ ≤ C_max`, `|∇γ| ≤ M₁` on `closedBox3 L`), the
Dirichlet lift residual `r = u - W` satisfies `‖∇r‖_{L²(Q_L)} ≤ K_res * s^{2/3}` with ZERO second
derivatives on `γ`. -/
private lemma normProbe_res_bound {L c_min C_max M₁ s : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hM₁ : 0 ≤ M₁) (hs : 0 < s) (hs1 : s ≤ 1)
    {x₀ : R2} (ha_x0 : |x₀ 0| + s ^ (1 / 3 : ℝ) < L / 2)
    (ha_x1 : |x₀ 1| + s ^ (1 / 3 : ℝ) < L / 2)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hgrad_bd : ∀ x ∈ closedBox3 L, ∀ k : Fin 3, |gradVec γ x k| ≤ M₁)
    {w : R3 → ℝ} (hw_or : w = normProbeCos L x₀ s ∨ w = normProbeSin L x₀ s)
    (hw : ContDiff ℝ 2 w) :
    let r₀ := L / 2
    let K_res := (2 * C_max * (240 + 48 / r₀ + 120 / r₀ ^ 2) + 24 * M₁ * (2 + 1 / r₀)) *
      Real.sqrt 8 / c_min
    Real.sqrt (h1GradNormSq L
      (weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ.continuous)
        (isAnisoElliptic_isoMat3 hbnd) (embH1 L hL w (hw.of_le (by norm_num))) -
       embH1 L hL w (hw.of_le (by norm_num)))) ≤ K_res * s ^ (2 / 3 : ℝ) := by
  intro r₀ K_res
  have hr₀ : 0 < r₀ := by positivity
  have hCpos : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd 0).1.trans (hbnd 0).2)
  set a : ℝ := s ^ (1 / 3 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hs _
  have ha1 : a ≤ 1 := Real.rpow_le_one hs.le hs1 (by norm_num)
  have hs_le_a : s ≤ a := by
    calc s = s ^ (1 : ℝ) := (Real.rpow_one s).symm
      _ ≤ s ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hs hs1 (by norm_num)
  set C_sc : ℝ := a⁻¹ * Real.sqrt s
  have hCsc_pos : 0 < C_sc := by positivity
  set K_src : ℝ := (2 * C_max * (240 + 48 / r₀ + 120 / r₀ ^ 2) + 24 * M₁ * (2 + 1 / r₀)) *
    Real.sqrt 8
  have hKsrc_nn : 0 ≤ K_src := by positivity
  have hap := h1_c1_weighted_apriori_est hL hc_min hs hγ hbnd hw
  set F_src : R3 → ℝ := fun x =>
    γ x * (∑ k : Fin 3, gradVec (fun y => gradVec w y k) x k) +
      ∑ k : Fin 3, gradVec γ x k * gradVec w x k
  obtain ⟨hF_pt, hF_zero_raw⟩ :=
    normProbe_source_pointwise_bound hL hc_min hM₁ hs hγ hbnd hgrad_bd hw_or
  have hF_integrand_c : Continuous (fun x => Real.exp ((x 2 + L / 2) / s) * (F_src x) ^ 2) := by
    have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
    have hgw_c1 : ∀ k : Fin 3, ContDiff ℝ 1 (fun y => gradVec w y k) := fun k => by
      have hfd := hw.fderiv_right (m := 1) (by norm_num)
      exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).contDiff).comp hfd
    have hF_c : Continuous F_src :=
      (hγ.continuous.mul (continuous_finsetSum Finset.univ fun k _ =>
        continuous_gradVec_coord_h1 (hgw_c1 k) k)).add
      (continuous_finsetSum Finset.univ fun k _ =>
        (continuous_gradVec_coord_h1 hγ k).mul (continuous_gradVec_coord_h1 hw1 k))
    exact (Real.continuous_exp.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const).div_const
        s)).mul (hF_c.pow 2)
  have hsrc_int : ∫ x in boxSetND b3 L, Real.exp ((x 2 + L / 2) / s) * (F_src x) ^ 2 ≤
      K_src ^ 2 * s ^ (-2 / 3 : ℝ) := by
    have h1_le_ai : 1 ≤ a⁻¹ := one_le_inv₀ ha |>.mpr ha1
    have h1_le_si : 1 ≤ s⁻¹ := one_le_inv₀ hs |>.mpr hs1
    have hai_le_si : a⁻¹ ≤ s⁻¹ := (inv_le_inv₀ ha hs).mpr hs_le_a
    have hai2_le : a⁻¹ ^ 2 ≤ a⁻¹ * s⁻¹ := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hai_le_si (inv_pos.mpr ha).le
    have h1_le_aisi : 1 ≤ a⁻¹ * s⁻¹ :=
      (mul_le_mul h1_le_ai h1_le_si zero_le_one (by positivity)).trans_eq' (one_mul 1)
    have hai_le_aisi : a⁻¹ ≤ a⁻¹ * s⁻¹ :=
      (mul_le_mul_of_nonneg_left h1_le_si (inv_pos.mpr ha).le).trans_eq' (mul_one _)
    have hsi_le_aisi : s⁻¹ ≤ a⁻¹ * s⁻¹ :=
      (mul_le_mul_of_nonneg_right h1_le_ai (inv_pos.mpr hs).le).trans_eq' (one_mul _)
    set A₁ : ℝ := C_max * (72 + 30 * r₀⁻¹ ^ 2) + M₁ * (14 + 6 * r₀⁻¹)
    set A₂ : ℝ := 12 * C_max * r₀⁻¹ ^ 2
    have hA₁_nn : 0 ≤ A₁ := by positivity
    have hA₂_nn : 0 ≤ A₂ := by positivity
    have hF_sq_bd : ∀ x ∈ boxSetND b3 L, |x 0 - x₀ 0| ≤ a → |x 1 - x₀ 1| ≤ a →
        Real.exp ((x 2 + L / 2) / s) * (F_src x) ^ 2 ≤
          (2 * C_sc ^ 2 * A₁ ^ 2 * (a⁻¹ * s⁻¹) ^ 2 * Real.exp (-(x 2 + L / 2) / s) +
           2 * C_sc ^ 2 * A₂ ^ 2 * s⁻¹ ^ 2 * ((x 2 + L / 2) ^ 2 *
             Real.exp (-(x 2 + L / 2) / s))) := by
      intro x hx h0 h1
      have hlin : C_max * (60 * a⁻¹ ^ 2 + 12 * a⁻¹ * s⁻¹ + 30 * r₀⁻¹ ^ 2 +
            12 * (x 2 + L / 2) * r₀⁻¹ ^ 2 * s⁻¹) +
          M₁ * (12 * a⁻¹ + 2 * s⁻¹ + 6 * r₀⁻¹) ≤
          A₁ * (a⁻¹ * s⁻¹) + A₂ * ((x 2 + L / 2) * s⁻¹) := by
        have h1' : 60 * a⁻¹ ^ 2 + 12 * a⁻¹ * s⁻¹ + 30 * r₀⁻¹ ^ 2 ≤
            (72 + 30 * r₀⁻¹ ^ 2) * (a⁻¹ * s⁻¹) := by
          have hr30 := mul_le_mul_of_nonneg_left h1_le_aisi
            (by positivity : 0 ≤ 30 * r₀⁻¹ ^ 2)
          linarith only [hai2_le, hr30]
        have h2' : 12 * a⁻¹ + 2 * s⁻¹ + 6 * r₀⁻¹ ≤ (14 + 6 * r₀⁻¹) * (a⁻¹ * s⁻¹) := by
          have hr6 := mul_le_mul_of_nonneg_left h1_le_aisi (by positivity : 0 ≤ 6 * r₀⁻¹)
          linarith only [hai_le_aisi, hsi_le_aisi, hr6]
        have hC1 := mul_le_mul_of_nonneg_left h1' hCpos.le
        have hM2 := mul_le_mul_of_nonneg_left h2' hM₁
        have hA1 : A₁ = C_max * (72 + 30 * r₀⁻¹ ^ 2) + M₁ * (14 + 6 * r₀⁻¹) := rfl
        have hA2 : A₂ = 12 * C_max * r₀⁻¹ ^ 2 := rfl
        rw [hA1, hA2]
        linarith only [hC1, hM2]
      have hF1 := (hF_pt x hx h0 h1).trans
        (mul_le_mul_of_nonneg_left hlin (mul_pos hCsc_pos (Real.exp_pos _)).le)
      have hF2 : (F_src x) ^ 2 ≤
          (C_sc * Real.exp (-(x 2 + L / 2) / s)) ^ 2 *
            (2 * (A₁ * (a⁻¹ * s⁻¹)) ^ 2 + 2 * (A₂ * ((x 2 + L / 2) * s⁻¹)) ^ 2) := by
        rw [← sq_abs (F_src x)]
        calc |F_src x| ^ 2 ≤ (C_sc * Real.exp (-(x 2 + L / 2) / s) *
                (A₁ * (a⁻¹ * s⁻¹) + A₂ * ((x 2 + L / 2) * s⁻¹))) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hF1 2
          _ = (C_sc * Real.exp (-(x 2 + L / 2) / s)) ^ 2 *
                (A₁ * (a⁻¹ * s⁻¹) + A₂ * ((x 2 + L / 2) * s⁻¹)) ^ 2 := mul_pow _ _ 2
          _ ≤ _ := mul_le_mul_of_nonneg_left
                (by linarith only [sq_nonneg (A₁ * (a⁻¹ * s⁻¹) - A₂ * ((x 2 + L / 2) * s⁻¹))])
                (sq_nonneg _)
      have hexp_c : Real.exp ((x 2 + L / 2) / s) * Real.exp (-(x 2 + L / 2) / s) ^ 2 =
          Real.exp (-(x 2 + L / 2) / s) := by
        rw [sq, ← mul_assoc, ← Real.exp_add,
          show (x 2 + L / 2) / s + -(x 2 + L / 2) / s = 0 by ring, Real.exp_zero, one_mul]
      have hmul := mul_le_mul_of_nonneg_left hF2 (Real.exp_pos ((x 2 + L / 2) / s)).le
      calc Real.exp ((x 2 + L / 2) / s) * (F_src x) ^ 2
          ≤ (Real.exp ((x 2 + L / 2) / s) * Real.exp (-(x 2 + L / 2) / s) ^ 2) *
              (C_sc ^ 2 * (2 * (A₁ * (a⁻¹ * s⁻¹)) ^ 2 +
                2 * (A₂ * ((x 2 + L / 2) * s⁻¹)) ^ 2)) := by
            rw [mul_pow] at hmul
            exact hmul.trans_eq (by ring)
        _ = _ := by rw [hexp_c]; ring
    have hF_zero : ∀ x ∈ boxSetND b3 L, (a ≤ |x 0 - x₀ 0| ∨ a ≤ |x 1 - x₀ 1|) →
        Real.exp ((x 2 + L / 2) / s) * (F_src x) ^ 2 = 0 := fun x hx hdisj => by
      have h0 : F_src x = 0 := hF_zero_raw x hx hdisj
      rw [h0]; ring
    let g_src : ℝ → ℝ := fun t =>
      2 * C_sc ^ 2 * A₁ ^ 2 * (a⁻¹ * s⁻¹) ^ 2 * Real.exp (-t / s) +
      2 * C_sc ^ 2 * A₂ ^ 2 * s⁻¹ ^ 2 * (t ^ 2 * Real.exp (-t / s))
    have hg_src_c : Continuous g_src :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_neg.div_const s))).add
      (continuous_const.mul ((continuous_pow 2).mul
        (Real.continuous_exp.comp (continuous_neg.div_const s))))
    have hbox := normProbe_int_box_strip hL ha ha_x0 ha_x1 hF_integrand_c hg_src_c
      hF_sq_bd hF_zero (fun t _ => by dsimp only [g_src]; positivity)
    have hi1 : IntervalIntegrable (fun t : ℝ => Real.exp (-t / s)) volume 0 L :=
      (Real.continuous_exp.comp (continuous_neg.div_const s)).intervalIntegrable 0 L
    have hi2 : IntervalIntegrable (fun t : ℝ => t ^ 2 * Real.exp (-t / s)) volume 0 L :=
      ((continuous_pow 2).mul
        (Real.continuous_exp.comp (continuous_neg.div_const s))).intervalIntegrable 0 L
    have hg_int : ∫ t in (0 : ℝ)..L, g_src t ≤
        2 * C_sc ^ 2 * A₁ ^ 2 * (a⁻¹ * s⁻¹) ^ 2 * s +
        4 * C_sc ^ 2 * A₂ ^ 2 * s⁻¹ ^ 2 * s ^ 3 := by
      dsimp only [g_src]
      rw [intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hb0 : ∫ t in (0 : ℝ)..L, Real.exp (-t / s) ≤ s := by
        have h := integral_pow_mul_exp_neg_le 0 (by positivity : 0 < 1 / s) hL.le
        have heq : (fun t : ℝ => t ^ 0 * Real.exp (-(1 / s) * t)) =
            fun t => Real.exp (-t / s) := funext fun t => by rw [pow_zero, one_mul]; congr 1; ring
        rw [heq] at h
        simpa [Nat.factorial] using h
      have hb2 : ∫ t in (0 : ℝ)..L, t ^ 2 * Real.exp (-t / s) ≤ 2 * s ^ 3 := by
        have h := integral_pow_mul_exp_neg_le 2 (by positivity : 0 < 1 / s) hL.le
        have heq : (fun t : ℝ => t ^ 2 * Real.exp (-(1 / s) * t)) =
            fun t => t ^ 2 * Real.exp (-t / s) := funext fun t => by congr 2; ring
        rw [heq] at h
        have hR : (Nat.factorial 2 : ℝ) / (1 / s) ^ (2 + 1) = 2 * s ^ 3 := by
          simp [Nat.factorial]
        rwa [hR] at h
      have h1 := mul_le_mul_of_nonneg_left hb0
        (by positivity : 0 ≤ 2 * C_sc ^ 2 * A₁ ^ 2 * (a⁻¹ * s⁻¹) ^ 2)
      have h2 := mul_le_mul_of_nonneg_left hb2
        (by positivity : 0 ≤ 2 * C_sc ^ 2 * A₂ ^ 2 * s⁻¹ ^ 2)
      linarith only [h1, h2]
    have hcalc : 4 * a ^ 2 * (2 * C_sc ^ 2 * A₁ ^ 2 * (a⁻¹ * s⁻¹) ^ 2 * s +
        4 * C_sc ^ 2 * A₂ ^ 2 * s⁻¹ ^ 2 * s ^ 3) ≤ K_src ^ 2 * s ^ (-2 / 3 : ℝ) := by
      have ha2 : a⁻¹ ^ 2 = s ^ (-2 / 3 : ℝ) := by
        dsimp only [a]
        rw [← Real.rpow_neg hs.le, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hs.le]
        congr 1; norm_num
      have hCsc2 : C_sc ^ 2 = a⁻¹ ^ 2 * s := by
        dsimp only [C_sc]; rw [mul_pow, Real.sq_sqrt hs.le]
      have ha2c : a ^ 2 * a⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ ha.ne', one_pow]
      have hs2c : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
      have h1 : 4 * a ^ 2 * (2 * C_sc ^ 2 * A₁ ^ 2 * (a⁻¹ * s⁻¹) ^ 2 * s) =
          8 * A₁ ^ 2 * s ^ (-2 / 3 : ℝ) := by
        rw [hCsc2, ← ha2, mul_pow]
        calc 4 * a ^ 2 * (2 * (a⁻¹ ^ 2 * s) * A₁ ^ 2 * (a⁻¹ ^ 2 * s⁻¹ ^ 2) * s)
            = 8 * A₁ ^ 2 * a⁻¹ ^ 2 * (a ^ 2 * a⁻¹ ^ 2) * (s * s⁻¹) ^ 2 := by ring
          _ = 8 * A₁ ^ 2 * a⁻¹ ^ 2 := by rw [ha2c, hs2c]; ring
      have h2 : 4 * a ^ 2 * (4 * C_sc ^ 2 * A₂ ^ 2 * s⁻¹ ^ 2 * s ^ 3) =
          16 * A₂ ^ 2 * s ^ 2 := by
        rw [hCsc2]
        calc 4 * a ^ 2 * (4 * (a⁻¹ ^ 2 * s) * A₂ ^ 2 * s⁻¹ ^ 2 * s ^ 3)
            = 16 * A₂ ^ 2 * s ^ 2 * (a ^ 2 * a⁻¹ ^ 2) * (s * s⁻¹) ^ 2 := by ring
          _ = 16 * A₂ ^ 2 * s ^ 2 := by rw [ha2c, hs2c]; ring
      have hs2_le : s ^ 2 ≤ s ^ (-2 / 3 : ℝ) := by
        calc s ^ 2 ≤ 1 := by nlinarith only [hs, hs1]
          _ ≤ s ^ (-2 / 3 : ℝ) := by rw [← ha2]; nlinarith only [h1_le_ai]
      have hA_le : 8 * A₁ ^ 2 + 16 * A₂ ^ 2 ≤ K_src ^ 2 := by
        have hK2 : K_src ^ 2 =
            8 * (2 * C_max * (240 + 48 / r₀ + 120 / r₀ ^ 2) + 24 * M₁ * (2 + 1 / r₀)) ^ 2 := by
          dsimp only [K_src]; rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
        rw [hK2]
        have hA1A2 : A₁ + 2 * A₂ ≤
            2 * C_max * (240 + 48 / r₀ + 120 / r₀ ^ 2) + 24 * M₁ * (2 + 1 / r₀) := by
          dsimp only [A₁, A₂]
          have hr1 : r₀⁻¹ = 1 / r₀ := (one_div r₀).symm
          have hr2 : r₀⁻¹ ^ 2 = 1 / r₀ ^ 2 := by rw [hr1, div_pow, one_pow]
          rw [hr2, hr1, show 48 / r₀ = 48 * (1 / r₀) by ring,
            show 120 / r₀ ^ 2 = 120 * (1 / r₀ ^ 2) by ring]
          have h1r0 : 0 ≤ 1 / r₀ := (div_pos one_pos hr₀).le
          have h1r02 : 0 ≤ 1 / r₀ ^ 2 := (div_pos one_pos (sq_pos_of_pos hr₀)).le
          nlinarith only [hCpos, hM₁, h1r0, h1r02]
        have hsq : (A₁ + 2 * A₂) ^ 2 ≤
            (2 * C_max * (240 + 48 / r₀ + 120 / r₀ ^ 2) + 24 * M₁ * (2 + 1 / r₀)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hA1A2 2
        nlinarith only [hsq, hA₁_nn, hA₂_nn]
      rw [mul_add, h1, h2]
      have h3 : 16 * A₂ ^ 2 * s ^ 2 ≤ 16 * A₂ ^ 2 * s ^ (-2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hs2_le (by positivity)
      have h4 := mul_le_mul_of_nonneg_right hA_le (Real.rpow_nonneg hs.le (-2 / 3 : ℝ))
      linarith only [h3, h4]
    exact hbox.trans ((mul_le_mul_of_nonneg_left hg_int (by positivity)).trans hcalc)
  have hsqrt_src : Real.sqrt (∫ x in boxSetND b3 L, Real.exp ((x 2 + L / 2) / s) * (F_src x) ^ 2) ≤
      K_src * s ^ (-1 / 3 : ℝ) := by
    calc _ ≤ Real.sqrt (K_src ^ 2 * s ^ (-2 / 3 : ℝ)) := Real.sqrt_le_sqrt hsrc_int
      _ = Real.sqrt (K_src ^ 2) * Real.sqrt (s ^ (-2 / 3 : ℝ)) := Real.sqrt_mul (sq_nonneg _) _
      _ = K_src * s ^ (-1 / 3 : ℝ) := by
          rw [Real.sqrt_sq hKsrc_nn, Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le]
          congr 2; ring
  have hs_pow : s * s ^ (-1 / 3 : ℝ) = s ^ (2 / 3 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one s]
    rw [← Real.rpow_add hs]; congr 1; ring
  calc _ ≤ (s / c_min) * (K_src * s ^ (-1 / 3 : ℝ)) :=
        hap.trans (mul_le_mul_of_nonneg_left hsqrt_src (by positivity))
    _ = K_res * (s * s ^ (-1 / 3 : ℝ)) := by dsimp only [K_res, K_src]; ring
    _ = K_res * s ^ (2 / 3 : ℝ) := by rw [hs_pow]

/-- Weighted `L²` bound on `d · ∇w` for the localized harmonic exponential probes `wc, ws`,
assuming `|d(x)| ≤ 2 M₁ (x₂ + L / 2)` on `closedBox3 L`. -/
private lemma normProbe_d_grad_L2 {L M₁ s : ℝ} (hL : 0 < L) (hM₁ : 0 ≤ M₁)
    (hs : 0 < s) (hs1 : s ≤ 1)
    {x₀ : R2} (ha_x0 : |x₀ 0| + s ^ (1 / 3 : ℝ) < L / 2)
    (ha_x1 : |x₀ 1| + s ^ (1 / 3 : ℝ) < L / 2)
    {d : R3 → ℝ} (hd_c : Continuous d)
    (hd_lin : ∀ x ∈ closedBox3 L, |d x| ≤ 2 * M₁ * (x 2 + L / 2))
    {w : R3 → ℝ} (hw_or : w = normProbeCos L x₀ s ∨ w = normProbeSin L x₀ s) :
    Real.sqrt (∫ x in boxSetND b3 L, (d x) ^ 2 * ∑ k : Fin 3, (gradVec w x k) ^ 2) ≤
      2 * M₁ * Real.sqrt (64 * (2 + 1 / (L / 2)) ^ 2) * s := by
  set r₀ : ℝ := L / 2
  have hr₀ : 0 < r₀ := by positivity
  set a : ℝ := s ^ (1 / 3 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hs _
  set wc : R3 → ℝ := normProbeCos L x₀ s
  set ws : R3 → ℝ := normProbeSin L x₀ s
  have hwc_c1 : ContDiff ℝ 1 wc := (contDiff_normProbeCos L x₀ s).of_le (by norm_num)
  have hws_c1 : ContDiff ℝ 1 ws := (contDiff_normProbeSin L x₀ s).of_le (by norm_num)
  obtain ⟨_, hG_bd, hG_zero⟩ := normProbe_grad_sum_and_bound hL hs hs1 x₀
  let G : R3 → ℝ := fun x =>
    (∑ k : Fin 3, (gradVec wc x k) ^ 2) + (∑ k : Fin 3, (gradVec ws x k) ^ 2)
  have hw1 : ContDiff ℝ 1 w := by
    rcases hw_or with rfl | rfl
    · exact hwc_c1
    · exact hws_c1
  have hcont_l : Continuous (fun x => (d x) ^ 2 * ∑ k : Fin 3, (gradVec w x k) ^ 2) :=
    (hd_c.pow 2).mul (continuous_finsetSum Finset.univ fun k _ =>
      (continuous_gradVec_coord_h1 hw1 k).pow 2)
  have hpt_bd : ∀ x ∈ boxSetND b3 L, |x 0 - x₀ 0| ≤ a → |x 1 - x₀ 1| ≤ a →
      (d x) ^ 2 * ∑ k : Fin 3, (gradVec w x k) ^ 2 ≤
        (4 * M₁ ^ 2 * a⁻¹ ^ 2 * s⁻¹ * (64 * (2 + 1 / r₀) ^ 2)) *
          ((x 2 + L / 2) ^ 2 * Real.exp (-2 * (x 2 + L / 2) / s)) := by
    intro x hx _ _
    have hx_cl : x ∈ closedBox3 L := boxSetND_subset_closedBox3 L hx
    have hdx : (d x) ^ 2 ≤ 4 * M₁ ^ 2 * (x 2 + L / 2) ^ 2 := by
      rw [← sq_abs (d x)]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hd_lin x hx_cl) 2).trans_eq (by ring)
    have hgw_le_G : ∑ k : Fin 3, (gradVec w x k) ^ 2 ≤ G x := by
      dsimp only [G]
      rcases hw_or with rfl | rfl
      · linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ => sq_nonneg (gradVec ws x k)]
      · linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ => sq_nonneg (gradVec wc x k)]
    have hmul := mul_le_mul hdx (hgw_le_G.trans (hG_bd x))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    exact hmul.trans_eq (by dsimp only [a, r₀]; ring)
  have hzero_bd : ∀ x ∈ boxSetND b3 L, (a ≤ |x 0 - x₀ 0| ∨ a ≤ |x 1 - x₀ 1|) →
      (d x) ^ 2 * ∑ k : Fin 3, (gradVec w x k) ^ 2 = 0 := by
    intro x _ hdisj
    have hsum0 : ∑ k : Fin 3, (gradVec w x k) ^ 2 = 0 := by
      have h1 : 0 ≤ ∑ k : Fin 3, (gradVec w x k) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h2 : ∑ k : Fin 3, (gradVec w x k) ^ 2 ≤ G x := by
        dsimp only [G]
        rcases hw_or with rfl | rfl
        · linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ => sq_nonneg (gradVec ws x k)]
        · linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ => sq_nonneg (gradVec wc x k)]
      linarith [hG_zero x hdisj]
    rw [hsum0, mul_zero]
  let g_d : ℝ → ℝ := fun t =>
    (4 * M₁ ^ 2 * a⁻¹ ^ 2 * s⁻¹ * (64 * (2 + 1 / r₀) ^ 2)) * (t ^ 2 * Real.exp (-2 * t / s))
  have hg_d_c : Continuous g_d :=
    continuous_const.mul ((continuous_pow 2).mul
      (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const s)))
  have hbox := normProbe_int_box_strip hL ha ha_x0 ha_x1 hcont_l hg_d_c
    hpt_bd hzero_bd (fun t _ => by dsimp only [g_d]; positivity)
  have hb2 : ∫ t in (0 : ℝ)..L, t ^ 2 * Real.exp (-2 * t / s) ≤ s ^ 3 / 4 := by
    have h := integral_pow_mul_exp_neg_le 2 (by positivity : 0 < 2 / s) hL.le
    have heq : (fun t : ℝ => t ^ 2 * Real.exp (-(2 / s) * t)) =
        fun t => t ^ 2 * Real.exp (-2 * t / s) := funext fun t => by congr 2; ring
    rw [heq] at h
    have hR : (Nat.factorial 2 : ℝ) / (2 / s) ^ (2 + 1) = s ^ 3 / 4 := by
      simp [Nat.factorial]; field_simp [hs.ne']; ring
    rwa [hR] at h
  have hint_d : ∫ t in (0 : ℝ)..L, g_d t ≤
      (4 * M₁ ^ 2 * a⁻¹ ^ 2 * s⁻¹ * (64 * (2 + 1 / r₀) ^ 2)) * (s ^ 3 / 4) := by
    dsimp only [g_d]; rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb2 (by positivity)
  have hsq_tot : ∫ x in boxSetND b3 L, (d x) ^ 2 * ∑ k : Fin 3, (gradVec w x k) ^ 2 ≤
      (2 * M₁ * Real.sqrt (64 * (2 + 1 / r₀) ^ 2) * s) ^ 2 := by
    have h1 := hbox.trans (mul_le_mul_of_nonneg_left hint_d (by positivity))
    have hrhs : (2 * M₁ * Real.sqrt (64 * (2 + 1 / r₀) ^ 2) * s) ^ 2 =
        4 * M₁ ^ 2 * (64 * (2 + 1 / r₀) ^ 2) * s ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hlhs : 4 * a ^ 2 * (4 * M₁ ^ 2 * a⁻¹ ^ 2 * s⁻¹ *
        (64 * (2 + 1 / r₀) ^ 2) * (s ^ 3 / 4)) =
        4 * M₁ ^ 2 * (64 * (2 + 1 / r₀) ^ 2) * s ^ 2 := by
      field_simp [ha.ne', hs.ne']
    rw [hrhs]; linarith only [h1, hlhs]
  exact (Real.sqrt_le_sqrt hsq_tot).trans_eq (Real.sqrt_sq (by positivity))

/-- Main linear normal-derivative moment lower bound:
`∫_{Q_L} (x₂ + L/2) (|∇wc|² + |∇ws|²) dx ≥ (1 / 8) * (3 / 4)^18 * s`. -/
private lemma normProbe_main_term_lb {L s : ℝ} (hL : 0 < L) (hs : 0 < s) (hs1 : s ≤ 1)
    (hsL : s ≤ L / 8) {x₀ : R2} (ha_x0 : |x₀ 0| + s ^ (1 / 3 : ℝ) < L / 2)
    (ha_x1 : |x₀ 1| + s ^ (1 / 3 : ℝ) < L / 2) :
    (1 / 8 : ℝ) * (3 / 4 : ℝ) ^ 18 * s ≤
      ∫ x in boxSetND b3 L, (x 2 + L / 2) *
        ((∑ k : Fin 3, (gradVec (normProbeCos L x₀ s) x k) ^ 2) +
         (∑ k : Fin 3, (gradVec (normProbeSin L x₀ s) x k) ^ 2)) := by
  set r₀ : ℝ := L / 2
  have hr₀ : 0 < r₀ := by positivity
  set a : ℝ := s ^ (1 / 3 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hs _
  set wc : R3 → ℝ := normProbeCos L x₀ s
  set ws : R3 → ℝ := normProbeSin L x₀ s
  have hwc_c1 : ContDiff ℝ 1 wc := (contDiff_normProbeCos L x₀ s).of_le (by norm_num)
  have hws_c1 : ContDiff ℝ 1 ws := (contDiff_normProbeSin L x₀ s).of_le (by norm_num)
  obtain ⟨hgrad_sum, _, _⟩ := normProbe_grad_sum_and_bound hL hs hs1 x₀
  let G : R3 → ℝ := fun x =>
    (∑ k : Fin 3, (gradVec wc x k) ^ 2) + (∑ k : Fin 3, (gradVec ws x k) ^ 2)
  have hG_c : Continuous G :=
    (continuous_finsetSum Finset.univ fun k _ => (continuous_gradVec_coord_h1 hwc_c1 k).pow 2).add
    (continuous_finsetSum Finset.univ fun k _ => (continuous_gradVec_coord_h1 hws_c1 k).pow 2)
  let f0_sq : ℝ → ℝ := fun u => (polyBump1D ((u - x₀ 0) / a)) ^ 2
  let f1_sq : ℝ → ℝ := fun v => (polyBump1D ((v - x₀ 1) / a)) ^ 2
  let f2_t : ℝ → ℝ := fun w =>
    (w + L / 2) * (polyBump1D ((w + L / 2) / r₀)) ^ 2 * Real.exp (-2 * (w + L / 2) / s)
  have hf0_c : Continuous f0_sq :=
    (contDiff_polyBump1D.continuous.comp ((continuous_id.sub continuous_const).div_const a)).pow 2
  have hf1_c : Continuous f1_sq :=
    (contDiff_polyBump1D.continuous.comp ((continuous_id.sub continuous_const).div_const a)).pow 2
  have hf2_c : Continuous f2_t :=
    ((continuous_id.add continuous_const).mul
      ((contDiff_polyBump1D.continuous.comp
        ((continuous_id.add continuous_const).div_const r₀)).pow 2)).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_id.add continuous_const)).div_const s))
  have hpt_lb : ∀ x ∈ boxSetND b3 L,
      a⁻¹ ^ 2 * s⁻¹ * (f0_sq (x 0) * f1_sq (x 1) * f2_t (x 2)) ≤ (x 2 + L / 2) * G x := by
    intro x hx
    have ht0 : 0 ≤ x 2 + L / 2 := by linarith [(mem_boxSetND_b3_iff.mp hx 2).1]
    have hG_lb : a⁻¹ ^ 2 * s⁻¹ * Real.exp (-2 * (x 2 + L / 2) / s) *
        ((polyBump1D ((x 0 - x₀ 0) / a)) ^ 2 * (polyBump1D ((x 1 - x₀ 1) / a)) ^ 2 *
          (polyBump1D ((x 2 + L / 2) / r₀)) ^ 2) ≤ G x := by
      have hg_eq : G x = (s ^ (1 / 3 : ℝ))⁻¹ ^ 2 * s⁻¹ * Real.exp (-2 * (x 2 + L / 2) / s) *
          (((polyBump1D ((x 0 - x₀ 0) / s ^ (1 / 3 : ℝ))) ^ 2 +
            s ^ 2 * ((s ^ (1 / 3 : ℝ))⁻¹ * polyBump1D' ((x 0 - x₀ 0) / s ^ (1 / 3 : ℝ))) ^ 2) *
            (polyBump1D ((x 1 - x₀ 1) / s ^ (1 / 3 : ℝ))) ^ 2 *
            (polyBump1D ((x 2 + L / 2) / (L / 2))) ^ 2 +
           s ^ 2 * (polyBump1D ((x 0 - x₀ 0) / s ^ (1 / 3 : ℝ))) ^ 2 *
            ((s ^ (1 / 3 : ℝ))⁻¹ * polyBump1D' ((x 1 - x₀ 1) / s ^ (1 / 3 : ℝ))) ^ 2 *
            (polyBump1D ((x 2 + L / 2) / (L / 2))) ^ 2 +
           (polyBump1D ((x 0 - x₀ 0) / s ^ (1 / 3 : ℝ))) ^ 2 *
            (polyBump1D ((x 1 - x₀ 1) / s ^ (1 / 3 : ℝ))) ^ 2 *
            (polyBump1D ((x 2 + L / 2) / (L / 2)) -
              s * ((L / 2)⁻¹ * polyBump1D' ((x 2 + L / 2) / (L / 2)))) ^ 2) := hgrad_sum x
      rw [hg_eq]; dsimp only [a, r₀]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hnn1 : 0 ≤ s ^ 2 * ((s ^ (1 / 3 : ℝ))⁻¹ *
          polyBump1D' ((x 0 - x₀ 0) / s ^ (1 / 3 : ℝ))) ^ 2 *
          (polyBump1D ((x 1 - x₀ 1) / s ^ (1 / 3 : ℝ))) ^ 2 *
          (polyBump1D ((x 2 + L / 2) / (L / 2))) ^ 2 := by positivity
      have hnn2 : 0 ≤ s ^ 2 * (polyBump1D ((x 0 - x₀ 0) / s ^ (1 / 3 : ℝ))) ^ 2 *
          ((s ^ (1 / 3 : ℝ))⁻¹ * polyBump1D' ((x 1 - x₀ 1) / s ^ (1 / 3 : ℝ))) ^ 2 *
          (polyBump1D ((x 2 + L / 2) / (L / 2))) ^ 2 := by positivity
      have hnn3 : 0 ≤ (polyBump1D ((x 0 - x₀ 0) / s ^ (1 / 3 : ℝ))) ^ 2 *
          (polyBump1D ((x 1 - x₀ 1) / s ^ (1 / 3 : ℝ))) ^ 2 *
          (polyBump1D ((x 2 + L / 2) / (L / 2)) -
            s * ((L / 2)⁻¹ * polyBump1D' ((x 2 + L / 2) / (L / 2)))) ^ 2 := by positivity
      linarith only [hnn1, hnn2, hnn3]
    have hmul := mul_le_mul_of_nonneg_left hG_lb ht0
    exact (by dsimp only [f0_sq, f1_sq, f2_t]; ring :
      a⁻¹ ^ 2 * s⁻¹ * (f0_sq (x 0) * f1_sq (x 1) * f2_t (x 2)) =
        (x 2 + L / 2) * (a⁻¹ ^ 2 * s⁻¹ * Real.exp (-2 * (x 2 + L / 2) / s) *
          ((polyBump1D ((x 0 - x₀ 0) / a)) ^ 2 * (polyBump1D ((x 1 - x₀ 1) / a)) ^ 2 *
            (polyBump1D ((x 2 + L / 2) / r₀)) ^ 2))).trans_le hmul
  have hi_lb : IntegrableOn
      (fun x => a⁻¹ ^ 2 * s⁻¹ * (f0_sq (x 0) * f1_sq (x 1) * f2_t (x 2)))
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_real_3D L (continuous_const.mul
      (((hf0_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).mul
        (hf1_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
        (hf2_c.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)))
  have hi_J : IntegrableOn (fun x => (x 2 + L / 2) * G x) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_real_3D L
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const).mul hG_c)
  have hmono := setIntegral_mono_on hi_lb hi_J (measurableSet_boxSetND b3 L) hpt_lb
  rw [integral_const_mul, integral_boxSetND_sep3 hL f0_sq f1_sq f2_t] at hmono
  have ha_x0' : |x₀ 0| + a < L / 2 := ha_x0
  have ha_x1' : |x₀ 1| + a < L / 2 := ha_x1
  have hI0 : (3 / 4 : ℝ) ^ 6 * a ≤ ∫ u in (-L / 2)..(L / 2), f0_sq u := by
    have hl1 : -L / 2 ≤ x₀ 0 - a / 2 := by linarith [neg_abs_le (x₀ 0), ha_x0']
    have hl2 : x₀ 0 - a / 2 ≤ x₀ 0 + a / 2 := by linarith
    have hl3 : x₀ 0 + a / 2 ≤ L / 2 := by linarith [le_abs_self (x₀ 0), ha_x0']
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      (hf0_c.intervalIntegrable (μ := volume) (-L / 2) (x₀ 0 - a / 2))
      (hf0_c.intervalIntegrable (μ := volume) (x₀ 0 - a / 2) (L / 2))).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
      (hf0_c.intervalIntegrable (μ := volume) (x₀ 0 - a / 2) (x₀ 0 + a / 2))
      (hf0_c.intervalIntegrable (μ := volume) (x₀ 0 + a / 2) (L / 2))).symm
    have hnn1 : 0 ≤ ∫ u in (-L / 2)..(x₀ 0 - a / 2), f0_sq u :=
      intervalIntegral.integral_nonneg hl1 fun u _ => sq_nonneg _
    have hnn2 : 0 ≤ ∫ u in (x₀ 0 + a / 2)..(L / 2), f0_sq u :=
      intervalIntegral.integral_nonneg hl3 fun u _ => sq_nonneg _
    have hmid : (3 / 4 : ℝ) ^ 6 * a ≤ ∫ u in (x₀ 0 - a / 2)..(x₀ 0 + a / 2), f0_sq u := by
      have hpt : ∀ u ∈ Set.Icc (x₀ 0 - a / 2) (x₀ 0 + a / 2), (3 / 4 : ℝ) ^ 6 ≤ f0_sq u := by
        intro u hu
        have hab : |(u - x₀ 0) / a| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos ha, div_le_iff₀ ha, abs_le]
          exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hge := polyBump1D_ge_on_half hab
        dsimp only [f0_sq]
        have hpow := pow_le_pow_left₀ (by positivity) hge 2
        linarith [show ((3 / 4 : ℝ) ^ 3) ^ 2 = (3 / 4 : ℝ) ^ 6 by norm_num]
      have hm := intervalIntegral.integral_mono_on (μ := volume) hl2
        intervalIntegrable_const (hf0_c.intervalIntegrable _ _) hpt
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith
    linarith
  have hI1 : (3 / 4 : ℝ) ^ 6 * a ≤ ∫ v in (-L / 2)..(L / 2), f1_sq v := by
    have hl1 : -L / 2 ≤ x₀ 1 - a / 2 := by linarith [neg_abs_le (x₀ 1), ha_x1']
    have hl2 : x₀ 1 - a / 2 ≤ x₀ 1 + a / 2 := by linarith
    have hl3 : x₀ 1 + a / 2 ≤ L / 2 := by linarith [le_abs_self (x₀ 1), ha_x1']
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      (hf1_c.intervalIntegrable (μ := volume) (-L / 2) (x₀ 1 - a / 2))
      (hf1_c.intervalIntegrable (μ := volume) (x₀ 1 - a / 2) (L / 2))).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
      (hf1_c.intervalIntegrable (μ := volume) (x₀ 1 - a / 2) (x₀ 1 + a / 2))
      (hf1_c.intervalIntegrable (μ := volume) (x₀ 1 + a / 2) (L / 2))).symm
    have hnn1 : 0 ≤ ∫ v in (-L / 2)..(x₀ 1 - a / 2), f1_sq v :=
      intervalIntegral.integral_nonneg hl1 fun v _ => sq_nonneg _
    have hnn2 : 0 ≤ ∫ v in (x₀ 1 + a / 2)..(L / 2), f1_sq v :=
      intervalIntegral.integral_nonneg hl3 fun v _ => sq_nonneg _
    have hmid : (3 / 4 : ℝ) ^ 6 * a ≤ ∫ v in (x₀ 1 - a / 2)..(x₀ 1 + a / 2), f1_sq v := by
      have hpt : ∀ v ∈ Set.Icc (x₀ 1 - a / 2) (x₀ 1 + a / 2), (3 / 4 : ℝ) ^ 6 ≤ f1_sq v := by
        intro v hv
        have hab : |(v - x₀ 1) / a| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos ha, div_le_iff₀ ha, abs_le]
          exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
        have hge := polyBump1D_ge_on_half hab
        dsimp only [f1_sq]
        have hpow := pow_le_pow_left₀ (by positivity) hge 2
        linarith [show ((3 / 4 : ℝ) ^ 3) ^ 2 = (3 / 4 : ℝ) ^ 6 by norm_num]
      have hm := intervalIntegral.integral_mono_on (μ := volume) hl2
        intervalIntegrable_const (hf1_c.intervalIntegrable _ _) hpt
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith
    linarith
  have hI2 : (3 / 4 : ℝ) ^ 6 * (s ^ 2 / 8) ≤ ∫ w in (-L / 2)..(L / 2), f2_t w := by
    let g2 : ℝ → ℝ := fun t => t * (polyBump1D (t / r₀)) ^ 2 * Real.exp (-2 * t / s)
    have hg2_c : Continuous g2 :=
      (continuous_id.mul ((contDiff_polyBump1D.continuous.comp
        (continuous_id.div_const r₀)).pow 2)).mul
        (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const s))
    have hshift : ∫ w in (-L / 2)..(L / 2), f2_t w = ∫ t in (0 : ℝ)..L, g2 t := by
      have h := intervalIntegral.integral_comp_add_right g2 (L / 2) (a := -L / 2) (b := L / 2)
      have h1 : -L / 2 + L / 2 = (0 : ℝ) := by ring
      have h2 : L / 2 + L / 2 = L := by ring
      rw [h1, h2] at h; exact h
    rw [hshift]
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hg2_c.intervalIntegrable (μ := volume) 0 (L / 4))
      (hg2_c.intervalIntegrable (μ := volume) (L / 4) L)).symm
    have hnn_tail : 0 ≤ ∫ t in (L / 4)..L, g2 t :=
      intervalIntegral.integral_nonneg (by linarith) fun t ht =>
        mul_nonneg (mul_nonneg (by linarith [ht.1]) (sq_nonneg _)) (Real.exp_pos _).le
    have hhead : (3 / 4 : ℝ) ^ 6 * ∫ t in (0 : ℝ)..(L / 4), t * Real.exp (-2 * t / s) ≤
        ∫ t in (0 : ℝ)..(L / 4), g2 t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith)
        ((continuous_const.mul (continuous_id.mul (Real.continuous_exp.comp
          ((continuous_const.mul continuous_id).div_const s)))).intervalIntegrable 0 (L / 4))
        (hg2_c.intervalIntegrable 0 (L / 4)) fun t ht => ?_
      have hab : |t / r₀| ≤ 1 / 2 := by
        rw [abs_of_nonneg (div_nonneg ht.1 hr₀.le), div_le_iff₀ hr₀]
        dsimp only [r₀]; linarith [ht.2]
      have hge := polyBump1D_ge_on_half hab
      have hpow : (3 / 4 : ℝ) ^ 6 ≤ (polyBump1D (t / r₀)) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hge 2
        linarith [show ((3 / 4 : ℝ) ^ 3) ^ 2 = (3 / 4 : ℝ) ^ 6 by norm_num]
      dsimp only [g2]
      have hnn := mul_nonneg ht.1 (Real.exp_pos (-2 * t / s)).le
      have hm := mul_le_mul_of_nonneg_right hpow hnn
      exact (by ring : (3 / 4 : ℝ) ^ 6 * (t * Real.exp (-2 * t / s)) =
        (3 / 4 : ℝ) ^ 6 * (t * Real.exp (-2 * t / s))).trans_le
        (hm.trans_eq (by ring))
    have hexp_ge := integral_t_mul_exp_neg_ge hs (by linarith : 2 * s ≤ L / 4)
    have h1 := mul_le_mul_of_nonneg_left hexp_ge (by positivity : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ 6)
    linarith only [hsplit, hnn_tail, hhead, h1]
  have hprod_lb : (3 / 4 : ℝ) ^ 18 * (a ^ 2 * (s ^ 2 / 8)) ≤
      (∫ u in (-L / 2)..(L / 2), f0_sq u) * (∫ v in (-L / 2)..(L / 2), f1_sq v) *
        (∫ w in (-L / 2)..(L / 2), f2_t w) := by
    have h01 := mul_le_mul hI0 hI1 (by positivity)
      ((by positivity : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ 6 * a).trans hI0)
    have h012 := mul_le_mul h01 hI2 (by positivity)
      (mul_nonneg ((by positivity : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ 6 * a).trans hI0)
        ((by positivity : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ 6 * a).trans hI1))
    linarith [show (3 / 4 : ℝ) ^ 6 * a * ((3 / 4 : ℝ) ^ 6 * a) *
        ((3 / 4 : ℝ) ^ 6 * (s ^ 2 / 8)) = (3 / 4 : ℝ) ^ 18 * (a ^ 2 * (s ^ 2 / 8)) by ring]
  have hscale := mul_le_mul_of_nonneg_left hprod_lb (by positivity : 0 ≤ a⁻¹ ^ 2 * s⁻¹)
  have halg : a⁻¹ ^ 2 * s⁻¹ * ((3 / 4 : ℝ) ^ 18 * (a ^ 2 * (s ^ 2 / 8))) =
      (1 / 8 : ℝ) * (3 / 4 : ℝ) ^ 18 * s := by
    have ha2 : a⁻¹ ^ 2 * a ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ ha.ne', one_pow]
    have hs2 : s⁻¹ * s ^ 2 = s := by rw [sq, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
    calc a⁻¹ ^ 2 * s⁻¹ * ((3 / 4 : ℝ) ^ 18 * (a ^ 2 * (s ^ 2 / 8)))
        = (1 / 8 : ℝ) * (3 / 4 : ℝ) ^ 18 * (a⁻¹ ^ 2 * a ^ 2) * (s⁻¹ * s ^ 2) := by ring
      _ = (1 / 8 : ℝ) * (3 / 4 : ℝ) ^ 18 * s := by rw [ha2, hs2]; ring
  linarith only [hscale, hmono, halg]

/-- Hölder remainder upper bound for the localized normal-derivative probe integral:
`|∫_{Q_L} (d(x) - g₀ (x₂ + L/2)) (|∇wc|² + |∇ws|²) dx| ≤ 1792 L₁ (2 + 1/r₀)² s^{1 + α/3}`. -/
private lemma normProbe_hol_rem_ub {L L₁ α s g0 : ℝ} (hL : 0 < L) (hL₁ : 0 ≤ L₁)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1)
    {x₀ : R2} (ha_x0 : |x₀ 0| + s ^ (1 / 3 : ℝ) < L / 2)
    (ha_x1 : |x₀ 1| + s ^ (1 / 3 : ℝ) < L / 2)
    {d : R3 → ℝ} (hd_c : Continuous d)
    (hd_rem : ∀ x ∈ closedBox3 L,
      |d x - g0 * (x 2 + L / 2)| ≤
        2 * L₁ * (x 2 + L / 2) * (|x 0 - x₀ 0| + |x 1 - x₀ 1| + (x 2 + L / 2)) ^ α) :
    |∫ x in boxSetND b3 L, (d x - g0 * (x 2 + L / 2)) *
        ((∑ k : Fin 3, (gradVec (normProbeCos L x₀ s) x k) ^ 2) +
         (∑ k : Fin 3, (gradVec (normProbeSin L x₀ s) x k) ^ 2))| ≤
      1792 * L₁ * (2 + 1 / (L / 2)) ^ 2 * s ^ (1 + α / 3) := by
  set r₀ : ℝ := L / 2
  have hr₀ : 0 < r₀ := by positivity
  set a : ℝ := s ^ (1 / 3 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hs _
  set wc : R3 → ℝ := normProbeCos L x₀ s
  set ws : R3 → ℝ := normProbeSin L x₀ s
  have hwc_c1 : ContDiff ℝ 1 wc := (contDiff_normProbeCos L x₀ s).of_le (by norm_num)
  have hws_c1 : ContDiff ℝ 1 ws := (contDiff_normProbeSin L x₀ s).of_le (by norm_num)
  obtain ⟨_, hG_bd, hG_zero⟩ := normProbe_grad_sum_and_bound hL hs hs1 x₀
  let G : R3 → ℝ := fun x =>
    (∑ k : Fin 3, (gradVec wc x k) ^ 2) + (∑ k : Fin 3, (gradVec ws x k) ^ 2)
  have hG_c : Continuous G :=
    (continuous_finsetSum Finset.univ fun k _ => (continuous_gradVec_coord_h1 hwc_c1 k).pow 2).add
    (continuous_finsetSum Finset.univ fun k _ => (continuous_gradVec_coord_h1 hws_c1 k).pow 2)
  have hG_nn : ∀ x, 0 ≤ G x := fun x =>
    add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let F_hol : R3 → ℝ := fun x => |(d x - g0 * (x 2 + L / 2)) * G x|
  have hFhol_c : Continuous F_hol :=
    ((hd_c.sub (continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const))).mul
      hG_c).abs
  have h1 : |∫ x in boxSetND b3 L, (d x - g0 * (x 2 + L / 2)) * G x| ≤
      ∫ x in boxSetND b3 L, F_hol x := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun x => (d x - g0 * (x 2 + L / 2)) * G x)
  let C_hol : ℝ := 2 * L₁ * a⁻¹ ^ 2 * s⁻¹ * (64 * (2 + 1 / r₀) ^ 2)
  let g_hol : ℝ → ℝ := fun t =>
    C_hol * (4 * a ^ α * (t * Real.exp (-2 * t / s)) +
      2 * (t ^ (1 + α) * Real.exp (-2 * t / s)))
  have hg_hol_c : Continuous g_hol :=
    continuous_const.mul
      ((continuous_const.mul (continuous_id.mul (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).div_const s)))).add
      (continuous_const.mul ((continuous_id.rpow_const fun _ => Or.inr (by linarith)).mul
        (Real.continuous_exp.comp
          ((continuous_const.mul continuous_id).div_const s)))))
  have hpt_hol : ∀ x ∈ boxSetND b3 L, |x 0 - x₀ 0| ≤ a → |x 1 - x₀ 1| ≤ a →
      F_hol x ≤ g_hol (x 2 + L / 2) := by
    intro x hx h0 h1'
    have hx_cl : x ∈ closedBox3 L := boxSetND_subset_closedBox3 L hx
    set t : ℝ := x 2 + L / 2
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith [(mem_boxSetND_b3_iff.mp hx 2).1]
    have hrem : |d x - g0 * t| ≤ 2 * L₁ * t * (2 * a + t) ^ α := by
      refine (hd_rem x hx_cl).trans ?_
      refine mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith) hα0.le) (by positivity)
    have hrpow_split : (2 * a + t) ^ α ≤ 4 * a ^ α + 2 * t ^ α := by
      have h4 : (4 : ℝ) ^ α ≤ 4 := by
        calc (4 : ℝ) ^ α ≤ (4 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
          _ = 4 := Real.rpow_one 4
      have h2 : (2 : ℝ) ^ α ≤ 2 := by
        calc (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two hα1
          _ = 2 := Real.rpow_one 2
      rcases le_or_gt (2 * a) t with hle | hlt
      · have h1'' : (2 * a + t) ^ α ≤ (2 * t) ^ α :=
          Real.rpow_le_rpow (by positivity) (by linarith) hα0.le
        rw [Real.mul_rpow zero_le_two ht0] at h1''
        have h2t := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ht0 α)
        linarith only [h1'', h2t, mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
          (Real.rpow_nonneg ha.le α)]
      · have h1'' : (2 * a + t) ^ α ≤ (4 * a) ^ α :=
          Real.rpow_le_rpow (by positivity) (by linarith) hα0.le
        rw [Real.mul_rpow (by norm_num) ha.le] at h1''
        have h4a := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg ha.le α)
        linarith only [h1'', h4a, mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
          (Real.rpow_nonneg ht0 α)]
    have ht_rpow : t * t ^ α = t ^ (1 + α) := by
      rcases eq_or_lt_of_le ht0 with ht0' | htpos
      · rw [← ht0', zero_mul, Real.zero_rpow (by linarith)]
      · conv_lhs => lhs; rw [← Real.rpow_one t]
        rw [← Real.rpow_add htpos]
    dsimp only [F_hol]
    rw [abs_mul, abs_of_nonneg (hG_nn x)]
    have hG_x : G x ≤ a⁻¹ ^ 2 * s⁻¹ * Real.exp (-2 * t / s) * (64 * (2 + 1 / r₀) ^ 2) :=
      hG_bd x
    have hmul := mul_le_mul hrem hG_x (hG_nn x) (by positivity)
    have hstep2 : 2 * L₁ * t * (2 * a + t) ^ α *
        (a⁻¹ ^ 2 * s⁻¹ * Real.exp (-2 * t / s) * (64 * (2 + 1 / r₀) ^ 2)) ≤
        g_hol t := by
      have hle2 := mul_le_mul_of_nonneg_left hrpow_split
        (by positivity : 0 ≤ 2 * L₁ * t *
          (a⁻¹ ^ 2 * s⁻¹ * Real.exp (-2 * t / s) * (64 * (2 + 1 / r₀) ^ 2)))
      calc 2 * L₁ * t * (2 * a + t) ^ α *
            (a⁻¹ ^ 2 * s⁻¹ * Real.exp (-2 * t / s) * (64 * (2 + 1 / r₀) ^ 2))
          = (2 * L₁ * t * (a⁻¹ ^ 2 * s⁻¹ * Real.exp (-2 * t / s) *
              (64 * (2 + 1 / r₀) ^ 2))) * (2 * a + t) ^ α := by ring
        _ ≤ (2 * L₁ * t * (a⁻¹ ^ 2 * s⁻¹ * Real.exp (-2 * t / s) *
              (64 * (2 + 1 / r₀) ^ 2))) * (4 * a ^ α + 2 * t ^ α) := hle2
        _ = g_hol t := by dsimp only [g_hol, C_hol]; rw [← ht_rpow]; ring
    exact hmul.trans hstep2
  have hzero_hol : ∀ x ∈ boxSetND b3 L, (a ≤ |x 0 - x₀ 0| ∨ a ≤ |x 1 - x₀ 1|) →
      F_hol x = 0 := fun x _ hdisj => by
    have h0 : G x = 0 := hG_zero x hdisj
    dsimp only [F_hol]; rw [h0, mul_zero, abs_zero]
  have hbox := normProbe_int_box_strip hL ha ha_x0 ha_x1 hFhol_c hg_hol_c
    hpt_hol hzero_hol (fun t ht => by
      dsimp only [g_hol, C_hol]
      exact mul_nonneg (by positivity) (add_nonneg
        (mul_nonneg (by positivity) (mul_nonneg ht.1 (Real.exp_pos _).le))
        (mul_nonneg zero_le_two (mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.exp_pos _).le))))
  have hi1 : IntervalIntegrable (fun t : ℝ => t * Real.exp (-2 * t / s)) volume 0 L :=
    (continuous_id.mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).div_const s))).intervalIntegrable 0 L
  have hi2 : IntervalIntegrable (fun t : ℝ => t ^ (1 + α) * Real.exp (-2 * t / s))
      volume 0 L :=
    ((continuous_id.rpow_const fun _ => Or.inr (by linarith)).mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).div_const s))).intervalIntegrable 0 L
  have hg_int : ∫ t in (0 : ℝ)..L, g_hol t ≤
      C_hol * (a ^ α * s ^ 2 + (5 / 2) * s ^ (2 + α)) := by
    dsimp only [g_hol]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hb1 : ∫ t in (0 : ℝ)..L, t * Real.exp (-2 * t / s) ≤ s ^ 2 / 4 := by
      have h := integral_pow_mul_exp_neg_le 1 (by positivity : 0 < 2 / s) hL.le
      have heq : (fun t : ℝ => t ^ 1 * Real.exp (-(2 / s) * t)) =
          fun t => t * Real.exp (-2 * t / s) := funext fun t => by rw [pow_one]; congr 2; ring
      rw [heq] at h
      have hR : (Nat.factorial 1 : ℝ) / (2 / s) ^ (1 + 1) = s ^ 2 / 4 := by
        rw [Nat.factorial_one, Nat.cast_one, show (1 + 1 : ℕ) = 2 by rfl, div_pow]
        field_simp [hs.ne']; ring
      rwa [hR] at h
    have hb2 := integral_rpow_one_add_mul_exp_neg_le hα0 hα1 hs hL.le
    refine mul_le_mul_of_nonneg_left ?_ (by dsimp only [C_hol]; positivity)
    have h1' := mul_le_mul_of_nonneg_left hb1 (by positivity : 0 ≤ 4 * a ^ α)
    have h2' := mul_le_mul_of_nonneg_left hb2 zero_le_two
    linarith only [h1', h2']
  have htot_hol : 4 * a ^ 2 * (C_hol * (a ^ α * s ^ 2 + (5 / 2) * s ^ (2 + α))) ≤
      1792 * L₁ * (2 + 1 / r₀) ^ 2 * s ^ (1 + α / 3) := by
    have ha_pow : a ^ α * s = s ^ (1 + α / 3) := by
      dsimp only [a]
      rw [← Real.rpow_mul hs.le, mul_comm (s ^ _)]
      conv_lhs => lhs; rw [← Real.rpow_one s]
      rw [← Real.rpow_add hs]; congr 1; ring
    have hs_pow2 : s ^ (2 + α) * s⁻¹ = s ^ (1 + α) := by
      rw [← Real.rpow_neg_one s, ← Real.rpow_add hs]; congr 1; ring
    have hs_pow_le : s ^ (1 + α) ≤ s ^ (1 + α / 3) :=
      Real.rpow_le_rpow_of_exponent_ge hs hs1 (by linarith)
    have halg : 4 * a ^ 2 * (C_hol * (a ^ α * s ^ 2 + (5 / 2) * s ^ (2 + α))) =
        512 * L₁ * (2 + 1 / r₀) ^ 2 * (a ^ α * s + (5 / 2) * (s ^ (2 + α) * s⁻¹)) := by
      have ha2 : a ^ 2 * a⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ ha.ne', one_pow]
      have hs2 : s⁻¹ * s ^ 2 = s := by rw [sq, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
      dsimp only [C_hol]
      calc 4 * a ^ 2 * (2 * L₁ * a⁻¹ ^ 2 * s⁻¹ * (64 * (2 + 1 / r₀) ^ 2) *
              (a ^ α * s ^ 2 + 5 / 2 * s ^ (2 + α)))
          = 512 * L₁ * (2 + 1 / r₀) ^ 2 * (a ^ 2 * a⁻¹ ^ 2) *
              (a ^ α * (s⁻¹ * s ^ 2) + 5 / 2 * (s ^ (2 + α) * s⁻¹)) := by ring
        _ = 512 * L₁ * (2 + 1 / r₀) ^ 2 * (a ^ α * s + 5 / 2 * (s ^ (2 + α) * s⁻¹)) := by
            rw [ha2, hs2, mul_one]
    rw [halg, ha_pow, hs_pow2]
    have hle_in : s ^ (1 + α / 3) + (5 / 2) * s ^ (1 + α) ≤ (7 / 2) * s ^ (1 + α / 3) := by
      linarith only [hs_pow_le]
    have hmul := mul_le_mul_of_nonneg_left hle_in
      (by positivity : 0 ≤ 512 * L₁ * (2 + 1 / r₀) ^ 2)
    linarith only [hmul]
  exact h1.trans (hbox.trans ((mul_le_mul_of_nonneg_left hg_int (by positivity)).trans htot_hol))

/-- First-order Taylor and `C^{1,α}` normal remainder estimates for `d = γ₁ - γ₂` vanishing on
`boxBdry3 L` at a bottom-face interior point `p₀ = pt3 x₀ (-L / 2)`. -/
private lemma normProbe_d_taylor {L M₁ L₁ α : ℝ} (hL : 0 < L) (hL₁ : 0 ≤ L₁) (hα0 : 0 < α)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hd_bdry : ∀ p ∈ boxBdry3 L, γ₁ p - γ₂ p = 0)
    (hgrad_bd₁ : ∀ x ∈ closedBox3 L, ∀ k : Fin 3, |gradVec γ₁ x k| ≤ M₁)
    (hgrad_bd₂ : ∀ x ∈ closedBox3 L, ∀ k : Fin 3, |gradVec γ₂ x k| ≤ M₁)
    (hhol₁ : ∀ x ∈ closedBox3 L, ∀ y ∈ closedBox3 L,
      ‖fderiv ℝ γ₁ x - fderiv ℝ γ₁ y‖ ≤ L₁ * ‖x - y‖ ^ α)
    (hhol₂ : ∀ x ∈ closedBox3 L, ∀ y ∈ closedBox3 L,
      ‖fderiv ℝ γ₂ x - fderiv ℝ γ₂ y‖ ≤ L₁ * ‖x - y‖ ^ α)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2) :
    ∀ x ∈ closedBox3 L,
      |γ₁ x - γ₂ x| ≤ 2 * M₁ * (x 2 + L / 2) ∧
      |(γ₁ x - γ₂ x) - gradVec (fun z => γ₁ z - γ₂ z) (pt3 x₀ (-L / 2)) 2 * (x 2 + L / 2)| ≤
        2 * L₁ * (x 2 + L / 2) * (|x 0 - x₀ 0| + |x 1 - x₀ 1| + (x 2 + L / 2)) ^ α := by
  set p₀ : R3 := pt3 x₀ (-L / 2)
  set d : R3 → ℝ := fun x => γ₁ x - γ₂ x
  have hd_c1 : ContDiff ℝ 1 d := hγ₁.sub hγ₂
  have hgrad_d_sub : ∀ x : R3, gradVec d x 2 = gradVec γ₁ x 2 - gradVec γ₂ x 2 := fun x => by
    unfold gradVec d
    rw [fderiv_fun_sub (hγ₁.differentiable one_ne_zero x) (hγ₂.differentiable one_ne_zero x)]
    rfl
  intro x hx
  set t : ℝ := x 2 + L / 2
  have hx2 : -L / 2 ≤ x 2 ∧ x 2 ≤ L / 2 := mem_closedBox3_iff.mp hx 2
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith [hx2.1]
  have htL : t ≤ L := by dsimp only [t]; linarith [hx2.2]
  let q : ℝ → R3 := fun τ => WithLp.toLp 2 ![x 0, x 1, -L / 2 + τ]
  have hq_cl : ∀ τ ∈ Set.Icc 0 t, q τ ∈ closedBox3 L := fun τ hτ => by
    rw [mem_closedBox3_iff]
    intro j; fin_cases j
    · exact mem_closedBox3_iff.mp hx 0
    · exact mem_closedBox3_iff.mp hx 1
    · change -L / 2 ≤ -L / 2 + τ ∧ -L / 2 + τ ≤ L / 2
      constructor <;> linarith [hτ.1, hτ.2, htL]
  have hq0 : q 0 ∈ boxBdry3 L := by
    refine ⟨hq_cl 0 ⟨le_rfl, ht0⟩, 2, ?_⟩
    change |-L / 2 + 0| = L / 2
    rw [add_zero, neg_div, abs_neg, abs_of_pos (by linarith)]
  have hqt : q t = x := by
    ext j; fin_cases j
    · rfl
    · rfl
    · change -L / 2 + (x 2 + L / 2) = x 2; ring
  have hderiv_q : ∀ τ : ℝ, HasDerivAt (fun r => d (q r)) (gradVec d (q τ) 2) τ := fun τ => by
    have hq_line : q = fun r => q τ + (r - τ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      funext r; ext j; fin_cases j <;> simp [q]
    have hl : HasDerivAt q (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) τ := by
      rw [hq_line]
      have h1 : HasDerivAt (fun r : ℝ => (r - τ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) τ := by
        simpa using ((hasDerivAt_id τ).sub_const τ).smul_const
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      exact h1.const_add (q τ)
    have hf := (hd_c1.differentiable one_ne_zero (q τ)).hasFDerivAt
    exact hf.comp_hasDerivAt τ hl
  have hcont_dq : Continuous (fun τ : ℝ => gradVec d (q τ) 2) :=
    (continuous_gradVec_coord_h1 hd_c1 2).comp
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by
        fin_cases j
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const.add continuous_id))
  have hftc : d x = ∫ τ in (0 : ℝ)..t, gradVec d (q τ) 2 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hderiv_q τ)
      (hcont_dq.intervalIntegrable 0 t)
    have hq0_zero : d (q 0) = 0 := hd_bdry (q 0) hq0
    rw [hqt, hq0_zero, sub_zero] at h
    exact h.symm
  have hgd_bd : ∀ τ ∈ Set.Icc 0 t, |gradVec d (q τ) 2| ≤ 2 * M₁ := fun τ hτ => by
    rw [hgrad_d_sub (q τ)]
    exact (abs_sub _ _).trans (by
      linarith [hgrad_bd₁ (q τ) (hq_cl τ hτ) 2, hgrad_bd₂ (q τ) (hq_cl τ hτ) 2])
  have hp₀_cl : p₀ ∈ closedBox3 L := by
    rw [mem_closedBox3_abs_iff]; intro j; fin_cases j
    · simpa [p₀] using hx0.le
    · simpa [p₀] using hx1.le
    · change |(pt3 x₀ (-L / 2)) 2| ≤ L / 2
      rw [pt3_apply_2, neg_div, abs_neg, abs_of_pos (by linarith : 0 < L / 2)]
  have hgd_hol : ∀ τ ∈ Set.Icc 0 t,
      |gradVec d (q τ) 2 - gradVec d p₀ 2| ≤
        2 * L₁ * (|x 0 - x₀ 0| + |x 1 - x₀ 1| + t) ^ α := fun τ hτ => by
    have hfd_sub : gradVec d (q τ) 2 - gradVec d p₀ 2 =
        ((fderiv ℝ γ₁ (q τ) - fderiv ℝ γ₁ p₀) - (fderiv ℝ γ₂ (q τ) - fderiv ℝ γ₂ p₀))
          (EuclideanSpace.single 2 1) := by
      rw [hgrad_d_sub (q τ), hgrad_d_sub p₀]
      simp only [gradVec, sub_apply]; ring
    rw [hfd_sub]
    have hsn : ‖(EuclideanSpace.single 2 (1 : ℝ) : R3)‖ = 1 := by
      rw [← b3_eq_single]; exact b3.orthonormal.1 2
    have h1 : |((fderiv ℝ γ₁ (q τ) - fderiv ℝ γ₁ p₀) -
        (fderiv ℝ γ₂ (q τ) - fderiv ℝ γ₂ p₀)) (EuclideanSpace.single 2 1)| ≤
        2 * L₁ * ‖q τ - p₀‖ ^ α := by
      have ha := ContinuousLinearMap.le_opNorm
        ((fderiv ℝ γ₁ (q τ) - fderiv ℝ γ₁ p₀) - (fderiv ℝ γ₂ (q τ) - fderiv ℝ γ₂ p₀))
        (EuclideanSpace.single 2 1)
      rw [hsn, mul_one, Real.norm_eq_abs] at ha
      exact ha.trans ((norm_sub_le _ _).trans (by
        linarith [hhol₁ (q τ) (hq_cl τ hτ) p₀ hp₀_cl, hhol₂ (q τ) (hq_cl τ hτ) p₀ hp₀_cl]))
    have hdist : ‖q τ - p₀‖ ≤ |x 0 - x₀ 0| + |x 1 - x₀ 1| + t := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      have hc0 : ‖(q τ - p₀) 0‖ = |x 0 - x₀ 0| := by
        simp [q, p₀, pt3_apply_0, Real.norm_eq_abs]
      have hc1 : ‖(q τ - p₀) 1‖ = |x 1 - x₀ 1| := by
        simp [q, p₀, pt3_apply_1, Real.norm_eq_abs]
      have hc2 : ‖(q τ - p₀) 2‖ = τ := by
        simp [q, p₀, pt3_apply_2, Real.norm_eq_abs, abs_of_nonneg hτ.1]
      rw [hc0, hc1, hc2]
      have hsq : |x 0 - x₀ 0| ^ 2 + |x 1 - x₀ 1| ^ 2 + τ ^ 2 ≤
          (|x 0 - x₀ 0| + |x 1 - x₀ 1| + t) ^ 2 := by
        nlinarith [abs_nonneg (x 0 - x₀ 0), abs_nonneg (x 1 - x₀ 1), hτ.1, hτ.2]
      exact (Real.sqrt_le_sqrt hsq).trans_eq
        (Real.sqrt_sq (by linarith [abs_nonneg (x 0 - x₀ 0), abs_nonneg (x 1 - x₀ 1), ht0]))
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hdist hα0.le) (by positivity))
  refine ⟨?_, ?_⟩
  · change |d x| ≤ 2 * M₁ * t
    rw [hftc]
    calc |∫ τ in (0 : ℝ)..t, gradVec d (q τ) 2|
        ≤ ∫ τ in (0 : ℝ)..t, |gradVec d (q τ) 2| :=
          intervalIntegral.abs_integral_le_integral_abs ht0
      _ ≤ ∫ _τ in (0 : ℝ)..t, (2 * M₁) :=
          intervalIntegral.integral_mono_on ht0 (hcont_dq.abs.intervalIntegrable 0 t)
            intervalIntegrable_const hgd_bd
      _ = 2 * M₁ * t := by simp; ring
  · have hsub_eq : d x - gradVec d p₀ 2 * t =
        ∫ τ in (0 : ℝ)..t, (gradVec d (q τ) 2 - gradVec d p₀ 2) := by
      rw [hftc, intervalIntegral.integral_sub (hcont_dq.intervalIntegrable 0 t)
        intervalIntegrable_const]
      simp [mul_comm]
    change |d x - gradVec d p₀ 2 * t| ≤
      2 * L₁ * t * (|x 0 - x₀ 0| + |x 1 - x₀ 1| + t) ^ α
    rw [hsub_eq]
    calc |∫ τ in (0 : ℝ)..t, (gradVec d (q τ) 2 - gradVec d p₀ 2)|
        ≤ ∫ τ in (0 : ℝ)..t, |gradVec d (q τ) 2 - gradVec d p₀ 2| :=
          intervalIntegral.abs_integral_le_integral_abs ht0
      _ ≤ ∫ _τ in (0 : ℝ)..t, (2 * L₁ * (|x 0 - x₀ 0| + |x 1 - x₀ 1| + t) ^ α) :=
          intervalIntegral.integral_mono_on ht0
            ((hcont_dq.sub continuous_const).abs.intervalIntegrable 0 t)
            intervalIntegrable_const hgd_hol
      _ = 2 * L₁ * t * (|x 0 - x₀ 0| + |x 1 - x₀ 1| + t) ^ α := by
          simp; ring

/-- Weak `H¹` Alessandrini expansion bound on `∫_{Q_L} (γ₁ - γ₂) (|∇wc|² + |∇ws|²) dx`:
uses `normProbe_res_bound` and `normProbe_d_grad_L2` to obtain `O(s^{1 + α/3})` with zero
second-derivative assumptions on `γ₁, γ₂`. -/
private lemma normProbe_alessandrini_main_bound {L c_min C_max M₁ α s : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hM₁ : 0 ≤ M₁) (hα1 : α ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1)
    {x₀ : R2} (ha_x0 : |x₀ 0| + s ^ (1 / 3 : ℝ) < L / 2)
    (ha_x1 : |x₀ 1| + s ^ (1 / 3 : ℝ) < L / 2)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hgrad_bd₁ : ∀ x ∈ closedBox3 L, ∀ k : Fin 3, |gradVec γ₁ x k| ≤ M₁)
    (hgrad_bd₂ : ∀ x ∈ closedBox3 L, ∀ k : Fin 3, |gradVec γ₂ x k| ≤ M₁)
    (hd_lin : ∀ x ∈ closedBox3 L, |γ₁ x - γ₂ x| ≤ 2 * M₁ * (x 2 + L / 2))
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min
      (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂)) :
    let K_res := ((2 * C_max * (240 + 48 / (L / 2) + 120 / (L / 2) ^ 2) +
      24 * M₁ * (2 + 1 / (L / 2))) * Real.sqrt 8) / c_min
    let K_cross := 2 * M₁ * Real.sqrt (64 * (2 + 1 / (L / 2)) ^ 2) * K_res
    let K_quad := 4 * C_max * K_res ^ 2
    |∫ x in boxSetND b3 L, (γ₁ x - γ₂ x) *
      ((∑ k : Fin 3, (gradVec (normProbeCos L x₀ s) x k) ^ 2) +
       (∑ k : Fin 3, (gradVec (normProbeSin L x₀ s) x k) ^ 2))| ≤
      (4 * K_cross + K_quad) * s ^ (1 + α / 3) := by
  intro K_res K_cross K_quad
  have hCpos : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd₁ 0).1.trans (hbnd₁ 0).2)
  set d : R3 → ℝ := fun x => γ₁ x - γ₂ x
  have hd_c1 : ContDiff ℝ 1 d := hγ₁.sub hγ₂
  set wc : R3 → ℝ := normProbeCos L x₀ s
  set ws : R3 → ℝ := normProbeSin L x₀ s
  have hwc_c2 : ContDiff ℝ 2 wc := contDiff_normProbeCos L x₀ s
  have hws_c2 : ContDiff ℝ 2 ws := contDiff_normProbeSin L x₀ s
  have hwc_c1 : ContDiff ℝ 1 wc := hwc_c2.of_le (by norm_num)
  have hws_c1 : ContDiff ℝ 1 ws := hws_c2.of_le (by norm_num)
  set Wc : H1Box3 L := embH1 L hL wc hwc_c1
  set Ws : H1Box3 L := embH1 L hL ws hws_c1
  set u₁c := weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₁.continuous)
    (isAnisoElliptic_isoMat3 hbnd₁) Wc
  set u₂c := weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₂.continuous)
    (isAnisoElliptic_isoMat3 hbnd₂) Wc
  set u₁s := weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₁.continuous)
    (isAnisoElliptic_isoMat3 hbnd₁) Ws
  set u₂s := weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₂.continuous)
    (isAnisoElliptic_isoMat3 hbnd₂) Ws
  have hiso_sub : (fun x => isoMat3 γ₁ x - isoMat3 γ₂ x) = isoMat3 d := funext fun x => by
    simp [isoMat3, d, sub_smul]
  have hbilin_d : ∀ u v : H1Box3 L,
      h1AnisoBilin L (isoMat3 d) u v =
        h1AnisoBilin L (isoMat3 γ₁) u v - h1AnisoBilin L (isoMat3 γ₂) u v := fun u v => by
    rw [← hiso_sub]
    exact h1AnisoBilin_sub_mat hc_min (continuous_isoMat3 hγ₁.continuous)
      (continuous_isoMat3 hγ₂.continuous) (isAnisoElliptic_isoMat3 hbnd₁)
      (isAnisoElliptic_isoMat3 hbnd₂) u v
  have hexpand_d : ∀ (W u₁ u₂ : H1Box3 L),
      h1AnisoBilin L (isoMat3 d) u₂ u₁ =
        h1AnisoBilin L (isoMat3 d) W W +
        h1AnisoBilin L (isoMat3 d) (u₂ - W) W +
        h1AnisoBilin L (isoMat3 d) (u₁ - W) W +
        h1AnisoBilin L (isoMat3 d) (u₂ - W) (u₁ - W) := fun W u₁ u₂ => by
    have hsplit : ∀ {A : AnisoMatR 3}, (∀ i j : Fin 3, Continuous (fun x => A x i j)) →
        IsAnisoElliptic c_min C_max A →
        h1AnisoBilin L A u₂ u₁ =
          h1AnisoBilin L A W W + h1AnisoBilin L A (u₂ - W) W +
          h1AnisoBilin L A W (u₁ - W) + h1AnisoBilin L A (u₂ - W) (u₁ - W) := fun hAc hE => by
      have h1 : u₂ = W + (u₂ - W) := by abel
      have h2 : u₁ = W + (u₁ - W) := by abel
      conv_lhs => rw [h1, h2]
      rw [h1AnisoBilin_add_left hc_min hAc hE, h1AnisoBilin_add_right hc_min hAc hE,
        h1AnisoBilin_add_right hc_min hAc hE]
      ring
    rw [hbilin_d u₂ u₁, hbilin_d W W, hbilin_d (u₂ - W) W, hbilin_d (u₁ - W) W,
      hbilin_d (u₂ - W) (u₁ - W)]
    have hs1' := hsplit (continuous_isoMat3 hγ₁.continuous) (isAnisoElliptic_isoMat3 hbnd₁)
    have hs2' := hsplit (continuous_isoMat3 hγ₂.continuous) (isAnisoElliptic_isoMat3 hbnd₂)
    have hsm1 : h1AnisoBilin L (isoMat3 γ₁) W (u₁ - W) =
        h1AnisoBilin L (isoMat3 γ₁) (u₁ - W) W :=
      h1AnisoBilin_symm (fun x => (isAnisoElliptic_isoMat3 hbnd₁ x).1) W (u₁ - W)
    have hsm2 : h1AnisoBilin L (isoMat3 γ₂) W (u₁ - W) =
        h1AnisoBilin L (isoMat3 γ₂) (u₁ - W) W :=
      h1AnisoBilin_symm (fun x => (isAnisoElliptic_isoMat3 hbnd₂ x).1) W (u₁ - W)
    linarith only [hs1', hs2', hsm1, hsm2]
  have hal_c : h1AnisoBilin L (isoMat3 d) u₂c u₁c = 0 := by
    have h := weak_aniso_alessandrini_H1 hL hc_min (continuous_isoMat3 hγ₁.continuous)
      (continuous_isoMat3 hγ₂.continuous) (isAnisoElliptic_isoMat3 hbnd₁)
      (isAnisoElliptic_isoMat3 hbnd₂) Wc Wc
    rw [hdtn wc wc hwc_c2 hwc_c2, sub_self, hiso_sub] at h
    exact h.symm
  have hal_s : h1AnisoBilin L (isoMat3 d) u₂s u₁s = 0 := by
    have h := weak_aniso_alessandrini_H1 hL hc_min (continuous_isoMat3 hγ₁.continuous)
      (continuous_isoMat3 hγ₂.continuous) (isAnisoElliptic_isoMat3 hbnd₁)
      (isAnisoElliptic_isoMat3 hbnd₂) Ws Ws
    rw [hdtn ws ws hws_c2 hws_c2, sub_self, hiso_sub] at h
    exact h.symm
  have hr1c : Real.sqrt (h1GradNormSq L (u₁c - Wc)) ≤ K_res * s ^ (2 / 3 : ℝ) :=
    normProbe_res_bound hL hc_min hM₁ hs hs1 ha_x0 ha_x1 hγ₁ hbnd₁ hgrad_bd₁ (Or.inl rfl) hwc_c2
  have hr2c : Real.sqrt (h1GradNormSq L (u₂c - Wc)) ≤ K_res * s ^ (2 / 3 : ℝ) :=
    normProbe_res_bound hL hc_min hM₁ hs hs1 ha_x0 ha_x1 hγ₂ hbnd₂ hgrad_bd₂ (Or.inl rfl) hwc_c2
  have hr1s : Real.sqrt (h1GradNormSq L (u₁s - Ws)) ≤ K_res * s ^ (2 / 3 : ℝ) :=
    normProbe_res_bound hL hc_min hM₁ hs hs1 ha_x0 ha_x1 hγ₁ hbnd₁ hgrad_bd₁ (Or.inr rfl) hws_c2
  have hr2s : Real.sqrt (h1GradNormSq L (u₂s - Ws)) ≤ K_res * s ^ (2 / 3 : ℝ) :=
    normProbe_res_bound hL hc_min hM₁ hs hs1 ha_x0 ha_x1 hγ₂ hbnd₂ hgrad_bd₂ (Or.inr rfl) hws_c2
  have hpow_53 : s ^ (2 / 3 : ℝ) * s ≤ s ^ (1 + α / 3) := by
    have h1 : s ^ (2 / 3 : ℝ) * s = s ^ (5 / 3 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one s]
      rw [← Real.rpow_add hs]; congr 1; norm_num
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_ge hs hs1 (by linarith)
  have hpow_43 : s ^ (2 / 3 : ℝ) * s ^ (2 / 3 : ℝ) ≤ s ^ (1 + α / 3) := by
    rw [← Real.rpow_add hs, show (2 / 3 : ℝ) + 2 / 3 = 4 / 3 by norm_num]
    exact Real.rpow_le_rpow_of_exponent_ge hs hs1 (by linarith)
  have hKres_nn : 0 ≤ K_res := by dsimp only [K_res]; positivity
  have hKcross_nn : 0 ≤ K_cross := by dsimp only [K_cross]; positivity
  have hcross_bd : ∀ {r : H1Box3 L} {w : R3 → ℝ} (hw1 : ContDiff ℝ 1 w),
      (w = wc ∨ w = ws) → Real.sqrt (h1GradNormSq L r) ≤ K_res * s ^ (2 / 3 : ℝ) →
      |h1AnisoBilin L (isoMat3 d) r (embH1 L hL w hw1)| ≤ K_cross * s ^ (1 + α / 3) := by
    intro r w hw1 hwor hrb
    have h1 := h1AnisoBilin_isoMat3_cross_bound hL hd_c1.continuous hw1 r
    have h2 := normProbe_d_grad_L2 hL hM₁ hs hs1 ha_x0 ha_x1 hd_c1.continuous hd_lin hwor
    have hmul := mul_le_mul hrb h2 (Real.sqrt_nonneg _) (by positivity)
    have h3 := h1.trans hmul
    have halg : K_res * s ^ (2 / 3 : ℝ) *
        (2 * M₁ * Real.sqrt (64 * (2 + 1 / (L / 2)) ^ 2) * s) =
        K_cross * (s ^ (2 / 3 : ℝ) * s) := by dsimp only [K_cross]; ring
    rw [halg] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left hpow_53 hKcross_nn)
  have hquad_bd : ∀ {ra rb : H1Box3 L},
      Real.sqrt (h1GradNormSq L ra) ≤ K_res * s ^ (2 / 3 : ℝ) →
      Real.sqrt (h1GradNormSq L rb) ≤ K_res * s ^ (2 / 3 : ℝ) →
      |h1AnisoBilin L (isoMat3 d) ra rb| ≤ (2 * C_max * K_res ^ 2) * s ^ (1 + α / 3) := by
    intro ra rb hra hrb
    rw [hbilin_d ra rb]
    have h1 := abs_h1AnisoBilin_le hc_min (continuous_isoMat3 hγ₁.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) ra rb
    have h2 := abs_h1AnisoBilin_le hc_min (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₂) ra rb
    have hprod : Real.sqrt (h1GradNormSq L ra) * Real.sqrt (h1GradNormSq L rb) ≤
        K_res ^ 2 * s ^ (1 + α / 3) := by
      have hm := mul_le_mul hra hrb (Real.sqrt_nonneg _) (by positivity)
      have ha' : K_res * s ^ (2 / 3 : ℝ) * (K_res * s ^ (2 / 3 : ℝ)) =
          K_res ^ 2 * (s ^ (2 / 3 : ℝ) * s ^ (2 / 3 : ℝ)) := by ring
      rw [ha'] at hm
      exact hm.trans (mul_le_mul_of_nonneg_left hpow_43 (sq_nonneg _))
    have hsub := (abs_sub _ _).trans (add_le_add h1 h2)
    have hc1 : C_max * Real.sqrt (h1GradNormSq L ra) * Real.sqrt (h1GradNormSq L rb) ≤
        C_max * (K_res ^ 2 * s ^ (1 + α / 3)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod hCpos.le
    linarith only [hsub, hc1]
  have hImain_eq : h1AnisoBilin L (isoMat3 d) Wc Wc + h1AnisoBilin L (isoMat3 d) Ws Ws =
      ∫ x in boxSetND b3 L, d x *
        ((∑ k : Fin 3, (gradVec wc x k) ^ 2) + (∑ k : Fin 3, (gradVec ws x k) ^ 2)) := by
    dsimp only [Wc, Ws]
    rw [h1AnisoBilin_embH1 hL (isoMat3 d) hwc_c1 hwc_c1,
      h1AnisoBilin_embH1 hL (isoMat3 d) hws_c1 hws_c1,
      anisoWeakBilin_isoMat3_eq, anisoWeakBilin_isoMat3_eq]
    have hic : IntegrableOn (fun x => d x * ∑ k : Fin 3, gradVec wc x k * gradVec wc x k)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_3D L (hd_c1.continuous.mul
        (continuous_finsetSum Finset.univ fun k _ =>
          (continuous_gradVec_coord_h1 hwc_c1 k).mul (continuous_gradVec_coord_h1 hwc_c1 k)))
    have his : IntegrableOn (fun x => d x * ∑ k : Fin 3, gradVec ws x k * gradVec ws x k)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_3D L (hd_c1.continuous.mul
        (continuous_finsetSum Finset.univ fun k _ =>
          (continuous_gradVec_coord_h1 hws_c1 k).mul (continuous_gradVec_coord_h1 hws_c1 k)))
    rw [← integral_add hic his]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [mul_add]; congr 1 <;> [congr 1; congr 1] <;>
      exact Finset.sum_congr rfl fun k _ => (sq _).symm
  rw [← hImain_eq]
  have hc := hexpand_d Wc u₁c u₂c
  have hs' := hexpand_d Ws u₁s u₂s
  rw [hal_c] at hc
  rw [hal_s] at hs'
  have hneg : h1AnisoBilin L (isoMat3 d) Wc Wc + h1AnisoBilin L (isoMat3 d) Ws Ws =
      -(h1AnisoBilin L (isoMat3 d) (u₂c - Wc) Wc + h1AnisoBilin L (isoMat3 d) (u₁c - Wc) Wc +
        h1AnisoBilin L (isoMat3 d) (u₂s - Ws) Ws + h1AnisoBilin L (isoMat3 d) (u₁s - Ws) Ws +
        h1AnisoBilin L (isoMat3 d) (u₂c - Wc) (u₁c - Wc) +
        h1AnisoBilin L (isoMat3 d) (u₂s - Ws) (u₁s - Ws)) := by
    linarith only [hc, hs']
  rw [hneg, abs_neg]
  have hc1 := hcross_bd hwc_c1 (Or.inl rfl) hr2c
  have hc2 := hcross_bd hwc_c1 (Or.inl rfl) hr1c
  have hc3 := hcross_bd hws_c1 (Or.inr rfl) hr2s
  have hc4 := hcross_bd hws_c1 (Or.inr rfl) hr1s
  have hq1 := hquad_bd hr2c hr1c
  have hq2 := hquad_bd hr2s hr1s
  have hsum6 : ∀ {x1 x2 x3 x4 y1 y2 c1 c2 p : ℝ},
      |x1| ≤ c1 * p → |x2| ≤ c1 * p → |x3| ≤ c1 * p → |x4| ≤ c1 * p →
      |y1| ≤ c2 * p → |y2| ≤ c2 * p →
      |x1 + x2 + x3 + x4 + y1 + y2| ≤ (4 * c1 + 2 * c2) * p :=
    fun {x1 x2 x3 x4 y1 y2 c1 c2 p} h1 h2 h3 h4 g1 g2 => by
      have htri : |x1 + x2 + x3 + x4 + y1 + y2| ≤ |x1| + |x2| + |x3| + |x4| + |y1| + |y2| := by
        linarith only [abs_add_le (x1 + x2 + x3 + x4 + y1) y2,
          abs_add_le (x1 + x2 + x3 + x4) y1, abs_add_le (x1 + x2 + x3) x4,
          abs_add_le (x1 + x2) x3, abs_add_le x1 x2]
      linarith only [htri, h1, h2, h3, h4, g1, g2]
  have hres := hsum6 hc1 hc2 hc3 hc4 hq1 hq2
  have h2q : 2 * (2 * C_max * K_res ^ 2) = K_quad := by dsimp only [K_quad]; ring
  rwa [h2q] at hres

/-- **Bottom-Face Normal Derivative Determination for Arbitrary `C^{1,α}` Isotropic Conductivities
(`0 < α ≤ 1`, ZERO Second Derivatives on `γ₁, γ₂`!):**
Using the localized harmonic exponential probes `(normProbeCos, normProbeSin)` at tangential width
`a = s^{1/3}`, weighted Hardy `C¹` a priori residual estimates (`‖∇r_j‖ = O(s^{2/3})`), and the
weak `H¹` Alessandrini identity. -/
theorem iso_bdry_normal_deriv_bottom_face_3D_H1 {L c_min C_max L₁ α : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hL₁ : 0 ≤ L₁) (hα0 : 0 < α) (hα1 : α ≤ 1)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hhol₁ : ∀ x ∈ closedBox3 L, ∀ y ∈ closedBox3 L,
      ‖fderiv ℝ γ₁ x - fderiv ℝ γ₁ y‖ ≤ L₁ * ‖x - y‖ ^ α)
    (hhol₂ : ∀ x ∈ closedBox3 L, ∀ y ∈ closedBox3 L,
      ‖fderiv ℝ γ₂ x - fderiv ℝ γ₂ y‖ ≤ L₁ * ‖x - y‖ ^ α)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min
      (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂))
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2) :
    gradVec γ₁ (pt3 x₀ (-L / 2)) 2 = gradVec γ₂ (pt3 x₀ (-L / 2)) 2 := by
  set p₀ : R3 := pt3 x₀ (-L / 2)
  set d : R3 → ℝ := fun x => γ₁ x - γ₂ x
  have hd_c1 : ContDiff ℝ 1 d := hγ₁.sub hγ₂
  have hd_bdry : ∀ p ∈ boxBdry3 L, d p = 0 := fun p hp =>
    sub_eq_zero.mpr (iso_bdry_value_determination_3D_H1 hL hc_min hγ₁ hγ₂ hbnd₁ hbnd₂ hdtn p hp)
  have hCpos : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd₁ 0).1.trans (hbnd₁ 0).2)
  obtain ⟨B₁, hB₁⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn
    (hγ₁.continuous_fderiv one_ne_zero).norm.continuousOn
  obtain ⟨B₂, hB₂⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn
    (hγ₂.continuous_fderiv one_ne_zero).norm.continuousOn
  set M₁ : ℝ := max (max B₁ B₂) 0
  have hM₁ : 0 ≤ M₁ := le_max_right _ _
  have hgrad_bd₁ : ∀ x ∈ closedBox3 L, ∀ k : Fin 3, |gradVec γ₁ x k| ≤ M₁ := fun x hx k => by
    have hsn : ‖(EuclideanSpace.single k (1 : ℝ) : R3)‖ = 1 := by
      rw [← b3_eq_single]; exact b3.orthonormal.1 k
    have hnorm : |gradVec γ₁ x k| ≤ ‖fderiv ℝ γ₁ x‖ := by
      have h := ContinuousLinearMap.le_opNorm (fderiv ℝ γ₁ x) (EuclideanSpace.single k 1)
      rwa [hsn, mul_one, Real.norm_eq_abs] at h
    have hb := hB₁ x hx; rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
    exact hnorm.trans (hb.trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hgrad_bd₂ : ∀ x ∈ closedBox3 L, ∀ k : Fin 3, |gradVec γ₂ x k| ≤ M₁ := fun x hx k => by
    have hsn : ‖(EuclideanSpace.single k (1 : ℝ) : R3)‖ = 1 := by
      rw [← b3_eq_single]; exact b3.orthonormal.1 k
    have hnorm : |gradVec γ₂ x k| ≤ ‖fderiv ℝ γ₂ x‖ := by
      have h := ContinuousLinearMap.le_opNorm (fderiv ℝ γ₂ x) (EuclideanSpace.single k 1)
      rwa [hsn, mul_one, Real.norm_eq_abs] at h
    have hb := hB₂ x hx; rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
    exact hnorm.trans (hb.trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hgrad_d_sub : ∀ x : R3, gradVec d x 2 = gradVec γ₁ x 2 - gradVec γ₂ x 2 := fun x => by
    unfold gradVec d
    rw [fderiv_fun_sub (hγ₁.differentiable one_ne_zero x) (hγ₂.differentiable one_ne_zero x)]
    rfl
  have hd_taylor := normProbe_d_taylor hL hL₁ hα0 hγ₁ hγ₂ hd_bdry hgrad_bd₁ hgrad_bd₂
    hhol₁ hhol₂ hx0 hx1
  set r₀ : ℝ := L / 2
  have hr₀ : 0 < r₀ := by positivity
  set margin : ℝ := min (L / 2 - |x₀ 0|) (L / 2 - |x₀ 1|)
  have hmargin : 0 < margin := lt_min (sub_pos.mpr hx0) (sub_pos.mpr hx1)
  set s_max : ℝ := min 1 (min (L / 8) ((margin / 2) ^ 3))
  have hs_max : 0 < s_max := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hasymp : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, 0 < s → s ≤ s_max →
      (1 / 8 : ℝ) * (3 / 4 : ℝ) ^ 18 * |gradVec d p₀ 2| * s ≤ K * s ^ (1 + α / 3) := by
    set K_res : ℝ := ((2 * C_max * (240 + 48 / r₀ + 120 / r₀ ^ 2) +
      24 * M₁ * (2 + 1 / r₀)) * Real.sqrt 8) / c_min
    set K_cross : ℝ := 2 * M₁ * Real.sqrt (64 * (2 + 1 / r₀) ^ 2) * K_res
    set K_quad : ℝ := 4 * C_max * K_res ^ 2
    set K_hol : ℝ := 1792 * L₁ * (2 + 1 / r₀) ^ 2
    set K_tot : ℝ := K_hol + 4 * K_cross + K_quad
    refine ⟨K_tot, by positivity, fun s hs hss => ?_⟩
    have hs1 : s ≤ 1 := hss.trans (min_le_left _ _)
    have hsL : s ≤ L / 8 := hss.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hsm : s ≤ (margin / 2) ^ 3 := hss.trans ((min_le_right _ _).trans (min_le_right _ _))
    set a : ℝ := s ^ (1 / 3 : ℝ)
    have ha_margin : a ≤ margin / 2 := by
      have h1 := Real.rpow_le_rpow hs.le hsm (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast (margin / 2) 3, ← Real.rpow_mul (by positivity)] at h1
      simpa [a] using h1
    have ha_x0 : |x₀ 0| + a < L / 2 := by
      have : margin ≤ L / 2 - |x₀ 0| := min_le_left _ _; linarith
    have ha_x1 : |x₀ 1| + a < L / 2 := by
      have : margin ≤ L / 2 - |x₀ 1| := min_le_right _ _; linarith
    let G : R3 → ℝ := fun x =>
      (∑ k : Fin 3, (gradVec (normProbeCos L x₀ s) x k) ^ 2) +
      (∑ k : Fin 3, (gradVec (normProbeSin L x₀ s) x k) ^ 2)
    have hG_c : Continuous G :=
      (continuous_finsetSum Finset.univ fun k _ =>
        (continuous_gradVec_coord_h1 ((contDiff_normProbeCos L x₀ s).of_le (by norm_num)) k).pow
          2).add
      (continuous_finsetSum Finset.univ fun k _ =>
        (continuous_gradVec_coord_h1 ((contDiff_normProbeSin L x₀ s).of_le (by norm_num)) k).pow 2)
    set I_main : ℝ := ∫ x in boxSetND b3 L, d x * G x
    set J : ℝ := ∫ x in boxSetND b3 L, (x 2 + L / 2) * G x
    set I_hol : ℝ := ∫ x in boxSetND b3 L, (d x - gradVec d p₀ 2 * (x 2 + L / 2)) * G x
    have hImain_bd : |I_main| ≤ (4 * K_cross + K_quad) * s ^ (1 + α / 3) :=
      normProbe_alessandrini_main_bound hL hc_min hM₁ hα1 hs hs1 ha_x0 ha_x1 hγ₁ hγ₂
        hbnd₁ hbnd₂ hgrad_bd₁ hgrad_bd₂ (fun x hx => (hd_taylor x hx).1) hdtn
    have hImain_split : I_main = gradVec d p₀ 2 * J + I_hol := by
      have hi1 : IntegrableOn (fun x => gradVec d p₀ 2 * ((x 2 + L / 2) * G x))
          (boxSetND b3 L) volume :=
        integrableOn_boxSetND_real_3D L (continuous_const.mul
          (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const).mul hG_c))
      have hi2 : IntegrableOn (fun x => (d x - gradVec d p₀ 2 * (x 2 + L / 2)) * G x)
          (boxSetND b3 L) volume :=
        integrableOn_boxSetND_real_3D L ((hd_c1.continuous.sub (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add continuous_const))).mul hG_c)
      have hcomb : I_main =
          (∫ x in boxSetND b3 L, gradVec d p₀ 2 * ((x 2 + L / 2) * G x)) + I_hol := by
        dsimp only [I_main, I_hol]
        rw [← integral_add hi1 hi2]
        refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by ring
      rw [hcomb, integral_const_mul]
    have hJ_lb : (1 / 8 : ℝ) * (3 / 4 : ℝ) ^ 18 * s ≤ J :=
      normProbe_main_term_lb hL hs hs1 hsL ha_x0 ha_x1
    have hIhol_bd : |I_hol| ≤ K_hol * s ^ (1 + α / 3) :=
      normProbe_hol_rem_ub hL hL₁ hα0 hα1 hs hs1 ha_x0 ha_x1 hd_c1.continuous
        (fun x hx => (hd_taylor x hx).2)
    have hJ_nn : 0 ≤ J := (by positivity : (0 : ℝ) ≤ (1 / 8 : ℝ) * (3 / 4 : ℝ) ^ 18 * s).trans hJ_lb
    have hgrad_J : |gradVec d p₀ 2| * J ≤ |I_main| + |I_hol| := by
      have heq : gradVec d p₀ 2 * J = I_main - I_hol := by linarith only [hImain_split]
      rw [← abs_of_nonneg hJ_nn, ← abs_mul, heq]
      exact abs_sub _ _
    have hcomb_final : ∀ {g j im ih c0 s' kh kc kq p : ℝ},
        c0 * s' ≤ j → 0 ≤ g → g * j ≤ im + ih → im ≤ (4 * kc + kq) * p → ih ≤ kh * p →
        c0 * g * s' ≤ (kh + 4 * kc + kq) * p :=
      fun {g j im ih c0 s' kh kc kq p} hj hg hgj him hih => by
        have hm := mul_le_mul_of_nonneg_left hj hg
        linarith only [hm, hgj, him, hih]
    exact hcomb_final hJ_lb (abs_nonneg _) hgrad_J hImain_bd hIhol_bd
  obtain ⟨K, hK, hK_bd⟩ := hasymp
  by_contra hne
  set c₀ : ℝ := (1 / 8 : ℝ) * (3 / 4 : ℝ) ^ 18
  have hc₀ : 0 < c₀ := by positivity
  have hpos : 0 < c₀ * |gradVec d p₀ 2| := by
    have hne' : gradVec d p₀ 2 ≠ 0 := by
      rw [hgrad_d_sub p₀]; exact sub_ne_zero.mpr hne
    exact mul_pos hc₀ (abs_pos.mpr hne')
  set s : ℝ := min s_max ((c₀ * |gradVec d p₀ 2| / (2 * (K + 1))) ^ (3 / α))
  have hs : 0 < s := lt_min hs_max (Real.rpow_pos_of_pos (by positivity) _)
  have hbd := hK_bd s hs (min_le_left _ _)
  have hs_le : s ≤ (c₀ * |gradVec d p₀ 2| / (2 * (K + 1))) ^ (3 / α) := min_le_right _ _
  have hpow : s ^ (α / 3) ≤ c₀ * |gradVec d p₀ 2| / (2 * (K + 1)) := by
    have h1 := Real.rpow_le_rpow hs.le hs_le (by positivity : 0 ≤ α / 3)
    rw [← Real.rpow_mul (by positivity)] at h1
    have hexp : (3 / α) * (α / 3) = 1 := by field_simp [hα0.ne']
    rwa [hexp, Real.rpow_one] at h1
  have hsplit : s ^ (1 + α / 3) = s * s ^ (α / 3) := by
    rw [Real.rpow_add hs, Real.rpow_one]
  rw [hsplit] at hbd
  have hKs : K * s ^ (α / 3) < c₀ * |gradVec d p₀ 2| := by
    calc K * s ^ (α / 3) ≤ (K + 1) * (c₀ * |gradVec d p₀ 2| / (2 * (K + 1))) :=
          mul_le_mul (by linarith) hpow (Real.rpow_nonneg hs.le _) (by positivity)
      _ = c₀ * |gradVec d p₀ 2| / 2 := by field_simp [show K + 1 ≠ 0 by positivity]
      _ < c₀ * |gradVec d p₀ 2| := half_lt_self hpos
  have h1 := mul_lt_mul_of_pos_right hKs hs
  have h2 : K * (s * s ^ (α / 3)) = (K * s ^ (α / 3)) * s := by ring
  rw [h2] at hbd
  linarith only [hbd, h1]

/-- **Full First-Order Boundary Determination (`fderiv ℝ γ₁ = fderiv ℝ γ₂` on All of `∂Q_L`,
Including Faces, Edges, and Corners):**
Combines tangential differentiation of `iso_bdry_value_determination_3D_H1`, normal derivative
determination via `iso_bdry_normal_deriv_bottom_face_3D_H1`, 6-face cube symmetry via `faceIso`,
and continuity of `fderiv` along shrinking sequences to all edges and corners. -/
theorem iso_bdry_fderiv_determination_3D_H1 {L c_min C_max L₁ α : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hL₁ : 0 ≤ L₁) (hα0 : 0 < α) (hα1 : α ≤ 1)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hhol₁ : ∀ x ∈ closedBox3 L, ∀ y ∈ closedBox3 L,
      ‖fderiv ℝ γ₁ x - fderiv ℝ γ₁ y‖ ≤ L₁ * ‖x - y‖ ^ α)
    (hhol₂ : ∀ x ∈ closedBox3 L, ∀ y ∈ closedBox3 L,
      ‖fderiv ℝ γ₂ x - fderiv ℝ γ₂ y‖ ≤ L₁ * ‖x - y‖ ^ α)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min
      (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂)) :
    ∀ p ∈ boxBdry3 L, fderiv ℝ γ₁ p = fderiv ℝ γ₂ p := by
  have hopen_bot : ∀ {f₁ f₂ : R3 → ℝ} (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
      (hb₁ : ∀ x, c_min ≤ f₁ x ∧ f₁ x ≤ C_max) (hb₂ : ∀ x, c_min ≤ f₂ x ∧ f₂ x ≤ C_max),
      (∀ x ∈ closedBox3 L, ∀ y ∈ closedBox3 L,
        ‖fderiv ℝ f₁ x - fderiv ℝ f₁ y‖ ≤ L₁ * ‖x - y‖ ^ α) →
      (∀ x ∈ closedBox3 L, ∀ y ∈ closedBox3 L,
        ‖fderiv ℝ f₂ x - fderiv ℝ f₂ y‖ ≤ L₁ * ‖x - y‖ ^ α) →
      HasEqualWeakH1AnisoDtN hL hc_min
        (continuous_isoMat3 hf₁.continuous) (continuous_isoMat3 hf₂.continuous)
        (isAnisoElliptic_isoMat3 hb₁) (isAnisoElliptic_isoMat3 hb₂) →
      ∀ {x₀ : R2}, |x₀ 0| < L / 2 → |x₀ 1| < L / 2 →
      fderiv ℝ f₁ (pt3 x₀ (-L / 2)) = fderiv ℝ f₂ (pt3 x₀ (-L / 2)) := by
    intro f₁ f₂ hf₁ hf₂ hb₁ hb₂ hh₁ hh₂ hd x₀ hx0 hx1
    set p₀ : R3 := pt3 x₀ (-L / 2)
    have hval := iso_bdry_value_determination_3D_H1 hL hc_min hf₁ hf₂ hb₁ hb₂ hd
    have hgrad_eq : ∀ k : Fin 3, gradVec f₁ p₀ k = gradVec f₂ p₀ k := by
      intro k
      fin_cases k
      · set δ : ℝ := L / 2 - |x₀ 0|
        have hδ : 0 < δ := sub_pos.mpr hx0
        have hev : (fun t : ℝ => f₁ (p₀ + t • EuclideanSpace.single 0 1)) =ᶠ[𝓝 0]
            (fun t : ℝ => f₂ (p₀ + t • EuclideanSpace.single 0 1)) := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
          refine hval _ ⟨?_, 2, ?_⟩
          · rw [mem_closedBox3_abs_iff]; intro m; fin_cases m
            · have h0 : (p₀ + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = x₀ 0 + t := by
                simp [p₀]
              change |(p₀ + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0| ≤ L / 2
              dsimp only [δ] at ht
              rw [h0]; exact (abs_add_le _ _).trans (by linarith [ht.le])
            · have h1 : (p₀ + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1 = x₀ 1 := by
                simp [p₀]
              change |(p₀ + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1| ≤ L / 2
              rw [h1]; exact hx1.le
            · have h2 : (p₀ + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2 = -L / 2 := by
                simp [p₀]
              change |(p₀ + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2| ≤ L / 2
              rw [h2, neg_div, abs_neg, abs_of_pos (by linarith : 0 < L / 2)]
          · have h2 : (p₀ + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2 = -L / 2 := by
              simp [p₀]
            rw [h2, neg_div, abs_neg, abs_of_pos (by linarith : 0 < L / 2)]
        have hd1 : HasDerivAt (fun t : ℝ => f₁ (p₀ + t • EuclideanSpace.single 0 1))
            (gradVec f₁ p₀ 0) 0 := by
          have hl : HasDerivAt (fun t : ℝ => p₀ + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
              (EuclideanSpace.single 0 1) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
              (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add p₀
          have hf' : HasFDerivAt f₁ (fderiv ℝ f₁ p₀)
              (p₀ + (0 : ℝ) • EuclideanSpace.single 0 1) := by
            rw [zero_smul, add_zero]; exact (hf₁.differentiable one_ne_zero p₀).hasFDerivAt
          exact hf'.comp_hasDerivAt 0 hl
        have hd2 : HasDerivAt (fun t : ℝ => f₂ (p₀ + t • EuclideanSpace.single 0 1))
            (gradVec f₂ p₀ 0) 0 := by
          have hl : HasDerivAt (fun t : ℝ => p₀ + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
              (EuclideanSpace.single 0 1) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
              (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add p₀
          have hf' : HasFDerivAt f₂ (fderiv ℝ f₂ p₀)
              (p₀ + (0 : ℝ) • EuclideanSpace.single 0 1) := by
            rw [zero_smul, add_zero]; exact (hf₂.differentiable one_ne_zero p₀).hasFDerivAt
          exact hf'.comp_hasDerivAt 0 hl
        change gradVec f₁ p₀ 0 = gradVec f₂ p₀ 0
        rw [← hd1.deriv, ← hd2.deriv]
        exact hev.deriv_eq
      · set δ : ℝ := L / 2 - |x₀ 1|
        have hδ : 0 < δ := sub_pos.mpr hx1
        have hev : (fun t : ℝ => f₁ (p₀ + t • EuclideanSpace.single 1 1)) =ᶠ[𝓝 0]
            (fun t : ℝ => f₂ (p₀ + t • EuclideanSpace.single 1 1)) := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
          refine hval _ ⟨?_, 2, ?_⟩
          · rw [mem_closedBox3_abs_iff]; intro m; fin_cases m
            · have h0 : (p₀ + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 = x₀ 0 := by
                simp [p₀]
              change |(p₀ + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0| ≤ L / 2
              rw [h0]; exact hx0.le
            · have h1 : (p₀ + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = x₀ 1 + t := by
                simp [p₀]
              change |(p₀ + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1| ≤ L / 2
              dsimp only [δ] at ht
              rw [h1]; exact (abs_add_le _ _).trans (by linarith [ht.le])
            · have h2 : (p₀ + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 2 = -L / 2 := by
                simp [p₀]
              change |(p₀ + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 2| ≤ L / 2
              rw [h2, neg_div, abs_neg, abs_of_pos (by linarith : 0 < L / 2)]
          · have h2 : (p₀ + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 2 = -L / 2 := by
              simp [p₀]
            rw [h2, neg_div, abs_neg, abs_of_pos (by linarith : 0 < L / 2)]
        have hd1 : HasDerivAt (fun t : ℝ => f₁ (p₀ + t • EuclideanSpace.single 1 1))
            (gradVec f₁ p₀ 1) 0 := by
          have hl : HasDerivAt (fun t : ℝ => p₀ + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
              (EuclideanSpace.single 1 1) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
              (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).const_add p₀
          have hf' : HasFDerivAt f₁ (fderiv ℝ f₁ p₀)
              (p₀ + (0 : ℝ) • EuclideanSpace.single 1 1) := by
            rw [zero_smul, add_zero]; exact (hf₁.differentiable one_ne_zero p₀).hasFDerivAt
          exact hf'.comp_hasDerivAt 0 hl
        have hd2 : HasDerivAt (fun t : ℝ => f₂ (p₀ + t • EuclideanSpace.single 1 1))
            (gradVec f₂ p₀ 1) 0 := by
          have hl : HasDerivAt (fun t : ℝ => p₀ + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
              (EuclideanSpace.single 1 1) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
              (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).const_add p₀
          have hf' : HasFDerivAt f₂ (fderiv ℝ f₂ p₀)
              (p₀ + (0 : ℝ) • EuclideanSpace.single 1 1) := by
            rw [zero_smul, add_zero]; exact (hf₂.differentiable one_ne_zero p₀).hasFDerivAt
          exact hf'.comp_hasDerivAt 0 hl
        change gradVec f₁ p₀ 1 = gradVec f₂ p₀ 1
        rw [← hd1.deriv, ← hd2.deriv]
        exact hev.deriv_eq
      · exact iso_bdry_normal_deriv_bottom_face_3D_H1 hL hc_min hL₁ hα0 hα1 hf₁ hf₂ hb₁ hb₂
          hh₁ hh₂ hd hx0 hx1
    ext v
    have hv : v = ∑ k : Fin 3, v k • EuclideanSpace.single k (1 : ℝ) := by
      ext m
      simp only [Fin.sum_univ_three]
      fin_cases m <;> simp
    rw [hv, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul]; exact congrArg (v k • ·) (hgrad_eq k)
  have hopen_face : ∀ (j : Fin 3) (neg : Bool) (x₀ : R2),
      |x₀ 0| < L / 2 → |x₀ 1| < L / 2 →
      fderiv ℝ γ₁ (faceIso j neg (pt3 x₀ (-L / 2))) =
        fderiv ℝ γ₂ (faceIso j neg (pt3 x₀ (-L / 2))) := by
    intro j neg x₀ hx0 hx1
    set T := faceIso j neg
    have hT : ContDiff ℝ 1 T := T.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
    have hT_box : ∀ x ∈ closedBox3 L, T x ∈ closedBox3 L := fun x hx => by
      rw [mem_closedBox3_abs_iff] at hx ⊢
      intro m
      rw [faceIso_apply, abs_mul]
      have h1 : |if m = j then (if neg then (-1 : ℝ) else 1) else 1| = 1 := by
        split_ifs <;> cases neg <;> norm_num
      rw [h1, one_mul]; exact hx _
    have hfderiv_comp : ∀ {γ : R3 → ℝ}, ContDiff ℝ 1 γ → ∀ x : R3,
        fderiv ℝ (γ ∘ T) x = (fderiv ℝ γ (T x)).comp T.toContinuousLinearMap := fun hγ x => by
      have h1 := (hγ.differentiable one_ne_zero (T x)).hasFDerivAt.comp x
        T.toContinuousLinearMap.hasFDerivAt
      exact h1.fderiv
    have hhol_comp : ∀ {γ : R3 → ℝ}, ContDiff ℝ 1 γ →
        (∀ x ∈ closedBox3 L, ∀ y ∈ closedBox3 L,
          ‖fderiv ℝ γ x - fderiv ℝ γ y‖ ≤ L₁ * ‖x - y‖ ^ α) →
        ∀ x ∈ closedBox3 L, ∀ y ∈ closedBox3 L,
          ‖fderiv ℝ (γ ∘ T) x - fderiv ℝ (γ ∘ T) y‖ ≤ L₁ * ‖x - y‖ ^ α :=
      fun {γ} hγ hh x hx y hy => by
        rw [hfderiv_comp hγ x, hfderiv_comp hγ y, ← ContinuousLinearMap.sub_comp]
        have h1 : ‖(fderiv ℝ γ (T x) - fderiv ℝ γ (T y)).comp T.toContinuousLinearMap‖ ≤
            ‖fderiv ℝ γ (T x) - fderiv ℝ γ (T y)‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
          change ‖(fderiv ℝ γ (T x) - fderiv ℝ γ (T y)) (T v)‖ ≤ _
          exact (ContinuousLinearMap.le_opNorm _ (T v)).trans_eq (by rw [T.norm_map])
        have hdist : ‖T x - T y‖ = ‖x - y‖ := by rw [← map_sub, T.norm_map]
        exact h1.trans ((hh (T x) (hT_box x hx) (T y) (hT_box y hy)).trans_eq (by rw [hdist]))
    have hbot := hopen_bot (hγ₁.comp hT) (hγ₂.comp hT)
      (fun x => hbnd₁ (T x)) (fun x => hbnd₂ (T x))
      (hhol_comp hγ₁ hhol₁) (hhol_comp hγ₂ hhol₂)
      (hasEqualWeakH1AnisoDtN_comp_faceIso hL hc_min j neg hγ₁.continuous hγ₂.continuous
        hbnd₁ hbnd₂ hdtn) hx0 hx1
    rw [hfderiv_comp hγ₁, hfderiv_comp hγ₂] at hbot
    ext v
    have hv := congrArg (fun L_clm => L_clm (T.symm v)) hbot
    change (fderiv ℝ γ₁ (T (pt3 x₀ (-L / 2)))) (T (T.symm v)) =
      (fderiv ℝ γ₂ (T (pt3 x₀ (-L / 2)))) (T (T.symm v)) at hv
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hv
  intro p ⟨hp_cl, j, hj⟩
  have hσ : p j = L / 2 ∨ p j = -L / 2 := by
    rcases abs_cases (p j) with ⟨h, _⟩ | ⟨h, _⟩ <;> [left; right] <;> linarith
  set neg : Bool := decide (p j = L / 2)
  set σ : ℝ := p j
  have hneg_val : (if neg then (-1 : ℝ) else 1) * (-L / 2) = σ := by
    rcases hσ with hpos | hneg
    · have : neg = true := decide_eq_true hpos
      rw [this]; simp only [↓reduceIte, σ, hpos]; ring
    · have : neg = false := decide_eq_false (by linarith)
      rw [this]; simp [σ, hneg]
  have htend : Tendsto (fun n : ℕ =>
      (1 - 1 / ((n : ℝ) + 2)) • (p - σ • b3 j) + σ • b3 j) atTop (𝓝 p) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop))
    simpa using (h1.smul_const (p - σ • b3 j)).add_const (σ • b3 j)
  have heq_n : ∀ n : ℕ,
      fderiv ℝ γ₁ ((1 - 1 / ((n : ℝ) + 2)) • (p - σ • b3 j) + σ • b3 j) =
      fderiv ℝ γ₂ ((1 - 1 / ((n : ℝ) + 2)) • (p - σ • b3 j) + σ • b3 j) := by
    intro n
    set c : ℝ := 1 - 1 / ((n : ℝ) + 2)
    have hc0 : 0 < c := by dsimp only [c]; rw [sub_pos, div_lt_one (by positivity)]; linarith
    have hc1 : c < 1 := by dsimp only [c]; rw [sub_lt_self_iff]; positivity
    set q : R3 := c • (p - σ • b3 j) + σ • b3 j
    set y : R3 := (faceIso j neg).symm q
    set x₀ : R2 := WithLp.toLp 2 ![y 0, y 1]
    have hq_j : q j = σ := by
      simp [q, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, σ]
    have hq_other : ∀ m : Fin 3, m ≠ j → q m = c * p m := fun m hm => by
      simp [q, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hm]
    have hy2 : y 2 = -L / 2 := by
      simp only [y, faceIso_symm_apply, ↓reduceIte, Equiv.swap_apply_right, hq_j]
      cases hneg_b : neg
      · simp [hneg_b] at hneg_val; simp; linarith
      · simp [hneg_b] at hneg_val; simp; linarith
    have hpt3 : pt3 x₀ (-L / 2) = y := by
      ext m; fin_cases m
      · simp [x₀]
      · simp [x₀]
      · simp [hy2]
    have hx_lt : ∀ k : Fin 2, |x₀ k| < L / 2 := fun k => by
      have hxk : x₀ k = y k.castSucc := by fin_cases k <;> rfl
      rw [hxk]
      have hne2 : (k.castSucc : Fin 3) ≠ 2 := by fin_cases k <;> decide
      have hsw_ne : Equiv.swap j 2 k.castSucc ≠ j := by
        intro h; have := congrArg (Equiv.swap j 2) h
        simp only [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
        exact hne2 this
      rw [faceIso_symm_apply]
      simp only [hne2, ↓reduceIte, one_mul, hq_other _ hsw_ne, abs_mul, abs_of_pos hc0]
      have hpb : |p (Equiv.swap j 2 k.castSucc)| ≤ L / 2 := mem_closedBox3_abs_iff.mp hp_cl _
      nlinarith [abs_nonneg (p (Equiv.swap j 2 k.castSucc))]
    have hmap : faceIso j neg (pt3 x₀ (-L / 2)) = q := by
      rw [hpt3]; exact (faceIso j neg).apply_symm_apply q
    rw [← hmap]
    exact hopen_face j neg x₀ (hx_lt 0) (hx_lt 1)
  have h1 := ((hγ₁.continuous_fderiv one_ne_zero).tendsto p).comp htend
  have h2 := (((hγ₂.continuous_fderiv one_ne_zero).tendsto p).comp htend).congr fun n =>
    (heq_n n).symm
  exact tendsto_nhds_unique h1 h2

end BoundaryDetermination3D


/-! ## Section 3: Corner-Safe `C^{1,α}` Gluing, Unconditional 3D Calderón & Non-Vacuity -/

section UnconditionalCalderon3D

/-- Proof-irrelevance of the weak conormal DtN pairing with respect to the uniform ellipticity
constants `(c_min, C_max)`. -/
private lemma weakAnisoDtNPairing_congr_bounds {L c₁ C₁ c₂ C₂ : ℝ} (hL : 0 < L)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {A : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE₁ : IsAnisoElliptic c₁ C₁ A) (hE₂ : IsAnisoElliptic c₂ C₂ A) (g h : H1Box3 L) :
    weakAnisoDtNPairing hL hc₁ hA hE₁ g h = weakAnisoDtNPairing hL hc₂ hA hE₂ g h := by
  unfold weakAnisoDtNPairing
  have hu : weakAnisoDirichletLift hL hc₁ hA hE₁ g = weakAnisoDirichletLift hL hc₂ hA hE₂ g := by
    have huniq := (exists_unique_weakAnisoDirichletLift hL hc₂ hA hE₂ g).choose_spec.2
    exact huniq _ ⟨weakAnisoDirichletLift_sub_mem hL hc₁ hA hE₁ g,
      weakAnisoDirichletLift_harmonic hL hc₁ hA hE₁ g⟩
  rw [hu]

private lemma hasEqualWeakH1AnisoDtN_congr_bounds {L c₁ C₁ c₂ C₂ : ℝ} (hL : 0 < L)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c₁ C₁ A₁) (hE₂ : IsAnisoElliptic c₁ C₁ A₂)
    (hE₁' : IsAnisoElliptic c₂ C₂ A₁) (hE₂' : IsAnisoElliptic c₂ C₂ A₂)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc₁ hA₁ hA₂ hE₁ hE₂) :
    HasEqualWeakH1AnisoDtN hL hc₂ hA₁ hA₂ hE₁' hE₂' := fun g h hg hh => by
  rw [← weakAnisoDtNPairing_congr_bounds hL hc₁ hc₂ hA₁ hE₁ hE₁',
    ← weakAnisoDtNPairing_congr_bounds hL hc₁ hc₂ hA₂ hE₂ hE₂']
  exact hdtn g h hg hh

private lemma convex_closedBox3 (L : ℝ) : Convex ℝ (closedBox3 L) := by
  intro x hx y hy a b ha hb hab
  rw [mem_closedBox3_iff] at hx hy ⊢
  intro j
  have hxj := hx j; have hyj := hy j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor <;> nlinarith

/-- **Closed-Form Cube Boundary Crossing on a Line Segment:**
For any `x ∈ closedBox3 L` and `y ∉ closedBox3 L`, the line segment `[x, y]` meets `boxBdry3 L` at
an explicit point `z = x + t* • (y - x)` (computed via `min_j t_j` over exiting coordinates) with
`‖x - z‖ ≤ ‖x - y‖` and `‖y - z‖ ≤ ‖x - y‖` — valid uniformly across all faces, edges, and
corners! -/
private lemma exists_boxBdry3_on_segment {L : ℝ} (hL : 0 < L) {x y : R3}
    (hx : x ∈ closedBox3 L) (hy : y ∉ closedBox3 L) :
    ∃ z ∈ boxBdry3 L, ‖x - z‖ ≤ ‖x - y‖ ∧ ‖y - z‖ ≤ ‖x - y‖ := by
  have hx_abs := mem_closedBox3_abs_iff.mp hx
  have hy_ex : ∃ j : Fin 3, L / 2 < |y j| := by
    by_contra hall; push Not at hall
    exact hy (mem_closedBox3_abs_iff.mpr hall)
  let S : Finset (Fin 3) := Finset.univ.filter fun j => L / 2 < |y j|
  have hSne : S.Nonempty := by
    obtain ⟨j, hj⟩ := hy_ex
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let sval : Fin 3 → ℝ := fun j => if L / 2 < y j then L / 2 else -L / 2
  let τ : Fin 3 → ℝ := fun j => (sval j - x j) / (y j - x j)
  have hτ_mem : ∀ j ∈ S, 0 ≤ τ j ∧ τ j < 1 := by
    intro j hj
    have hj_gt : L / 2 < |y j| := (Finset.mem_filter.mp hj).2
    have hxj := abs_le.mp (hx_abs j)
    dsimp only [τ, sval]
    by_cases hpos : L / 2 < y j
    · simp only [hpos, ↓reduceIte]
      have hden : 0 < y j - x j := by linarith
      exact ⟨div_nonneg (by linarith) hden.le, (div_lt_one hden).mpr (by linarith)⟩
    · simp only [hpos, ↓reduceIte]
      have hneg : y j < -L / 2 := by
        rcases abs_cases (y j) with ⟨heq, _⟩ | ⟨heq, _⟩ <;> linarith
      have hden : y j - x j < 0 := by linarith
      exact ⟨div_nonneg_of_nonpos (by linarith) hden.le,
        (div_lt_iff_of_neg hden).mpr (by linarith)⟩
  obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image S τ hSne
  set t : ℝ := τ j₀
  have ht0 : 0 ≤ t := (hτ_mem j₀ hj₀).1
  have ht1 : t < 1 := (hτ_mem j₀ hj₀).2
  set z : R3 := x + t • (y - x)
  have hz_cl : z ∈ closedBox3 L := by
    rw [mem_closedBox3_abs_iff]
    intro j
    have hxj := abs_le.mp (hx_abs j)
    have hzj : z j = x j + t * (y j - x j) := by
      simp [z, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]
    by_cases hjS : j ∈ S
    · have htle : t ≤ τ j := hmin j hjS
      have hj_gt : L / 2 < |y j| := (Finset.mem_filter.mp hjS).2
      rw [hzj, abs_le]
      by_cases hpos : L / 2 < y j
      · have hden : 0 < y j - x j := by linarith
        have hτj : τ j = (L / 2 - x j) / (y j - x j) := by simp [τ, sval, hpos]
        have hmul_le : t * (y j - x j) ≤ L / 2 - x j := by
          have := (le_div_iff₀ hden).mp (hτj ▸ htle); linarith
        exact ⟨by nlinarith, by linarith⟩
      · have hneg : y j < -L / 2 := by
          rcases abs_cases (y j) with ⟨heq, _⟩ | ⟨heq, _⟩ <;> linarith
        have hden : y j - x j < 0 := by linarith
        have hτj : τ j = (-L / 2 - x j) / (y j - x j) := by simp [τ, sval, hpos]
        have hmul_ge : -L / 2 - x j ≤ t * (y j - x j) := by
          have := mul_le_mul_of_nonpos_right htle hden.le
          rw [hτj, div_mul_cancel₀ _ hden.ne] at this; exact this
        exact ⟨by linarith, by nlinarith⟩
    · have hyj : |y j| ≤ L / 2 := by
        by_contra hlt; push Not at hlt
        exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
      have hconv_j : z j = (1 - t) * x j + t * y j := by rw [hzj]; ring
      rw [hconv_j]
      calc |(1 - t) * x j + t * y j|
          ≤ |(1 - t) * x j| + |t * y j| := abs_add_le _ _
        _ = (1 - t) * |x j| + t * |y j| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
        _ ≤ (1 - t) * (L / 2) + t * (L / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left (hx_abs j) (by linarith))
              (mul_le_mul_of_nonneg_left hyj ht0)
        _ = L / 2 := by ring
  have hz_j0 : |z j₀| = L / 2 := by
    have hj0_gt : L / 2 < |y j₀| := (Finset.mem_filter.mp hj₀).2
    have hne : y j₀ - x j₀ ≠ 0 := fun h => by
      have heq : y j₀ = x j₀ := sub_eq_zero.mp h
      rw [heq] at hj0_gt; linarith [hx_abs j₀]
    have hzj0 : z j₀ = sval j₀ := by
      have h1 : z j₀ = x j₀ + t * (y j₀ - x j₀) := by
        simp [z, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]
      rw [h1]; dsimp only [t, τ]
      rw [div_mul_cancel₀ _ hne]; ring
    rw [hzj0]; dsimp only [sval]
    split_ifs
    · exact abs_of_pos (by linarith)
    · rw [neg_div, abs_neg, abs_of_pos (by linarith)]
  refine ⟨z, ⟨hz_cl, j₀, hz_j0⟩, ?_, ?_⟩
  · have hxz : x - z = (-t) • (y - x) := by dsimp only [z]; module
    rw [hxz, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht0, norm_sub_rev]
    nlinarith [norm_nonneg (x - y)]
  · have hyz : y - z = (1 - t) • (y - x) := by dsimp only [z]; module
    rw [hyz, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), norm_sub_rev]
    nlinarith [norm_nonneg (x - y)]

/-- **Corner-Safe `C^{1,α}` Zero-Extension Gluing Across `∂Q_L`:**
If `d ∈ C¹(ℝ³)` vanishes to first order (`d = 0` and `fderiv ℝ d = 0`) on ALL of `boxBdry3 L`
(including faces, edges, and corners) and `fderiv ℝ d` is `α`-Hölder on `closedBox3 L` with
constant `K`, then `d_ext := Set.indicator (closedBox3 L) d` is **globally `ContDiff ℝ 1`**
on `ℝ³` with `fderiv ℝ d_ext` globally `α`-Hölder on `ℝ³` with the **exact same constant `K`**! -/
private lemma glued_zero_ext_contDiff_and_holder {L K α : ℝ} (hL : 0 < L) (hK : 0 ≤ K)
    (hα0 : 0 < α) {d : R3 → ℝ} (hd : ContDiff ℝ 1 d)
    (hd_bdry : ∀ z ∈ boxBdry3 L, d z = 0)
    (hfd_bdry : ∀ z ∈ boxBdry3 L, fderiv ℝ d z = 0)
    (hhol : ∀ x ∈ closedBox3 L, ∀ y ∈ closedBox3 L,
      ‖fderiv ℝ d x - fderiv ℝ d y‖ ≤ K * ‖x - y‖ ^ α) :
    ContDiff ℝ 1 (Set.indicator (closedBox3 L) d) ∧
    ∀ x y : R3,
      ‖fderiv ℝ (Set.indicator (closedBox3 L) d) x -
       fderiv ℝ (Set.indicator (closedBox3 L) d) y‖ ≤ K * ‖x - y‖ ^ α := by
  let d_ext : R3 → ℝ := Set.indicator (closedBox3 L) d
  let D_ext : R3 → (R3 →L[ℝ] ℝ) := Set.indicator (closedBox3 L) (fderiv ℝ d)
  have hD_hol : ∀ x y : R3, ‖D_ext x - D_ext y‖ ≤ K * ‖x - y‖ ^ α := by
    intro x y
    by_cases hx : x ∈ closedBox3 L
    · by_cases hy : y ∈ closedBox3 L
      · dsimp only [D_ext]
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
        exact hhol x hx y hy
      · obtain ⟨z, hz, hxz, _⟩ := exists_boxBdry3_on_segment hL hx hy
        dsimp only [D_ext]
        rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hy, sub_zero,
          ← sub_zero (fderiv ℝ d x), ← hfd_bdry z hz]
        exact (hhol x hx z hz.1).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hxz hα0.le) hK)
    · by_cases hy : y ∈ closedBox3 L
      · obtain ⟨z, hz, hyz, _⟩ := exists_boxBdry3_on_segment hL hy hx
        dsimp only [D_ext]
        rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hy, zero_sub, norm_neg,
          ← sub_zero (fderiv ℝ d y), ← hfd_bdry z hz, norm_sub_rev x y]
        exact (hhol y hy z hz.1).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hyz hα0.le) hK)
      · dsimp only [D_ext]
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy, sub_self, norm_zero]
        exact mul_nonneg hK (Real.rpow_nonneg (norm_nonneg _) _)
  have hD_cont : Continuous D_ext := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨(ε / (K + 1)) ^ (1 / α), Real.rpow_pos_of_pos (by positivity) _, fun y hy => ?_⟩
    rw [dist_eq_norm] at hy ⊢
    have hpow : ‖y - x‖ ^ α ≤ ε / (K + 1) := by
      have h1 := Real.rpow_le_rpow (norm_nonneg _) hy.le hα0.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one] at h1
      exact h1
    calc ‖D_ext y - D_ext x‖ ≤ K * ‖y - x‖ ^ α := hD_hol y x
      _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hpow hK
      _ < (K + 1) * (ε / (K + 1)) := by
            have : 0 < ε / (K + 1) := by positivity
            nlinarith
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hd_bdry_est : ∀ z ∈ boxBdry3 L, ∀ y ∈ closedBox3 L,
      |d y| ≤ K * ‖y - z‖ ^ α * ‖y - z‖ := by
    intro z hz y hy
    have hseg_sub : segment ℝ z y ⊆ closedBox3 L :=
      (convex_closedBox3 L).segment_subset hz.1 hy
    have hfd_seg : ∀ w ∈ segment ℝ z y, ‖fderiv ℝ d w‖ ≤ K * ‖y - z‖ ^ α := by
      intro w hw
      rw [segment_eq_image] at hw
      obtain ⟨t, ht, rfl⟩ := hw
      have hw_cl : (1 - t) • z + t • y ∈ closedBox3 L :=
        hseg_sub (segment_eq_image ℝ z y ▸ ⟨t, ht, rfl⟩)
      have hsub : (1 - t) • z + t • y - z = t • (y - z) := by module
      have hnorm : ‖(1 - t) • z + t • y - z‖ ≤ ‖y - z‖ := by
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        nlinarith [ht.2, norm_nonneg (y - z)]
      rw [← sub_zero (fderiv ℝ d _), ← hfd_bdry z hz]
      exact (hhol _ hw_cl z hz.1).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hnorm hα0.le) hK)
    have hmvt := (convex_segment z y).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hd.differentiable one_ne_zero w) hfd_seg (left_mem_segment ℝ z y)
      (right_mem_segment ℝ z y)
    rw [hd_bdry z hz, sub_zero, Real.norm_eq_abs] at hmvt
    exact hmvt
  have hhfd : ∀ x : R3, HasFDerivAt d_ext (D_ext x) x := by
    intro x
    by_cases hx : x ∈ closedBox3 L
    · by_cases hb : x ∈ boxBdry3 L
      · have hdx0 : d_ext x = 0 := by
          dsimp only [d_ext]; rw [Set.indicator_of_mem hx, hd_bdry x hb]
        have hDx0 : D_ext x = 0 := by
          dsimp only [D_ext]; rw [Set.indicator_of_mem hx, hfd_bdry x hb]
        rw [hDx0, hasFDerivAt_iff_isLittleO_nhds_zero]
        rw [Asymptotics.isLittleO_iff]
        intro c hc
        filter_upwards [Metric.ball_mem_nhds (0 : R3)
          (Real.rpow_pos_of_pos (div_pos hc (by positivity : 0 < K + 1)) (1 / α))] with h hh
        rw [Metric.mem_ball, dist_zero_right] at hh
        rw [hdx0, zero_apply, sub_zero, sub_zero]
        by_cases hxh : x + h ∈ closedBox3 L
        · dsimp only [d_ext]
          rw [Set.indicator_of_mem hxh, Real.norm_eq_abs]
          have hest := hd_bdry_est x hb (x + h) hxh
          rw [add_sub_cancel_left] at hest
          have hpow : ‖h‖ ^ α ≤ c / (K + 1) := by
            have h1 := Real.rpow_le_rpow (norm_nonneg _) hh.le hα0.le
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one] at h1
            exact h1
          have hKc : K * ‖h‖ ^ α ≤ c := by
            calc K * ‖h‖ ^ α ≤ K * (c / (K + 1)) := mul_le_mul_of_nonneg_left hpow hK
              _ ≤ (K + 1) * (c / (K + 1)) := by
                    have : 0 ≤ c / (K + 1) := by positivity
                    nlinarith
              _ = c := mul_div_cancel₀ c (by positivity)
          exact hest.trans (mul_le_mul_of_nonneg_right hKc (norm_nonneg h))
        · dsimp only [d_ext]
          rw [Set.indicator_of_notMem hxh, norm_zero]
          exact mul_nonneg hc.le (norm_nonneg h)
      · have hint_lt : ∀ j : Fin 3, |x j| < L / 2 := fun j =>
          lt_of_le_of_ne (mem_closedBox3_abs_iff.mp hx j) fun heq => hb ⟨hx, j, heq⟩
        set U : Set R3 := ⋂ j : Fin 3, { y : R3 | |y j| < L / 2 }
        have hU_open : IsOpen U := isOpen_iInter_of_finite fun j =>
          isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.abs) continuous_const
        have hxU : x ∈ U := Set.mem_iInter.mpr hint_lt
        have hev : d_ext =ᶠ[𝓝 x] d := by
          filter_upwards [hU_open.mem_nhds hxU] with y hy
          have hy_cl : y ∈ closedBox3 L :=
            mem_closedBox3_abs_iff.mpr fun j => (Set.mem_iInter.mp hy j).le
          dsimp only [d_ext]; exact Set.indicator_of_mem hy_cl d
        have hDx : D_ext x = fderiv ℝ d x := Set.indicator_of_mem hx (fderiv ℝ d)
        rw [hDx]
        exact (hd.differentiable one_ne_zero x).hasFDerivAt.congr_of_eventuallyEq hev
    · have hopen : IsOpen (closedBox3 L)ᶜ := (isCompact_closedBox3 L).isClosed.isOpen_compl
      have hev : d_ext =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hx] with y hy
        dsimp only [d_ext]; exact Set.indicator_of_notMem hy d
      have hDx : D_ext x = 0 := Set.indicator_of_notMem hx (fderiv ℝ d)
      rw [hDx]
      exact (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev
  have hfderiv_eq : fderiv ℝ d_ext = D_ext := funext fun x => (hhfd x).fderiv
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (hhfd x).differentiableAt, ?_⟩, ?_⟩
  · rw [hfderiv_eq]; exact hD_cont
  · intro x y; rw [hfderiv_eq]; exact hD_hol x y

/-- **Smooth Cube Cutoff Extension of a `C^{1,α}` Conductivity to Background `1`:**
Given any `γ ∈ C¹(ℝ³)` with `c_min ≤ γ ≤ C_max` and `fderiv ℝ γ` `α`-Hölder on `closedBox3 (3 * L)`,
setting `γ_ext x := 1 + boxCutoff3D (3 * L / 4) (5 * L / 4) x * (γ x - 1)` produces a globally
`C^{1,α}(ℝ³)` conductivity agreeing with `γ` on `closedBox3 L`, bounded in
`[min c_min 1, max C_max 1]`, with `tsupport (γ_ext - 1) ⊆ closedBall 0 (3 * L)`. -/
private lemma cutoff_ext_contDiff_and_holder {L c_min C_max L₁ α : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hL₁ : 0 ≤ L₁) (hα0 : 0 < α) (hα1 : α ≤ 1)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hhol : ∀ x ∈ closedBox3 (3 * L), ∀ y ∈ closedBox3 (3 * L),
      ‖fderiv ℝ γ x - fderiv ℝ γ y‖ ≤ L₁ * ‖x - y‖ ^ α) :
    let γ_ext : R3 → ℝ := fun x => 1 + boxCutoff3D (3 * L / 4) (5 * L / 4) x * (γ x - 1)
    ContDiff ℝ 1 γ_ext ∧
    (∀ x ∈ closedBox3 L, γ_ext x = γ x) ∧
    (∀ x, min c_min 1 ≤ γ_ext x ∧ γ_ext x ≤ max C_max 1) ∧
    tsupport (fun x => γ_ext x - 1) ⊆ Metric.closedBall (0 : R3) (3 * L) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : R3, ‖fderiv ℝ γ_ext x - fderiv ℝ γ_ext y‖ ≤ K * ‖x - y‖ ^ α := by
  intro γ_ext
  set a : ℝ := 3 * L / 4
  set b : ℝ := 5 * L / 4
  have hab : a < b := by dsimp only [a, b]; linarith
  set χ : R3 → ℝ := boxCutoff3D a b
  have hχ2 : ContDiff ℝ 2 χ := contDiff_boxCutoff3D a b
  have hχ1 : ContDiff ℝ 1 χ := hχ2.of_le (by norm_num)
  have hγ_ext_c1 : ContDiff ℝ 1 γ_ext :=
    contDiff_const.add (hχ1.mul (hγ.sub contDiff_const))
  have hin : ∀ x ∈ closedBox3 L, γ_ext x = γ x := fun x hx => by
    have h1 : boxCutoff3D (3 * L / 4) (5 * L / 4) x = 1 :=
      boxCutoff3D_eq_one hab fun k => by
        have := mem_closedBox3_abs_iff.mp hx k; dsimp only [a]; linarith
    dsimp only [γ_ext]; rw [h1]; ring
  have hbnd_ext : ∀ x, min c_min 1 ≤ γ_ext x ∧ γ_ext x ≤ max C_max 1 := fun x => by
    obtain ⟨hχ0, hχ1b⟩ := boxCutoff3D_mem_Icc a b x
    obtain ⟨hlo, hhi⟩ := hbnd x
    have heq : γ_ext x = (1 - χ x) * 1 + χ x * γ x := by dsimp only [γ_ext]; ring
    rw [heq]
    have hm1 : min c_min 1 ≤ 1 := min_le_right _ _
    have hm2 : min c_min 1 ≤ γ x := (min_le_left _ _).trans hlo
    have hM1 : 1 ≤ max C_max 1 := le_max_right _ _
    have hM2 : γ x ≤ max C_max 1 := hhi.trans (le_max_left _ _)
    exact ⟨by nlinarith, by nlinarith⟩
  have hsupp : tsupport (fun x => γ_ext x - 1) ⊆ Metric.closedBall (0 : R3) (3 * L) := by
    have hsub1 : Function.support (fun x => γ_ext x - 1) ⊆ closedBox3 (5 * L / 2) := by
      intro x hx
      by_contra hnot
      have hex : ∃ k : Fin 3, b ≤ |x k| := by
        by_contra hall; push Not at hall
        exact hnot (mem_closedBox3_abs_iff.mpr fun k => by
          have := hall k; dsimp only [b] at this; linarith)
      have hχ0 : boxCutoff3D (3 * L / 4) (5 * L / 4) x = 0 := boxCutoff3D_eq_zero hab hex
      exact hx (by dsimp only [γ_ext]; rw [hχ0]; ring)
    have hsub2 : closedBox3 (5 * L / 2) ⊆ Metric.closedBall (0 : R3) (3 * L) := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      have hkb : ∀ k : Fin 3, ‖x k‖ ^ 2 ≤ (5 * L / 4) ^ 2 := fun k => by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (by have := mem_closedBox3_abs_iff.mp hx k; linarith) 2
      have hsq : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 ≤ (3 * L) ^ 2 := by
        have h0 := hkb 0; have h1 := hkb 1; have h2 := hkb 2
        nlinarith [sq_nonneg L]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    exact closure_minimal (hsub1.trans hsub2) Metric.isClosed_closedBall
  -- Global `α`-Hölder continuity of `fderiv ℝ γ_ext` via `closedBox3 (3 * L)` + boundary crossing!
  have hfd_zero_out : ∀ z : R3, z ∉ closedBox3 (5 * L / 2) → fderiv ℝ γ_ext z = 0 := by
    intro z hz
    have hex : ∃ k : Fin 3, b < |z k| := by
      by_contra hall; push Not at hall
      exact hz (mem_closedBox3_abs_iff.mpr fun k => by
        have := hall k; dsimp only [b] at this; linarith)
    obtain ⟨k, hk⟩ := hex
    have hopen : IsOpen { w : R3 | b < |w k| } :=
      isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.abs)
    have hev : γ_ext =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [hopen.mem_nhds hk] with w hw
      have hχ0 : boxCutoff3D (3 * L / 4) (5 * L / 4) w = 0 := boxCutoff3D_eq_zero hab ⟨k, hw.le⟩
      dsimp only [γ_ext]; rw [hχ0]; ring
    rw [hev.fderiv_eq]; exact fderiv_const_apply (1 : ℝ)
  have hfd_bdry3 : ∀ z ∈ boxBdry3 (3 * L), fderiv ℝ γ_ext z = 0 := fun z ⟨_, k, hk⟩ =>
    hfd_zero_out z fun hmem => by
      have := mem_closedBox3_abs_iff.mp hmem k; linarith
  have hfd_out3 : ∀ z : R3, z ∉ closedBox3 (3 * L) → fderiv ℝ γ_ext z = 0 := fun z hz =>
    hfd_zero_out z fun hmem => hz (mem_closedBox3_abs_iff.mpr fun k => by
      have := mem_closedBox3_abs_iff.mp hmem k; linarith)
  have hfd_eq : ∀ x : R3, fderiv ℝ γ_ext x =
      χ x • fderiv ℝ γ x + (γ x - 1) • fderiv ℝ χ x := fun x => by
    have h1 := ((hχ1.differentiable one_ne_zero x).hasFDerivAt.mul
      ((hγ.differentiable one_ne_zero x).hasFDerivAt.sub (hasFDerivAt_const (1 : ℝ) x))).const_add
      (1 : ℝ)
    have hf := h1.fderiv
    change fderiv ℝ γ_ext x = χ x • (fderiv ℝ γ x - 0) + (γ x - 1) • fderiv ℝ χ x at hf
    simpa only [sub_zero] using hf
  have hcomp3 : IsCompact (closedBox3 (3 * L)) := isCompact_closedBox3 (3 * L)
  have hconv3 : Convex ℝ (closedBox3 (3 * L)) := convex_closedBox3 (3 * L)
  obtain ⟨B_γ1, hB_γ1⟩ := hcomp3.exists_bound_of_continuousOn
    (hγ.continuous_fderiv one_ne_zero).norm.continuousOn
  obtain ⟨B_χ1, hB_χ1⟩ := hcomp3.exists_bound_of_continuousOn
    (hχ1.continuous_fderiv one_ne_zero).norm.continuousOn
  have hχ_fderiv_c1 : ContDiff ℝ 1 (fderiv ℝ χ) := hχ2.fderiv_right (m := 1) (by norm_num)
  obtain ⟨B_χ2, hB_χ2⟩ := hcomp3.exists_bound_of_continuousOn
    (hχ_fderiv_c1.continuous_fderiv one_ne_zero).norm.continuousOn
  set M_γ1 : ℝ := max B_γ1 0
  set M_χ1 : ℝ := max B_χ1 0
  set M_χ2 : ℝ := max B_χ2 0
  have hM_γ1 : ∀ z ∈ closedBox3 (3 * L), ‖fderiv ℝ γ z‖ ≤ M_γ1 := fun z hz => by
    have h := hB_γ1 z hz; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  have hM_χ1 : ∀ z ∈ closedBox3 (3 * L), ‖fderiv ℝ χ z‖ ≤ M_χ1 := fun z hz => by
    have h := hB_χ1 z hz; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  have hM_χ2 : ∀ z ∈ closedBox3 (3 * L), ‖fderiv ℝ (fderiv ℝ χ) z‖ ≤ M_χ2 := fun z hz => by
    have h := hB_χ2 z hz; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  have hCpos : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd 0).1.trans (hbnd 0).2)
  set D3 : ℝ := 3 * Real.sqrt 3 * L
  have hD3_pos : 0 < D3 := by positivity
  set K_ext : ℝ := L₁ + (M_χ1 * M_γ1 + (C_max + 1) * M_χ2 + M_γ1 * M_χ1) * D3 ^ (1 - α)
  have hKext_nn : 0 ≤ K_ext := by
    have h1 : 0 ≤ M_γ1 := le_max_right _ _
    have h2 : 0 ≤ M_χ1 := le_max_right _ _
    have h3 : 0 ≤ M_χ2 := le_max_right _ _
    dsimp only [K_ext]; positivity
  have hhol_in3 : ∀ x ∈ closedBox3 (3 * L), ∀ y ∈ closedBox3 (3 * L),
      ‖fderiv ℝ γ_ext x - fderiv ℝ γ_ext y‖ ≤ K_ext * ‖x - y‖ ^ α := by
    intro x hx y hy
    have hxy_le : ‖x - y‖ ≤ D3 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      have hkc : ∀ k : Fin 3, ‖(x - y) k‖ ^ 2 ≤ (3 * L) ^ 2 := fun k => by
        rw [Real.norm_eq_abs, PiLp.sub_apply]
        have hx' := mem_closedBox3_abs_iff.mp hx k
        have hy' := mem_closedBox3_abs_iff.mp hy k
        have hsub : |x k - y k| ≤ 3 * L := (abs_sub _ _).trans (by linarith)
        exact pow_le_pow_left₀ (abs_nonneg _) hsub 2
      have hsq : ‖(x - y) 0‖ ^ 2 + ‖(x - y) 1‖ ^ 2 + ‖(x - y) 2‖ ^ 2 ≤ D3 ^ 2 := by
        have hD3sq : D3 ^ 2 = 27 * L ^ 2 := by
          dsimp only [D3]; rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
        rw [hD3sq]; linarith [hkc 0, hkc 1, hkc 2]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hD3_pos.le)
    have hxy_rpow : ‖x - y‖ ≤ D3 ^ (1 - α) * ‖x - y‖ ^ α := by
      rcases eq_or_lt_of_le (norm_nonneg (x - y)) with h0 | hpos
      · rw [← h0, Real.zero_rpow hα0.ne', mul_zero]
      · have h1 := Real.rpow_le_rpow hpos.le hxy_le (by linarith : 0 ≤ 1 - α)
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hpos.le α)
        rw [← Real.rpow_add hpos, show (1 - α) + α = 1 by ring, Real.rpow_one] at h2
        exact h2
    have hχ_lip : |χ x - χ y| ≤ M_χ1 * ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using hconv3.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hχ1.differentiable one_ne_zero z) hM_χ1 hy hx
    have hγ_lip : |γ x - γ y| ≤ M_γ1 * ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using hconv3.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hγ.differentiable one_ne_zero z) hM_γ1 hy hx
    have hdχ_lip : ‖fderiv ℝ χ x - fderiv ℝ χ y‖ ≤ M_χ2 * ‖x - y‖ :=
      hconv3.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hχ_fderiv_c1.differentiable one_ne_zero z) hM_χ2 hy hx
    have hsplit : fderiv ℝ γ_ext x - fderiv ℝ γ_ext y =
        χ x • (fderiv ℝ γ x - fderiv ℝ γ y) +
        (χ x - χ y) • fderiv ℝ γ y +
        (γ x - 1) • (fderiv ℝ χ x - fderiv ℝ χ y) +
        (γ x - γ y) • fderiv ℝ χ y := by
      rw [hfd_eq x, hfd_eq y]; module
    have ht1 : ‖χ x • (fderiv ℝ γ x - fderiv ℝ γ y)‖ ≤ L₁ * ‖x - y‖ ^ α := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (boxCutoff3D_mem_Icc a b x).1]
      exact (mul_le_mul (boxCutoff3D_mem_Icc a b x).2 (hhol x hx y hy) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    have ht2 : ‖(χ x - χ y) • fderiv ℝ γ y‖ ≤ (M_χ1 * M_γ1) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hχ_lip (hM_γ1 y hy) (norm_nonneg _)
        (mul_nonneg (le_max_right _ _) (norm_nonneg _))).trans_eq (by ring)
    have ht3 : ‖(γ x - 1) • (fderiv ℝ χ x - fderiv ℝ χ y)‖ ≤
        ((C_max + 1) * M_χ2) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hγ1b : |γ x - 1| ≤ C_max + 1 := by
        rw [abs_le]; exact ⟨by linarith [(hbnd x).1], by linarith [(hbnd x).2]⟩
      exact (mul_le_mul hγ1b hdχ_lip (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have ht4 : ‖(γ x - γ y) • fderiv ℝ χ y‖ ≤ (M_γ1 * M_χ1) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hγ_lip (hM_χ1 y hy) (norm_nonneg _)
        (mul_nonneg (le_max_right _ _) (norm_nonneg _))).trans_eq (by ring)
    have hlin_sum : (M_χ1 * M_γ1 + (C_max + 1) * M_χ2 + M_γ1 * M_χ1) * ‖x - y‖ ≤
        (M_χ1 * M_γ1 + (C_max + 1) * M_χ2 + M_γ1 * M_χ1) * D3 ^ (1 - α) * ‖x - y‖ ^ α := by
      have hcoef : 0 ≤ M_χ1 * M_γ1 + (C_max + 1) * M_χ2 + M_γ1 * M_χ1 := by
        have h1 : 0 ≤ M_γ1 := le_max_right _ _
        have h2 : 0 ≤ M_χ1 := le_max_right _ _
        have h3 : 0 ≤ M_χ2 := le_max_right _ _
        positivity
      exact (mul_le_mul_of_nonneg_left hxy_rpow hcoef).trans_eq (by ring)
    have hKdef : K_ext = L₁ + (M_χ1 * M_γ1 + (C_max + 1) * M_χ2 + M_γ1 * M_χ1) * D3 ^ (1 - α) :=
      rfl
    rw [hsplit, hKdef]
    refine ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans ?_
    linarith only [ht1, ht2, ht3, ht4, hlin_sum]
  refine ⟨hγ_ext_c1, hin, hbnd_ext, hsupp, K_ext, hKext_nn, fun x y => ?_⟩
  by_cases hx : x ∈ closedBox3 (3 * L)
  · by_cases hy : y ∈ closedBox3 (3 * L)
    · exact hhol_in3 x hx y hy
    · obtain ⟨z, hz, hxz, _⟩ := exists_boxBdry3_on_segment (by linarith : 0 < 3 * L) hx hy
      rw [hfd_out3 y hy, ← hfd_bdry3 z hz]
      exact (hhol_in3 x hx z hz.1).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hxz hα0.le) hKext_nn)
  · by_cases hy : y ∈ closedBox3 (3 * L)
    · obtain ⟨z, hz, hyz, _⟩ := exists_boxBdry3_on_segment (by linarith : 0 < 3 * L) hy hx
      rw [hfd_out3 x hx, zero_sub, norm_neg, ← sub_zero (fderiv ℝ γ_ext y), ← hfd_bdry3 z hz,
        norm_sub_rev x y]
      exact (hhol_in3 y hy z hz.1).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hyz hα0.le) hKext_nn)
    · rw [hfd_out3 x hx, hfd_out3 y hy, sub_self, norm_zero]
      exact mul_nonneg hKext_nn (Real.rpow_nonneg (norm_nonneg _) _)

/-- **UNCONDITIONAL 3D ROUGH `C^{1,α}` CALDERÓN UNIQUENESS DIRECTLY FROM WEAK `H¹(Q_L)` DtN DATA
(`1 / 2 < α ≤ 1`, ZERO Boundary Normalization `γ = 1` near `∂Q_L`, ZERO Second Derivatives, ZERO
`C²` Dirichlet Solver Assumption!):**
For ANY two positive `C¹(ℝ³)` conductivities `γ₁, γ₂` with `c_min ≤ γ_j ≤ C_max` and `α`-Hölder
gradients on `closedBox3 (3 * L)` (`1/2 < α ≤ 1`), if their weak `H¹(Q_L)` conormal DtN maps agree
on `Q_L`, then **`γ₁ x = γ₂ x` for EVERY `x ∈ closedBox3 L`**! -/
theorem unconditional_rough_c1_alpha_calderon_3D_H1 {L c_min C_max L₁ α : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hL₁ : 0 ≤ L₁) (hα_lo : 1 / 2 < α) (hα_hi : α ≤ 1)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hhol₁ : ∀ x ∈ closedBox3 (3 * L), ∀ y ∈ closedBox3 (3 * L),
      ‖fderiv ℝ γ₁ x - fderiv ℝ γ₁ y‖ ≤ L₁ * ‖x - y‖ ^ α)
    (hhol₂ : ∀ x ∈ closedBox3 (3 * L), ∀ y ∈ closedBox3 (3 * L),
      ‖fderiv ℝ γ₂ x - fderiv ℝ γ₂ y‖ ≤ L₁ * ‖x - y‖ ^ α)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min
      (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂)) :
    ∀ x ∈ closedBox3 L, γ₁ x = γ₂ x := by
  have hα0 : 0 < α := by linarith
  have hsub_L_3L : closedBox3 L ⊆ closedBox3 (3 * L) := fun x hx =>
    mem_closedBox3_abs_iff.mpr fun k => by have := mem_closedBox3_abs_iff.mp hx k; linarith
  have hhol₁_L : ∀ x ∈ closedBox3 L, ∀ y ∈ closedBox3 L,
      ‖fderiv ℝ γ₁ x - fderiv ℝ γ₁ y‖ ≤ L₁ * ‖x - y‖ ^ α := fun x hx y hy =>
    hhol₁ x (hsub_L_3L hx) y (hsub_L_3L hy)
  have hhol₂_L : ∀ x ∈ closedBox3 L, ∀ y ∈ closedBox3 L,
      ‖fderiv ℝ γ₂ x - fderiv ℝ γ₂ y‖ ≤ L₁ * ‖x - y‖ ^ α := fun x hx y hy =>
    hhol₂ x (hsub_L_3L hx) y (hsub_L_3L hy)
  -- Step 1: Boundary value and full first-order derivative determination on all of `∂Q_L`!
  have hbdry_val : ∀ p ∈ boxBdry3 L, γ₁ p = γ₂ p :=
    iso_bdry_value_determination_3D_H1 hL hc_min hγ₁ hγ₂ hbnd₁ hbnd₂ hdtn
  have hbdry_fd : ∀ p ∈ boxBdry3 L, fderiv ℝ γ₁ p = fderiv ℝ γ₂ p :=
    iso_bdry_fderiv_determination_3D_H1 hL hc_min hL₁ hα0 hα_hi hγ₁ hγ₂ hbnd₁ hbnd₂
      hhol₁_L hhol₂_L hdtn
  -- Step 2: Corner-safe `C^{1,α}` zero-extension of `d = γ₂ - γ₁` outside `Q_L`!
  let d : R3 → ℝ := fun x => γ₂ x - γ₁ x
  have hd_c1 : ContDiff ℝ 1 d := hγ₂.sub hγ₁
  have hd_bdry : ∀ p ∈ boxBdry3 L, d p = 0 := fun p hp => sub_eq_zero.mpr (hbdry_val p hp).symm
  have hfd_d : ∀ x : R3, fderiv ℝ d x = fderiv ℝ γ₂ x - fderiv ℝ γ₁ x := fun x =>
    fderiv_fun_sub (hγ₂.differentiable one_ne_zero x) (hγ₁.differentiable one_ne_zero x)
  have hfd_bdry : ∀ p ∈ boxBdry3 L, fderiv ℝ d p = 0 := fun p hp => by
    rw [hfd_d p, hbdry_fd p hp, sub_self]
  have hd_hol : ∀ x ∈ closedBox3 L, ∀ y ∈ closedBox3 L,
      ‖fderiv ℝ d x - fderiv ℝ d y‖ ≤ (2 * L₁) * ‖x - y‖ ^ α := fun x hx y hy => by
    rw [hfd_d x, hfd_d y,
      show (fderiv ℝ γ₂ x - fderiv ℝ γ₁ x) - (fderiv ℝ γ₂ y - fderiv ℝ γ₁ y) =
        (fderiv ℝ γ₂ x - fderiv ℝ γ₂ y) - (fderiv ℝ γ₁ x - fderiv ℝ γ₁ y) by abel]
    exact (norm_sub_le _ _).trans (by linarith [hhol₁_L x hx y hy, hhol₂_L x hx y hy])
  let d_ext : R3 → ℝ := Set.indicator (closedBox3 L) d
  obtain ⟨hd_ext_c1, hd_ext_hol⟩ := glued_zero_ext_contDiff_and_holder hL (by positivity) hα0
    hd_c1 hd_bdry hfd_bdry hd_hol
  -- Step 3: Cutoff extension `γ₁_ext` of `γ₁` to background `1`, and `γ₂_ext := γ₁_ext + d_ext`!
  let γ₁_ext : R3 → ℝ := fun x => 1 + boxCutoff3D (3 * L / 4) (5 * L / 4) x * (γ₁ x - 1)
  obtain ⟨hγ₁e_c1, hγ₁e_in, hγ₁e_bnd, hγ₁e_supp, K₁, hK₁_nn, hγ₁e_hol⟩ :=
    cutoff_ext_contDiff_and_holder hL hc_min hL₁ hα0 hα_hi hγ₁ hbnd₁ hhol₁
  let γ₂_ext : R3 → ℝ := fun x => γ₁_ext x + d_ext x
  have hγ₂e_c1 : ContDiff ℝ 1 γ₂_ext := hγ₁e_c1.add hd_ext_c1
  have hγ₂e_in : ∀ x ∈ closedBox3 L, γ₂_ext x = γ₂ x := fun x hx => by
    have h1 : γ₁_ext x = γ₁ x := hγ₁e_in x hx
    dsimp only [γ₂_ext, d_ext]
    rw [Set.indicator_of_mem hx, h1]; dsimp only [d]; ring
  set c_min' : ℝ := min c_min 1
  set C_max' : ℝ := max C_max 1
  have hc_min' : 0 < c_min' := lt_min hc_min zero_lt_one
  have hbnd₁' : ∀ x, c_min' ≤ γ₁ x ∧ γ₁ x ≤ C_max' := fun x =>
    ⟨(min_le_left _ _).trans (hbnd₁ x).1, (hbnd₁ x).2.trans (le_max_left _ _)⟩
  have hbnd₂' : ∀ x, c_min' ≤ γ₂ x ∧ γ₂ x ≤ C_max' := fun x =>
    ⟨(min_le_left _ _).trans (hbnd₂ x).1, (hbnd₂ x).2.trans (le_max_left _ _)⟩
  have hγ₂e_bnd : ∀ x, c_min' ≤ γ₂_ext x ∧ γ₂_ext x ≤ C_max' := fun x => by
    by_cases hx : x ∈ closedBox3 L
    · rw [hγ₂e_in x hx]; exact hbnd₂' x
    · dsimp only [γ₂_ext, d_ext]
      rw [Set.indicator_of_notMem hx, add_zero]
      exact hγ₁e_bnd x
  have hout_eq : ∀ x, x ∉ boxSetND b3 L → γ₁_ext x = γ₂_ext x := fun x hx => by
    by_cases hcl : x ∈ closedBox3 L
    · have hbd : x ∈ boxBdry3 L := by
        refine ⟨hcl, ?_⟩
        by_contra hall; push Not at hall
        apply hx; rw [mem_boxSetND_b3_iff]; intro j
        have hab := mem_closedBox3_abs_iff.mp hcl j
        have hlt : |x j| < L / 2 := lt_of_le_of_ne hab (hall j)
        exact ⟨by linarith [(abs_lt.mp hlt).1], (abs_lt.mp hlt).2.le⟩
      dsimp only [γ₂_ext, d_ext]
      rw [Set.indicator_of_mem hcl, hd_bdry x hbd, add_zero]
    · dsimp only [γ₂_ext, d_ext]; rw [Set.indicator_of_notMem hcl, add_zero]
  -- Step 4: Domain-extension invariance of weak `H¹` DtN from `Q_L` to `Q_{7L}`!
  have hdtn' : HasEqualWeakH1AnisoDtN hL hc_min'
      (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁') (isAnisoElliptic_isoMat3 hbnd₂') :=
    hasEqualWeakH1AnisoDtN_congr_bounds hL hc_min hc_min'
      (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂)
      (isAnisoElliptic_isoMat3 hbnd₁') (isAnisoElliptic_isoMat3 hbnd₂') hdtn
  have hdtn_ext : HasEqualWeakH1AnisoDtN (by linarith : 0 < 7 * L) hc_min'
      (continuous_isoMat3 hγ₁e_c1.continuous) (continuous_isoMat3 hγ₂e_c1.continuous)
      (isAnisoElliptic_isoMat3 hγ₁e_bnd) (isAnisoElliptic_isoMat3 hγ₂e_bnd) :=
    hasEqualWeakH1AnisoDtN_extend_domain hL (by linarith : L < 7 * L) hc_min'
      hγ₁.continuous hγ₂.continuous hγ₁e_c1.continuous hγ₂e_c1.continuous
      hbnd₁' hbnd₂' hγ₁e_bnd hγ₂e_bnd
      (fun x hx => hγ₁e_in x (boxSetND_subset_closedBox3 L hx))
      (fun x hx => hγ₂e_in x (boxSetND_subset_closedBox3 L hx))
      hout_eq hdtn'
  -- Step 5: Global support and `C^{1,α}` bounds on `(γ₁_ext, γ₂_ext)` + AH55 end-to-end uniqueness!
  have hγ₂e_supp : tsupport (fun x => γ₂_ext x - 1) ⊆ Metric.closedBall (0 : R3) (3 * L) := by
    have hsub_d : closedBox3 L ⊆ Metric.closedBall (0 : R3) (3 * L) := fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      have hkb : ∀ k : Fin 3, ‖x k‖ ^ 2 ≤ (L / 2) ^ 2 := fun k => by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (mem_closedBox3_abs_iff.mp hx k) 2
      have hsq : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 ≤ (3 * L) ^ 2 := by
        linarith [hkb 0, hkb 1, hkb 2, sq_nonneg L]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hsub : Function.support (fun x => γ₂_ext x - 1) ⊆ Metric.closedBall (0 : R3) (3 * L) := by
      intro x hx
      by_cases hcl : x ∈ closedBox3 L
      · exact hsub_d hcl
      · have heq : γ₂_ext x - 1 = γ₁_ext x - 1 := by
          dsimp only [γ₂_ext, d_ext]; rw [Set.indicator_of_notMem hcl, add_zero]
        exact hγ₁e_supp (subset_closure (by rwa [Function.mem_support, ← heq]))
    exact closure_minimal hsub Metric.isClosed_closedBall
  set L_tot : ℝ := K₁ + 2 * L₁
  have hLtot_nn : 0 ≤ L_tot := by positivity
  have hhol₁_tot : ∀ x y : R3, ‖fderiv ℝ γ₁_ext x - fderiv ℝ γ₁_ext y‖ ≤ L_tot * ‖x - y‖ ^ α :=
    fun x y => (hγ₁e_hol x y).trans (mul_le_mul_of_nonneg_right
      (by dsimp only [L_tot]; linarith) (Real.rpow_nonneg (norm_nonneg _) _))
  have hhol₂_tot : ∀ x y : R3, ‖fderiv ℝ γ₂_ext x - fderiv ℝ γ₂_ext y‖ ≤ L_tot * ‖x - y‖ ^ α := by
    intro x y
    have hfd2 : ∀ z : R3, fderiv ℝ γ₂_ext z = fderiv ℝ γ₁_ext z + fderiv ℝ d_ext z := fun z =>
      fderiv_fun_add (hγ₁e_c1.differentiable one_ne_zero z) (hd_ext_c1.differentiable one_ne_zero z)
    rw [hfd2 x, hfd2 y,
      show (fderiv ℝ γ₁_ext x + fderiv ℝ d_ext x) - (fderiv ℝ γ₁_ext y + fderiv ℝ d_ext y) =
        (fderiv ℝ γ₁_ext x - fderiv ℝ γ₁_ext y) + (fderiv ℝ d_ext x - fderiv ℝ d_ext y) by abel]
    exact (norm_add_le _ _).trans (by
      have h1 := hγ₁e_hol x y; have h2 := hd_ext_hol x y
      dsimp only [L_tot]; linarith)
  have heq_ext : γ₁_ext = γ₂_ext :=
    rough_c1_alpha_calderon_uniqueness_3D_H1 (X := Metric.closedBall (0 : R3) (3 * L))
      (R := 3 * L) (L := 7 * L) (by positivity) Set.Subset.rfl (by linarith) hc_min' hLtot_nn
      hα_lo hα_hi hγ₁e_c1 hγ₂e_c1 hγ₁e_supp hγ₂e_supp hγ₁e_bnd hγ₂e_bnd
      hhol₁_tot hhol₂_tot hdtn_ext
  intro x hx
  have h := congrFun heq_ext x
  have h1 : γ₁_ext x = γ₁ x := hγ₁e_in x hx
  rw [h1, hγ₂e_in x hx] at h
  exact h

/-- **UNCONDITIONAL 3D `C²` CALDERÓN UNIQUENESS DIRECTLY FROM WEAK `H¹(Q_L)` DtN DATA
(ZERO Boundary Normalization, ZERO Hölder Constant Input, ZERO `C²` Dirichlet Solver Assumption!):**
For ANY two positive bounded `C²(ℝ³)` conductivities `γ₁, γ₂`, equality of their weak `H¹(Q_L)`
conormal DtN maps implies **`γ₁ x = γ₂ x` for EVERY `x ∈ closedBox3 L`**! -/
theorem unconditional_c2_calderon_3D_H1 {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min
      (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂)) :
    ∀ x ∈ closedBox3 L, γ₁ x = γ₂ x := by
  have hcomp3 : IsCompact (closedBox3 (3 * L)) := isCompact_closedBox3 (3 * L)
  have hconv3 : Convex ℝ (closedBox3 (3 * L)) := convex_closedBox3 (3 * L)
  have hlip : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ → ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ closedBox3 (3 * L), ∀ y ∈ closedBox3 (3 * L),
        ‖fderiv ℝ γ x - fderiv ℝ γ y‖ ≤ M * ‖x - y‖ ^ (1 : ℝ) := fun {γ} hγ => by
    have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ γ) := hγ.fderiv_right (m := 1) (by norm_num)
    obtain ⟨B, hB⟩ := hcomp3.exists_bound_of_continuousOn
      (hfd_c1.continuous_fderiv one_ne_zero).norm.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun x hx y hy => ?_⟩
    rw [Real.rpow_one]
    exact hconv3.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hfd_c1.differentiable one_ne_zero z)
      (fun z hz => by
        have h := hB z hz; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
        exact h.trans (le_max_left _ _)) hy hx
  obtain ⟨M₁, hM₁, hhol₁⟩ := hlip hγ₁
  obtain ⟨M₂, hM₂, hhol₂⟩ := hlip hγ₂
  set L₁ : ℝ := max M₁ M₂
  have hL₁ : 0 ≤ L₁ := le_trans hM₁ (le_max_left _ _)
  exact unconditional_rough_c1_alpha_calderon_3D_H1 hL hc_min hL₁ (by norm_num : (1 / 2 : ℝ) < 1)
    le_rfl (hγ₁.of_le (by norm_num)) (hγ₂.of_le (by norm_num)) hbnd₁ hbnd₂
    (fun x hx y hy => (hhol₁ x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (fun x hx y hy => (hhol₂ x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    hdtn

/-- **Explicit Non-Vacuity Witness for Unconditional 3D Calderón (`γ ≠ 1` EVERYWHERE on `∂Q_L`!):**
The smooth non-constant conductivity `γ(x) = 3 + cos(x₀)` satisfies `2 ≤ γ(x) ≤ 4` everywhere
(so `γ(x) ≠ 1` at EVERY point of `∂Q_L`, strictly outside the `γ = 1` near `∂Q_L` regime of
AH54/AH55), is non-constant, and satisfies every hypothesis of `unconditional_c2_calderon_3D_H1`. -/
theorem unconditional_calderon_3D_nonvacuous {L : ℝ} (hL : 0 < L) :
    ∃ (γ : R3 → ℝ) (hγ : ContDiff ℝ 2 γ) (hbnd : ∀ x, (2 : ℝ) ≤ γ x ∧ γ x ≤ 4),
      (∀ x ∈ boxBdry3 L, γ x ≠ 1) ∧
      (∃ x y : R3, γ x ≠ γ y) ∧
      HasEqualWeakH1AnisoDtN hL (by norm_num : (0 : ℝ) < 2)
        (continuous_isoMat3 hγ.continuous) (continuous_isoMat3 hγ.continuous)
        (isAnisoElliptic_isoMat3 hbnd) (isAnisoElliptic_isoMat3 hbnd) := by
  let γ : R3 → ℝ := fun x => 3 + Real.cos (x 0)
  have hγ : ContDiff ℝ 2 γ :=
    contDiff_const.add (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)
  have hbnd : ∀ x, (2 : ℝ) ≤ γ x ∧ γ x ≤ 4 := fun x =>
    ⟨by linarith [Real.neg_one_le_cos (x 0)], by linarith [Real.cos_le_one (x 0)]⟩
  refine ⟨γ, hγ, hbnd, fun x _ => by linarith [(hbnd x).1], ?_, fun _ _ _ _ => rfl⟩
  refine ⟨0, Real.pi • b3 0, ?_⟩
  have h0 : γ 0 = 4 := by simp [γ]; norm_num
  have hπ : γ (Real.pi • b3 0) = 2 := by
    have hc : (Real.pi • b3 0) 0 = Real.pi := by simp
    dsimp only [γ]; rw [hc, Real.cos_pi]; norm_num
  linarith

/-- **Unconditional 3D Rough `C^{1,α}` & `C²` Calderón Capstone (AH56):**
Bundles all four core theorems:
1. Full first-order boundary determination (`γ₁ = γ₂` and `fderiv ℝ γ₁ = fderiv ℝ γ₂` on all of
   `∂Q_L`, including faces, edges, and corners) for arbitrary `C^{1,α}` (`0 < α ≤ 1`),
2. Unconditional 3D rough `C^{1,α}` (`1/2 < α ≤ 1`) Calderón uniqueness directly from
   `HasEqualWeakH1AnisoDtN` with ZERO boundary normalization,
3. Unconditional 3D `C²` Calderón uniqueness directly from `HasEqualWeakH1AnisoDtN` with ZERO
   boundary normalization or Hölder constant input,
4. Explicit non-vacuity witness `γ(x) = 3 + cos(x₀)` with `γ ≠ 1` everywhere on `∂Q_L`. -/
theorem unconditional_rough_calderon_3D_capstone :
    (∀ {L c_min C_max L₁ α : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) (_ : 0 ≤ L₁)
      (_ : 0 < α) (_ : α ≤ 1)
      {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
      (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
      (_ : ∀ x ∈ closedBox3 L, ∀ y ∈ closedBox3 L,
        ‖fderiv ℝ γ₁ x - fderiv ℝ γ₁ y‖ ≤ L₁ * ‖x - y‖ ^ α)
      (_ : ∀ x ∈ closedBox3 L, ∀ y ∈ closedBox3 L,
        ‖fderiv ℝ γ₂ x - fderiv ℝ γ₂ y‖ ≤ L₁ * ‖x - y‖ ^ α),
      HasEqualWeakH1AnisoDtN hL hc_min
        (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
        (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂) →
      ∀ p ∈ boxBdry3 L, γ₁ p = γ₂ p ∧ fderiv ℝ γ₁ p = fderiv ℝ γ₂ p) ∧
    (∀ {L c_min C_max L₁ α : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) (_ : 0 ≤ L₁)
      (_ : 1 / 2 < α) (_ : α ≤ 1)
      {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
      (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
      (_ : ∀ x ∈ closedBox3 (3 * L), ∀ y ∈ closedBox3 (3 * L),
        ‖fderiv ℝ γ₁ x - fderiv ℝ γ₁ y‖ ≤ L₁ * ‖x - y‖ ^ α)
      (_ : ∀ x ∈ closedBox3 (3 * L), ∀ y ∈ closedBox3 (3 * L),
        ‖fderiv ℝ γ₂ x - fderiv ℝ γ₂ y‖ ≤ L₁ * ‖x - y‖ ^ α),
      HasEqualWeakH1AnisoDtN hL hc_min
        (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
        (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂) →
      ∀ x ∈ closedBox3 L, γ₁ x = γ₂ x) ∧
    (∀ {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
      {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
      (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max),
      HasEqualWeakH1AnisoDtN hL hc_min
        (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
        (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂) →
      ∀ x ∈ closedBox3 L, γ₁ x = γ₂ x) ∧
    (∀ {L : ℝ} (hL : 0 < L),
      ∃ (γ : R3 → ℝ) (hγ : ContDiff ℝ 2 γ) (hbnd : ∀ x, (2 : ℝ) ≤ γ x ∧ γ x ≤ 4),
        (∀ x ∈ boxBdry3 L, γ x ≠ 1) ∧ (∃ x y : R3, γ x ≠ γ y) ∧
        HasEqualWeakH1AnisoDtN hL (by norm_num : (0 : ℝ) < 2)
          (continuous_isoMat3 hγ.continuous) (continuous_isoMat3 hγ.continuous)
          (isAnisoElliptic_isoMat3 hbnd) (isAnisoElliptic_isoMat3 hbnd)) :=
  ⟨fun {_ _ _ _ _} hL hc_min hL₁ hα0 hα1 {_ _} hγ₁ hγ₂ hbnd₁ hbnd₂ hhol₁ hhol₂ hdtn p hp =>
      ⟨iso_bdry_value_determination_3D_H1 hL hc_min hγ₁ hγ₂ hbnd₁ hbnd₂ hdtn p hp,
       iso_bdry_fderiv_determination_3D_H1 hL hc_min hL₁ hα0 hα1 hγ₁ hγ₂ hbnd₁ hbnd₂
         hhol₁ hhol₂ hdtn p hp⟩,
   fun {_ _ _ _ _} hL hc_min hL₁ hα_lo hα_hi {_ _} hγ₁ hγ₂ hbnd₁ hbnd₂ hhol₁ hhol₂ hdtn =>
      unconditional_rough_c1_alpha_calderon_3D_H1 hL hc_min hL₁ hα_lo hα_hi hγ₁ hγ₂
        hbnd₁ hbnd₂ hhol₁ hhol₂ hdtn,
   fun {_ _ _} hL hc_min {_ _} hγ₁ hγ₂ hbnd₁ hbnd₂ hdtn =>
      unconditional_c2_calderon_3D_H1 hL hc_min hγ₁ hγ₂ hbnd₁ hbnd₂ hdtn,
   fun {_} hL => unconditional_calderon_3D_nonvacuous hL⟩

end UnconditionalCalderon3D

end MathlibExt.Analysis.Scattering.UnconditionalRoughCalderon3D
