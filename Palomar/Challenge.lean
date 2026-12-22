/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

/-!
# Challenge: Non-Vacuous Weak `H¹(Q_L)` DKSU Curved Anisotropic 3D Calderón Uniqueness

Six self-contained Mathlib-only theorems establishing the Dos Santos Ferreira–Kenig–Salo–Uhlmann
(2009) curved conformally transversally anisotropic (CTA) 3D Calderón uniqueness theorem directly
from non-vacuous Hilbert Sobolev weak `H¹(Q_L)` anisotropic Dirichlet-to-Neumann (DtN) pairings
(eliminating both global `C²` Dirichlet solver assumptions and all manual transport/Poincaré
hypotheses):

1. `cta_bdry_value_determination_3D_H1`: recovers `c₁ = c₂` everywhere on `∂Q_L` directly from
   equal weak `H¹(Q_L)` CTA anisotropic DtN pairings.
2. `attenuated_geodesic_flow_transport_solution_of_vanishing_xray`: constructs a global `C³`
   Pestov-admissible solution to `X_μ u + λ u = -F` automatically from vanishing attenuated
   geodesic X-ray integrals.
3. `liouville_flow_invariance_2D`: proves Liouville volume invariance of the 2D geodesic flow `φ_t`
   on the unit sphere bundle `S M₀`.
4. `geodesic_flow_poincare_2D`: derives the automatic geodesic-flow Poincaré inequality
   `‖w‖_μ² ≤ ((√2 T)² / 2) ‖X_μ w‖_μ²` from Liouville invariance and uniform escape time `T`.
5. `nonvacuous_dksu_curved_anisotropic_calderon_3D_H1`: unconditional curved-background CTA 3D
   uniqueness `c₁ = c₂` on `Q_L` directly from weak `H¹(Q_L)` anisotropic DtN equality and
   vanishing attenuated geodesic X-ray data for `|λ| < 1 / T`.
6. `nonvacuous_dksu_curved_witness_3D`: explicit strictly negatively curved (`K < 0`) CTA witness
   `μ(x, y) = -(1/4) / (1 + x² + y²)` on `Q₁` (`T = 5`) satisfying every curvature, geodesic-flow,
   ellipticity, weak `H¹` DtN, and corner-trace solvability hypothesis simultaneously.
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace DKSUAnisotropicCalderon3DChallenge
open MeasureTheory Metric Set Matrix _root_.InnerProductSpace
open scoped RealInnerProductSpace NNReal

abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ
abbrev AnisoMatR (d : ℕ) := Rd d → Matrix (Fin d) (Fin d) ℝ

def e2 (j : Fin 2) : R2 := EuclideanSpace.single j 1
def mk3 (a b c : ℝ) : R3 := WithLp.toLp 2 ![a, b, c]
def mk2 (a b : ℝ) : R2 := WithLp.toLp 2 ![a, b]
def xy2 (p : R3) : R2 := mk2 (p 0) (p 1)
def yz2 (x : R3) : R2 := mk2 (x 1) (x 2)
noncomputable def dR (j : Fin 3) (u : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ u p (b3 j)
noncomputable def d2 (k : Fin 2) (f : R2 → ℝ) (q : R2) : ℝ := fderiv ℝ f q (e2 k)
noncomputable def dirDeriv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (j : Fin d)
    (f : Rd d → ℂ) (x : Rd d) : ℂ :=
  fderiv ℝ f x (b j)

def boxCoordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) : (Fin d → ℝ) ≃ᵐ Rd d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
def boxCube (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d => Set.Ioc (-L / 2) (L / 2)
def boxPoint {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (j : Fin (m + 1))
    (t : ℝ) (y : Fin m → ℝ) : Rd (m + 1) :=
  boxCoordEquiv b (j.insertNth t y)
def boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) : Set (Rd d) :=
  {x : Rd d | ∀ j : Fin d, ⟪b j, x⟫ ∈ Set.Ioc (-L / 2) (L / 2)}
noncomputable def gradVec {d : ℕ} (u : Rd d → ℝ) (x : Rd d) : Fin d → ℝ :=
  fun i => fderiv ℝ u x (EuclideanSpace.single i 1)
def VanishesBoxBdryR (L : ℝ) (e : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    e (boxPoint b3 j (L / 2) y) = 0 ∧ e (boxPoint b3 j (-L / 2) y) = 0

/-- Compact closed 3D cube `[-L/2, L/2]³`. -/
noncomputable def closedBox3 (L : ℝ) : Set R3 :=
  boxCoordEquiv b3 '' (Set.univ.pi fun _ : Fin 3 => Set.Icc (-L / 2) (L / 2))

/-- Boundary `∂([-L/2, L/2]³)` of the closed 3D cube (all 6 faces, 12 edges, and 8 corners). -/
def boxBdry3 (L : ℝ) : Set R3 :=
  { x : R3 | x ∈ closedBox3 L ∧ ∃ j : Fin 3, |x j| = L / 2 }

/-- Restricted Lebesgue measure on the 3D cube `Q_L = boxSetND b3 L`. -/
noncomputable abbrev μBox3 (L : ℝ) : Measure R3 := volume.restrict (boxSetND b3 L)

/-- Ambient `L²(Q_L; ℝ⁴)` Hilbert space carrying `(u, ∂₀u, ∂₁u, ∂₂u)`. -/
noncomputable abbrev H1Ambient (L : ℝ) := Lp (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)

/-- Pointwise jet vector `(u(x), ∂₀u(x), ∂₁u(x), ∂₂u(x)) ∈ ℝ⁴`. -/
noncomputable def jet4 (u : R3 → ℝ) (x : R3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 => Fin.cases (u x) (fun j : Fin 3 => gradVec u x j) k)

/-- `U ∈ L²(Q_L; ℝ⁴)` represents the `H¹(Q_L)` jet `(u, ∇u)` of `u : R3 → ℝ`. -/
def IsH1Jet (L : ℝ) (u : R3 → ℝ) (U : H1Ambient L) : Prop :=
  (U : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μBox3 L] jet4 u

/-- Hilbert Sobolev space `H¹(Q_L)` defined via distributional integration by parts against all
`C²` test functions vanishing on `∂Q_L`. -/
def H1Box3 (L : ℝ) : Set (H1Ambient L) :=
  { U : H1Ambient L |
    ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesBoxBdryR L φ → ∀ j : Fin 3,
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x) ∂(μBox3 L) = 0 }

/-- Zero-trace Sobolev space `H¹₀(Q_L)`: the `H¹`-norm closure of `C²` functions vanishing on `∂Q_L`. -/
def H10Box3 (L : ℝ) : Set (H1Ambient L) :=
  closure { U : H1Ambient L |
    ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e U }

/-- Weak anisotropic energy bilinear form `∫_{Q_L} (∇U)ᵀ A (∇V) dx` on `H¹(Q_L)`. -/
noncomputable def h1AnisoBilin (L : ℝ) (A : AnisoMatR 3) (U V : H1Ambient L) : ℝ :=
  ∫ x, dotProduct (fun i : Fin 3 => (U x : EuclideanSpace ℝ (Fin 4)) i.succ)
    ((A x).mulVec (fun j : Fin 3 => (V x : EuclideanSpace ℝ (Fin 4)) j.succ)) ∂(μBox3 L)

/-- Uniform symmetric ellipticity of a real conductivity matrix field `A : Rd d → M_{d×d}(ℝ)`. -/
def IsAnisoElliptic {d : ℕ} (c_min C_max : ℝ) (A : AnisoMatR d) : Prop :=
  ∀ (x : Rd d), (A x).IsSymm ∧ ∀ (v : Fin d → ℝ),
    c_min * (∑ i : Fin d, v i ^ 2) ≤ dotProduct v ((A x).mulVec v) ∧
    dotProduct v ((A x).mulVec v) ≤ C_max * (∑ i : Fin d, v i ^ 2)

/-- `U ∈ H¹(Q_L)` is weakly `A`-harmonic: `∀ E ∈ H¹₀(Q_L), ∫_{Q_L} (∇U)ᵀ A (∇E) dx = 0`. -/
def IsWeakH1AnisoHarmonic (L : ℝ) (A : AnisoMatR 3) (U : H1Ambient L) : Prop :=
  U ∈ H1Box3 L ∧ ∀ E ∈ H10Box3 L, h1AnisoBilin L A U E = 0

/-- **Non-vacuous weak conormal `H¹(Q_L)` anisotropic DtN equality (`Λ_{A₁} = Λ_{A₂}`):**
for every `C²` boundary traces `g, h` with `H¹(Q_L)` jets `G, H`, the unique weak `A₁`- and
`A₂`-harmonic `H¹(Q_L)` Dirichlet lifts `U₁, U₂ ∈ G + H¹₀(Q_L)` satisfy
`∫_{Q_L} (∇U₁)ᵀ A₁ (∇H) dx = ∫_{Q_L} (∇U₂)ᵀ A₂ (∇H) dx`. -/
def HasEqualWeakH1AnisoDtN (L : ℝ) (A₁ A₂ : AnisoMatR 3) : Prop :=
  ∀ (g h : R3 → ℝ), ContDiff ℝ 2 g → ContDiff ℝ 2 h →
    ∀ (G H U₁ U₂ : H1Ambient L), IsH1Jet L g G → IsH1Jet L h H →
      IsWeakH1AnisoHarmonic L A₁ U₁ → U₁ - G ∈ H10Box3 L →
      IsWeakH1AnisoHarmonic L A₂ U₂ → U₂ - G ∈ H10Box3 L →
      h1AnisoBilin L A₁ U₁ H = h1AnisoBilin L A₂ U₂ H

/-- Conformally transversally anisotropic (CTA) 3D conductivity tensor
`c(x) · diag(e^{2μ(x₁, x₂)}, 1, 1)` for `g = dx₀² + e^{2μ(x₁, x₂)} (dx₁² + dx₂²)`. -/
noncomputable def ctaAnisoMatR (μ : R2 → ℝ) (c : R3 → ℝ) : AnisoMatR 3 :=
  fun x => Matrix.of fun i j =>
    c x * match i, j with
      | 0, 0 => Real.exp (2 * μ (yz2 x))
      | 1, 1 => 1
      | 2, 2 => 1
      | _, _ => 0

/-- Curved 3D CTA Laplace–Beltrami operator `Δ_g v = ∂₀² v + e^{-2μ(x₁, x₂)} (∂₁² v + ∂₂² v)`. -/
noncomputable def ctaLaplacian (μ : R2 → ℝ) (v : R3 → ℂ) (x : R3) : ℂ :=
  dirDeriv b3 0 (dirDeriv b3 0 v) x +
    ((Real.exp (-2 * μ (yz2 x)) : ℝ) : ℂ) *
      (dirDeriv b3 1 (dirDeriv b3 1 v) x + dirDeriv b3 2 (dirDeriv b3 2 v) x)

/-- Complex-cast square root `√(γ(x)) ∈ ℂ`. -/
noncomputable def realCondSqrt {d : ℕ} (γ : Rd d → ℝ) (x : Rd d) : ℂ :=
  ((Real.sqrt (γ x) : ℝ) : ℂ)

/-- Curved 3D CTA Schrödinger potential `q_{μ, c} = Δ_g(√c) / √c`. -/
noncomputable def ctaPotential (μ : R2 → ℝ) (c : R3 → ℝ) (x : R3) : ℂ :=
  ctaLaplacian μ (realCondSqrt c) x / realCondSqrt c x

/-- Partial Fourier transform in the Euclidean coordinate `x₀ ∈ (-L/2, L/2)`. -/
noncomputable def partialFourierX0 (L : ℝ) (f : R3 → ℂ) (lam : ℝ) (y : R2) : ℂ :=
  ∫ x₀ in (-L / 2)..(L / 2),
    Complex.exp (Complex.I * ((lam * x₀ : ℝ) : ℂ)) * f (mk3 x₀ (y 0) (y 1))

/-- Exact Gaussian curvature `K = -e^{-2μ} (∂₀² μ + ∂₁² μ)` of the 2D transversal conformal metric
`g₀ = e^{2μ} (dx² + dy²)`. -/
noncomputable def gaussCurv2D (μ : R2 → ℝ) (q : R2) : ℝ :=
  -Real.exp (-2 * μ q) * (d2 0 (d2 0 μ) q + d2 1 (d2 1 μ) q)

/-- Geodesic vector field `X_μ` on the unit sphere bundle `S M₀` in isothermal coordinates. -/
noncomputable def vfX (μ : R2 → ℝ) (u : R3 → ℝ) (p : R3) : ℝ :=
  Real.exp (-μ (xy2 p)) *
    (Real.cos (p 2) * dR 0 u p + Real.sin (p 2) * dR 1 u p +
      (-d2 0 μ (xy2 p) * Real.sin (p 2) + d2 1 μ (xy2 p) * Real.cos (p 2)) * dR 2 u p)

/-- Geodesic ODE vector field `W_μ(x, y, θ) ∈ ℝ³` generating unit-speed geodesics of `g₀ = e^{2μ} I₂`. -/
noncomputable def geodesicVecField (μ : R2 → ℝ) (p : R3) : R3 :=
  mk3
    (Real.exp (-μ (xy2 p)) * Real.cos (p 2))
    (Real.exp (-μ (xy2 p)) * Real.sin (p 2))
    (Real.exp (-μ (xy2 p)) * (-d2 0 μ (xy2 p) * Real.sin (p 2) + d2 1 μ (xy2 p) * Real.cos (p 2)))

/-- `W : E → F` is `C^n` with globally uniformly bounded Fréchet derivatives of orders `0, …, n`. -/
def IsBoundedContDiff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) (W : E → F) : Prop :=
  ContDiff ℝ n W ∧ ∀ k ≤ n, ∃ C : ℝ, ∀ x : E, ‖iteratedFDeriv ℝ k W x‖ ≤ C

/-- `φ : ℝ → R3 → R3` is the global geodesic flow generated by `geodesicVecField μ`. -/
def IsGeodesicFlow2D (μ : R2 → ℝ) (φ : ℝ → R3 → R3) : Prop :=
  (∀ p : R3, φ 0 p = p) ∧
  (∀ p : R3, ∀ t : ℝ, HasDerivAt (fun s => φ s p) (geodesicVecField μ (φ t p)) t)

/-- Geodesic convexity of the open square `(-a, a)²` under the flow `φ`. -/
def IsGeodesicallyConvexSquare (a : ℝ) (φ : ℝ → R3 → R3) : Prop :=
  ∀ (p : R3) (t₁ t₂ t : ℝ), t₁ ≤ t → t ≤ t₂ →
    |xy2 (φ t₁ p) 0| < a → |xy2 (φ t₁ p) 1| < a →
    |xy2 (φ t₂ p) 0| < a → |xy2 (φ t₂ p) 1| < a →
    |xy2 (φ t p) 0| < a ∧ |xy2 (φ t p) 1| < a

/-- Uniform escape time `T > 0` for the square `(-L/2, L/2)²` from `[-L, L]² × ℝ`. -/
def HasUniformEscapeTime (L T : ℝ) (φ : ℝ → R3 → R3) : Prop :=
  0 < T ∧ ∀ (p : R3), |p 0| ≤ L → |p 1| ≤ L → ∀ (t : ℝ), T ≤ |t| →
    ¬ (|xy2 (φ t p) 0| < L / 2 ∧ |xy2 (φ t p) 1| < L / 2)

/-- Pestov-admissible function on `[-L/2, L/2]² × S¹`. -/
def IsPestovAdmissible (L : ℝ) (u : R3 → ℝ) : Prop :=
  (∀ x y θ : ℝ, u (mk3 x y (θ + 2 * Real.pi)) = u (mk3 x y θ)) ∧
  (∀ y θ : ℝ, u (mk3 (L / 2) y θ) = 0 ∧ u (mk3 (-L / 2) y θ) = 0) ∧
  (∀ x θ : ℝ, u (mk3 x (L / 2) θ) = 0 ∧ u (mk3 x (-L / 2) θ) = 0)

/-- Liouville inner product `∫∫∫ f(p) g(p) e^{2μ(x, y)} dx dy dθ` on `S M₀`. -/
noncomputable def smInner (L : ℝ) (μ : R2 → ℝ) (f g : R3 → ℝ) : ℝ :=
  ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
    f (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))

/-- Liouville `L²` norm squared `‖f‖_μ² = smInner L μ f f`. -/
noncomputable def smNormSq (L : ℝ) (μ : R2 → ℝ) (f : R3 → ℝ) : ℝ :=
  smInner L μ f f

/-- Bounded strictly negatively curved conformal factor `μ_ε(x, y) = -ε / (1 + x² + y²)`. -/
noncomputable def boundedHypConfFactor (ε : ℝ) (q : R2) : ℝ :=
  -ε / (1 + (q 0) ^ 2 + (q 1) ^ 2)

/-- Corner squared-distance trace `x ↦ ‖x - (L/2, L/2, L/2)‖²` on `Q_L`. -/
noncomputable def cornerSqTrace (L : ℝ) (x : R3) : ℝ :=
  ‖x - WithLp.toLp 2 ![L / 2, L / 2, L / 2]‖ ^ 2

/-- **CTA Boundary Value Determination from Weak `H¹(Q_L)` DtN:**
equal weak `H¹(Q_L)` anisotropic DtN pairings for `ctaAnisoMatR μ c₁` and `ctaAnisoMatR μ c₂`
uniquely determine `c₁ p = c₂ p` at every point `p ∈ boxBdry3 L`. -/
theorem cta_bdry_value_determination_3D_H1 {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {μ : R2 → ℝ} {c₁ c₂ : R3 → ℝ}
    (hμ : ContDiff ℝ 1 μ) (hc₁ : ContDiff ℝ 1 c₁) (hc₂ : ContDiff ℝ 1 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hE₁ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₁))
    (hE₂ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₂))
    (hdtn : HasEqualWeakH1AnisoDtN L (ctaAnisoMatR μ c₁) (ctaAnisoMatR μ c₂)) :
    ∀ p ∈ boxBdry3 L, c₁ p = c₂ p := by
  sorry

/-- **Attenuated Geodesic Flow-Integral Transport Solution:**
from vanishing attenuated geodesic X-ray integrals `∫_{-T}^T e^{λ t} F(φ_t(p)) dt = 0`, constructs
a global `C³` Pestov-admissible function `u` vanishing outside `(-L/2, L/2)² × ℝ` solving
`X_μ u + λ u = -F` everywhere on `ℝ³`. -/
theorem attenuated_geodesic_flow_transport_solution_of_vanishing_xray
    {L T : ℝ} (hL : 0 < L) (lam : ℝ) {μ : R2 → ℝ} {φ : ℝ → R3 → R3} (hφ : IsGeodesicFlow2D μ φ)
    {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW_c3 : IsBoundedContDiff 3 (geodesicVecField μ))
    (hconv : IsGeodesicallyConvexSquare (L / 2) φ)
    (hesc : HasUniformEscapeTime L T φ)
    {F : R3 → ℝ} (hF : ContDiff ℝ 3 F)
    (hF_per : ∀ p : R3, F (p + mk3 0 0 (2 * Real.pi)) = F p)
    (hF_supp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → F p = 0)
    (hxray : ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
      ∫ t in (-T)..T, Real.exp (lam * t) * F (φ t p) = 0) :
    ∃ u : R3 → ℝ, ContDiff ℝ 3 u ∧ IsPestovAdmissible L u ∧
      (∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → u p = 0) ∧
      (∀ p : R3, vfX μ u p + lam * u p = -F p) := by
  sorry

/-- **Liouville Volume Invariance of the 2D Conformal Geodesic Flow:**
the unit sphere bundle geodesic flow `φ_t` preserves the Liouville measure `e^{2μ} dx dy dθ`. -/
theorem liouville_flow_invariance_2D {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ) {φ : ℝ → R3 → R3} (hφ : IsGeodesicFlow2D μ φ)
    {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW_c1 : IsBoundedContDiff 1 (geodesicVecField μ))
    {h : R3 → ℝ} (hh : ContDiff ℝ 1 h)
    (hh_per : ∀ p : R3, h (p + mk3 0 0 (2 * Real.pi)) = h p)
    (hh_supp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → h p = 0)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    smInner (L + 2 * (M : ℝ) * T + 2) μ (fun p => h (φ t p)) (fun _ => 1) =
      smInner L μ h (fun _ => 1) := by
  sorry

/-- **Automatic Geodesic-Flow Poincaré Inequality:**
from uniform escape time `T` and Liouville volume invariance, every `C²` `2π`-periodic function `w`
vanishing outside `(-L/2, L/2)² × ℝ` satisfies `‖w‖_μ² ≤ ((√2 T)² / 2) ‖X_μ w‖_μ²`. -/
theorem geodesic_flow_poincare_2D {L T : ℝ} (hL : 0 < L)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ) {φ : ℝ → R3 → R3} (hφ : IsGeodesicFlow2D μ φ)
    {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW_c1 : IsBoundedContDiff 1 (geodesicVecField μ))
    (hesc : HasUniformEscapeTime L T φ)
    {w : R3 → ℝ} (hw : ContDiff ℝ 2 w)
    (hw_per : ∀ p : R3, w (p + mk3 0 0 (2 * Real.pi)) = w p)
    (hw_supp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → w p = 0) :
    smNormSq L μ w ≤ ((Real.sqrt 2 * T) ^ 2 / 2) * smNormSq L μ (vfX μ w) := by
  sorry

/-- **Non-Vacuous DKSU Curved Anisotropic 3D Calderón Uniqueness:**
on any non-positively curved (`K ≤ 0`) geodesically convex CTA background with uniform escape time
`T`, equal weak `H¹(Q_L)` anisotropic DtN pairings and vanishing attenuated geodesic X-ray data for
`|λ| < 1 / T` directly imply `c₁ x = c₂ x` for all `x ∈ Q_L`. -/
theorem nonvacuous_dksu_curved_anisotropic_calderon_3D_H1 {L T c_min C_max : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK_curv : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {φ : ℝ → R3 → R3} (hφ : IsGeodesicFlow2D μ φ) {M K : ℝ≥0}
    (hM : ∀ p, ‖geodesicVecField μ p‖ ≤ M) (hK : LipschitzWith K (geodesicVecField μ))
    (hW_c3 : IsBoundedContDiff 3 (geodesicVecField μ))
    (hconv : IsGeodesicallyConvexSquare (L / 2) φ)
    (hesc : HasUniformEscapeTime L T φ)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 5 c₁) (hc₂ : ContDiff ℝ 5 c₂)
    (hc₁pos : ∀ x, 0 < c₁ x) (hc₂pos : ∀ x, 0 < c₂ x)
    (hext_trans : ∀ x : R3, (L / 2 < |x 1| ∨ L / 2 < |x 2|) → c₁ x = c₂ x)
    (hE₁ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₁))
    (hE₂ : IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c₂))
    (hdtn : HasEqualWeakH1AnisoDtN L (ctaAnisoMatR μ c₁) (ctaAnisoMatR μ c₂))
    (hxray : ∀ lam : ℝ, |lam| < 1 / T → ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
      ∫ t in (-T)..T, ((Real.exp (lam * t) : ℝ) : ℂ) *
        partialFourierX0 L (fun x => ctaPotential μ c₁ x - ctaPotential μ c₂ x) lam
          (xy2 (φ t p)) = 0) :
    ∀ x ∈ boxSetND b3 L, c₁ x = c₂ x := by
  sorry

/-- **Explicit Strictly Negatively Curved (`K < 0`) Non-Vacuity Witness:**
for `μ(x, y) = -(1/4) / (1 + x² + y²)` on `Q₁`, there exists a smooth non-constant positive
conformal factor `c` (`c(0, 0, 0) ≠ c(0, 1/2, 0)`) and global geodesic flow `φ` satisfying every
strict negative curvature (`K < 0`), `IsBoundedContDiff 3`, square-convexity, escape-time (`T = 5`),
uniform ellipticity, weak `H¹` anisotropic DtN, and corner-trace solvability hypothesis simultaneously. -/
theorem nonvacuous_dksu_curved_witness_3D :
    let μ : R2 → ℝ := boundedHypConfFactor (1 / 4)
    ∃ (c : R3 → ℝ) (c_min C_max : ℝ) (φ : ℝ → R3 → R3) (M K : ℝ≥0),
      0 < c_min ∧
      ContDiff ℝ 5 c ∧
      (∀ x, 0 < c x) ∧
      IsAnisoElliptic c_min C_max (ctaAnisoMatR μ c) ∧
      IsGeodesicFlow2D μ φ ∧
      (∀ p, ‖geodesicVecField μ p‖ ≤ M) ∧
      LipschitzWith K (geodesicVecField μ) ∧
      c (mk3 0 0 0) ≠ c (mk3 0 (1 / 2) 0) ∧
      (∀ x ∈ Set.Icc (-(1 : ℝ) / 2) (1 / 2), ∀ y ∈ Set.Icc (-(1 : ℝ) / 2) (1 / 2),
        gaussCurv2D μ (mk2 x y) < 0) ∧
      IsBoundedContDiff 3 (geodesicVecField μ) ∧
      IsGeodesicallyConvexSquare (1 / 2) φ ∧
      HasUniformEscapeTime 1 5 φ ∧
      HasEqualWeakH1AnisoDtN 1 (ctaAnisoMatR μ c) (ctaAnisoMatR μ c) ∧
      ∃ G : H1Ambient 1, IsH1Jet 1 (cornerSqTrace 1) G ∧
        ∃! U : H1Ambient 1, IsWeakH1AnisoHarmonic 1 (ctaAnisoMatR μ c) U ∧ U - G ∈ H10Box3 1 := by
  sorry

end DKSUAnisotropicCalderon3DChallenge
end
