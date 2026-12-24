/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple

/-!
# Photoacoustic tomography: uniqueness from spherical means on a closed surface

In photoacoustic (thermoacoustic) tomography a source `f` supported inside a bounded region is
recovered from acoustic data recorded on the boundary of the region. In odd dimensions, and in
particular in `ℝ³` via Kirchhoff's formula `p(y, t) = ∂ₜ (t · M f(y, t))`, the data are
equivalent to the spherical means `M f(p, r)` of `f` about the detector points `p`, for all
radii `r > 0`. This file proves that the spherical-mean data with centres on the boundary
determine the source, in every finite dimension and for an arbitrary bounded open region.

## Main results

* `eq_zero_of_sphereMeans_frontier`: if `U` is bounded and open, `f` is continuous and vanishes
  off `closure U`, and `∫_{S} f(p + r ω) dω = 0` for every `p ∈ frontier U` and every `r > 0`,
  then `f = 0`.
* `eq_of_sphereMeans_frontier`: injectivity of the spherical-mean transform with centres on
  `frontier U`.
* `eq_of_sphereMeans_sphere`: the ball case, detectors on `sphere c ρ` and sources supported in
  `closedBall c ρ` (the measurement geometry of Finch, Patch and Rakesh).
* `photoacoustic_uniqueness_three`: the ball case in `ℝ³` (`EuclideanSpace ℝ (Fin 3)`).

## Route (harmonic moments, no wave equation and no divergence theorem)

This is the moment argument of Agranovsky, Kuchment and Quinto.

1. `radialMoment_eq_zero_of_sphere`: polar coordinates (`integral_eq_zero_of_sphere`, from
   `measurePreserving_homeomorphUnitSphereProd`) turn vanishing spherical means about `p` into
   `Q_k(p) = ∫ ‖p - y‖^{2k} f(y) dy = 0` for every `k`.
2. `laplacian_radialMoment`: `Δ Q_{k+1} = 2(k+1)(2k+n) Q_k` and `Δ Q_0 = 0`
   (`laplacian_norm_sq_pow`, and `laplacian_convolution_right` after cutting the kernel off with
   a smooth bump, `cutKernel`).
3. `radialMoment_eqOn_zero`: by induction on `k`, `Q_k` solves `-Δ Q_k = 0` on `U` (because
   `Q_{k-1} = 0` there) with zero boundary values, so the weak maximum principle
   (`eqOn_closure_of_neg_laplacian_eq` of `LaplaceMaximumPrinciple`) gives `Q_k = 0` on
   `closure U`.
4. `integral_radial_eq_zero`: by Weierstrass approximation,
   `∫ φ(‖x - y‖²) f(y) dy = 0` for every continuous `φ` and every `x ∈ U`.
5. `le_zero_of_integral_radial`: choosing `φ(s) = max 0 (ρ² - s)`, a positive bump at a point
   where `f > 0` gives a contradiction; so `f = 0` on `U`, hence on `closure U` by continuity.

## References

* M. Agranovsky, P. Kuchment, E. T. Quinto, *Range descriptions for the spherical mean Radon
  transform*, J. Funct. Anal. 248 (2007) 344-386 (the harmonic-moment uniqueness argument).
* D. Finch, S. K. Patch, Rakesh, *Determining a function from its mean values over a family of
  spheres*, SIAM J. Math. Anal. 35 (2004) 1213-1240.
* P. Kuchment, L. Kunyansky, *Mathematics of thermoacoustic tomography*, European J. Appl. Math.
  19 (2008) 191-224, and *Mathematics of photoacoustic and thermoacoustic tomography*,
  Handbook of Mathematical Methods in Imaging (2011), arXiv:0912.2022 (surveys; Theorem 5 of
  the latter is the uniqueness statement proved here).

The proof was written for this file; no code was copied from other formalizations.

## Scope

Proved: uniqueness (injectivity) from spherical means centred on the boundary of any bounded
open set, for continuous sources supported in its closure, in every dimension `≥ 1`.
Not proved here: the passage from wave-equation pressure data to spherical means (Kirchhoff's
formula in `ℝ³`), and the exact Finch-Patch-Rakesh inversion formula. Sources are assumed
continuous; `L¹` sources are not covered.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Metric Set InnerProductSpace
open MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple
open scoped Laplacian Convolution

namespace MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

local notation f " ⋆ₗ " g => convolution f g (ContinuousLinearMap.lsmul ℝ ℝ) volume

/-- Polar coordinates: an integrable function whose integral over every sphere `‖x‖ = r`
(against the pushed-forward sphere measure) vanishes has integral zero. -/
theorem integral_eq_zero_of_sphere [Nontrivial E] {F : E → ℝ} (hF : Integrable F)
    (h : ∀ r : ℝ, 0 < r → ∫ ω : sphere (0 : E) 1, F (r • (ω : E)) ∂(volume.toSphere) = 0) :
    ∫ x, F x = 0 := by
  set e := homeomorphUnitSphereProd E
  have mp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  set g : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℝ := fun q => F (q.2.1 • (q.1 : E)) with hg_def
  have hg : ∀ x : ({0}ᶜ : Set E), g (e x) = F x := fun x => by
    have hx : ‖(x : E)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
    simp only [g, e, homeomorphUnitSphereProd_apply_snd_coe,
      homeomorphUnitSphereProd_apply_fst_coe, smul_smul, mul_inv_cancel₀ hx, one_smul]
  have hcomp : ∫ x, F x = ∫ q, g q ∂((volume : Measure E).toSphere.prod
        (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
    calc ∫ x, F x = ∫ x : ({0}ᶜ : Set E), F x ∂((volume : Measure E).comap (↑)) := by
          rw [integral_subtype_comap (measurableSet_singleton _).compl,
            restrict_compl_singleton]
      _ = _ := by
          rw [← mp.integral_comp e.measurableEmbedding g]
          exact integral_congr_ae (Filter.Eventually.of_forall fun x => (hg x).symm)
  have hint : Integrable g ((volume : Measure E).toSphere.prod
      (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
    rw [← mp.integrable_comp_emb e.measurableEmbedding]
    have : g ∘ e = fun x : ({0}ᶜ : Set E) => F x := funext hg
    rw [this]
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : E)).compl).1
      hF.integrableOn
  rw [hcomp, integral_prod_symm _ hint]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun r => ?_)
  exact h r.1 r.2

/-- The derivative of `f ⋆ g` for a compactly supported `C¹` kernel `g`. -/
theorem fderiv_convolution_right {f g : E → ℝ} (hcg : HasCompactSupport g)
    (hf : LocallyIntegrable f) (hg : ContDiff ℝ 1 g) :
    fderiv ℝ (f ⋆ₗ g) = convolution f (fderiv ℝ g)
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompR E) volume :=
  funext fun x => (hcg.hasFDerivAt_convolution_right _ hf hg x).fderiv

/-- The Laplacian falls on a compactly supported `C²` kernel: `Δ (f ⋆ g) = f ⋆ Δ g`. -/
theorem laplacian_convolution_right {f g : E → ℝ} (hcg : HasCompactSupport g)
    (hf : LocallyIntegrable f) (hg : ContDiff ℝ 2 g) (x : E) :
    Δ (f ⋆ₗ g) x = (f ⋆ₗ (Δ g)) x := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hdg : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hcdg : HasCompactSupport (fderiv ℝ g) := hcg.fderiv ℝ
  have hddc : Continuous (fderiv ℝ (fderiv ℝ g)) := hdg.continuous_fderiv one_ne_zero
  have hcddg : HasCompactSupport (fderiv ℝ (fderiv ℝ g)) := hcdg.fderiv ℝ
  have hcv : ∀ v : E, HasCompactSupport (fun a => fderiv ℝ (fderiv ℝ g) a v) := fun v =>
    hcddg.comp_left (g := fun T : E →L[ℝ] E →L[ℝ] ℝ => T v) (by simp)
  have hcvw : ∀ v w : E, HasCompactSupport (fun a => fderiv ℝ (fderiv ℝ g) a v w) := fun v w =>
    hcddg.comp_left (g := fun T : E →L[ℝ] E →L[ℝ] ℝ => T v w) (by simp)
  have happ : ∀ v w : E, fderiv ℝ (fderiv ℝ (f ⋆ₗ g)) x v w =
      (f ⋆ₗ (fun a => fderiv ℝ (fderiv ℝ g) a v w)) x := by
    intro v w
    rw [fderiv_convolution_right hcg hf hg1,
      (hcdg.hasFDerivAt_convolution_right _ hf hdg x).fderiv,
      convolution_precompR_apply _ hf hcddg hddc,
      convolution_precompR_apply _ hf (hcv v) (by fun_prop)]
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Finset.sum_congr rfl (fun i _ => happ _ _)]
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_finsetSum]
  · simp [Finset.mul_sum]
  · intro i _
    exact ((hcvw _ _).convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hf
      (by fun_prop) x)

/-- Second derivative at `0` of `t ↦ (a + 2 b t + c t²)^(k+1)`. -/
theorem deriv_deriv_sq_pow (a b c : ℝ) (k : ℕ) :
    deriv (deriv fun t : ℝ => (a + 2 * b * t + c * t ^ 2) ^ (k + 1)) 0 =
      (k + 1) * k * a ^ (k - 1) * (2 * b) ^ 2 + (k + 1) * a ^ k * (2 * c) := by
  set q : ℝ → ℝ := fun t => a + 2 * b * t + c * t ^ 2
  have hq : ∀ t, HasDerivAt q (2 * b + 2 * c * t) t := fun t => by
    have := (((hasDerivAt_id t).const_mul (2 * b)).const_add a).add
      ((hasDerivAt_pow 2 t).const_mul c)
    convert this using 1
    · funext x; simp only [q, Pi.add_apply, id]
    · simp; ring
  have h1 : deriv (fun t => q t ^ (k + 1)) =
      fun t => (k + 1 : ℕ) * q t ^ k * (2 * b + 2 * c * t) := by
    funext t; exact ((hq t).pow (k + 1)).deriv
  change deriv (deriv fun t => q t ^ (k + 1)) 0 = _
  rw [h1]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : (fun t => ((0 + 1 : ℕ) : ℝ) * q t ^ 0 * (2 * b + 2 * c * t)) =
        fun t => 2 * b + 2 * c * t := by funext t; simp
    rw [this]
    have h := ((hasDerivAt_id (0:ℝ)).const_mul (2 * c)).const_add (2 * b)
    simp only [id, mul_one] at h
    rw [h.deriv]; simp
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h2 : HasDerivAt (fun t => (((m + 1 + 1 : ℕ) : ℝ) * q t ^ (m + 1)) * (2 * b + 2 * c * t))
        ((((m + 1 + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * q 0 ^ m * (2 * b + 2 * c * 0))) *
          (2 * b + 2 * c * 0) + (((m + 1 + 1 : ℕ) : ℝ) * q 0 ^ (m + 1)) * (2 * c)) 0 := by
      have hl := ((hq 0).pow (m + 1)).const_mul ((m + 1 + 1 : ℕ) : ℝ)
      have hr : HasDerivAt (fun t : ℝ => 2 * b + 2 * c * t) (2 * c) 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).const_mul (2 * c)).const_add (2 * b)
      convert hl.mul hr using 1
      simp
    rw [h2.deriv]
    simp only [q]
    push_cast
    ring

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- `Δ ‖x‖^{2(k+1)} = 2(k+1)(2k+n) ‖x‖^{2k}` with `n = dim E`. -/
theorem laplacian_norm_sq_pow [Nontrivial E] (k : ℕ) (z : E) :
    Δ (fun x : E => (‖x‖ ^ 2) ^ (k + 1)) z =
      2 * (k + 1) * (2 * k + Module.finrank ℝ E) * (‖z‖ ^ 2) ^ k := by
  have hc : ContDiffAt ℝ 2 (fun x : E => (‖x‖ ^ 2) ^ (k + 1)) z :=
    ((contDiff_norm_sq ℝ).pow _).contDiffAt
  set b := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply_eq_deriv_deriv hc]
  have hline : ∀ i, (fun t : ℝ => (‖z + t • b i‖ ^ 2) ^ (k + 1)) =
      fun t => (‖z‖ ^ 2 + 2 * inner ℝ z (b i) * t + 1 * t ^ 2) ^ (k + 1) := by
    intro i; funext t
    rw [norm_add_sq_real, inner_smul_right, norm_smul, b.orthonormal.1 i, Real.norm_eq_abs,
      mul_one, sq_abs]
    ring
  have hterm : ∀ i, deriv (deriv fun t : ℝ => (‖z + t • b i‖ ^ 2) ^ (k + 1)) 0 =
      (k + 1) * k * (‖z‖ ^ 2) ^ (k - 1) * (2 * inner ℝ z (b i)) ^ 2 +
        (k + 1) * (‖z‖ ^ 2) ^ k * (2 * 1) := fun i => by
    rw [hline i, deriv_deriv_sq_pow]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  have hsum : ∑ i, inner ℝ z (b i) ^ 2 = ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner z z]
    congr 1; funext i; rw [real_inner_comm (b i) z]; ring
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, mul_pow,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp; ring
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    push_cast; ring

/-- The `k`-th radial moment `x ↦ ∫ ‖x - y‖^{2k} f(y) dy`. -/
noncomputable def radialMoment (f : E → ℝ) (k : ℕ) (x : E) : ℝ :=
  ∫ y, (‖x - y‖ ^ 2) ^ k * f y

/-- Cut-off kernel `χ(z) ‖z‖^{2k}`, with `χ = 1` on `closedBall 0 D`. -/
noncomputable def cutKernel (D : ℝ) (hD : 0 < D) (k : ℕ) (z : E) : ℝ :=
  (⟨D, D + 1, hD, by linarith⟩ : ContDiffBump (0 : E)) z * (‖z‖ ^ 2) ^ k

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- The cut-off kernel is `C²`. -/
theorem cutKernel_contDiff {D : ℝ} (hD : 0 < D) (k : ℕ) :
    ContDiff ℝ 2 (cutKernel (E := E) D hD k) := by
  unfold cutKernel
  exact (ContDiffBump.contDiff _).mul ((contDiff_norm_sq ℝ).pow _)

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- The cut-off kernel has compact support. -/
theorem cutKernel_hasCompactSupport {D : ℝ} (hD : 0 < D) (k : ℕ) :
    HasCompactSupport (cutKernel (E := E) D hD k) :=
  (ContDiffBump.hasCompactSupport _).mul_right

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- The cut-off kernel agrees with `‖z‖^{2k}` on `closedBall 0 D`. -/
theorem cutKernel_eq {D : ℝ} (hD : 0 < D) (k : ℕ) {z : E} (hz : ‖z‖ ≤ D) :
    cutKernel D hD k z = (‖z‖ ^ 2) ^ k := by
  rw [cutKernel, ContDiffBump.one_of_mem_closedBall _ (by simpa using hz), one_mul]

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- The cut-off kernel agrees with `‖z‖^{2k}` near every point of `ball 0 D`. -/
theorem cutKernel_eventuallyEq {D : ℝ} (hD : 0 < D) (k : ℕ) {z : E} (hz : ‖z‖ < D) :
    cutKernel D hD k =ᶠ[nhds z] fun x => (‖x‖ ^ 2) ^ k := by
  filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0 : E) D by simpa using hz)] with x hx
  exact cutKernel_eq hD k (by simpa using (mem_ball_zero_iff.1 hx).le)

variable {f : E → ℝ} {R : ℝ}

omit [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- On `ball 0 A` the radial moment is a convolution with a compactly supported kernel. -/
theorem radialMoment_eq_conv (hR : 0 < R) (hsupp : ∀ y, R < ‖y‖ → f y = 0) {A : ℝ}
    (hA : 0 < A) (k : ℕ) {x : E} (hx : ‖x‖ < A) :
    radialMoment f k x = (f ⋆ₗ cutKernel (A + R) (by linarith) k) x := by
  rw [convolution_def, radialMoment]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  by_cases hy : R < ‖y‖
  · simp [hsupp y hy]
  · rw [cutKernel_eq, mul_comm]
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ A + R := by linarith [not_lt.1 hy]

omit [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- Local form of `radialMoment_eq_conv`. -/
theorem radialMoment_eventuallyEq_conv (hR : 0 < R) (hsupp : ∀ y, R < ‖y‖ → f y = 0)
    {A : ℝ} (hA : 0 < A) (k : ℕ) {x : E} (hx : ‖x‖ < A) :
    radialMoment f k =ᶠ[nhds x] (f ⋆ₗ cutKernel (A + R) (by linarith) k) := by
  filter_upwards [isOpen_ball.mem_nhds (show x ∈ ball (0 : E) A by simpa using hx)] with z hz
  exact radialMoment_eq_conv hR hsupp hA k (by simpa using hz)

/-- Radial moments of a compactly supported continuous function are `C²`. -/
theorem radialMoment_contDiffAt (hf : Continuous f) (hR : 0 < R)
    (hsupp : ∀ y, R < ‖y‖ → f y = 0) (k : ℕ) (x : E) :
    ContDiffAt ℝ 2 (radialMoment f k) x := by
  have hA : 0 < ‖x‖ + 1 := by positivity
  refine ContDiffAt.congr_of_eventuallyEq ?_
    (radialMoment_eventuallyEq_conv hR hsupp hA k (by linarith))
  exact ((cutKernel_hasCompactSupport _ k).contDiff_convolution_right _
    hf.locallyIntegrable (cutKernel_contDiff _ k)).contDiffAt

/-- Radial moments of a compactly supported continuous function are continuous. -/
theorem radialMoment_continuous (hf : Continuous f) (hR : 0 < R)
    (hsupp : ∀ y, R < ‖y‖ → f y = 0) (k : ℕ) : Continuous (radialMoment f k) :=
  continuous_iff_continuousAt.2 fun x => (radialMoment_contDiffAt hf hR hsupp k x).continuousAt

/-- The moment recursion `Δ Q_{k+1} = 2(k+1)(2k+n) Q_k`. -/
theorem laplacian_radialMoment (hf : Continuous f) (hR : 0 < R)
    (hsupp : ∀ y, R < ‖y‖ → f y = 0) [Nontrivial E] (k : ℕ) (x : E) :
    Δ (radialMoment f (k + 1)) x =
      2 * (k + 1) * (2 * k + Module.finrank ℝ E) * radialMoment f k x := by
  have hA : 0 < ‖x‖ + 1 := by positivity
  have hAR : 0 < ‖x‖ + 1 + R := by linarith
  rw [(laplacian_congr_nhds (radialMoment_eventuallyEq_conv hR hsupp hA (k + 1)
      (by linarith))).eq_of_nhds,
    laplacian_convolution_right (cutKernel_hasCompactSupport _ _) hf.locallyIntegrable
      (cutKernel_contDiff _ _),
    radialMoment_eq_conv hR hsupp hA k (by linarith), convolution_def, convolution_def,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  by_cases hy : R < ‖y‖
  · simp [hsupp y hy]
  · have hxy : ‖x - y‖ < ‖x‖ + 1 + R := by
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
        _ < ‖x‖ + 1 + R := by linarith [not_lt.1 hy]
    rw [(laplacian_congr_nhds (cutKernel_eventuallyEq hAR (k + 1) hxy)).eq_of_nhds,
      laplacian_norm_sq_pow,
      cutKernel_eq hAR k hxy.le]
    ring

omit [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- `Q_0` is constant, hence harmonic. -/
theorem laplacian_radialMoment_zero (x : E) : Δ (radialMoment f 0) x = 0 := by
  have : radialMoment f 0 = fun _ => ∫ y, f y := by
    funext z; simp [radialMoment]
  rw [this, laplacian_const]; rfl

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- A function vanishing off `closedBall 0 R` has compact support. -/
theorem hasCompactSupport_of_supp (hsupp : ∀ y, R < ‖y‖ → f y = 0) : HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_closedBall 0 R) fun y hy =>
    hsupp y (by simpa using hy)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
/-- Continuity of the moment integrand. -/
theorem continuous_moment_integrand (hf : Continuous f) (k : ℕ) (x : E) :
    Continuous fun y => (‖x - y‖ ^ 2) ^ k * f y := by fun_prop

/-- Integrability of the moment integrand. -/
theorem integrable_moment_integrand (hf : Continuous f) (hsupp : ∀ y, R < ‖y‖ → f y = 0)
    (k : ℕ) (x : E) : Integrable fun y => (‖x - y‖ ^ 2) ^ k * f y :=
  (continuous_moment_integrand hf k x).integrable_of_hasCompactSupport
    (hasCompactSupport_of_supp hsupp).mul_left

/-- Vanishing spherical means about `p` force all radial moments about `p` to vanish. -/
theorem radialMoment_eq_zero_of_sphere [Nontrivial E] (hf : Continuous f)
    (hsupp : ∀ y, R < ‖y‖ → f y = 0) {p : E}
    (hp : ∀ r : ℝ, 0 < r → ∫ ω : sphere (0 : E) 1, f (p + r • (ω : E)) ∂(volume.toSphere) = 0)
    (k : ℕ) : radialMoment f k p = 0 := by
  have hshift : radialMoment f k p = ∫ w, (‖w‖ ^ 2) ^ k * f (p + w) := by
    rw [radialMoment, ← integral_add_left_eq_self (fun y => (‖p - y‖ ^ 2) ^ k * f y) p]
    simp
  rw [hshift]
  refine integral_eq_zero_of_sphere ?_ fun r hr => ?_
  · have hc : Continuous fun w : E => (‖w‖ ^ 2) ^ k * f (p + w) := by fun_prop
    refine hc.integrable_of_hasCompactSupport ?_
    have := (hasCompactSupport_of_supp hsupp).comp_homeomorph (Homeomorph.addLeft p)
    exact this.mul_left
  · have hn : ∀ ω : sphere (0 : E) 1, ‖r • (ω : E)‖ = r := fun ω => by
      rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    simp_rw [hn]
    rw [integral_const_mul, hp r hr, mul_zero]

variable {U : Set E}

/-- All radial moments vanish on `closure U`. -/
theorem radialMoment_eqOn_zero [Nontrivial E] (hf : Continuous f) (hR : 0 < R)
    (hsupp : ∀ y, R < ‖y‖ → f y = 0) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hdata : ∀ p ∈ frontier U, ∀ r : ℝ, 0 < r →
      ∫ ω : sphere (0 : E) 1, f (p + r • (ω : E)) ∂(volume.toSphere) = 0)
    (k : ℕ) : EqOn (radialMoment f k) 0 (closure U) := by
  have hb : EqOn (radialMoment f k) 0 (frontier U) := fun p hp =>
    radialMoment_eq_zero_of_sphere hf hsupp (hdata p hp) k
  have hc0 : ContinuousOn (0 : E → ℝ) (closure U) := continuousOn_const
  have hd0 : ∀ x ∈ U, ContDiffAt ℝ 2 (0 : E → ℝ) x := fun _ _ => contDiffAt_const
  have hl0 : ∀ x ∈ U, -Δ (0 : E → ℝ) x = 0 := fun x _ => by
    rw [show (0 : E → ℝ) = fun _ => (0 : ℝ) from rfl, laplacian_const]; simp
  induction k with
  | zero =>
    exact eqOn_closure_of_neg_laplacian_eq
      hU hUb (radialMoment_continuous hf hR hsupp 0).continuousOn hc0
      (fun x _ => radialMoment_contDiffAt hf hR hsupp 0 x) hd0
      (fun x _ => by rw [laplacian_radialMoment_zero]; simp) hl0 hb
  | succ k ih =>
    refine eqOn_closure_of_neg_laplacian_eq
      hU hUb (radialMoment_continuous hf hR hsupp _).continuousOn hc0
      (fun x _ => radialMoment_contDiffAt hf hR hsupp _ x) hd0 (fun x hx => ?_) hl0 hb
    rw [laplacian_radialMoment hf hR hsupp, ih (fun p hp => radialMoment_eq_zero_of_sphere hf
      hsupp (hdata p hp) k) (subset_closure hx)]
    simp

/-- Vanishing of all radial moments about `x` gives vanishing against every radial
continuous weight (Weierstrass approximation). -/
theorem integral_radial_eq_zero (hf : Continuous f) (hsupp : ∀ y, R < ‖y‖ → f y = 0)
    {x : E} (hmom : ∀ k, radialMoment f k x = 0) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ y, φ (‖x - y‖ ^ 2) * f y = 0 := by
  have hcs := hasCompactSupport_of_supp hsupp
  set C := ∫ y, |f y|
  have hC : 0 ≤ C := integral_nonneg fun _ => abs_nonneg _
  have hpoly : ∀ P : Polynomial ℝ, ∫ y, P.eval (‖x - y‖ ^ 2) * f y = 0 := fun P => by
    simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun i _ => ?_
      simp_rw [mul_assoc]
      rw [integral_const_mul]
      have := hmom i
      rw [radialMoment] at this
      rw [this, mul_zero]
    · intro i _
      simp_rw [mul_assoc]
      exact (integrable_moment_integrand hf hsupp i x).const_mul _
  have hbound : ∀ ε : ℝ, 0 < ε → |∫ y, φ (‖x - y‖ ^ 2) * f y| ≤ ε * C := fun ε hε => by
    obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 ((‖x‖ + R) ^ 2) φ
      hφ.continuousOn ε hε
    have hi1 : Integrable fun y => φ (‖x - y‖ ^ 2) * f y :=
      (by fun_prop : Continuous fun y => φ (‖x - y‖ ^ 2) * f y).integrable_of_hasCompactSupport
        hcs.mul_left
    have hi2 : Integrable fun y => P.eval (‖x - y‖ ^ 2) * f y :=
      (by fun_prop : Continuous fun y => P.eval (‖x - y‖ ^ 2) * f y).integrable_of_hasCompactSupport
        hcs.mul_left
    have heq : ∫ y, φ (‖x - y‖ ^ 2) * f y =
        ∫ y, (φ (‖x - y‖ ^ 2) - P.eval (‖x - y‖ ^ 2)) * f y := by
      simp_rw [sub_mul]
      rw [integral_sub hi1 hi2, hpoly, sub_zero]
    rw [heq, ← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hf.abs.integrable_of_hasCompactSupport
      hcs.abs).const_mul ε) (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hy : R < ‖y‖
    · simp [hsupp y hy]
    · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hmem : ‖x - y‖ ^ 2 ∈ Set.Icc 0 ((‖x‖ + R) ^ 2) := by
        refine ⟨by positivity, pow_le_pow_left₀ (norm_nonneg _) ?_ 2⟩
        calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
          _ ≤ ‖x‖ + R := by linarith [not_lt.1 hy]
      rw [abs_sub_comm]
      exact (hP _ hmem).le
  by_contra hne
  have hpos : 0 < |∫ y, φ (‖x - y‖ ^ 2) * f y| := abs_pos.2 hne
  set I := |∫ y, φ (‖x - y‖ ^ 2) * f y|
  have h1 := hbound (I / (C + 1)) (by positivity)
  have h2 : I / (C + 1) * C < I := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- If `f` integrates to zero against every continuous radial weight about `x`, then
`f x ≤ 0` (a positive bump argument). -/
theorem le_zero_of_integral_radial (hf : Continuous f) (hsupp : ∀ y, R < ‖y‖ → f y = 0)
    {x : E} (hA : ∀ φ : ℝ → ℝ, Continuous φ → ∫ y, φ (‖x - y‖ ^ 2) * f y = 0) :
    f x ≤ 0 := by
  by_contra h
  push Not at h
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1
    (hf.continuousAt.eventually (lt_mem_nhds h))
  set φ : ℝ → ℝ := fun s => max 0 (ρ ^ 2 - s)
  have hφ : Continuous φ := by fun_prop
  have hG : Continuous fun y => φ (‖x - y‖ ^ 2) * f y := by fun_prop
  have hpos := hG.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := volume) (x := x)
    (hasCompactSupport_of_supp hsupp).mul_left (fun y => ?_) (by
      have hφx : φ (‖x - x‖ ^ 2) = ρ ^ 2 := by
        simp only [φ, sub_self, norm_zero]
        rw [max_eq_right (by nlinarith)]
        ring
      rw [hφx]
      exact mul_ne_zero (by positivity) h.ne')
  · rw [hA φ hφ] at hpos
    exact lt_irrefl _ hpos
  · simp only [Pi.zero_apply, φ]
    by_cases hy : ‖x - y‖ < ρ
    · exact mul_nonneg (le_max_left _ _)
        (hball (by rw [dist_comm, dist_eq_norm]; exact hy)).le
    · have : ρ ^ 2 - ‖x - y‖ ^ 2 ≤ 0 := by nlinarith [not_lt.1 hy]
      simp [max_eq_left this]

/-- Vanishing radial moments about `x` force `f x = 0`. -/
theorem eq_zero_of_radialMoment (hf : Continuous f) (hsupp : ∀ y, R < ‖y‖ → f y = 0)
    {x : E} (hmom : ∀ k, radialMoment f k x = 0) : f x = 0 := by
  have hA := fun φ (hφ : Continuous φ) => integral_radial_eq_zero hf hsupp hmom hφ
  refine le_antisymm (le_zero_of_integral_radial hf hsupp hA) ?_
  have hsupp' : ∀ y, R < ‖y‖ → (-f) y = 0 := fun y hy => by simp [hsupp y hy]
  have := le_zero_of_integral_radial (f := -f) hf.neg hsupp' (x := x) fun φ hφ => by
    simp only [Pi.neg_apply, mul_neg, integral_neg, hA φ hφ, neg_zero]
  simpa using this

/-- **Uniqueness for spherical means centred on a closed surface.** A continuous function
supported in `closure U`, `U` bounded and open, whose spherical means about every point of
`frontier U` vanish for all radii, is identically zero. -/
theorem eq_zero_of_sphereMeans_frontier [Nontrivial E] {f : E → ℝ} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hf : Continuous f) (hsupp : ∀ x ∉ closure U, f x = 0)
    (hdata : ∀ p ∈ frontier U, ∀ r : ℝ, 0 < r →
      ∫ ω : sphere (0 : E) 1, f (p + r • (ω : E)) ∂(volume.toSphere) = 0) :
    f = 0 := by
  obtain ⟨R₀, hR₀⟩ := hUb.closure.subset_closedBall 0
  set R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hsupp' : ∀ y, R < ‖y‖ → f y = 0 := fun y hy => hsupp y fun hy' => by
    have := mem_closedBall_zero_iff.1 (hR₀ hy')
    linarith [le_max_left R₀ 1]
  have hU0 : EqOn f 0 U := fun x hx => eq_zero_of_radialMoment hf hsupp' fun k =>
    radialMoment_eqOn_zero hf hR hsupp' hU hUb hdata k (subset_closure hx)
  have hcl : EqOn f 0 (closure U) := hU0.closure hf continuous_const
  funext x
  by_cases hx : x ∈ closure U
  · exact hcl hx
  · exact hsupp x hx

/-- **Injectivity of the spherical mean transform with centres on a closed surface.** -/
theorem eq_of_sphereMeans_frontier [Nontrivial E] {f₁ f₂ : E → ℝ} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hsupp₁ : ∀ x ∉ closure U, f₁ x = 0) (hsupp₂ : ∀ x ∉ closure U, f₂ x = 0)
    (hdata : ∀ p ∈ frontier U, ∀ r : ℝ, 0 < r →
      ∫ ω : sphere (0 : E) 1, f₁ (p + r • (ω : E)) ∂(volume.toSphere) =
        ∫ ω : sphere (0 : E) 1, f₂ (p + r • (ω : E)) ∂(volume.toSphere)) :
    f₁ = f₂ := by
  have h := eq_zero_of_sphereMeans_frontier (f := f₁ - f₂) hU hUb (hf₁.sub hf₂)
    (fun x hx => by simp [hsupp₁ x hx, hsupp₂ x hx]) fun p hp r hr => by
      have hi : ∀ g : E → ℝ, Continuous g →
          Integrable (fun ω : sphere (0 : E) 1 => g (p + r • (ω : E))) volume.toSphere :=
        fun g hg => (by fun_prop : Continuous fun ω : sphere (0 : E) 1 =>
          g (p + r • (ω : E))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp only [Pi.sub_apply]
      rw [integral_sub (hi _ hf₁) (hi _ hf₂), hdata p hp r hr, sub_self]
  exact sub_eq_zero.1 h

/-- **Photoacoustic uniqueness on a ball.** Detectors on the sphere `sphere c ρ`: a
continuous source supported in `closedBall c ρ` is determined by its spherical means about
the detector points. -/
theorem eq_of_sphereMeans_sphere [Nontrivial E] {f₁ f₂ : E → ℝ} {c : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hsupp₁ : ∀ x ∉ closedBall c ρ, f₁ x = 0) (hsupp₂ : ∀ x ∉ closedBall c ρ, f₂ x = 0)
    (hdata : ∀ p ∈ sphere c ρ, ∀ r : ℝ, 0 < r →
      ∫ ω : sphere (0 : E) 1, f₁ (p + r • (ω : E)) ∂(volume.toSphere) =
        ∫ ω : sphere (0 : E) 1, f₂ (p + r • (ω : E)) ∂(volume.toSphere)) :
    f₁ = f₂ := by
  refine eq_of_sphereMeans_frontier (U := ball c ρ) isOpen_ball Metric.isBounded_ball hf₁ hf₂
    ?_ ?_ ?_
  · rwa [closure_ball c hρ.ne']
  · rwa [closure_ball c hρ.ne']
  · rwa [frontier_ball c hρ.ne']

end General

/-- **Photoacoustic uniqueness in `ℝ³`.** Two continuous sources supported in
`closedBall c ρ` with the same spherical means about every detector point of `sphere c ρ` and
every radius coincide. -/
theorem photoacoustic_uniqueness_three {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {c : EuclideanSpace ℝ (Fin 3)} {ρ : ℝ} (hρ : 0 < ρ)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hsupp₁ : ∀ x ∉ closedBall c ρ, f₁ x = 0) (hsupp₂ : ∀ x ∉ closedBall c ρ, f₂ x = 0)
    (hdata : ∀ p ∈ sphere c ρ, ∀ r : ℝ, 0 < r →
      ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, f₁ (p + r • (ω : _)) ∂(volume.toSphere) =
        ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, f₂ (p + r • (ω : _)) ∂(volume.toSphere)) :
    f₁ = f₂ :=
  eq_of_sphereMeans_sphere hρ hf₁ hf₂ hsupp₁ hsupp₂ hdata

end MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND
