/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.PhotoacousticKirchhoffPressureND

/-!
# Darboux's equation and Kirchhoff's solution of the wave equation

For `f` of class `C²` with compact support on a finite-dimensional real inner product space of
dimension `n`, let `M(x, t) = ∫_S f(x + t ω) dω` be its (unnormalised) spherical mean. This file
proves Darboux's equation `M_tt + (n - 1)/t · M_t = M[Δ f]` for `t > 0`, that the Laplacian in `x`
commutes with `M`, and deduces that in `ℝ³` Kirchhoff's function `u(x, t) = t · M(x, t)` solves the
wave equation `u_tt = Δₓ u` for `t > 0`, with `u(x, 0) = 0` and `u_t(x, 0) = |S| f(x)`. So the
Kirchhoff pressure `p = u_t` of `PhotoacousticKirchhoffPressureND` is the time derivative of a wave
solution, starts from `p(x, 0) = |S| f(x)`, and satisfies `p_tt = p[Δ f]`.

## Main results

* `darboux`, `darboux_deriv`: Darboux's equation in every dimension `n ≥ 1`.
* `laplacian_sphereMean`: `Δₓ M f(x, t) = M (Δ f)(x, t)`.
* `kirchhoff_wave_three`: in `ℝ³`, `∂ₜ² (t M f) = Δₓ (t M f)` for `t > 0`.
* `kirchhoffPressure_zero`: `p(x, 0) = |S| f(x)`.
* `deriv_deriv_kirchhoffPressure_three`: in `ℝ³`, `∂ₜ² p[f] = p[Δ f]` for `t > 0` (`f ∈ C³`).

## Route (no divergence theorem)

Darboux's equation is proved weakly in the radius and then pointwise.

1. `radial_green`: for a radial test function `ψ(y) = φ(‖y‖²)`, the whole-space Green identity
   `∫ ψ(y) Δf(x + y) dy = ∫ f(x + y) Δψ(y) dy` (from `Δ (f ⋆ ψ) = f ⋆ Δψ = ψ ⋆ Δf`,
   `laplacian_convolution_right` of `PhotoacousticSphereUniquenessND`), with
   `Δψ = 4‖y‖² φ'' + 2n φ'` (`laplacian_comp_norm_sq`), written in polar coordinates
   (`integral_polar`).
2. `intervalIntegral_radial_parts`: one integration by parts in `r` (an explicit antiderivative
   and the fundamental theorem of calculus) moves the radial operator from `φ(r²)` to `M`.
3. `darboux_mul`: the resulting identity `∫ g(r) D(r) dr = 0` holds for every smooth `g` with
   compact support in `(0, ∞)` (taking `φ(s) = g(√s)`), so the continuous function
   `D = r^{n-1}(M[Δf] - M'') - (n-1) r^{n-2} M'` vanishes on `(0, ∞)`
   (`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`).

`laplacian_sphereMean` differentiates twice under the sphere integral, applying the first
derivative to a fixed vector before the second differentiation.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS (2010), §2.4.1 (Euler-Poisson-
  Darboux equation and Kirchhoff's formula).
* F. John, *Plane Waves and Spherical Means Applied to Partial Differential Equations*,
  Interscience (1955), Chapter I.
* P. Kuchment, L. Kunyansky, *Mathematics of photoacoustic and thermoacoustic tomography*,
  Handbook of Mathematical Methods in Imaging (2011), arXiv:0912.2022, eq. (4).

The proof was written for this file; `integral_volumeIoiPow` is adapted from the Track I1
module `SphericalMeanThermoacousticTomographyND` (atlas-lean PR #602). No code was copied from
other formalizations.

## Scope

Proved: Darboux's equation (every dimension), commutation of `Δₓ` with spherical means, the wave
equation for Kirchhoff's `u = t M f` in `ℝ³` for `t > 0` with both initial values, and the time
half `p_tt = p[Δ f]` for the Kirchhoff pressure `p = u_t`.
Not proved here: `Δₓ p[f] = p[Δ f]` (it needs `∂ₜ` and `Δₓ` to commute, i.e. symmetry of mixed
third derivatives), hence the full wave equation for `p` itself, and `p_t(x, 0) = 0` (it needs
`∫_S ω dω = 0`). Uniqueness of wave solutions is not addressed, so this does not show that every
solution of the PAT Cauchy problem is Kirchhoff's.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Metric Set InnerProductSpace
open MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple
open MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND
open MathlibExt.Analysis.Scattering.PhotoacousticKirchhoffPressureND
open scoped Laplacian Convolution

namespace MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND

/-- Second derivative at `0` of `t ↦ φ (a + 2 b t + t²)`. -/
theorem deriv_deriv_comp_quad {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (a b : ℝ) :
    deriv (deriv fun t => φ (a + 2 * b * t + t ^ 2)) 0 =
      deriv (deriv φ) a * (2 * b) ^ 2 + deriv φ a * 2 := by
  have hφ' : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) φ from hφ)).2.2
  have h1 : ∀ x, HasDerivAt φ (deriv φ x) x := fun x =>
    ((hφ.differentiable (by norm_num)) x).hasDerivAt
  have h2 : ∀ x, HasDerivAt (deriv φ) (deriv (deriv φ) x) x := fun x =>
    ((hφ'.differentiable one_ne_zero) x).hasDerivAt
  set q : ℝ → ℝ := fun t => a + 2 * b * t + t ^ 2
  have hq : ∀ t, HasDerivAt q (2 * b + 2 * t) t := fun t => by
    have := (((hasDerivAt_id t).const_mul (2 * b)).const_add a).add (hasDerivAt_pow 2 t)
    convert this using 1
    · funext x; simp only [q, Pi.add_apply, id]
    · simp
  have hd : deriv (fun t => φ (q t)) = fun t => deriv φ (q t) * (2 * b + 2 * t) := by
    funext t; exact ((h1 (q t)).comp t (hq t)).deriv
  change deriv (deriv fun t => φ (q t)) 0 = _
  rw [hd]
  have hl : HasDerivAt (fun t : ℝ => 2 * b + 2 * t) 2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * b)
  have h3 := ((h2 (q 0)).comp 0 (hq 0)).mul hl
  rw [show (fun t => deriv φ (q t) * (2 * b + 2 * t)) = (deriv φ ∘ q * fun t => 2 * b + 2 * t)
    from rfl, h3.deriv]
  simp only [q, Function.comp]
  ring_nf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `Δ φ(‖x‖²) = 4 ‖x‖² φ''(‖x‖²) + 2 n φ'(‖x‖²)`, `n = dim E`. -/
theorem laplacian_comp_norm_sq {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (z : E) :
    Δ (fun x : E => φ (‖x‖ ^ 2)) z =
      4 * ‖z‖ ^ 2 * deriv (deriv φ) (‖z‖ ^ 2) +
        2 * Module.finrank ℝ E * deriv φ (‖z‖ ^ 2) := by
  have hc : ContDiffAt ℝ 2 (fun x : E => φ (‖x‖ ^ 2)) z :=
    (hφ.comp (contDiff_norm_sq ℝ)).contDiffAt
  set b := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply_eq_deriv_deriv hc]
  have hline : ∀ i, (fun t : ℝ => φ (‖z + t • b i‖ ^ 2)) =
      fun t => φ (‖z‖ ^ 2 + 2 * inner ℝ z (b i) * t + t ^ 2) := by
    intro i; funext t
    rw [norm_add_sq_real, inner_smul_right, norm_smul, b.orthonormal.1 i, Real.norm_eq_abs,
      mul_one, sq_abs]
    ring_nf
  have hterm : ∀ i, deriv (deriv fun t : ℝ => φ (‖z + t • b i‖ ^ 2)) 0 =
      deriv (deriv φ) (‖z‖ ^ 2) * (2 * inner ℝ z (b i)) ^ 2 + deriv φ (‖z‖ ^ 2) * 2 :=
    fun i => by rw [hline i, deriv_deriv_comp_quad hφ]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  have hsum : ∑ i, inner ℝ z (b i) ^ 2 = ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner z z]
    congr 1; funext i; rw [real_inner_comm (b i) z]; ring
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_pow, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  ring

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Integral against `volumeIoiPow k` as a weighted integral over `(0, ∞)` (adapted from
the Track I1 module `SphericalMeanThermoacousticTomographyND`, atlas-lean PR #602). -/
theorem integral_volumeIoiPow (k : ℕ) (h : ℝ → ℝ) :
    ∫ r : Ioi (0 : ℝ), h r ∂(Measure.volumeIoiPow k) = ∫ r in Ioi (0 : ℝ), r ^ k * h r := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi fun a ↦ Real.toNNReal (a ^ k) • h a]
  · refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _), smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-- **Polar coordinates**: `∫ F = ∫₀^∞ r^{n-1} ∫_S F(r ω) dω dr`. -/
theorem integral_polar [Nontrivial E] {F : E → ℝ} (hF : Integrable F) :
    ∫ x, F x = ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) *
      ∫ ω : sphere (0 : E) 1, F (r • (ω : E)) ∂(volume.toSphere) := by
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
  exact integral_volumeIoiPow _ fun r => ∫ ω : sphere (0 : E) 1, F (r • (ω : E)) ∂(volume.toSphere)

/-! ### Radial derivatives of the spherical mean -/

/-- `∫_S Df(y + t ω) ω dω`, the radial derivative of the spherical mean. -/
noncomputable def sphereMeanD (f : E → ℝ) (y : E) (t : ℝ) : ℝ :=
  ∫ ω : sphere (0 : E) 1, fderiv ℝ f (y + t • (ω : E)) (ω : E) ∂(volume.toSphere)

/-- `∫_S D²f(y + t ω)(ω, ω) dω`, the second radial derivative of the spherical mean. -/
noncomputable def sphereMeanDD (f : E → ℝ) (y : E) (t : ℝ) : ℝ :=
  ∫ ω : sphere (0 : E) 1, fderiv ℝ (fderiv ℝ f) (y + t • (ω : E)) (ω : E) (ω : E)
    ∂(volume.toSphere)

theorem continuous_sphere_integral {G : ℝ → sphere (0 : E) 1 → ℝ}
    (hG : Continuous (Function.uncurry G)) :
    Continuous fun t => ∫ ω, G t ω ∂(volume.toSphere) := by
  have := continuous_parametric_integral_of_continuous (μ := (volume : Measure E).toSphere)
    hG isCompact_univ
  simpa only [Measure.restrict_univ] using this

theorem hasDerivAt_sphereMeanD {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f)
    (y : E) (t : ℝ) : HasDerivAt (sphereMeanD f y) (sphereMeanDD f y t) t := by
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd : Differentiable ℝ (fderiv ℝ f) := hdf.differentiable one_ne_zero
  have hcd : Continuous (fderiv ℝ (fderiv ℝ f)) := hdf.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (hf.continuous_iteratedFDeriv (m := 2) le_rfl).bounded_above_of_compact_support
    (hcs.iteratedFDeriv 2)
  have hline : ∀ (ω : sphere (0 : E) 1) (s : ℝ),
      HasDerivAt (fun s => fderiv ℝ f (y + s • (ω : E)) (ω : E))
        (fderiv ℝ (fderiv ℝ f) (y + s • (ω : E)) (ω : E) (ω : E)) s := by
    intro ω s
    have h1 : HasDerivAt (fun s : ℝ => y + s • (ω : E)) (ω : E) s := by
      simpa using ((hasDerivAt_id s).smul_const (ω : E)).const_add y
    have h2 := (hd _).hasFDerivAt.comp_hasDerivAt s h1
    have h3 := h2.clm_apply (hasDerivAt_const s (ω : E))
    rw [ContinuousLinearMap.map_zero, add_zero] at h3
    exact h3
  have hc1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hcont : ∀ s : ℝ, Continuous fun ω : sphere (0 : E) 1 =>
      fderiv ℝ f (y + s • (ω : E)) (ω : E) := fun s => by fun_prop
  have hcont' : Continuous fun ω : sphere (0 : E) 1 =>
      fderiv ℝ (fderiv ℝ f) (y + t • (ω : E)) (ω : E) (ω : E) := by fun_prop
  have hbound : ∀ᵐ ω ∂(volume.toSphere), ∀ s ∈ (univ : Set ℝ),
      ‖fderiv ℝ (fderiv ℝ f) (y + s • ((ω : sphere (0 : E) 1) : E)) (ω : E) (ω : E)‖ ≤ C := by
    refine Filter.Eventually.of_forall fun ω s _ => ?_
    have hω : ‖(ω : E)‖ = 1 := norm_eq_of_mem_sphere ω
    have he : fderiv ℝ (fderiv ℝ f) (y + s • (ω : E)) (ω : E) (ω : E) =
        iteratedFDeriv ℝ 2 f (y + s • (ω : E)) ![(ω : E), (ω : E)] := by
      rw [iteratedFDeriv_two_apply]; rfl
    rw [he]
    calc ‖iteratedFDeriv ℝ 2 f (y + s • (ω : E)) ![(ω : E), (ω : E)]‖
        ≤ ‖iteratedFDeriv ℝ 2 f (y + s • (ω : E))‖ *
            ∏ i, ‖(![(ω : E), (ω : E)] : Fin 2 → E) i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 2 f (y + s • (ω : E))‖ := by simp [hω]
      _ ≤ C := hC _
  have hdiff : ∀ᵐ ω ∂(volume.toSphere), ∀ s ∈ (univ : Set ℝ),
      HasDerivAt (fun s => fderiv ℝ f (y + s • ((ω : sphere (0 : E) 1) : E)) (ω : E))
        (fderiv ℝ (fderiv ℝ f) (y + s • (ω : E)) (ω : E) (ω : E)) s :=
    Filter.Eventually.of_forall fun ω s _ => hline ω s
  have hmeas : ∀ᶠ s in nhds t, AEStronglyMeasurable
      (fun ω : sphere (0 : E) 1 => fderiv ℝ f (y + s • (ω : E)) (ω : E)) volume.toSphere :=
    Filter.Eventually.of_forall fun s => ((hcont s).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).aestronglyMeasurable
  have hint : Integrable
      (fun ω : sphere (0 : E) 1 => fderiv ℝ f (y + t • (ω : E)) (ω : E)) volume.toSphere :=
    (hcont t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmeas' : AEStronglyMeasurable (fun ω : sphere (0 : E) 1 =>
      fderiv ℝ (fderiv ℝ f) (y + t • (ω : E)) (ω : E) (ω : E)) volume.toSphere :=
    (hcont'.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem hmeas hint hmeas'
    hbound (integrable_const C) hdiff).2

theorem continuous_sphereMeanDD {f : E → ℝ} (hf : ContDiff ℝ 2 f) (y : E) :
    Continuous (sphereMeanDD f y) := by
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hcd : Continuous (fderiv ℝ (fderiv ℝ f)) := hdf.continuous_fderiv one_ne_zero
  exact continuous_sphere_integral (G := fun (s : ℝ) (ω : sphere (0 : E) 1) =>
    fderiv ℝ (fderiv ℝ f) (y + s • (ω : E)) (ω : E) (ω : E)) (by fun_prop)

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
theorem continuous_laplacian {f : E → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (Δ f) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have hc := hf.continuous_iteratedFDeriv (m := 2) le_rfl
  fun_prop

theorem continuous_sphereMean {g : E → ℝ} (hg : Continuous g) (y : E) :
    Continuous (sphereMean g y) :=
  continuous_sphere_integral (G := fun (s : ℝ) (ω : sphere (0 : E) 1) => g (y + s • (ω : E)))
    (by fun_prop)

/-! ### Test functions -/

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
  [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
theorem exists_gap_of_tsupport {g : ℝ → ℝ} (hcs : HasCompactSupport g)
    (hsupp : tsupport g ⊆ Ioi 0) :
    ∃ a B : ℝ, 0 < a ∧ a ≤ B ∧ (∀ r, r ≤ a → g r = 0) ∧ ∀ r, B ≤ r → g r = 0 := by
  obtain ⟨δ, hδ, hth⟩ := hcs.isCompact.exists_thickening_subset_open isOpen_Ioi hsupp
  obtain ⟨B₀, hB₀⟩ := hcs.isCompact.isBounded.subset_closedBall 0
  refine ⟨δ / 2, max B₀ (δ / 2) + 1, by positivity, by linarith [le_max_right B₀ (δ / 2)], ?_, ?_⟩
  · intro r hr
    refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
    have h1 : r - δ / 2 ∈ thickening δ (tsupport g) := by
      refine mem_thickening_iff.2 ⟨r, hmem, ?_⟩
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith
    have h2 := hth h1
    simp only [mem_Ioi] at h2
    linarith
  · intro r hr
    refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
    have h1 := mem_closedBall_zero_iff.1 (hB₀ hmem)
    rw [Real.norm_eq_abs] at h1
    linarith [le_abs_self r, le_max_left B₀ (δ / 2)]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
  [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
theorem sqrtComp_eventuallyEq_zero {g : ℝ → ℝ} {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hlo : ∀ r, r ≤ a → g r = 0) (hhi : ∀ r, B ≤ r → g r = 0) {s : ℝ}
    (hs : s < a ^ 2 ∨ B ^ 2 < s) : (fun u => g (√u)) =ᶠ[nhds s] 0 := by
  rcases hs with hs | hs
  · filter_upwards [Iio_mem_nhds hs] with u hu
    exact hlo _ ((Real.sqrt_lt' ha).2 hu).le
  · filter_upwards [Ioi_mem_nhds hs] with u hu
    exact hhi _ ((Real.lt_sqrt hB).2 hu).le

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
  [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
theorem contDiff_sqrtComp {g : ℝ → ℝ} {a : ℝ} (hg : ContDiff ℝ 2 g) (ha : 0 < a)
    (hlo : ∀ r, r ≤ a → g r = 0) : ContDiff ℝ 2 (fun u => g (√u)) := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  rcases lt_or_ge 0 s with hs | hs
  · exact hg.contDiffAt.comp s (Real.contDiffAt_sqrt hs.ne')
  · have h : (fun u => g (√u)) =ᶠ[nhds s] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds (show s < a ^ 2 by nlinarith)] with u hu
      exact hlo _ ((Real.sqrt_lt' ha).2 hu).le
    exact contDiffAt_const.congr_of_eventuallyEq h

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
  [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
theorem eventuallyEq_zero_values {φ : ℝ → ℝ} {s : ℝ} (h : φ =ᶠ[nhds s] 0) :
    φ s = 0 ∧ deriv φ s = 0 ∧ deriv (deriv φ) s = 0 := by
  refine ⟨h.eq_of_nhds, by rw [h.deriv_eq]; simp, ?_⟩
  have h2 : deriv φ =ᶠ[nhds s] deriv (0 : ℝ → ℝ) := h.deriv
  rw [h2.deriv_eq]
  simp

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
  [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
theorem setIntegral_Ioi_eq_intervalIntegral {h : ℝ → ℝ} {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d)
    (hz : ∀ r, 0 < r → (r ≤ c ∨ d < r) → h r = 0) :
    ∫ r in Ioi 0, h r = ∫ r in c..d, h r := by
  rw [intervalIntegral.integral_of_le hcd]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hc)) fun r hr => hz r hr.1 ?_
  rcases le_or_gt r c with h | h
  · exact Or.inl h
  · exact Or.inr (lt_of_not_ge fun h' => hr.2 ⟨h, h'⟩)

/-! ### The one-dimensional integration by parts -/

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
  [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- Moving the radial part of the Laplacian from the test function to the mean. -/
theorem intervalIntegral_radial_parts {m m₁ m₂ φ : ℝ → ℝ} (k : ℕ)
    (hm : ∀ r, HasDerivAt m (m₁ r) r) (hm₁ : ∀ r, HasDerivAt m₁ (m₂ r) r)
    (hm₂ : Continuous m₂) (hφ : ContDiff ℝ 2 φ) {c d : ℝ}
    (hc : φ =ᶠ[nhds (c ^ 2)] 0) (hd : φ =ᶠ[nhds (d ^ 2)] 0) :
    ∫ r in c..d, r ^ k * ((4 * r ^ 2 * deriv (deriv φ) (r ^ 2) +
        2 * ((k + 1 : ℕ) : ℝ) * deriv φ (r ^ 2)) * m r) =
      ∫ r in c..d, φ (r ^ 2) * (r ^ k * m₂ r + k * r ^ (k - 1) * m₁ r) := by
  have hφ' : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) φ from hφ)).2.2
  have h1 : ∀ x, HasDerivAt φ (deriv φ x) x := fun x =>
    ((hφ.differentiable (by norm_num)) x).hasDerivAt
  have h2 : ∀ x, HasDerivAt (deriv φ) (deriv (deriv φ) x) x := fun x =>
    ((hφ'.differentiable one_ne_zero) x).hasDerivAt
  have hc0 : Continuous (deriv φ) := hφ'.continuous
  have hc00 : Continuous (deriv (deriv φ)) := hφ'.continuous_deriv le_rfl
  have hmc : Continuous m := continuous_iff_continuousAt.2 fun r => (hm r).continuousAt
  have hm₁c : Continuous m₁ := continuous_iff_continuousAt.2 fun r => (hm₁ r).continuousAt
  have hsq : ∀ r : ℝ, HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := fun r => by
    simpa using hasDerivAt_pow 2 r
  -- χ(r) = φ(r²), χ' = 2 r φ'(r²), χ'' = 2 φ'(r²) + 4 r² φ''(r²)
  have hχ : ∀ r, HasDerivAt (fun r => φ (r ^ 2)) (deriv φ (r ^ 2) * (2 * r)) r := fun r =>
    (h1 _).comp r (hsq r)
  have hχ₁ : ∀ r, HasDerivAt (fun r => deriv φ (r ^ 2) * (2 * r))
      (deriv (deriv φ) (r ^ 2) * (2 * r) * (2 * r) + deriv φ (r ^ 2) * 2) r := fun r => by
    have := ((h2 _).comp r (hsq r)).mul ((hasDerivAt_id r).const_mul 2)
    convert this using 1
    · funext y; simp
    · simp
  have hpow : ∀ r : ℝ, HasDerivAt (fun r : ℝ => r ^ k) (k * r ^ (k - 1)) r := fun r => by
    simpa using hasDerivAt_pow k r
  set w : ℝ → ℝ := fun r => r ^ k * (m₁ r * φ (r ^ 2) - m r * (deriv φ (r ^ 2) * (2 * r)))
  set w' : ℝ → ℝ := fun r => k * r ^ (k - 1) * (m₁ r * φ (r ^ 2) -
      m r * (deriv φ (r ^ 2) * (2 * r))) + r ^ k * ((m₂ r * φ (r ^ 2) +
      m₁ r * (deriv φ (r ^ 2) * (2 * r))) - (m₁ r * (deriv φ (r ^ 2) * (2 * r)) +
      m r * (deriv (deriv φ) (r ^ 2) * (2 * r) * (2 * r) + deriv φ (r ^ 2) * 2)))
  have hw : ∀ r, HasDerivAt w (w' r) r := fun r =>
    (hpow r).mul (((hm₁ r).mul (hχ r)).sub ((hm r).mul (hχ₁ r)))
  have hw'c : Continuous w' := by
    simp only [w']
    fun_prop
  have hwz : ∀ {e : ℝ}, φ =ᶠ[nhds (e ^ 2)] 0 → w e = 0 := fun he => by
    obtain ⟨h0, h1', -⟩ := eventuallyEq_zero_values he
    simp only [w, h0, h1']
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := c) (b := d)
    (fun r _ => hw r) (hw'c.intervalIntegrable _ _)
  rw [hwz hc, hwz hd, sub_zero] at hftc
  have hpt : ∀ r, φ (r ^ 2) * (r ^ k * m₂ r + k * r ^ (k - 1) * m₁ r) -
      r ^ k * ((4 * r ^ 2 * deriv (deriv φ) (r ^ 2) +
        2 * ((k + 1 : ℕ) : ℝ) * deriv φ (r ^ 2)) * m r) = w' r := fun r => by
    simp only [w']
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp; ring
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      push_cast
      ring
  have hL : Continuous fun r : ℝ => r ^ k * ((4 * r ^ 2 * deriv (deriv φ) (r ^ 2) +
      2 * ((k + 1 : ℕ) : ℝ) * deriv φ (r ^ 2)) * m r) := by fun_prop
  have hR : Continuous fun r : ℝ => φ (r ^ 2) * (r ^ k * m₂ r + k * r ^ (k - 1) * m₁ r) := by
    have := hφ.continuous
    fun_prop
  have := intervalIntegral.integral_sub (μ := volume) (hR.intervalIntegrable c d)
    (hL.intervalIntegrable c d)
  simp_rw [hpt] at this
  rw [hftc] at this
  linarith

local notation f " ⋆ₗ " g => convolution f g (ContinuousLinearMap.lsmul ℝ ℝ) volume

theorem convolution_comm_lsmul (F ψ : E → ℝ) : (F ⋆ₗ ψ) = (ψ ⋆ₗ F) := by
  have h : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip =
      ContinuousLinearMap.lsmul ℝ ℝ := by
    ext; simp
  rw [← convolution_flip, h]

/-- Green's identity on the whole space, in convolution form: `F ⋆ Δψ = ψ ⋆ ΔF`. -/
theorem convolution_laplacian_comm {F ψ : E → ℝ} (hF : ContDiff ℝ 2 F)
    (hFc : HasCompactSupport F) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (x : E) :
    (F ⋆ₗ (Δ ψ)) x = (ψ ⋆ₗ (Δ F)) x := by
  rw [← laplacian_convolution_right hψc hF.continuous.locallyIntegrable hψ x,
    ← laplacian_convolution_right hFc hψ.continuous.locallyIntegrable hF x,
    convolution_comm_lsmul]

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
theorem norm_smul_sphere_sq (r : ℝ) (ω : sphere (0 : E) 1) : ‖r • (ω : E)‖ ^ 2 = r ^ 2 := by
  rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_eq_abs, sq_abs]

/-- Green's identity against a radial test function `φ(‖y‖²)`, in polar coordinates about `x`. -/
theorem radial_green [Nontrivial E] {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hcs : HasCompactSupport f) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hψc : HasCompactSupport fun y : E => φ (‖y‖ ^ 2)) (x : E) :
    ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * (φ (r ^ 2) * sphereMean (Δ f) x r) =
      ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) *
        ((4 * r ^ 2 * deriv (deriv φ) (r ^ 2) + 2 * Module.finrank ℝ E * deriv φ (r ^ 2)) *
          sphereMean f x r) := by
  set ψ : E → ℝ := fun y => φ (‖y‖ ^ 2) with hψdef
  have hψ : ContDiff ℝ 2 ψ := hφ.comp (contDiff_norm_sq ℝ)
  have hΔψ : ∀ z, Δ ψ z = 4 * ‖z‖ ^ 2 * deriv (deriv φ) (‖z‖ ^ 2) +
      2 * Module.finrank ℝ E * deriv φ (‖z‖ ^ 2) := laplacian_comp_norm_sq hφ
  have h := convolution_laplacian_comm hf hcs hψ hψc x
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] at h
  have hl : ∫ t, f t * Δ ψ (x - t) = ∫ y, f (x + y) * Δ ψ (-y) := by
    rw [← integral_add_left_eq_self (μ := volume) (fun t => f t * Δ ψ (x - t)) x]
    simp only [sub_add_cancel_left]
  have hr : ∫ t, ψ t * Δ f (x - t) = ∫ y, ψ y * Δ f (x + y) := by
    rw [← integral_neg_eq_self]
    simp only [hψdef, norm_neg, sub_neg_eq_add]
  have hc1 : Continuous fun y => ψ y * Δ f (x + y) :=
    hψ.continuous.mul ((continuous_laplacian hf).comp (continuous_const.add continuous_id))
  have hs1 : HasCompactSupport fun y => ψ y * Δ f (x + y) := hψc.mul_right
  have hc2 : Continuous fun y => f (x + y) * Δ ψ (-y) :=
    (hf.continuous.comp (continuous_const.add continuous_id)).mul
      ((continuous_laplacian hψ).comp continuous_neg)
  have hs2 : HasCompactSupport fun y => f (x + y) * Δ ψ (-y) :=
    (hcs.comp_homeomorph (Homeomorph.addLeft x)).mul_right
  have p1 := integral_polar (hc1.integrable_of_hasCompactSupport hs1)
  have p2 := integral_polar (hc2.integrable_of_hasCompactSupport hs2)
  rw [← hr, ← h, hl, p2] at p1
  refine (setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_).trans
    (p1.symm.trans (setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_))
  · have e1 : ∀ ω : sphere (0 : E) 1, ψ (r • (ω : E)) * Δ f (x + r • (ω : E)) =
        φ (r ^ 2) * Δ f (x + r • (ω : E)) := fun ω => by
      simp only [hψdef, norm_smul_sphere_sq]
    simp_rw [e1]
    rw [integral_const_mul, sphereMean]
  · have e2 : ∀ ω : sphere (0 : E) 1, f (x + r • (ω : E)) * Δ ψ (-(r • (ω : E))) =
        f (x + r • (ω : E)) * (4 * r ^ 2 * deriv (deriv φ) (r ^ 2) +
          2 * Module.finrank ℝ E * deriv φ (r ^ 2)) := fun ω => by
      rw [hΔψ, norm_neg, norm_smul_sphere_sq]
    simp_rw [e2]
    rw [integral_mul_const, sphereMean]
    ring

/-! ### Darboux's equation -/

/-- **Darboux's equation, multiplied out.** With `k = n - 1`,
`t^k (M Δf - M'') - k t^{k-1} M' = 0` for every `t > 0`. -/
theorem darboux_mul [Nontrivial E] {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hcs : HasCompactSupport f) (x : E) {t : ℝ} (ht : 0 < t) :
    t ^ (Module.finrank ℝ E - 1) * (sphereMean (Δ f) x t - sphereMeanDD f x t) -
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * t ^ (Module.finrank ℝ E - 1 - 1) *
        sphereMeanD f x t = 0 := by
  set k := Module.finrank ℝ E - 1 with hk
  have hn : (Module.finrank ℝ E : ℝ) = ((k + 1 : ℕ) : ℝ) := by
    have := Module.finrank_pos (R := ℝ) (M := E)
    rw [hk]; congr 1; omega
  have hm : ∀ r, HasDerivAt (sphereMean f x) (sphereMeanD f x r) r :=
    hasDerivAt_sphereMean (hf.of_le (by norm_num)) hcs x
  have hm1 : ∀ r, HasDerivAt (sphereMeanD f x) (sphereMeanDD f x r) r :=
    hasDerivAt_sphereMeanD hf hcs x
  have hm1c : Continuous (sphereMeanD f x) :=
    continuous_iff_continuousAt.2 fun r => (hm1 r).continuousAt
  have hm2c := continuous_sphereMeanDD hf x
  have hmLc := continuous_sphereMean (continuous_laplacian hf) x
  set D : ℝ → ℝ := fun r => r ^ k * (sphereMean (Δ f) x r - sphereMeanDD f x r) -
    (k : ℝ) * r ^ (k - 1) * sphereMeanD f x r with hD
  have hDc : Continuous D := by simp only [hD]; fun_prop
  have htest : ∀ g : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → HasCompactSupport g →
      tsupport g ⊆ Ioi 0 → ∫ r, g r • D r = 0 := by
    intro g hg hgc hgs
    obtain ⟨a, B, ha, haB, hlo, hhi⟩ := exists_gap_of_tsupport hgc hgs
    have hB : 0 ≤ B := by linarith
    set φ : ℝ → ℝ := fun u => g (√u) with hφdef
    have hφ : ContDiff ℝ 2 φ := contDiff_sqrtComp (hg.of_le (WithTop.coe_le_coe.2 le_top)) ha hlo
    have hz : ∀ s, s < a ^ 2 ∨ B ^ 2 < s → φ =ᶠ[nhds s] 0 := fun s hs =>
      sqrtComp_eventuallyEq_zero ha hB hlo hhi hs
    have hψc : HasCompactSupport fun y : E => φ (‖y‖ ^ 2) :=
      HasCompactSupport.intro (isCompact_closedBall 0 B) fun y hy => by
        simp only [hφdef]
        rw [Real.sqrt_sq (norm_nonneg _)]
        rw [mem_closedBall_zero_iff, not_le] at hy
        exact hhi _ hy.le
    set c := a / 2 with hcdef
    set d := B + 1 with hddef
    have hc0 : 0 < c := by positivity
    have hd0 : 0 < d := by linarith
    have hcd : c ≤ d := by linarith
    have hzero : ∀ r, 0 < r → (r ≤ c ∨ d < r) → φ =ᶠ[nhds (r ^ 2)] 0 := fun r hr hr' => by
      refine hz _ ?_
      rcases hr' with h | h
      · left
        have : r < a := by linarith
        nlinarith
      · right
        have : B < r := by linarith
        nlinarith
    have hG := radial_green hf hcs hφ hψc x
    rw [hn] at hG
    rw [setIntegral_Ioi_eq_intervalIntegral (c := c) (d := d) hc0.le hcd
        fun r hr hr' => by simp [(eventuallyEq_zero_values (hzero r hr hr')).1],
      setIntegral_Ioi_eq_intervalIntegral (c := c) (d := d) hc0.le hcd
        fun r hr hr' => by
          obtain ⟨h0, h1, h2⟩ := eventuallyEq_zero_values (hzero r hr hr')
          simp [h1, h2]] at hG
    have hparts := intervalIntegral_radial_parts (c := c) (d := d) k hm hm1 hm2c hφ
      (hz _ (Or.inl (by nlinarith))) (hz _ (Or.inr (by nlinarith)))
    rw [← hk] at hG
    have hφc := hφ.continuous
    have hint0 : ∫ r in c..d, φ (r ^ 2) * D r = 0 := by
      have e : ∀ r, φ (r ^ 2) * D r = r ^ k * (φ (r ^ 2) * sphereMean (Δ f) x r) -
          φ (r ^ 2) * (r ^ k * sphereMeanDD f x r + k * r ^ (k - 1) * sphereMeanD f x r) := by
        intro r; simp only [hD]; ring
      simp_rw [e]
      rw [intervalIntegral.integral_sub (μ := volume)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), hG, hparts, sub_self]
    have hgeq : ∀ r, 0 < r → g r = φ (r ^ 2) := fun r hr => by
      simp [hφdef, Real.sqrt_sq hr.le]
    calc ∫ r, g r • D r = ∫ r in Ioi 0, g r * D r := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => ?_]
          · simp only [smul_eq_mul]
          · rw [hlo r (by simp only [mem_Ioi, not_lt] at hr; linarith), zero_mul]
      _ = ∫ r in c..d, g r * D r := setIntegral_Ioi_eq_intervalIntegral hc0.le hcd
          fun r _ hr' => by
            rcases hr' with h | h
            · rw [hlo r (by linarith), zero_mul]
            · rw [hhi r (by linarith), zero_mul]
      _ = ∫ r in c..d, φ (r ^ 2) * D r := intervalIntegral.integral_congr fun r hr => by
          rw [uIcc_of_le hcd] at hr
          rw [hgeq r (lt_of_lt_of_le hc0 hr.1)]
      _ = 0 := hint0
  have hae := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hDc.locallyIntegrable.locallyIntegrableOn _) htest
  by_contra hne
  have hV : IsOpen (Ioi (0 : ℝ) ∩ {r | D r ≠ 0}) :=
    isOpen_Ioi.inter (isOpen_ne_fun hDc continuous_const)
  have hVne : (Ioi (0 : ℝ) ∩ {r | D r ≠ 0}).Nonempty := ⟨t, ht, hne⟩
  have h0 : volume (Ioi (0 : ℝ) ∩ {r | D r ≠ 0}) = 0 := by
    refine measure_mono_null (fun r hr => ?_) (ae_iff.1 hae)
    exact fun h => hr.2 (h hr.1)
  exact hV.measure_ne_zero volume hVne h0

/-- **Darboux's equation** in `ℝⁿ`: `M Δf = M'' + (n - 1)/t · M'` for `t > 0`, where `M` is the
spherical mean of `f` about `x` as a function of the radius. -/
theorem darboux [Nontrivial E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f)
    (x : E) {t : ℝ} (ht : 0 < t) :
    sphereMean (Δ f) x t = sphereMeanDD f x t +
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / t * sphereMeanD f x t := by
  have h := darboux_mul hf hcs x ht
  set k := Module.finrank ℝ E - 1
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rw [hk] at h ⊢
    simp at h ⊢
    linarith
  · obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [hj] at h ⊢
    simp only [Nat.add_sub_cancel, pow_succ] at h
    have htj : 0 < t ^ j := pow_pos ht j
    field_simp
    nlinarith [h]

theorem deriv_sphereMean {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hcs : HasCompactSupport f) (x : E) :
    deriv (sphereMean f x) = sphereMeanD f x :=
  funext fun t => (hasDerivAt_sphereMean hf hcs x t).deriv

theorem deriv_deriv_sphereMean {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f)
    (x : E) (t : ℝ) : deriv (deriv (sphereMean f x)) t = sphereMeanDD f x t := by
  rw [deriv_sphereMean (hf.of_le (by norm_num)) hcs x]
  exact (hasDerivAt_sphereMeanD hf hcs x t).deriv

/-- **Darboux's equation**, stated with derivatives in the radius. -/
theorem darboux_deriv [Nontrivial E] {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hcs : HasCompactSupport f) (x : E) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (sphereMean f x)) t +
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / t * deriv (sphereMean f x) t =
      sphereMean (Δ f) x t := by
  rw [deriv_deriv_sphereMean hf hcs x, deriv_sphereMean (hf.of_le (by norm_num)) hcs x,
    darboux hf hcs x ht]

/-- In `ℝ³`, `u(t) = t · M f(x, t)` satisfies `u'' = t · M (Δ f)(x, t)` for `t > 0`: the time half
of the wave equation `u_tt = Δ u` for Kirchhoff's solution. -/
theorem deriv_deriv_mul_sphereMean_three (hE : Module.finrank ℝ E = 3) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f) (x : E) {t : ℝ} (ht : 0 < t) :
    deriv (deriv fun s => s * sphereMean f x s) t = t * sphereMean (Δ f) x t := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hm : ∀ s, HasDerivAt (sphereMean f x) (sphereMeanD f x s) s :=
    hasDerivAt_sphereMean (hf.of_le (by norm_num)) hcs x
  have hm1 := hasDerivAt_sphereMeanD hf hcs x
  have hd : deriv (fun s => s * sphereMean f x s) =
      fun s => sphereMean f x s + s * sphereMeanD f x s := by
    funext s
    have := (hasDerivAt_id s).mul (hm s)
    simp only [id, one_mul] at this
    exact this.deriv
  rw [hd]
  have h2 : deriv (fun s => sphereMean f x s + s * sphereMeanD f x s) t =
      sphereMeanD f x t + (1 * sphereMeanD f x t + t * sphereMeanDD f x t) :=
    ((hm t).add ((hasDerivAt_id t).mul (hm1 t))).deriv
  rw [h2, darboux hf hcs x ht, hE]
  field_simp
  ring

/-- In `ℝ³`, the Kirchhoff pressure `p[f] = ∂ₜ (t · M f)` satisfies `∂ₜ² p[f] = p[Δ f]` for
`t > 0` (the time half of the wave equation for the photoacoustic pressure; `f` of class `C³`). -/
theorem deriv_deriv_kirchhoffPressure_three (hE : Module.finrank ℝ E = 3) {f : E → ℝ}
    (hf : ContDiff ℝ 3 f) (hcs : HasCompactSupport f) (x : E) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (kirchhoffPressure f x)) t = kirchhoffPressure (Δ f) x t := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hp : kirchhoffPressure f x = deriv fun s => s * sphereMean f x s := rfl
  have hev : (deriv fun s => deriv (fun s => s * sphereMean f x s) s) =ᶠ[nhds t]
      fun s => s * sphereMean (Δ f) x s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact deriv_deriv_mul_sphereMean_three hE hf2 hcs x hs
  rw [hp, hev.deriv_eq]
  rfl

/-! ### The Laplacian commutes with spherical means -/

theorem hasFDerivAt_sphere_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {G : E → F} (hG : ContDiff ℝ 1 G) (hcs : HasCompactSupport G) (t : ℝ)
    (z : E) :
    HasFDerivAt (fun z => ∫ ω : sphere (0 : E) 1, G (z + t • (ω : E)) ∂(volume.toSphere))
      (∫ ω : sphere (0 : E) 1, fderiv ℝ G (z + t • (ω : E)) ∂(volume.toSphere)) z := by
  have hd := hG.differentiable one_ne_zero
  have hc := hG.continuous
  have hcd : Continuous (fderiv ℝ G) := hG.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := hcd.bounded_above_of_compact_support (hcs.fderiv ℝ)
  have hmeas : ∀ᶠ z' in nhds z, AEStronglyMeasurable
      (fun ω : sphere (0 : E) 1 => G (z' + t • (ω : E))) volume.toSphere :=
    Filter.Eventually.of_forall fun z' =>
      (by fun_prop : Continuous fun ω : sphere (0 : E) 1 =>
        G (z' + t • (ω : E))).aestronglyMeasurable
  have hint : Integrable (fun ω : sphere (0 : E) 1 => G (z + t • (ω : E))) volume.toSphere :=
    (by fun_prop : Continuous fun ω : sphere (0 : E) 1 =>
      G (z + t • (ω : E))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmeas' : AEStronglyMeasurable
      (fun ω : sphere (0 : E) 1 => fderiv ℝ G (z + t • (ω : E))) volume.toSphere :=
    (by fun_prop : Continuous fun ω : sphere (0 : E) 1 =>
      fderiv ℝ G (z + t • (ω : E))).aestronglyMeasurable
  have hbound : ∀ᵐ ω ∂(volume.toSphere), ∀ z' ∈ (univ : Set E),
      ‖fderiv ℝ G (z' + t • ((ω : sphere (0 : E) 1) : E))‖ ≤ C :=
    Filter.Eventually.of_forall fun ω z' _ => hC _
  have hdiff : ∀ᵐ ω ∂(volume.toSphere), ∀ z' ∈ (univ : Set E),
      HasFDerivAt (fun z => G (z + t • ((ω : sphere (0 : E) 1) : E)))
        (fderiv ℝ G (z' + t • (ω : E))) z' :=
    Filter.Eventually.of_forall fun ω z' _ => by
      have := (hd (z' + t • (ω : E))).hasFDerivAt.comp z'
        ((hasFDerivAt_id z').add_const (t • (ω : E)))
      simp only [ContinuousLinearMap.comp_id] at this
      exact this
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem hmeas hint hmeas' hbound
    (integrable_const C) hdiff

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
theorem fderiv_apply_self {f : E → ℝ} (hdf : Differentiable ℝ (fderiv ℝ f)) (e y : E) :
    fderiv ℝ (fun z => fderiv ℝ f z e) y e = fderiv ℝ (fderiv ℝ f) y e e := by
  have h := (hdf y).hasFDerivAt.clm_apply (hasFDerivAt_const e y)
  rw [h.fderiv]
  simp

/-- **The Laplacian commutes with spherical means**: `Δₓ M f(x, t) = M (Δ f)(x, t)`. -/
theorem laplacian_sphereMean {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f)
    (t : ℝ) (x : E) : Δ (fun z => sphereMean f z t) x = sphereMean (Δ f) x t := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ f) := hdf.differentiable one_ne_zero
  have hcd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hcdd : Continuous (fderiv ℝ (fderiv ℝ f)) := hdf.continuous_fderiv one_ne_zero
  set F : E → ℝ := fun z => sphereMean f z t with hF
  have h1 : fderiv ℝ F =
      fun z => ∫ ω : sphere (0 : E) 1, fderiv ℝ f (z + t • (ω : E)) ∂(volume.toSphere) :=
    funext fun z => (hasFDerivAt_sphere_integral hf1 hcs t z).fderiv
  have hdF : DifferentiableAt ℝ (fderiv ℝ F) x := by
    rw [h1]
    exact (hasFDerivAt_sphere_integral hdf (hcs.fderiv ℝ) t x).differentiableAt
  have hterm : ∀ e : E, fderiv ℝ (fderiv ℝ F) x e e =
      ∫ ω : sphere (0 : E) 1, fderiv ℝ (fderiv ℝ f) (x + t • (ω : E)) e e ∂(volume.toSphere) := by
    intro e
    set g : E → ℝ := fun y => fderiv ℝ f y e with hg
    have hgc : ContDiff ℝ 1 g := hdf.clm_apply contDiff_const
    have hgs : HasCompactSupport g :=
      (hcs.fderiv ℝ).comp_left (g := fun T : E →L[ℝ] ℝ => T e) (by simp)
    have hge : (fun z => fderiv ℝ F z e) =
        fun z => ∫ ω : sphere (0 : E) 1, g (z + t • (ω : E)) ∂(volume.toSphere) := by
      funext z
      rw [h1]
      exact ContinuousLinearMap.integral_apply
        ((by fun_prop : Continuous fun ω : sphere (0 : E) 1 =>
          fderiv ℝ f (z + t • (ω : E))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) e
    have hA := hdF.hasFDerivAt.clm_apply (hasFDerivAt_const e x)
    have hB : fderiv ℝ (fderiv ℝ F) x e e = fderiv ℝ (fun z => fderiv ℝ F z e) x e := by
      rw [hA.fderiv]; simp
    rw [hB, hge, (hasFDerivAt_sphere_integral hgc hgs t x).fderiv,
      ContinuousLinearMap.integral_apply]
    · simp only [hg, fderiv_apply_self hd2]
    · exact (by fun_prop : Continuous fun ω : sphere (0 : E) 1 =>
        fderiv ℝ g (x + t • (ω : E))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Finset.sum_congr rfl fun i _ => hterm _, sphereMean, integral_finsetSum]
  intro i _
  exact (by fun_prop : Continuous fun ω : sphere (0 : E) 1 =>
    fderiv ℝ (fderiv ℝ f) (x + t • (ω : E)) (stdOrthonormalBasis ℝ E i)
      (stdOrthonormalBasis ℝ E i)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem laplacian_const_mul_sphereMean {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hcs : HasCompactSupport f) (c t : ℝ) (x : E) :
    Δ (fun z => c * sphereMean f z t) x = c * Δ (fun z => sphereMean f z t) x := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  set F : E → ℝ := fun z => sphereMean f z t
  have hF : ∀ z, DifferentiableAt ℝ F z := fun z =>
    (hasFDerivAt_sphere_integral hf1 hcs t z).differentiableAt
  have h1 : fderiv ℝ F =
      fun z => ∫ ω : sphere (0 : E) 1, fderiv ℝ f (z + t • (ω : E)) ∂(volume.toSphere) :=
    funext fun z => (hasFDerivAt_sphere_integral hf1 hcs t z).fderiv
  have hdF : DifferentiableAt ℝ (fderiv ℝ F) x := by
    rw [h1]
    exact (hasFDerivAt_sphere_integral hdf (hcs.fderiv ℝ) t x).differentiableAt
  have h2 : fderiv ℝ (fun z => c * F z) = c • fderiv ℝ F :=
    funext fun z => by
      rw [show (fun z => c * F z) = fun z => c • F z from rfl, fderiv_fun_const_smul (hF z)]
      rfl
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h2, fderiv_const_smul hdF c, Finset.mul_sum]
  rfl

/-- **Kirchhoff's solution of the wave equation in `ℝ³`.** For `f` of class `C²` with compact
support, `u(z, s) = s · M f(z, s)` satisfies `∂ₛ² u = Δ_z u` at every `(x, t)` with `t > 0`. -/
theorem kirchhoff_wave_three (hE : Module.finrank ℝ E = 3) {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hcs : HasCompactSupport f) (x : E) {t : ℝ} (ht : 0 < t) :
    deriv (deriv fun s => s * sphereMean f x s) t =
      Δ (fun z => t * sphereMean f z t) x := by
  rw [deriv_deriv_mul_sphereMean_three hE hf hcs x ht, laplacian_const_mul_sphereMean hf hcs,
    laplacian_sphereMean hf hcs]

omit [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
theorem sphereMean_zero (f : E → ℝ) (x : E) :
    sphereMean f x 0 = (volume : Measure E).toSphere.real univ * f x := by
  simp [sphereMean, integral_const, smul_eq_mul]

/-- Initial data of Kirchhoff's solution: `∂ₛ (s · M f(x, s))` at `s = 0` is `|S| · f(x)`, so the
Kirchhoff pressure starts from the initial pressure `f` (up to the sphere's total mass). -/
theorem kirchhoffPressure_zero {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hcs : HasCompactSupport f)
    (x : E) : kirchhoffPressure f x 0 = (volume : Measure E).toSphere.real univ * f x := by
  have h : deriv (fun s => s * sphereMean f x s) 0 =
      1 * sphereMean f x 0 + 0 * sphereMeanD f x 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_sphereMean hf hcs x 0)).deriv
  rw [kirchhoffPressure, h, sphereMean_zero]
  ring

end MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND
