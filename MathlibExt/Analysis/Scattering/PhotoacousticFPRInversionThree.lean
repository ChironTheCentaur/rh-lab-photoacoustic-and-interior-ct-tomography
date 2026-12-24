/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND

/-!
# Exact photoacoustic inversion on a sphere in `ℝ³` (Finch–Patch–Rakesh)

Let `B = B(0, R) ⊂ ℝ³`, let `f ∈ C²` be supported in `B`, let
`M f(y, r) = ∫_{S²} f(y + r ω) dω` be its unnormalised spherical mean (`sphereMean` of
`PhotoacousticKirchhoffPressureND`) and `g(y, r) = r² M f(y, r)`. This file proves the exact
inversion formula of Finch, Patch and Rakesh for spherical means centred on `∂B`:

  `f(x) = -1/(8π²R) Δₓ ∫_{∂B} g(y, |y - x|) / |y - x| dA(y)`   for every `x ∈ B`,

with `dA = R² dη` the surface measure of `∂B` written on the unit sphere. It also closes the
wave-equation gap left by `PhotoacousticDarbouxND`: the Kirchhoff pressure `p[f] = ∂ₜ(t M f)`
satisfies `Δₓ p[f] = p[Δ f]`, hence the full wave equation `∂ₜ² p = Δₓ p` for `t > 0`, and
`∂ₜ p(x, 0) = 0`.

## Main results

* `map_inner_sphere`, `archimedes_cont`, `sphere_cap`: Archimedes' hat-box theorem on `S²`: the
  height `⟨u, ω⟩` of a uniform point is uniform on `[-1, 1]` with total mass `4π`.
* `laplacian_newton`: `Δ ∫ f(z)/|x - z| dz = -4π f(x)` for `f ∈ C²_c(ℝ³)`.
* `detector_identity`: the kernel identity
  `∫_{S²} |x - Rη| M f(Rη, |x - Rη|) dη = (2π/R) ∫ f(z)/|x - z| dz` for `x ∈ B`.
* `fpr_inversion`: the inversion formula above.
* `laplacian_kirchhoffPressure`, `kirchhoffPressure_wave`: `Δₓ p[f] = p[Δ f]` and
  `∂ₜ² p[f] = Δₓ p[f]` for `t > 0` (`f ∈ C⁴_c`).
* `deriv_kirchhoffPressure_zero`: `∂ₜ p[f](x, 0) = 0` (`f ∈ C²_c`).

## Route (no coarea formula, no surface measure on circles)

1. Archimedes. For continuous `φ`, the ball integral `∫_{B(0,ρ)} φ(⟨u, v⟩) dv` is computed twice:
   by slicing `ℝ³ = ℝ × ℝ²` along `u` (rotated to the first axis by an orthonormal basis), giving
   `π ∫_{-ρ}^{ρ} φ(t)(ρ² - t²) dt`, and in polar coordinates, giving `∫₀^ρ r² m(r) dr` with
   `m(r) = ∫_{S²} φ(r⟨u, ω⟩) dω`. Differentiating in `ρ` at `ρ = 1` gives
   `∫_{S²} φ(⟨u, ω⟩) dω = 2π ∫₋₁¹ φ`, and bounded continuous test functions give the measure form.
2. Newtonian potential. `Δ (|·|⁻¹ ⋆ f) = |·|⁻¹ ⋆ Δf`, which in polar coordinates is
   `∫₀^∞ r M[Δf](x, r) dr`; Darboux's equation makes the integrand `(r M)''`, so the integral is
   `-M f(x, 0) = -4π f(x)`.
3. Kernel identity. For `λ` near `0` put
   `J(λ) = ∫_{S²} V(Rη, √(|x - Rη|² + λ)) dη` with `V(y, r) = ∫_{B(y,r)} f`. On the detector
   side `∂_r V(y, r) = r² M f(y, r)` gives `J'(0) = ½ ∫ |x - Rη| M f(Rη, |x - Rη|) dη`. On the
   source side Fubini gives `J(λ) = ∫ f(z) σ{η : |z - Rη|² < |x - Rη|² + λ} dz`; the condition is
   linear in `η` (the bisector-plane cut), so by Archimedes the cap has area
   `2π · capLen((|z|² - |x|² - λ)/(2R|z - x|))`, which is Lipschitz in `λ` with constant
   `π/(R|z - x|)` (integrable in `ℝ³`) and affine near `λ = 0` for `z, x ∈ B`. Differentiating under
   the integral (dominated, Lipschitz form) gives `J'(0) = (π/R) ∫ f(z)/|x - z| dz`.
4. Assembly. On `B` the back-projection equals `2πR · N f`, so its Laplacian is `-8π²R f`.
5. Pressure. In `ℝ³`, `t² M_t f(z, t) = ∫_{B(z,t)} Δf` (Darboux and the fundamental theorem), so
   `p[f] = M f + t⁻¹ (𝟙_{B(0,t)} ⋆ Δf)`; the Laplacian falls on `Δf` in the convolution and
   commutes with `M` (`laplacian_sphereMean`). `∂ₜ p(x, 0) = 2 M_t f(x, 0) = 0` because
   `∫_{S²} ⟨v, ω⟩ dω = 0` (Archimedes with `φ(s) = s`).

## Normalisation

The constant `-1/(8π²R)` with the unnormalised mean and `g = r² M f` was checked numerically
before the proof (mpmath, radial source, ratio 1 to 12 digits; the variants `g = r M`, `g = M` and
the normalised mean fail). It agrees with Rubin's restatement of FPR Theorem 3
(arXiv:0711.1897, eq. (3.3), `c₃ = -1/(2π)` for the normalised mean on the unit sphere). The
statement below is the certificate; the numerics only chose what to state.

## References

* D. Finch, S. K. Patch, Rakesh, *Determining a function from its mean values over a family of
  spheres*, SIAM J. Math. Anal. 35 (2004), 1213–1240, Theorem 3.
* B. Rubin, *Inversion formulae for the spherical mean in odd dimensions and the
  Euler-Poisson-Darboux equation*, Contemp. Math. 464 (2008), arXiv:0711.1897.
* P. Kuchment, L. Kunyansky, *Mathematics of photoacoustic and thermoacoustic tomography*,
  arXiv:0912.2022, eqs. (26)-(28).
* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS (2010), §2.2 (Newtonian potential).

The proof was written for this file. `sliceEquiv`, `measurePreserving_sliceEquiv` and
`norm_sq_eq_slice` are adapted from the Track I1 module `SphericalMeanThermoacousticTomographyND`
(atlas-lean PR #602, itself from #590). No code was copied from other formalizations.

## Scope

Proved: the FPR formula in `ℝ³` for `f ∈ C²` supported in the open ball, with spherical means
centred on the whole sphere `∂B`; the full wave equation for the Kirchhoff pressure for `t > 0`
(`f ∈ C⁴_c`; `C³` should suffice but this route puts two Laplacians on `f`), and both initial
values `p(x, 0) = 4π f(x)` (`PhotoacousticDarbouxND.kirchhoffPressure_zero` with `|S²| = 4π`,
`sphere_mass`) and `∂ₜ p(x, 0) = 0`.
Not proved here: uniqueness for the wave equation (so not that every solution of the PAT Cauchy
problem is Kirchhoff's), the pressure-data FPR formulas, FPR's other odd dimensions and the even
dimensional formulas, `L²` sources, and stability.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Metric Set Real
open MathlibExt.Analysis.Scattering.PhotoacousticKirchhoffPressureND
open MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND
open MathlibExt.Analysis.Scattering.PhotoacousticSphereUniquenessND
open scoped Laplacian

namespace MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree

/-- `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- `ℝ²`. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

theorem finrank_R3 : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin

theorem sphere_mass : (volume : Measure R3).toSphere.real univ = 4 * π := by
  rw [Measure.toSphere_real_apply_univ, finrank_R3]
  simp only [Measure.real, EuclideanSpace.volume_ball_fin_three, Nat.cast_ofNat, ENNReal.ofReal_one,
    one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

def sliceEquiv : R3 ≃ᵐ ℝ × R2 :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))

theorem measurePreserving_sliceEquiv : MeasurePreserving sliceEquiv volume volume := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin 2))
  exact (h3.comp h2).comp h1

theorem sliceEquiv_fst (x : R3) : (sliceEquiv x).1 = x 0 := rfl

theorem norm_sq_eq_slice (x : R3) : ‖x‖ ^ 2 = (sliceEquiv x).1 ^ 2 + ‖(sliceEquiv x).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, sliceEquiv_fst]
  simp [sliceEquiv, Fin.sum_univ_succ]
  rfl

theorem slice_symm (p : ℝ × R2) :
    (sliceEquiv.symm p) 0 = p.1 ∧ ‖sliceEquiv.symm p‖ ^ 2 = p.1 ^ 2 + ‖p.2‖ ^ 2 := by
  have h := norm_sq_eq_slice (sliceEquiv.symm p)
  have h2 := sliceEquiv_fst (sliceEquiv.symm p)
  simp only [MeasurableEquiv.apply_symm_apply] at h h2
  exact ⟨h2.symm, h⟩

/-- Slab formula in the first coordinate. -/
theorem integral_ball_coord {φ : ℝ → ℝ} (hφ : Continuous φ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ v : R3, (ball (0 : R3) ρ).indicator (fun v => φ (v 0)) v =
      ∫ t in Ioo (-ρ) ρ, φ t * (π * (ρ ^ 2 - t ^ 2)) := by
  set S : Set (ℝ × R2) := {p | p.1 ^ 2 + ‖p.2‖ ^ 2 < ρ ^ 2} with hS
  have hball : ∀ p : ℝ × R2, sliceEquiv.symm p ∈ ball (0 : R3) ρ ↔ p ∈ S := by
    intro p
    rw [mem_ball_zero_iff, hS, mem_ofPred_eq, ← (slice_symm p).2]
    exact (sq_lt_sq₀ (norm_nonneg _) hρ.le).symm
  have hcomp : ∫ v : R3, (ball (0 : R3) ρ).indicator (fun v => φ (v 0)) v =
      ∫ p : ℝ × R2, S.indicator (fun p => φ p.1) p := by
    rw [← (measurePreserving_sliceEquiv.symm sliceEquiv).integral_comp'
      ((ball (0 : R3) ρ).indicator (fun v => φ (v 0)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only
    by_cases hp : p ∈ S
    · rw [indicator_of_mem ((hball p).2 hp), indicator_of_mem hp, (slice_symm p).1]
    · rw [indicator_of_notMem (fun h => hp ((hball p).1 h)), indicator_of_notMem hp]
  have hSopen : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  have hSsub : S ⊆ Icc (-ρ) ρ ×ˢ closedBall (0 : R2) ρ := by
    intro p hp
    simp only [hS, mem_ofPred_eq] at hp
    have h1 : p.1 ^ 2 < ρ ^ 2 := by nlinarith [sq_nonneg ‖p.2‖]
    have h2 : ‖p.2‖ ^ 2 < ρ ^ 2 := by nlinarith [sq_nonneg p.1]
    refine ⟨?_, ?_⟩
    · have := abs_lt_of_sq_lt_sq h1 hρ.le
      exact ⟨by linarith [abs_lt.1 this], by linarith [abs_lt.1 this]⟩
    · rw [mem_closedBall_zero_iff]
      exact (abs_lt_of_sq_lt_sq h2 hρ.le).le.trans_eq' (abs_norm _)
  have hint : Integrable (S.indicator fun p : ℝ × R2 => φ p.1) := by
    rw [integrable_indicator_iff hSopen.measurableSet]
    exact ((hφ.comp continuous_fst).continuousOn.integrableOn_compact
      ((isCompact_Icc).prod (isCompact_closedBall _ _))).mono_set hSsub
  rw [hcomp, Measure.volume_eq_prod, integral_prod _ hint]
  rw [← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have hfib : (fun w : R2 => S.indicator (fun p : ℝ × R2 => φ p.1) (t, w)) =
      {w : R2 | t ^ 2 + ‖w‖ ^ 2 < ρ ^ 2}.indicator (fun _ => φ t) := by
    funext w
    by_cases hw : t ^ 2 + ‖w‖ ^ 2 < ρ ^ 2
    · rw [indicator_of_mem (show (t, w) ∈ S from hw), indicator_of_mem (show w ∈ _ from hw)]
    · rw [indicator_of_notMem (show (t, w) ∉ S from hw), indicator_of_notMem (show w ∉ _ from hw)]
  simp only
  rw [hfib, integral_indicator_const _ (isOpen_lt (by fun_prop) continuous_const).measurableSet]
  by_cases ht : t ∈ Ioo (-ρ) ρ
  · rw [indicator_of_mem ht]
    have ht2 : t ^ 2 < ρ ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ (abs_lt.2 ht) (abs_nonneg _) two_ne_zero
    have hset : {w : R2 | t ^ 2 + ‖w‖ ^ 2 < ρ ^ 2} = ball (0 : R2) (Real.sqrt (ρ ^ 2 - t ^ 2)) := by
      ext w
      rw [mem_ofPred_eq, mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg _)]
      constructor <;> intro h <;> linarith
    rw [hset, Measure.real, EuclideanSpace.volume_ball_fin_two,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      ENNReal.toReal_ofReal pi_pos.le, Real.sq_sqrt (by linarith), smul_eq_mul]
    ring
  · rw [indicator_of_notMem ht]
    have hset : {w : R2 | t ^ 2 + ‖w‖ ^ 2 < ρ ^ 2} = ∅ := by
      ext w
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      have : ρ ^ 2 ≤ t ^ 2 := by
        by_contra h
        push Not at h
        exact ht (abs_lt.1 (abs_lt_of_sq_lt_sq h hρ.le))
      nlinarith [sq_nonneg ‖w‖]
    simp [hset]

/-- An orthonormal basis of `ℝ³` whose first vector is a given unit vector. -/
theorem exists_basis_first (u : R3) (hu : ‖u‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ R3, b 0 = u := by
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict fun _ : Fin 3 => u) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [mem_singleton_iff] at hi hj
    subst hi hj
    simp [Set.domRestrict, hu]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 0 rfl⟩

/-- Slab formula along any unit vector. -/
theorem integral_ball_inner {φ : ℝ → ℝ} (hφ : Continuous φ) {ρ : ℝ} (hρ : 0 < ρ) (u : R3)
    (hu : ‖u‖ = 1) :
    ∫ v : R3, (ball (0 : R3) ρ).indicator (fun v => φ (inner ℝ u v)) v =
      ∫ t in Ioo (-ρ) ρ, φ t * (π * (ρ ^ 2 - t ^ 2)) := by
  obtain ⟨b, hb⟩ := exists_basis_first u hu
  set L := b.repr
  have hmp := L.measurePreserving
  rw [← integral_ball_coord hφ hρ]
  symm
  rw [← hmp.integral_comp L.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  have hn : ‖L v‖ = ‖v‖ := L.norm_map v
  have h0 : (L v) 0 = inner ℝ u v := by
    simp only [L, OrthonormalBasis.repr_apply_apply, hb]
  by_cases hv : v ∈ ball (0 : R3) ρ
  · have hv' : L v ∈ ball (0 : R3) ρ := by rw [mem_ball_zero_iff, hn]; exact mem_ball_zero_iff.1 hv
    simp only
    rw [indicator_of_mem hv', indicator_of_mem hv, h0]
  · have hv' : L v ∉ ball (0 : R3) ρ := by
      rw [mem_ball_zero_iff, hn]; exact fun h => hv (mem_ball_zero_iff.2 h)
    simp only
    rw [indicator_of_notMem hv', indicator_of_notMem hv]

/-- Polar coordinates on a ball. -/
theorem integral_ball_polar {g : R3 → ℝ} (hg : Continuous g) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ v : R3, (ball (0 : R3) ρ).indicator g v =
      ∫ r in (0 : ℝ)..ρ, r ^ 2 * ∫ ω : sphere (0 : R3) 1, g (r • (ω : R3))
        ∂((volume : Measure R3).toSphere) := by
  have hint : Integrable ((ball (0 : R3) ρ).indicator g) := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact (hg.continuousOn.integrableOn_compact (isCompact_closedBall (0 : R3) ρ)).mono_set
      ball_subset_closedBall
  rw [integral_polar hint, finrank_R3, intervalIntegral.integral_of_le hρ.le,
    integral_Ioc_eq_integral_Ioo, ← Ioi_inter_Iio, ← setIntegral_indicator measurableSet_Iio]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 < r := hr
  have hnorm : ∀ ω : sphere (0 : R3) 1, ‖r • (ω : R3)‖ = r := fun ω => by
    rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr0.le]
  by_cases hrρ : r < ρ
  · rw [indicator_of_mem (show r ∈ Iio ρ from hrρ)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only
    rw [indicator_of_mem (by rw [mem_ball_zero_iff, hnorm]; exact hrρ)]
  · rw [indicator_of_notMem (show r ∉ Iio ρ from hrρ)]
    have : ∀ ω : sphere (0 : R3) 1, (ball (0 : R3) ρ).indicator g (r • (ω : R3)) = 0 :=
      fun ω => indicator_of_notMem (by rw [mem_ball_zero_iff, hnorm]; exact hrρ) _
    simp [this]

theorem hasDerivAt_integral_symm {h : ℝ → ℝ} (hh : Continuous h) (ρ : ℝ) :
    HasDerivAt (fun ρ => ∫ t in (-ρ)..ρ, h t) (h ρ + h (-ρ)) ρ := by
  have hP : ∀ x, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, h t) (h x) x := fun x =>
    (hh.integral_hasStrictDerivAt 0 x).hasDerivAt
  have heq : (fun ρ => ∫ t in (-ρ)..ρ, h t) =
      fun ρ => (∫ t in (0 : ℝ)..ρ, h t) - ∫ t in (0 : ℝ)..(-ρ), h t := by
    funext ρ
    rw [intervalIntegral.integral_interval_sub_left (hh.intervalIntegrable _ _)
      (hh.intervalIntegrable _ _)]
  rw [heq]
  have h2 := (hP (-ρ)).comp ρ (hasDerivAt_neg ρ)
  have h3 := (hP ρ).sub h2
  simp only [Function.comp_def] at h3
  convert h3 using 1
  ring

theorem integral_Ioo_slab {φ : ℝ → ℝ} (hφ : Continuous φ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ t in Ioo (-ρ) ρ, φ t * (π * (ρ ^ 2 - t ^ 2)) =
      π * (ρ ^ 2 * (∫ t in (-ρ)..ρ, φ t) - ∫ t in (-ρ)..ρ, t ^ 2 * φ t) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  have h1 : ∀ t, φ t * (π * (ρ ^ 2 - t ^ 2)) = π * ρ ^ 2 * φ t - π * (t ^ 2 * φ t) := fun t => by
    ring
  simp_rw [h1]
  rw [intervalIntegral.integral_sub ((hφ.intervalIntegrable _ _).const_mul _)
    (((by fun_prop : Continuous fun t => t ^ 2 * φ t).intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- **Archimedes' hat-box theorem** for continuous profiles: `∫_{S²} φ(⟨u, ω⟩) dω = 2π ∫₋₁¹ φ`. -/
theorem archimedes_cont {φ : ℝ → ℝ} (hφ : Continuous φ) (u : R3) (hu : ‖u‖ = 1) :
    ∫ ω : sphere (0 : R3) 1, φ (inner ℝ u (ω : R3)) ∂((volume : Measure R3).toSphere) =
      2 * π * ∫ t in (-1 : ℝ)..1, φ t := by
  set m : ℝ → ℝ := fun r => ∫ ω : sphere (0 : R3) 1, φ (inner ℝ u (r • (ω : R3)))
    ∂((volume : Measure R3).toSphere) with hm_def
  have hm : Continuous m := continuous_sphere_integral (by fun_prop)
  set B : ℝ → ℝ := fun ρ =>
    π * (ρ ^ 2 * (∫ t in (-ρ)..ρ, φ t) - ∫ t in (-ρ)..ρ, t ^ 2 * φ t) with hB_def
  have hAB : (fun ρ => ∫ r in (0 : ℝ)..ρ, r ^ 2 * m r) =ᶠ[nhds 1] B := by
    filter_upwards [Ioi_mem_nhds one_pos] with ρ hρ
    have h1 := integral_ball_polar (g := fun v => φ (inner ℝ u v)) (by fun_prop) hρ
    rw [integral_ball_inner hφ hρ u hu, integral_Ioo_slab hφ hρ] at h1
    exact h1.symm
  have hA : HasDerivAt (fun ρ => ∫ r in (0 : ℝ)..ρ, r ^ 2 * m r) (1 ^ 2 * m 1) 1 :=
    ((by fun_prop : Continuous fun r => r ^ 2 * m r).integral_hasStrictDerivAt 0 1).hasDerivAt
  have hB : HasDerivAt B (π * ((2 * 1 * (∫ t in (-1 : ℝ)..1, φ t) + 1 ^ 2 * (φ 1 + φ (-1))) -
      (1 ^ 2 * φ 1 + (-1) ^ 2 * φ (-1)))) 1 := by
    have h1 := hasDerivAt_integral_symm hφ 1
    have h2 := hasDerivAt_integral_symm (by fun_prop : Continuous fun t => t ^ 2 * φ t) 1
    have h3 : HasDerivAt (fun ρ : ℝ => ρ ^ 2) (2 * 1) 1 := by
      simpa using hasDerivAt_pow 2 (1 : ℝ)
    exact ((h3.mul h1).sub h2).const_mul π
  have huniq := (hA.congr_of_eventuallyEq hAB.symm).unique hB
  have hm1 : m 1 = ∫ ω : sphere (0 : R3) 1, φ (inner ℝ u (ω : R3))
      ∂((volume : Measure R3).toSphere) := by simp [hm_def]
  rw [← hm1]
  linarith [huniq]

/-- **Archimedes' hat-box theorem**, measure form: the height `⟨u, ω⟩` of a uniform point on
`S²` is uniform on `[-1, 1]` with total mass `4π`. -/
theorem map_inner_sphere (u : R3) (hu : ‖u‖ = 1) :
    ((volume : Measure R3).toSphere).map (fun ω : sphere (0 : R3) 1 => inner ℝ u (ω : R3)) =
      ENNReal.ofReal (2 * π) • (volume.restrict (Icc (-1 : ℝ) 1)) := by
  have hmeas : Measurable fun ω : sphere (0 : R3) 1 => inner ℝ u (ω : R3) :=
    (by fun_prop : Continuous fun ω : sphere (0 : R3) 1 => inner ℝ u (ω : R3)).measurable
  have : IsFiniteMeasure (ENNReal.ofReal (2 * π) • volume.restrict (Icc (-1 : ℝ) 1)) :=
    ⟨by
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_map hmeas.aemeasurable g.continuous.aestronglyMeasurable,
    archimedes_cont g.continuous u hu, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), smul_eq_mul]

/-- The length of `(c, ∞) ∩ [-1, 1]`. -/
noncomputable def capLen (c : ℝ) : ℝ := max 0 (1 - max (-1) c)

theorem volume_Ioi_inter_Icc (c : ℝ) :
    volume (Ioi c ∩ Icc (-1 : ℝ) 1) = ENNReal.ofReal (capLen c) := by
  rcases lt_or_ge c (-1) with h | h
  · have : Ioi c ∩ Icc (-1 : ℝ) 1 = Icc (-1) 1 := by
      ext t; simp only [mem_inter_iff, mem_Ioi, mem_Icc]
      constructor
      · exact fun h => h.2
      · exact fun h' => ⟨by linarith [h'.1], h'⟩
    rw [this, Real.volume_Icc, capLen, max_eq_left h.le]
    congr 1; norm_num
  · have : Ioi c ∩ Icc (-1 : ℝ) 1 = Ioc c 1 := by
      ext t; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
      constructor
      · exact fun h' => ⟨h'.1, h'.2.2⟩
      · exact fun h' => ⟨h'.1, by linarith [h'.1], h'.2⟩
    rw [this, Real.volume_Ioc, capLen, max_eq_right h]
    rcases le_or_gt c 1 with h1 | h1
    · rw [max_eq_right (by linarith)]
    · rw [max_eq_left (by linarith), ENNReal.ofReal_of_nonpos (by linarith), ENNReal.ofReal_zero]

/-- Cap areas on `S²`: `σ{ω : ⟨u, ω⟩ > c} = 2π · |(c, ∞) ∩ [-1, 1]|`. -/
theorem sphere_cap (u : R3) (hu : ‖u‖ = 1) (c : ℝ) :
    ((volume : Measure R3).toSphere).real {ω : sphere (0 : R3) 1 | c < inner ℝ u (ω : R3)} =
      2 * π * capLen c := by
  have hmeas : Measurable fun ω : sphere (0 : R3) 1 => inner ℝ u (ω : R3) :=
    (by fun_prop : Continuous fun ω : sphere (0 : R3) 1 => inner ℝ u (ω : R3)).measurable
  have h := congrArg (fun μ : Measure ℝ => μ (Ioi c)) (map_inner_sphere u hu)
  rw [Measure.map_apply hmeas measurableSet_Ioi, smul_apply,
    Measure.restrict_apply measurableSet_Ioi, volume_Ioi_inter_Icc, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity)] at h
  rw [Measure.real]
  have hset : (fun ω : sphere (0 : R3) 1 => inner ℝ u (ω : R3)) ⁻¹' Ioi c =
      {ω : sphere (0 : R3) 1 | c < inner ℝ u (ω : R3)} := rfl
  rw [← hset, h, ENNReal.toReal_ofReal
    (mul_nonneg (by positivity) (by rw [capLen]; exact le_max_left _ _))]

theorem capLen_of_abs_lt {c : ℝ} (hc : |c| < 1) : capLen c = 1 - c := by
  rw [capLen, max_eq_right (show (-1 : ℝ) ≤ c by linarith [(abs_lt.1 hc).1]),
    max_eq_right (show (0 : ℝ) ≤ 1 - c by linarith [(abs_lt.1 hc).2])]

theorem lipschitz_capLen : LipschitzWith 1 capLen := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, capLen, capLen, max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [max_comm (-1) a, max_comm (-1) b, show 1 - max a (-1) - (1 - max b (-1)) =
    max b (-1) - max a (-1) by ring, abs_sub_comm a b]
  exact abs_max_sub_max_le_abs _ _ _

/-! ### The Newtonian potential -/

local notation f " ⋆ₗ " g => convolution f g (ContinuousLinearMap.lsmul ℝ ℝ) volume

/-- The Newtonian kernel `1/|z|` (with Lean's `0⁻¹ = 0`). -/
noncomputable def newtonKernel (z : R3) : ℝ := ‖z‖⁻¹

theorem locallyIntegrable_newtonKernel : LocallyIntegrable newtonKernel := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by rw [finrank_R3]; norm_num)
    (by rw [finrank_R3]; norm_num) (Filter.Eventually.of_forall fun z => ?_)
    measurable_norm.inv.aestronglyMeasurable
  simp [newtonKernel, Real.rpow_neg_one]

/-- The Newtonian potential `N f(x) = ∫ f(z) / |x - z| dz`. -/
noncomputable def newton (f : R3 → ℝ) (x : R3) : ℝ := ∫ z, f z / ‖x - z‖

theorem newton_eq_conv (f : R3 → ℝ) : newton f = (newtonKernel ⋆ₗ f) := by
  funext x
  rw [newton, convolution_def, ← integral_sub_left_eq_self _ (μ := volume) x]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp [newtonKernel, div_eq_mul_inv, mul_comm]

theorem hasCompactSupport_laplacian {f : R3 → ℝ} (hcs : HasCompactSupport f) :
    HasCompactSupport (Δ f) := by
  refine hcs.mono' fun x hx => ?_
  by_contra h
  apply hx
  have : f =ᶠ[nhds x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 h
  rw [(InnerProductSpace.laplacian_congr_nhds this).eq_of_nhds]
  simp

theorem sphereMean_eq_zero_of_far {g : R3 → ℝ} {T : ℝ} (hT : tsupport g ⊆ closedBall 0 T)
    (x : R3) {r : ℝ} (hr : T + ‖x‖ < r) : sphereMean g x r = 0 := by
  have : ∀ ω : sphere (0 : R3) 1, g (x + r • (ω : R3)) = 0 := fun ω => by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have h1 := mem_closedBall_zero_iff.1 (hT h)
    have h2 : ‖r • (ω : R3)‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg (by
        linarith [norm_nonneg x, (norm_nonneg _ : 0 ≤ ‖x + r • (ω : R3)‖), h1])]
    have h3 := norm_sub_norm_le (r • (ω : R3)) (-x)
    rw [norm_neg, sub_neg_eq_add, add_comm] at h3
    linarith
  simp [sphereMean, this]

theorem sphereMeanD_eq_zero_of_far {g : R3 → ℝ} {T : ℝ} (hT : tsupport g ⊆ closedBall 0 T)
    (x : R3) {r : ℝ} (hr : T + ‖x‖ < r) : sphereMeanD g x r = 0 := by
  have : ∀ ω : sphere (0 : R3) 1, fderiv ℝ g (x + r • (ω : R3)) = 0 := fun ω => by
    refine fderiv_of_notMem_tsupport ℝ fun h => ?_
    have h1 := mem_closedBall_zero_iff.1 (hT h)
    have h2 : ‖r • (ω : R3)‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg (by
        linarith [norm_nonneg x, (norm_nonneg _ : 0 ≤ ‖x + r • (ω : R3)‖), h1])]
    have h3 := norm_sub_norm_le (r • (ω : R3)) (-x)
    rw [norm_neg, sub_neg_eq_add, add_comm] at h3
    linarith
  simp [sphereMeanD, this]

/-- `∫₀^∞ r M[Δf](x, r) dr = -|S²| f(x)`: the radial part of `Δ (1/|·| ⋆ f)`. -/
theorem integral_mul_sphereMean_laplacian {f : R3 → ℝ} (hf : ContDiff ℝ 2 f)
    (hcs : HasCompactSupport f) (x : R3) :
    ∫ r in Ioi (0 : ℝ), r * sphereMean (Δ f) x r = -(4 * π) * f x := by
  obtain ⟨T, hT⟩ := hcs.isCompact.isBounded.subset_closedBall 0
  have hT' : tsupport (Δ f) ⊆ closedBall 0 T := fun z hz =>
    hT (closure_minimal (fun w hw => by
      by_contra h
      exact hw (by
        have : f =ᶠ[nhds w] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 h
        rw [(InnerProductSpace.laplacian_congr_nhds this).eq_of_nhds]; simp))
      (isClosed_tsupport f) hz)
  set F : ℝ → ℝ := fun s => sphereMean f x s + s * sphereMeanD f x s with hF
  have hm : ∀ s, HasDerivAt (sphereMean f x) (sphereMeanD f x s) s :=
    hasDerivAt_sphereMean (hf.of_le (by norm_num)) hcs x
  have hm1 := hasDerivAt_sphereMeanD hf hcs x
  have hFd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt F (s * sphereMean (Δ f) x s) s := by
    intro s hs
    have h := (hm s).add ((hasDerivAt_id s).mul (hm1 s))
    refine h.congr_deriv ?_
    have hs0 : (0 : ℝ) < s := hs
    rw [darboux hf hcs x hs0, finrank_R3]
    simp only [id]
    field_simp
    ring
  have hFc : Continuous F := by
    have h1 : Continuous (sphereMean f x) := continuous_iff_continuousAt.2 fun s =>
      (hm s).continuousAt
    have h2 : Continuous (sphereMeanD f x) := continuous_iff_continuousAt.2 fun s =>
      (hm1 s).continuousAt
    exact h1.add (continuous_id.mul h2)
  have hfar : ∀ s, T + ‖x‖ < s → F s = 0 := fun s hs => by
    simp [hF, sphereMean_eq_zero_of_far hT x hs, sphereMeanD_eq_zero_of_far hT x hs]
  have hlim : Filter.Tendsto F Filter.atTop (nhds 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Filter.eventually_gt_atTop (T + ‖x‖)] with s hs
      exact (hfar s hs).symm)
  have hcontΔ : Continuous fun s => s * sphereMean (Δ f) x s :=
    continuous_id.mul (continuous_sphere_integral (by
      have := continuous_laplacian hf
      fun_prop))
  have hint : IntegrableOn (fun s => s * sphereMean (Δ f) x s) (Ioi 0) := by
    refine (hcontΔ.continuousOn.integrableOn_compact (isCompact_Icc (a := 0) (b := T + ‖x‖ + 1))
      ).of_forall_sdiff_eq_zero measurableSet_Ioi fun s hs => ?_
    have : T + ‖x‖ < s := by
      by_contra h; push Not at h
      exact hs.2 ⟨le_of_lt hs.1, by linarith⟩
    simp [sphereMean_eq_zero_of_far hT' x this]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hFc.continuousWithinAt hFd hint hlim]
  simp only [hF, zero_mul, add_zero, zero_sub]
  rw [sphereMean_zero, sphere_mass]
  ring

/-- **The Newtonian potential**: `Δ (∫ f(z)/|x - z| dz) = -4π f(x)` for `f ∈ C²_c(ℝ³)`. -/
theorem laplacian_newton {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f)
    (x : R3) : Δ (newton f) x = -(4 * π) * f x := by
  rw [newton_eq_conv, laplacian_convolution_right hcs locallyIntegrable_newtonKernel hf x,
    convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, newtonKernel]
  rw [← integral_neg_eq_self]
  simp only [norm_neg, sub_neg_eq_add]
  have hΔc : HasCompactSupport fun t : R3 => Δ f (x + t) :=
    (hasCompactSupport_laplacian hcs).comp_homeomorph (Homeomorph.addLeft x)
  have hint : Integrable fun t : R3 => ‖t‖⁻¹ * Δ f (x + t) := by
    have := locallyIntegrable_newtonKernel.integrable_smul_right_of_hasCompactSupport
      (g := fun t : R3 => Δ f (x + t)) (by have := continuous_laplacian hf; fun_prop) hΔc
    simpa [newtonKernel, smul_eq_mul] using this
  rw [integral_polar hint, finrank_R3, ← integral_mul_sphereMean_laplacian hf hcs x]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : (0 : ℝ) < r := hr
  have hn : ∀ ω : sphere (0 : R3) 1, ‖r • (ω : R3)‖ = r := fun ω => by
    rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr0.le]
  simp only [hn]
  rw [integral_const_mul, sphereMean]
  field_simp

/-! ### The kernel identity -/

theorem integral_ball_eq {f : R3 → ℝ} (hf : Continuous f) (y : R3) {r : ℝ} (hr : 0 < r) :
    ∫ z, (ball y r).indicator f z = ∫ s in (0 : ℝ)..r, s ^ 2 * sphereMean f y s := by
  rw [← integral_add_left_eq_self _ y]
  have h : ∀ v : R3,
      (ball y r).indicator f (y + v) = (ball (0 : R3) r).indicator (fun v => f (y + v)) v := by
    intro v
    have hiff : y + v ∈ ball y r ↔ v ∈ ball (0 : R3) r := by
      rw [mem_ball_iff_norm, mem_ball_zero_iff, add_sub_cancel_left]
    by_cases hv : v ∈ ball (0 : R3) r
    · rw [indicator_of_mem (hiff.2 hv), indicator_of_mem hv]
    · rw [indicator_of_notMem (fun h => hv (hiff.1 h)), indicator_of_notMem hv]
  simp_rw [h]
  exact integral_ball_polar (g := fun v => f (y + v)) (by fun_prop) hr

theorem continuous_sphereMean_joint {f : R3 → ℝ} (hf : Continuous f) :
    Continuous fun p : R3 × ℝ => sphereMean f p.1 p.2 := by
  have := continuous_parametric_integral_of_continuous (μ := (volume : Measure R3).toSphere)
    (f := fun (p : R3 × ℝ) (ω : sphere (0 : R3) 1) => f (p.1 + p.2 • (ω : R3)))
    (by fun_prop) isCompact_univ
  simpa [Measure.restrict_univ, sphereMean] using this

theorem continuous_sphereMean_comp {f : R3 → ℝ} (hf : Continuous f) {X : Type*}
    [TopologicalSpace X] {a : X → R3} {b : X → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => sphereMean f (a x) (b x) :=
  (continuous_sphereMean_joint hf).comp (f := fun x => (a x, b x)) (ha.prodMk hb)

/-- `V(y, r) = ∫₀^r s² M f(y, s) ds`, the integral of `f` over the ball `B(y, r)`. -/
noncomputable def ballV (f : R3 → ℝ) (y : R3) (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, s ^ 2 * sphereMean f y s

theorem continuous_ballV {f : R3 → ℝ} (hf : Continuous f) :
    Continuous fun p : R3 × ℝ => ballV f p.1 p.2 := by
  have h2 : Continuous fun q : (R3 × ℝ) × ℝ => sphereMean f q.1.1 q.2 :=
    continuous_sphereMean_comp hf (continuous_fst.comp continuous_fst) continuous_snd
  have hc : Continuous (Function.uncurry fun (p : R3 × ℝ) (s : ℝ) => s ^ 2 * sphereMean f p.1 s) :=
    show Continuous fun q : (R3 × ℝ) × ℝ => q.2 ^ 2 * sphereMean f q.1.1 q.2 from
      (continuous_snd.pow 2).mul h2
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := 0) hc
    continuous_snd

theorem hasDerivAt_ballV {f : R3 → ℝ} (hf : Continuous f) (y : R3) (r : ℝ) :
    HasDerivAt (ballV f y) (r ^ 2 * sphereMean f y r) r := by
  have hc : Continuous fun s => s ^ 2 * sphereMean f y s :=
    (continuous_id.pow 2).mul (continuous_sphereMean_comp hf continuous_const continuous_id)
  exact (hc.integral_hasStrictDerivAt 0 r).hasDerivAt

theorem norm_smul_sphere (R : ℝ) (hR : 0 ≤ R) (η : sphere (0 : R3) 1) : ‖R • (η : R3)‖ = R := by
  rw [norm_smul, norm_eq_of_mem_sphere η, mul_one, Real.norm_of_nonneg hR]

theorem dist_bounds {R : ℝ} (hR : 0 < R) (x : R3) (η : sphere (0 : R3) 1) :
    R - ‖x‖ ≤ ‖x - R • (η : R3)‖ ∧ ‖x - R • (η : R3)‖ ≤ R + ‖x‖ := by
  have h1 := norm_sub_norm_le (R • (η : R3)) x
  have h2 := norm_sub_le x (R • (η : R3))
  rw [norm_smul_sphere R hR.le η, norm_sub_rev] at h1
  rw [norm_smul_sphere R hR.le η] at h2
  constructor <;> linarith

theorem abs_sphereMean_le {f : R3 → ℝ} {C : ℝ} (hC : ∀ z, |f z| ≤ C) (y : R3) (r : ℝ) :
    |sphereMean f y r| ≤ C * (4 * π) := by
  rw [← sphere_mass, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]; exact hC _)

/-- The detector-side derivative: `J(λ) = ∫_{S²} V(Rη, √(|x - Rη|² + λ)) dη` has
`J'(0) = ∫_{S²} |x - Rη| M f(Rη, |x - Rη|) / 2 dη`. -/
theorem hasDerivAt_detector {f : R3 → ℝ} (hf : Continuous f) (hcs : HasCompactSupport f)
    {R : ℝ} (hR : 0 < R) {x : R3} (hx : ‖x‖ < R) :
    HasDerivAt (fun lam : ℝ => ∫ η : sphere (0 : R3) 1,
        ballV f (R • (η : R3)) (Real.sqrt (‖x - R • (η : R3)‖ ^ 2 + lam))
        ∂((volume : Measure R3).toSphere))
      (∫ η : sphere (0 : R3) 1,
        ‖x - R • (η : R3)‖ * sphereMean f (R • (η : R3)) ‖x - R • (η : R3)‖ / 2
        ∂((volume : Measure R3).toSphere)) 0 := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hcs
  set ε : ℝ := (R - ‖x‖) ^ 2 / 2 with hε
  have hεpos : 0 < ε := by have : 0 < R - ‖x‖ := by linarith
                           positivity
  set d : sphere (0 : R3) 1 → ℝ := fun η => ‖x - R • (η : R3)‖ with hd
  have hdc : Continuous d := by fun_prop
  have hpos : ∀ η, ∀ lam ∈ ball (0 : ℝ) ε, 0 < d η ^ 2 + lam := by
    intro η lam hl
    have h1 := (dist_bounds hR x η).1
    have hl' := abs_lt.1 (by simpa [Real.dist_eq] using hl : |lam| < ε)
    have : (R - ‖x‖) ^ 2 ≤ d η ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    linarith
  set F : ℝ → sphere (0 : R3) 1 → ℝ := fun lam η =>
    ballV f (R • (η : R3)) (Real.sqrt (d η ^ 2 + lam)) with hF
  set F' : ℝ → sphere (0 : R3) 1 → ℝ := fun lam η =>
    Real.sqrt (d η ^ 2 + lam) ^ 2 * sphereMean f (R • (η : R3)) (Real.sqrt (d η ^ 2 + lam)) *
      (1 / (2 * Real.sqrt (d η ^ 2 + lam)) * 1) with hF'
  have hV := continuous_ballV hf
  have hFc : ∀ lam, Continuous (F lam) := fun lam =>
    hV.comp (f := fun η : sphere (0 : R3) 1 => (R • (η : R3), Real.sqrt (d η ^ 2 + lam)))
      ((by fun_prop : Continuous fun η : sphere (0 : R3) 1 => R • (η : R3)).prodMk
        (Real.continuous_sqrt.comp ((hdc.pow 2).add continuous_const)))
  have hF_meas : ∀ᶠ lam in nhds (0 : ℝ),
      AEStronglyMeasurable (F lam) ((volume : Measure R3).toSphere) :=
    Filter.Eventually.of_forall fun lam => (hFc lam).aestronglyMeasurable
  have hF_int : Integrable (F 0) ((volume : Measure R3).toSphere) :=
    (hFc 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsq : Continuous fun η => Real.sqrt (d η ^ 2 + 0) :=
    Real.continuous_sqrt.comp ((hdc.pow 2).add continuous_const)
  have hF'_meas : AEStronglyMeasurable (F' 0) ((volume : Measure R3).toSphere) := by
    have h1 : Continuous fun η : sphere (0 : R3) 1 =>
        sphereMean f (R • (η : R3)) (Real.sqrt (d η ^ 2 + 0)) :=
      continuous_sphereMean_comp hf (by fun_prop) hsq
    have hm : Measurable (F' 0) := by
      have hA : Measurable fun η : sphere (0 : R3) 1 => Real.sqrt (d η ^ 2 + 0) ^ 2 *
          sphereMean f (R • (η : R3)) (Real.sqrt (d η ^ 2 + 0)) := ((hsq.pow 2).mul h1).measurable
      have hB : Measurable fun η : sphere (0 : R3) 1 =>
          1 / (2 * Real.sqrt (d η ^ 2 + 0)) * (1 : ℝ) :=
        (measurable_const.div (measurable_const.mul hsq.measurable)).mul measurable_const
      exact hA.mul hB
    exact hm.aestronglyMeasurable
  have h_bound : ∀ᵐ η ∂((volume : Measure R3).toSphere), ∀ lam ∈ ball (0 : ℝ) ε,
      ‖F' lam η‖ ≤ 3 * R * (C * (4 * π)) := by
    refine Filter.Eventually.of_forall fun η lam hl => ?_
    have hp := hpos η lam hl
    have hsp : 0 < Real.sqrt (d η ^ 2 + lam) := Real.sqrt_pos.2 hp
    have hsimp : F' lam η = Real.sqrt (d η ^ 2 + lam) *
        sphereMean f (R • (η : R3)) (Real.sqrt (d η ^ 2 + lam)) / 2 := by
      simp only [hF']
      field_simp
    have hdu := (dist_bounds hR x η).2
    have hl' := abs_lt.1 (by simpa [Real.dist_eq] using hl : |lam| < ε)
    have hxn := norm_nonneg x
    have hs3 : Real.sqrt (d η ^ 2 + lam) ≤ 3 * R := by
      rw [Real.sqrt_le_left (by positivity)]
      have : d η ^ 2 ≤ (R + ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdu 2
      have : ε ≤ R ^ 2 := by rw [hε]; nlinarith
      nlinarith
    have hM := abs_sphereMean_le hC (R • (η : R3)) (Real.sqrt (d η ^ 2 + lam))
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    rw [hsimp, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hsp, abs_two]
    have := mul_le_mul hs3 hM (abs_nonneg _) (by positivity)
    have h4 : 0 ≤
        Real.sqrt (d η ^ 2 + lam) * |sphereMean f (R • (η : R3)) (Real.sqrt (d η ^ 2 + lam))| :=
      by positivity
    have h5 : 0 ≤ 3 * R * (C * (4 * π)) := by positivity
    linarith
  have h_diff : ∀ᵐ η ∂((volume : Measure R3).toSphere), ∀ lam ∈ ball (0 : ℝ) ε,
      HasDerivAt (F · η) (F' lam η) lam := by
    refine Filter.Eventually.of_forall fun η lam hl => ?_
    have hp := hpos η lam hl
    have hlin : HasDerivAt (fun l : ℝ => d η ^ 2 + l) 1 lam := by
      simpa using (hasDerivAt_id lam).const_add (d η ^ 2)
    have hsqrt := (Real.hasDerivAt_sqrt hp.ne').comp lam hlin
    exact (hasDerivAt_ballV hf (R • (η : R3)) _).comp lam hsqrt
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds 0 hεpos) hF_meas
    hF_int hF'_meas h_bound (integrable_const _) h_diff
  convert key.2 using 2
  funext η
  simp only [hF', add_zero, Real.sqrt_sq (norm_nonneg _), hd]
  have hd0 : 0 < ‖x - R • (η : R3)‖ := by linarith [(dist_bounds hR x η).1]
  field_simp

/-- The plane-cut parameter: for `z ≠ x` the cap `{η : |z - Rη|² < |x - Rη|² + λ}` is
`{η : ⟨(z - x)/|z - x|, η⟩ > cutParam R x z λ}`. -/
noncomputable def cutParam (R : ℝ) (x z : R3) (lam : ℝ) : ℝ :=
  (‖z‖ ^ 2 - ‖x‖ ^ 2 - lam) / (2 * R * ‖z - x‖)

theorem set_cut_eq {R : ℝ} (hR : 0 < R) (x z : R3) (hz : z ≠ x) (lam : ℝ) :
    {η : ↥(sphere (0 : R3) 1) | ‖z - R • (η : R3)‖ < Real.sqrt (‖x - R • (η : R3)‖ ^ 2 + lam)} =
      {η : ↥(sphere (0 : R3) 1) | cutParam R x z lam < inner ℝ (‖z - x‖⁻¹ • (z - x)) (η : R3)} := by
  ext η
  simp only [mem_ofPred_eq]
  have hzx : 0 < ‖z - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  rw [Real.lt_sqrt (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real, norm_smul_sphere R hR.le,
    inner_smul_right, inner_smul_right, real_inner_smul_left, inner_sub_left, cutParam,
    div_lt_iff₀ (by positivity)]
  have h : ‖z - x‖⁻¹ * (inner ℝ z (η : R3) - inner ℝ x (η : R3)) * (2 * R * ‖z - x‖) =
      2 * R * (inner ℝ z (η : R3) - inner ℝ x (η : R3)) := by
    field_simp
  rw [h]
  constructor <;> intro h <;> linarith

/-- The kernel integrand after Fubini and Archimedes. -/
noncomputable def kerF (f : R3 → ℝ) (R : ℝ) (x : R3) (lam : ℝ) (z : R3) : ℝ :=
  f z * (2 * π * capLen (cutParam R x z lam))

theorem detector_eq_kernel {f : R3 → ℝ} (hf : Continuous f) (hcs : HasCompactSupport f)
    {R : ℝ} (hR : 0 < R) (x : R3) {lam : ℝ}
    (hlam : ∀ η : sphere (0 : R3) 1, 0 < ‖x - R • (η : R3)‖ ^ 2 + lam) :
    ∫ η : sphere (0 : R3) 1, ballV f (R • (η : R3)) (Real.sqrt (‖x - R • (η : R3)‖ ^ 2 + lam))
        ∂((volume : Measure R3).toSphere) = ∫ z, kerF f R x lam z := by
  set ρ : sphere (0 : R3) 1 → ℝ := fun η => Real.sqrt (‖x - R • (η : R3)‖ ^ 2 + lam) with hρ
  have hρc : Continuous ρ := by fun_prop
  set G : sphere (0 : R3) 1 → R3 → ℝ := fun η z => (ball (R • (η : R3)) (ρ η)).indicator f z
    with hG
  have h1 : ∀ η : sphere (0 : R3) 1, ballV f (R • (η : R3)) (ρ η) = ∫ z, G η z := fun η =>
    (integral_ball_eq hf _ (Real.sqrt_pos.2 (hlam η))).symm
  refine (integral_congr_ae (Filter.Eventually.of_forall h1)).trans ?_
  set S : Set (sphere (0 : R3) 1 × R3) := {p | dist p.2 (R • (p.1 : R3)) < ρ p.1} with hS
  have hSo : IsOpen S := isOpen_lt (by fun_prop) (hρc.comp continuous_fst)
  have hGS : Function.uncurry G = S.indicator fun p => f p.2 := by
    funext p
    by_cases hp : p ∈ S
    · simp only [Function.uncurry, hG]
      rw [indicator_of_mem (show p.2 ∈ ball (R • (p.1 : R3)) (ρ p.1) from hp), indicator_of_mem hp]
    · simp only [Function.uncurry, hG]
      rw [indicator_of_notMem (show p.2 ∉ ball (R • (p.1 : R3)) (ρ p.1) from hp),
        indicator_of_notMem hp]
  have hfint : Integrable f := hf.integrable_of_hasCompactSupport hcs
  have hint : Integrable (Function.uncurry G) (((volume : Measure R3).toSphere).prod volume) := by
    rw [hGS]
    refine Integrable.mono' ((integrable_const (1 : ℝ)).mul_prod hfint.norm)
      (((hf.comp continuous_snd).aestronglyMeasurable).indicator hSo.measurableSet)
      (Filter.Eventually.of_forall fun p => ?_)
    simp only [one_mul]
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp]
    · rw [indicator_of_notMem hp, norm_zero]; exact norm_nonneg _
  rw [integral_integral_swap hint]
  refine integral_congr_ae ((Measure.ae_ne volume x).mono fun z hz => ?_)
  have hGz : (fun η => G η z) = {η : ↥(sphere (0 : R3) 1) | ‖z - R • (η : R3)‖ < ρ η}.indicator
      (fun _ => f z) := by
    funext η
    by_cases hη : ‖z - R • (η : R3)‖ < ρ η
    · simp only [hG]
      rw [indicator_of_mem (show z ∈ ball (R • (η : R3)) (ρ η) by rw [mem_ball_iff_norm]; exact hη),
        indicator_of_mem (show η ∈ {η : ↥(sphere (0 : R3) 1) | ‖z - R • (η : R3)‖ < ρ η} from hη)]
    · simp only [hG]
      rw [indicator_of_notMem
          (show z ∉ ball (R • (η : R3)) (ρ η) by rw [mem_ball_iff_norm]; exact hη),
        indicator_of_notMem
          (show η ∉ {η : ↥(sphere (0 : R3) 1) | ‖z - R • (η : R3)‖ < ρ η} from hη)]
  simp only
  rw [hGz, integral_indicator_const _ (isOpen_lt (by fun_prop) hρc).measurableSet, hρ,
    set_cut_eq hR x z hz lam,
    sphere_cap _ (by rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hz))]) _, kerF, smul_eq_mul]
  ring

theorem capLen_nonneg (c : ℝ) : 0 ≤ capLen c := le_max_left _ _

theorem capLen_le_two (c : ℝ) : capLen c ≤ 2 := by
  rw [capLen]
  exact max_le (by norm_num) (by linarith [le_max_left (-1 : ℝ) c])

theorem abs_cutParam_lt {R : ℝ} (hR : 0 < R) {x z : R3} (hx : ‖x‖ < R) (hz : ‖z‖ < R)
    (hzx : z ≠ x) : |cutParam R x z 0| < 1 := by
  have hd : 0 < ‖z - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hzx)
  have hA : ‖z‖ ^ 2 - ‖x‖ ^ 2 = inner ℝ (z - x) (z + x) := by
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm z x]
    ring
  have h1 := abs_real_inner_le_norm (z - x) (z + x)
  have h2 : ‖z + x‖ < 2 * R := by linarith [norm_add_le z x]
  rw [cutParam, sub_zero, hA, abs_div, abs_of_pos (by positivity : 0 < 2 * R * ‖z - x‖),
    div_lt_one (by positivity)]
  nlinarith [h1, h2, hd]

theorem integrable_inv_dist {f : R3 → ℝ} (hf : Continuous f) (hcs : HasCompactSupport f)
    (x : R3) : Integrable fun z => ‖f z‖ * ‖z - x‖⁻¹ := by
  have hc : HasCompactSupport fun t : R3 => ‖f (t + x)‖ :=
    hcs.norm.comp_homeomorph (Homeomorph.addRight x)
  have h0 := locallyIntegrable_newtonKernel.integrable_smul_left_of_hasCompactSupport
    (g := fun t : R3 => ‖f (t + x)‖) (by fun_prop) hc
  have h1 := h0.comp_sub_right x
  simpa [newtonKernel, smul_eq_mul] using h1

/-- The source-side derivative: `λ ↦ ∫ kerF λ` has derivative `(π / R) N f(x)` at `0`. -/
theorem hasDerivAt_kernel {f : R3 → ℝ} (hf : Continuous f) (hcs : HasCompactSupport f)
    {R : ℝ} (hR : 0 < R) (hsupp : tsupport f ⊆ ball 0 R) {x : R3} (hx : ‖x‖ < R) :
    HasDerivAt (fun lam => ∫ z, kerF f R x lam z) (π / R * newton f x) 0 := by
  set F' : R3 → ℝ := fun z => f z * (2 * π * (2 * R * ‖z - x‖)⁻¹) with hF'
  set bound : R3 → ℝ := fun z => ‖f z‖ * (2 * π) * (2 * R * ‖z - x‖)⁻¹ with hbound
  have hfint : Integrable f := hf.integrable_of_hasCompactSupport hcs
  have hmeasD : Measurable fun z : R3 => (2 * R * ‖z - x‖)⁻¹ :=
    (measurable_const.mul (measurable_id.sub_const x).norm).inv
  have hcut : ∀ lam, Measurable fun z => cutParam R x z lam := fun lam =>
    ((measurable_norm.pow_const 2).sub_const _ |>.sub_const _).div
      (measurable_const.mul (measurable_id.sub_const x).norm)
  have hF_meas : ∀ᶠ lam in nhds (0 : ℝ), AEStronglyMeasurable (kerF f R x lam) volume :=
    Filter.Eventually.of_forall fun lam =>
      (hf.measurable.mul (measurable_const.mul
        (lipschitz_capLen.continuous.measurable.comp (hcut lam)))).aestronglyMeasurable
  have hF_int : Integrable (kerF f R x 0) := by
    refine Integrable.mono' (hfint.norm.mul_const (2 * π * 2)) (hF_meas.self_of_nhds)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [kerF, norm_mul, Real.norm_eq_abs (2 * π * _), abs_of_nonneg (by
      have := capLen_nonneg (cutParam R x z 0); positivity)]
    have h2 := capLen_le_two (cutParam R x z 0)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable F' volume :=
    (hf.measurable.mul (measurable_const.mul hmeasD)).aestronglyMeasurable
  have h_lip : ∀ᵐ z ∂(volume : Measure R3),
      LipschitzOnWith (Real.nnabs (bound z)) (fun lam => kerF f R x lam z) univ := by
    refine Filter.Eventually.of_forall fun z => LipschitzOnWith.of_dist_le_mul fun a _ b _ => ?_
    have hb : 0 ≤ bound z := by simp only [hbound]; positivity
    rw [Real.coe_nnabs, abs_of_nonneg hb, Real.dist_eq, Real.dist_eq, kerF, kerF, ← mul_sub,
      ← mul_sub, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * π), ← Real.norm_eq_abs (f z)]
    have hl := lipschitz_capLen.dist_le_mul (cutParam R x z a) (cutParam R x z b)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hl
    have hc : cutParam R x z a - cutParam R x z b = (b - a) * (2 * R * ‖z - x‖)⁻¹ := by
      rw [cutParam, cutParam, ← sub_div, div_eq_mul_inv]; ring_nf
    rw [hc, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * R * ‖z - x‖)⁻¹),
      abs_sub_comm b a] at hl
    simp only [hbound]
    have := norm_nonneg (f z)
    calc ‖f z‖ * (2 * π * |capLen (cutParam R x z a) - capLen (cutParam R x z b)|)
        ≤ ‖f z‖ * (2 * π * (|a - b| * (2 * R * ‖z - x‖)⁻¹)) := by gcongr
      _ = ‖f z‖ * (2 * π) * (2 * R * ‖z - x‖)⁻¹ * |a - b| := by ring
  have h_bint : Integrable bound := by
    have := (integrable_inv_dist hf hcs x).const_mul (2 * π * (2 * R)⁻¹)
    refine this.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [hbound, mul_inv]
    ring
  have h_diff : ∀ᵐ z ∂(volume : Measure R3), HasDerivAt (fun lam => kerF f R x lam z) (F' z) 0 := by
    refine (Measure.ae_ne volume x).mono fun z hzx => ?_
    by_cases hfz : f z = 0
    · have : (fun lam => kerF f R x lam z) = fun _ => 0 := by funext lam; simp [kerF, hfz]
      rw [this]
      simpa [hF', hfz] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · have hzR : ‖z‖ < R := mem_ball_zero_iff.1 (hsupp (subset_tsupport f hfz))
      have hc0 := abs_cutParam_lt hR hx hzR hzx
      have hcont : Continuous fun lam => cutParam R x z lam := by
        simp only [cutParam]; fun_prop
      have hev : ∀ᶠ lam in nhds (0 : ℝ), |cutParam R x z lam| < 1 :=
        (hcont.abs.continuousAt).eventually_lt continuousAt_const hc0
      have heq : (fun lam => kerF f R x lam z) =ᶠ[nhds 0]
          fun lam => f z * (2 * π * (1 - cutParam R x z lam)) := by
        filter_upwards [hev] with lam hl
        rw [kerF, capLen_of_abs_lt hl]
      refine HasDerivAt.congr_of_eventuallyEq ?_ heq
      have hd : HasDerivAt (fun lam => cutParam R x z lam) (-1 / (2 * R * ‖z - x‖)) 0 := by
        simp only [cutParam]
        exact ((hasDerivAt_id (0 : ℝ)).const_sub _).div_const _ |>.congr_deriv (by simp)
      have := ((hd.const_sub 1).const_mul (2 * π)).const_mul (f z)
      refine this.congr_deriv ?_
      simp only [hF', neg_neg, one_div, neg_div]
  have key := hasDerivAt_integral_of_dominated_loc_of_lip (s := univ) Filter.univ_mem hF_meas
    hF_int hF'_meas h_lip h_bint h_diff
  convert key.2 using 1
  rw [newton, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [hF', norm_sub_rev x z, div_eq_mul_inv, mul_inv]
  field_simp

/-- **The kernel identity** (FPR): for `x` in the ball and `f` supported in it,
`∫_{S²} |x - Rη| M f(Rη, |x - Rη|) dη = (2π / R) ∫ f(z) / |x - z| dz`. -/
theorem detector_identity {f : R3 → ℝ} (hf : Continuous f) (hcs : HasCompactSupport f)
    {R : ℝ} (hR : 0 < R) (hsupp : tsupport f ⊆ ball 0 R) {x : R3} (hx : ‖x‖ < R) :
    ∫ η : sphere (0 : R3) 1, ‖x - R • (η : R3)‖ * sphereMean f (R • (η : R3)) ‖x - R • (η : R3)‖
        ∂((volume : Measure R3).toSphere) = 2 * π / R * newton f x := by
  have hJ := hasDerivAt_detector hf hcs hR hx
  have hK := hasDerivAt_kernel hf hcs hR hsupp hx
  set ε : ℝ := (R - ‖x‖) ^ 2 / 2 with hε
  have hεpos : 0 < ε := by have : 0 < R - ‖x‖ := by linarith
                           positivity
  have heq : (fun lam : ℝ => ∫ η : sphere (0 : R3) 1,
        ballV f (R • (η : R3)) (Real.sqrt (‖x - R • (η : R3)‖ ^ 2 + lam))
        ∂((volume : Measure R3).toSphere)) =ᶠ[nhds 0] fun lam => ∫ z, kerF f R x lam z := by
    filter_upwards [ball_mem_nhds (0 : ℝ) hεpos] with lam hl
    refine detector_eq_kernel hf hcs hR x fun η => ?_
    have h1 := (dist_bounds hR x η).1
    have hl' := abs_lt.1 (by simpa [Real.dist_eq] using hl : |lam| < ε)
    have : (R - ‖x‖) ^ 2 ≤ ‖x - R • (η : R3)‖ ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    linarith [hε]
  have huniq := (hJ.congr_of_eventuallyEq heq.symm).unique hK
  rw [integral_div] at huniq
  field_simp at huniq ⊢
  linarith

/-! ### The FPR inversion formula -/

/-- FPR data `g(y, r) = r² M f(y, r)`, with `M` the unnormalised spherical mean. -/
noncomputable def fprData (f : R3 → ℝ) (y : R3) (r : ℝ) : ℝ := r ^ 2 * sphereMean f y r

/-- The FPR back-projection `∫_{|y| = R} g(y, |y - x|) / |y - x| dA(y)`, with the surface
measure of the sphere `|y| = R` written as `dA = R² dη` on the unit sphere. -/
noncomputable def fprBackProjection (f : R3 → ℝ) (R : ℝ) (x : R3) : ℝ :=
  R ^ 2 * ∫ η : sphere (0 : R3) 1,
    fprData f (R • (η : R3)) ‖R • (η : R3) - x‖ / ‖R • (η : R3) - x‖
      ∂((volume : Measure R3).toSphere)

theorem fprBackProjection_eq {f : R3 → ℝ} (hf : Continuous f) (hcs : HasCompactSupport f)
    {R : ℝ} (hR : 0 < R) (hsupp : tsupport f ⊆ ball 0 R) {x : R3} (hx : ‖x‖ < R) :
    fprBackProjection f R x = 2 * π * R * newton f x := by
  have h : ∀ η : sphere (0 : R3) 1,
      fprData f (R • (η : R3)) ‖R • (η : R3) - x‖ / ‖R • (η : R3) - x‖ =
        ‖x - R • (η : R3)‖ * sphereMean f (R • (η : R3)) ‖x - R • (η : R3)‖ := fun η => by
    have hd : 0 < ‖x - R • (η : R3)‖ := by linarith [(dist_bounds hR x η).1]
    rw [fprData, norm_sub_rev]
    field_simp
  rw [fprBackProjection, integral_congr_ae (Filter.Eventually.of_forall h),
    detector_identity hf hcs hR hsupp hx]
  field_simp

theorem contDiff_newton {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f) :
    ContDiff ℝ 2 (newton f) := by
  rw [newton_eq_conv]
  exact hcs.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    locallyIntegrable_newtonKernel hf

/-- **Exact photoacoustic inversion in `ℝ³` (Finch–Patch–Rakesh 2004, Theorem 3, `n = 3`).**
Let `f ∈ C²` be supported in the open ball `B = B(0, R)`, let `M f(y, r) = ∫_{S²} f(y + r ω) dω`
be its (unnormalised) spherical mean and `g(y, r) = r² M f(y, r)`. Then for every `x ∈ B`,
`f(x) = -1/(8π²R) Δₓ ∫_{∂B} g(y, |y - x|) / |y - x| dA(y)`. -/
theorem fpr_inversion {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f)
    {R : ℝ} (hR : 0 < R) (hsupp : tsupport f ⊆ ball 0 R) {x : R3} (hx : x ∈ ball (0 : R3) R) :
    f x = -(1 / (8 * π ^ 2 * R)) * Δ (fprBackProjection f R) x := by
  have hev : fprBackProjection f R =ᶠ[nhds x] (2 * π * R) • newton f := by
    filter_upwards [isOpen_ball.mem_nhds hx] with x' hx'
    rw [fprBackProjection_eq hf.continuous hcs hR hsupp (mem_ball_zero_iff.1 hx'), Pi.smul_apply,
      smul_eq_mul]
  rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds,
    InnerProductSpace.laplacian_smul _ (contDiff_newton hf hcs).contDiffAt,
    laplacian_newton hf hcs x, smul_eq_mul]
  field_simp
  ring

/-! ### The full wave equation for the Kirchhoff pressure -/

theorem continuous_sphereMeanD_t {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f)
    (z : R3) : Continuous (sphereMeanD f z) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_sphereMeanD hf hcs z s).continuousAt

/-- In `ℝ³`, `t² M_t f(z, t) = ∫_{B(z,t)} Δ f` (Gauss's theorem for the ball, via Darboux). -/
theorem sq_mul_sphereMeanD {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f)
    (z : R3) {t : ℝ} (ht : 0 ≤ t) : t ^ 2 * sphereMeanD f z t = ballV (Δ f) z t := by
  rcases ht.eq_or_lt with h0 | htp
  · subst h0; simp [ballV]
  have hA : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivWithinAt (fun s => s ^ 2 * sphereMeanD f z s)
      (s ^ 2 * sphereMean (Δ f) z s) (Ioi s) s := by
    intro s hs
    have hs0 : (0 : ℝ) < s := hs.1
    have h := (hasDerivAt_pow 2 s).mul (hasDerivAt_sphereMeanD hf hcs z s)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    rw [darboux hf hcs z hs0, finrank_R3]
    field_simp
    ring
  have hc : Continuous fun s => s ^ 2 * sphereMeanD f z s :=
    (continuous_id.pow 2).mul (continuous_sphereMeanD_t hf hcs z)
  have hint : IntervalIntegrable (fun s => s ^ 2 * sphereMean (Δ f) z s) volume 0 t :=
    ((continuous_id.pow 2).mul (continuous_sphereMean_comp (continuous_laplacian hf)
      continuous_const continuous_id)).intervalIntegrable _ _
  have := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le htp.le hc.continuousOn hA hint
  rw [ballV, this]
  simp

/-- `p[f](z, t) = M f(z, t) + (1/t) ∫_{B(z,t)} Δ f` for `t > 0` in `ℝ³`. -/
theorem kirchhoffPressure_eq {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f)
    (z : R3) {t : ℝ} (ht : 0 < t) :
    kirchhoffPressure f z t = sphereMean f z t + ballV (Δ f) z t / t := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have h := hasDerivAt_mul_sphereMean hf1 hcs z t
  have h2 := (hasDerivAt_id' t).mul (hasDerivAt_sphereMean hf1 hcs z t)
  rw [h.unique h2, ← sq_mul_sphereMeanD hf hcs z ht.le, sphereMeanD]
  field_simp

/-- The indicator of the ball `B(0, t)`. -/
noncomputable def ballInd (t : ℝ) : R3 → ℝ := (ball (0 : R3) t).indicator fun _ => 1

theorem ballV_eq_conv {g : R3 → ℝ} (hg : Continuous g) {t : ℝ} (ht : 0 < t) :
    (fun z => ballV g z t) = (ballInd t ⋆ₗ g) := by
  funext z
  rw [ballV, ← integral_ball_eq hg z ht, convolution_def,
    ← integral_sub_left_eq_self _ (μ := volume) z]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hiff : z - s ∈ ball z t ↔ s ∈ ball (0 : R3) t := by
    rw [mem_ball_iff_norm, mem_ball_zero_iff, sub_sub_cancel_left, norm_neg]
  by_cases hs : s ∈ ball (0 : R3) t
  · rw [indicator_of_mem (hiff.2 hs), ballInd, indicator_of_mem hs, one_mul]
  · rw [indicator_of_notMem (fun h => hs (hiff.1 h)), ballInd, indicator_of_notMem hs, zero_mul]

theorem locallyIntegrable_ballIndicator (t : ℝ) : LocallyIntegrable (ballInd t) :=
  (locallyIntegrable_const (1 : ℝ)).indicator measurableSet_ball

theorem laplacian_ballV {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) (hcs : HasCompactSupport g) {t : ℝ}
    (ht : 0 < t) (x : R3) : Δ (fun z => ballV g z t) x = ballV (Δ g) x t := by
  rw [ballV_eq_conv hg.continuous ht,
    laplacian_convolution_right hcs (locallyIntegrable_ballIndicator t) hg x,
    ← ballV_eq_conv (continuous_laplacian hg) ht]

theorem contDiff_ballV {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) (hcs : HasCompactSupport g) {t : ℝ}
    (ht : 0 < t) : ContDiff ℝ 2 (fun z => ballV g z t) := by
  rw [ballV_eq_conv hg.continuous ht]
  exact hcs.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (locallyIntegrable_ballIndicator t) hg

theorem contDiff_sphereMean {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f)
    (t : ℝ) : ContDiff ℝ 2 (fun z => sphereMean f z t) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hcdd : Continuous (fderiv ℝ (fderiv ℝ f)) := hdf.continuous_fderiv one_ne_zero
  change ContDiff ℝ (((1 : ℕ) : WithTop ℕ∞) + 1) _
  rw [contDiff_succ_iff_hasFDerivAt]
  refine ⟨fun z => ∫ ω : sphere (0 : R3) 1, fderiv ℝ f (z + t • (ω : R3))
    ∂((volume : Measure R3).toSphere), ?_, fun z => hasFDerivAt_sphere_integral hf1 hcs t z⟩
  change ContDiff ℝ (((0 : ℕ) : WithTop ℕ∞) + 1) _
  rw [contDiff_succ_iff_hasFDerivAt]
  refine ⟨fun z => ∫ ω : sphere (0 : R3) 1, fderiv ℝ (fderiv ℝ f) (z + t • (ω : R3))
    ∂((volume : Measure R3).toSphere), ?_,
    fun z => hasFDerivAt_sphere_integral hdf (hcs.fderiv ℝ) t z⟩
  rw [Nat.cast_zero, contDiff_zero]
  have := continuous_parametric_integral_of_continuous (μ := (volume : Measure R3).toSphere)
    (f := fun (z : R3) (ω : sphere (0 : R3) 1) => fderiv ℝ (fderiv ℝ f) (z + t • (ω : R3)))
    (by fun_prop) isCompact_univ
  simpa [Measure.restrict_univ] using this

/-- **The space half of the wave equation for the pressure**: in `ℝ³`, for `f ∈ C⁴_c` and
`t > 0`, `Δₓ p[f](x, t) = p[Δ f](x, t)`. -/
theorem laplacian_kirchhoffPressure {f : R3 → ℝ} (hf : ContDiff ℝ 4 f) (hcs : HasCompactSupport f)
    {t : ℝ} (ht : 0 < t) (x : R3) :
    Δ (fun z => kirchhoffPressure f z t) x = kirchhoffPressure (Δ f) x t := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hΔ : ContDiff ℝ 2 (Δ f) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    have hi : ContDiff ℝ 2 (iteratedFDeriv ℝ 2 f) := hf.iteratedFDeriv_right (by norm_num)
    refine ContDiff.sum fun i _ => ?_
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => R3) ℝ _).contDiff.comp hi
  have hΔc := hasCompactSupport_laplacian hcs
  have heq : (fun z => kirchhoffPressure f z t) =
      (fun z => sphereMean f z t) + t⁻¹ • fun z => ballV (Δ f) z t := by
    funext z
    rw [kirchhoffPressure_eq hf2 hcs z ht, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have h1 : ContDiffAt ℝ 2 (fun z => sphereMean f z t) x :=
    (contDiff_sphereMean hf2 hcs t).contDiffAt
  have h2 : ContDiffAt ℝ 2 (t⁻¹ • fun z => ballV (Δ f) z t) x :=
    (contDiff_ballV hΔ hΔc ht).contDiffAt.const_smul t⁻¹
  rw [heq, h1.laplacian_add h2,
    InnerProductSpace.laplacian_smul _ (contDiff_ballV hΔ hΔc ht).contDiffAt,
    laplacian_sphereMean hf2 hcs, laplacian_ballV hΔ hΔc ht, kirchhoffPressure_eq hΔ hΔc x ht,
    smul_eq_mul, div_eq_inv_mul]

/-- **The wave equation for the photoacoustic pressure in `ℝ³`**: for `f ∈ C⁴_c` and `t > 0`,
`∂ₜ² p[f](x, t) = Δₓ p[f](x, t)`. -/
theorem kirchhoffPressure_wave {f : R3 → ℝ} (hf : ContDiff ℝ 4 f) (hcs : HasCompactSupport f)
    (x : R3) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (kirchhoffPressure f x)) t = Δ (fun z => kirchhoffPressure f z t) x := by
  rw [deriv_deriv_kirchhoffPressure_three finrank_R3 (hf.of_le (by norm_num)) hcs x ht,
    laplacian_kirchhoffPressure hf hcs ht x]

/-- `∫_{S²} ⟨v, ω⟩ dω = 0`. -/
theorem integral_inner_sphere (v : R3) :
    ∫ ω : sphere (0 : R3) 1, inner ℝ v (ω : R3) ∂((volume : Measure R3).toSphere) = 0 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  have h := archimedes_cont (φ := fun s => s) continuous_id _ hu
  simp only [integral_id, inner_smul_left, RCLike.conj_to_real] at h
  rw [integral_const_mul] at h
  have h' : ‖v‖⁻¹ * ∫ ω : sphere (0 : R3) 1, inner ℝ v (ω : R3) ∂((volume : Measure R3).toSphere)
      = 0 := by rw [h]; norm_num
  exact (mul_eq_zero.1 h').resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hv))

/-- **Initial velocity of the pressure**: `∂ₜ p[f](x, 0) = 0` (with `p(x, 0) = 4π f(x)`). -/
theorem deriv_kirchhoffPressure_zero {f : R3 → ℝ} (hf : ContDiff ℝ 2 f)
    (hcs : HasCompactSupport f) (x : R3) : deriv (kirchhoffPressure f x) 0 = 0 := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hp : kirchhoffPressure f x = fun s => sphereMean f x s + s * sphereMeanD f x s := by
    funext s
    have h := hasDerivAt_mul_sphereMean hf1 hcs x s
    have h2 := (hasDerivAt_id' s).mul (hasDerivAt_sphereMean hf1 hcs x s)
    rw [h.unique h2, one_mul]
    rfl
  have hd := (hasDerivAt_sphereMean hf1 hcs x 0).add
    ((hasDerivAt_id' (0 : ℝ)).mul (hasDerivAt_sphereMeanD hf hcs x 0))
  rw [hp, show (fun s => sphereMean f x s + s * sphereMeanD f x s) =
    sphereMean f x + (fun x => x) * sphereMeanD f x from rfl, hd.deriv]
  change sphereMeanD f x 0 + (1 * sphereMeanD f x 0 + 0 * sphereMeanDD f x 0) = 0
  have h0 : sphereMeanD f x 0 = 0 := by
    simp only [sphereMeanD, zero_smul, add_zero]
    have := integral_inner_sphere ((InnerProductSpace.toDual ℝ R3).symm (fderiv ℝ f x))
    simpa [InnerProductSpace.toDual_symm_apply] using this
  rw [h0]
  ring

end MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree
