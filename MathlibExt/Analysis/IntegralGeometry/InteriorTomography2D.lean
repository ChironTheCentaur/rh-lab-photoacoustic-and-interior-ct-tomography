/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.RadonTransform
public import MathlibExt.MeasureTheory.Measure.ParamSmooth
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The interior problem of planar X-ray tomography is not uniquely solvable

Write `R` for the planar Radon transform `radon` of
`MathlibExt.Analysis.RadonTransformWanted.Analysis.RadonTransform`:
`R f (p, θ) = ∫ f (p cos θ - t sin θ, p sin θ + t cos θ) dt` is the integral of `f` over the
line at signed distance `p` from the origin with unit normal `(cos θ, sin θ)`.

In the *interior problem* (region-of-interest tomography) an object supported in the unit disc
is measured only along the lines that meet a smaller disc `|x| < a` (the region of interest), so
the data are `R f (p, θ)` for `|p| < a` only. This module proves that these data do **not**
determine `f` on the region of interest, by an explicit smooth counterexample.

## Main results

* `integral_sq_add_sq`: `∫_{ℝ²} Φ (y₁² + y₂²) dy = π ∫_{u > 0} Φ u du` for every `Φ`
  (polar coordinates; both sides are `0` when the integrand is not integrable).
* `radon_radial`: for a radial profile `R (x ↦ Φ (x₁² + x₂²)) (p, θ) = ∫ Φ (p² + t²) dt`.
* `radon_interiorKernel`: for the bump `H = interiorBump a` (smooth, `0 ≤ H`, supported in
  `(a², 1)`) the function `f = interiorKernel a`,
  `f x = -(1/π) ∫ H' (x₁² + x₂² + w²) dw`, has the closed-form Radon transform
  `R f (p, θ) = H (p²)` for all `p, θ`.
* `interior_problem_nonuniqueness`: for `0 < a < 1` there is a smooth `f : ℝ² → ℂ`, vanishing
  outside the closed unit disc, with `f 0 ≠ 0` and `R f (p, θ) = 0` for every `|p| < a` and every
  `θ`. Hence `f` and `0` have the same interior data but differ at the centre of the region of
  interest (`interior_problem_not_injective`).

## Route

The counterexample is the projection to the plane of the three-dimensional radial function
`H' (|x|² + w²)`. Its Radon transform is a two-dimensional integral of `H' (p² + |y|²)`, which
polar coordinates turn into `π ∫_{u>0} H' (p² + u) du = -π H (p²)`. Non-vanishing at the centre
comes from the identity `d/dw (H (w²)/w) = 2 H' (w²) - H (w²)/w²`, which gives
`∫ H' (w²) dw = (1/2) ∫ H (w²)/w² dw > 0`.

## References

* F. Natterer, *The Mathematics of Computerized Tomography*, Wiley/Teubner 1986, §VI.4
  (the interior problem is not uniquely solvable).
* M. Courdurier, F. Noo, M. Defrise, H. Kudo, *Solving the interior problem of computed
  tomography using a priori knowledge*, Inverse Problems 24 (2008) 065001: the null space of the
  interior problem consists of non-zero functions.

The proof here is our own write-up of the radial construction.

## Scope

Only the non-uniqueness half of the interior problem is proved here. Uniqueness under a priori
knowledge of `f` on a subregion (Kudo–Courdurier–Noo–Defrise) is not proved. Helgason's support
theorem is proved separately, in `MathlibExt.Analysis.IntegralGeometry.HelgasonSupport2D`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.IntegralGeometry.InteriorTomography2D

open MeasureTheory Set Filter Topology Real
open scoped ContDiff
open MathlibExt.Analysis.RadonTransformWanted.Analysis.RadonTransform

/-! ### Polar coordinates for radial integrands -/

/-- `∫_{r > 0} r Φ (r²) dr = (1/2) ∫_{u > 0} Φ u du`. -/
theorem integral_Ioi_mul_sq (Φ : ℝ → ℝ) :
    ∫ r in Ioi (0 : ℝ), r * Φ (r ^ 2) = (1 / 2) * ∫ u in Ioi (0 : ℝ), Φ u := by
  have h := integral_comp_rpow_Ioi_of_pos (g := Φ) (p := (2 : ℝ)) two_pos
  rw [← h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  have h1 : r ^ ((2 : ℝ) - 1) = r := by norm_num
  have h2 : r ^ (2 : ℝ) = r ^ 2 := by norm_num
  simp only [smul_eq_mul, h1, h2]
  ring

/-- **Polar coordinates for radial integrands on the plane.**
`∫_{ℝ²} Φ (y₁² + y₂²) dy = π ∫_{u > 0} Φ u du`. -/
theorem integral_sq_add_sq (Φ : ℝ → ℝ) :
    ∫ y : ℝ × ℝ, Φ (y.1 ^ 2 + y.2 ^ 2) = π * ∫ u in Ioi (0 : ℝ), Φ u := by
  rw [← integral_comp_polarCoord_symm]
  have hsymm : ∀ p : ℝ × ℝ,
      (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
    intro p
    simp only [polarCoord_symm_apply]
    have := Real.sin_sq_add_cos_sq p.2
    linear_combination p.1 ^ 2 * this
  simp_rw [hsymm, smul_eq_mul]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [htarget, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have := integral_prod_mul (μ := volume.restrict (Ioi (0 : ℝ)))
    (ν := volume.restrict (Ioo (-π) π)) (fun r : ℝ => r * Φ (r ^ 2)) (fun _ : ℝ => (1 : ℝ))
  simp only [mul_one] at this
  rw [this, integral_Ioi_mul_sq]
  simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
    Real.volume_real_Ioo, smul_eq_mul, mul_one]
  rw [max_eq_left (by linarith [Real.pi_pos])]
  ring

/-- The two coordinates of a point on the line `(p, θ)` with arc-length parameter `t`. -/
theorem line_sq (p θ t : ℝ) :
    (p * Real.cos θ - t * Real.sin θ) ^ 2 + (p * Real.sin θ + t * Real.cos θ) ^ 2 =
      p ^ 2 + t ^ 2 := by
  have := Real.sin_sq_add_cos_sq θ
  linear_combination (p ^ 2 + t ^ 2) * this

/-- The Radon transform of a radial function `x ↦ Φ (x₁² + x₂²)`. -/
theorem radon_radial (Φ : ℝ → ℂ) (p θ : ℝ) :
    radon (fun x => Φ (x.1 ^ 2 + x.2 ^ 2)) (p, θ) = ∫ t : ℝ, Φ (p ^ 2 + t ^ 2) := by
  simp only [radon, line_sq]

/-! ### The bump and the kernel function -/

/-- The bump `H` on the line: smooth, `0 ≤ H ≤ 1`, supported in `(a², 1)` and equal to `1`
near the midpoint of that interval. -/
noncomputable def interiorBumpData {a : ℝ} (ha1 : a < 1) (ha0 : 0 < a) :
    ContDiffBump (((a ^ 2 + 1) / 2 : ℝ)) where
  rIn := (1 - a ^ 2) / 4
  rOut := (1 - a ^ 2) / 2
  rIn_pos := by nlinarith
  rIn_lt_rOut := by nlinarith

variable {a : ℝ}

/-- The profile `H := interiorBump`. -/
noncomputable def interiorBump (ha1 : a < 1) (ha0 : 0 < a) : ℝ → ℝ :=
  ⇑(interiorBumpData ha1 ha0)

section Bump

variable (ha1 : a < 1) (ha0 : 0 < a)

theorem interiorBump_contDiff : ContDiff ℝ ∞ (interiorBump ha1 ha0) :=
  (interiorBumpData ha1 ha0).contDiff

theorem interiorBump_nonneg (z : ℝ) : 0 ≤ interiorBump ha1 ha0 z :=
  (interiorBumpData ha1 ha0).nonneg

theorem interiorBump_eq_zero {z : ℝ} (hz : z ≤ a ^ 2 ∨ 1 ≤ z) : interiorBump ha1 ha0 z = 0 := by
  apply (interiorBumpData ha1 ha0).zero_of_le_dist
  change (1 - a ^ 2) / 2 ≤ dist z ((a ^ 2 + 1) / 2)
  rw [Real.dist_eq]
  have ha2 : a ^ 2 < 1 := by nlinarith
  rcases hz with hz | hz
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by nlinarith)]; linarith

theorem interiorBump_eq_one {z : ℝ} (hz : |z - (a ^ 2 + 1) / 2| ≤ (1 - a ^ 2) / 4) :
    interiorBump ha1 ha0 z = 1 := by
  apply (interiorBumpData ha1 ha0).one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq]
  exact hz

theorem interiorBump_eventually_zero {z : ℝ} (hz : z < a ^ 2 ∨ 1 < z) :
    interiorBump ha1 ha0 =ᶠ[𝓝 z] fun _ => 0 := by
  rcases hz with hz | hz
  · filter_upwards [Iio_mem_nhds hz] with y hy
    exact interiorBump_eq_zero ha1 ha0 (Or.inl (le_of_lt hy))
  · filter_upwards [Ioi_mem_nhds hz] with y hy
    exact interiorBump_eq_zero ha1 ha0 (Or.inr (le_of_lt hy))

theorem deriv_interiorBump_eq_zero {z : ℝ} (hz : z < a ^ 2 ∨ 1 < z) :
    deriv (interiorBump ha1 ha0) z = 0 := by
  rw [(interiorBump_eventually_zero ha1 ha0 hz).deriv_eq]
  simp

theorem interiorBump_differentiable : Differentiable ℝ (interiorBump ha1 ha0) :=
  (interiorBump_contDiff ha1 ha0).differentiable (by simp)

theorem continuous_deriv_interiorBump : Continuous (deriv (interiorBump ha1 ha0)) :=
  (interiorBump_contDiff ha1 ha0).continuous_deriv (by simp)

theorem contDiff_deriv_interiorBump : ContDiff ℝ ∞ (deriv (interiorBump ha1 ha0)) :=
  (contDiff_infty_iff_deriv.mp (interiorBump_contDiff ha1 ha0)).2

end Bump

/-- **The interior-problem kernel function.**
`interiorKernelReal a x = -(1/π) ∫ H' (x₁² + x₂² + w²) dw` for the bump `H = interiorBump`. -/
noncomputable def interiorKernelReal (ha1 : a < 1) (ha0 : 0 < a) (x : ℝ × ℝ) : ℝ :=
  -(1 / π) * ∫ w : ℝ, deriv (interiorBump ha1 ha0) (x.1 ^ 2 + x.2 ^ 2 + w ^ 2)

/-- The complex-valued kernel function, the input of `radon`. -/
noncomputable def interiorKernel (ha1 : a < 1) (ha0 : 0 < a) (x : ℝ × ℝ) : ℂ :=
  (interiorKernelReal ha1 ha0 x : ℂ)

section Kernel

variable (ha1 : a < 1) (ha0 : 0 < a)

/-- `w ↦ H' (s + w²)` is integrable. -/
theorem integrable_deriv_interiorBump_add_sq (s : ℝ) :
    Integrable fun w : ℝ => deriv (interiorBump ha1 ha0) (s + w ^ 2) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (continuous_deriv_interiorBump ha1 ha0).comp (by fun_prop)
  · apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (|s| + 1))
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right, not_le, Real.norm_eq_abs] at hw
    apply deriv_interiorBump_eq_zero ha1 ha0
    right
    have h1 : (|s| + 1) ^ 2 < w ^ 2 := by
      rw [← sq_abs w]
      exact pow_lt_pow_left₀ hw (by positivity) two_ne_zero
    nlinarith [neg_abs_le s, abs_nonneg s]

/-- `(t, w) ↦ H' (c + t² + w²)` is integrable on the plane. -/
theorem integrable_deriv_interiorBump_add_sq_add_sq (c : ℝ) :
    Integrable fun y : ℝ × ℝ => deriv (interiorBump ha1 ha0) (c + (y.1 ^ 2 + y.2 ^ 2)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (continuous_deriv_interiorBump ha1 ha0).comp (by fun_prop)
  · apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) (|c| + 1))
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, not_le, Prod.norm_def] at hy
    apply deriv_interiorBump_eq_zero ha1 ha0
    right
    have hsq : (|c| + 1) ^ 2 < y.1 ^ 2 + y.2 ^ 2 := by
      rcases lt_max_iff.mp hy with h | h
      · rw [Real.norm_eq_abs] at h
        have := pow_lt_pow_left₀ h (by positivity) two_ne_zero
        rw [sq_abs] at this
        nlinarith [sq_nonneg y.2]
      · rw [Real.norm_eq_abs] at h
        have := pow_lt_pow_left₀ h (by positivity) two_ne_zero
        rw [sq_abs] at this
        nlinarith [sq_nonneg y.1]
    nlinarith [neg_abs_le c, abs_nonneg c]

/-- `∫_{u > 0} H' (c + u) du = -H (c)`. -/
theorem integral_Ioi_deriv_interiorBump (c : ℝ) :
    ∫ u in Ioi (0 : ℝ), deriv (interiorBump ha1 ha0) (c + u) = -interiorBump ha1 ha0 c := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u => interiorBump ha1 ha0 (c + u))
      (deriv (interiorBump ha1 ha0) (c + u)) u := fun u =>
    ((interiorBump_differentiable ha1 ha0) (c + u)).hasDerivAt.comp_const_add c u
  have hint : IntegrableOn (fun u => deriv (interiorBump ha1 ha0) (c + u)) (Ioi 0) := by
    have := (integrable_deriv_interiorBump_add_sq ha1 ha0 c)
    apply Integrable.integrableOn
    apply Continuous.integrable_of_hasCompactSupport
    · exact (continuous_deriv_interiorBump ha1 ha0).comp (by fun_prop)
    · apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (|c| + 2))
      intro u hu
      rw [Metric.mem_closedBall, dist_zero_right, not_le, Real.norm_eq_abs] at hu
      apply deriv_interiorBump_eq_zero ha1 ha0
      rcases lt_abs.mp hu with h | h
      · right; linarith [neg_abs_le c]
      · left; nlinarith [le_abs_self c, sq_nonneg a, ha1]
  have hlim : Tendsto (fun u => interiorBump ha1 ha0 (c + u)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 - c)] with u hu
    exact (interiorBump_eq_zero ha1 ha0 (Or.inr (by linarith))).symm
  rw [integral_Ioi_of_hasDerivAt_of_tendsto
    (hd 0).continuousAt.continuousWithinAt (fun u _ => hd u) hint hlim]
  simp

/-- **Closed form of the data.** The Radon transform of the kernel function is
`R f (p, θ) = H (p²)`. -/
theorem radon_interiorKernel (p θ : ℝ) :
    radon (interiorKernel ha1 ha0) (p, θ) = (interiorBump ha1 ha0 (p ^ 2) : ℂ) := by
  have hrad : radon (interiorKernel ha1 ha0) (p, θ) = ∫ t : ℝ,
      (((-(1 / π) * ∫ w : ℝ, deriv (interiorBump ha1 ha0) (p ^ 2 + t ^ 2 + w ^ 2)) : ℝ) : ℂ) :=
    radon_radial (fun s : ℝ =>
      (((-(1 / π) * ∫ w : ℝ, deriv (interiorBump ha1 ha0) (s + w ^ 2)) : ℝ) : ℂ)) p θ
  rw [hrad, integral_complex_ofReal]
  congr 1
  rw [integral_const_mul]
  have hfub : ∫ t : ℝ, ∫ w : ℝ, deriv (interiorBump ha1 ha0) (p ^ 2 + t ^ 2 + w ^ 2) =
      ∫ y : ℝ × ℝ, deriv (interiorBump ha1 ha0) (p ^ 2 + (y.1 ^ 2 + y.2 ^ 2)) := by
    rw [Measure.volume_eq_prod, integral_prod _
      (by simpa [Measure.volume_eq_prod] using
        integrable_deriv_interiorBump_add_sq_add_sq ha1 ha0 (p ^ 2))]
    simp only [add_assoc]
  rw [hfub, integral_sq_add_sq (fun u => deriv (interiorBump ha1 ha0) (p ^ 2 + u)),
    integral_Ioi_deriv_interiorBump]
  field_simp [Real.pi_ne_zero]

/-- The kernel function vanishes outside the open unit disc. -/
theorem interiorKernel_eq_zero {x : ℝ × ℝ} (hx : 1 < x.1 ^ 2 + x.2 ^ 2) :
    interiorKernel ha1 ha0 x = 0 := by
  have : ∀ w : ℝ, deriv (interiorBump ha1 ha0) (x.1 ^ 2 + x.2 ^ 2 + w ^ 2) = 0 := fun w =>
    deriv_interiorBump_eq_zero ha1 ha0 (Or.inr (by nlinarith [sq_nonneg w]))
  simp [interiorKernel, interiorKernelReal, this]

/-- A bump on the line equal to `1` on `[-2, 2]` and supported in `(-3, 3)`. -/
noncomputable def cutoff3 : ContDiffBump (0 : ℝ) where
  rIn := 2
  rOut := 3
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

theorem cutoff3_eq_one {w : ℝ} (hw : |w| ≤ 2) : cutoff3 w = 1 :=
  cutoff3.one_of_mem_closedBall (by
    change dist w 0 ≤ (2 : ℝ)
    rwa [Real.dist_eq, sub_zero])

/-- The kernel function is smooth. -/
theorem contDiff_interiorKernelReal : ContDiff ℝ ∞ (interiorKernelReal ha1 ha0) := by
  let Ψ : ℝ × (ℝ × ℝ) → ℝ := fun q =>
    cutoff3 q.1 * deriv (interiorBump ha1 ha0) (q.2.1 ^ 2 + q.2.2 ^ 2 + q.1)
  have hΨ : ContDiff ℝ ∞ Ψ := by
    apply ContDiff.mul
    · exact cutoff3.contDiff.comp contDiff_fst
    · exact (contDiff_deriv_interiorBump ha1 ha0).comp (by fun_prop)
  have hΨc : HasCompactSupport Ψ := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × (ℝ × ℝ)) 3)
    intro q hq
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hq
    simp only [Ψ]
    by_cases h1 : 3 ≤ |q.1|
    · rw [cutoff3.zero_of_le_dist (by change (3 : ℝ) ≤ dist q.1 0; simpa [Real.dist_eq] using h1),
        zero_mul]
    · push Not at h1
      have hq2 : 3 < ‖q.2‖ := by
        rw [Prod.norm_def] at hq
        rcases lt_max_iff.mp hq with h | h
        · rw [Real.norm_eq_abs] at h; linarith
        · exact h
      have hsq : 9 < q.2.1 ^ 2 + q.2.2 ^ 2 := by
        rw [Prod.norm_def] at hq2
        rcases lt_max_iff.mp hq2 with h | h
        · rw [Real.norm_eq_abs] at h
          have := pow_lt_pow_left₀ h (by norm_num) two_ne_zero
          rw [sq_abs] at this
          nlinarith [sq_nonneg q.2.2]
        · rw [Real.norm_eq_abs] at h
          have := pow_lt_pow_left₀ h (by norm_num) two_ne_zero
          rw [sq_abs] at this
          nlinarith [sq_nonneg q.2.1]
      have : -3 < q.1 := (abs_lt.mp h1).1
      rw [deriv_interiorBump_eq_zero ha1 ha0 (Or.inr (by linarith)), mul_zero]
  have hmain := contDiff_integral_smul_comp_of_contDiff_of_hasCompactSupport (volume : Measure ℝ)
    (fun w : ℝ => w ^ 2) (by fun_prop) (fun w => cutoff3 w) cutoff3.continuous
    cutoff3.hasCompactSupport Ψ hΨ hΨc
  have heq : interiorKernelReal ha1 ha0 = fun x =>
      -(1 / π) * ∫ w : ℝ, cutoff3 w • Ψ (w ^ 2, x) := by
    funext x
    simp only [interiorKernelReal]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [Ψ, smul_eq_mul]
    by_cases hw : deriv (interiorBump ha1 ha0) (x.1 ^ 2 + x.2 ^ 2 + w ^ 2) = 0
    · simp [hw]
    · have hle : x.1 ^ 2 + x.2 ^ 2 + w ^ 2 ≤ 1 := by
        by_contra h
        exact hw (deriv_interiorBump_eq_zero ha1 ha0 (Or.inr (lt_of_not_ge h)))
      have hw2 : w ^ 2 ≤ 1 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
      have habs : |w| ≤ 1 := by
        rw [← sq_le_one_iff_abs_le_one]; exact hw2
      rw [cutoff3_eq_one (by linarith),
        cutoff3_eq_one (by rw [abs_of_nonneg (sq_nonneg w)]; linarith)]
      ring
  rw [heq]
  exact contDiff_const.mul hmain

theorem contDiff_interiorKernel : ContDiff ℝ ∞ (interiorKernel ha1 ha0) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_interiorKernelReal ha1 ha0)

/-- `g w = H (w²)/w`, whose derivative is `2 H' (w²) - H (w²)/w²`. -/
theorem hasDerivAt_bump_sq_div (w : ℝ) :
    HasDerivAt (fun w => interiorBump ha1 ha0 (w ^ 2) / w)
      (2 * deriv (interiorBump ha1 ha0) (w ^ 2) - interiorBump ha1 ha0 (w ^ 2) / w ^ 2) w := by
  rcases eq_or_ne w 0 with rfl | hw
  · have hz : (fun w => interiorBump ha1 ha0 (w ^ 2) / w) =ᶠ[𝓝 0] fun _ => 0 := by
      have : Ioo (-a) a ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) ha0
      filter_upwards [this] with y hy
      rw [interiorBump_eq_zero ha1 ha0 (Or.inl ?_), zero_div]
      have : |y| < a := abs_lt.mpr hy
      have := sq_lt_sq' (by linarith [abs_lt.mp this]) (abs_lt.mp this).2
      exact le_of_lt (by simpa using this)
    have h0 : deriv (interiorBump ha1 ha0) ((0 : ℝ) ^ 2) = 0 :=
      deriv_interiorBump_eq_zero ha1 ha0 (Or.inl (by
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity))
    rw [h0]
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
      sub_zero]
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hz
  · have hH : HasDerivAt (fun w => interiorBump ha1 ha0 (w ^ 2))
        (deriv (interiorBump ha1 ha0) (w ^ 2) * (2 * w)) w := by
      have := ((interiorBump_differentiable ha1 ha0) (w ^ 2)).hasDerivAt.comp w
        ((hasDerivAt_pow 2 w))
      simpa [Function.comp_def] using this
    have := hH.div (hasDerivAt_id' w) hw
    convert this using 1
    field_simp

/-- `w ↦ H (w²)/w²` is continuous. -/
theorem continuous_bump_sq_div_sq :
    Continuous fun w : ℝ => interiorBump ha1 ha0 (w ^ 2) / w ^ 2 := by
  rw [continuous_iff_continuousAt]
  intro w
  rcases eq_or_ne w 0 with rfl | hw
  · have hz : (fun w : ℝ => interiorBump ha1 ha0 (w ^ 2) / w ^ 2) =ᶠ[𝓝 0] fun _ => 0 := by
      have : Ioo (-a) a ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) ha0
      filter_upwards [this] with y hy
      rw [interiorBump_eq_zero ha1 ha0 (Or.inl ?_), zero_div]
      have : |y| < a := abs_lt.mpr hy
      have := sq_lt_sq' (by linarith [abs_lt.mp this]) (abs_lt.mp this).2
      exact le_of_lt (by simpa using this)
    exact (continuousAt_congr hz).mpr continuousAt_const
  · exact ((interiorBump_contDiff ha1 ha0).continuous.comp (continuous_pow 2)).continuousAt.div
      (continuous_pow 2).continuousAt (pow_ne_zero 2 hw)

/-- `∫ H' (w²) dw > 0`. -/
theorem integral_deriv_interiorBump_sq_pos :
    0 < ∫ w : ℝ, deriv (interiorBump ha1 ha0) (w ^ 2) := by
  set H := interiorBump ha1 ha0
  set q : ℝ → ℝ := fun w => H (w ^ 2) / w ^ 2
  have hcd : Continuous fun w : ℝ => deriv H (w ^ 2) :=
    (continuous_deriv_interiorBump ha1 ha0).comp (continuous_pow 2)
  have hq : Continuous q := continuous_bump_sq_div_sq ha1 ha0
  have h2c : Continuous fun w : ℝ => 2 * deriv H (w ^ 2) := continuous_const.mul hcd
  have hD : Continuous fun w : ℝ => 2 * deriv H (w ^ 2) - q w := h2c.sub hq
  -- reduce to `[-2, 2]`
  have hR : ∫ w : ℝ, deriv H (w ^ 2) = ∫ w in (-2 : ℝ)..2, deriv H (w ^ 2) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro w hw
    apply deriv_interiorBump_eq_zero ha1 ha0
    right
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hw
    rcases hw with hw | hw <;> nlinarith
  -- FTC for `H (w²)/w`
  have hftc : ∫ w in (-2 : ℝ)..2, (2 * deriv H (w ^ 2) - q w) =
      H (2 ^ 2) / 2 - H ((-2) ^ 2) / (-2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun w _ => hasDerivAt_bump_sq_div ha1 ha0 w)
      (hD.intervalIntegrable _ _)
  have h4 : H (2 ^ 2) = 0 := interiorBump_eq_zero ha1 ha0 (Or.inr (by norm_num))
  have h4' : H ((-2) ^ 2) = 0 := interiorBump_eq_zero ha1 ha0 (Or.inr (by norm_num))
  rw [h4, h4', zero_div, zero_div, sub_zero,
    intervalIntegral.integral_sub (h2c.intervalIntegrable _ _) (hq.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, sub_eq_zero] at hftc
  -- positivity of `∫ q`
  set w1 := Real.sqrt ((a ^ 2 + 1) / 2 - (1 - a ^ 2) / 4)
  set w2 := Real.sqrt ((a ^ 2 + 1) / 2 + (1 - a ^ 2) / 4)
  have hw1pos : 0 < w1 := Real.sqrt_pos.mpr (by nlinarith)
  have hw12 : w1 < w2 := Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  have hw2 : w2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith
  have hqnn : ∀ w, 0 ≤ q w := fun w =>
    div_nonneg (interiorBump_nonneg ha1 ha0 _) (sq_nonneg w)
  have hpos : 0 < ∫ w in w1..w2, q w := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hq.intervalIntegrable _ _) _ hw12
    intro w hw
    have hwpos : 0 < w := lt_trans hw1pos hw.1
    have hsq1 : w1 ^ 2 < w ^ 2 := pow_lt_pow_left₀ hw.1 hw1pos.le two_ne_zero
    have hsq2 : w ^ 2 < w2 ^ 2 := pow_lt_pow_left₀ hw.2 hwpos.le two_ne_zero
    rw [Real.sq_sqrt (by nlinarith)] at hsq1 hsq2
    have hone : H (w ^ 2) = 1 := by
      apply interiorBump_eq_one ha1 ha0
      rw [abs_le]; constructor <;> linarith
    simp only [q, hone]
    positivity
  have hmono : ∫ w in w1..w2, q w ≤ ∫ w in (-2 : ℝ)..2, q w :=
    intervalIntegral.integral_mono_interval (by linarith) hw12.le hw2
      (Eventually.of_forall hqnn) (hq.intervalIntegrable _ _)
  rw [hR]
  nlinarith

/-- The kernel function is non-zero at the centre of the region of interest. -/
theorem interiorKernel_zero_ne : interiorKernel ha1 ha0 (0, 0) ≠ 0 := by
  have hpos := integral_deriv_interiorBump_sq_pos ha1 ha0
  simp only [interiorKernel, interiorKernelReal, ne_eq, Complex.ofReal_eq_zero, mul_eq_zero,
    neg_eq_zero, one_div, inv_eq_zero, Real.pi_ne_zero, false_or]
  norm_num
  exact hpos.ne'

end Kernel

/-- **The interior problem is not uniquely solvable.** For `0 < a < 1` there is a smooth
`f : ℝ² → ℂ`, vanishing outside the closed unit disc, which is non-zero at the origin while its
integral over every line meeting the open disc of radius `a` (i.e. `R f (p, θ)` for `|p| < a`)
vanishes. -/
theorem interior_problem_nonuniqueness (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ f : ℝ × ℝ → ℂ, ContDiff ℝ ∞ f ∧ (∀ x : ℝ × ℝ, 1 < x.1 ^ 2 + x.2 ^ 2 → f x = 0) ∧
      f (0, 0) ≠ 0 ∧ ∀ p θ : ℝ, |p| < a → radon f (p, θ) = 0 := by
  refine ⟨interiorKernel ha1 ha0, contDiff_interiorKernel ha1 ha0,
    fun x hx => interiorKernel_eq_zero ha1 ha0 hx, interiorKernel_zero_ne ha1 ha0,
    fun p θ hp => ?_⟩
  rw [radon_interiorKernel, interiorBump_eq_zero ha1 ha0 (Or.inl ?_), Complex.ofReal_zero]
  rw [← sq_abs p]
  exact pow_le_pow_left₀ (abs_nonneg p) hp.le 2

/-- **Interior data do not determine the object on the region of interest.** For `0 < a < 1`
there are two smooth functions vanishing outside the closed unit disc, with equal Radon
transforms on every line meeting the disc of radius `a`, which differ at the origin. -/
theorem interior_problem_not_injective (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ f g : ℝ × ℝ → ℂ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
      (∀ x : ℝ × ℝ, 1 < x.1 ^ 2 + x.2 ^ 2 → f x = 0 ∧ g x = 0) ∧
      (∀ p θ : ℝ, |p| < a → radon f (p, θ) = radon g (p, θ)) ∧ f (0, 0) ≠ g (0, 0) := by
  obtain ⟨f, hf, hsupp, h0, hdata⟩ := interior_problem_nonuniqueness ha0 ha1
  refine ⟨f, 0, hf, contDiff_const, fun x hx => ⟨hsupp x hx, rfl⟩, fun p θ hp => ?_, h0⟩
  rw [hdata p θ hp]
  simp [radon]

end MathlibExt.Analysis.IntegralGeometry.InteriorTomography2D
