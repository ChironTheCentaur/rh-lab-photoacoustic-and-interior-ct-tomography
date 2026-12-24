/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.IntegralGeometry.HelgasonSupport2D
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Interior tomography is unique once the object is known on an inner subregion

For `f : ℝ × ℝ → ℂ` with `radon f (p, θ) = ∫ f (p cos θ - t sin θ, p sin θ + t cos θ) dt`, we prove
`interior_recovery_known_subregion`: let `f, g` be smooth with compact support, `D` the open disc
of radius `a > 0` about `c`, and `Ω ⊆ D` open and nonempty. If `radon f = radon g` on every line
meeting `D` and `f = g` on `Ω`, then `f = g` on `D`.

Without the a priori knowledge on `Ω` the conclusion fails: interior data alone do not determine
`f` on `D` (`InteriorTomography2D.interior_problem_not_injective`).

## Source and scope

The theorem is due to H. Kudo, M. Courdurier, F. Noo and M. Defrise, *Tiny a priori knowledge
solves the interior problem in computed tomography*, Phys. Med. Biol. 53 (2008) 2207-2231, and
M. Courdurier, F. Noo, M. Defrise and H. Kudo, *Solving the interior problem of computed
tomography using a priori knowledge*, Inverse Problems 24 (2008) 065001. The latter treats a
continuously differentiable attenuation with known compact support, data on all lines meeting a
disc-shaped field of view, and values known on a subregion of it, and concludes uniqueness on the
whole plane. Our statement is weaker on two counts: `f` and `g` are smooth (not only `C¹`), and the
conclusion is on the disc `D` only.

The proof is our own and differs from the papers' route (truncated Hilbert transform along chords
and its analytic continuation):

1. **one-dimensional kernel identity** (`integral_Ioi_mul_fourier1`): for `g` continuous with
   compact support vanishing on `(-δ, δ)`, `∫_{r > 0} r ĝ(r) dr = -(1 / 4π²) ∫ g(q) q⁻² dq`, by
   damping with `e^{-ε r}`, Fubini, `∫_{r>0} r e^{-(ε + 2π i q) r} dr = (ε + 2π i q)⁻²`
   (`integral_Ioi_mul_cexp_neg`) and dominated convergence;
2. **pointwise inversion** (`eval_zero_eq`, `eval_eq`, `eval_eq_of_disc`): Fourier inversion at a
   point, polar coordinates and the Fourier slice theorem
   (`radon_can_be_diagonalized_and_pseudo_inverted`) give, wherever every line within `δ` of `x`
   carries zero data, `f x = -(1 / 4π²) ∫_{-π}^{π} ∫ radon f (p, θ) (p - ⟨x, nrm θ⟩)⁻² dp dθ`;
3. **analyticity along lines** (`analyticAt_line`): if the data vanish on lines meeting `D`, the
   kernel only sees lines with `|p - ⟨c, nrm θ⟩| ≥ a`, so replacing `x` by `x₀ + z v` with `z`
   complex and small gives a holomorphic function of `z` (differentiation under both integrals);
   hence `s ↦ f (x₀ + s v)` is real analytic in `D`;
4. **identity theorem** (`eq_zero_of_radon_eq_zero_of_eqOn`): along the segment from a point of `Ω`
   to any point of `D`, the restriction of `f - g` vanishes near one end, hence everywhere.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.IntegralGeometry.InteriorRecoveryKnownSubregion2D

open MeasureTheory Set Filter Topology Real
open scoped ContDiff
open MathlibExt.Analysis.RadonTransformWanted.Analysis.RadonTransform
open MathlibExt.Analysis.IntegralGeometry.HelgasonSupport2D

/-! ### A Laplace integral -/

theorem integrableOn_mul_exp_neg {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun r : ℝ => r * Real.exp (-b * r)) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (by norm_num) one_pos hb
  refine this.congr_fun (fun r _ => ?_) measurableSet_Ioi
  simp

/-- `∫_{r > 0} r e^{-a r} dr = 1 / a²` for `0 < re a`. -/
theorem integral_Ioi_mul_cexp_neg {a : ℂ} (ha : 0 < a.re) :
    ∫ r in Ioi (0 : ℝ), (r : ℂ) * Complex.exp (-(a * r)) = 1 / a ^ 2 := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  set F : ℝ → ℂ := fun r => -((r : ℂ) / a + 1 / a ^ 2) * Complex.exp (-(a * r))
  have hderiv : ∀ r : ℝ, HasDerivAt F ((r : ℂ) * Complex.exp (-(a * r))) r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ => -((r : ℂ) / a + 1 / a ^ 2)) (-(1 / a)) r := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := r)).div_const a).add_const (1 / a ^ 2)
      convert this.neg using 1
      · funext x; simp
      · simp
    have h2 : HasDerivAt (fun r : ℝ => Complex.exp (-(a * r)))
        (Complex.exp (-(a * r)) * (-a)) r := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := r)).const_mul a).neg.cexp
      simpa using this
    convert h1.mul h2 using 1
    field_simp
    ring
  have hnorm : ∀ r : ℝ, ‖(r : ℂ) * Complex.exp (-(a * r))‖ = |r| * Real.exp (-a.re * r) := by
    intro r
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    simp
  have hint : IntegrableOn (fun r : ℝ => (r : ℂ) * Complex.exp (-(a * r))) (Ioi 0) := by
    refine Integrable.mono' (integrableOn_mul_exp_neg ha) ?_ ?_
    · exact (by fun_prop : Continuous fun r : ℝ => (r : ℂ) * Complex.exp (-(a * r)))
        |>.aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
      rw [hnorm, abs_of_pos hr]
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a.re ha
    have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 a.re ha
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : Tendsto (fun r : ℝ => (‖1 / a‖ * r + ‖1 / a ^ 2‖) * Real.exp (-a.re * r))
        atTop (𝓝 0) := by
      have := (h1.const_mul ‖1 / a‖).add (h0.const_mul ‖1 / a ^ 2‖)
      simp only [mul_zero, add_zero, Real.rpow_one, Real.rpow_zero] at this
      refine this.congr' ?_
      filter_upwards with r
      ring
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [eventually_ge_atTop 0] with r hr
    simp only [F, norm_mul, norm_neg, Complex.norm_exp]
    have : (-(a * r)).re = -a.re * r := by simp
    rw [this]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [div_eq_mul_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
      one_div, norm_inv]
    simp [mul_comm]
  have := integral_Ioi_of_hasDerivAt_of_tendsto (f := F) (a := 0)
    (hderiv 0).continuousAt.continuousWithinAt (fun r _ => hderiv r) hint hlim
  rw [this]
  simp [F]

/-! ### The one-dimensional kernel identity -/

theorem norm_phase (p k : ℝ) :
    ‖Complex.exp (-(2 * (π : ℂ) * p * k) * Complex.I)‖ = 1 := by
  have : -(2 * (π : ℂ) * p * k) * Complex.I = ((-(2 * π * p * k) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

/-- `‖ε + 2π q i‖ ≥ 2π |q|`. -/
theorem norm_add_mul_I_ge (ε q : ℝ) :
    2 * π * |q| ≤ ‖(ε : ℂ) + 2 * π * q * Complex.I‖ := by
  have h := Complex.abs_im_le_norm ((ε : ℂ) + 2 * π * q * Complex.I)
  have him : ((ε : ℂ) + 2 * π * q * Complex.I).im = 2 * π * q := by simp
  rw [him, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h
  exact h

/-- **Key one-dimensional identity.** If `g` is continuous with compact support and vanishes on
`(-δ, δ)`, then `∫_{r > 0} r ĝ(r) dr = -(1 / 4π²) ∫ g(q) / q² dq`. This is the statement that
the one-sided multiplier `r ↦ r 1_{r > 0}` acts, away from the origin, by the kernel
`-(1 / 4π²) q⁻²`. -/
theorem integral_Ioi_mul_fourier1 {g : ℝ → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g)
    {δ : ℝ} (hδ : 0 < δ) (h0 : ∀ q, |q| < δ → g q = 0)
    (hint : IntegrableOn (fun r : ℝ => (r : ℂ) * fourier1 g r) (Ioi 0)) :
    ∫ r in Ioi (0 : ℝ), (r : ℂ) * fourier1 g r =
      -(1 / (4 * (π : ℂ) ^ 2)) * ∫ q : ℝ, g q / (q : ℂ) ^ 2 := by
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgc
  set A : ℝ → ℂ := fun ε => ∫ r in Ioi (0 : ℝ),
    (r : ℂ) * fourier1 g r * (Real.exp (-ε * r) : ℂ)
  set den : ℝ → ℝ → ℂ := fun ε q => (ε : ℂ) + 2 * π * q * Complex.I
  -- step 1: regularised integrals tend to the left side
  have hA1 : Tendsto A (𝓝[>] 0) (𝓝 (∫ r in Ioi (0 : ℝ), (r : ℂ) * fourier1 g r)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun r => ‖(r : ℂ) * fourier1 g r‖) ?_ ?_ hint.norm ?_
    · exact Eventually.of_forall fun ε => hint.aestronglyMeasurable.mul
        (by fun_prop : Continuous fun r : ℝ => (Real.exp (-ε * r) : ℂ)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have : Real.exp (-ε * r) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 < ε * r := mul_pos hε hr
        linarith
      calc _ ≤ ‖(r : ℂ) * fourier1 g r‖ * 1 := by gcongr
        _ = _ := mul_one _
    · refine Eventually.of_forall fun r => ?_
      have hc : Continuous fun ε : ℝ => (r : ℂ) * fourier1 g r * (Real.exp (-ε * r) : ℂ) := by
        fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
  -- step 2: Fubini and the Laplace integral
  have hA2 : ∀ ε : ℝ, 0 < ε → A ε = ∫ q : ℝ, g q / den ε q ^ 2 := by
    intro ε hε
    set H : ℝ × ℝ → ℂ := fun z => (z.1 : ℂ) * (Real.exp (-ε * z.1) : ℂ) *
      (Complex.exp (-(2 * π * z.2 * z.1) * Complex.I) * g z.2)
    have hH : Integrable H ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      have h1 : IntegrableOn (fun r : ℝ => |r| * Real.exp (-ε * r)) (Ioi 0) :=
        (integrableOn_mul_exp_neg hε).congr_fun
          (fun r hr => by rw [abs_of_pos (mem_Ioi.mp hr)]) measurableSet_Ioi
      have hb := h1.mul_prod hgi.norm
      refine hb.mono' ?_ (Eventually.of_forall fun z => ?_)
      · exact (by fun_prop : Continuous H).aestronglyMeasurable
      · simp only [H, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), norm_phase, one_mul, le_refl]
    have e1 : A ε = ∫ r in Ioi (0 : ℝ), ∫ p : ℝ, H (r, p) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      simp only [H, fourier1]
      rw [← integral_const_mul, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only
      ring
    rw [e1, integral_integral_swap hH]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    have hre : 0 < (den ε p).re := by simp [den, hε]
    have e2 : ∀ r : ℝ, H (r, p) = (r : ℂ) * Complex.exp (-(den ε p * r)) * g p := by
      intro r
      simp only [H, den]
      rw [Complex.ofReal_exp, mul_assoc, ← mul_assoc (Complex.exp _), ← Complex.exp_add]
      push_cast
      ring_nf
    simp only [e2]
    rw [integral_mul_const, integral_Ioi_mul_cexp_neg hre]
    ring
  -- step 3: the kernels converge, dominated away from the origin
  have hg0 : g 0 = 0 := h0 0 (by simpa using hδ)
  have hA3 : Tendsto (fun ε => ∫ q : ℝ, g q / den ε q ^ 2) (𝓝[>] 0)
      (𝓝 (∫ q : ℝ, g q / den 0 q ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun q => ‖g q‖ * (1 / (2 * π * δ) ^ 2)) ?_ ?_ (hgi.norm.mul_const _) ?_
    · exact Eventually.of_forall fun ε => (hg.measurable.div
        (by fun_prop : Continuous fun q : ℝ => den ε q ^ 2).measurable).aestronglyMeasurable
    · refine Eventually.of_forall fun ε => Eventually.of_forall fun q => ?_
      by_cases hq : g q = 0
      · simp [hq]
      have hqδ : δ ≤ |q| := by
        by_contra h
        exact hq (h0 q (lt_of_not_ge h))
      have hden : 2 * π * δ ≤ ‖den ε q‖ :=
        (by gcongr : 2 * π * δ ≤ 2 * π * |q|).trans (norm_add_mul_I_ge ε q)
      have hpos : 0 < 2 * π * δ := by positivity
      rw [norm_div, norm_pow, div_eq_mul_one_div (‖g q‖)]
      gcongr
    · refine Eventually.of_forall fun q => ?_
      by_cases hq : q = 0
      · subst hq
        simp [hg0]
      have hden : den 0 q ≠ 0 := by
        intro h
        have := norm_add_mul_I_ge 0 q
        simp only [den] at h
        rw [h, norm_zero] at this
        have : 0 < 2 * π * |q| := by positivity
        linarith
      have hc : ContinuousAt (fun ε : ℝ => g q / den ε q ^ 2) 0 :=
        ContinuousAt.div continuousAt_const (by fun_prop) (pow_ne_zero 2 hden)
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := tendsto_nhds_unique hA1 (hA3.congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hA2 ε hε).symm))
  rw [hlim, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  have : den 0 q ^ 2 = -(4 * (π : ℂ) ^ 2) * (q : ℂ) ^ 2 := by
    simp only [den, Complex.ofReal_zero, zero_add]
    ring_nf
    rw [Complex.I_sq]
    ring
  dsimp only
  rw [this]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-! ### Support and regularity of a Radon slice -/

section Slice

variable {f : ℝ × ℝ → ℂ}

/-- The normal coordinate of a point of a line is bounded by twice its sup norm. -/
theorem abs_p_le_two_mul_norm_line (p θ t : ℝ) : |p| ≤ 2 * ‖line p θ t‖ := by
  have hp : p = (line p θ t).1 * Real.cos θ + (line p θ t).2 * Real.sin θ := by
    simp only [line]
    have := Real.sin_sq_add_cos_sq θ
    linear_combination (-p) * this
  have h1 : |(line p θ t).1| ≤ ‖line p θ t‖ := le_max_left _ _
  have h2 : |(line p θ t).2| ≤ ‖line p θ t‖ := le_max_right _ _
  calc |p| = |(line p θ t).1 * Real.cos θ + (line p θ t).2 * Real.sin θ| := by rw [← hp]
    _ ≤ |(line p θ t).1| * |Real.cos θ| + |(line p θ t).2| * |Real.sin θ| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
    _ ≤ |(line p θ t).1| * 1 + |(line p θ t).2| * 1 := by
        gcongr
        · exact Real.abs_cos_le_one θ
        · exact Real.abs_sin_le_one θ
    _ ≤ 2 * ‖line p θ t‖ := by linarith

theorem radon_eq_zero_of_lt {R : ℝ} (hR : ∀ x, R < ‖x‖ → f x = 0) {p : ℝ} (hp : 2 * R < |p|)
    (θ : ℝ) : radon f (p, θ) = 0 := by
  rw [radon_eq_integral_line]
  have : ∀ t, f (line p θ t) = 0 := fun t => hR _ (by linarith [abs_p_le_two_mul_norm_line p θ t])
  simp [this]

theorem hasCompactSupport_radon_slice (hfc : HasCompactSupport f) (θ : ℝ) :
    HasCompactSupport fun p => radon f (p, θ) := by
  obtain ⟨R, -, hRs⟩ := exists_radius_of_hasCompactSupport hfc
  have hR : ∀ x, R < ‖x‖ → f x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport (hRs x hx)
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (2 * R))
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right, not_le, Real.norm_eq_abs] at hp
  exact radon_eq_zero_of_lt hR hp θ

theorem continuous_radon_slice (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (θ : ℝ) :
    Continuous fun p => radon f (p, θ) :=
  continuous_iff_continuousAt.2 fun p => (hasDerivAt_radon hf hfc p θ).continuousAt

end Slice

/-! ### Fourier inversion at a point, in polar coordinates -/

section Inversion

variable {f : ℝ × ℝ → ℂ}

open scoped FourierTransform
open Complex (measurableEquivRealProd equivRealProdCLM volume_preserving_equiv_real_prod
  measurableEquivRealProd_apply)

theorem fourier2_eq_fourier_comp (f : ℝ × ℝ → ℂ) (z : ℂ) :
    fourier2 f (measurableEquivRealProd z) = 𝓕 (f ∘ measurableEquivRealProd) z := by
  rw [fourier2, Real.fourier_eq', ← volume_preserving_equiv_real_prod.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    measurableEquivRealProd_apply, Function.comp_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_ofNat]
  congr 3
  ring

/-- **Pointwise Radon inversion at the origin, away from the data near it.** Let `f` be smooth
with compact support, and suppose `radon f (q, θ) = 0` whenever `|q| < δ` (every line passing
within `δ` of the origin carries zero data). Then
`f 0 = -(1 / 4π²) ∫_{-π}^{π} ∫ radon f (q, θ) / q² dq dθ`. -/
theorem eval_zero_eq (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ q θ : ℝ, |q| < δ → radon f (q, θ) = 0) :
    f 0 = -(1 / (4 * (π : ℂ) ^ 2)) *
      ∫ θ in Ioo (-π) π, ∫ q : ℝ, radon f (q, θ) / (q : ℂ) ^ 2 := by
  set φ : SchwartzMap (ℝ × ℝ) ℂ := hfc.toSchwartzMap hf
  set ψ : SchwartzMap ℂ ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ equivRealProdCLM φ
  have hψ : (ψ : ℂ → ℂ) = f ∘ measurableEquivRealProd := rfl
  -- Fourier inversion at `0`
  have hinv : f 0 = ∫ z : ℂ, 𝓕 (ψ : ℂ → ℂ) z := by
    have h1 : (𝓕⁻ (𝓕 ψ) : SchwartzMap ℂ ℂ) = ψ := FourierPair.fourierInv_fourier_eq ψ
    have := congrArg (fun F : SchwartzMap ℂ ℂ => F 0) h1
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', SchwartzMap.fourier_coe] at this
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_smul] at this
    rw [this]
    rfl
  -- polar coordinates
  have hFi : Integrable (𝓕 (ψ : ℂ → ℂ)) := (𝓕 ψ).integrable
  have hFc : Continuous (𝓕 (ψ : ℂ → ℂ)) := (𝓕 ψ).continuous
  set G : ℝ × ℝ → ℂ := fun p => p.1 • 𝓕 (ψ : ℂ → ℂ) (Complex.polarCoord.symm p)
  have hGc : Continuous G := by
    have : Continuous fun p : ℝ × ℝ => Complex.polarCoord.symm p := by
      simp only [Complex.polarCoord_symm_apply]
      fun_prop
    exact continuous_fst.smul (hFc.comp this)
  have hGi : IntegrableOn G polarCoord.target := by
    refine ⟨hGc.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ p in polarCoord.target, ‖G p‖ₑ
        = ∫⁻ p in polarCoord.target,
            ENNReal.ofReal p.1 • ‖𝓕 (ψ : ℂ → ℂ) (Complex.polarCoord.symm p)‖ₑ := by
          refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
          have hp1 : 0 < p.1 := hp.1
          simp only [G, eNorm_smul, smul_eq_mul]
          rw [Real.eNorm_eq_ofReal hp1.le]
      _ = ∫⁻ z, ‖𝓕 (ψ : ℂ → ℂ) z‖ₑ :=
        Complex.lintegral_comp_polarCoord_symm (fun z => ‖𝓕 (ψ : ℂ → ℂ) z‖ₑ)
      _ < ⊤ := hFi.hasFiniteIntegral
  -- the Fourier slice theorem
  set K : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * fourier1 (fun q => radon f (q, p.2)) p.1
  have hGK : ∀ p, G p = K p := by
    intro p
    simp only [G, K, Complex.real_smul]
    congr 1
    rw [hψ, ← fourier2_eq_fourier_comp]
    have he : measurableEquivRealProd (Complex.polarCoord.symm p) =
        (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := by
      rw [measurableEquivRealProd_apply]
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    rw [he]
    exact ((radon_can_be_diagonalized_and_pseudo_inverted).1 φ p.2 p.1).symm
  have hKi : IntegrableOn K polarCoord.target := hGi.congr_fun (fun p _ => hGK p)
    polarCoord.open_target.measurableSet
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [hinv, ← Complex.integral_comp_polarCoord_symm]
  change ∫ p in polarCoord.target, G p = _
  simp_rw [hGK]
  rw [htarget, IntegrableOn] at hKi
  rw [htarget]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hKi ⊢
  rw [integral_prod_symm K hKi, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hKi.prod_left_ae] with θ hθ
  exact integral_Ioi_mul_fourier1 (continuous_radon_slice (hf.of_le (by simp)) hfc θ)
    (hasCompactSupport_radon_slice hfc θ) hδ (fun q hq => h q θ hq) hθ


/-! ### The inversion formula at any point of a disc carrying zero data -/

/-- The signed distance along the normal `nrm θ`: `nd x θ = x₁ cos θ + x₂ sin θ`. -/
noncomputable def nd (x : ℝ × ℝ) (θ : ℝ) : ℝ := x.1 * Real.cos θ + x.2 * Real.sin θ

theorem nd_add_smul (x v : ℝ × ℝ) (s θ : ℝ) : nd (x + s • v) θ = nd x θ + s * nd v θ := by
  simp only [nd, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem nd_sub (x y : ℝ × ℝ) (θ : ℝ) : nd (x - y) θ = nd x θ - nd y θ := by
  simp only [nd, Prod.fst_sub, Prod.snd_sub]
  ring

theorem abs_nd_le (v : ℝ × ℝ) (θ : ℝ) : |nd v θ| ≤ Real.sqrt (nsq v) := by
  apply Real.abs_le_sqrt
  have h := Real.sin_sq_add_cos_sq θ
  have : nsq v - nd v θ ^ 2 = (-v.1 * Real.sin θ + v.2 * Real.cos θ) ^ 2 := by
    simp only [nsq, nd]
    linear_combination (-(v.1 ^ 2 + v.2 ^ 2)) * h
  nlinarith [sq_nonneg (-v.1 * Real.sin θ + v.2 * Real.cos θ)]

variable {f : ℝ × ℝ → ℂ}

/-- **Pointwise Radon inversion away from the data near a point.** If every line passing
within `δ` of `x` carries zero data, then
`f x = -(1 / 4π²) ∫_{-π}^{π} ∫ radon f (p, θ) / (p - ⟨x, nrm θ⟩)² dp dθ`. -/
theorem eval_eq (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (x : ℝ × ℝ) {δ : ℝ}
    (hδ : 0 < δ) (h : ∀ p θ : ℝ, |p - nd x θ| < δ → radon f (p, θ) = 0) :
    f x = -(1 / (4 * (π : ℂ) ^ 2)) *
      ∫ θ in Ioo (-π) π, ∫ p : ℝ, radon f (p, θ) / ((p : ℂ) - (nd x θ : ℂ)) ^ 2 := by
  have hg : ContDiff ℝ ∞ fun y => f (y + x) := hf.comp (contDiff_id.add contDiff_const)
  have hgc : HasCompactSupport fun y => f (y + x) := by
    simpa [Function.comp_def] using hfc.comp_homeomorph (Homeomorph.addRight x)
  have hgr : ∀ q θ : ℝ, |q| < δ → radon (fun y => f (y + x)) (q, θ) = 0 := by
    intro q θ hq
    rw [radon_translate]
    apply h
    simpa [nd] using hq
  have := eval_zero_eq hg hgc hδ hgr
  simp only [zero_add] at this
  rw [this]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  simp only [radon_translate]
  change ∫ q : ℝ, radon f (q + nd x θ, θ) / (q : ℂ) ^ 2 = _
  have := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
    (fun q : ℝ => radon f (q + nd x θ, θ) / (q : ℂ) ^ 2) (nd x θ)
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [sub_add_cancel, Complex.ofReal_sub, nd]

/-- **The inversion formula inside a disc carrying zero data.** If `radon f` vanishes on every
line meeting the open disc of radius `a` about `c`, the formula of `eval_eq` holds at every
point of that disc. -/
theorem eval_eq_of_disc (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (c : ℝ × ℝ) {a : ℝ}
    (ha : 0 < a) (hdata : ∀ p θ : ℝ, |p - nd c θ| < a → radon f (p, θ) = 0) {x : ℝ × ℝ}
    (hx : nsq (x - c) < a ^ 2) :
    f x = -(1 / (4 * (π : ℂ) ^ 2)) *
      ∫ θ in Ioo (-π) π, ∫ p : ℝ, radon f (p, θ) / ((p : ℂ) - (nd x θ : ℂ)) ^ 2 := by
  have he : Real.sqrt (nsq (x - c)) < a := by
    rw [Real.sqrt_lt' ha]
    exact hx
  refine eval_eq hf hfc x (sub_pos.2 he) fun p θ hp => hdata p θ ?_
  have h1 := abs_nd_le (x - c) θ
  rw [nd_sub] at h1
  calc |p - nd c θ| = |(p - nd x θ) + (nd x θ - nd c θ)| := by ring_nf
    _ ≤ |p - nd x θ| + |nd x θ - nd c θ| := abs_add_le _ _
    _ < a := by linarith

/-! ### Uniform bounds and measurability of the Radon transform -/

/-- The Radon transform of a compactly supported continuous function is bounded and vanishes on
lines far from the origin. -/
theorem radon_bounds (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 < L ∧ (∀ p θ : ℝ, ‖radon f (p, θ)‖ ≤ M) ∧
      ∀ p θ : ℝ, L < |p| → radon f (p, θ) = 0 := by
  obtain ⟨R, hR0, hRs⟩ := exists_radius_of_hasCompactSupport hfc
  have hR : ∀ x, R < ‖x‖ → f x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport (hRs x hx)
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
  set B : ℝ → ℝ := (Icc (-(2 * R)) (2 * R)).indicator fun _ => max C 0
  have hBi : Integrable B :=
    (integrableOn_const (by simp) (by simp)).integrable_indicator measurableSet_Icc
  have hB0 : 0 ≤ ∫ t, B t := integral_nonneg fun t => by
    simp only [B]
    exact indicator_nonneg (fun _ _ => le_max_right _ _) t
  refine ⟨∫ t, B t, 2 * R, hB0, by positivity, fun p θ => ?_,
    fun p θ hp => radon_eq_zero_of_lt hR hp θ⟩
  rw [radon_eq_integral_line]
  refine norm_integral_le_of_norm_le hBi (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Icc (-(2 * R)) (2 * R)
  · simp only [B, indicator_of_mem ht]
    exact (hC _).trans (le_max_left _ _)
  · simp only [B, indicator_of_notMem ht]
    rw [hR _ ?_, norm_zero]
    have : 2 * R < |t| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    linarith [abs_le_two_mul_norm_line p θ t]

theorem measurable_radon (hf : Continuous f) : Measurable (radon f) := by
  have hc : Continuous fun z : (ℝ × ℝ) × ℝ => f (line z.1.1 z.1.2 z.2) :=
    hf.comp (by unfold line; fun_prop)
  exact (hc.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-! ### Analyticity along lines inside the disc -/

/-- The complexified inversion integrand along the line `x₀ + z v`. -/
noncomputable def ker (f : ℝ × ℝ → ℂ) (x₀ v : ℝ × ℝ) (z : ℂ) (θ p : ℝ) : ℂ :=
  radon f (p, θ) / ((p : ℂ) - nd x₀ θ - z * nd v θ) ^ 2

/-- Its derivative in `z`. -/
noncomputable def ker' (f : ℝ × ℝ → ℂ) (x₀ v : ℝ × ℝ) (z : ℂ) (θ p : ℝ) : ℂ :=
  2 * nd v θ * radon f (p, θ) / ((p : ℂ) - nd x₀ θ - z * nd v θ) ^ 3

theorem hasDerivAt_ker (x₀ v : ℝ × ℝ) (z : ℂ) (θ p : ℝ)
    (hz : radon f (p, θ) ≠ 0 → (p : ℂ) - nd x₀ θ - z * nd v θ ≠ 0) :
    HasDerivAt (fun w => ker f x₀ v w θ p) (ker' f x₀ v z θ p) z := by
  by_cases hr : radon f (p, θ) = 0
  · simp only [ker, ker', hr, zero_div, mul_zero]
    exact hasDerivAt_const _ _
  have hd := hz hr
  have h1 : HasDerivAt (fun w : ℂ => (p : ℂ) - nd x₀ θ - w * nd v θ) (-(nd v θ : ℂ)) z := by
    simpa using ((hasDerivAt_id z).mul_const (nd v θ : ℂ)).const_sub ((p : ℂ) - nd x₀ θ)
  have h3 := (hasDerivAt_const z (radon f (p, θ))).div (h1.pow 2) (pow_ne_zero 2 hd)
  refine h3.congr_deriv ?_
  simp only [ker', Pi.pow_apply]
  generalize (p : ℂ) - nd x₀ θ - z * nd v θ = D at hd ⊢
  field_simp
  ring

/-- On lines carrying nonzero data, the complexified denominator stays away from zero. -/
theorem norm_den_ge (c x₀ v : ℝ × ℝ) {a : ℝ}
    (hdata : ∀ p θ : ℝ, |p - nd c θ| < a → radon f (p, θ) = 0) {p θ : ℝ}
    (hr : radon f (p, θ) ≠ 0) {z : ℂ}
    (hz : ‖z‖ * (Real.sqrt (nsq v) + 1) ≤ (a - Real.sqrt (nsq (x₀ - c))) / 2) :
    (a - Real.sqrt (nsq (x₀ - c))) / 2 ≤ ‖(p : ℂ) - nd x₀ θ - z * nd v θ‖ := by
  have hpa : a ≤ |p - nd c θ| := by
    by_contra h
    exact hr (hdata p θ (lt_of_not_ge h))
  have h1 := abs_nd_le (x₀ - c) θ
  rw [nd_sub] at h1
  have hw : a - Real.sqrt (nsq (x₀ - c)) ≤ |p - nd x₀ θ| := by
    have : |p - nd c θ| ≤ |p - nd x₀ θ| + |nd x₀ θ - nd c θ| := by
      calc |p - nd c θ| = |(p - nd x₀ θ) + (nd x₀ θ - nd c θ)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith
  have hb : ‖z * (nd v θ : ℂ)‖ ≤ ‖z‖ * (Real.sqrt (nsq v) + 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    linarith [abs_nd_le v θ]
  have e : (p : ℂ) - nd x₀ θ - z * nd v θ = ((p - nd x₀ θ : ℝ) : ℂ) - z * nd v θ := by
    push_cast; ring
  rw [e]
  have := norm_sub_norm_le ((p - nd x₀ θ : ℝ) : ℂ) (z * nd v θ)
  rw [Complex.norm_real, Real.norm_eq_abs] at this
  linarith

/-- **Analyticity along lines inside the disc (rung 2).** Let `f` be smooth with compact
support, with `radon f` vanishing on every line meeting the open disc of radius `a` about `c`.
Then for every point `x₀` of that disc and every direction `v`, the function `s ↦ f (x₀ + s v)` is
real analytic at `s = 0`. -/
theorem analyticAt_line (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (c : ℝ × ℝ) {a : ℝ}
    (ha : 0 < a) (hdata : ∀ p θ : ℝ, |p - nd c θ| < a → radon f (p, θ) = 0) {x₀ : ℝ × ℝ}
    (hx₀ : nsq (x₀ - c) < a ^ 2) (v : ℝ × ℝ) :
    AnalyticAt ℝ (fun s : ℝ => f (x₀ + s • v)) 0 := by
  have hfcont : Continuous f := hf.continuous
  obtain ⟨M, L, hM0, hL0, hM, hL⟩ := radon_bounds hfcont hfc
  set m := a - Real.sqrt (nsq (x₀ - c)) with hm_def
  have hm : 0 < m := by
    have : Real.sqrt (nsq (x₀ - c)) < a := by rw [Real.sqrt_lt' ha]; exact hx₀
    linarith
  set N := Real.sqrt (nsq v) + 1 with hN_def
  have hN : 0 < N := by positivity
  set ρ := m / (2 * N) with hρ_def
  have hρ : 0 < ρ := by positivity
  have hzρ : ∀ z ∈ Metric.ball (0 : ℂ) ρ, ‖z‖ * N ≤ m / 2 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have : ‖z‖ * N ≤ ρ * N := by gcongr
    rw [hρ_def] at this
    calc ‖z‖ * N ≤ m / (2 * N) * N := this
      _ = m / 2 := by field_simp
  have hden : ∀ z ∈ Metric.ball (0 : ℂ) ρ, ∀ θ p : ℝ, radon f (p, θ) ≠ 0 →
      m / 2 ≤ ‖(p : ℂ) - nd x₀ θ - z * nd v θ‖ :=
    fun z hz θ p hr => norm_den_ge c x₀ v hdata hr (hzρ z hz)
  -- dominating functions
  set B' : ℝ → ℝ := (Icc (-L) L).indicator fun _ => 2 * N * M * (2 / m) ^ 3
  set B0 : ℝ → ℝ := (Icc (-L) L).indicator fun _ => M * (2 / m) ^ 2
  have hB'i : Integrable B' :=
    (integrableOn_const (by simp) eNorm_ne_top).integrable_indicator measurableSet_Icc
  have hB0i : Integrable B0 :=
    (integrableOn_const (by simp) eNorm_ne_top).integrable_indicator measurableSet_Icc
  have hmemL : ∀ θ p : ℝ, radon f (p, θ) ≠ 0 → p ∈ Icc (-L) L := by
    intro θ p hr
    by_contra h
    apply hr (hL p θ ?_)
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hk' : ∀ z ∈ Metric.ball (0 : ℂ) ρ, ∀ θ p : ℝ, ‖ker' f x₀ v z θ p‖ ≤ B' p := by
    intro z hz θ p
    by_cases hr : radon f (p, θ) = 0
    · simp only [ker', hr, mul_zero, zero_div, norm_zero, B']
      exact indicator_nonneg (fun _ _ => by positivity) p
    simp only [B', indicator_of_mem (hmemL θ p hr)]
    have hd := hden z hz θ p hr
    have hd0 : 0 < ‖(p : ℂ) - nd x₀ θ - z * nd v θ‖ := lt_of_lt_of_le (by positivity) hd
    simp only [ker', norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_ofNat]
    rw [div_le_iff₀ (by positivity)]
    have hb : |nd v θ| ≤ N := by linarith [abs_nd_le v θ]
    have h3 : (m / 2) ^ 3 ≤ ‖(p : ℂ) - nd x₀ θ - z * nd v θ‖ ^ 3 := by gcongr
    calc 2 * |nd v θ| * ‖radon f (p, θ)‖ ≤ 2 * N * M := by
          have := hM p θ
          gcongr
      _ = 2 * N * M * (2 / m) ^ 3 * (m / 2) ^ 3 := by field_simp
      _ ≤ _ := by gcongr
  have hk0 : ∀ z ∈ Metric.ball (0 : ℂ) ρ, ∀ θ p : ℝ, ‖ker f x₀ v z θ p‖ ≤ B0 p := by
    intro z hz θ p
    by_cases hr : radon f (p, θ) = 0
    · simp only [ker, hr, zero_div, norm_zero, B0]
      exact indicator_nonneg (fun _ _ => by positivity) p
    simp only [B0, indicator_of_mem (hmemL θ p hr)]
    have hd := hden z hz θ p hr
    have hd0 : 0 < ‖(p : ℂ) - nd x₀ θ - z * nd v θ‖ := lt_of_lt_of_le (by positivity) hd
    simp only [ker, norm_div, norm_pow]
    rw [div_le_iff₀ (by positivity)]
    have h2 : (m / 2) ^ 2 ≤ ‖(p : ℂ) - nd x₀ θ - z * nd v θ‖ ^ 2 := by gcongr
    calc ‖radon f (p, θ)‖ ≤ M := hM p θ
      _ = M * (2 / m) ^ 2 * (m / 2) ^ 2 := by field_simp
      _ ≤ _ := by gcongr
  -- measurability
  have hmr : Measurable (radon f) := measurable_radon hfcont
  have hden_meas : ∀ (z : ℂ) (k : ℕ), Measurable fun q : ℝ × ℝ =>
      ((q.2 : ℂ) - nd x₀ q.1 - z * nd v q.1) ^ k := by
    intro z k
    apply Continuous.measurable
    unfold nd
    fun_prop
  have hmk : ∀ z : ℂ, Measurable (Function.uncurry (ker f x₀ v z)) := by
    intro z
    exact (hmr.comp measurable_swap).div (hden_meas z 2)
  have hmk' : ∀ z : ℂ, Measurable (Function.uncurry (ker' f x₀ v z)) := by
    intro z
    have h2 : Measurable fun q : ℝ × ℝ => (2 : ℂ) * nd v q.1 := by
      apply Continuous.measurable
      unfold nd
      fun_prop
    exact (h2.mul (hmr.comp measurable_swap)).div (hden_meas z 3)
  have hmk_p : ∀ (z : ℂ) (θ : ℝ), AEStronglyMeasurable (ker f x₀ v z θ) volume := fun z θ =>
    ((hmk z).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hmk'_p : ∀ (z : ℂ) (θ : ℝ), AEStronglyMeasurable (ker' f x₀ v z θ) volume := fun z θ =>
    ((hmk' z).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  -- the inner derivative
  have hinner : ∀ θ : ℝ, ∀ z₀ ∈ Metric.ball (0 : ℂ) ρ,
      HasDerivAt (fun z => ∫ p : ℝ, ker f x₀ v z θ p) (∫ p : ℝ, ker' f x₀ v z₀ θ p) z₀ := by
    intro θ z₀ hz₀
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := B')
      (Metric.isOpen_ball.mem_nhds hz₀) (Eventually.of_forall fun z => hmk_p z θ)
      ((hB0i.mono' (hmk_p z₀ θ) (Eventually.of_forall fun p => hk0 z₀ hz₀ θ p)))
      (hmk'_p z₀ θ) (Eventually.of_forall fun p z hz => hk' z hz θ p) hB'i
      (Eventually.of_forall fun p z hz => hasDerivAt_ker x₀ v z θ p fun hr h0 => ?_)).2
    have := hden z hz θ p hr
    rw [h0, norm_zero] at this
    linarith
  -- the outer derivative
  set G : ℂ → ℂ := fun z => ∫ θ in Ioo (-π) π, ∫ p : ℝ, ker f x₀ v z θ p
  have hmeasθ : ∀ z : ℂ, AEStronglyMeasurable (fun θ => ∫ p : ℝ, ker f x₀ v z θ p)
      (volume.restrict (Ioo (-π) π)) := fun z =>
    ((hmk z).stronglyMeasurable.integral_prod_right (ν := volume)).aestronglyMeasurable
  have hmeasθ' : ∀ z : ℂ, AEStronglyMeasurable (fun θ => ∫ p : ℝ, ker' f x₀ v z θ p)
      (volume.restrict (Ioo (-π) π)) := fun z =>
    ((hmk' z).stronglyMeasurable.integral_prod_right (ν := volume)).aestronglyMeasurable
  have hGd : ∀ z₀ ∈ Metric.ball (0 : ℂ) ρ, HasDerivAt G
      (∫ θ in Ioo (-π) π, ∫ p : ℝ, ker' f x₀ v z₀ θ p) z₀ := by
    intro z₀ hz₀
    have hci : ∀ C : ℝ, Integrable (fun _ : ℝ => C) (volume.restrict (Ioo (-π) π)) :=
      fun C => integrableOn_const (by simp) eNorm_ne_top
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => ∫ p, B' p)
      (Metric.isOpen_ball.mem_nhds hz₀) (Eventually.of_forall hmeasθ)
      ((hci (∫ p, B0 p)).mono' (hmeasθ z₀) (Eventually.of_forall fun θ =>
        norm_integral_le_of_norm_le hB0i (Eventually.of_forall fun p => hk0 z₀ hz₀ θ p)))
      (hmeasθ' z₀) (Eventually.of_forall fun θ z hz =>
        norm_integral_le_of_norm_le hB'i (Eventually.of_forall fun p => hk' z hz θ p))
      (hci _) (Eventually.of_forall fun θ z hz => hinner θ z hz)).2
  have hGa : AnalyticAt ℂ G 0 := by
    refine DifferentiableOn.analyticAt (s := Metric.ball (0 : ℂ) ρ) (fun z hz => ?_)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
    exact (hGd z hz).differentiableAt.differentiableWithinAt
  -- restriction to real parameters
  have hRa : AnalyticAt ℝ (fun s : ℝ => -(1 / (4 * (π : ℂ) ^ 2)) * G (s : ℂ)) 0 := by
    have h1 : AnalyticAt ℝ (fun s : ℝ => G (Complex.ofRealCLM s)) 0 := by
      have := hGa.restrictScalars (𝕜 := ℝ)
      rw [← Complex.ofReal_zero] at this
      exact this.comp (Complex.ofRealCLM.analyticAt 0)
    exact analyticAt_const.mul h1
  refine hRa.congr ?_
  have hcont : Continuous fun s : ℝ => nsq (x₀ + s • v - c) := by
    unfold nsq
    fun_prop
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), nsq (x₀ + s • v - c) < a ^ 2 := by
    have := hcont.continuousAt (x := 0) |>.eventually_lt continuousAt_const
      (show nsq (x₀ + (0 : ℝ) • v - c) < a ^ 2 by simpa using hx₀)
    exact this
  filter_upwards [hev] with s hs
  rw [eval_eq_of_disc hf hfc c ha hdata hs]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [ker, nd_add_smul]
  push_cast
  ring_nf

/-! ### Assembly: the identity theorem along segments (rung 3) -/

/-- The parameters of the line `s ↦ o + s v` lying in the open disc form an interval. -/
theorem ordConnected_disc_line (o v c : ℝ × ℝ) (a : ℝ) :
    OrdConnected {s : ℝ | nsq (o + s • v - c) < a ^ 2} := by
  refine ⟨fun s₁ hs₁ s₂ hs₂ s hs => ?_⟩
  simp only [mem_ofPred_eq] at hs₁ hs₂ ⊢
  obtain ⟨h1, h2⟩ := hs
  set q : ℝ → ℝ := fun s => nsq (o + s • v - c)
  have key : (s₂ - s₁) * q s = (s₂ - s) * q s₁ + (s - s₁) * q s₂ -
      (s₂ - s₁) * (s - s₁) * (s₂ - s) * nsq v := by
    simp only [q, nsq, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  rcases eq_or_lt_of_le (h1.trans h2) with h | h
  · have : s = s₁ := le_antisymm (h ▸ h2) h1
    rw [this]; exact hs₁
  have hv := nsq_nonneg v
  have hpos : 0 < s₂ - s₁ := sub_pos.2 h
  have : (s₂ - s₁) * q s < (s₂ - s₁) * a ^ 2 := by
    rw [key]
    have e1 : 0 ≤ (s₂ - s₁) * (s - s₁) * (s₂ - s) * nsq v := by
      have := sub_nonneg.2 h1
      have := sub_nonneg.2 h2
      positivity
    rcases eq_or_lt_of_le h1 with h1' | h1'
    · subst h1'
      nlinarith
    · nlinarith [sub_nonneg.2 h2]
  exact lt_of_mul_lt_mul_left this hpos.le

/-- **Uniqueness inside the disc from a known subregion, homogeneous form.** If `f` is smooth with
compact support, `radon f` vanishes on every line meeting the open disc of radius `a` about `c`,
and `f` vanishes on a nonempty open subset `Ω` of that disc, then `f` vanishes on the disc. -/
theorem eq_zero_of_radon_eq_zero_of_eqOn (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (c : ℝ × ℝ) {a : ℝ} (ha : 0 < a)
    (hdata : ∀ p θ : ℝ, |p - nd c θ| < a → radon f (p, θ) = 0) {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩne : Ω.Nonempty) (hΩD : ∀ x ∈ Ω, nsq (x - c) < a ^ 2)
    (hzero : ∀ x ∈ Ω, f x = 0) : ∀ y, nsq (y - c) < a ^ 2 → f y = 0 := by
  intro y hy
  obtain ⟨o, ho⟩ := hΩne
  set v := y - o
  set U : Set ℝ := {s : ℝ | nsq (o + s • v - c) < a ^ 2}
  set g : ℝ → ℂ := fun s => f (o + s • v)
  have hU : IsPreconnected U := (ordConnected_disc_line o v c a).isPreconnected
  have hga : AnalyticOnNhd ℝ g U := by
    intro s₀ hs₀
    have h0 := analyticAt_line hf hfc c ha hdata hs₀ v
    have hsub : AnalyticAt ℝ (fun s : ℝ => s - s₀) s₀ := analyticAt_id.sub analyticAt_const
    have := h0.comp_of_eq hsub (by simp)
    refine this.congr (Eventually.of_forall fun s => ?_)
    simp only [Function.comp_apply, g]
    congr 1
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> ring
  have h0U : (0 : ℝ) ∈ U := by simpa [U] using hΩD o ho
  have hg0 : g =ᶠ[𝓝 0] 0 := by
    have hc : Continuous fun s : ℝ => o + s • v := by fun_prop
    have : ∀ᶠ s in 𝓝 (0 : ℝ), o + s • v ∈ Ω :=
      hc.continuousAt.preimage_mem_nhds (by simpa using hΩ.mem_nhds ho)
    filter_upwards [this] with s hs
    exact hzero _ hs
  have h1U : (1 : ℝ) ∈ U := by simpa [U, v] using hy
  have := hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU h0U hg0 h1U
  simpa [g, v] using this

/-- A line meets the open disc of radius `a > 0` about `c` iff its signed distance from `c` is
less than `a`. -/
theorem exists_line_mem_disc_iff (c : ℝ × ℝ) {a : ℝ} (ha : 0 < a) (p θ : ℝ) :
    (∃ t : ℝ, nsq (line p θ t - c) < a ^ 2) ↔ |p - nd c θ| < a := by
  have h := Real.sin_sq_add_cos_sq θ
  have e : ∀ t, nsq (line p θ t - c) = (p - nd c θ) ^ 2 +
      (t - (-c.1 * Real.sin θ + c.2 * Real.cos θ)) ^ 2 := by
    intro t
    simp only [nsq, nd, line, Prod.fst_sub, Prod.snd_sub]
    linear_combination (p ^ 2 + t ^ 2 - c.1 ^ 2 - c.2 ^ 2) * h
  constructor
  · rintro ⟨t, ht⟩
    rw [e] at ht
    apply abs_lt_of_sq_lt_sq _ ha.le
    nlinarith [sq_nonneg (t - (-c.1 * Real.sin θ + c.2 * Real.cos θ))]
  · intro hp
    refine ⟨-c.1 * Real.sin θ + c.2 * Real.cos θ, ?_⟩
    rw [e, sub_self, zero_pow two_ne_zero, add_zero, ← sq_abs]
    exact pow_lt_pow_left₀ hp (abs_nonneg _) two_ne_zero

theorem radon_sub {g : ℝ × ℝ → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) (p θ : ℝ) :
    radon (f - g) (p, θ) = radon f (p, θ) - radon g (p, θ) := by
  obtain ⟨R, -, hRs⟩ := exists_radius_of_hasCompactSupport hfc
  obtain ⟨S, -, hSs⟩ := exists_radius_of_hasCompactSupport hgc
  have hfi := integrable_comp_line hf (fun x hx => image_eq_zero_of_notMem_tsupport (hRs x hx))
    p θ
  have hgi := integrable_comp_line hg (fun x hx => image_eq_zero_of_notMem_tsupport (hSs x hx))
    p θ
  simp only [radon_eq_integral_line, Pi.sub_apply]
  exact integral_sub hfi hgi

end Inversion

/-! ### The main theorem -/

/-- **Interior tomography is unique once the object is known on a small inner region.**
Let `f` and `g` be smooth with compact support on `ℝ²`, let `D` be the open disc of radius
`a > 0` about `c`, and let `Ω ⊆ D` be open and nonempty. If `radon f` and `radon g` agree on every
line meeting `D`, and `f = g` on `Ω`, then `f = g` on all of `D`.

This is the planar uniqueness theorem of Kudo, Courdurier, Noo and Defrise (2008), in the class of
smooth compactly supported functions and with the conclusion on the disc only. -/
theorem interior_recovery_known_subregion {f g : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (c : ℝ × ℝ) {a : ℝ} (ha : 0 < a) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩne : Ω.Nonempty)
    (hΩD : ∀ x ∈ Ω, nsq (x - c) < a ^ 2)
    (hdata : ∀ p θ : ℝ, (∃ t : ℝ, nsq (line p θ t - c) < a ^ 2) →
      radon f (p, θ) = radon g (p, θ))
    (hknown : ∀ x ∈ Ω, f x = g x) :
    ∀ x, nsq (x - c) < a ^ 2 → f x = g x := by
  intro x hx
  have h := eq_zero_of_radon_eq_zero_of_eqOn (f := f - g) (hf.sub hg) (hfc.sub hgc) c ha
    (fun p θ hp => by
      rw [radon_sub hf.continuous hfc hg.continuous hgc, sub_eq_zero]
      exact hdata p θ ((exists_line_mem_disc_iff c ha p θ).2 hp))
    hΩ hΩne hΩD (fun y hy => by simp [hknown y hy]) x hx
  simpa [sub_eq_zero] using h

end MathlibExt.Analysis.IntegralGeometry.InteriorRecoveryKnownSubregion2D
