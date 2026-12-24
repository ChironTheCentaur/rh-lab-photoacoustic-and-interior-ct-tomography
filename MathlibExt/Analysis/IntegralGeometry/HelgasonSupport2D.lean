/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.IntegralGeometry.InteriorTomography2D
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Helgason's support theorem for the planar Radon transform

For `f : ℝ × ℝ → ℂ` smooth with compact support, with
`radon f (p, θ) = ∫ f (p cos θ - t sin θ, p sin θ + t cos θ) dt`, we prove:

* `helgason_support`: if `K` is convex and compact and `radon f` vanishes on every line that
  does not meet `K`, then `f` vanishes outside `K`;
* `helgason_disc`: if `radon f` vanishes on every line at distance `> A` from a point `c`, then
  `f` vanishes outside the closed disc of radius `A` about `c`;
* `helgason_origin`: the case `c = 0`.

The theorem is due to Helgason (S. Helgason, *The Radon transform on Euclidean spaces, compact
two-point homogeneous spaces and Grassmann manifolds*, Acta Math. 113 (1965); see also
S. Helgason, *The Radon Transform*, 2nd ed., Birkhäuser 1999, Thm. I.2.6). The proof here is
our own write-up of the classical planar argument:

1. **radial case** (`radial_support`): for `f = Φ (|x|²)` the Radon transform is an Abel-type
   integral of `Φ`, and its vanishing beyond `A²` forces `Φ = 0` there, via the polar identity
   `∫ Φ (c + |y|²) dy = π ∫_{u > 0} Φ (c + u) du` and differentiation in `c`;
2. **intertwining** (`radon_dz`): `R (∂_z f) (p, θ) = (1/2) e^{-iθ} ∂_p R f (p, θ)`, so vanishing
   beyond distance `A` passes to `∂_z f`;
3. **angular modes** (`mode`): `mode n f x = ∫₀^{2π} e^{-inβ} f (rot_β x) dβ` is smooth with
   compact support, its Radon transform vanishes beyond `A`, and it has rotation weight `n`;
   so `∂_z^n (mode n f)` is radial and vanishes outside the disc by step 1;
4. **exterior identity principle** (`eq_zero_of_dz_eq_zero`): a compactly supported `w` with
   `∂_z w = 0` outside the disc vanishes there (its conjugate is holomorphic on half-planes
   avoiding the disc), which walks the vanishing down from `∂_z^n (mode n f)` to `mode n f`;
5. **Fourier uniqueness** on the circle (`eq_zero_of_fourier`), using `f ↦ conj ∘ f` for negative
   modes, gives `f = 0` outside the disc; translation and a separating hyperplane give the
   general convex compact case.

## Scope

Planar case only, for smooth compactly supported complex-valued `f`. Helgason's theorem in its
usual form assumes only rapid decay of `f` (with all its derivatives); the decay version, and
the higher-dimensional case, are not covered here.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.IntegralGeometry.HelgasonSupport2D

open MeasureTheory Set Filter Topology Real
open scoped ContDiff
open MathlibExt.Analysis.RadonTransformWanted.Analysis.RadonTransform
open MathlibExt.Analysis.IntegralGeometry.InteriorTomography2D

/-! ### Lines and squared norms -/

/-- The point at arc length `t` on the line with signed distance `p` and normal angle `θ`. -/
noncomputable def line (p θ t : ℝ) : ℝ × ℝ :=
  (p * Real.cos θ - t * Real.sin θ, p * Real.sin θ + t * Real.cos θ)

theorem radon_eq_integral_line (f : ℝ × ℝ → ℂ) (p θ : ℝ) :
    radon f (p, θ) = ∫ t : ℝ, f (line p θ t) := rfl

/-- The squared Euclidean norm on `ℝ × ℝ`. -/
def nsq (x : ℝ × ℝ) : ℝ := x.1 ^ 2 + x.2 ^ 2

theorem nsq_line (p θ t : ℝ) : nsq (line p θ t) = p ^ 2 + t ^ 2 := line_sq p θ t

theorem nsq_nonneg (x : ℝ × ℝ) : 0 ≤ nsq x := by unfold nsq; positivity

/-- The sup norm controls the squared Euclidean norm. -/
theorem nsq_le_of_norm_le {x : ℝ × ℝ} {R : ℝ} (h : ‖x‖ ≤ R) : nsq x ≤ 2 * R ^ 2 := by
  have h1 : |x.1| ≤ R := le_trans (le_max_left _ _) h
  have h2 : |x.2| ≤ R := le_trans (le_max_right _ _) h
  have := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
  have := sq_le_sq' (abs_le.mp h2).1 (abs_le.mp h2).2
  unfold nsq; linarith

/-- A function vanishing outside `closedBall 0 R` (sup norm) vanishes where `nsq > 2 R²`. -/
theorem eq_zero_of_nsq {g : ℝ × ℝ → ℂ} {R : ℝ} (hg : ∀ x, R < ‖x‖ → g x = 0) {x : ℝ × ℝ}
    (hx : 2 * R ^ 2 < nsq x) : g x = 0 := by
  apply hg
  by_contra h
  push Not at h
  linarith [nsq_le_of_norm_le h]

/-- Points far along a line have large sup norm: `|t| ≤ 2 ‖line p θ t‖`. -/
theorem abs_le_two_mul_norm_line (p θ t : ℝ) : |t| ≤ 2 * ‖line p θ t‖ := by
  have ht : t = -(line p θ t).1 * Real.sin θ + (line p θ t).2 * Real.cos θ := by
    simp only [line]
    have := Real.sin_sq_add_cos_sq θ
    linear_combination (-t) * this
  have h1 : |(line p θ t).1| ≤ ‖line p θ t‖ := le_max_left _ _
  have h2 : |(line p θ t).2| ≤ ‖line p θ t‖ := le_max_right _ _
  calc |t| = |-(line p θ t).1 * Real.sin θ + (line p θ t).2 * Real.cos θ| := by rw [← ht]
    _ ≤ |(line p θ t).1| * |Real.sin θ| + |(line p θ t).2| * |Real.cos θ| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_neg]
    _ ≤ |(line p θ t).1| * 1 + |(line p θ t).2| * 1 := by
        gcongr
        · exact Real.abs_sin_le_one θ
        · exact Real.abs_cos_le_one θ
    _ ≤ 2 * ‖line p θ t‖ := by linarith

/-! ### Complex polar identity and the radial support theorem -/

/-- `∫_{r > 0} r Φ (r²) dr = (1/2) ∫_{u > 0} Φ u du`, complex-valued. -/
theorem integral_Ioi_mul_sq_complex (Φ : ℝ → ℂ) :
    ∫ r in Ioi (0 : ℝ), (r : ℂ) * Φ (r ^ 2) = (1 / 2 : ℂ) * ∫ u in Ioi (0 : ℝ), Φ u := by
  have h := integral_comp_rpow_Ioi_of_pos (g := Φ) (p := (2 : ℝ)) two_pos
  rw [← h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  have h1 : r ^ ((2 : ℝ) - 1) = r := by norm_num
  have h2 : r ^ (2 : ℝ) = r ^ 2 := by norm_num
  simp only [h1, h2, Complex.real_smul]
  push_cast
  ring

/-- **Polar coordinates for radial integrands**, complex-valued:
`∫_{ℝ²} Φ (y₁² + y₂²) dy = π ∫_{u > 0} Φ u du`. -/
theorem integral_sq_add_sq_complex (Φ : ℝ → ℂ) :
    ∫ y : ℝ × ℝ, Φ (y.1 ^ 2 + y.2 ^ 2) = (π : ℂ) * ∫ u in Ioi (0 : ℝ), Φ u := by
  rw [← integral_comp_polarCoord_symm]
  have hsymm : ∀ p : ℝ × ℝ,
      (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
    intro p
    simp only [polarCoord_symm_apply]
    have := Real.sin_sq_add_cos_sq p.2
    linear_combination p.1 ^ 2 * this
  simp_rw [hsymm, Complex.real_smul]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [htarget, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have := integral_prod_mul (μ := volume.restrict (Ioi (0 : ℝ)))
    (ν := volume.restrict (Ioo (-π) π)) (fun r : ℝ => (r : ℂ) * Φ (r ^ 2))
    (fun _ : ℝ => (1 : ℂ))
  simp only [mul_one] at this
  rw [this, integral_Ioi_mul_sq_complex]
  simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
    Real.volume_real_Ioo, Complex.real_smul, mul_one]
  rw [max_eq_left (by linarith [Real.pi_pos])]
  push_cast
  ring

/-- **Radial support theorem.** Let `Φ` be continuous and vanish for large arguments. If
`∫ Φ (q + t²) dt = 0` for every `q > A²` (the Radon transform of `x ↦ Φ (|x|²)` vanishes on every
line at distance `> A` from the origin), then `Φ s = 0` for every `s > A²`. -/
theorem radial_support {Φ : ℝ → ℂ} (hΦ : Continuous Φ) {M : ℝ} (hM : ∀ s, M < s → Φ s = 0)
    {A : ℝ} (h : ∀ q, A ^ 2 < q → ∫ t : ℝ, Φ (q + t ^ 2) = 0) :
    ∀ s, A ^ 2 < s → Φ s = 0 := by
  -- the compact-support integrability of `y ↦ Φ (c + |y|²)`
  have hint2 : ∀ c : ℝ, Integrable fun y : ℝ × ℝ => Φ (c + (y.1 ^ 2 + y.2 ^ 2)) := by
    intro c
    apply Continuous.integrable_of_hasCompactSupport (hΦ.comp (by fun_prop))
    apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) (|M| + |c| + 1))
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, not_le, Prod.norm_def] at hy
    apply hM
    have hsq : (|M| + |c| + 1) ^ 2 < y.1 ^ 2 + y.2 ^ 2 := by
      rcases lt_max_iff.mp hy with h | h
      · rw [Real.norm_eq_abs] at h
        have := pow_lt_pow_left₀ h (by positivity) two_ne_zero
        rw [sq_abs] at this
        nlinarith [sq_nonneg y.2]
      · rw [Real.norm_eq_abs] at h
        have := pow_lt_pow_left₀ h (by positivity) two_ne_zero
        rw [sq_abs] at this
        nlinarith [sq_nonneg y.1]
    nlinarith [neg_abs_le c, abs_nonneg c, le_abs_self M, abs_nonneg M]
  -- step 1: the tail integrals vanish
  have htail : ∀ s, A ^ 2 < s → ∫ u in Ioi (0 : ℝ), Φ (s + u) = 0 := by
    intro s hs
    have hfub : ∫ w : ℝ, ∫ t : ℝ, Φ (s + w ^ 2 + t ^ 2) =
        ∫ y : ℝ × ℝ, Φ (s + (y.1 ^ 2 + y.2 ^ 2)) := by
      rw [Measure.volume_eq_prod, integral_prod _
        (by simpa [Measure.volume_eq_prod] using hint2 s)]
      simp only [add_assoc]
    have hzero : ∫ w : ℝ, ∫ t : ℝ, Φ (s + w ^ 2 + t ^ 2) = 0 := by
      have : ∀ w : ℝ, ∫ t : ℝ, Φ (s + w ^ 2 + t ^ 2) = 0 := fun w =>
        h _ (by nlinarith [sq_nonneg w])
      simp [this]
    rw [hfub, integral_sq_add_sq_complex (fun u => Φ (s + u))] at hzero
    rcases mul_eq_zero.mp hzero with h0 | h0
    · exact absurd h0 (by exact_mod_cast Real.pi_ne_zero)
    · exact h0
  -- step 2: tails as interval integrals
  set K : ℝ := max M (A ^ 2) + 1
  have hK : ∀ s, s ≤ K → ∫ u in Ioi (0 : ℝ), Φ (s + u) = ∫ v in s..K, Φ v := by
    intro s hs
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioc 0 (K - s)) measurableSet_Ioi
      Ioc_subset_Ioi_self, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_add_left]
    · simp
    · intro u hu
      apply hM
      simp only [Set.mem_sdiff, mem_Ioi, mem_Ioc, not_and, not_le] at hu
      have := hu.2 hu.1
      have : M ≤ max M (A ^ 2) := le_max_left _ _
      linarith
  intro s hs
  by_cases hsK : K ≤ s
  · exact hM s (by have := le_max_left M (A ^ 2); linarith)
  push Not at hsK
  -- the function `J σ = ∫_σ^K Φ` vanishes near `s`
  have hJ : (fun σ => ∫ v in σ..K, Φ v) =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds hs hsK] with σ hσ
    rw [← hK σ hσ.2.le, htail σ hσ.1]
  have hderiv : HasDerivAt (fun σ => ∫ v in σ..K, Φ v) (-Φ s) s :=
    intervalIntegral.integral_hasDerivAt_left (hΦ.intervalIntegrable _ _)
      (hΦ.stronglyMeasurableAtFilter _ _) hΦ.continuousAt
  have h0 : HasDerivAt (fun σ => ∫ v in σ..K, Φ v) 0 s :=
    (hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq hJ
  have := hderiv.unique h0
  simpa using this

/-! ### Compact support along lines -/

/-- A compactly supported function vanishes outside some sup-norm ball. -/
theorem exists_radius_of_hasCompactSupport {E : Type*} [Zero E] {g : ℝ × ℝ → E}
    (hg : HasCompactSupport g) : ∃ R : ℝ, 0 < R ∧ ∀ x, R < ‖x‖ → x ∉ tsupport g := by
  obtain ⟨r, hr⟩ := hg.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  refine ⟨max r 1, by positivity, fun x hx hmem => ?_⟩
  have := hr hmem
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith [le_max_left r 1]

/-- A continuous function vanishing outside a ball is integrable along every line. -/
theorem integrable_comp_line {g : ℝ × ℝ → ℂ} (hg : Continuous g) {R : ℝ}
    (hR : ∀ x, R < ‖x‖ → g x = 0) (p θ : ℝ) : Integrable fun t => g (line p θ t) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact hg.comp (by unfold line; fun_prop)
  · apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (2 * R))
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right, not_le, Real.norm_eq_abs] at ht
    apply hR
    linarith [abs_le_two_mul_norm_line p θ t]

/-- The cutoff used to dominate integrands along lines. -/
noncomputable def lineCutoff {R : ℝ} (hR : 0 < R) : ContDiffBump (0 : ℝ) where
  rIn := 2 * R
  rOut := 2 * R + 1
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

theorem lineCutoff_eq_one {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : |t| ≤ 2 * R) :
    lineCutoff hR t = 1 :=
  (lineCutoff hR).one_of_mem_closedBall (by
    change dist t 0 ≤ 2 * R
    rwa [Real.dist_eq, sub_zero])

/-! ### Differentiation of the Radon transform in the distance variable -/

/-- The unit normal `(cos θ, sin θ)`. -/
noncomputable def nrm (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)

/-- The unit tangent `(-sin θ, cos θ)`. -/
noncomputable def tng (θ : ℝ) : ℝ × ℝ := (-Real.sin θ, Real.cos θ)

theorem hasDerivAt_line_p (p θ t : ℝ) : HasDerivAt (fun p => line p θ t) (nrm θ) p := by
  unfold line nrm
  refine HasDerivAt.prodMk ?_ ?_
  · simpa using ((hasDerivAt_id p).mul_const (Real.cos θ)).sub_const (t * Real.sin θ)
  · simpa using ((hasDerivAt_id p).mul_const (Real.sin θ)).add_const (t * Real.cos θ)

theorem hasDerivAt_line_t (p θ t : ℝ) : HasDerivAt (fun t => line p θ t) (tng θ) t := by
  unfold line tng
  refine HasDerivAt.prodMk ?_ ?_
  · simpa using ((hasDerivAt_id t).mul_const (Real.sin θ)).const_sub (p * Real.cos θ)
  · simpa using ((hasDerivAt_id t).mul_const (Real.cos θ)).const_add (p * Real.sin θ)

theorem norm_nrm_le (θ : ℝ) : ‖nrm θ‖ ≤ 1 := by
  simp only [nrm, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  exact ⟨Real.abs_cos_le_one θ, Real.abs_sin_le_one θ⟩

section Deriv

variable {f : ℝ × ℝ → ℂ}

/-- **The distance derivative of the Radon transform** is the Radon transform of the normal
derivative. -/
theorem hasDerivAt_radon (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (p θ : ℝ) :
    HasDerivAt (fun p => radon f (p, θ)) (radon (fun x => fderiv ℝ f x (nrm θ)) (p, θ)) p := by
  obtain ⟨R, hR, hRs⟩ := exists_radius_of_hasCompactSupport hfc
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hcd : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := hcd.bounded_above_of_compact_support (hfc.fderiv (𝕜 := ℝ))
  have hf0 : ∀ x, R < ‖x‖ → f x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport (hRs x hx)
  have hd0 : ∀ x, R < ‖x‖ → fderiv ℝ f x = 0 := fun x hx => fderiv_of_notMem_tsupport ℝ (hRs x hx)
  have hbound : ∀ q t, ‖fderiv ℝ f (line q θ t) (nrm θ)‖ ≤ C * lineCutoff hR t := by
    intro q t
    by_cases ht : |t| ≤ 2 * R
    · rw [lineCutoff_eq_one hR ht, mul_one]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      calc ‖fderiv ℝ f (line q θ t)‖ * ‖nrm θ‖ ≤ C * 1 := by
            gcongr
            · exact (norm_nonneg _).trans (hC 0)
            · exact hC _
            · exact norm_nrm_le θ
        _ = C := mul_one C
    · push Not at ht
      rw [hd0 _ (by linarith [abs_le_two_mul_norm_line q θ t])]
      simp only [zero_apply, norm_zero]
      exact mul_nonneg ((norm_nonneg _).trans (hC 0)) (lineCutoff hR).nonneg
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun q t => f (line q θ t)) (F' := fun q t => fderiv ℝ f (line q θ t) (nrm θ))
    (x₀ := p) (bound := fun t => C * lineCutoff hR t) (s := univ) univ_mem
    (Eventually.of_forall fun q =>
      (hf.continuous.comp (by unfold line; fun_prop)).aestronglyMeasurable)
    (integrable_comp_line hf.continuous hf0 p θ)
    ((Continuous.clm_apply (hcd.comp (by unfold line; fun_prop)) continuous_const
      ).aestronglyMeasurable)
    (Eventually.of_forall fun t q _ => hbound q t)
    (((lineCutoff hR).continuous.integrable_of_hasCompactSupport
      (lineCutoff hR).hasCompactSupport).const_mul C)
    (Eventually.of_forall fun t q _ =>
      (hfd (line q θ t)).hasFDerivAt.comp_hasDerivAt q (hasDerivAt_line_p q θ t))
  exact key.2

/-- The integral of a tangential derivative along the line vanishes. -/
theorem radon_fderiv_tng (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (p θ : ℝ) :
    radon (fun x => fderiv ℝ f x (tng θ)) (p, θ) = 0 := by
  obtain ⟨R, hR, hRs⟩ := exists_radius_of_hasCompactSupport hfc
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hcd : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hf0 : ∀ x, R < ‖x‖ → f x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport (hRs x hx)
  have hd0 : ∀ x, R < ‖x‖ → fderiv ℝ f x (tng θ) = 0 := fun x hx => by
    rw [fderiv_of_notMem_tsupport ℝ (hRs x hx)]; rfl
  rw [radon_eq_integral_line]
  exact integral_eq_zero_of_hasDerivAt_of_integrable
    (fun t => (hfd (line p θ t)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line_t p θ t))
    (integrable_comp_line (hcd.clm_apply continuous_const) hd0 p θ)
    (integrable_comp_line hf.continuous hf0 p θ)

end Deriv

/-! ### The Cauchy–Riemann operator `∂_z` -/

/-- `∂_z f = (1/2) (∂₁ f - i ∂₂ f)`. -/
noncomputable def dz (f : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f x (1, 0) - Complex.I * fderiv ℝ f x (0, 1))

/-- Decomposition of `∂₁ - i ∂₂` into normal and tangential derivatives. -/
theorem fderiv_decomp (L : ℝ × ℝ →L[ℝ] ℂ) (θ : ℝ) :
    L (1, 0) - Complex.I * L (0, 1) =
      ((Real.cos θ : ℂ) - Complex.I * Real.sin θ) * L (nrm θ) +
        (-(Real.sin θ : ℂ) - Complex.I * Real.cos θ) * L (tng θ) := by
  have hn : nrm θ = Real.cos θ • ((1 : ℝ), (0 : ℝ)) + Real.sin θ • ((0 : ℝ), (1 : ℝ)) := by
    simp [nrm]
  have ht : tng θ = (-Real.sin θ) • ((1 : ℝ), (0 : ℝ)) + Real.cos θ • ((0 : ℝ), (1 : ℝ)) := by
    simp [tng]
  rw [hn, ht, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  simp only [Complex.real_smul, Complex.ofReal_neg]
  have h1 : ((Real.sin θ : ℂ)) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  linear_combination (-(L (1, 0)) + Complex.I * L (0, 1)) * h1 + 0 * Complex.I_sq

section Dz

variable {f : ℝ × ℝ → ℂ}

theorem contDiff_dz (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dz f) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  unfold dz
  exact contDiff_const.mul ((hD.clm_apply contDiff_const).sub
    (contDiff_const.mul (hD.clm_apply contDiff_const)))

theorem dz_eq_zero_of_notMem_tsupport {x : ℝ × ℝ} (hx : x ∉ tsupport f) : dz f x = 0 := by
  simp [dz, fderiv_of_notMem_tsupport ℝ hx]

theorem hasCompactSupport_dz (hfc : HasCompactSupport f) : HasCompactSupport (dz f) :=
  HasCompactSupport.intro hfc fun _ hx => dz_eq_zero_of_notMem_tsupport hx

/-- **`∂_z` intertwines with the distance derivative**:
`R (∂_z f) (p, θ) = (1/2) e^{-iθ} ∂_p R f (p, θ)`. -/
theorem radon_dz (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (p θ : ℝ) :
    radon (dz f) (p, θ) =
      (1 / 2 : ℂ) * ((Real.cos θ : ℂ) - Complex.I * Real.sin θ) *
        radon (fun x => fderiv ℝ f x (nrm θ)) (p, θ) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  obtain ⟨R, hR, hRs⟩ := exists_radius_of_hasCompactSupport hfc
  have hcd : Continuous (fderiv ℝ f) := hf1.continuous_fderiv one_ne_zero
  have hd0 : ∀ v, ∀ x, R < ‖x‖ → fderiv ℝ f x v = 0 := fun v x hx => by
    rw [fderiv_of_notMem_tsupport ℝ (hRs x hx)]; rfl
  have hint : ∀ v, Integrable fun t => fderiv ℝ f (line p θ t) v := fun v =>
    integrable_comp_line (hcd.clm_apply continuous_const) (hd0 v) p θ
  have hpt : ∀ t, dz f (line p θ t) =
      (1 / 2 : ℂ) * ((Real.cos θ : ℂ) - Complex.I * Real.sin θ) *
          fderiv ℝ f (line p θ t) (nrm θ) +
        (1 / 2 : ℂ) * (-(Real.sin θ : ℂ) - Complex.I * Real.cos θ) *
          fderiv ℝ f (line p θ t) (tng θ) := by
    intro t
    simp only [dz, fderiv_decomp _ θ]
    ring
  rw [radon_eq_integral_line, funext hpt, integral_add ((hint _).const_mul _)
    ((hint _).const_mul _), integral_const_mul, integral_const_mul]
  have := radon_fderiv_tng hf1 hfc p θ
  rw [radon_eq_integral_line] at this
  rw [this, mul_zero, add_zero]
  rfl

/-- Vanishing of the Radon transform on all lines at distance `> A` passes to `∂_z f`. -/
theorem radon_dz_eq_zero (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {A : ℝ}
    (h : ∀ p θ : ℝ, A < |p| → radon f (p, θ) = 0) :
    ∀ p θ : ℝ, A < |p| → radon (dz f) (p, θ) = 0 := by
  intro p θ hp
  rw [radon_dz hf hfc]
  have hopen : IsOpen {q : ℝ | A < |q|} := isOpen_lt continuous_const continuous_abs
  have hev : (fun q => radon f (q, θ)) =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact h q θ hq
  have h1 := hasDerivAt_radon (hf.of_le (by simp)) hfc p θ
  have h2 : HasDerivAt (fun q => radon f (q, θ)) 0 p :=
    (hasDerivAt_const p (0 : ℂ)).congr_of_eventuallyEq hev
  rw [h1.unique h2, mul_zero]

end Dz

/-- Rotation of the plane by the angle `β`. -/
noncomputable def rotL (β : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Real.cos β • ContinuousLinearMap.fst ℝ ℝ ℝ - Real.sin β • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (Real.sin β • ContinuousLinearMap.fst ℝ ℝ ℝ + Real.cos β • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem rotL_apply (β : ℝ) (x : ℝ × ℝ) :
    rotL β x = (Real.cos β * x.1 - Real.sin β * x.2, Real.sin β * x.1 + Real.cos β * x.2) := by
  simp [rotL]

theorem rotL_line (β p θ t : ℝ) : rotL β (line p θ t) = line p (θ + β) t := by
  simp only [rotL_apply, line, Real.cos_add, Real.sin_add, Prod.mk.injEq]
  constructor <;> ring

theorem nsq_rotL (β : ℝ) (x : ℝ × ℝ) : nsq (rotL β x) = nsq x := by
  simp only [rotL_apply, nsq]
  have := Real.sin_sq_add_cos_sq β
  linear_combination (x.1 ^ 2 + x.2 ^ 2) * this

theorem rotL_rotL (α β : ℝ) (x : ℝ × ℝ) : rotL α (rotL β x) = rotL (β + α) x := by
  simp only [rotL_apply, Real.cos_add, Real.sin_add, Prod.mk.injEq]
  constructor <;> ring

theorem rotL_zero (x : ℝ × ℝ) : rotL 0 x = x := by simp [rotL_apply]

theorem rotL_add_two_pi (β : ℝ) : rotL (β + 2 * π) = rotL β := by
  ext <;> simp [rotL_apply]

theorem contDiff_rotP : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => rotL q.1 q.2 := by
  simp only [rotL_apply]
  fun_prop

theorem radon_comp_rotL (f : ℝ × ℝ → ℂ) (β p θ : ℝ) :
    radon (fun x => f (rotL β x)) (p, θ) = radon f (p, θ + β) := by
  simp only [radon_eq_integral_line, rotL_line]

theorem dz_comp_rotL {f : ℝ × ℝ → ℂ} (β : ℝ) {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f (rotL β x)) :
    dz (fun y => f (rotL β y)) x = Complex.exp (β * Complex.I) * dz f (rotL β x) := by
  have h : fderiv ℝ (fun y => f (rotL β y)) x = (fderiv ℝ f (rotL β x)).comp (rotL β) := by
    have := fderiv_comp x hf (rotL β).differentiableAt
    rw [ContinuousLinearMap.fderiv] at this
    exact this
  have e1 : rotL β (1, 0) = Real.cos β • ((1 : ℝ), (0 : ℝ)) + Real.sin β • ((0 : ℝ), (1 : ℝ)) := by
    simp [rotL_apply]
  have e2 : rotL β (0, 1) =
      (-Real.sin β) • ((1 : ℝ), (0 : ℝ)) + Real.cos β • ((0 : ℝ), (1 : ℝ)) := by
    simp [rotL_apply]
  simp only [dz, h, ContinuousLinearMap.comp_apply, e1, e2, map_add, map_smul,
    Complex.real_smul, Complex.ofReal_neg]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  linear_combination (1 / 2 : ℂ) * (fderiv ℝ f (rotL β x) (0, 1)) * Real.sin β * Complex.I_sq

/-! ### Angular modes -/

/-- A smooth cutoff equal to `1` on `[0, 2π]`. -/
noncomputable def angCutoff : ContDiffBump (π : ℝ) where
  rIn := 4
  rOut := 5
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

theorem angCutoff_eq_one {β : ℝ} (hβ : β ∈ Icc 0 (2 * π)) : angCutoff β = 1 :=
  angCutoff.one_of_mem_closedBall (by
    change dist β π ≤ 4
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hβ.1, hβ.2, Real.pi_le_four])

theorem abs_le_of_angCutoff_ne_zero {β : ℝ} (h : angCutoff β ≠ 0) : |β| ≤ 9 := by
  have : β ∈ Metric.ball π 5 := by
    rw [← (show angCutoff.rOut = 5 from rfl), ← angCutoff.support_eq]; exact h
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at this
  rw [abs_le]; constructor <;> linarith [Real.pi_le_four, Real.pi_pos]

/-- The `n`-th angular mode `∫₀^{2π} e^{-inβ} f(rot_β x) dβ`. -/
noncomputable def mode (n : ℤ) (f : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ :=
  ∫ β in (0 : ℝ)..2 * π, Complex.exp (-(n * β * Complex.I)) * f (rotL β x)

/-- The cut-off integrand of the mode, a function of `(β, x)`. -/
noncomputable def modeKer (n : ℤ) (f : ℝ × ℝ → ℂ) (q : ℝ × (ℝ × ℝ)) : ℂ :=
  angCutoff q.1 • (Complex.exp (-(n * q.1 * Complex.I)) * f (rotL q.1 q.2))

theorem mode_eq (n : ℤ) (f : ℝ × ℝ → ℂ) (x : ℝ × ℝ) :
    mode n f x = ∫ β, angCutoff β • modeKer n f (β, x) ∂(volume.restrict (Ioc 0 (2 * π))) := by
  rw [mode, intervalIntegral.integral_of_le (by positivity)]
  refine setIntegral_congr_fun measurableSet_Ioc fun β hβ => ?_
  simp [modeKer, angCutoff_eq_one (Ioc_subset_Icc_self hβ)]

theorem norm_le_of_nsq_le {x : ℝ × ℝ} {r : ℝ} (hr : 0 ≤ r) (h : nsq x ≤ r ^ 2) : ‖x‖ ≤ r := by
  unfold nsq at h
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg x.1, sq_nonneg x.2]

section Modes

variable {f : ℝ × ℝ → ℂ}

theorem continuous_modeKer (hf : Continuous f) (n : ℤ) : Continuous (modeKer n f) := by
  unfold modeKer
  have : Continuous fun q : ℝ × (ℝ × ℝ) => rotL q.1 q.2 := contDiff_rotP.continuous
  have hc : Continuous fun q : ℝ × (ℝ × ℝ) => angCutoff q.1 :=
    angCutoff.continuous.comp continuous_fst
  fun_prop

theorem contDiff_modeKer (hf : ContDiff ℝ ∞ f) (n : ℤ) : ContDiff ℝ ∞ (modeKer n f) := by
  unfold modeKer
  have h1 : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => f (rotL q.1 q.2) := hf.comp contDiff_rotP
  have h2 : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => angCutoff q.1 :=
    angCutoff.contDiff.comp contDiff_fst
  have h3 : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => Complex.exp (-(n * q.1 * Complex.I)) := by
    apply Complex.contDiff_exp.comp
    have : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => (q.1 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    exact ((contDiff_const.mul this).mul contDiff_const).neg
  exact h2.smul (h3.mul h1)

theorem modeKer_eq_zero {R : ℝ} (hR : ∀ x, R < ‖x‖ → f x = 0) (hR0 : 0 < R) (n : ℤ)
    {q : ℝ × (ℝ × ℝ)} (hq : 9 + 2 * R < ‖q‖) : modeKer n f q = 0 := by
  unfold modeKer
  by_cases hc : angCutoff q.1 = 0
  · rw [hc, zero_smul]
  have h1 := abs_le_of_angCutoff_ne_zero hc
  have h2 : 2 * R < ‖q.2‖ := by
    rw [Prod.norm_def] at hq
    rcases lt_max_iff.mp hq with h | h
    · rw [Real.norm_eq_abs] at h; linarith
    · linarith
  have h3 : 2 * R ^ 2 < nsq q.2 := by
    by_contra h
    push Not at h
    have := norm_le_of_nsq_le (by positivity : (0 : ℝ) ≤ 2 * R) (by nlinarith)
    linarith
  rw [eq_zero_of_nsq hR (by rwa [nsq_rotL]), mul_zero, smul_zero]

theorem hasCompactSupport_modeKer (hfc : HasCompactSupport f) (n : ℤ) :
    HasCompactSupport (modeKer n f) := by
  obtain ⟨R, hR0, hR⟩ := exists_radius_of_hasCompactSupport hfc
  have hR' : ∀ x, R < ‖x‖ → f x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport (hR x hx)
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × (ℝ × ℝ)) (9 + 2 * R))
  intro q hq
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hq
  exact modeKer_eq_zero hR' hR0 n hq

theorem contDiff_mode (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (n : ℤ) :
    ContDiff ℝ ∞ (mode n f) := by
  have := contDiff_integral_smul_comp_of_contDiff_of_hasCompactSupport
    (volume.restrict (Ioc 0 (2 * π))) (fun β : ℝ => β) continuous_id (fun β => angCutoff β)
    angCutoff.continuous angCutoff.hasCompactSupport (modeKer n f)
    (contDiff_modeKer hf n) (hasCompactSupport_modeKer hfc n)
  convert this using 1
  funext x
  exact mode_eq n f x

theorem mode_eq_zero_of_nsq {R : ℝ} (hR : ∀ x, R < ‖x‖ → f x = 0) (n : ℤ) {x : ℝ × ℝ}
    (hx : 2 * R ^ 2 < nsq x) : mode n f x = 0 := by
  unfold mode
  have : ∀ β : ℝ, Complex.exp (-(n * β * Complex.I)) * f (rotL β x) = 0 := fun β => by
    rw [eq_zero_of_nsq hR (by rwa [nsq_rotL]), mul_zero]
  simp [this]

theorem hasCompactSupport_mode (hfc : HasCompactSupport f) (n : ℤ) :
    HasCompactSupport (mode n f) := by
  obtain ⟨R, hR0, hR⟩ := exists_radius_of_hasCompactSupport hfc
  have hR' : ∀ x, R < ‖x‖ → f x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport (hR x hx)
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) (2 * R))
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  apply mode_eq_zero_of_nsq hR' n
  rw [Prod.norm_def] at hx
  unfold nsq
  rcases lt_max_iff.mp hx with h | h <;> rw [Real.norm_eq_abs] at h <;>
    nlinarith [sq_abs x.1, sq_abs x.2, abs_nonneg x.1, abs_nonneg x.2, sq_nonneg x.1,
      sq_nonneg x.2]

end Modes

section ModesRadon

variable {f : ℝ × ℝ → ℂ}

theorem radon_mode_eq_zero (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {A : ℝ}
    (h : ∀ p θ : ℝ, A < |p| → radon f (p, θ) = 0) (n : ℤ) :
    ∀ p θ : ℝ, A < |p| → radon (mode n f) (p, θ) = 0 := by
  intro p θ hp
  obtain ⟨R, hR0, hR⟩ := exists_radius_of_hasCompactSupport hfc
  have hR' : ∀ x, R < ‖x‖ → f x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport (hR x hx)
  let F : ℝ → ℝ → ℂ := fun t β => angCutoff β • modeKer n f (β, line p θ t)
  have hFc : Continuous F.uncurry := by
    have hl : Continuous fun q : ℝ × ℝ => ((q.2, line p θ q.1) : ℝ × (ℝ × ℝ)) := by
      unfold line; fun_prop
    exact (angCutoff.continuous.comp continuous_snd).smul
      ((continuous_modeKer hf.continuous n).comp hl)
  have hFs : HasCompactSupport F.uncurry := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) (2 * (9 + 2 * R)))
    intro q hq
    rw [Metric.mem_closedBall, dist_zero_right, not_le, Prod.norm_def] at hq
    change angCutoff q.2 • modeKer n f (q.2, line p θ q.1) = 0
    apply smul_eq_zero_of_right
    apply modeKer_eq_zero hR' hR0 n
    rw [Prod.norm_def, lt_max_iff]
    rcases lt_max_iff.mp hq with h1 | h1
    · right
      have := abs_le_two_mul_norm_line p θ q.1
      rw [Real.norm_eq_abs] at h1
      linarith
    · left
      rw [Real.norm_eq_abs] at h1 ⊢
      linarith
  have hswap := integral_integral_swap_of_hasCompactSupport hFc hFs (μ := volume)
    (ν := volume.restrict (Ioc 0 (2 * π)))
  have hlhs : radon (mode n f) (p, θ) = ∫ t, ∫ β, F t β ∂(volume.restrict (Ioc 0 (2 * π))) := by
    rw [radon_eq_integral_line]
    congr 1; funext t
    exact mode_eq n f _
  rw [hlhs, hswap]
  have : ∀ β, ∫ t, F t β = 0 := by
    intro β
    simp only [F, modeKer, rotL_line]
    rw [integral_smul, integral_smul, integral_const_mul]
    have := h p (θ + β) hp
    rw [radon_eq_integral_line] at this
    rw [this, mul_zero, smul_zero, smul_zero]
  simp [this]

theorem mode_periodic_integrand (n : ℤ) (f : ℝ × ℝ → ℂ) (x : ℝ × ℝ) :
    Function.Periodic (fun β : ℝ => Complex.exp (-(n * β * Complex.I)) * f (rotL β x))
      (2 * π) := by
  intro β
  simp only [rotL_add_two_pi]
  congr 1
  rw [show -((n : ℂ) * ((β + 2 * π : ℝ) : ℂ) * Complex.I) =
      -(n * β * Complex.I) + ((-n : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem mode_rotL (n : ℤ) (f : ℝ × ℝ → ℂ) (α : ℝ) (x : ℝ × ℝ) :
    mode n f (rotL α x) = Complex.exp (n * α * Complex.I) * mode n f x := by
  unfold mode
  have h1 : ∀ β : ℝ, Complex.exp (-(n * β * Complex.I)) * f (rotL β (rotL α x)) =
      Complex.exp (n * α * Complex.I) *
        (Complex.exp (-(n * ((β + α : ℝ) : ℂ) * Complex.I)) * f (rotL (β + α) x)) := by
    intro β
    have he : -((n : ℂ) * (β : ℂ) * Complex.I) =
        (n : ℂ) * (α : ℂ) * Complex.I + -((n : ℂ) * ((β + α : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [rotL_rotL, add_comm α β, ← mul_assoc, ← Complex.exp_add, ← he]
  set g : ℝ → ℂ := fun β => Complex.exp (-(n * (β : ℂ) * Complex.I)) * f (rotL β x) with hg
  have hper : Function.Periodic g (2 * π) := mode_periodic_integrand n f x
  have h2 : ∫ β in (0 : ℝ)..2 * π, g (β + α) = ∫ β in (0 : ℝ)..2 * π, g β := by
    rw [intervalIntegral.integral_comp_add_right g α, zero_add, add_comm (2 * π) α]
    have := hper.intervalIntegral_add_eq α 0
    rwa [zero_add] at this
  calc (∫ β in (0 : ℝ)..2 * π, Complex.exp (-(n * β * Complex.I)) * f (rotL β (rotL α x)))
      = ∫ β in (0 : ℝ)..2 * π, Complex.exp (n * α * Complex.I) * g (β + α) :=
        intervalIntegral.integral_congr fun β _ => h1 β
    _ = Complex.exp (n * α * Complex.I) * ∫ β in (0 : ℝ)..2 * π, g β := by
        rw [intervalIntegral.integral_const_mul, h2]

end ModesRadon

/-! ### Rotation weights and radial functions -/

section Weights

theorem dz_const_mul {g : ℝ × ℝ → ℂ} {x : ℝ × ℝ} (hg : DifferentiableAt ℝ g x) (c : ℂ) :
    dz (fun y => c * g y) x = c * dz g x := by
  simp only [dz, fderiv_const_mul hg c, smul_apply, smul_eq_mul]
  ring

theorem dz_weight {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g) {k : ℤ}
    (hw : ∀ α x, g (rotL α x) = Complex.exp (k * α * Complex.I) * g x) :
    ∀ α x, dz g (rotL α x) = Complex.exp (((k - 1 : ℤ) : ℂ) * α * Complex.I) * dz g x := by
  intro α x
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have h1 := dz_comp_rotL α (hd (rotL α x))
  have h2 : (fun y => g (rotL α y)) = fun y => Complex.exp (k * α * Complex.I) * g y :=
    funext (hw α)
  rw [h2, dz_const_mul (hd x)] at h1
  have h3 : Complex.exp (((k - 1 : ℤ) : ℂ) * α * Complex.I) =
      Complex.exp (-(α * Complex.I)) * Complex.exp (k * α * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h3, mul_assoc, h1, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
    one_mul]

theorem iterate_dz_weight {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g) {k : ℤ}
    (hw : ∀ α x, g (rotL α x) = Complex.exp (k * α * Complex.I) * g x) (j : ℕ) :
    ContDiff ℝ ∞ (dz^[j] g) ∧ ∀ α x, dz^[j] g (rotL α x) =
      Complex.exp (((k - j : ℤ) : ℂ) * α * Complex.I) * dz^[j] g x := by
  induction j with
  | zero => exact ⟨hg, fun α x => by simpa using hw α x⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨contDiff_dz ih.1, ?_⟩
    have := dz_weight ih.1 ih.2
    intro α x
    rw [this α x]
    congr 3
    push_cast; ring

theorem eq_radial {G : ℝ × ℝ → ℂ} (hG : ∀ α x, G (rotL α x) = G x) (x : ℝ × ℝ) :
    G x = G (Real.sqrt (nsq x), 0) := by
  by_cases hx : x = 0
  · subst hx; simp [nsq]; rfl
  set z : ℂ := ⟨x.1, x.2⟩ with hz
  have hz0 : z ≠ 0 := by
    intro h
    apply hx
    have h1 : x.1 = 0 := by simpa [hz] using congrArg Complex.re h
    have h2 : x.2 = 0 := by simpa [hz] using congrArg Complex.im h
    exact Prod.ext h1 h2
  have hn : ‖z‖ = Real.sqrt (nsq x) := by
    rw [Complex.norm_def, Complex.normSq_apply, nsq]; congr 1; simp [hz]; ring
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
  have hr : rotL (Complex.arg z) (Real.sqrt (nsq x), 0) = x := by
    rw [rotL_apply, Complex.cos_arg hz0, Complex.sin_arg, ← hn]
    have hnz' : ‖(⟨x.1, x.2⟩ : ℂ)‖ ≠ 0 := hnz
    ext <;> simp [hz] <;> field_simp
  rw [← hr, hG]
  simp [hr]

end Weights

theorem radial_vanish {G : ℝ × ℝ → ℂ} (hG : Continuous G) (hGc : HasCompactSupport G)
    (hinv : ∀ α x, G (rotL α x) = G x) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ p θ : ℝ, A < |p| → radon G (p, θ) = 0) : ∀ x, A ^ 2 < nsq x → G x = 0 := by
  obtain ⟨R, hR0, hR⟩ := exists_radius_of_hasCompactSupport hGc
  have hR' : ∀ x, R < ‖x‖ → G x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport (hR x hx)
  set Φ : ℝ → ℂ := fun s => G (Real.sqrt s, 0) with hΦ
  have hΦc : Continuous Φ := hG.comp (by fun_prop)
  have hΦM : ∀ s, R ^ 2 < s → Φ s = 0 := by
    intro s hs
    apply hR'
    rw [Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      max_eq_left (Real.sqrt_nonneg _)]
    exact (Real.lt_sqrt hR0.le).mpr hs
  have hrad : ∀ x, G x = Φ (nsq x) := fun x => eq_radial hinv x
  have hint : ∀ q, A ^ 2 < q → ∫ t : ℝ, Φ (q + t ^ 2) = 0 := by
    intro q hq
    have hq0 : 0 ≤ q := le_trans (sq_nonneg A) hq.le
    have h1 := h (Real.sqrt q) 0 (by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact (Real.lt_sqrt hA).mpr hq)
    rw [radon_eq_integral_line] at h1
    simp_rw [hrad, nsq_line, Real.sq_sqrt hq0] at h1
    exact h1
  intro x hx
  rw [hrad]
  exact radial_support hΦc hΦM hint _ hx

/-! ### Exterior identity principle for `∂_z` -/

section Exterior

open ComplexConjugate

theorem hasDerivAt_conj_comp {w : ℝ × ℝ → ℂ} {z : ℂ}
    (hw : DifferentiableAt ℝ w (z.re, z.im)) (h : dz w (z.re, z.im) = 0) :
    DifferentiableAt ℂ (fun u : ℂ => conj (w (u.re, u.im))) z := by
  set L := fderiv ℝ w (z.re, z.im) with hL
  have hW : HasFDerivAt (fun u : ℂ => conj (w (u.re, u.im)))
      ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.comp
        (L.comp (Complex.equivRealProdCLM : ℂ ≃L[ℝ] ℝ × ℝ).toContinuousLinearMap)) z := by
    have h1 : HasFDerivAt (fun u : ℂ => w (Complex.equivRealProdCLM u))
        (L.comp (Complex.equivRealProdCLM : ℂ ≃L[ℝ] ℝ × ℝ).toContinuousLinearMap) z :=
      hw.hasFDerivAt.comp z (Complex.equivRealProdCLM.hasFDerivAt)
    exact (Complex.conjCLE.hasFDerivAt).comp z h1
  have hrel : L (0, 1) = -Complex.I * L (1, 0) := by
    unfold dz at h
    rw [← hL] at h
    have : L (1, 0) = Complex.I * L (0, 1) := by
      have := h
      field_simp at this
      linear_combination this
    rw [this, ← mul_assoc]
    simp
  set a : ℂ := conj (L (1, 0))
  refine (hasFDerivAt_of_restrictScalars ℝ hW ?_).differentiableAt (f' := a • 1)
  refine ContinuousLinearMap.ext fun u => ?_
  have hu : ((u.re, u.im) : ℝ × ℝ) = u.re • ((1 : ℝ), (0 : ℝ)) + u.im • ((0 : ℝ), (1 : ℝ)) := by
    simp
  simp only [ContinuousLinearMap.coe_restrictScalars', smul_apply,
    one_apply_eq_self, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
    Function.comp_apply, Complex.equivRealProdCLM_apply, Complex.conjCLE_apply, hu, map_add,
    map_smul, hrel, Complex.real_smul, smul_eq_mul, a]
  simp only [map_mul, Complex.conj_ofReal, map_neg, Complex.conj_I]
  conv_lhs => rw [← Complex.re_add_im u]
  ring

theorem eq_zero_of_dz_eq_zero {w : ℝ × ℝ → ℂ} (hw : Differentiable ℝ w)
    (hwc : HasCompactSupport w) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ x, A ^ 2 < nsq x → dz w x = 0) : ∀ x, A ^ 2 < nsq x → w x = 0 := by
  obtain ⟨R, hR0, hR⟩ := exists_radius_of_hasCompactSupport hwc
  have hR' : ∀ x, R < ‖x‖ → w x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport (hR x hx)
  intro x0 hx0
  set N0 := nsq x0 with hN0
  have hN0pos : 0 < N0 := lt_of_le_of_lt (sq_nonneg A) hx0
  have hsq : A < Real.sqrt N0 := (Real.lt_sqrt hA).mpr hx0
  set W : ℂ → ℂ := fun u => conj (w (u.re, u.im)) with hWdef
  let ℓ : ℂ → ℝ := fun u => u.re * x0.1 + u.im * x0.2
  set U : Set ℂ := {u | A * Real.sqrt N0 < ℓ u} with hU
  have hUsub : ∀ u ∈ U, A ^ 2 < nsq (u.re, u.im) := by
    intro u hu
    have hu' : A * Real.sqrt N0 < ℓ u := hu
    have hcs : (ℓ u) ^ 2 ≤ nsq (u.re, u.im) * N0 := by
      simp only [ℓ, nsq, hN0]
      nlinarith [sq_nonneg (u.re * x0.2 - u.im * x0.1)]
    have h0 : 0 ≤ A * Real.sqrt N0 := by positivity
    have h1 : (A * Real.sqrt N0) ^ 2 < (ℓ u) ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt hN0pos.le] at h1
    nlinarith
  have hUopen : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hUconv : Convex ℝ U := by
    apply convex_halfSpace_gt
    refine ⟨fun u v => ?_, fun c u => ?_⟩
    · simp only [ℓ, Complex.add_re, Complex.add_im]; ring
    · simp only [ℓ, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring
  have hdiff : DifferentiableOn ℂ W U := fun u hu =>
    (hasDerivAt_conj_comp (hw _) (h _ (hUsub u hu))).differentiableWithinAt
  have han := hdiff.analyticOnNhd hUopen
  set μ : ℝ := 1 + (2 * R ^ 2 + 1) / N0 with hμ
  set z1 : ℂ := ⟨μ * x0.1, μ * x0.2⟩ with hz1
  have hμN : μ * N0 = N0 + 2 * R ^ 2 + 1 := by
    rw [hμ]; field_simp; ring
  have hμ1 : 1 ≤ μ := by rw [hμ]; have : 0 ≤ (2 * R ^ 2 + 1) / N0 := by positivity
                         linarith
  have hz1U : z1 ∈ U := by
    change A * Real.sqrt N0 < μ * x0.1 * x0.1 + μ * x0.2 * x0.2
    have : μ * x0.1 * x0.1 + μ * x0.2 * x0.2 = μ * N0 := by rw [hN0, nsq]; ring
    rw [this, hμN]
    have h2 : A * Real.sqrt N0 < Real.sqrt N0 * Real.sqrt N0 :=
      mul_lt_mul_of_pos_right hsq (Real.sqrt_pos.mpr hN0pos)
    rw [Real.mul_self_sqrt hN0pos.le] at h2
    nlinarith
  have hev : W =ᶠ[𝓝 z1] 0 := by
    have hV : IsOpen {u : ℂ | 2 * R ^ 2 < nsq (u.re, u.im)} :=
      isOpen_lt continuous_const (by unfold nsq; fun_prop)
    have hz1V : z1 ∈ {u : ℂ | 2 * R ^ 2 < nsq (u.re, u.im)} := by
      change 2 * R ^ 2 < (μ * x0.1) ^ 2 + (μ * x0.2) ^ 2
      have : (μ * x0.1) ^ 2 + (μ * x0.2) ^ 2 = μ * (μ * N0) := by rw [hN0, nsq]; ring
      rw [this, hμN]
      nlinarith
    filter_upwards [hV.mem_nhds hz1V] with u hu
    simp only [hWdef, Pi.zero_apply, map_eq_zero]
    exact eq_zero_of_nsq hR' hu
  have hz0U : (⟨x0.1, x0.2⟩ : ℂ) ∈ U := by
    change A * Real.sqrt N0 < x0.1 * x0.1 + x0.2 * x0.2
    have h2 : A * Real.sqrt N0 < Real.sqrt N0 * Real.sqrt N0 :=
      mul_lt_mul_of_pos_right hsq (Real.sqrt_pos.mpr hN0pos)
    rw [Real.mul_self_sqrt hN0pos.le] at h2
    have : x0.1 * x0.1 + x0.2 * x0.2 = N0 := by rw [hN0, nsq]; ring
    linarith
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUconv.isPreconnected hz1U hev hz0U
  simpa [hWdef] using this

end Exterior


theorem eq_zero_of_fourier {φ : ℝ → ℂ} (hφ : Continuous φ) (hp : Function.Periodic φ (2 * π))
    (h : ∀ m : ℤ, ∫ β in (0 : ℝ)..2 * π, Complex.exp (-(m * β * Complex.I)) * φ β = 0)
    (x : ℝ) : φ x = 0 := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  have hpos : (0 : ℝ) < 2 * π := by positivity
  let F : C(AddCircle (2 * π), ℂ) :=
    ⟨AddCircle.liftIco (2 * π) 0 φ,
      AddCircle.liftIco_continuous (by simpa using (hp 0).symm) hφ.continuousOn⟩
  have hF : ∀ y : ℝ, F y = φ y := by
    intro y
    have h1 : ((toIcoMod hpos 0 y : ℝ) : AddCircle (2 * π)) = (y : AddCircle (2 * π)) := by
      rw [← self_sub_toIcoDiv_zsmul hpos 0 y, AddCircle.coe_sub, AddCircle.coe_zsmul,
        AddCircle.coe_period, smul_zero, sub_zero]
    change AddCircle.liftIco (2 * π) 0 φ (y : AddCircle (2 * π)) = φ y
    rw [← h1, AddCircle.liftIco_coe_apply (by simpa using toIcoMod_mem_Ico hpos 0 y),
      ← self_sub_toIcoDiv_zsmul hpos 0 y, hp.sub_zsmul_eq]
  have hc : ∀ m, fourierCoeff F m = 0 := by
    intro m
    rw [fourierCoeff_eq_intervalIntegral _ m 0, zero_add]
    have : ∀ β : ℝ, fourier (-m) (β : AddCircle (2 * π)) • F β
        = Complex.exp (-(m * β * Complex.I)) * φ β := by
      intro β
      rw [fourier_coe_apply, hF, smul_eq_mul]
      congr 2
      push_cast
      field_simp
    simp_rw [this, h m, smul_zero]
  have hsum : Summable (fourierCoeff F) := by
    rw [show fourierCoeff F = 0 from funext hc]; exact summable_zero
  have := has_pointwise_sum_fourier_series_of_summable hsum x
  simp only [hc, zero_smul] at this
  rw [← hF]
  exact (hasSum_zero.unique this).symm

/-! ### Helgason's support theorem for discs -/

section Assembly

open ComplexConjugate

variable {f : ℝ × ℝ → ℂ}

theorem iterate_dz_radon (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {A : ℝ}
    (h : ∀ p θ : ℝ, A < |p| → radon f (p, θ) = 0) (j : ℕ) :
    ContDiff ℝ ∞ (dz^[j] f) ∧ HasCompactSupport (dz^[j] f) ∧
      ∀ p θ : ℝ, A < |p| → radon (dz^[j] f) (p, θ) = 0 := by
  induction j with
  | zero => exact ⟨hf, hfc, h⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨contDiff_dz ih.1, hasCompactSupport_dz ih.2.1, radon_dz_eq_zero ih.1 ih.2.1 ih.2.2⟩

theorem mode_vanish (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ p θ : ℝ, A < |p| → radon f (p, θ) = 0) (n : ℕ) :
    ∀ x, A ^ 2 < nsq x → mode n f x = 0 := by
  set g := mode n f with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_mode hf hfc n
  have hgc : HasCompactSupport g := hasCompactSupport_mode hfc n
  have hgr := radon_mode_eq_zero hf hfc h n
  have hgw : ∀ α x, g (rotL α x) = Complex.exp ((n : ℤ) * α * Complex.I) * g x :=
    fun α x => mode_rotL n f α x
  have key : ∀ k, k ≤ n → ∀ x, A ^ 2 < nsq x → dz^[n - k] g x = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      have hw := (iterate_dz_weight hgs hgw n).2
      have hr := iterate_dz_radon hgs hgc hgr n
      simp only [Nat.sub_zero]
      refine radial_vanish hr.1.continuous hr.2.1 (fun α x => ?_) hA hr.2.2
      rw [hw α x]
      simp
    | succ k ih =>
      intro hk x hx
      have hr := iterate_dz_radon hgs hgc hgr (n - (k + 1))
      refine eq_zero_of_dz_eq_zero (hr.1.differentiable (by simp)) hr.2.1 hA (fun y hy => ?_) x hx
      rw [← Function.iterate_succ_apply' dz, show (n - (k + 1)).succ = n - k by omega]
      exact ih (by omega) y hy
  intro x hx
  simpa using key n le_rfl x hx

theorem radon_conj (f : ℝ × ℝ → ℂ) (p θ : ℝ) :
    radon (fun x => conj (f x)) (p, θ) = conj (radon f (p, θ)) := by
  simp only [radon_eq_integral_line]
  exact integral_conj

theorem mode_conj (m : ℤ) (f : ℝ × ℝ → ℂ) (x : ℝ × ℝ) :
    mode (-m) (fun y => conj (f y)) x = conj (mode m f x) := by
  unfold mode
  rw [intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_of_le (by positivity), ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioc (fun β _ => ?_)
  have : conj (-((m : ℂ) * (β : ℂ) * Complex.I)) = -(((-m : ℤ) : ℂ) * (β : ℂ) * Complex.I) := by
    simp only [map_neg, map_mul, map_intCast, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  rw [map_mul, ← Complex.exp_conj, this]

/-- **Helgason's support theorem for discs centred at the origin.** If `f` is smooth with
compact support and its Radon transform vanishes on every line at distance `> A` from the origin,
then `f` vanishes outside the closed disc of radius `A`. -/
theorem helgason_origin (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {A : ℝ}
    (hA : 0 ≤ A) (h : ∀ p θ : ℝ, A < |p| → radon f (p, θ) = 0) :
    ∀ x, A ^ 2 < nsq x → f x = 0 := by
  intro x hx
  have hcf : ContDiff ℝ ∞ fun y => conj (f y) :=
    (Complex.conjCLE.toContinuousLinearMap.contDiff).comp hf
  have hcfc : HasCompactSupport fun y => conj (f y) := hfc.comp_left (map_zero (starRingEnd ℂ))
  have hch : ∀ p θ : ℝ, A < |p| → radon (fun y => conj (f y)) (p, θ) = 0 := fun p θ hp => by
    rw [radon_conj, h p θ hp, map_zero]
  have hrc : Continuous fun β : ℝ => rotL β x := by simp only [rotL_apply]; fun_prop
  have hφc : Continuous fun β : ℝ => f (rotL β x) := hf.continuous.comp hrc
  have hφp : Function.Periodic (fun β : ℝ => f (rotL β x)) (2 * π) := fun β => by
    simp only [rotL_add_two_pi]
  have hm : ∀ m : ℤ, ∫ β in (0 : ℝ)..2 * π,
      Complex.exp (-(m * β * Complex.I)) * f (rotL β x) = 0 := by
    intro m
    change mode m f x = 0
    rcases le_or_gt 0 m with hm | hm
    · have := mode_vanish hf hfc hA h m.toNat x hx
      rwa [Int.toNat_of_nonneg hm] at this
    · have := mode_vanish hcf hcfc hA hch (-m).toNat x hx
      rw [Int.toNat_of_nonneg (by omega), mode_conj] at this
      simpa using this
  have := eq_zero_of_fourier hφc hφp hm 0
  simpa [rotL_zero] using this

end Assembly

/-! ### Discs with any centre and convex compact sets -/

section General

variable {f : ℝ × ℝ → ℂ}

/-- The signed distance from the origin to `c` along the normal `nrm θ`. -/
theorem line_add (c : ℝ × ℝ) (p θ t : ℝ) :
    line p θ t + c = line (p + (c.1 * Real.cos θ + c.2 * Real.sin θ)) θ
      (t + (-c.1 * Real.sin θ + c.2 * Real.cos θ)) := by
  have h := Real.sin_sq_add_cos_sq θ
  refine Prod.ext ?_ ?_ <;> simp only [line, Prod.fst_add, Prod.snd_add]
  · linear_combination (-c.1) * h
  · linear_combination (-c.2) * h

theorem radon_translate (c : ℝ × ℝ) (p θ : ℝ) :
    radon (fun y => f (y + c)) (p, θ) =
      radon f (p + (c.1 * Real.cos θ + c.2 * Real.sin θ), θ) := by
  simp only [radon_eq_integral_line, line_add]
  exact integral_add_right_eq_self (fun t => f (line _ θ t)) _

/-- **Helgason's support theorem for discs.** If `f` is smooth with compact support and its Radon
transform vanishes on every line at distance `> A` from the point `c`, then `f` vanishes outside
the closed disc of radius `A` about `c`. -/
theorem helgason_disc (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (c : ℝ × ℝ) {A : ℝ}
    (hA : 0 ≤ A)
    (h : ∀ p θ : ℝ, A < |p - (c.1 * Real.cos θ + c.2 * Real.sin θ)| → radon f (p, θ) = 0) :
    ∀ x, A ^ 2 < nsq (x - c) → f x = 0 := by
  have hg : ContDiff ℝ ∞ fun y => f (y + c) := hf.comp (contDiff_id.add contDiff_const)
  have hgc : HasCompactSupport fun y => f (y + c) := by
    simpa [Function.comp_def] using hfc.comp_homeomorph (Homeomorph.addRight c)
  have hgr : ∀ p θ : ℝ, A < |p| → radon (fun y => f (y + c)) (p, θ) = 0 := by
    intro p θ hp
    rw [radon_translate]
    apply h
    simpa using hp
  intro x hx
  have := helgason_origin hg hgc hA hgr (x - c) hx
  simpa using this

/-- A point outside a convex compact set `K` lies outside some closed disc containing `K`. -/
theorem exists_disc_of_notMem {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKc : Convex ℝ K)
    {x : ℝ × ℝ} (hx : x ∉ K) :
    ∃ c : ℝ × ℝ, ∃ r : ℝ, 0 ≤ r ∧ (∀ y ∈ K, nsq (y - c) ≤ r ^ 2) ∧ r ^ 2 < nsq (x - c) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨y0, hy0⟩
  · refine ⟨x + (1, 0), 0, le_rfl, by simp, ?_⟩
    simp [nsq]
  obtain ⟨ℓ, u, v, hℓK, huv, hℓx⟩ := geometric_hahn_banach_compact_closed hKc hK
    (convex_singleton x) isClosed_singleton (Set.disjoint_singleton_right.mpr hx)
  have hℓx' : v < ℓ x := hℓx x rfl
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall x
  set a1 := ℓ (1, 0)
  set a2 := ℓ (0, 1)
  have hℓ : ∀ y : ℝ × ℝ, ℓ y = a1 * y.1 + a2 * y.2 := by
    intro y
    have : y = y.1 • ((1 : ℝ), (0 : ℝ)) + y.2 • ((0 : ℝ), (1 : ℝ)) := by simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  set B := 2 * R ^ 2
  set g := ℓ x - u with hgdef
  have hg : 0 < g := by linarith
  set lam := (B + 1) / (2 * g) with hlam
  have hlg : 2 * lam * g = B + 1 := by rw [hlam]; field_simp
  set N := a1 ^ 2 + a2 ^ 2
  set c : ℝ × ℝ := (x.1 - lam * a1, x.2 - lam * a2)
  have hKbd : ∀ y ∈ K, nsq (y - c) < lam ^ 2 * N - 1 := by
    intro y hy
    have h1 : nsq (y - x) ≤ B := by
      apply nsq_le_of_norm_le
      have := hR hy
      rwa [Metric.mem_closedBall, dist_eq_norm] at this
    have h2 : ℓ y < u := hℓK y hy
    rw [hℓ] at h2
    have hlam0 : 0 < lam := by rw [hlam]; positivity
    have e : nsq (y - c) = nsq (y - x) + 2 * lam * ((a1 * y.1 + a2 * y.2) - (a1 * x.1 + a2 * x.2))
        + lam ^ 2 * N := by
      simp only [nsq, c, N, Prod.fst_sub, Prod.snd_sub]; ring
    rw [e]
    have : 2 * lam * ((a1 * y.1 + a2 * y.2) - (a1 * x.1 + a2 * x.2)) < -(2 * lam * g) := by
      rw [hgdef, hℓ x]
      nlinarith
    linarith
  have hpos : 0 ≤ lam ^ 2 * N - 1 := le_trans (nsq_nonneg _) (hKbd y0 hy0).le
  refine ⟨c, Real.sqrt (lam ^ 2 * N - 1), Real.sqrt_nonneg _, fun y hy => ?_, ?_⟩
  · rw [Real.sq_sqrt hpos]; exact (hKbd y hy).le
  · rw [Real.sq_sqrt hpos]
    have : nsq (x - c) = lam ^ 2 * N := by simp only [nsq, c, N, Prod.fst_sub, Prod.snd_sub]; ring
    linarith

/-- The squared distance from `c` to a point of the line `(p, θ)`. -/
theorem nsq_line_sub (c : ℝ × ℝ) (p θ t : ℝ) :
    (p - (c.1 * Real.cos θ + c.2 * Real.sin θ)) ^ 2 ≤ nsq (line p θ t - c) := by
  have h := Real.sin_sq_add_cos_sq θ
  have e : nsq (line p θ t - c) = (p - (c.1 * Real.cos θ + c.2 * Real.sin θ)) ^ 2 +
      (t - (-c.1 * Real.sin θ + c.2 * Real.cos θ)) ^ 2 := by
    simp only [nsq, line, Prod.fst_sub, Prod.snd_sub]
    linear_combination (p ^ 2 + t ^ 2 - c.1 ^ 2 - c.2 ^ 2) * h
  rw [e]
  nlinarith [sq_nonneg (t - (-c.1 * Real.sin θ + c.2 * Real.cos θ))]

/-- **Helgason's support theorem in the plane.** Let `f` be smooth with compact support and let
`K` be a convex compact set. If the Radon transform of `f` vanishes on every line that does not
meet `K`, then `f` vanishes outside `K`. -/
theorem helgason_support (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKc : Convex ℝ K)
    (h : ∀ p θ : ℝ, (∀ t : ℝ, line p θ t ∉ K) → radon f (p, θ) = 0) :
    ∀ x, x ∉ K → f x = 0 := by
  intro x hx
  obtain ⟨c, r, hr, hKr, hxr⟩ := exists_disc_of_notMem hK hKc hx
  refine helgason_disc hf hfc c hr (fun p θ hp => h p θ fun t ht => ?_) x hxr
  have h1 := hKr _ ht
  have h2 := nsq_line_sub c p θ t
  have h3 : r ^ 2 < (p - (c.1 * Real.cos θ + c.2 * Real.sin θ)) ^ 2 := by
    have := abs_nonneg (p - (c.1 * Real.cos θ + c.2 * Real.sin θ))
    rw [← sq_abs (p - _)]
    nlinarith
  linarith

end General

end MathlibExt.Analysis.IntegralGeometry.HelgasonSupport2D
