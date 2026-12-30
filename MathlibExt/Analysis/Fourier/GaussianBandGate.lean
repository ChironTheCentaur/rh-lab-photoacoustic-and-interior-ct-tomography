/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import Mathlib

/-!
# A Gaussian band gate on range-profile data

Copied, unchanged, from Sections 1-2 of atlas-lean's
`MathlibExt.Analysis.Scattering.TimeGatedBornKirchhoff3D` (same author), so that this package
stays standalone. Data `d(k) = ∫ g(x) e^{2 i k φ(x)} dμ(x)` gated at range `t` with the window
`e^{-a (k - k_c)²}` truncated to `|k - k_c| ≤ β`: everything at range offset `≥ Δ` leaks at most
`leak a β Δ = √(π/a) e^{-Δ²/a} + √(2π/a) e^{-aβ²/2}`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Fourier.GaussianBandGate

open MeasureTheory Complex Real Set

/-! ### Section 1: the truncated Gaussian window -/

/-- Gaussian band window profile. -/
def windowProfile (a β s : ℝ) : ℂ :=
  ∫ u in (-β)..β, ((Real.exp (-a * u ^ 2) : ℝ) : ℂ) * cexp (2 * s * u * I)

lemma integrand_eq (a s u : ℝ) :
    ((Real.exp (-a * u ^ 2) : ℝ) : ℂ) * cexp (2 * s * u * I) =
      cexp ((-(a : ℂ)) * (u : ℂ) ^ 2 + (2 * s * I) * u + 0) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring

lemma integrable_integrand {a : ℝ} (ha : 0 < a) (s : ℝ) :
    Integrable (fun u : ℝ => ((Real.exp (-a * u ^ 2) : ℝ) : ℂ) * cexp (2 * s * u * I)) := by
  simp_rw [integrand_eq]
  exact integrable_cexp_quadratic' (by simpa using ha) _ _

lemma full_eq {a : ℝ} (ha : 0 < a) (s : ℝ) :
    ∫ u : ℝ, ((Real.exp (-a * u ^ 2) : ℝ) : ℂ) * cexp (2 * s * u * I) =
      ((√(π / a) * Real.exp (-s ^ 2 / a) : ℝ) : ℂ) := by
  simp_rw [integrand_eq]
  rw [integral_cexp_quadratic (by simpa using ha)]
  have h1 : ((π : ℂ) / -(-(a : ℂ))) ^ (1 / 2 : ℂ) = ((√(π / a) : ℝ) : ℂ) := by
    rw [neg_neg, Real.sqrt_eq_rpow, ← Complex.ofReal_div,
      Complex.ofReal_cpow (div_nonneg pi_pos.le ha.le)]; norm_num
  have h2 : (0 : ℂ) - (2 * s * I) ^ 2 / (4 * -(a : ℂ)) = ((-s ^ 2 / a : ℝ) : ℂ) := by
    have : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    push_cast; field_simp; ring_nf; rw [I_sq]; ring
  rw [h1, h2, ← Complex.ofReal_exp, ← Complex.ofReal_mul]

lemma norm_integrand (a s u : ℝ) :
    ‖((Real.exp (-a * u ^ 2) : ℝ) : ℂ) * cexp (2 * s * u * I)‖ = Real.exp (-a * u ^ 2) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have : (2 * s * u * I : ℂ) = ((2 * s * u : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Tail bound outside the band. -/
lemma norm_tail_le {a : ℝ} (ha : 0 < a) {β : ℝ} (hβ : 0 ≤ β) (s : ℝ) :
    ‖∫ u in (Ioc (-β) β)ᶜ, ((Real.exp (-a * u ^ 2) : ℝ) : ℂ) * cexp (2 * s * u * I)‖ ≤
      √(2 * π / a) * Real.exp (-a * β ^ 2 / 2) := by
  set C := (Ioc (-β) β)ᶜ
  have hC : MeasurableSet C := measurableSet_Ioc.compl
  have hg : Integrable (fun u : ℝ => Real.exp (-a * β ^ 2 / 2) * Real.exp (-(a / 2) * u ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  calc ‖∫ u in C, ((Real.exp (-a * u ^ 2) : ℝ) : ℂ) * cexp (2 * s * u * I)‖
      ≤ ∫ u in C, ‖((Real.exp (-a * u ^ 2) : ℝ) : ℂ) * cexp (2 * s * u * I)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ u in C, Real.exp (-a * u ^ 2) := by simp_rw [norm_integrand]
    _ ≤ ∫ u in C, Real.exp (-a * β ^ 2 / 2) * Real.exp (-(a / 2) * u ^ 2) := by
        refine setIntegral_mono_on ?_ hg.integrableOn hC fun u hu => ?_
        · exact (integrable_exp_neg_mul_sq ha).integrableOn
        · rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          have hu2 : β ^ 2 ≤ u ^ 2 := by
            simp only [C, mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at hu
            rcases hu with h | h <;> nlinarith
          nlinarith
    _ ≤ ∫ u, Real.exp (-a * β ^ 2 / 2) * Real.exp (-(a / 2) * u ^ 2) :=
        setIntegral_le_integral hg (Filter.Eventually.of_forall fun u => by positivity)
    _ = √(2 * π / a) * Real.exp (-a * β ^ 2 / 2) := by
        rw [integral_const_mul, integral_gaussian, mul_comm]; congr 2; field_simp

/-- Decomposition: band profile = full Gaussian transform minus the out-of-band tail. -/
lemma windowProfile_eq {a : ℝ} (ha : 0 < a) {β : ℝ} (hβ : 0 ≤ β) (s : ℝ) :
    windowProfile a β s = ((√(π / a) * Real.exp (-s ^ 2 / a) : ℝ) : ℂ) -
      ∫ u in (Ioc (-β) β)ᶜ, ((Real.exp (-a * u ^ 2) : ℝ) : ℂ) * cexp (2 * s * u * I) := by
  rw [windowProfile, intervalIntegral.integral_of_le (by linarith), ← full_eq ha s,
    ← integral_add_compl measurableSet_Ioc (integrable_integrand ha s)]
  ring

/-- **Window leakage bound.** -/
theorem norm_windowProfile_le {a : ℝ} (ha : 0 < a) {β : ℝ} (hβ : 0 ≤ β) (s : ℝ) :
    ‖windowProfile a β s‖ ≤
      √(π / a) * Real.exp (-s ^ 2 / a) + √(2 * π / a) * Real.exp (-a * β ^ 2 / 2) := by
  rw [windowProfile_eq ha hβ]
  have h1 : ‖((√(π / a) * Real.exp (-s ^ 2 / a) : ℝ) : ℂ)‖ = √(π / a) * Real.exp (-s ^ 2 / a) := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
  have h2 := norm_sub_le (((√(π / a) * Real.exp (-s ^ 2 / a) : ℝ) : ℂ))
    (∫ u in (Ioc (-β) β)ᶜ, ((Real.exp (-a * u ^ 2) : ℝ) : ℂ) * cexp (2 * s * u * I))
  have h3 := norm_tail_le ha hβ s
  rw [h1] at h2
  linarith

/-- **Main-lobe lower bound** at zero offset. -/
theorem norm_windowProfile_zero_ge {a : ℝ} (ha : 0 < a) {β : ℝ} (hβ : 0 ≤ β) :
    √(π / a) - √(2 * π / a) * Real.exp (-a * β ^ 2 / 2) ≤ ‖windowProfile a β 0‖ := by
  have ht := norm_tail_le ha hβ 0
  have h1 : ‖((√(π / a) * Real.exp (-(0:ℝ) ^ 2 / a) : ℝ) : ℂ)‖ = √(π / a) := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]; simp
  rw [windowProfile_eq ha hβ 0]
  have h2 := norm_sub_norm_le (((√(π / a) * Real.exp (-(0:ℝ) ^ 2 / a) : ℝ) : ℂ))
    (∫ u in (Ioc (-β) β)ᶜ, ((Real.exp (-a * u ^ 2) : ℝ) : ℂ) * cexp (2 * (0:ℝ) * u * I))
  rw [h1] at h2
  linarith

/-! ### Section 2: gating range-profile data -/

section Gate

variable {X : Type*} [MeasurableSpace X]

/-- Range-profile data at wavenumber `k`: `d(k) = ∫ g(x) e^{2 i k φ(x)} dμ(x)`. -/
def rangeData (μ : Measure X) (g : X → ℂ) (φ : X → ℝ) (k : ℝ) : ℂ :=
  ∫ x, g x * cexp (2 * k * φ x * I) ∂μ

/-- Gaussian-windowed, band-limited synthetic time gate at range `t`. -/
def gatedOutput (a kc β t : ℝ) (d : ℝ → ℂ) : ℂ :=
  ∫ u in (-β)..β, ((Real.exp (-a * u ^ 2) : ℝ) : ℂ) * (d (kc + u) * cexp (-(2 * (kc + u) * t) * I))

lemma norm_cexp_real_mul_I (r : ℝ) : ‖cexp ((r : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I r

/-- **Gate identity**: gating range-profile data is integrating `g` against the window profile. -/
theorem gatedOutput_rangeData (μ : Measure X) [SFinite μ] {g : X → ℂ} (hg : Integrable g μ)
    {φ : X → ℝ} (hφ : Measurable φ) {a : ℝ} (ha : 0 ≤ a) (kc : ℝ) {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    gatedOutput a kc β t (rangeData μ g φ) =
      ∫ x, g x * cexp (2 * kc * (φ x - t) * I) * windowProfile a β (φ x - t) ∂μ := by
  set F : ℝ → X → ℂ := fun u x => ((Real.exp (-a * u ^ 2) : ℝ) : ℂ) *
    (g x * cexp ((2 * (kc + u) * (φ x - t) : ℝ) * I)) with hF
  have hpt : ∀ u, ((Real.exp (-a * u ^ 2) : ℝ) : ℂ) *
      (rangeData μ g φ (kc + u) * cexp (-(2 * (kc + u) * t) * I)) = ∫ x, F u x ∂μ := by
    intro u
    rw [rangeData, ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hF, mul_assoc, ← Complex.exp_add]; congr 3; push_cast; ring
  have hint : Integrable (Function.uncurry F) ((volume.restrict (Set.uIoc (-β) β)).prod μ) := by
    have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc (-β) β)) := by
      rw [Set.uIoc_of_le (by linarith)]; infer_instance
    refine Integrable.mono' ((integrable_const (1 : ℝ)).mul_prod hg.norm) ?_ ?_
    · refine AEStronglyMeasurable.mul ?_ (AEStronglyMeasurable.mul hg.1.comp_snd ?_)
      · exact AEStronglyMeasurable.comp_fst (f := fun u : ℝ => ((Real.exp (-a * u ^ 2) : ℝ) : ℂ))
          (Continuous.aestronglyMeasurable (by fun_prop))
      · refine (Measurable.aestronglyMeasurable ?_)
        fun_prop
    · refine Filter.Eventually.of_forall fun z => ?_
      simp only [Function.uncurry, hF, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), norm_cexp_real_mul_I, mul_one, one_mul]
      have : Real.exp (-a * z.1 ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg z.1]
      exact mul_le_of_le_one_left (norm_nonneg _) this
  unfold gatedOutput
  simp_rw [hpt]
  rw [intervalIntegral_integral_swap hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [hF, windowProfile]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [show ((2 * (kc + u) * (φ x - t) : ℝ) : ℂ) * I =
      2 * kc * (φ x - t) * I + 2 * (φ x - t) * u * I by push_cast; ring, Complex.exp_add]
  push_cast; ring_nf

/-- Leakage factor of the Gaussian band window at range offset `Δ`. -/
def leak (a β Δ : ℝ) : ℝ :=
  √(π / a) * Real.exp (-Δ ^ 2 / a) + √(2 * π / a) * Real.exp (-a * β ^ 2 / 2)

lemma norm_windowProfile_le_leak {a : ℝ} (ha : 0 < a) {β : ℝ} (hβ : 0 ≤ β) {Δ s : ℝ}
    (hΔ : 0 ≤ Δ) (hs : Δ ≤ |s|) : ‖windowProfile a β s‖ ≤ leak a β Δ := by
  refine (norm_windowProfile_le ha hβ s).trans ?_
  unfold leak
  have : Δ ^ 2 ≤ s ^ 2 := by rw [← sq_abs s]; exact pow_le_pow_left₀ hΔ hs 2
  have he : Real.exp (-s ^ 2 / a) ≤ Real.exp (-Δ ^ 2 / a) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg this) ha.le)
  exact add_le_add_left (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)) _

/-- **Gated leakage bound**: every scatterer at range offset `≥ Δ` from the gate is suppressed by
`leak a β Δ`, uniformly in its amplitude distribution. -/
theorem norm_gatedOutput_rangeData_le (μ : Measure X) [SFinite μ] {g : X → ℂ}
    (hg : Integrable g μ) {φ : X → ℝ} (hφ : Measurable φ) {a : ℝ} (ha : 0 < a) (kc : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) {t Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hgap : ∀ᵐ x ∂μ, g x ≠ 0 → Δ ≤ |φ x - t|) :
    ‖gatedOutput a kc β t (rangeData μ g φ)‖ ≤ (∫ x, ‖g x‖ ∂μ) * leak a β Δ := by
  rw [gatedOutput_rangeData μ hg hφ ha.le kc hβ t, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hg.norm.mul_const _) ?_
  · filter_upwards [hgap] with x hx
    by_cases h0 : g x = 0
    · simp [h0]
    · have h2 : ‖cexp (2 * kc * (φ x - t) * I)‖ = 1 := by
        rw [show (2 * kc * (φ x - t) * I : ℂ) = ((2 * kc * (φ x - t) : ℝ) : ℂ) * I by
          push_cast; ring]
        exact norm_cexp_real_mul_I _
      rw [norm_mul, norm_mul, h2, mul_one]
      exact mul_le_mul_of_nonneg_left (norm_windowProfile_le_leak ha hβ hΔ (hx h0))
        (norm_nonneg _)

/-- Optimal Gaussian width: at `a = √2 Δ / β` both leakage terms equal `exp (-(β Δ) / √2)`. -/
theorem leak_opt {β Δ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ) :
    leak (√2 * Δ / β) β Δ =
      (√(π / (√2 * Δ / β)) + √(2 * π / (√2 * Δ / β))) * Real.exp (-(β * Δ) / √2) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  unfold leak
  have e1 : -Δ ^ 2 / (√2 * Δ / β) = -(β * Δ) / √2 := by
    field_simp
  have e2 : -(√2 * Δ / β) * β ^ 2 / 2 = -(β * Δ) / √2 := by
    field_simp; nlinarith [hs]
  rw [e1, e2]; ring

/-- **Passband**: a scatterer exactly at the gate range passes with gain `windowProfile a β 0`. -/
theorem gatedOutput_rangeData_at_gate (μ : Measure X) [SFinite μ] {g : X → ℂ}
    (hg : Integrable g μ) {φ : X → ℝ} (hφ : Measurable φ) {a : ℝ} (ha : 0 ≤ a) (kc : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) {t : ℝ} (hat : ∀ᵐ x ∂μ, g x ≠ 0 → φ x = t) :
    gatedOutput a kc β t (rangeData μ g φ) = (∫ x, g x ∂μ) * windowProfile a β 0 := by
  rw [gatedOutput_rangeData μ hg hφ ha kc hβ t, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [hat] with x hx
  by_cases h0 : g x = 0
  · simp [h0]
  · simp [hx h0]

end Gate

end MathlibExt.Analysis.Fourier.GaussianBandGate
