/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.PhotoacousticKirchhoffPressureND
public import MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree
public import MathlibExt.Analysis.Fourier.GaussianBandGate

/-!
# Time gating of Kirchhoff pressure traces: shell locality and band-limited gating

In `ℝ³`, Kirchhoff's formula `p(y, τ) = ∂τ (τ · M f(y, τ))` (up to `1 / 4π`) gives the physical
acoustic wave pressure (verified in `PhotoacousticFPRInversionThree.kirchhoffPressure_wave`),
reflecting strong Huygens' principle in 3D: the trace at a detector `y` depends on the source `f`
only on the sphere of radius `τ` around `y`. Consequently, a source vanishing on the distance
shell `{z : |dist z y - t| < Δ}` produces a Kirchhoff trace that is identically zero for
`|τ - t| < Δ`: with infinite bandwidth a rectangular time gate separates it with zero leakage.

A detector of finite bandwidth sees the trace only through a band. Feeding the trace spectrum
`P(k) = ∫₀ᵀ p(y, τ) e^{i k τ} dτ` to the Gaussian band gate of `GaussianBandGate` (phase
`e^{2 i k (τ/2)}`, so ranges are `τ/2`), the gated output at time `t` is at most
`(∫₀ᵀ |p|) · leak a β (Δ/2)`. This is the band-limited version of the exact separation. The
trace is one-way (phase `e^{i k τ}`), so the same suppression needs twice the time gap of the
two-way radar case. The bound is per unit trace strength (it multiplies `∫ |p|`), and it bounds
what leaks into the gate; there is no passband statement here that a signal at `t` survives.

## Main results

* `sphereMean_eq_zero_of_shell`, `kirchhoffPressure_eq_zero_of_shell`: exact shell locality of the
  Kirchhoff expression (corresponding to strong Huygens' principle in `ℝ³`).
* `gated_kirchhoffTrace_le`: the band-limited gate bound.
* `gated_kirchhoffTrace_nonvacuous_3D`: smooth compactly supported `ℝ³` witness vanishing on
  `|dist z 0 - 3| < 1` with continuous, integrable trace and strictly positive `L¹` norm on
  `(0, 5)`.

## Scope

The shell-locality and gating lemmas below hold formally for the Kirchhoff expression
`kirchhoffPressure f y τ = ∂τ (τ · M f(y, τ))` on any inner-product space `E`. Physically,
`kirchhoffPressure` solves the acoustic wave equation (and reflects strong Huygens' principle)
specifically in **3D** (`ℝ³`, proved in `PhotoacousticFPRInversionThree`); in even dimensions
strong Huygens' principle does not hold for the wave equation, and in odd dimensions `n ≥ 5` the
physical wave pressure involves higher radial derivatives. Integrability of the trace on `(0, T)`
is a hypothesis (discharged for smooth compactly supported sources in
`gated_kirchhoffTrace_nonvacuous_3D`).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open MathlibExt.Analysis.Scattering.PhotoacousticKirchhoffPressureND
open MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree
open MathlibExt.Analysis.Fourier.GaussianBandGate

namespace MathlibExt.Analysis.Scattering.PhotoacousticTimeGateND

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- A source vanishing on the distance shell `|dist z y - t| < Δ` has zero spherical mean at
every radius `τ ≥ 0` with `|τ - t| < Δ`. -/
theorem sphereMean_eq_zero_of_shell {f : E → ℝ} {y : E} {t Δ τ : ℝ}
    (hshell : ∀ z, |dist z y - t| < Δ → f z = 0) (hτ : 0 ≤ τ) (hτt : |τ - t| < Δ) :
    sphereMean f y τ = 0 := by
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ω => hshell _ ?_)
  have hω : ‖(ω : E)‖ = 1 := norm_eq_of_mem_sphere ω
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hω, mul_one, Real.norm_eq_abs,
    abs_of_nonneg hτ]
  exact hτt

omit [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- **Exact shell locality of the Kirchhoff trace (3D strong Huygens).** The Kirchhoff expression
`∂τ (τ · M f(y, τ))` of a source vanishing on `|dist z y - t| < Δ` vanishes at every `τ > 0` with
`|τ - t| < Δ`. -/
theorem kirchhoffPressure_eq_zero_of_shell {f : E → ℝ} {y : E} {t Δ τ : ℝ}
    (hshell : ∀ z, |dist z y - t| < Δ → f z = 0) (hτ : 0 < τ) (hτt : |τ - t| < Δ) :
    kirchhoffPressure f y τ = 0 := by
  have hopen : IsOpen {s : ℝ | 0 < s ∧ |s - t| < Δ} :=
    (isOpen_lt continuous_const continuous_id).inter
      (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const)
  have hev : (fun s => s * sphereMean f y s) =ᶠ[nhds τ] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (hopen.mem_nhds ⟨hτ, hτt⟩) fun s hs => by
      simp [sphereMean_eq_zero_of_shell hshell hs.1.le hs.2]
  unfold kirchhoffPressure
  rw [hev.deriv_eq, deriv_const]

omit [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- **Band-limited gating of a Kirchhoff trace.** If the source vanishes on the distance shell
`|dist z y - t| < Δ` and the trace is integrable on `(0, T)`, the Gaussian band gate at time `t`
of the trace spectrum is at most `(∫₀ᵀ |p|) · leak a β (Δ/2)`. -/
theorem gated_kirchhoffTrace_le {f : E → ℝ} {y : E} {t Δ T : ℝ} (hΔ : 0 ≤ Δ)
    (hshell : ∀ z, |dist z y - t| < Δ → f z = 0)
    (hint : IntegrableOn (kirchhoffPressure f y) (Ioo 0 T))
    {a : ℝ} (ha : 0 < a) (kc : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    ‖gatedOutput a kc β (t / 2) (rangeData (volume.restrict (Ioo 0 T))
        (fun τ => (kirchhoffPressure f y τ : ℂ)) (fun τ => τ / 2))‖ ≤
      (∫ τ in Ioo 0 T, |kirchhoffPressure f y τ|) * leak a β (Δ / 2) := by
  have hg : Integrable (fun τ => (kirchhoffPressure f y τ : ℂ)) (volume.restrict (Ioo 0 T)) :=
    hint.ofReal
  have hgap : ∀ᵐ τ ∂(volume.restrict (Ioo 0 T)),
      (kirchhoffPressure f y τ : ℂ) ≠ 0 → Δ / 2 ≤ |τ / 2 - t / 2| := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun τ hτ h => ?_)
    by_contra hlt
    push Not at hlt
    have : |τ - t| < Δ := by
      have he : τ / 2 - t / 2 = (τ - t) / 2 := by ring
      rw [he, abs_div, abs_two] at hlt
      linarith
    exact h (by rw [kirchhoffPressure_eq_zero_of_shell hshell hτ.1 this]; simp)
  have := norm_gatedOutput_rangeData_le (volume.restrict (Ioo 0 T)) hg
    (measurable_id.div_const 2) ha kc hβ (by linarith) hgap
  simpa [Complex.norm_real, Real.norm_eq_abs] using this

/-- **Non-vacuity witness in `ℝ³`.** A smooth compactly supported radial bump on `ℝ³` vanishes on
the shell `|dist z 0 - 3| < 1` while producing a continuous, integrable Kirchhoff trace on
`(0, 5)` with strictly positive `L¹` norm (`≥ 2π > 0`), showing that `gated_kirchhoffTrace_le`
applies nontrivially. -/
theorem gated_kirchhoffTrace_nonvacuous_3D :
    ∃ f : R3 → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      HasCompactSupport f ∧
      (∀ z : R3, |dist z 0 - 3| < 1 → f z = 0) ∧
      IntegrableOn (kirchhoffPressure f 0) (Ioo (0 : ℝ) 5) ∧
      0 < ∫ τ in Ioo (0 : ℝ) 5, |kirchhoffPressure f 0 τ| := by
  let b : ContDiffBump (0 : R3) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb1 : ContDiff ℝ 1 (b : R3 → ℝ) := b.contDiff
  have hdfb : Continuous (fderiv ℝ (b : R3 → ℝ)) := hb1.continuous_fderiv one_ne_zero
  have hderiv : ∀ s : ℝ, kirchhoffPressure b 0 s =
      sphereMean b 0 s + s * ∫ ω : sphere (0 : R3) 1,
        fderiv ℝ (b : R3 → ℝ) (0 + s • (ω : R3)) (ω : R3)
          ∂((volume : Measure R3).toSphere) := by
    intro s
    have h := (hasDerivAt_id' s).mul (hasDerivAt_sphereMean hb1 b.hasCompactSupport 0 s)
    have h' : HasDerivAt (fun u : ℝ => u * sphereMean b 0 u) _ s := h
    simpa [kirchhoffPressure, one_mul] using h'.deriv
  have hc1 : Continuous fun s : ℝ => sphereMean b 0 s :=
    continuous_sphereMean_comp hb1.continuous continuous_const continuous_id
  have hc2 : Continuous fun s : ℝ =>
      ∫ ω : sphere (0 : R3) 1,
        fderiv ℝ (b : R3 → ℝ) (0 + s • (ω : R3)) (ω : R3)
          ∂((volume : Measure R3).toSphere) := by
    have hfcont : Continuous (Function.uncurry fun (s : ℝ) (ω : sphere (0 : R3) 1) =>
        fderiv ℝ (b : R3 → ℝ) (0 + s • (ω : R3)) (ω : R3)) :=
      (hdfb.comp (continuous_const.add
        (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))).clm_apply
        (continuous_subtype_val.comp continuous_snd)
    have h := continuous_parametric_integral_of_continuous
      (μ := (volume : Measure R3).toSphere)
      (f := fun (s : ℝ) (ω : sphere (0 : R3) 1) =>
        fderiv ℝ (b : R3 → ℝ) (0 + s • (ω : R3)) (ω : R3))
      hfcont isCompact_univ
    simpa [Measure.restrict_univ] using h
  have hcont : Continuous (kirchhoffPressure b 0) := by
    have heq : kirchhoffPressure b 0 = fun s : ℝ =>
        sphereMean b 0 s + s * ∫ ω : sphere (0 : R3) 1,
          fderiv ℝ (b : R3 → ℝ) (0 + s • (ω : R3)) (ω : R3)
            ∂((volume : Measure R3).toSphere) := funext hderiv
    rw [heq]
    exact hc1.add (continuous_id.mul hc2)
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_,
    hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self, ?_⟩
  · intro z hz
    apply b.zero_of_le_dist
    have h1 : -1 < dist z 0 - 3 := (abs_lt.mp hz).1
    change (1 : ℝ) ≤ dist z 0
    linarith
  · have hsm : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), sphereMean b 0 s = 4 * Real.pi := by
      intro s hs
      have h1 : ∀ ω : sphere (0 : R3) 1, b (0 + s • (ω : R3)) = 1 := fun ω => by
        apply b.one_of_mem_closedBall
        rw [mem_closedBall, dist_eq_norm, zero_add, sub_zero, norm_smul,
          norm_eq_of_mem_sphere ω, mul_one, Real.norm_eq_abs, abs_of_pos hs.1]
        change s ≤ 1 / 2
        exact hs.2.le
      simp only [sphereMean, h1, integral_const, smul_eq_mul, mul_one, sphere_mass]
    have hkp : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), kirchhoffPressure b 0 s = 4 * Real.pi := by
      intro s hs
      have hev : (fun u => u * sphereMean b 0 u) =ᶠ[nhds s] fun u => u * (4 * Real.pi) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu => by simp only [hsm u hu]
      unfold kirchhoffPressure
      rw [hev.deriv_eq, ((hasDerivAt_id' s).mul_const (4 * Real.pi)).deriv, one_mul]
    have hint_abs : IntegrableOn (fun τ => |kirchhoffPressure b 0 τ|) (Ioo (0 : ℝ) 5) :=
      hcont.abs.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hmono : ∫ τ in Ioo (0 : ℝ) (1 / 2), |kirchhoffPressure b 0 τ| ≤
        ∫ τ in Ioo (0 : ℝ) 5, |kirchhoffPressure b 0 τ| :=
      setIntegral_mono_set hint_abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (Filter.Eventually.of_forall fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
    have hval : ∫ τ in Ioo (0 : ℝ) (1 / 2), |kirchhoffPressure b 0 τ| = 2 * Real.pi := by
      rw [setIntegral_congr_fun measurableSet_Ioo fun τ hτ => by
        rw [hkp τ hτ, abs_of_pos (by positivity)]]
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by norm_num)]
      ring
    linarith [Real.pi_pos]

end MathlibExt.Analysis.Scattering.PhotoacousticTimeGateND
