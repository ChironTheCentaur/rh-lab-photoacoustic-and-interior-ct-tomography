/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.PhotoacousticKirchhoffPressureND
public import MathlibExt.Analysis.Fourier.GaussianBandGate

/-!
# Time gating of Kirchhoff pressure traces: exact (strong Huygens) and band-limited

Kirchhoff's pressure `p(y, τ) = ∂τ (τ · M f(y, τ))` at a detector `y` depends on the source `f`
only on the sphere of radius `τ` around `y`. So a source that vanishes on the distance shell
`{z : |dist z y - t| < Δ}` gives a trace that is exactly zero for `|τ - t| < Δ`: with infinite
bandwidth a rectangular time gate separates it with no leakage at all (strong Huygens, used
here only through the form of Kirchhoff's formula; no smoothness of `f` is needed).

A detector of finite bandwidth sees the trace only through a band. Feeding the trace spectrum
`P(k) = ∫₀ᵀ p(y, τ) e^{i k τ} dτ` to the Gaussian band gate of `GaussianBandGate` (phase
`e^{2 i k (τ/2)}`, so ranges are `τ/2`), the gated output at time `t` is at most
`(∫₀ᵀ |p|) · leak a β (Δ/2)`. This is the band-limited version of the exact separation. The
trace is one-way (phase `e^{i k τ}`), so the same suppression needs twice the time gap of the
two-way radar case. The bound is per unit trace strength (it multiplies `∫ |p|`), and it bounds
what leaks into the gate; there is no passband statement here that a signal at `t` survives.

## Main results

* `sphereMean_eq_zero_of_shell`, `kirchhoffPressure_eq_zero_of_shell`: exact time-domain gating.
* `gated_kirchhoffTrace_le`: the band-limited gate bound.

## Scope

`kirchhoffPressure` is the repo's Kirchhoff expression (up to `1/4π`); identifying it with the
physical pressure is `PhotoacousticDarbouxND`'s business. Integrability of the trace on
`(0, T)` is a hypothesis.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open MathlibExt.Analysis.Scattering.PhotoacousticKirchhoffPressureND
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
/-- **Exact time gating (strong Huygens).** The Kirchhoff trace of a source vanishing on the
distance shell `|dist z y - t| < Δ` is zero at every `τ > 0` with `|τ - t| < Δ`. -/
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

end MathlibExt.Analysis.Scattering.PhotoacousticTimeGateND
