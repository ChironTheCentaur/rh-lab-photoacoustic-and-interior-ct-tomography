/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
public import PhotoacousticAndInteriorCT

/-!
# Solution: 3D Photoacoustic Finch–Patch–Rakesh Inversion & 2D Partial-Data Interior CT
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace PhotoacousticAndInteriorCTChallenge
open MeasureTheory Metric Set Real
open scoped Laplacian ContDiff

abbrev R3 := EuclideanSpace ℝ (Fin 3)

noncomputable def sphereMean (f : R3 → ℝ) (y : R3) (t : ℝ) : ℝ :=
  ∫ ω : Metric.sphere (0 : R3) 1, f (y + t • (ω : R3)) ∂((volume : Measure R3).toSphere)

noncomputable def kirchhoffPressure (f : R3 → ℝ) (y : R3) (t : ℝ) : ℝ :=
  deriv (fun s => s * sphereMean f y s) t

noncomputable def fprData (f : R3 → ℝ) (y : R3) (r : ℝ) : ℝ :=
  r ^ 2 * sphereMean f y r

noncomputable def fprBackProjection (f : R3 → ℝ) (R : ℝ) (x : R3) : ℝ :=
  R ^ 2 * ∫ η : Metric.sphere (0 : R3) 1,
    fprData f (R • (η : R3)) ‖R • (η : R3) - x‖ / ‖R • (η : R3) - x‖
      ∂((volume : Measure R3).toSphere)

noncomputable def radon (f : ℝ × ℝ → ℂ) (pθ : ℝ × ℝ) : ℂ :=
  ∫ t : ℝ, f (pθ.1 * Real.cos pθ.2 - t * Real.sin pθ.2,
              pθ.1 * Real.sin pθ.2 + t * Real.cos pθ.2)

noncomputable def line (p θ t : ℝ) : ℝ × ℝ :=
  (p * Real.cos θ - t * Real.sin θ, p * Real.sin θ + t * Real.cos θ)

def nsq (x : ℝ × ℝ) : ℝ := x.1 ^ 2 + x.2 ^ 2

theorem photoacoustic_fpr_exact_inversion_3D {f : R3 → ℝ} (hf : ContDiff ℝ 2 f)
    (hcs : HasCompactSupport f) {R : ℝ} (hR : 0 < R) (hsupp : tsupport f ⊆ ball (0 : R3) R)
    {x : R3} (hx : x ∈ ball (0 : R3) R) :
    f x = -(1 / (8 * π ^ 2 * R)) * Δ (fprBackProjection f R) x :=
  MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.fpr_inversion hf hcs hR hsupp hx

theorem photoacoustic_kirchhoff_wave_equation_3D {f : R3 → ℝ} (hf : ContDiff ℝ 4 f)
    (hcs : HasCompactSupport f) (x : R3) :
    (∀ t : ℝ, 0 < t → deriv (deriv (kirchhoffPressure f x)) t = Δ (fun z => kirchhoffPressure f z t) x) ∧
    kirchhoffPressure f x 0 = 4 * π * f x ∧
    deriv (kirchhoffPressure f x) 0 = 0 := by
  refine ⟨fun t ht => MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.kirchhoffPressure_wave hf hcs x ht,
    ?_, MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.deriv_kirchhoffPressure_zero (hf.of_le (by norm_num)) hcs x⟩
  have h0 := MathlibExt.Analysis.Scattering.PhotoacousticDarbouxND.kirchhoffPressure_zero
    (hf.of_le (by norm_num)) hcs x
  rw [MathlibExt.Analysis.Scattering.PhotoacousticFPRInversionThree.sphere_mass] at h0
  exact h0

theorem interior_ct_nonuniqueness_2D {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ f : ℝ × ℝ → ℂ, ContDiff ℝ ∞ f ∧ (∀ x : ℝ × ℝ, 1 < x.1 ^ 2 + x.2 ^ 2 → f x = 0) ∧
      f (0, 0) ≠ 0 ∧ ∀ p θ : ℝ, |p| < a → radon f (p, θ) = 0 :=
  MathlibExt.Analysis.IntegralGeometry.InteriorTomography2D.interior_problem_nonuniqueness ha0 ha1

theorem helgason_support_theorem_2D {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKc : Convex ℝ K)
    (h : ∀ p θ : ℝ, (∀ t : ℝ, line p θ t ∉ K) → radon f (p, θ) = 0) :
    ∀ x, x ∉ K → f x = 0 :=
  MathlibExt.Analysis.IntegralGeometry.HelgasonSupport2D.helgason_support hf hfc hK hKc h

theorem interior_ct_unique_recovery_known_subregion_2D {f g : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (c : ℝ × ℝ) {a : ℝ} (ha : 0 < a) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩne : Ω.Nonempty)
    (hΩD : ∀ x ∈ Ω, nsq (x - c) < a ^ 2)
    (hdata : ∀ p θ : ℝ, (∃ t : ℝ, nsq (line p θ t - c) < a ^ 2) →
      radon f (p, θ) = radon g (p, θ))
    (hknown : ∀ x ∈ Ω, f x = g x) :
    ∀ x, nsq (x - c) < a ^ 2 → f x = g x :=
  MathlibExt.Analysis.IntegralGeometry.InteriorRecoveryKnownSubregion2D.interior_recovery_known_subregion
    hf hfc hg hgc c ha hΩ hΩne hΩD hdata hknown

end PhotoacousticAndInteriorCTChallenge
end
