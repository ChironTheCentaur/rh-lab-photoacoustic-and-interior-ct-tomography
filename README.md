# 3D Photoacoustic Finch–Patch–Rakesh Inversion & 2D Partial-Data Interior CT (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization uniting exact 3D photoacoustic tomography and 2D partial-data X-ray computed tomography (only 10 Lean modules total):

1. **`photoacoustic_fpr_exact_inversion_3D`** — Exact **Finch–Patch–Rakesh (2004, *SIAM J. Math. Anal.* 35, Theorem 3)** spherical-mean inversion formula in `ℝ³`: `f(x) = -(1 / (8 π² R)) Δ (fprBackProjection f R)(x)` for `f ∈ C²` with `tsupport f ⊆ ball 0 R`.
2. **`photoacoustic_kirchhoff_wave_equation_3D`** — Full 3D acoustic wave equation `∂ₜ² p = Δₓ p` (`t > 0`) for the Kirchhoff pressure `p[f] = ∂ₜ(t · M f)` with exact initial conditions `p(x, 0) = 4 π f(x)` and `∂ₜ p(x, 0) = 0`.
3. **`interior_ct_nonuniqueness_2D`** — Explicit smooth compactly supported function in the unit disc, nonzero at `(0, 0)`, whose 2D Radon transform vanishes on every line meeting `B_a(0)` (`0 < a < 1`).
4. **`helgason_support_theorem_2D`** — **Helgason (1965, *Acta Math.* 113)** support theorem in `ℝ²` for compact convex `K`.
5. **`interior_ct_unique_recovery_known_subregion_2D`** — **Kudo–Courdurier–Noo–Defrise (2008)** unique interior recovery on an open disc `D` from interior Radon data plus a known nonempty open subregion `Ω ⊆ D`.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
