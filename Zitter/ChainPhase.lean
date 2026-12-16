/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainOrder

/-!
# The second Chebyshev polynomial controls the sign of the spectral jump

Once the real part divided by the local density is nonincreasing,
the cosine of the phase is nonincreasing too. The imaginary part
of a power can then change sign only at the corresponding levels
of a Chebyshev polynomial of the second kind.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


open Polynomial Chebyshev

variable {f : ℝ → ℝ} {a v : ℝ}

private theorem sin_arg_pow (z : ℂ) (n : ℕ) :
    Real.sin (z^n).arg = Real.sin (n*z.arg) := by
  rw [← Real.Angle.sin_coe, Complex.arg_pow_coe_angle,← Real.Angle.coe_nsmul,
    Real.Angle.sin_coe,nsmul_eq_mul]

theorem power_im (z : ℂ) (n : ℕ) :
    (z^(n+1)).im = z.im * ‖z‖ ^ n * (U ℝ n).eval (Real.cos z.arg) := by
  calc
    _ = ‖z^(n+1)‖ * Real.sin (z^(n+1)).arg := (Complex.norm_mul_sin_arg _).symm
    _ = ‖z‖^(n+1) * Real.sin ((((n:ℤ):ℝ)+1) * z.arg) := by
      rw [norm_pow,sin_arg_pow]
      push_cast
      rfl
    _ = _ := by
      rw [← U_real_cos]
      conv_rhs => lhs; lhs; rw [← Complex.norm_mul_sin_arg]
      ring

/-- The phase cosine on the upper edge. -/
def phase (f : ℝ → ℝ) (v : ℝ) := Real.cos (face f v 1).arg

theorem signed_phase (f : ℝ → ℝ) (v : ℝ) (n : ℕ) :
    signed f (n+1) v = f v * ‖face f v 1‖ ^ n * (U ℝ n).eval (phase f v) := by
  rw [jump,power_im,face_im,phase]
  field_simp

theorem cos_at_ratio (z : ℂ) (h : 0 < z.im) :
    Real.cos z.arg = Real.sin (Real.arctan (z.re / z.im)) := by
  have e : z ≠ 0 := fun w => by simp [w] at h
  have m : 1+(z.re/z.im)^2 = Complex.normSq z / z.im^2 := by
    rw [Complex.normSq_apply]
    field_simp
    ring
  rw [Real.sin_arctan, Complex.cos_arg e, m, Real.sqrt_div (Complex.normSq_nonneg _),
    Real.sqrt_sq h.le, Complex.norm_def, div_div_div_cancel_right₀ h.ne']

theorem phase_order (pos : ∀ u ∈ Ioo (0 : ℝ) a, 0 < f u)
    (ord : AntitoneOn (fun v => hilbert f v / f v) (Ioo 0 a)) :
    AntitoneOn (phase f) (Ioo 0 a) := by
  have l (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) a) :
      phase f u = Real.sin (Real.arctan (hilbert f u / f u / π)) := by
    have p : 0 < (face f u 1).im := by rw [face_im]; exact mul_pos pi_pos (pos u hu)
    rw [phase,cos_at_ratio _ p,face_re,face_im,div_mul_eq_div_div_swap]
  intro u hu v hv le
  rw [l u hu,l v hv]
  exact strictMonoOn_sin.monotoneOn (Ioo_subset_Icc_self (arctan_mem_Ioo _))
    (Ioo_subset_Icc_self (arctan_mem_Ioo _))
    (arctan_mono (div_le_div_of_nonneg_right (ord hu hv le) pi_pos.le))

end Cut

end Zitter.BubbleChain
