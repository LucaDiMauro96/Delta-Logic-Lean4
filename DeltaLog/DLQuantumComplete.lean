/-
Copyright (c) 2026 Luca Di Mauro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Di Mauro
-/
module

public import DeltaLog.ImproveModel
public import DeltaLog.DLHilbertian
import all DeltaLog.DLHilbertian
import all DeltaLog.DeltaLogicBase
public import Mathlib.Tactic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# `DLQuantumComplete`: completing the quantum formalization of Paper 4

This module is an additive, self-contained completion of the open formalization
items of Paper 4 (`Paper4_DeltaQL.tex`).  It imports `DeltaLog.ImproveModel` and
`DeltaLog.DLHilbertian` without modifying either module and provides four
independent developments:

1. **Finite-dimensional Weyl obstruction.**  The determinant constraint
   `weyl_det_constraint` and its contradiction form
   `no_finite_dim_weyl_realization`: in finite dimension `d ≥ 1`, invertible
   matrices satisfying the Weyl relation can only exist if
   `(exp (i θ)) ^ d = 1`.
2. **Concrete inhabitant of `WeylForcingSystem`.**  For the clock-and-shift
   pair on `EuclideanSpace ℂ (Fin d)` (`U_C = Z_d`, `U_L = X_d`, with
   `Z_d = diag (ω ^ k)`, `ω = exp (2πi / d)`, and `X_d` the cyclic shift), we
   prove unitarity, the Weyl relation with phase `θ = 2π / d`, and instantiate
   `DeltaQuantumHilbert.WeylForcingSystem` for `d ≥ 3` together with its
   self-adjoint chiral observable.  (At `d = 2`, `θ = π` has `sin θ = 0`, so the
   non-degeneracy field `sin_θ_ne_zero` of `WeylForcingSystem` cannot hold; the
   clock-shift pair and its Weyl relation are nevertheless constructed for all
   `d` by `clockMatrix`, `shiftMatrix`, `clockOp`, `shiftOp`, and
   `clockOp_mul_shiftOp`.)
3. **Full 2×2 Lindblad master equation and semigroup.**  The dephasing
   evolution `lindbladEvol γ ρ₀ t` keeps the diagonal entries of `ρ₀` fixed and
   decays the off-diagonal entries by `e^{-γt}`.  We prove the zero-time and
   semigroup laws, trace preservation, preservation of positive
   semidefiniteness for `t ≥ 0`, the exact matrix ODE
   `dρ/dt = lindbladGenerator 0 (γ/2) 0 ρ` in the `HasDerivAt` sense, and the
   decay of the off-diagonal entries to zero.  (`lindbladGenerator 0 γ 0` has
   the same dephasing rate after rescaling time, recorded in
   `lindblad_master_ode_rate`.)
4. **Strict unitary category and equiv transport.**  `UnitaryHilbertObj` has
   complex Hilbert spaces as objects and `UnitaryHilbertHom` has linear
   isometric equivalences as morphisms; `UnitaryHilbertCat` is the resulting
   category.  The forgetful map `unitaryToTypeEquiv` sends every unitary
   morphism to a type equivalence, preserves identities and composition, and
   defines a functor `unitaryHilbertToHoTT` into the HoTT groupoid
   `DeltaQuantumHilbert.CategoricalHoTT.HoTTTypeObj`.

All theorem proofs depend only on the three standard axioms of Lean's
dependent type theory with quotient types and classical choice.
-/

@[expose] public section

namespace DeltaQuantumComplete

open Matrix Complex
open scoped Matrix.Norms.Elementwise

/-! ## 1. Finite-dimensional Weyl obstruction -/

/-- **Weyl determinant constraint.**  If two `d × d` complex matrices satisfy
the Weyl relation `U_C * U_L = e^{iθ} • (U_L * U_C)` and both are invertible,
then `(e^{iθ})^d = 1`.  The proof takes determinants of both sides, using
multiplicativity of the determinant and `det (c • A) = c ^ d * det A`. -/
theorem weyl_det_constraint (d : ℕ)
    (U_C U_L : Matrix (Fin d) (Fin d) ℂ) {θ : ℝ}
    (h : U_C * U_L = Complex.exp (Complex.I * (θ : ℂ)) • (U_L * U_C))
    (hC : U_C.det ≠ 0) (hL : U_L.det ≠ 0) :
    (Complex.exp (Complex.I * (θ : ℂ))) ^ d = 1 := by
  have hdet := congrArg Matrix.det h
  simp only [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin] at hdet
  rw [mul_comm U_L.det U_C.det] at hdet
  have hprod : U_C.det * U_L.det ≠ 0 := mul_ne_zero hC hL
  have h2 : (Complex.exp (Complex.I * (θ : ℂ))) ^ d * (U_C.det * U_L.det)
      = 1 * (U_C.det * U_L.det) := by
    rw [one_mul]
    exact hdet.symm
  exact mul_right_cancel₀ hprod h2

/-- **No finite-dimensional Weyl realization.**  If `(e^{iθ})^d ≠ 1`, there
is no pair of invertible `d × d` complex matrices satisfying the Weyl relation
with phase `θ`. -/
theorem no_finite_dim_weyl_realization (d : ℕ)
    (U_C U_L : Matrix (Fin d) (Fin d) ℂ) {θ : ℝ}
    (h : U_C * U_L = Complex.exp (Complex.I * (θ : ℂ)) • (U_L * U_C))
    (hC : U_C.det ≠ 0) (hL : U_L.det ≠ 0)
    (hnot : (Complex.exp (Complex.I * (θ : ℂ))) ^ d ≠ 1) : False :=
  hnot (weyl_det_constraint d U_C U_L h hC hL)

/-- A unitary matrix (`U * Uᴴ = 1`) has nonzero determinant. -/
theorem det_ne_zero_of_mul_conjTranspose_eq_one {d : ℕ}
    (U : Matrix (Fin d) (Fin d) ℂ) (hU : U * Uᴴ = 1) : U.det ≠ 0 := by
  intro hdet
  have h := congrArg Matrix.det hU
  rw [Matrix.det_mul, Matrix.det_one] at h
  rw [hdet, zero_mul] at h
  exact zero_ne_one h

/-- **No finite-dimensional unitary Weyl realization.**  Invertibility in
`no_finite_dim_weyl_realization` can be replaced by unitarity of both matrices. -/
theorem no_unitary_finite_dim_weyl_realization (d : ℕ)
    (U_C U_L : Matrix (Fin d) (Fin d) ℂ) {θ : ℝ}
    (h : U_C * U_L = Complex.exp (Complex.I * (θ : ℂ)) • (U_L * U_C))
    (hC : U_C * U_Cᴴ = 1) (hL : U_L * U_Lᴴ = 1)
    (hnot : (Complex.exp (Complex.I * (θ : ℂ))) ^ d ≠ 1) : False :=
  no_finite_dim_weyl_realization d U_C U_L h
    (det_ne_zero_of_mul_conjTranspose_eq_one U_C hC)
    (det_ne_zero_of_mul_conjTranspose_eq_one U_L hL) hnot

/-! ## 2. A concrete inhabitant of `WeylForcingSystem`: clock and shift -/

/-- The clock phase `ω = exp (2πi / d)`. -/
noncomputable def clockPhase (d : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi / (d : ℝ)) : ℝ) * Complex.I)

/-- `ω` written as `exp (i θ)` with `θ = 2π / d`. -/
lemma clockPhase_eq_exp (d : ℕ) :
    clockPhase d =
      Complex.exp (Complex.I * ((2 * Real.pi / (d : ℝ) : ℝ) : ℂ)) := by
  unfold clockPhase
  congr 1
  rw [mul_comm]

/-- The clock phase lies on the unit circle. -/
lemma norm_clockPhase (d : ℕ) : ‖clockPhase d‖ = 1 := by
  unfold clockPhase
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi / (d : ℝ))

/-- `ω` is unitary in `ℂ`: `ω * star ω = 1`. -/
lemma clockPhase_mul_star (d : ℕ) : clockPhase d * star (clockPhase d) = 1 := by
  have hnorm : ‖clockPhase d‖ = 1 := norm_clockPhase d
  calc clockPhase d * star (clockPhase d)
      = clockPhase d * (starRingEnd ℂ (clockPhase d)) := rfl
    _ = ↑(Complex.normSq (clockPhase d)) := by rw [Complex.mul_conj]
    _ = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm]
      norm_num

lemma star_clockPhase_mul (d : ℕ) : star (clockPhase d) * clockPhase d = 1 := by
  rw [mul_comm, clockPhase_mul_star d]

/-- `ω ^ d = 1`. -/
lemma clockPhase_pow_d {d : ℕ} (hd : d ≠ 0) : (clockPhase d) ^ d = 1 := by
  unfold clockPhase
  rw [← Complex.exp_nat_mul]
  have harg : (↑d : ℂ) * (((2 * Real.pi / (d : ℝ)) : ℝ) * Complex.I)
      = 2 * (Real.pi : ℂ) * Complex.I := by
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
    push_cast
    field_simp
  rw [harg, Complex.exp_two_pi_mul_I]

/-- The clock matrix `Z_d = diag (1, ω, …, ω^{d-1})`. -/
noncomputable def clockMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal (fun k : Fin d => (clockPhase d) ^ (k : ℕ))

/-- The cyclic shift matrix `X_d` associated with `finRotate d`. -/
noncomputable def shiftMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  ((finRotate d)⁻¹).permMatrix ℂ

/-- Entries of a permutation matrix: `(σ.permMatrix R) i j = 1` if
`σ i = j`, and `0` otherwise. -/
lemma permMatrix_apply {n : Type*} [DecidableEq n]
    (σ : Equiv.Perm n) (R : Type*) [Zero R] [One R] (i j : n) :
    (σ.permMatrix R) i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, Equiv.toPEquiv, PEquiv.toMatrix_apply]

lemma clockMatrix_mul_conjTranspose (d : ℕ) :
    clockMatrix d * (clockMatrix d)ᴴ = 1 := by
  unfold clockMatrix
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_eq_one]
  funext i
  simp only [Pi.one_apply, Pi.star_apply]
  rw [star_pow, ← mul_pow, clockPhase_mul_star d, one_pow]

lemma conjTranspose_clockMatrix_mul (d : ℕ) :
    (clockMatrix d)ᴴ * clockMatrix d = 1 := by
  unfold clockMatrix
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_eq_one]
  funext i
  simp only [Pi.one_apply, Pi.star_apply]
  rw [star_pow, ← mul_pow, star_clockPhase_mul d, one_pow]

lemma shiftMatrix_mul_conjTranspose (d : ℕ) :
    shiftMatrix d * (shiftMatrix d)ᴴ = 1 := by
  unfold shiftMatrix
  rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
  simp

lemma conjTranspose_shiftMatrix_mul (d : ℕ) :
    (shiftMatrix d)ᴴ * shiftMatrix d = 1 := by
  unfold shiftMatrix
  rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
  simp

/-- The exponent relation responsible for the Weyl phase:
`ω^i = ω * ω^{i-1}`, with `i - 1` taken cyclically in `Fin d`. -/
lemma clockPhase_pow_eq_mul_pred (d : ℕ) (i : Fin d) :
    (clockPhase d) ^ (i : ℕ) =
      clockPhase d * (clockPhase d) ^ (((finRotate d)⁻¹ i : Fin d) : ℕ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt i.isLt)
  rw [Equiv.Perm.inv_def]
  by_cases hi : i = 0
  · subst hi
    rw [finRotate_symm_apply (0 : Fin (m + 1))]
    simp only [zero_sub, Fin.coe_neg_one, Fin.val_zero, pow_zero]
    rw [← pow_succ', clockPhase_pow_d (Nat.succ_ne_zero m)]
  · rw [finRotate_symm_apply i]
    rw [Fin.val_sub_one_of_ne_zero hi]
    have hpos : 1 ≤ (i : ℕ) := by
      have : (i : ℕ) ≠ 0 := by
        intro h0
        exact hi (Fin.ext h0)
      omega
    rw [← pow_succ']
    congr 2
    omega

/-- **Clock–shift Weyl relation at matrix level**:
`Z_d X_d = ω • (X_d Z_d)`, with `ω = exp (2πi / d)`. -/
lemma clockMatrix_mul_shiftMatrix (d : ℕ) :
    clockMatrix d * shiftMatrix d =
      clockPhase d • (shiftMatrix d * clockMatrix d) := by
  ext i j
  simp only [clockMatrix, shiftMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul, permMatrix_apply]
  by_cases hij : (finRotate d)⁻¹ i = j
  · rw [if_pos hij, ← hij, clockPhase_pow_eq_mul_pred d i]
    ring
  · rw [if_neg hij]
    ring

/-- The continuous linear operator on `EuclideanSpace ℂ (Fin d)` associated
with a matrix. -/
noncomputable def matrixOp (d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) :
    EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
  LinearMap.toContinuousLinearMap M.toEuclideanLin

lemma matrixOp_one (d : ℕ) : matrixOp d 1 = 1 := by
  simp only [matrixOp, Matrix.toEuclideanLin, Matrix.toLpLin_one]
  ext x
  rfl

lemma matrixOp_mul (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    matrixOp d (A * B) = matrixOp d A * matrixOp d B := by
  unfold matrixOp
  rw [show (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]]
  rfl

lemma matrixOp_smul (d : ℕ) (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    matrixOp d (c • A) = c • matrixOp d A := by
  unfold matrixOp
  rw [show (c • A).toEuclideanLin = c • A.toEuclideanLin by
    simp [Matrix.toEuclideanLin]]
  simp

lemma matrixOp_adjoint (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    ContinuousLinearMap.adjoint (matrixOp d A) = matrixOp d Aᴴ := by
  unfold matrixOp
  rw [← LinearMap.adjoint_toContinuousLinearMap,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

/-- The clock unitary `U_C = Z_d` as a continuous linear operator. -/
noncomputable def clockOp (d : ℕ) :
    EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
  matrixOp d (clockMatrix d)

/-- The shift unitary `U_L = X_d` as a continuous linear operator. -/
noncomputable def shiftOp (d : ℕ) :
    EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
  matrixOp d (shiftMatrix d)

lemma clockOp_mul_adjoint (d : ℕ) :
    clockOp d * ContinuousLinearMap.adjoint (clockOp d) = 1 := by
  unfold clockOp
  rw [matrixOp_adjoint, ← matrixOp_mul, clockMatrix_mul_conjTranspose, matrixOp_one]

lemma clockOp_adjoint_mul (d : ℕ) :
    ContinuousLinearMap.adjoint (clockOp d) * clockOp d = 1 := by
  unfold clockOp
  rw [matrixOp_adjoint, ← matrixOp_mul, conjTranspose_clockMatrix_mul, matrixOp_one]

lemma shiftOp_mul_adjoint (d : ℕ) :
    shiftOp d * ContinuousLinearMap.adjoint (shiftOp d) = 1 := by
  unfold shiftOp
  rw [matrixOp_adjoint, ← matrixOp_mul, shiftMatrix_mul_conjTranspose, matrixOp_one]

lemma shiftOp_adjoint_mul (d : ℕ) :
    ContinuousLinearMap.adjoint (shiftOp d) * shiftOp d = 1 := by
  unfold shiftOp
  rw [matrixOp_adjoint, ← matrixOp_mul, conjTranspose_shiftMatrix_mul, matrixOp_one]

/-- **Clock–shift Weyl relation** for the continuous linear operators:
`clockOp d * shiftOp d = ω • (shiftOp d * clockOp d)`.  It holds for every `d`. -/
lemma clockOp_mul_shiftOp (d : ℕ) :
    clockOp d * shiftOp d = clockPhase d • (shiftOp d * clockOp d) := by
  unfold clockOp shiftOp
  rw [← matrixOp_mul, ← matrixOp_mul, clockMatrix_mul_shiftMatrix, matrixOp_smul]

/-- The phase `θ = 2π / d` has `sin θ ≠ 0` once `d ≥ 3`. -/
lemma clockPhase_sin_ne_zero {d : ℕ} (hd : 3 ≤ d) :
    Real.sin (2 * Real.pi / (d : ℝ)) ≠ 0 := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hpos : 0 < 2 * Real.pi / (d : ℝ) := by
    exact div_pos (by positivity) hdpos
  have hlt : 2 * Real.pi / (d : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hdpos]
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith [Real.pi_pos]
  exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'

/-- At `d = 2` the phase `θ = 2π / 2 = π` satisfies `sin θ = 0`, which is why
`WeylForcingSystem` (whose field `sin_θ_ne_zero` requires a nondegenerate phase)
cannot be instantiated by the clock–shift pair at `d = 2`. -/
lemma sin_two_pi_div_two : Real.sin (2 * Real.pi / (2 : ℝ)) = 0 := by
  have h : 2 * Real.pi / (2 : ℝ) = Real.pi := by ring
  rw [h, Real.sin_pi]

/-- **Concrete `WeylForcingSystem`** on `EuclideanSpace ℂ (Fin d)` for `d ≥ 3`,
given by the clock and shift unitaries with phase `θ = 2π / d`. -/
noncomputable def concreteWeylSystem (d : ℕ) (hd : 3 ≤ d) :
    DeltaQuantumHilbert.WeylForcingSystem (EuclideanSpace ℂ (Fin d)) where
  U_C := clockOp d
  U_L := shiftOp d
  θ := 2 * Real.pi / (d : ℝ)
  sin_θ_ne_zero := clockPhase_sin_ne_zero hd
  U_C_unitary_left := clockOp_adjoint_mul d
  U_C_unitary_right := clockOp_mul_adjoint d
  U_L_unitary_left := shiftOp_adjoint_mul d
  U_L_unitary_right := shiftOp_mul_adjoint d
  weyl_comm := by
    rw [clockOp_mul_shiftOp, clockPhase_eq_exp]

/-- Alias for the clock–shift `WeylForcingSystem` inhabitant. -/
noncomputable def instClockShiftWeylSystem (d : ℕ) (hd : 3 ≤ d) :
    DeltaQuantumHilbert.WeylForcingSystem (EuclideanSpace ℂ (Fin d)) :=
  concreteWeylSystem d hd

/-- The chiral observable induced by the concrete clock–shift system is
self-adjoint. -/
theorem concreteWeyl_chi_selfAdjoint (d : ℕ) (hd : 3 ≤ d) :
    IsSelfAdjoint (concreteWeylSystem d hd).chi :=
  DeltaQuantumHilbert.WeylForcingSystem.weyl_chi_selfAdjoint (concreteWeylSystem d hd)

/-! ## 3. Full 2×2 Lindblad master equation and semigroup -/

open DeltaQuantumHilbert.SpectralAndLindblad

/-- Two-by-two positive semidefinite matrices (not necessarily normalized):
Hermiticity, nonnegative diagonal entries, and the determinant/Cauchy–Schwarz
condition `|ρ₀₁|² ≤ ρ₀₀ ρ₁₁`. -/
def PosSemidef2 (ρ : QubitMat) : Prop :=
  ρᴴ = ρ ∧ 0 ≤ (ρ 0 0).re ∧ 0 ≤ (ρ 1 1).re ∧
    Complex.normSq (ρ 0 1) ≤ (ρ 0 0).re * (ρ 1 1).re

/-- The dephasing evolution of a qubit density matrix: diagonal entries are
constant and off-diagonal entries decay as `e^{-γt}`. -/
noncomputable def lindbladEvol (γ : ℝ) (ρ₀ : QubitMat) (t : ℝ) : QubitMat :=
  !![ρ₀ 0 0, ((Real.exp (-γ * t) : ℝ) : ℂ) * ρ₀ 0 1;
     ((Real.exp (-γ * t) : ℝ) : ℂ) * ρ₀ 1 0, ρ₀ 1 1]

/-- At time zero, `lindbladEvol γ ρ₀ 0 = ρ₀`. -/
lemma lindbladEvol_zero (γ : ℝ) (ρ₀ : QubitMat) :
    lindbladEvol γ ρ₀ 0 = ρ₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lindbladEvol]

/-- Semigroup law for the dephasing evolution:
`lindbladEvol γ ρ₀ (s + t) = lindbladEvol γ (lindbladEvol γ ρ₀ s) t`. -/
lemma lindbladEvol_semigroup (γ : ℝ) (ρ₀ : QubitMat) (s t : ℝ) :
    lindbladEvol γ ρ₀ (s + t) = lindbladEvol γ (lindbladEvol γ ρ₀ s) t := by
  have hExp : Complex.exp (-((γ : ℂ) * ((s : ℂ) + (t : ℂ)))) =
      Complex.exp (-((γ : ℂ) * (t : ℂ))) * Complex.exp (-((γ : ℂ) * (s : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lindbladEvol]
  all_goals
    rw [hExp]
    ring

/-- The dephasing evolution preserves the trace of `ρ₀`. -/
lemma lindbladEvol_trace (γ : ℝ) (ρ₀ : QubitMat) (t : ℝ) :
    Matrix.trace (lindbladEvol γ ρ₀ t) = Matrix.trace ρ₀ := by
  simp [lindbladEvol, Matrix.trace, Fin.sum_univ_two]

lemma lindbladEvol_conjTranspose {γ : ℝ} {ρ₀ : QubitMat} (hρ : ρ₀ᴴ = ρ₀) (t : ℝ) :
    (lindbladEvol γ ρ₀ t)ᴴ = lindbladEvol γ ρ₀ t := by
  have h00 : (starRingEnd ℂ) (ρ₀ 0 0) = ρ₀ 0 0 := by
    have := congrArg (fun M : QubitMat => M 0 0) hρ
    simpa [Matrix.conjTranspose, Complex.star_def] using this
  have h11 : (starRingEnd ℂ) (ρ₀ 1 1) = ρ₀ 1 1 := by
    have := congrArg (fun M : QubitMat => M 1 1) hρ
    simpa [Matrix.conjTranspose, Complex.star_def] using this
  have h01 : (starRingEnd ℂ) (ρ₀ 1 0) = ρ₀ 0 1 := by
    have := congrArg (fun M : QubitMat => M 0 1) hρ
    simpa [Matrix.conjTranspose, Complex.star_def] using this
  have h10 : (starRingEnd ℂ) (ρ₀ 0 1) = ρ₀ 1 0 := by
    have := congrArg (fun M : QubitMat => M 1 0) hρ
    simpa [Matrix.conjTranspose, Complex.star_def] using this
  have hExpStar : (starRingEnd ℂ) (Complex.exp (-((γ : ℂ) * (t : ℂ)))) =
      Complex.exp (-((γ : ℂ) * (t : ℂ))) := by
    rw [← Complex.exp_conj]
    congr 1
    simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lindbladEvol, Matrix.conjTranspose, h00, h01, h10, h11, hExpStar]

/-- **Positive semidefiniteness is preserved** by `lindbladEvol γ ρ₀ t` for
`γ > 0` and `t ≥ 0`, under the assumptions that `ρ₀` is Hermitian, has
nonnegative diagonal entries, and satisfies the 2×2 determinant condition
`|ρ₀₁|² ≤ ρ₀₀ ρ₁₁`. -/
theorem lindbladEvol_posSemidef {γ : ℝ} (hγ : 0 < γ) {ρ₀ : QubitMat}
    (t : ℝ) (ht : 0 ≤ t) (hHerm : ρ₀ᴴ = ρ₀)
    (h00 : 0 ≤ (ρ₀ 0 0).re) (h11 : 0 ≤ (ρ₀ 1 1).re)
    (hdet : Complex.normSq (ρ₀ 0 1) ≤ (ρ₀ 0 0).re * (ρ₀ 1 1).re) :
    PosSemidef2 (lindbladEvol γ ρ₀ t) := by
  have hExpPos : 0 ≤ Real.exp (-γ * t) := le_of_lt (Real.exp_pos _)
  have hExpLe : Real.exp (-γ * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hd_le : Complex.normSq (((Real.exp (-γ * t) : ℝ) : ℂ)) ≤ 1 := by
    rw [Complex.normSq_ofReal]
    calc Real.exp (-γ * t) * Real.exp (-γ * t) ≤ 1 * 1 :=
          mul_le_mul hExpLe hExpLe hExpPos zero_le_one
      _ = 1 := by norm_num
  have hsq : Complex.normSq (lindbladEvol γ ρ₀ t 0 1) =
      Complex.normSq (((Real.exp (-γ * t) : ℝ) : ℂ)) * Complex.normSq (ρ₀ 0 1) := by
    simp [lindbladEvol, Complex.normSq_mul]
  refine ⟨lindbladEvol_conjTranspose hHerm t, ?_, ?_, ?_⟩
  · simpa [lindbladEvol] using h00
  · simpa [lindbladEvol] using h11
  · calc Complex.normSq (lindbladEvol γ ρ₀ t 0 1)
        = Complex.normSq (((Real.exp (-γ * t) : ℝ) : ℂ)) * Complex.normSq (ρ₀ 0 1) := hsq
      _ ≤ 1 * Complex.normSq (ρ₀ 0 1) :=
          mul_le_mul_of_nonneg_right hd_le (Complex.normSq_nonneg _)
      _ = Complex.normSq (ρ₀ 0 1) := one_mul _
      _ ≤ (ρ₀ 0 0).re * (ρ₀ 1 1).re := hdet
      _ = (lindbladEvol γ ρ₀ t 0 0).re * (lindbladEvol γ ρ₀ t 1 1).re := by
          simp [lindbladEvol]

/-- Bundled form of `lindbladEvol_posSemidef`. -/
theorem lindbladEvol_posSemidef_bundled {γ : ℝ} (hγ : 0 < γ) {ρ₀ : QubitMat}
    (t : ℝ) (ht : 0 ≤ t) (hρ : PosSemidef2 ρ₀) :
    PosSemidef2 (lindbladEvol γ ρ₀ t) := by
  obtain ⟨hHerm, h00, h11, hdet⟩ := hρ
  exact lindbladEvol_posSemidef hγ t ht hHerm h00 h11 hdet

/-- Derivative of the complex exponential decay factor `t ↦ exp (-(γ t))`. -/
lemma hasDerivAt_exp_decay (γ t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (-((γ : ℂ) * (s : ℂ))))
      (-(γ : ℂ) * Complex.exp (-((γ : ℂ) * (t : ℂ)))) t := by
  have hlin : HasDerivAt (fun s : ℝ => -γ * s) (-γ) t := by
    simpa using (hasDerivAt_id t).const_mul (-γ)
  have hreal : HasDerivAt (fun s : ℝ => Real.exp (-γ * s))
      (Real.exp (-γ * t) * (-γ)) t := hlin.exp
  have hof : HasDerivAt (fun s : ℝ => ((Real.exp (-γ * s) : ℝ) : ℂ))
      (↑(Real.exp (-γ * t) * (-γ)) : ℂ) t := hreal.ofReal_comp
  convert hof using 1
  · funext s
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  · push_cast
    rw [show -(γ : ℂ) * (t : ℂ) = -((γ : ℂ) * (t : ℂ)) by ring]
    ring

/-- Entry `(0,1)` of `lindbladEvol`. -/
lemma lindbladEvol_apply_zero_one (γ : ℝ) (ρ₀ : QubitMat) (t : ℝ) :
    lindbladEvol γ ρ₀ t 0 1 = ((Real.exp (-γ * t) : ℝ) : ℂ) * ρ₀ 0 1 := by
  simp [lindbladEvol]

/-- Explicit generator formula at `H_S = 0` and `Γ = 0`:
`lindbladGenerator 0 γ 0 ρ` acts diagonally by `0` and multiplies the
off-diagonal entries by `-2γ`. -/
lemma lindbladGenerator_zero_H_zero_Gamma (γ : ℝ) (ρ : QubitMat) :
    lindbladGenerator 0 γ 0 ρ =
      !![0, -(2 * (γ : ℂ)) * ρ 0 1; -(2 * (γ : ℂ)) * ρ 1 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lindbladGenerator, matComm, matAntiComm, sigmaZLocal, sigmaMinus, sigmaPlus,
      Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]
  all_goals ring

/-- **Lindblad master equation** in `HasDerivAt` form:
`d/dt lindbladEvol γ ρ₀ t = lindbladGenerator 0 (γ/2) 0 (lindbladEvol γ ρ₀ t)`.
The factor `γ/2` compensates for the convention of `lindbladGenerator`, whose
dephasing term `γ (σ_z ρ σ_z - ρ)` acts on off-diagonal entries by `-2γ`. -/
theorem lindblad_master_ode (γ : ℝ) (ρ₀ : QubitMat) (t : ℝ) :
    HasDerivAt (fun s : ℝ => lindbladEvol γ ρ₀ s)
      (lindbladGenerator 0 (γ / 2) 0 (lindbladEvol γ ρ₀ t)) t := by
  change HasDerivAt (fun s : ℝ => fun i j : Fin 2 => lindbladEvol γ ρ₀ s i j)
    (fun i j : Fin 2 => lindbladGenerator 0 (γ / 2) 0 (lindbladEvol γ ρ₀ t) i j) t
  rw [hasDerivAt_pi]
  intro i
  rw [hasDerivAt_pi]
  intro j
  fin_cases i <;> fin_cases j
  · simp [lindbladEvol, lindbladGenerator, matComm, matAntiComm, sigmaZLocal,
      sigmaMinus, sigmaPlus]
    exact hasDerivAt_const t (ρ₀ 0 0)
  · simp [lindbladEvol, lindbladGenerator, matComm, matAntiComm, sigmaZLocal,
      sigmaMinus, sigmaPlus]
    exact ((hasDerivAt_exp_decay γ t).mul_const (ρ₀ 0 1)).congr_deriv (by ring)
  · simp [lindbladEvol, lindbladGenerator, matComm, matAntiComm, sigmaZLocal,
      sigmaMinus, sigmaPlus]
    exact ((hasDerivAt_exp_decay γ t).mul_const (ρ₀ 1 0)).congr_deriv (by ring)
  · simp [lindbladEvol, lindbladGenerator, matComm, matAntiComm, sigmaZLocal,
      sigmaMinus, sigmaPlus]
    exact hasDerivAt_const t (ρ₀ 1 1)

/-- Version of the master equation with the unscaled `lindbladGenerator 0 γ 0`
and dephasing rate `2γ`: `d/dt lindbladEvol (2γ) ρ₀ t =
lindbladGenerator 0 γ 0 (lindbladEvol (2γ) ρ₀ t)`. -/
theorem lindblad_master_ode_rate (γ : ℝ) (ρ₀ : QubitMat) (t : ℝ) :
    HasDerivAt (fun s : ℝ => lindbladEvol (2 * γ) ρ₀ s)
      (lindbladGenerator 0 γ 0 (lindbladEvol (2 * γ) ρ₀ t)) t := by
  have h2 : (2 * γ) / 2 = γ := by ring
  simpa [h2] using lindblad_master_ode (2 * γ) ρ₀ t

/-- **Decay of the off-diagonal entries**: for `γ > 0`, both off-diagonal
entries of `lindbladEvol γ ρ₀ t` tend to `0` as `t → +∞`. -/
theorem lindbladEvol_offDiag_tendsto_zero {γ : ℝ} (hγ : 0 < γ) (ρ₀ : QubitMat) :
    Filter.Tendsto (fun t : ℝ => lindbladEvol γ ρ₀ t 0 1) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t : ℝ => lindbladEvol γ ρ₀ t 1 0) Filter.atTop (nhds 0) := by
  have hExpReal : Filter.Tendsto (fun t : ℝ => Real.exp (-γ * t))
      Filter.atTop (nhds (0 : ℝ)) := by
    have hNegMul : Filter.Tendsto (fun t : ℝ => (-γ) * t) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ) Filter.tendsto_id
    exact Real.tendsto_exp_atBot.comp hNegMul
  have hExpC : Filter.Tendsto (fun t : ℝ => ((Real.exp (-γ * t) : ℝ) : ℂ))
      Filter.atTop (nhds (0 : ℂ)) := by
    have h := (Complex.ofRealCLM.continuous.tendsto (0 : ℝ)).comp hExpReal
    simpa [Function.comp_def, Complex.ofReal_exp, Complex.ofRealCLM_apply] using h
  constructor
  · have h := hExpC.mul_const (ρ₀ 0 1)
    simpa [lindbladEvol] using h
  · have h := hExpC.mul_const (ρ₀ 1 0)
    simpa [lindbladEvol] using h

/-! ## 4. Strict unitary category and equiv transport -/

universe u

/-- Objects of the category of unimodular Hilbert spaces: complex Hilbert
spaces (complete inner product spaces over `ℂ`). -/
structure UnitaryHilbertObj : Type (u + 1) where
  carrier : Type u
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [innerProductSpace : InnerProductSpace ℂ carrier]
  [completeSpace : CompleteSpace carrier]

attribute [instance] UnitaryHilbertObj.normedAddCommGroup
  UnitaryHilbertObj.innerProductSpace UnitaryHilbertObj.completeSpace

/-- Morphisms in the unitary Hilbert category are linear isometric
equivalences (unitary operators). -/
abbrev UnitaryHilbertHom (H₁ H₂ : UnitaryHilbertObj.{u}) : Type u :=
  H₁.carrier ≃ₗᵢ[ℂ] H₂.carrier

/-- **The strict unitary Hilbert category** `UnitaryHilbertCat`:
objects are complex Hilbert spaces and morphisms are unitary maps, with
identity `LinearIsometryEquiv.refl` and composition `LinearIsometryEquiv.trans`. -/
instance UnitaryHilbertCat : CategoryTheory.Category UnitaryHilbertObj.{u} where
  Hom H₁ H₂ := UnitaryHilbertHom H₁ H₂
  id H := LinearIsometryEquiv.refl ℂ H.carrier
  comp f g := f.trans g
  id_comp f := by ext x; rfl
  comp_id f := by ext x; rfl
  assoc f g h := by ext x; rfl

/-- The forgetful map from unitary maps to underlying type equivalences. -/
def unitaryToTypeEquiv {H₁ H₂ : UnitaryHilbertObj.{u}}
    (f : UnitaryHilbertHom H₁ H₂) : H₁.carrier ≃ H₂.carrier :=
  f.toLinearEquiv.toEquiv

/-- `unitaryToTypeEquiv` preserves identities. -/
theorem unitaryToTypeEquiv_id (H : UnitaryHilbertObj.{u}) :
    unitaryToTypeEquiv (CategoryTheory.CategoryStruct.id H) = Equiv.refl H.carrier := by
  ext x
  rfl

/-- `unitaryToTypeEquiv` preserves composition. -/
theorem unitaryToTypeEquiv_comp {H₁ H₂ H₃ : UnitaryHilbertObj.{u}}
    (f : UnitaryHilbertHom H₁ H₂) (g : UnitaryHilbertHom H₂ H₃) :
    unitaryToTypeEquiv (f.trans g) =
      (unitaryToTypeEquiv f).trans (unitaryToTypeEquiv g) := by
  ext x
  rfl

/-- The forgetful functor from the unitary Hilbert category to the HoTT
groupoid of types: a Hilbert space is sent to its underlying type and a
unitary map to its underlying equivalence. -/
noncomputable def unitaryHilbertToHoTT :
    CategoryTheory.Functor UnitaryHilbertObj.{u}
      DeltaQuantumHilbert.CategoricalHoTT.HoTTTypeObj.{u} where
  obj H := ⟨H.carrier⟩
  map f := unitaryToTypeEquiv f
  map_id H := unitaryToTypeEquiv_id H
  map_comp f g := unitaryToTypeEquiv_comp f g


/-! ## 5. Infinite-dimensional Weyl system on $\ell^2(\mathbb{Z})$ -/

open scoped ENNReal

/-- The Hilbert space `ℓ²(ℤ, ℂ)`. -/
noncomputable abbrev ZL2 := lp (fun _ : ℤ => ℂ) 2

noncomputable def phaseCoeff (θ : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ) * (n : ℂ))

noncomputable def phaseConjCoeff (θ : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (-(Complex.I * (θ : ℂ) * (n : ℂ)))

lemma norm_phaseCoeff (θ : ℝ) (n : ℤ) : ‖phaseCoeff θ n‖ = 1 := by
  unfold phaseCoeff
  have h : Complex.I * (θ : ℂ) * (n : ℂ) = Complex.I * ((θ * n : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, Complex.norm_exp_I_mul_ofReal]

lemma norm_phaseConjCoeff (θ : ℝ) (n : ℤ) : ‖phaseConjCoeff θ n‖ = 1 := by
  unfold phaseConjCoeff
  have h : -(Complex.I * (θ : ℂ) * (n : ℂ)) = Complex.I * ((-(θ * n) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, Complex.norm_exp_I_mul_ofReal]

noncomputable def shiftZFun (ψ : ZL2) : ZL2 :=
  ⟨fun n : ℤ => ψ (n - 1), by
    show Memℓp (fun n : ℤ => ψ (n - 1)) 2
    rw [memℓp_gen_iff (p := 2) (by norm_num)]
    have hψ : Summable (fun n : ℤ => ‖ψ n‖ ^ (2 : ℝ≥0∞).toReal) :=
      (memℓp_gen_iff (p := 2) (by norm_num)).mp (lp.memℓp ψ)
    have hcomp : Summable ((fun n : ℤ => ‖ψ n‖ ^ (2 : ℝ≥0∞).toReal) ∘ (Equiv.subRight (1 : ℤ))) :=
      (Equiv.summable_iff (Equiv.subRight (1 : ℤ))).mpr hψ
    simpa [Equiv.subRight, Function.comp_def] using hcomp⟩

noncomputable def shiftZInvFun (ψ : ZL2) : ZL2 :=
  ⟨fun n : ℤ => ψ (n + 1), by
    show Memℓp (fun n : ℤ => ψ (n + 1)) 2
    rw [memℓp_gen_iff (p := 2) (by norm_num)]
    have hψ : Summable (fun n : ℤ => ‖ψ n‖ ^ (2 : ℝ≥0∞).toReal) :=
      (memℓp_gen_iff (p := 2) (by norm_num)).mp (lp.memℓp ψ)
    have hcomp : Summable ((fun n : ℤ => ‖ψ n‖ ^ (2 : ℝ≥0∞).toReal) ∘ (Equiv.subRight (-1 : ℤ))) :=
      (Equiv.summable_iff (Equiv.subRight (-1 : ℤ))).mpr hψ
    simpa [Equiv.subRight, Function.comp_def] using hcomp⟩

noncomputable def phaseZFun (θ : ℝ) (ψ : ZL2) : ZL2 :=
  ⟨fun n : ℤ => phaseCoeff θ n * ψ n, by
    show Memℓp (fun n : ℤ => phaseCoeff θ n * ψ n) 2
    rw [memℓp_gen_iff (p := 2) (by norm_num)]
    have hψ : Summable (fun n : ℤ => ‖ψ n‖ ^ (2 : ℝ≥0∞).toReal) :=
      (memℓp_gen_iff (p := 2) (by norm_num)).mp (lp.memℓp ψ)
    refine hψ.congr fun n => ?_
    rw [norm_mul, norm_phaseCoeff, one_mul]⟩

noncomputable def phaseZConjFun (θ : ℝ) (ψ : ZL2) : ZL2 :=
  ⟨fun n : ℤ => phaseConjCoeff θ n * ψ n, by
    show Memℓp (fun n : ℤ => phaseConjCoeff θ n * ψ n) 2
    rw [memℓp_gen_iff (p := 2) (by norm_num)]
    have hψ : Summable (fun n : ℤ => ‖ψ n‖ ^ (2 : ℝ≥0∞).toReal) :=
      (memℓp_gen_iff (p := 2) (by norm_num)).mp (lp.memℓp ψ)
    refine hψ.congr fun n => ?_
    rw [norm_mul, norm_phaseConjCoeff, one_mul]⟩

lemma norm_shiftZFun (ψ : ZL2) : ‖shiftZFun ψ‖ = ‖ψ‖ := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
  congr 1
  have hsum := Equiv.tsum_eq (Equiv.subRight (1 : ℤ))
    (fun n : ℤ => ‖ψ n‖ ^ (2 : ENNReal).toReal)
  simpa [shiftZFun, Equiv.subRight] using hsum

lemma norm_shiftZInvFun (ψ : ZL2) : ‖shiftZInvFun ψ‖ = ‖ψ‖ := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
  congr 1
  have hsum := Equiv.tsum_eq (Equiv.subRight (-1 : ℤ))
    (fun n : ℤ => ‖ψ n‖ ^ (2 : ENNReal).toReal)
  simpa [shiftZInvFun, Equiv.subRight] using hsum

lemma norm_phaseZFun (θ : ℝ) (ψ : ZL2) : ‖phaseZFun θ ψ‖ = ‖ψ‖ := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
  congr 1
  apply tsum_congr
  intro n
  simp [phaseZFun, norm_phaseCoeff]

lemma norm_phaseZConjFun (θ : ℝ) (ψ : ZL2) : ‖phaseZConjFun θ ψ‖ = ‖ψ‖ := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
  congr 1
  apply tsum_congr
  intro n
  simp [phaseZConjFun, norm_phaseConjCoeff]

noncomputable def shiftZLinear : ZL2 →ₗ[ℂ] ZL2 where
  toFun := shiftZFun
  map_add' := by
    intro ψ φ
    apply lp.ext
    ext n
    change ψ (n - 1) + φ (n - 1) = ψ (n - 1) + φ (n - 1)
    rfl
  map_smul' := by
    intro c ψ
    apply lp.ext
    ext n
    change c • ψ (n - 1) = c • ψ (n - 1)
    rfl

noncomputable def shiftZInvLinear : ZL2 →ₗ[ℂ] ZL2 where
  toFun := shiftZInvFun
  map_add' := by
    intro ψ φ
    apply lp.ext
    ext n
    change ψ (n + 1) + φ (n + 1) = ψ (n + 1) + φ (n + 1)
    rfl
  map_smul' := by
    intro c ψ
    apply lp.ext
    ext n
    change c • ψ (n + 1) = c • ψ (n + 1)
    rfl

noncomputable def phaseZLinear (θ : ℝ) : ZL2 →ₗ[ℂ] ZL2 where
  toFun := phaseZFun θ
  map_add' := by
    intro ψ φ
    apply lp.ext
    ext n
    change phaseCoeff θ n * (ψ n + φ n) =
      phaseCoeff θ n * ψ n + phaseCoeff θ n * φ n
    rw [mul_add]
  map_smul' := by
    intro c ψ
    apply lp.ext
    ext n
    change phaseCoeff θ n * (c • ψ n) =
      c • (phaseCoeff θ n * ψ n)
    rw [smul_eq_mul, smul_eq_mul]
    ring

noncomputable def phaseZConjLinear (θ : ℝ) : ZL2 →ₗ[ℂ] ZL2 where
  toFun := phaseZConjFun θ
  map_add' := by
    intro ψ φ
    apply lp.ext
    ext n
    change phaseConjCoeff θ n * (ψ n + φ n) =
      phaseConjCoeff θ n * ψ n + phaseConjCoeff θ n * φ n
    rw [mul_add]
  map_smul' := by
    intro c ψ
    apply lp.ext
    ext n
    change phaseConjCoeff θ n * (c • ψ n) =
      c • (phaseConjCoeff θ n * ψ n)
    rw [smul_eq_mul, smul_eq_mul]
    ring

/-- Bilateral shift `(shiftZOp ψ) n = ψ (n - 1)` on `ℓ²(ℤ, ℂ)`. -/
noncomputable def shiftZOp : ZL2 →L[ℂ] ZL2 :=
  shiftZLinear.mkContinuous 1 (by intro ψ; rw [one_mul]; exact (norm_shiftZFun ψ).le)

/-- Inverse of the bilateral shift: `(shiftZInvOp ψ) n = ψ (n + 1)`. -/
noncomputable def shiftZInvOp : ZL2 →L[ℂ] ZL2 :=
  shiftZInvLinear.mkContinuous 1 (by intro ψ; rw [one_mul]; exact (norm_shiftZInvFun ψ).le)

/-- Diagonal phase modulation `(phaseZOp θ ψ) n = exp (i θ n) * ψ n`. -/
noncomputable def phaseZOp (θ : ℝ) : ZL2 →L[ℂ] ZL2 :=
  (phaseZLinear θ).mkContinuous 1 (by intro ψ; rw [one_mul]; exact (norm_phaseZFun θ ψ).le)

/-- Conjugate diagonal phase modulation `(phaseZConjOp θ ψ) n = exp (-i θ n) * ψ n`. -/
noncomputable def phaseZConjOp (θ : ℝ) : ZL2 →L[ℂ] ZL2 :=
  (phaseZConjLinear θ).mkContinuous 1 (by intro ψ; rw [one_mul]; exact (norm_phaseZConjFun θ ψ).le)

@[simp] lemma shiftZOp_apply (ψ : ZL2) (n : ℤ) : shiftZOp ψ n = ψ (n - 1) := by
  simp [shiftZOp, shiftZLinear, shiftZFun]

@[simp] lemma shiftZInvOp_apply (ψ : ZL2) (n : ℤ) : shiftZInvOp ψ n = ψ (n + 1) := by
  simp [shiftZInvOp, shiftZInvLinear, shiftZInvFun]

@[simp] lemma phaseZOp_apply (θ : ℝ) (ψ : ZL2) (n : ℤ) :
    phaseZOp θ ψ n = phaseCoeff θ n * ψ n := by
  simp [phaseZOp, phaseZLinear, phaseZFun]

@[simp] lemma phaseZConjOp_apply (θ : ℝ) (ψ : ZL2) (n : ℤ) :
    phaseZConjOp θ ψ n = phaseConjCoeff θ n * ψ n := by
  simp [phaseZConjOp, phaseZConjLinear, phaseZConjFun]

lemma shiftZ_inner (x y : ZL2) :
    inner ℂ (shiftZInvOp x) y = inner ℂ x (shiftZOp y) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hreindex := Equiv.tsum_eq (Equiv.subRight (-1 : ℤ))
    (fun n : ℤ => inner ℂ (x n) (y (n - 1)))
  simpa [shiftZInvOp_apply, shiftZOp_apply, Equiv.subRight] using hreindex

lemma star_phaseConjCoeff (θ : ℝ) (n : ℤ) :
    (starRingEnd ℂ) (phaseConjCoeff θ n) = phaseCoeff θ n := by
  unfold phaseConjCoeff phaseCoeff
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]
  ring

lemma phaseZ_inner (θ : ℝ) (x y : ZL2) :
    inner ℂ (phaseZConjOp θ x) y = inner ℂ x (phaseZOp θ y) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  simp only [phaseZConjOp_apply, phaseZOp_apply]
  rw [RCLike.inner_apply, RCLike.inner_apply, map_mul, star_phaseConjCoeff]
  ring

lemma adjoint_shiftZOp :
    ContinuousLinearMap.adjoint shiftZOp = shiftZInvOp :=
  ((ContinuousLinearMap.eq_adjoint_iff shiftZInvOp shiftZOp).mpr
    (fun x y => shiftZ_inner x y)).symm

lemma adjoint_phaseZOp (θ : ℝ) :
    ContinuousLinearMap.adjoint (phaseZOp θ) = phaseZConjOp θ :=
  ((ContinuousLinearMap.eq_adjoint_iff (phaseZConjOp θ) (phaseZOp θ)).mpr
    (fun x y => phaseZ_inner θ x y)).symm

lemma phaseCoeff_mul_phaseConjCoeff (θ : ℝ) (n : ℤ) :
    phaseCoeff θ n * phaseConjCoeff θ n = 1 := by
  unfold phaseCoeff phaseConjCoeff
  rw [← Complex.exp_add]
  have h : Complex.I * (θ : ℂ) * (n : ℂ) + -(Complex.I * (θ : ℂ) * (n : ℂ)) = 0 := by ring
  rw [h, Complex.exp_zero]

lemma phaseConjCoeff_mul_phaseCoeff (θ : ℝ) (n : ℤ) :
    phaseConjCoeff θ n * phaseCoeff θ n = 1 := by
  rw [mul_comm, phaseCoeff_mul_phaseConjCoeff]

lemma shiftZOp_adjoint_mul :
    ContinuousLinearMap.adjoint shiftZOp * shiftZOp = 1 := by
  rw [adjoint_shiftZOp]
  ext ψ n
  simp [shiftZInvOp_apply, shiftZOp_apply]

lemma shiftZOp_mul_adjoint :
    shiftZOp * ContinuousLinearMap.adjoint shiftZOp = 1 := by
  rw [adjoint_shiftZOp]
  ext ψ n
  simp [shiftZOp_apply, shiftZInvOp_apply]

lemma phaseZOp_adjoint_mul (θ : ℝ) :
    ContinuousLinearMap.adjoint (phaseZOp θ) * phaseZOp θ = 1 := by
  rw [adjoint_phaseZOp]
  ext ψ n
  simp [phaseZConjOp_apply, phaseZOp_apply]
  rw [← mul_assoc, phaseConjCoeff_mul_phaseCoeff, one_mul]

lemma phaseZOp_mul_adjoint (θ : ℝ) :
    phaseZOp θ * ContinuousLinearMap.adjoint (phaseZOp θ) = 1 := by
  rw [adjoint_phaseZOp]
  ext ψ n
  simp [phaseZConjOp_apply, phaseZOp_apply]
  rw [← mul_assoc, phaseCoeff_mul_phaseConjCoeff, one_mul]

lemma phaseCoeff_sub_one (θ : ℝ) (n : ℤ) :
    phaseCoeff θ (n - 1) = Complex.exp (-(Complex.I * (θ : ℂ))) * phaseCoeff θ n := by
  unfold phaseCoeff
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring


/-- With the shift convention `ψ (n - 1)` and phase `exp (i θ n)`, the Weyl
phase on the right is `exp (-i θ)`; equivalently `phaseZOp θ * shiftZOp` has
phase `exp (i θ)` (see `phaseZOp_mul_shiftZOp`). -/
lemma shiftZOp_mul_phaseZOp (θ : ℝ) :
    shiftZOp * phaseZOp θ =
      Complex.exp (-(Complex.I * (θ : ℂ))) • (phaseZOp θ * shiftZOp) := by
  ext ψ n
  simp [shiftZOp_apply, phaseZOp_apply, phaseCoeff_sub_one]
  ring

lemma phaseZOp_mul_shiftZOp (θ : ℝ) :
    phaseZOp θ * shiftZOp =
      Complex.exp (Complex.I * (θ : ℂ)) • (shiftZOp * phaseZOp θ) := by
  ext ψ n
  simp [shiftZOp_apply, phaseZOp_apply]
  unfold phaseCoeff
  rw [← mul_assoc, ← Complex.exp_add]
  congr 1
  push_cast
  ring_nf

lemma sin_one_ne_zero : Real.sin 1 ≠ 0 := by
  have h0 : (0 : ℝ) < 1 := by norm_num
  have h1 : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  exact (Real.sin_pos_of_pos_of_lt_pi h0 h1).ne'

/-- The concrete infinite-dimensional Weyl system on `ℓ²(ℤ, ℂ)` with
`U_C = shiftZOp` and `U_L = phaseZOp 1`. With the chosen shift and phase
conventions, the phase parameter is `θ = -1`. -/
noncomputable def infiniteDimWeylSystem :
    DeltaQuantumHilbert.WeylForcingSystem ZL2 where
  U_C := shiftZOp
  U_L := phaseZOp 1
  θ := -1
  sin_θ_ne_zero := by
    rw [Real.sin_neg]
    exact neg_ne_zero.mpr sin_one_ne_zero
  U_C_unitary_left := shiftZOp_adjoint_mul
  U_C_unitary_right := shiftZOp_mul_adjoint
  U_L_unitary_left := phaseZOp_adjoint_mul 1
  U_L_unitary_right := phaseZOp_mul_adjoint 1
  weyl_comm := by
    rw [shiftZOp_mul_phaseZOp]
    congr 2
    push_cast
    ring

lemma infiniteDimWeyl_chi_selfAdjoint :
    IsSelfAdjoint infiniteDimWeylSystem.chi :=
  DeltaQuantumHilbert.WeylForcingSystem.weyl_chi_selfAdjoint infiniteDimWeylSystem



/-! ## 6. General GKSL generator, Kraus CPTP maps, and classical limit -/

section GeneralGKSLCrausClassicalLimit

open Matrix Complex MeasureTheory
open scoped ComplexOrder BigOperators ENNReal

/-- General GKSL/Lindblad generator for an arbitrary finite family of jump operators `L`. -/
noncomputable def gkslGenerator {ι : Type*} (s : Finset ι) (H : QubitMat)
    (L : ι → QubitMat) (ρ : QubitMat) : QubitMat :=
  -Complex.I • (H * ρ - ρ * H) +
    ∑ k ∈ s, (L k * ρ * (L k)ᴴ -
      ((1 / 2 : ℂ)) • ((L k)ᴴ * L k * ρ + ρ * (L k)ᴴ * L k))

/-- Kraus operator-sum channel associated with a finite family of Kraus operators `K`. -/
noncomputable def krausChannel {ι : Type*} (s : Finset ι) (K : ι → QubitMat)
    (ρ : QubitMat) : QubitMat :=
  ∑ k ∈ s, K k * ρ * (K k)ᴴ

lemma trace_hamiltonian_term_zero (H ρ : QubitMat) :
    Matrix.trace (-Complex.I • (H * ρ - ρ * H)) = 0 := by
  rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm H ρ]
  simp

lemma trace_jump_term_zero (L ρ : QubitMat) :
    Matrix.trace (L * ρ * Lᴴ -
      ((1 / 2 : ℂ)) • (Lᴴ * L * ρ + ρ * Lᴴ * L)) = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add]
  have h1 : Matrix.trace (L * ρ * Lᴴ) = Matrix.trace (Lᴴ * L * ρ) := by
    calc Matrix.trace (L * ρ * Lᴴ) = Matrix.trace (Lᴴ * (L * ρ)) := by
          rw [Matrix.trace_mul_comm (L * ρ) Lᴴ]
      _ = Matrix.trace (Lᴴ * L * ρ) := by rw [Matrix.mul_assoc]
  have h2 : Matrix.trace (ρ * Lᴴ * L) = Matrix.trace (Lᴴ * L * ρ) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm ρ (Lᴴ * L)]
  rw [h1, h2]
  simp only [smul_eq_mul]
  ring

theorem gkslGenerator_trace_zero {ι : Type*} (s : Finset ι) (H : QubitMat)
    (L : ι → QubitMat) (ρ : QubitMat) :
    Matrix.trace (gkslGenerator s H L ρ) = 0 := by
  unfold gkslGenerator
  rw [Matrix.trace_add, trace_hamiltonian_term_zero]
  have hsum : Matrix.trace (∑ k ∈ s, (L k * ρ * (L k)ᴴ -
      ((1 / 2 : ℂ)) • ((L k)ᴴ * L k * ρ + ρ * (L k)ᴴ * L k))) = 0 := by
    rw [Matrix.trace_sum]
    apply Finset.sum_eq_zero
    intro k hk
    exact trace_jump_term_zero (L k) ρ
  rw [hsum, add_zero]

lemma isHermitian_hamiltonian_term (H ρ : QubitMat) (hH : H.IsHermitian) (hρ : ρ.IsHermitian) :
    (-Complex.I • (H * ρ - ρ * H)).IsHermitian := by
  rw [Matrix.IsHermitian]
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hH, hρ]
  have hstar : star (-Complex.I) = Complex.I := by
    simp
  rw [hstar]
  simp only [smul_sub, neg_smul]
  abel

lemma isHermitian_jump_term (L ρ : QubitMat) (hρ : ρ.IsHermitian) :
    (L * ρ * Lᴴ - ((1 / 2 : ℂ)) • (Lᴴ * L * ρ + ρ * Lᴴ * L)).IsHermitian := by
  rw [Matrix.IsHermitian]
  have h1 : (L * ρ * Lᴴ)ᴴ = L * ρ * Lᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hρ]
    rw [Matrix.mul_assoc]
  have h2 : (Lᴴ * L * ρ + ρ * Lᴴ * L)ᴴ = Lᴴ * L * ρ + ρ * Lᴴ * L := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hρ]
    simp [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [add_comm]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, h1, h2]
  have hstar : star ((1 / 2 : ℂ)) = (1 / 2 : ℂ) := by
    simp
  rw [hstar]

lemma gkslGenerator_isHermitian {ι : Type*} (s : Finset ι) (H : QubitMat)
    (L : ι → QubitMat) (ρ : QubitMat) (hH : H.IsHermitian) (hρ : ρ.IsHermitian) :
    (gkslGenerator s H L ρ).IsHermitian := by
  unfold gkslGenerator
  apply Matrix.IsHermitian.add
  · exact isHermitian_hamiltonian_term H ρ hH hρ
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro k hk
    exact isHermitian_jump_term (L k) ρ hρ



open Matrix Complex
open scoped ComplexOrder BigOperators

lemma complex_zero_le_ofReal {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) := by
  rw [Complex.le_def]
  simp [Complex.ofReal_re, Complex.ofReal_im, hr]

lemma quadForm_eq (ρ : QubitMat) (v : QubitVec) :
    star v ⬝ᵥ (ρ *ᵥ v) =
      (starRingEnd ℂ) (v 0) * (ρ 0 0 * v 0 + ρ 0 1 * v 1) +
      (starRingEnd ℂ) (v 1) * (ρ 1 0 * v 0 + ρ 1 1 * v 1) := by
  simp [dotProduct, mulVec, Fin.sum_univ_two]

lemma hermitian_entry00 {ρ : QubitMat} (h : ρᴴ = ρ) :
    (starRingEnd ℂ) (ρ 0 0) = ρ 0 0 := by
  have := congrArg (fun M : QubitMat => M 0 0) h
  simpa [Matrix.conjTranspose_apply, Complex.star_def] using this

lemma hermitian_entry11 {ρ : QubitMat} (h : ρᴴ = ρ) :
    (starRingEnd ℂ) (ρ 1 1) = ρ 1 1 := by
  have := congrArg (fun M : QubitMat => M 1 1) h
  simpa [Matrix.conjTranspose_apply, Complex.star_def] using this

lemma hermitian_entry10 {ρ : QubitMat} (h : ρᴴ = ρ) :
    ρ 1 0 = (starRingEnd ℂ) (ρ 0 1) := by
  have := congrArg (fun M : QubitMat => M 1 0) h
  simpa [Matrix.conjTranspose_apply, Complex.star_def] using this.symm

lemma complete_square_identity (x y b s : ℂ) (hs : (starRingEnd ℂ) s = s) (hs0 : s ≠ 0) :
    s * (x + (b / s) * y) * (starRingEnd ℂ) (x + (b / s) * y) =
      s * (x * (starRingEnd ℂ) x) + b * (starRingEnd ℂ) x * y +
        (starRingEnd ℂ) b * (starRingEnd ℂ) y * x +
          (b * (starRingEnd ℂ) b) * (y * (starRingEnd ℂ) y) / s := by
  simp only [map_add, map_mul, map_div₀, hs]
  field_simp [hs0]
  ring

lemma posSemidef2_to_posSemidef {ρ : QubitMat} (hρ : PosSemidef2 ρ) :
    ρ.PosSemidef := by
  obtain ⟨hHerm, h00, h11, hdet⟩ := hρ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, ?_⟩
  intro v
  have ha : ρ 0 0 = ((ρ 0 0).re : ℂ) := by
    have := (Complex.conj_eq_iff_re).mp (hermitian_entry00 hHerm)
    exact this.symm
  have hd : ρ 1 1 = ((ρ 1 1).re : ℂ) := by
    have := (Complex.conj_eq_iff_re).mp (hermitian_entry11 hHerm)
    exact this.symm
  have hc : ρ 1 0 = (starRingEnd ℂ) (ρ 0 1) := hermitian_entry10 hHerm
  have hQ := quadForm_eq ρ v
  rw [hQ, ha, hd, hc]
  by_cases ha0 : (ρ 0 0).re = 0
  · have hb0 : ρ 0 1 = 0 := by
      have hnorm : Complex.normSq (ρ 0 1) ≤ 0 := by
        simpa [ha0] using hdet
      exact Complex.normSq_eq_zero.mp (le_antisymm hnorm (Complex.normSq_nonneg _))
    have hmain : (starRingEnd ℂ) (v 0) * (((ρ 0 0).re : ℂ) * v 0 + ρ 0 1 * v 1) +
        (starRingEnd ℂ) (v 1) * ((starRingEnd ℂ) (ρ 0 1) * v 0 + ((ρ 1 1).re : ℂ) * v 1) =
        ((ρ 1 1).re : ℂ) * (v 1 * (starRingEnd ℂ) (v 1)) := by
      rw [hb0]
      simp [ha0]
      ring
    rw [hmain]
    have hy : v 1 * (starRingEnd ℂ) (v 1) = (Complex.normSq (v 1) : ℂ) :=
      Complex.mul_conj (v 1)
    have hmul : ((ρ 1 1).re : ℂ) * (Complex.normSq (v 1) : ℂ) =
        (((ρ 1 1).re * Complex.normSq (v 1) : ℝ) : ℂ) := by push_cast; ring
    rw [hy, hmul]
    exact complex_zero_le_ofReal (mul_nonneg h11 (Complex.normSq_nonneg _))
  · have hapos : 0 < (ρ 0 0).re := lt_of_le_of_ne h00 (Ne.symm ha0)
    let s : ℂ := ((ρ 0 0).re : ℂ)
    have hs_real : (starRingEnd ℂ) s = s := by
      simp [s]
    have hs0 : s ≠ 0 := by
      intro hs
      apply ha0
      have : ((ρ 0 0).re : ℂ) = 0 := by simpa [s] using hs
      exact_mod_cast this
    have hsplit := complete_square_identity (v 0) (v 1) (ρ 0 1) s hs_real hs0
    have hcoef : ((ρ 1 1).re : ℂ) - (Complex.normSq (ρ 0 1) : ℂ) / s =
        (((ρ 1 1).re - Complex.normSq (ρ 0 1) / (ρ 0 0).re : ℝ) : ℂ) := by
      simp [s]
    have hQeq : (starRingEnd ℂ) (v 0) * (s * v 0 + ρ 0 1 * v 1) +
        (starRingEnd ℂ) (v 1) * ((starRingEnd ℂ) (ρ 0 1) * v 0 + ((ρ 1 1).re : ℂ) * v 1) =
        s * ((v 0 + (ρ 0 1 / s) * v 1) * (starRingEnd ℂ) (v 0 + (ρ 0 1 / s) * v 1)) +
          (((ρ 1 1).re - Complex.normSq (ρ 0 1) / (ρ 0 0).re : ℝ) : ℂ) *
            (v 1 * (starRingEnd ℂ) (v 1)) := by
      have hb : ρ 0 1 * (starRingEnd ℂ) (ρ 0 1) = (Complex.normSq (ρ 0 1) : ℂ) := by
        rw [Complex.mul_conj]
      calc
        (starRingEnd ℂ) (v 0) * (s * v 0 + ρ 0 1 * v 1) +
            (starRingEnd ℂ) (v 1) * ((starRingEnd ℂ) (ρ 0 1) * v 0 + ((ρ 1 1).re : ℂ) * v 1)
            = s * (v 0 * (starRingEnd ℂ) (v 0)) + ρ 0 1 * (starRingEnd ℂ) (v 0) * v 1 +
              (starRingEnd ℂ) (ρ 0 1) * (starRingEnd ℂ) (v 1) * v 0 +
              ((ρ 1 1).re : ℂ) * (v 1 * (starRingEnd ℂ) (v 1)) := by ring
        _ = (s * (v 0 * (starRingEnd ℂ) (v 0)) + ρ 0 1 * (starRingEnd ℂ) (v 0) * v 1 +
              (starRingEnd ℂ) (ρ 0 1) * (starRingEnd ℂ) (v 1) * v 0 +
              (ρ 0 1 * (starRingEnd ℂ) (ρ 0 1)) * (v 1 * (starRingEnd ℂ) (v 1)) / s) +
              (((ρ 1 1).re : ℂ) - (ρ 0 1 * (starRingEnd ℂ) (ρ 0 1)) / s) *
                (v 1 * (starRingEnd ℂ) (v 1)) := by
              field_simp [hs0]
              ring
        _ = s * ((v 0 + (ρ 0 1 / s) * v 1) * (starRingEnd ℂ) (v 0 + (ρ 0 1 / s) * v 1)) +
              (((ρ 1 1).re : ℂ) - (Complex.normSq (ρ 0 1) : ℂ) / s) *
                (v 1 * (starRingEnd ℂ) (v 1)) := by
              rw [← hsplit, hb]
              ring
        _ = s * ((v 0 + (ρ 0 1 / s) * v 1) * (starRingEnd ℂ) (v 0 + (ρ 0 1 / s) * v 1)) +
              (((ρ 1 1).re - Complex.normSq (ρ 0 1) / (ρ 0 0).re : ℝ) : ℂ) *
                (v 1 * (starRingEnd ℂ) (v 1)) := by rw [hcoef]
    -- coefficient nonneg
    have hcoef_nonneg : 0 ≤ (ρ 1 1).re - Complex.normSq (ρ 0 1) / (ρ 0 0).re := by
      have hdiv : Complex.normSq (ρ 0 1) / (ρ 0 0).re ≤ (ρ 1 1).re := by
        rw [div_le_iff₀ hapos]
        linarith [hdet]
      linarith
    -- rewrite hQeq to real cast nonneg
    rw [hQeq]
    have hz : (v 0 + (ρ 0 1 / s) * v 1) * (starRingEnd ℂ) (v 0 + (ρ 0 1 / s) * v 1) =
        (Complex.normSq (v 0 + (ρ 0 1 / s) * v 1) : ℂ) := Complex.mul_conj _
    have hy : v 1 * (starRingEnd ℂ) (v 1) = (Complex.normSq (v 1) : ℂ) :=
      Complex.mul_conj (v 1)
    rw [hz, hy]
    have hmul1 : s * (Complex.normSq (v 0 + (ρ 0 1 / s) * v 1) : ℂ) =
        (((ρ 0 0).re * Complex.normSq (v 0 + (ρ 0 1 / s) * v 1) : ℝ) : ℂ) := by
      simp [s]
    have hmul2 : (((ρ 1 1).re - Complex.normSq (ρ 0 1) / (ρ 0 0).re : ℝ) : ℂ) *
        (Complex.normSq (v 1) : ℂ) =
        ((((ρ 1 1).re - Complex.normSq (ρ 0 1) / (ρ 0 0).re) * Complex.normSq (v 1) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hmul1, hmul2, ← Complex.ofReal_add]
    exact complex_zero_le_ofReal (add_nonneg (mul_nonneg h00 (Complex.normSq_nonneg _))
      (mul_nonneg hcoef_nonneg (Complex.normSq_nonneg _)))

lemma posSemidef_to_posSemidef2 {ρ : QubitMat} (hρ : ρ.PosSemidef) :
    PosSemidef2 ρ := by
  have hHerm : ρᴴ = ρ := hρ.1
  have hc : ρ 1 0 = (starRingEnd ℂ) (ρ 0 1) := hermitian_entry10 hHerm
  have ha : ρ 0 0 = ((ρ 0 0).re : ℂ) := by
    have := (Complex.conj_eq_iff_re).mp (hermitian_entry00 hHerm)
    exact this.symm
  have hd : ρ 1 1 = ((ρ 1 1).re : ℂ) := by
    have := (Complex.conj_eq_iff_re).mp (hermitian_entry11 hHerm)
    exact this.symm
  have h00 : 0 ≤ (ρ 0 0).re := by
    have h := hρ.re_dotProduct_nonneg (Pi.single (0 : Fin 2) (1 : ℂ))
    -- simplify Q = ρ00
    have hQ : star (Pi.single (0 : Fin 2) (1 : ℂ)) ⬝ᵥ (ρ *ᵥ (Pi.single (0 : Fin 2) (1 : ℂ))) = ρ 0 0 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two]
    rw [hQ] at h
    exact h
  have h11 : 0 ≤ (ρ 1 1).re := by
    have h := hρ.re_dotProduct_nonneg (Pi.single (1 : Fin 2) (1 : ℂ))
    have hQ : star (Pi.single (1 : Fin 2) (1 : ℂ)) ⬝ᵥ (ρ *ᵥ (Pi.single (1 : Fin 2) (1 : ℂ))) = ρ 1 1 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two]
    rw [hQ] at h
    exact h
  have hdet : Complex.normSq (ρ 0 1) ≤ (ρ 0 0).re * (ρ 1 1).re := by
    have h := hρ.det_nonneg
    -- compute det
    have hdet_eq : ρ.det = (((ρ 0 0).re * (ρ 1 1).re - Complex.normSq (ρ 0 1) : ℝ) : ℂ) := by
      rw [Matrix.det_fin_two]
      rw [ha, hd, hc]
      have hb : ρ 0 1 * (starRingEnd ℂ) (ρ 0 1) = (Complex.normSq (ρ 0 1) : ℂ) :=
        Complex.mul_conj (ρ 0 1)
      rw [hb]
      simp only [Complex.ofReal_re]
      push_cast
      ring
    rw [hdet_eq] at h
    have hre := (Complex.le_def.mp h).1
    simp [Complex.ofReal_re] at hre
    linarith
  exact ⟨hHerm, h00, h11, hdet⟩


lemma trace_conjTranspose_mul_mul_eq (K ρ : QubitMat) :
    Matrix.trace (K * ρ * Kᴴ) = Matrix.trace (Kᴴ * K * ρ) := by
  rw [Matrix.trace_mul_comm (K * ρ) Kᴴ]
  rw [Matrix.mul_assoc]

theorem krausChannel_trace {ι : Type*} (s : Finset ι) (K : ι → QubitMat)
    (ρ : QubitMat) (hK : (∑ k ∈ s, (K k)ᴴ * K k) = 1) :
    Matrix.trace (krausChannel s K ρ) = Matrix.trace ρ := by
  unfold krausChannel
  rw [Matrix.trace_sum]
  calc
    ∑ k ∈ s, Matrix.trace (K k * ρ * (K k)ᴴ)
        = ∑ k ∈ s, Matrix.trace ((K k)ᴴ * K k * ρ) := by
          apply Finset.sum_congr rfl
          intro k hk
          exact trace_conjTranspose_mul_mul_eq (K k) ρ
    _ = Matrix.trace (∑ k ∈ s, (K k)ᴴ * K k * ρ) := by
          rw [Matrix.trace_sum]
    _ = Matrix.trace ((∑ k ∈ s, (K k)ᴴ * K k) * ρ) := by
          rw [Finset.sum_mul]
    _ = Matrix.trace ρ := by rw [hK, one_mul]

theorem krausChannel_posSemidef {ι : Type*} (s : Finset ι) (K : ι → QubitMat)
    {ρ : QubitMat} (hρ : PosSemidef2 ρ) :
    PosSemidef2 (krausChannel s K ρ) := by
  have hPSD : ρ.PosSemidef := posSemidef2_to_posSemidef hρ
  have hsum : (∑ k ∈ s, K k * ρ * (K k)ᴴ).PosSemidef := by
    exact Matrix.posSemidef_sum s (fun k hk =>
      Matrix.PosSemidef.mul_mul_conjTranspose_same hPSD (K k))
  exact posSemidef_to_posSemidef2 (by simpa [krausChannel] using hsum)

lemma star_dotProduct_mulVec_eq (M : QubitMat) (v w : QubitVec) :
    star v ⬝ᵥ (M *ᵥ w) = star (Mᴴ *ᵥ v) ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec (Mᴴ) v,
    Matrix.conjTranspose_conjTranspose]

lemma quadraticForm_krausTerm (K ρ : QubitMat) (v : QubitVec) :
    star v ⬝ᵥ ((K * ρ * Kᴴ) *ᵥ v) =
      star (Kᴴ *ᵥ v) ⬝ᵥ (ρ *ᵥ (Kᴴ *ᵥ v)) := by
  have hmul : (K * ρ * Kᴴ) *ᵥ v = K *ᵥ (ρ *ᵥ (Kᴴ *ᵥ v)) := by
    calc
      (K * ρ * Kᴴ) *ᵥ v = (K * ρ) *ᵥ (Kᴴ *ᵥ v) :=
        (Matrix.mulVec_mulVec v (K * ρ) Kᴴ).symm
      _ = K *ᵥ (ρ *ᵥ (Kᴴ *ᵥ v)) :=
        (Matrix.mulVec_mulVec (Kᴴ *ᵥ v) K ρ).symm
  rw [hmul, star_dotProduct_mulVec_eq]

/-- Explicit two-element Kraus family for the qubit dephasing channel:
`K₀ = √(1 - p) • 1`, `K₁ = √p • sigmaZ`, with `p = (1 - exp (-γ t)) / 2`. -/
noncomputable def dephasingKraus (γ t : ℝ) : Fin 2 → QubitMat
  | 0 => ((Real.sqrt (1 - (1 - Real.exp (-γ * t)) / 2) : ℝ) : ℂ) • (1 : QubitMat)
  | 1 => ((Real.sqrt ((1 - Real.exp (-γ * t)) / 2) : ℝ) : ℂ) • Step2_WeylChirality.sigmaZ

theorem krausChannel_dephasing_eq_lindbladEvol {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t)
    (ρ : QubitMat) :
    krausChannel Finset.univ (dephasingKraus γ t) ρ = lindbladEvol γ ρ t := by
  have hexp_le_one : Real.exp (-γ * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hexp_nonneg : 0 ≤ Real.exp (-γ * t) := le_of_lt (Real.exp_pos _)
  let p : ℝ := (1 - Real.exp (-γ * t)) / 2
  let a : ℂ := ((Real.sqrt (1 - p) : ℝ) : ℂ)
  let b : ℂ := ((Real.sqrt p : ℝ) : ℂ)
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hp1 : p ≤ 1 := by dsimp [p]; linarith
  have ha2 : a * a = ((1 - p : ℝ) : ℂ) := by
    dsimp [a]
    rw [← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
  have hb2 : b * b = (p : ℂ) := by
    dsimp [b]
    rw [← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt hp0]
  have hcoef2 : ((1 - p : ℝ) : ℂ) - (p : ℂ) = Complex.exp (-((γ : ℂ) * (t : ℂ))) := by
    have hreal : (1 - p) - p = Real.exp (-γ * t) := by dsimp [p]; ring
    calc
      ((1 - p : ℝ) : ℂ) - (p : ℂ) = (((1 - p) - p : ℝ) : ℂ) := by push_cast; ring
      _ = ((Real.exp (-γ * t) : ℝ) : ℂ) := by rw [hreal]
      _ = Complex.exp (-((γ : ℂ) * (t : ℂ))) := by
        rw [Complex.ofReal_exp]
        congr 1
        push_cast
        ring
  have hK0 : dephasingKraus γ t 0 = a • (1 : QubitMat) := by
    simp [dephasingKraus, a, p]
  have hK1 : dephasingKraus γ t 1 = b • Step2_WeylChirality.sigmaZ := by
    simp [dephasingKraus, b, p]
  have hastar : (starRingEnd ℂ) a = a := by simp [a]
  have hbstar : (starRingEnd ℂ) b = b := by simp [b]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [krausChannel, Fin.sum_univ_two, hK0, hK1,
      Step2_WeylChirality.sigmaZ, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, hastar, hbstar, lindbladEvol]
  · calc
      a * (a * ρ 0 0) + b * (ρ 0 0 * b)
          = (a * a) * ρ 0 0 + (b * b) * ρ 0 0 := by ring
      _ = ((1 - p : ℝ) : ℂ) * ρ 0 0 + (p : ℂ) * ρ 0 0 := by rw [ha2, hb2]
      _ = ρ 0 0 := by push_cast; ring
  · calc
      a * (a * ρ 0 1) - b * (ρ 0 1 * b)
          = (a * a) * ρ 0 1 - (b * b) * ρ 0 1 := by ring
      _ = (((1 - p : ℝ) : ℂ) - (p : ℂ)) * ρ 0 1 := by rw [ha2, hb2]; ring
      _ = Complex.exp (-((γ : ℂ) * (t : ℂ))) * ρ 0 1 := by rw [hcoef2]
  · calc
      a * (a * ρ 1 0) - b * (ρ 1 0 * b)
          = (a * a) * ρ 1 0 - (b * b) * ρ 1 0 := by ring
      _ = (((1 - p : ℝ) : ℂ) - (p : ℂ)) * ρ 1 0 := by rw [ha2, hb2]; ring
      _ = Complex.exp (-((γ : ℂ) * (t : ℂ))) * ρ 1 0 := by rw [hcoef2]
  · calc
      a * (a * ρ 1 1) + b * (ρ 1 1 * b)
          = (a * a) * ρ 1 1 + (b * b) * ρ 1 1 := by ring
      _ = ((1 - p : ℝ) : ℂ) * ρ 1 1 + (p : ℂ) * ρ 1 1 := by rw [ha2, hb2]
      _ = ρ 1 1 := by push_cast; ring

/-- **Continuous classical limit of a Weyl family**: if a uniformly bounded family of
operators satisfies the Weyl relation with phase `exp (i θ)`, then its commutator
norm tends to zero as `θ → 0`. -/
theorem weyl_commutator_tendsto_zero {H : Type*} [NormedRing H] [NormedAlgebra ℂ H]
    (U_C U_L : ℝ → H)
    (hWeyl : ∀ θ : ℝ, U_C θ * U_L θ =
      Complex.exp (Complex.I * (θ : ℂ)) • (U_L θ * U_C θ))
    (hBound : ∃ M : ℝ, ∀ θ : ℝ, ‖U_L θ * U_C θ‖ ≤ M) :
    Filter.Tendsto (fun θ : ℝ => ‖U_C θ * U_L θ - U_L θ * U_C θ‖)
      (nhds 0) (nhds 0) := by
  obtain ⟨M, hM⟩ := hBound
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  have hExpCont2 : Continuous (fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ)) - 1) := by
    fun_prop
  have hExpT : Filter.Tendsto (fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ)) - 1)
      (nhds 0) (nhds (0 : ℂ)) := by
    simpa using (hExpCont2.tendsto (0 : ℝ))
  have hExpNorm : Filter.Tendsto
      (fun θ : ℝ => ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖) (nhds 0) (nhds 0) := by
    simpa using hExpT.norm
  have hg : Filter.Tendsto
      (fun θ : ℝ => M * ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖) (nhds 0) (nhds 0) := by
    simpa using (tendsto_const_nhds (x := M)).mul hExpNorm
  refine squeeze_zero (fun θ => norm_nonneg _) (fun θ => ?_) hg
  have hsub : Complex.exp (Complex.I * (θ : ℂ)) • (U_L θ * U_C θ) - U_L θ * U_C θ =
      (Complex.exp (Complex.I * (θ : ℂ)) - 1) • (U_L θ * U_C θ) := by
    rw [sub_smul, one_smul]
  calc
    ‖U_C θ * U_L θ - U_L θ * U_C θ‖
        = ‖(Complex.exp (Complex.I * (θ : ℂ)) - 1) • (U_L θ * U_C θ)‖ := by
          rw [hWeyl θ, hsub]
    _ = ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ * ‖U_L θ * U_C θ‖ := by
          rw [norm_smul]
    _ ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ * M := by
          exact mul_le_mul_of_nonneg_left (hM θ) (norm_nonneg _)
    _ = M * ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ := by ring


end GeneralGKSLCrausClassicalLimit

end DeltaQuantumComplete

end
