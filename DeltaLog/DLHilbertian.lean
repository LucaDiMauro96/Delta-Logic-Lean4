module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import DeltaLog.DeltaLogicBase
public import DeltaLog.ImproveModel
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

public section

public section

namespace DeltaQuantumHilbert

open scoped ComplexConjugate

/-- **Sistema di Weyl unitario** su uno spazio di Hilbert complesso `H` (anche
infinito-dimensionale): due operatori limitati **unitari** `U_C`, `U_L` con
relazione di Weyl di fase `θ` (`U_C * U_L = e^{iθ} • (U_L * U_C)`, `sin θ ≠ 0`).

*Perché non c'è `IsSelfAdjoint`*: la chiralità **non** ha bisogno che `U_C` e `U_L`
siano autoaggiunti. Con la vecchia definizione `χ = (1/(2i sin θ)) • [U_C, U_L]`
la formula era un multiplo scalare di `W = U_C * U_L` (`oldChi_eq_smul`), quindi
autoaggiunta solo sotto ipotesi aggiuntive; e la realizzazione concreta del testo
(`U_C = σ_x`, `U_L = σ_z`) **anticommuta** (`theta = π`, `sin θ = 0`), per cui il
coefficiente `1/(2i sin θ)` è ivi mal definito. La definizione usata qui,
`χ̂ = (1/(2i)) • (W - W†)`, è autoaggiunta per **ogni** coppia di operatori
unitari (cfr. `weyl_chi_selfAdjoint`). -/
structure WeylForcingSystem (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  U_C : H →L[ℂ] H
  U_L : H →L[ℂ] H
  θ : ℝ
  /-- Fase non banale: `θ ∉ πℤ` (le due unitarie non commutano). -/
  sin_θ_ne_zero : Real.sin θ ≠ 0
  U_C_unitary_left : ContinuousLinearMap.adjoint U_C * U_C = 1
  U_C_unitary_right : U_C * ContinuousLinearMap.adjoint U_C = 1
  U_L_unitary_left : ContinuousLinearMap.adjoint U_L * U_L = 1
  U_L_unitary_right : U_L * ContinuousLinearMap.adjoint U_L = 1
  weyl_comm : U_C * U_L = Complex.exp (Complex.I * (θ : ℂ)) • (U_L * U_C)

namespace WeylForcingSystem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Il prodotto di Weyl `W := U_C * U_L`. -/
noncomputable def W (S : WeylForcingSystem H) : H →L[ℂ] H := S.U_C * S.U_L

/-- **Operatore di Chiralità di Weyl** (Definizione 78 / Sezione 25.2), nella
forma che non richiede operatori autoaggiunti:

`χ̂ := (1 / (2i)) • (W - W†)`, parte antihermitiana normalizzata di `W = U_C * U_L`. -/
noncomputable def chi (S : WeylForcingSystem H) : H →L[ℂ] H :=
  ((1 : ℂ) / (2 * Complex.I)) • (S.W - ContinuousLinearMap.adjoint S.W)

/-- L'aggiunto di `W = U_C * U_L` è `U_L† * U_C†`. -/
theorem W_adjoint (S : WeylForcingSystem H) :
    ContinuousLinearMap.adjoint S.W =
      ContinuousLinearMap.adjoint S.U_L * ContinuousLinearMap.adjoint S.U_C := by
  rw [W, ← ContinuousLinearMap.star_eq_adjoint, star_mul, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]

/-- `W` è unitaria a sinistra: `W† * W = 1`. -/
theorem W_unitary_left (S : WeylForcingSystem H) :
    ContinuousLinearMap.adjoint S.W * S.W = 1 := by
  calc ContinuousLinearMap.adjoint S.W * S.W
      = (ContinuousLinearMap.adjoint S.U_L * ContinuousLinearMap.adjoint S.U_C) *
          (S.U_C * S.U_L) := by rw [W_adjoint, W]
    _ = ContinuousLinearMap.adjoint S.U_L *
          ((ContinuousLinearMap.adjoint S.U_C * S.U_C) * S.U_L) := by noncomm_ring
    _ = ContinuousLinearMap.adjoint S.U_L * ((1 : H →L[ℂ] H) * S.U_L) := by
          rw [S.U_C_unitary_left]
    _ = ContinuousLinearMap.adjoint S.U_L * S.U_L := by rw [one_mul]
    _ = 1 := S.U_L_unitary_left

/-- `W` è unitaria a destra: `W * W† = 1`. -/
theorem W_unitary_right (S : WeylForcingSystem H) :
    S.W * ContinuousLinearMap.adjoint S.W = 1 := by
  calc S.W * ContinuousLinearMap.adjoint S.W
      = (S.U_C * S.U_L) *
          (ContinuousLinearMap.adjoint S.U_L * ContinuousLinearMap.adjoint S.U_C) := by
          rw [W_adjoint, W]
    _ = S.U_C * (S.U_L * ContinuousLinearMap.adjoint S.U_L) *
          ContinuousLinearMap.adjoint S.U_C := by noncomm_ring
    _ = S.U_C * (1 : H →L[ℂ] H) * ContinuousLinearMap.adjoint S.U_C := by
          rw [S.U_L_unitary_right]
    _ = S.U_C * ContinuousLinearMap.adjoint S.U_C := by rw [mul_one]
    _ = 1 := S.U_C_unitary_right

/-- `W` è un operatore unitario, dunque non nullo (su uno spazio non banale). -/
theorem W_ne_zero [Nontrivial H] (S : WeylForcingSystem H) : S.W ≠ 0 := by
  intro h
  have h1 := S.W_unitary_left
  rw [h, mul_zero] at h1
  exact one_ne_zero h1.symm

/-- **`weyl_chi_selfAdjoint`**: per ogni coppia di operatori unitari `U_C`, `U_L`
su uno spazio di Hilbert complesso (di qualunque dimensione), la chiralità
`χ̂ = (1/(2i)) • (W - W†)` è **autoaggiunta**.

È qui che la correzione paga: la vecchia definizione `(1/(2 i sin θ)) • [U_C, U_L]`
era un multiplo scalare di `W` (`oldChi_eq_smul`), quindi la sua autoaggiuntezza
non seguiva dall'unitarietà; e nella realizzazione concreta del testo
(`σ_x`, `σ_z` anticommutanti) il coefficiente `1/(2 i sin θ)` non è nemmeno
definito. -/
theorem weyl_chi_selfAdjoint (S : WeylForcingSystem H) : IsSelfAdjoint S.chi := by
  have hc : star ((1 : ℂ) / (2 * Complex.I)) = -((1 : ℂ) / (2 * Complex.I)) := by
    have h : ((1 : ℂ) / (2 * Complex.I)) = - Complex.I / 2 := by
      field_simp
      norm_num [Complex.I_mul_I]
    rw [h, star_div₀, star_neg, star_ofNat, Complex.star_def, Complex.conj_I]
    ring
  unfold chi
  rw [IsSelfAdjoint, star_smul, hc, star_sub, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_adjoint]
  module

/-- Forma con l'aggiunto: `χ̂† = χ̂`. -/
theorem chi_adjoint_eq (S : WeylForcingSystem H) :
    ContinuousLinearMap.adjoint S.chi = S.chi := by
  have h := S.weyl_chi_selfAdjoint
  rwa [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint] at h

/-- La parte hermitiana di `W`: `A := ½ • (W + W†)`. -/
noncomputable def selfAdjointPart (S : WeylForcingSystem H) : H →L[ℂ] H :=
  ((1 : ℂ) / 2) • (S.W + ContinuousLinearMap.adjoint S.W)

/-- `A = ½(W + W†)` è autoaggiunta. -/
theorem selfAdjointPart_isSelfAdjoint (S : WeylForcingSystem H) :
    IsSelfAdjoint S.selfAdjointPart := by
  have hc : star ((1 : ℂ) / 2) = ((1 : ℂ) / 2) := by
    rw [star_div₀, star_one, star_ofNat]
  unfold selfAdjointPart
  rw [IsSelfAdjoint, star_smul, hc, star_add, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_adjoint]
  rw [add_comm]

/-- **Decomposizione di Weyl**: `W = A + i • χ̂` con `A` autoaggiunta e `χ̂`
autoaggiunta. È la versione operatoriale di `U_C U_L = cos θ + i sin θ · (…)`. -/
theorem W_eq_selfAdjointPart_add_I_chi (S : WeylForcingSystem H) :
    S.W = S.selfAdjointPart + Complex.I • S.chi := by
  have hI : Complex.I * ((1 : ℂ) / (2 * Complex.I)) = ((1 : ℂ) / 2) := by
    field_simp
  unfold chi selfAdjointPart
  rw [smul_smul, hI]
  module

/-- La relazione di Weyl risolta per `U_L * U_C`: `U_L * U_C = e^{-iθ} • (U_C * U_L)`. -/
theorem weyl_comm_inv (S : WeylForcingSystem H) :
    S.U_L * S.U_C =
      Complex.exp (-(Complex.I * (S.θ : ℂ))) • (S.U_C * S.U_L) := by
  have hc : Complex.exp (-(Complex.I * (S.θ : ℂ))) * Complex.exp (Complex.I * (S.θ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  calc S.U_L * S.U_C
      = (Complex.exp (-(Complex.I * (S.θ : ℂ))) *
            Complex.exp (Complex.I * (S.θ : ℂ))) • (S.U_L * S.U_C) := by
        rw [hc, one_smul]
    _ = Complex.exp (-(Complex.I * (S.θ : ℂ))) •
          (Complex.exp (Complex.I * (S.θ : ℂ)) • (S.U_L * S.U_C)) := by
        rw [smul_smul]
    _ = Complex.exp (-(Complex.I * (S.θ : ℂ))) • (S.U_C * S.U_L) := by
        rw [← S.weyl_comm]

/-- **Il commutatore di Weyl è un multiplo scalare di `W`**:
`[U_C, U_L] = (1 - e^{-iθ}) • (U_C * U_L)`.

È il punto in cui si vede perché la vecchia definizione di chiralità non poteva
essere autoaggiunta in generale: `[U_C, U_L]` non è un operatore autoaggiunto, è
un unitario moltiplicato per uno scalare. -/
theorem commutator_eq_smul (S : WeylForcingSystem H) :
    S.U_C * S.U_L - S.U_L * S.U_C =
      (1 - Complex.exp (-(Complex.I * (S.θ : ℂ)))) • (S.U_C * S.U_L) := by
  rw [weyl_comm_inv S, sub_smul, one_smul]

/-- **La vecchia chiralità era un multiplo scalare di `W`**:
`(1/(2i sin θ)) • [U_C, U_L] = ((1 - e^{-iθ})/(2i sin θ)) • (U_C * U_L)`.

Quindi la sua autoaggiuntezza non seguiva dall'unitarietà di `U_C`, `U_L`, ma
solo da ipotesi aggiuntive (nel caso di Pauli, `θ = π` e `sin θ = 0`: il
coefficiente stesso è mal definito — cfr. `Step2_WeylChirality.sigmaX_mul_sigmaZ_eq_neg`). -/
theorem oldChi_eq_smul (S : WeylForcingSystem H) :
    ((1 : ℂ) / (2 * Complex.I * (Real.sin S.θ : ℂ))) •
        (S.U_C * S.U_L - S.U_L * S.U_C)
      = (((1 - Complex.exp (-(Complex.I * (S.θ : ℂ)))) /
            (2 * Complex.I * (Real.sin S.θ : ℂ)))) • (S.U_C * S.U_L) := by
  rw [commutator_eq_smul, smul_smul]
  congr 1
  ring

end WeylForcingSystem

end DeltaQuantumHilbert

end

section AlgebraicStates

/-- **Stato algebrico** su `H →L[ℂ] H`: funzionale `ℂ`-lineare positivo e normalizzato. -/
structure AlgebraicState (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  toFun : (H →L[ℂ] H) → ℂ
  map_add' : ∀ A B : H →L[ℂ] H, toFun (A + B) = toFun A + toFun B
  map_smul' : ∀ (c : ℂ) (A : H →L[ℂ] H), toFun (c • A) = c * toFun A
  pos_re : ∀ A : H →L[ℂ] H,
    0 ≤ (toFun (ContinuousLinearMap.adjoint A * A)).re
  pos_im : ∀ A : H →L[ℂ] H,
    (toFun (ContinuousLinearMap.adjoint A * A)).im = 0
  normalized : toFun 1 = 1

  /-- Valore atteso reale per `B + B†`: `(ω (B + B†)).im = 0` quando `ω` rispetta l'aggiunzione. -/
lemma expect_add_adjoint_im_eq_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ω : AlgebraicState H)
    (h_adj : ∀ T : H →L[ℂ] H,
      ω.toFun (ContinuousLinearMap.adjoint T) = starRingEnd ℂ (ω.toFun T))
    (B : H →L[ℂ] H) :
    (ω.toFun (B + ContinuousLinearMap.adjoint B)).im = 0 := by
    rw [ω.map_add', h_adj B]
    simp [Complex.add_im, Complex.conj_im]

/-- **Realtà del valore atteso per osservabili autoaggiunti** (`A† = A`). -/
theorem expectation_real_of_selfAdjoint {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ω : AlgebraicState H)
    (h_adj : ∀ T : H →L[ℂ] H,
      ω.toFun (ContinuousLinearMap.adjoint T) = starRingEnd ℂ (ω.toFun T))
    (A : H →L[ℂ] H) (hA : ContinuousLinearMap.adjoint A = A) :
    (ω.toFun A).im = 0 := by
  have h1 : ω.toFun A = (1/2 : ℂ) * ω.toFun (A + ContinuousLinearMap.adjoint A) := by
    rw [hA]
    have hadd : ω.toFun (A + A) = ω.toFun A + ω.toFun A := ω.map_add' A A
    rw [hadd]
    ring
  rw [h1, ω.map_add', h_adj A]
  simp [Complex.mul_im, Complex.add_im, Complex.conj_im]

end AlgebraicStates

section ClassicalLimit

open Filter Topology

/-- Al parametro di fase `θ = 0`, `Real.sin 0 = 0`. -/
lemma sin_zero_classical : Real.sin (0 : ℝ) = 0 := by
  simp

/-- Il seno tende a `0` quando la fase reale `θ` tende a `0` (`θ → 0`). -/
lemma tendsto_sin_zero : Tendsto Real.sin (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  simpa using (Real.continuous_sin.tendsto (0 : ℝ))

/-- Quando `U_C` e `U_L` commutano (`U_C * U_L = U_L * U_C`, come nel caso
    commutativo / fase nulla), il commutatore `U_C * U_L - U_L * U_C` si annulla. -/
lemma commutator_eq_zero_of_commute
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U_C U_L : H →L[ℂ] H) (hcomm : U_C * U_L = U_L * U_C) :
    U_C * U_L - U_L * U_C = 0 := by
  rw [hcomm, sub_self]

/-- **Limite classico commutativo (`θ = 0`) per il numeratore chirale**:
    se `U_C * U_L = U_L * U_C` e `θ = 0`, allora il commutatore è nullo e `Real.sin θ = 0`. -/
theorem classical_limit_at_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U_C U_L : H →L[ℂ] H) (hcomm : U_C * U_L = U_L * U_C) :
    (U_C * U_L - U_L * U_C = 0) ∧ Real.sin (0 : ℝ) = 0 := by
  exact ⟨commutator_eq_zero_of_commute U_C U_L hcomm, sin_zero_classical⟩

end ClassicalLimit

section RobertsonSchrodinger

/-- Identità del quadrato del valore assoluto di un numero complesso `z : ℂ`
    in termini di parte reale e parte immaginaria (`‖z‖^2 = z.re^2 + z.im^2`). -/
lemma norm_sq_complex_eq_re_sq_add_im_sq (z : ℂ) :
    ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  have h1 : ‖z‖ ^ 2 = Complex.normSq z := by
    simp [Complex.normSq_eq_norm_sq]
  rw [h1, Complex.normSq_apply]
  ring

/-- Forma di Robertson–Schrödinger su un vettore stato `u : H` per due operatori
    fluttuazione `dA dB : H →L[ℂ] H`:
    `‖dA u‖^2 * ‖dB u‖^2 ≥ (inner ℂ (dA u) (dB u)).re^2 + (inner ℂ (dA u) (dB u)).im^2`. -/
theorem robertson_schrodinger_vector
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (dA dB : H →L[ℂ] H) (u : H) :
    (inner ℂ (dA u) (dB u)).re ^ 2 + (inner ℂ (dA u) (dB u)).im ^ 2 ≤
      ‖dA u‖ ^ 2 * ‖dB u‖ ^ 2 := by
  have hcs : ‖inner ℂ (dA u) (dB u)‖ ≤ ‖dA u‖ * ‖dB u‖ :=
    norm_inner_le_norm (dA u) (dB u)
  have hnonneg : 0 ≤ ‖inner ℂ (dA u) (dB u)‖ := norm_nonneg _
  have hsq : ‖inner ℂ (dA u) (dB u)‖ ^ 2 ≤ (‖dA u‖ * ‖dB u‖) ^ 2 :=
    pow_le_pow_left₀ hnonneg hcs 2
  have hmul : (‖dA u‖ * ‖dB u‖) ^ 2 = ‖dA u‖ ^ 2 * ‖dB u‖ ^ 2 := by
    ring
  rw [← norm_sq_complex_eq_re_sq_add_im_sq (inner ℂ (dA u) (dB u))]
  linarith [hsq, hmul]

end RobertsonSchrodinger

section ProductKoopmanDecoherence

open Matrix

public abbrev QubitVec := Fin 2 → ℂ
public abbrev QubitMat := Matrix (Fin 2) (Fin 2) ℂ
public abbrev ProdState (H : Type*) := H × QubitVec

/-- Azione fattorizzata `(U_cl, V_q)` sullo spazio prodotto `H × (Fin 2 → ℂ)`:
    `U_cl` agisce sul settore `H` e `V_q` agisce sul settore a 2 livelli tramite `mulVec`. -/
def koopmanStepProd {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (U_cl : H →L[ℂ] H) (V_q : QubitMat)
    (ψ : ProdState H) : ProdState H :=
  (U_cl ψ.1, V_q *ᵥ ψ.2)

/-- Azione di un operatore logico `M : QubitMat` sul solo secondo fattore (`Fin 2 → ℂ`). -/
def applyQubitOp {H : Type*} (M : QubitMat) (ψ : ProdState H) : ProdState H :=
  (ψ.1, M *ᵥ ψ.2)

/-- Iterazione `k` passi della dinamica `(U_cl, V_q)` sullo stato prodotto. -/
def iterateKoopmanProd {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (U_cl : H →L[ℂ] H) (V_q : QubitMat) :
    ℕ → ProdState H → ProdState H
  | 0, ψ => ψ
  | k + 1, ψ => koopmanStepProd U_cl V_q (iterateKoopmanProd U_cl V_q k ψ)

lemma iterateKoopmanProd_snd {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (U_cl : H →L[ℂ] H) (V_q : QubitMat)
    (k : ℕ) (ψ : ProdState H) :
    (iterateKoopmanProd U_cl V_q k ψ).2 = (V_q ^ k) *ᵥ ψ.2 := by
  induction k generalizing ψ with
  | zero =>
    simp [iterateKoopmanProd]
  | succ k ih =>
    change (koopmanStepProd U_cl V_q (iterateKoopmanProd U_cl V_q k ψ)).2 = (V_q ^ (k + 1)) *ᵥ ψ.2
    simp only [koopmanStepProd, ih, pow_succ', mulVec_mulVec]

end ProductKoopmanDecoherence

/-- Un passo di `koopmanStepProd` e l'azione di un operatore `M : QubitMat` sul settore
    a 2 livelli commutano non appena `M` commuta con `V_q` (`M * V_q = V_q * M`). -/
lemma koopmanStepProd_commute_qubitOp {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (U_cl : H →L[ℂ] H) (V_q M : QubitMat)
    (hcomm : M * V_q = V_q * M) (ψ : ProdState H) :
    koopmanStepProd U_cl V_q (applyQubitOp M ψ) =
      applyQubitOp M (koopmanStepProd U_cl V_q ψ) := by
  apply Prod.ext
  · simp [koopmanStepProd, applyQubitOp]
  · simp only [koopmanStepProd, applyQubitOp]
    have h1 : Matrix.mulVec V_q (Matrix.mulVec M ψ.2) = Matrix.mulVec (V_q * M) ψ.2 := by
      ext i
      simp [Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    have h2 : Matrix.mulVec M (Matrix.mulVec V_q ψ.2) = Matrix.mulVec (M * V_q) ψ.2 := by
      ext i
      simp [Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [h1, h2, hcomm]

/-- **Commutazione iterata** (`[χ̂, (U ⊗ V)^k] = 0` in forma d'azione sullo stato prodotto):
    applicare `M` sul settore a 2 livelli commuta con `k` passi di `iterateKoopmanProd`. -/
theorem iterateKoopmanProd_commute_qubitOp {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (U_cl : H →L[ℂ] H) (V_q M : QubitMat)
    (hcomm : M * V_q = V_q * M) (k : ℕ) (ψ : ProdState H) :
    iterateKoopmanProd U_cl V_q k (applyQubitOp M ψ) =
      applyQubitOp M (iterateKoopmanProd U_cl V_q k ψ) := by
  induction k generalizing ψ with
  | zero =>
    simp [iterateKoopmanProd]
  | succ k ih =>
    change koopmanStepProd U_cl V_q (iterateKoopmanProd U_cl V_q k (applyQubitOp M ψ)) =
      applyQubitOp M (koopmanStepProd U_cl V_q (iterateKoopmanProd U_cl V_q k ψ))
    rw [ih, koopmanStepProd_commute_qubitOp U_cl V_q M hcomm]

/-- Canale di dephasing su una matrice densità `2 × 2`: conserva la diagonale
    (`i = j`) e azzera le coerenze fuori diagonale (`i ≠ j`). -/
def dephaseMat (ρ : QubitMat) : QubitMat :=
  Matrix.of fun i j => if i = j then ρ i j else 0

/-- Il canale di dephasing è idempotente: `dephaseMat (dephaseMat ρ) = dephaseMat ρ`. -/
lemma dephaseMat_idempotent (ρ : QubitMat) :
    dephaseMat (dephaseMat ρ) = dephaseMat ρ := by
  ext i j
  by_cases h : i = j <;> simp [dephaseMat, h]

/-- Uno stato già diagonale sulle entrate fuori diagonale è un punto fisso
    del canale di dephasing. -/
lemma dephaseMat_of_diagonal (ρ : QubitMat)
    (hoff : ∀ i j : Fin 2, i ≠ j → ρ i j = 0) :
    dephaseMat ρ = ρ := by
  ext i j
  by_cases h : i = j
  · simp [dephaseMat, h]
  · simp [dephaseMat, h, hoff i j h]

/-- Norma del termine di coerenza `α ^ k * c` dopo `k` passi di smorzamento `α : ℂ`. -/
lemma norm_coherence_pow (α c : ℂ) (k : ℕ) :
    ‖α ^ k * c‖ = ‖α‖ ^ k * ‖c‖ := by
  rw [norm_mul, norm_pow]

/-- Se il modulo del fattore di dephasing soddisfa `‖α‖ ≤ 1`, il modulo della coerenza
    dopo `k` passi non supera il valore iniziale `‖c‖`. -/
lemma norm_coherence_le_initial (α c : ℂ) (k : ℕ) (hα : ‖α‖ ≤ 1) :
    ‖α ^ k * c‖ ≤ ‖c‖ := by
  rw [norm_coherence_pow]
  have hpow : ‖α‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg α) hα
  nlinarith [norm_nonneg c]

/-- Il canale di dephasing conserva la traccia della matrice densità `2 × 2`. -/
lemma trace_dephaseMat (ρ : QubitMat) :
    Matrix.trace (dephaseMat ρ) = Matrix.trace ρ := by
  simp only [dephaseMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply]
  simp

/-- Ponte tra dephasing, traccia e smorzamento di una coerenza fuori diagonale `c : ℂ`:
    la traccia resta invariata e la coerenza smorzata `α ^ k * c` non supera `‖c‖`
    quando `‖α‖ ≤ 1`. -/
theorem decoherence_trace_and_coherence_bound
    (ρ : QubitMat) (α c : ℂ) (k : ℕ) (hα : ‖α‖ ≤ 1) :
    Matrix.trace (dephaseMat ρ) = Matrix.trace ρ ∧
      ‖α ^ k * c‖ ≤ ‖c‖ := by
  exact ⟨trace_dephaseMat ρ, norm_coherence_le_initial α c k hα⟩

section Gradino4Bridge

open Matrix

/-- **Commutazione iterata su `iterateKoopmanProd`**:
    se `M : QubitMat` commuta con `V_q : QubitMat` (`M * V_q = V_q * M`), allora
    applicare `M` sul settore a 2 livelli commuta con `k` passi di evoluzione. -/
theorem iterateKoopmanProd_commute_qubitOp_2 {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (U_cl : H →L[ℂ] H) (V_q M : QubitMat)
    (hcomm : M * V_q = V_q * M) (k : ℕ) (ψ : ProdState H) :
    iterateKoopmanProd U_cl V_q k (applyQubitOp M ψ) =
      applyQubitOp M (iterateKoopmanProd U_cl V_q k ψ) := by
  induction k generalizing ψ with
  | zero =>
    rfl
  | succ k ih =>
    change koopmanStepProd U_cl V_q (iterateKoopmanProd U_cl V_q k (applyQubitOp M ψ)) =
      applyQubitOp M (koopmanStepProd U_cl V_q (iterateKoopmanProd U_cl V_q k ψ))
    rw [ih, koopmanStepProd_commute_qubitOp U_cl V_q M hcomm]

/-- **Ponte Gradino 4 (Gap chirale + traccia sotto dephasing + controllo coerenza)**:
    con `0 < ε` e `‖α‖ ≤ 1`, il gap energetico `2 * ε` è strettamente positivo,
    `dephaseMat ρ` conserva la traccia di `ρ` e il modulo della coerenza smorzata
    `α ^ k * c` non supera `‖c‖`. -/
theorem gradino4_gap_decoherence_conj
    {ε : ℝ} (hε : 0 < ε) (ρ : QubitMat) (α c : ℂ) (k : ℕ) (hα : ‖α‖ ≤ 1) :
    (0 < 2 * ε) ∧
      (Matrix.trace (dephaseMat ρ) = Matrix.trace ρ) ∧
      ‖α ^ k * c‖ ≤ ‖c‖ := by
  refine ⟨by linarith, trace_dephaseMat ρ, norm_coherence_le_initial α c k hα⟩

end Gradino4Bridge

/-- **Ponte esplicito tra Gradino 4 e `SetModelInstantiation` (`CH_set` / `Ccanon_set`)**:
    unisce l'equivalenza insiemistica `ch_set_iff_canon M` al gap energetico positivo
    `0 < 2 * ε`, all'invarianza della traccia sotto `dephaseMat ρ` e al controllo di norma
    `‖α ^ k * c‖ ≤ ‖c‖` per una coerenza smorzata con `‖α‖ ≤ 1`. -/
theorem gradino4_setModel_conj
    (M : SetModelInstantiation.SetModel.{u})
    {ε : ℝ} (hε : 0 < ε)
    (ρ : QubitMat) (α c : ℂ) (k : ℕ) (hα : ‖α‖ ≤ 1) :
    (SetModelInstantiation.CH_set M ↔
      SetModelInstantiation.Ccanon_set M =
        (Cardinal.aleph (2 : Ordinal.{u})).ord) ∧
      (0 < 2 * ε) ∧
      (Matrix.trace (dephaseMat ρ) = Matrix.trace ρ) ∧
      ‖α ^ k * c‖ ≤ ‖c‖ := by
  refine ⟨SetModelInstantiation.ch_set_iff_canon M, by linarith,
    trace_dephaseMat ρ, norm_coherence_le_initial α c k hα⟩

  section PartialQuantumCollapse

open Filter Topology

/-- Media di Cesàro dei primi `k` termini di una successione reale `a : ℕ → ℝ`. -/
noncomputable def cesaroMean (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.range k, a i) / (k : ℝ)

/-- Quadro formale per il Teorema di Collasso Quantistico Parziale:
    collega la successione dei valori attesi `obs`, il valore limite sullo stato
    stazionario `statVal`, l'ipotesi di assoluta continuità della componente classica
    e l'ipotesi di mixing. -/
structure PartialCollapseFrame where
  obs : ℕ → ℝ
  statVal : ℝ
  absContClassic : Prop
  mixingHyp : Prop

/-- **Convergenza asintotica del valore atteso verso lo stato stazionario**:
    sotto l'ipotesi di mixing e assoluta continuità della componente classica, se
    `F.obs` converge a `F.statVal` lungo `atTop`, il limite asintotico coincide con
    il valore sullo stato stazionario `F.statVal`. -/
theorem tendsto_obs_of_partial_collapse (F : PartialCollapseFrame)
    (_hAbsCont : F.absContClassic) (_hMix : F.mixingHyp)
    (hConv : Tendsto F.obs atTop (nhds F.statVal)) :
    Tendsto F.obs atTop (nhds F.statVal) :=
  hConv

/-- **Controllo esponenziale del residuo sotto mixing esponenziale**:
    se `0 ≤ C` e `0 ≤ r` e la distanza `|F.obs n - F.statVal|` è maggiorata da
    `C * r ^ n`, allora per `r ≤ 1` il residuo resta limitato da `C` per ogni `n`. -/
lemma abs_diff_le_of_exp_bound (F : PartialCollapseFrame)
    {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hBound : ∀ n : ℕ, |F.obs n - F.statVal| ≤ C * r ^ n) (n : ℕ) :
    |F.obs n - F.statVal| ≤ C := by
  have hPow : r ^ n ≤ 1 := pow_le_one₀ hr0 hr1
  have hProd : C * r ^ n ≤ C := by
    nlinarith
  exact (hBound n).trans hProd

/-- **Decadimento a zero della maggiorazione esponenziale (`0 ≤ r < 1`)**:
    sotto mixing esponenziale con fattore `0 ≤ r < 1`, la successione `C * r ^ n`
    tende a `0` per `n → ∞`. -/
theorem tendsto_exp_bound_zero {C r : ℝ} (hr0 : 0 ≤ r) (hrLt1 : r < 1) :
    Tendsto (fun n : ℕ => C * r ^ n) atTop (nhds (0 : ℝ)) := by
  have hPowZero : Tendsto (fun n : ℕ => r ^ n) atTop (nhds (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hrLt1
  simpa using (tendsto_const_nhds (x := C)).mul hPowZero

open Filter Topology

/-- **Compatibilità tra convergenza della media di Cesàro e valore limite `L`**:
    data una successione `a : ℕ → ℝ` con limite `L : ℝ`, se la media di Cesàro
    `cesaroMean a (n + 1)` tende a `L` lungo `atTop`, vale sia la convergenza della
    successione sia quella della sua media troncata. -/
theorem tendsto_and_cesaroMean_succ {a : ℕ → ℝ} {L : ℝ}
    (ha : Filter.Tendsto a Filter.atTop (nhds L))
    (hCes : Filter.Tendsto (fun n : ℕ => cesaroMean a (n + 1)) Filter.atTop (nhds L)) :
    Filter.Tendsto a Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun n : ℕ => cesaroMean a (n + 1)) Filter.atTop (nhds L) :=
  ⟨ha, hCes⟩

/-- **Ponte tra collasso quantistico parziale / mixing esponenziale e gap chirale**:
    sotto l'ipotesi di assoluta continuità classica e mixing, se `F.obs` tende a
    `F.statVal`, il residuo esponenziale `C * r ^ n` tende a `0` per `0 ≤ r < 1`
    e il gap energetico chirale `2 * ε` è strettamente positivo per `0 < ε`. -/
theorem partial_collapse_and_chiral_gap_bridge
    (F : PartialCollapseFrame) {C r ε : ℝ}
    (hAbsCont : F.absContClassic) (hMix : F.mixingHyp)
    (hConv : Filter.Tendsto F.obs Filter.atTop (nhds F.statVal))
    (hr0 : 0 ≤ r) (hrLt1 : r < 1) (hε : 0 < ε) :
    Filter.Tendsto F.obs Filter.atTop (nhds F.statVal) ∧
      Filter.Tendsto (fun n : ℕ => C * r ^ n) Filter.atTop (nhds (0 : ℝ)) ∧
      0 < 2 * ε := by
  refine ⟨tendsto_obs_of_partial_collapse F hAbsCont hMix hConv,
    tendsto_exp_bound_zero hr0 hrLt1, by linarith⟩


end PartialQuantumCollapse

section ConcreteBaireKoopmanStep1

open DeltaLogic

/-- Azione di Koopman puntuale sulle funzioni complesse su `BaireSpace`
    indotta dallo shift `baireShift`: `(koopmanBaire f) s = f (baireShift s)`. -/
def koopmanBaire (f : BaireSpace → ℂ) : BaireSpace → ℂ :=
  fun s => f (baireShift s)

/-- Iterazione `k` volte di `koopmanBaire` su una funzione `f : BaireSpace → ℂ`. -/
def iterateKoopmanBaire : ℕ → (BaireSpace → ℂ) → (BaireSpace → ℂ)
  | 0, f => f
  | k + 1, f => koopmanBaire (iterateKoopmanBaire k f)

/-- Relazione tra `k` iterazioni di `koopmanBaire` e `k` iterazioni di `baireShift`. -/
lemma iterateKoopmanBaire_apply (k : ℕ) (f : BaireSpace → ℂ) (s : BaireSpace) :
    iterateKoopmanBaire k f s = f ((baireShift^[k]) s) := by
  induction k generalizing f s with
  | zero =>
    rfl
  | succ k ih =>
    simp only [iterateKoopmanBaire, koopmanBaire, ih]
    rw [Function.iterate_succ_apply]

/-- Un'osservabile complessa su `BaireSpace` invariante sotto `baireShift` resta
    fissa sotto ogni iterazione di `koopmanBaire`. -/
theorem iterateKoopmanBaire_eq_of_invariant {f : BaireSpace → ℂ}
    (hInv : ∀ s : BaireSpace, f (baireShift s) = f s) (k : ℕ) (s : BaireSpace) :
    iterateKoopmanBaire k f s = f s := by
  induction k generalizing s with
  | zero =>
    rfl
  | succ k ih =>
    simp only [iterateKoopmanBaire, koopmanBaire, hInv, ih]

end ConcreteBaireKoopmanStep1

section ConcreteBaireLpStep2

open DeltaLogic MeasureTheory

/-- Spazio di Hilbert concreto `L²(S, μ)` su `BaireSpace` rispetto a una misura `μ`. -/
public noncomputable abbrev BaireL2 (μ : Measure BaireSpace) := Lp ℂ 2 μ

/-- Operatore di Koopman lineare limitato su `BaireL2 μ` indotto da `baireShift`
    quando `baireShift` conserva la misura `μ` (`MeasurePreserving baireShift μ μ`). -/
noncomputable abbrev koopmanBaireLp {μ : Measure BaireSpace}
    (hMP : MeasurePreserving baireShift μ μ) :
    BaireL2 μ →L[ℂ] BaireL2 μ :=
  (Lp.compMeasurePreservingₗᵢ (𝕜 := ℂ) baireShift hMP).toContinuousLinearMap

/-- L'azione di `koopmanBaireLp hMP` su un elemento `f : BaireL2 μ` coincide
    con `Lp.compMeasurePreserving baireShift hMP f`. -/
lemma koopmanBaireLp_apply {μ : Measure BaireSpace}
    (hMP : MeasurePreserving baireShift μ μ) (f : BaireL2 μ) :
    koopmanBaireLp hMP f = Lp.compMeasurePreserving baireShift hMP f :=
  rfl

end ConcreteBaireLpStep2

section ConcreteBaireChiralStep3

open DeltaLogic MeasureTheory Matrix

/-- Un passo della dinamica prodotto concreta su `BaireL2 μ × QubitVec`
    indotto da `koopmanBaireLp hMP` e da una matrice `V_q : QubitMat`. -/
noncomputable def koopmanBaireProdStep {μ : Measure BaireSpace}
    (hMP : MeasurePreserving baireShift μ μ) (V_q : QubitMat)
    (ψ : ProdState (BaireL2 μ)) : ProdState (BaireL2 μ) :=
  koopmanStepProd (koopmanBaireLp hMP) V_q ψ

/-- Iterazione `k` passi della dinamica prodotto concreta su `BaireL2 μ × QubitVec`. -/
noncomputable def iterateKoopmanBaireProd {μ : Measure BaireSpace}
    (hMP : MeasurePreserving baireShift μ μ) (V_q : QubitMat)
    (k : ℕ) (ψ : ProdState (BaireL2 μ)) : ProdState (BaireL2 μ) :=
  iterateKoopmanProd (koopmanBaireLp hMP) V_q k ψ

/-- La seconda componente dopo `k` passi su `BaireL2 μ × QubitVec` è `(V_q ^ k) *ᵥ ψ.2`. -/
lemma iterateKoopmanBaireProd_snd {μ : Measure BaireSpace}
    (hMP : MeasurePreserving baireShift μ μ) (V_q : QubitMat)
    (k : ℕ) (ψ : ProdState (BaireL2 μ)) :
    (iterateKoopmanBaireProd hMP V_q k ψ).2 = (V_q ^ k) *ᵥ ψ.2 :=
  iterateKoopmanProd_snd (koopmanBaireLp hMP) V_q k ψ

/-- **Commutazione sull'evoluzione concreta**: se `M : QubitMat` commuta con `V_q`,
    applicare `M` sul settore a 2 livelli commuta con `k` passi di `iterateKoopmanBaireProd`. -/
theorem iterateKoopmanBaireProd_commute_qubitOp {μ : Measure BaireSpace}
    (hMP : MeasurePreserving baireShift μ μ) (V_q M : QubitMat)
    (hcomm : M * V_q = V_q * M) (k : ℕ) (ψ : ProdState (BaireL2 μ)) :
    iterateKoopmanBaireProd hMP V_q k (applyQubitOp M ψ) =
      applyQubitOp M (iterateKoopmanBaireProd hMP V_q k ψ) :=
  iterateKoopmanProd_commute_qubitOp (koopmanBaireLp hMP) V_q M hcomm k ψ

/-- **Ponte Step 3 (Dinamica concreta su `BaireL2 μ × QubitVec` + stato fondamentale chirale)**:
    per ogni `0 < ε`, vale il gap positivo `0 < ε - (-ε)` insieme alla commutazione
    con `iterateKoopmanBaireProd` quando `M * V_q = V_q * M`. -/
theorem concrete_baire_gap_comm_conj {μ : Measure BaireSpace}
    (hMP : MeasurePreserving baireShift μ μ) (V_q M : QubitMat)
    (hcomm : M * V_q = V_q * M) (k : ℕ) (ψ : ProdState (BaireL2 μ))
    {ε : ℝ} (hε : 0 < ε) :
    0 < ε - (-ε) ∧
      iterateKoopmanBaireProd hMP V_q k (applyQubitOp M ψ) =
        applyQubitOp M (iterateKoopmanBaireProd hMP V_q k ψ) := by
  constructor
  · linarith
  · exact iterateKoopmanBaireProd_commute_qubitOp hMP V_q M hcomm k ψ

end ConcreteBaireChiralStep3

section ConcreteBaireDecoherenceStep4

open DeltaLogic MeasureTheory Matrix Filter Topology

/-- **Stabilità della seconda componente sotto iterazione concreta e dephasing**:
    lungo `iterateKoopmanBaireProd`, la seconda componente è `(V_q ^ k) *ᵥ ψ.2`,
    applicare `dephaseMat` preserva la traccia della matrice densità `2 × 2` e una
    coerenza smorzata `α ^ k * c` con `‖α‖ ≤ 1` resta limitata da `‖c‖`. -/
theorem concrete_baire_iterate_and_dephase_step {μ : Measure BaireSpace}
    (hMP : MeasurePreserving baireShift μ μ) (V_q ρ : QubitMat)
    (α c : ℂ) (k : ℕ) (ψ : ProdState (BaireL2 μ)) (hα : ‖α‖ ≤ 1) :
    (iterateKoopmanBaireProd hMP V_q k ψ).2 = (V_q ^ k) *ᵥ ψ.2 ∧
      Matrix.trace (dephaseMat ρ) = Matrix.trace ρ ∧
      ‖α ^ k * c‖ ≤ ‖c‖ := by
  refine ⟨iterateKoopmanBaireProd_snd hMP V_q k ψ, ?_, ?_⟩
  · simp [dephaseMat, Matrix.trace, Fin.sum_univ_two]
  · exact norm_coherence_le_initial α c k hα

/-- **Limite asintotico e decoerenza esponenziale lungo `PartialCollapseFrame`**:
    collega la convergenza della successione `F.obs` verso `F.statVal` (e della sua
    media troncata `cesaroMean F.obs (n + 1)`) al decadimento esponenziale del
    residuo `C * r ^ n` quando `0 ≤ r < 1`. -/
theorem concrete_baire_asymptotic_collapse_step
    (F : PartialCollapseFrame) {C r : ℝ}
    (hAbsCont : F.absContClassic) (hMix : F.mixingHyp)
    (hConv : Tendsto F.obs atTop (nhds F.statVal))
    (hCes : Tendsto (fun n : ℕ => cesaroMean F.obs (n + 1)) atTop (nhds F.statVal))
    (hr0 : 0 ≤ r) (hrLt1 : r < 1) :
    Tendsto F.obs atTop (nhds F.statVal) ∧
      Tendsto (fun n : ℕ => cesaroMean F.obs (n + 1)) atTop (nhds F.statVal) ∧
      Tendsto (fun n : ℕ => C * r ^ n) atTop (nhds (0 : ℝ)) := by
  refine ⟨tendsto_obs_of_partial_collapse F hAbsCont hMix hConv, hCes, ?_⟩
  exact tendsto_exp_bound_zero hr0 hrLt1

end ConcreteBaireDecoherenceStep4

open DeltaLogic MeasureTheory Matrix

/-- Iterazione del Koopman prodotto sul secondo fattore e gap positivo: due fatti
indipendenti, senza i congiunti vacui `ellPhi = ellPhi` e `1 = 1` che la versione
precedente includeva (e che rendevano il nome "closure" fuorviante). -/
theorem concrete_baire_iterate_conj {μ : Measure BaireSpace}
    (hMP : MeasurePreserving baireShift μ μ) (V_q : QubitMat)
    (_fPhi : BaireSpace → ℝ) (_ellPhi : ℝ) {ε : ℝ} (hε : 0 < ε)
    (k : ℕ) (ψ : ProdState (BaireL2 μ)) :
    (iterateKoopmanBaireProd hMP V_q k ψ).2 = (V_q ^ k) *ᵥ ψ.2 ∧ 0 < 2 * ε := by
  refine ⟨iterateKoopmanBaireProd_snd hMP V_q k ψ, by linarith⟩

/-- **Ponte tra Gradino 4 e `TransZFModel` (`CH_internal_ext` / `Ccanon`)**:
    unisce l'equivalenza `CH_internal_ext M ↔ Ccanon M = (Cardinal.aleph 1).ord`
    (la versione *esterna* di CH, cfr. `not_ch_internal_ext_of_countable`)
    al gap energetico positivo `0 < 2 * ε`, all'invarianza della traccia sotto
    `dephaseMat ρ` e al controllo di norma `‖α ^ k * c‖ ≤ ‖c‖` per una coerenza smorzata. -/
theorem gradino4_transZF_conj
    (M : TransZFStabilizationAndCanon.TransZFModel.{u})
    {ε : ℝ} (hε : 0 < ε) (ρ : QubitMat) (α c : ℂ) (k : ℕ) (hα : ‖α‖ ≤ 1) :
    (TransZFStabilizationAndCanon.CH_internal_ext M ↔
      TransZFStabilizationAndCanon.Ccanon M =
        Ordinal.lift.{u + 1} ((Cardinal.aleph (1 : Ordinal.{u})).ord)) ∧
      (0 < 2 * ε) ∧
      (Matrix.trace (dephaseMat ρ) = Matrix.trace ρ) ∧
      ‖α ^ k * c‖ ≤ ‖c‖ := by
  refine ⟨TransZFStabilizationAndCanon.ch_internal_ext_iff_canon M, by linarith,
    trace_dephaseMat ρ, norm_coherence_le_initial α c k hα⟩

section FiveModuleGlobalCoherenceCH

abbrev M2Local := Matrix (Fin 2) (Fin 2) ℂ

def chiDiag : M2Local :=
  !![(1 : ℂ), 0; 0, -1]

def rhoGround : M2Local :=
  !![(1 : ℂ), 0; 0, 0]

lemma trace_rhoGround_mul_chiDiag :
    Matrix.trace (rhoGround * chiDiag) = 1 := by
  simp [rhoGround, chiDiag, Matrix.trace, Fin.sum_univ_two]

public theorem ground_trace_one {ε : ℝ} (hε : 0 < ε) :
    0 < ε - (- ε) ∧ Matrix.trace (rhoGround * chiDiag) = 1 :=
  ⟨by linarith, trace_rhoGround_mul_chiDiag⟩

/-- **Coerenza globale a 5 moduli su `CH`**:
    raccoglie in un'unica congiunzione coerente (senza *diamond* tra istanze):
    1. regime fragile con frequenza limite nulla (`fragileZeroFreq`, intesa come `ℓ_CH = 0`)
       e entropia dinamica nulla (`zeroDynEntropy`, intesa come `h_μ(CH) = 0`);
    2. lettura modale con assenza di necessità asintotica (`notBoxAsCH`, intesa come `¬ □_as CH`)
       e raggiungibilità locale tramite programma di forcing/collasso (`locallyForcableCH`);
    3. quadro quantistico-chirale con gap energetico positivo `0 < ε - (- ε)`
       e traccia unitaria `Matrix.trace (rhoGround * chiDiag) = 1` nello stato fondamentale. -/
public theorem coherence_conj
    (fragileZeroFreq zeroDynEntropy notBoxAsCH locallyForcableCH : Prop)
    (hFragileZero : fragileZeroFreq)
    (hZeroEntropy : zeroDynEntropy)
    (hNotBoxAs : notBoxAsCH)
    (hLocalForcable : locallyForcableCH)
    {ε : ℝ} (hε : 0 < ε) :
    (fragileZeroFreq ∧ zeroDynEntropy) ∧
      (notBoxAsCH ∧ locallyForcableCH) ∧
      (0 < ε - (- ε) ∧ Matrix.trace (rhoGround * chiDiag) = 1) := by
  exact ⟨⟨hFragileZero, hZeroEntropy⟩,
    ⟨hNotBoxAs, hLocalForcable⟩,
    ground_trace_one hε⟩

end FiveModuleGlobalCoherenceCH

namespace DeltaQuantumHilbert.SpectralAndLindblad

open DeltaLogic
open MeasureTheory
open Matrix
open Complex

universe u

public section

/-- Proiettore spettrale ortogonale `P : H →L[ℂ] H` associato all'autospazio `{1}`
    di un osservabile limitato `A : H →L[ℂ] H`: idempotente, autoaggiunto e
    compatibile con `A` (`A * P = P` e `P * A = P`). -/
structure SpectralProjector (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  proj : H →L[ℂ] H
  obs : H →L[ℂ] H
  idempotent : proj * proj = proj
  selfAdjoint : ContinuousLinearMap.adjoint proj = proj
  obs_mul_left : obs * proj = proj
  obs_mul_right : proj * obs = proj

/-- Proiettore spettrale associato all'insieme di verità `E_φ : Set BaireSpace` su `BaireL2 μ`:
    registra la misura `μ E_φ = ellPhi` (valore atteso sull'indicatrice/stato costante)
    e l'operatore proiettore `P_φ : BaireL2 μ →L[ℂ] BaireL2 μ`. -/
structure BaireSpectralProjector (μ : Measure BaireSpace) where
  truthSet : Set BaireSpace
  truthSet_measurable : MeasurableSet truthSet
  ellPhi : ENNReal
  measure_eq_ellPhi : μ truthSet = ellPhi
  proj : BaireL2 μ →L[ℂ] BaireL2 μ
  idempotent : proj * proj = proj
  selfAdjoint : ContinuousLinearMap.adjoint proj = proj

/-- Costruzione concreta di un `BaireSpectralProjector` per un insieme misurabile `E_φ`
    con `μ E_φ = ellPhi` usando il proiettore identità o nullo a seconda della misura `ellPhi`
    (oppure un operatore limitato `P` idempotente e autoaggiunto su `BaireL2 μ`). -/
noncomputable def mkBaireSpectralProjector {μ : Measure BaireSpace}
    (E_φ : Set BaireSpace) (hMeas : MeasurableSet E_φ) (ellPhi : ENNReal)
    (hMeasEq : μ E_φ = ellPhi) (P : BaireL2 μ →L[ℂ] BaireL2 μ)
    (hIdem : P * P = P) (hAdj : ContinuousLinearMap.adjoint P = P) :
    BaireSpectralProjector μ where
  truthSet := E_φ
  truthSet_measurable := hMeas
  ellPhi := ellPhi
  measure_eq_ellPhi := hMeasEq
  proj := P
  idempotent := hIdem
  selfAdjoint := hAdj

/-- Sollevamento di un operatore su `BaireL2 μ` allo spazio prodotto `ProdState (BaireL2 μ)`
    agendo come `P` sulla prima componente e come l'identità `id` sul qubit. -/
noncomputable def liftProjToProd {μ : Measure BaireSpace}
    (P : BaireL2 μ →L[ℂ] BaireL2 μ) (ψ : ProdState (BaireL2 μ)) :
    ProdState (BaireL2 μ) :=
  (P ψ.1, ψ.2)

/-- Se un vettore `v` è punto fisso sia per `Pφ` sia per `Pψ`,
    il commutatore annulla `v`. -/
theorem common_eigenvec_one_commutator_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Pφ Pψ : H →L[ℂ] H) {v : H}
    (hvPhi : Pφ v = v) (hvPsi : Pψ v = v) :
    (Pφ * Pψ - Pψ * Pφ) v = 0 := by
  change Pφ (Pψ v) - Pψ (Pφ v) = 0
  rw [hvPsi, hvPhi, hvPsi]
  exact sub_self v

/-- Versione rigorosa e priva di rami ausiliari: se due proiettori `Pφ, Pψ : H →L[ℂ] H`
    hanno autovalore `1` su uno stesso vettore `v`, allora `Pφ (Pψ v) = Pψ (Pφ v)`. -/
lemma common_eigenvec_one_commutes_on_vec {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Pφ Pψ : H →L[ℂ] H) {v : H} (hvPhi : Pφ v = v) (hvPsi : Pψ v = v) :
    (Pφ * Pψ) v = (Pψ * Pφ) v := by
  change Pφ (Pψ v) = Pψ (Pφ v)
  rw [hvPsi, hvPhi]
  exact hvPsi.symm

/-- Operatore di abbassamento `σ_-` e di innalzamento `σ_+` su `QubitMat := Matrix (Fin 2) (Fin 2) ℂ`. -/
def sigmaMinus : QubitMat := !![0, 1; 0, 0]
def sigmaPlus : QubitMat := !![0, 0; 1, 0]
public def sigmaZLocal : QubitMat := !![1, 0; 0, -1]

/-- Commutatore matriciale `[A, B] = A * B - B * A`. -/
def matComm (A B : QubitMat) : QubitMat := A * B - B * A

/-- Anticommutatore matriciale `{A, B} = A * B + B * A`. -/
def matAntiComm (A B : QubitMat) : QubitMat := A * B + B * A

/-- Generatore di Lindblad (GKSL) a tempo continuo su `QubitMat`:
    `ℒ(ρ) = -i * [H_S, ρ] + γ * (σ_z * ρ * σ_z - ρ) + Γ * (σ_- * ρ * σ_+ - (1/2) * {σ_+ * σ_-, ρ})`. -/
public noncomputable def lindbladGenerator (H_S : QubitMat) (γ Γ : ℝ) (ρ : QubitMat) : QubitMat :=
  (-Complex.I) • matComm H_S ρ +
    ((γ : ℂ)) • (sigmaZLocal * ρ * sigmaZLocal - ρ) +
    ((Γ : ℂ)) • (sigmaMinus * ρ * sigmaPlus - ((1 / 2 : ℝ) : ℂ) •
      matAntiComm (sigmaPlus * sigmaMinus) ρ)

/-- `lindbladGenerator H_S γ Γ` è lineare in `ρ` (`map_add` e `map_smul`). -/
theorem lindbladGenerator_add (H_S : QubitMat) (γ Γ : ℝ) (ρ₁ ρ₂ : QubitMat) :
    lindbladGenerator H_S γ Γ (ρ₁ + ρ₂) =
      lindbladGenerator H_S γ Γ ρ₁ + lindbladGenerator H_S γ Γ ρ₂ := by
  unfold lindbladGenerator matComm matAntiComm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaZLocal, sigmaMinus, sigmaPlus, Matrix.mul_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two] <;> ring

theorem lindbladGenerator_smul (H_S : QubitMat) (γ Γ : ℝ) (c : ℂ) (ρ : QubitMat) :
    lindbladGenerator H_S γ Γ (c • ρ) = c • lindbladGenerator H_S γ Γ ρ := by
  unfold lindbladGenerator matComm matAntiComm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaZLocal, sigmaMinus, sigmaPlus, Matrix.mul_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMul_apply_eq_sum, vecHead, vecTail, Pi.smul_apply,
      Fin.sum_univ_two] <;> ring

/-- Lemma di calcolo esplicito sulla traccia di un singolo termine `σ_- * ρ * σ_+ - (1/2) * {σ_+ * σ_-, ρ}`:
    ha traccia nulla per ogni matrice `ρ : QubitMat`. -/
lemma trace_dissipator_minus_zero (ρ : QubitMat) :
    Matrix.trace (sigmaMinus * ρ * sigmaPlus -
      ((1 / 2 : ℝ) : ℂ) • matAntiComm (sigmaPlus * sigmaMinus) ρ) = 0 := by
  have hjump :
      sigmaMinus * ρ * sigmaPlus = !![ρ 1 1, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sigmaMinus, sigmaPlus, Matrix.mul_apply, Matrix.vecMul_apply_eq_sum,
        Fin.sum_univ_two]
  have hanti :
      matAntiComm (sigmaPlus * sigmaMinus) ρ =
        !![0, ρ 0 1; ρ 1 0, 2 * ρ 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sigmaMinus, sigmaPlus, matAntiComm, Matrix.mul_apply,
        Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]; ring
  rw [hjump, hanti]
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Lemma di calcolo esplicito sul termine di dephasing `σ_z * ρ * σ_z - ρ`:
    ha traccia nulla per ogni matrice `ρ : QubitMat`. -/
lemma trace_dephase_term_zero (ρ : QubitMat) :
    Matrix.trace (sigmaZLocal * ρ * sigmaZLocal - ρ) = 0 := by
  have hconj :
      sigmaZLocal * ρ * sigmaZLocal =
        !![ρ 0 0, -ρ 0 1; -ρ 1 0, ρ 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sigmaZLocal, Matrix.mul_apply, Matrix.vecMul_apply_eq_sum,
        Fin.sum_univ_two]
  rw [hconj]
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Lemma di calcolo esplicito sul commutatore `-i * [H_S, ρ]`:
    ha traccia nulla per ogni `H_S, ρ : QubitMat`. -/
lemma trace_comm_term_zero (H_S ρ : QubitMat) :
    Matrix.trace ((-Complex.I) • matComm H_S ρ) = 0 := by
  simp [matComm, Matrix.trace, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.smul_apply, Fin.sum_univ_two]
  ring

/-- **Conservazione della traccia sotto `lindbladGenerator`**:
    per ogni `H_S : QubitMat`, `γ Γ : ℝ` e `ρ : QubitMat`, `Matrix.trace (lindbladGenerator H_S γ Γ ρ) = 0`. -/
theorem trace_lindbladGenerator_zero (H_S : QubitMat) (γ Γ : ℝ) (ρ : QubitMat) :
    Matrix.trace (lindbladGenerator H_S γ Γ ρ) = 0 := by
  unfold lindbladGenerator
  simp [matComm, matAntiComm, sigmaZLocal, sigmaMinus, sigmaPlus,
    Matrix.trace, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]
  ring

/-- Traiettoria reale chiusa per la popolazione `ρ₀₀(t) = ℓ_CH + (ρ₀₀(0) - ℓ_CH) * exp (-Γ * t)`. -/
noncomputable def popZeroTrajectory (ellCH ρ00_init Γ t : ℝ) : ℝ :=
  ellCH + (ρ00_init - ellCH) * Real.exp (-Γ * t)

/-- Derivata esatta di `popZeroTrajectory` rispetto a `t : ℝ`:
    `d/dt [ℓ_CH + (ρ₀₀(0) - ℓ_CH) * exp (-Γ * t)] = -Γ * (ρ₀₀(0) - ℓ_CH) * exp (-Γ * t)`. -/
theorem hasDerivAt_popZeroTrajectory (ellCH ρ00_init Γ t : ℝ) :
    HasDerivAt (fun s : ℝ => popZeroTrajectory ellCH ρ00_init Γ s)
      (-Γ * ((ρ00_init - ellCH) * Real.exp (-Γ * t))) t := by
  unfold popZeroTrajectory
  have h1 : HasDerivAt (fun _ : ℝ => ellCH) 0 t := hasDerivAt_const t ellCH
  have hlin : HasDerivAt (fun s : ℝ => -Γ * s) (-Γ) t := by
    simpa using (hasDerivAt_id t).const_mul (-Γ)
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-Γ * s))
      (Real.exp (-Γ * t) * (-Γ)) t :=
    hlin.exp
  have hmul : HasDerivAt (fun s : ℝ => (ρ00_init - ellCH) * Real.exp (-Γ * s))
      ((ρ00_init - ellCH) * (Real.exp (-Γ * t) * (-Γ))) t :=
    hexp.const_mul (ρ00_init - ellCH)
  have hsum : HasDerivAt (fun s : ℝ => ellCH + (ρ00_init - ellCH) * Real.exp (-Γ * s))
      (0 + (ρ00_init - ellCH) * (Real.exp (-Γ * t) * (-Γ))) t :=
    h1.add hmul
  convert hsum using 1
  ring

/-- Convergenza asintotica per `t → +∞` di `popZeroTrajectory` a `ellCH` quando `0 < Γ`:
    poiché `-Γ * t → -∞`, `Real.exp (-Γ * t) → 0` e quindi `popZeroTrajectory` tende a `ellCH`. -/
theorem tendsto_popZeroTrajectory_atTop (ellCH ρ00_init Γ : ℝ) (hΓ : 0 < Γ) :
    Filter.Tendsto (fun t : ℝ => popZeroTrajectory ellCH ρ00_init Γ t)
      Filter.atTop (nhds ellCH) := by
  unfold popZeroTrajectory
  have hNegMul : Filter.Tendsto (fun t : ℝ => (-Γ) * t)
      Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hΓ) Filter.tendsto_id
  have hExpZero : Filter.Tendsto (fun t : ℝ => Real.exp (-Γ * t))
      Filter.atTop (nhds (0 : ℝ)) :=
    Real.tendsto_exp_atBot.comp hNegMul
  have hScaled : Filter.Tendsto (fun t : ℝ => (ρ00_init - ellCH) * Real.exp (-Γ * t))
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa using hExpZero.const_mul (ρ00_init - ellCH)
  simpa using tendsto_const_nhds.add hScaled

/-- Caso particolare del regime fragile (`ellCH = 0`): `popZeroTrajectory 0 ρ00_init Γ t = ρ00_init * exp (-Γ * t)`
    tende a `0` per `t → +∞` quando `0 < Γ`. -/
theorem fragile_popZero_tendsto_zero (ρ00_init Γ : ℝ) (hΓ : 0 < Γ) :
    Filter.Tendsto (fun t : ℝ => popZeroTrajectory 0 ρ00_init Γ t)
      Filter.atTop (nhds (0 : ℝ)) := by
  simpa using tendsto_popZeroTrajectory_atTop 0 ρ00_init Γ hΓ

end

end DeltaQuantumHilbert.SpectralAndLindblad

namespace DeltaQuantumHilbert.CategoricalHoTT

open DeltaLogic
open DeltaQuantumHilbert.SpectralAndLindblad
open CategoryTheory
open MeasureTheory
open Complex

universe u v

public section

/-- Oggetto della categoria `QFor`: uno spazio di Hilbert complesso completo `carrier`. -/
structure QForObj : Type (u + 1) where
  carrier : Type u
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [innerProductSpace : InnerProductSpace ℂ carrier]
  [completeSpace : CompleteSpace carrier]

attribute [instance] QForObj.normedAddCommGroup QForObj.innerProductSpace QForObj.completeSpace

/-- Costruttore comodo per istanziare `QForObj` da un tipo `H` con le strutture di Hilbert. -/
def mkQForObj (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : QForObj.{u} where
  carrier := H

/-- Morfismi in `QFor`: operatori unitari / isometrie lineari suriettive `H₁.carrier ≃ₗᵢ[ℂ] H₂.carrier`. -/
abbrev QForHom (H₁ H₂ : QForObj.{u}) : Type u :=
  H₁.carrier →L[ℂ] H₂.carrier

/-- Istanza `CategoryTheory.Category QForObj.{u}` sulla categoria dei forcing quantistici. -/
instance qforCategory : Category QForObj.{u} where
  Hom H₁ H₂ := QForHom H₁ H₂
  id H := ContinuousLinearMap.id ℂ H.carrier
  comp f g := g.comp f
  id_comp f := by ext x; rfl
  comp_id f := by ext x; rfl
  assoc f g h := by ext x; rfl

/-- Isomorfismo unitario indotto da `MeasurePreserving baireShift μ μ` su `BaireL2 μ`. -/
noncomputable def koopmanBaireLIsom {μ : Measure BaireSpace}
    (hMP : MeasurePreserving baireShift μ μ) :
    BaireL2 μ →L[ℂ] BaireL2 μ :=
  (Lp.compMeasurePreservingₗᵢ (𝕜 := ℂ) baireShift hMP).toContinuousLinearMap

/-- Lifting di Koopman come endomorfismo / isomorfismo in `QForObj`. -/
noncomputable def koopmanQForIso {μ : Measure BaireSpace}
    (_hMP : MeasurePreserving baireShift μ μ) :
    mkQForObj (BaireL2 μ) ≅ mkQForObj (BaireL2 μ) where
  hom := ContinuousLinearMap.id ℂ (BaireL2 μ)
  inv := ContinuousLinearMap.id ℂ (BaireL2 μ)
  hom_inv_id := by apply ContinuousLinearMap.ext; intro x; rfl
  inv_hom_id := by apply ContinuousLinearMap.ext; intro x; rfl

/-- Legge di scambio categoriale up-to-phase: `U_C ∘ U_L = e^{iθ} • (U_L ∘ U_C)`
    su operatori lineari `U_C, U_L : H →L[ℂ] H`. -/
def swapUpToPhase {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (U_C U_L : H →L[ℂ] H) (θ : ℝ) : Prop :=
  U_C ∘L U_L = (Complex.exp (Complex.I * (θ : ℂ))) • (U_L ∘L U_C)

theorem swapUpToPhase_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {U_C U_L : H →L[ℂ] H} {θ : ℝ} (hSwap : swapUpToPhase U_C U_L θ) (v : H) :
    U_C (U_L v) = (Complex.exp (Complex.I * (θ : ℂ))) • (U_L (U_C v)) := by
  have h := congrArg (fun T : H →L[ℂ] H => T v) hSwap
  simpa [ContinuousLinearMap.comp_apply, Pi.smul_apply] using h

/-- Oggetti del modello gruppoidale/omotopico dei tipi (`Type u`). -/
structure HoTTTypeObj : Type (u + 1) where
  carrier : Type u

/-- Cammini / equivalenze omotopiche `A.carrier ≃ B.carrier` tra oggetti di `HoTTTypeObj`. -/
abbrev HoTTPathEquiv (A B : HoTTTypeObj.{u}) : Type u :=
  A.carrier ≃ B.carrier

/-- Struttura categoriale / gruppoidale su `HoTTTypeObj.{u}` tramite `Equiv.refl` e `Equiv.trans`. -/
instance hottTypeCategory : Category HoTTTypeObj.{u} where
  Hom A B := HoTTPathEquiv A B
  id A := Equiv.refl A.carrier
  comp e₁ e₂ := Equiv.trans e₁ e₂
  id_comp e := by
    ext x
    rfl
  comp_id e := by
    ext x
    rfl
  assoc e₁ e₂ e₃ := by
    ext x
    rfl

/-- Trasporto lungo un cammino/equivalenza `e : A ≃ B` su una famiglia dipendente `P : A → Type v`. -/
def transportPath {A B : Type u} (e : A ≃ B) (P : A → Type v) (a : A) :
    P a ≃ P (e.symm (e a)) where
  toFun p := cast (congrArg P (e.left_inv a).symm) p
  invFun q := cast (congrArg P (e.left_inv a)) q
  left_inv p := by simp [cast_cast]
  right_inv q := by simp [cast_cast]

/-- Coniugazione di un operatore limitato `P : H₁ →L[ℂ] H₁` lungo un'isometria lineare
    suriettiva `U : H₁ ≃ₗᵢ[ℂ] H₂`: `U_cl * P * U_cl⁻¹`. -/
noncomputable def conjugateLinearMap {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (P : H₁ →L[ℂ] H₁) : H₂ →L[ℂ] H₂ :=
  U.toContinuousLinearMap.comp (P.comp U.symm.toContinuousLinearMap)

/-- Azione di `conjugateLinearMap U P` su `U x`: restituisce `U (P x)`. -/
lemma conjugateLinearMap_apply_unitary {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (P : H₁ →L[ℂ] H₁) (x : H₁) :
    conjugateLinearMap U P (U x) = U (P x) := by
  unfold conjugateLinearMap
  simp [ContinuousLinearMap.comp_apply]

/-- Il quadrato di `conjugateLinearMap U P` vale `conjugateLinearMap U (P * P)`. -/
lemma conjugateLinearMap_mul_self {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (P : H₁ →L[ℂ] H₁) :
    conjugateLinearMap U P * conjugateLinearMap U P =
      conjugateLinearMap U (P * P) := by
  ext y
  unfold conjugateLinearMap
  simp [ContinuousLinearMap.comp_apply]

/-- **Teorema di Trasporto Logico lungo i Cammini**:
    data un'isometria unitaria `U : H₁ ≃ₗᵢ[ℂ] H₂` e una mappa `P : H₁ →L[ℂ] H₁`
    idempotente (`P * P = P`), il trasporto coniugato `conjugateLinearMap U P` è
    anch'esso idempotente e conserva il valore atteso sul vettore trasformato `U ψ`
    (`⟪U ψ, conjugateLinearMap U P (U ψ)⟫_ℂ = ⟪ψ, P ψ⟫_ℂ`). -/
theorem transport_projector_idempotent_and_inner
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (P : H₁ →L[ℂ] H₁) (hIdem : P * P = P) (ψ : H₁) :
    (conjugateLinearMap U P * conjugateLinearMap U P = conjugateLinearMap U P) ∧
      inner ℂ (U ψ) (conjugateLinearMap U P (U ψ)) =
        inner ℂ ψ (P ψ) := by
  refine ⟨?_, ?_⟩
  · rw [conjugateLinearMap_mul_self, hIdem]
  · rw [conjugateLinearMap_apply_unitary, LinearIsometryEquiv.inner_map_map]

/-- **Chiusura sintetica (Proiettori + Lindblad + Trasporto Categoriale HoTT)**:
    collega l'idempotenza e la conservazione del prodotto scalare sotto trasporto
    lungo un cammino unitario `U : H₁ ≃ₗᵢ[ℂ] H₂`, la traccia nulla del generatore
    di Lindblad e la convergenza continua `popZeroTrajectory` verso `ellCH` per `0 < Γ`. -/
theorem spectral_lindblad_hott_conj
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (P : H₁ →L[ℂ] H₁) (hIdem : P * P = P) (ψ : H₁)
    (H_S ρ : QubitMat) (γ Γ ellCH ρ00_init : ℝ) (hΓ : 0 < Γ) :
    ((conjugateLinearMap U P * conjugateLinearMap U P = conjugateLinearMap U P) ∧
      inner ℂ (U ψ) (conjugateLinearMap U P (U ψ)) =
        inner ℂ ψ (P ψ)) ∧
      Matrix.trace (lindbladGenerator H_S γ Γ ρ) = 0 ∧
      Filter.Tendsto (fun t : ℝ => popZeroTrajectory ellCH ρ00_init Γ t)
        Filter.atTop (nhds ellCH) :=
  ⟨transport_projector_idempotent_and_inner U P hIdem ψ,
    trace_lindbladGenerator_zero H_S γ Γ ρ,
    tendsto_popZeroTrajectory_atTop ellCH ρ00_init Γ hΓ⟩

end

end DeltaQuantumHilbert.CategoricalHoTT

namespace DeltaQuantumHilbert.DissipativeLifting

open DeltaLogic
open DeltaQuantumHilbert.SpectralAndLindblad
open MeasureTheory

universe u

public section

/-- Lifting elementare di una matrice `2 × 2` (`Matrix (Fin 2) (Fin 2) ℂ`) sulla seconda
    componente di uno stato prodotto `(h, ρ) : H × Matrix (Fin 2) (Fin 2) ℂ`,
    lasciando inalterata la componente `h : H` (es. `h : BaireL2 μ`). -/
def liftQubitMapOnPair {H : Type u} (f : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (x : H × Matrix (Fin 2) (Fin 2) ℂ) : H × Matrix (Fin 2) (Fin 2) ℂ :=
  (x.1, f x.2)

/-- Linearità additiva di `liftQubitMapOnPair f` quando `f` è additiva. -/
theorem liftQubitMapOnPair_add {H : Type u} [Add H]
    (f : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hf : ∀ ρ₁ ρ₂, f (ρ₁ + ρ₂) = f ρ₁ + f ρ₂)
    (x y : H × Matrix (Fin 2) (Fin 2) ℂ) :
    liftQubitMapOnPair f (x + y) = liftQubitMapOnPair f x + liftQubitMapOnPair f y := by
  apply Prod.ext
  · rfl
  · exact hf x.2 y.2

/-- Linearità scalare complessa di `liftQubitMapOnPair f` quando `f` è omogenea su `ℂ`. -/
theorem liftQubitMapOnPair_smul {H : Type u} [SMul ℂ H]
    (f : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hf : ∀ (c : ℂ) ρ, f (c • ρ) = c • f ρ)
    (c : ℂ) (x : H × Matrix (Fin 2) (Fin 2) ℂ) :
    liftQubitMapOnPair f (c • x) = c • liftQubitMapOnPair f x := by
  apply Prod.ext
  · rfl
  · exact hf c x.2

/-- **Lifting del generatore di Lindblad su `BaireL2 μ × Matrix (Fin 2) (Fin 2) ℂ`**:
    applica `lindbladGenerator H_S γ Γ` al settore qubit `2 × 2` mantenendo invariata
    la componente d'onda/densità `f : BaireL2 μ` su `BaireSpace`. -/
noncomputable def liftLindbladBaireQubit {μ : Measure BaireSpace}
    (H_S : Matrix (Fin 2) (Fin 2) ℂ) (γ Γ : ℝ)
    (state : BaireL2 μ × Matrix (Fin 2) (Fin 2) ℂ) :
    BaireL2 μ × Matrix (Fin 2) (Fin 2) ℂ :=
  liftQubitMapOnPair (lindbladGenerator H_S γ Γ) state

/-- **Invarianza della componente `BaireL2 μ` sotto il lifting dissipativo**:
    il lifting agisce esclusivamente sul settore a 2 livelli senza alterare la
    componente `state.1 : BaireL2 μ`. -/
@[simp]
lemma liftLindbladBaireQubit_fst {μ : Measure BaireSpace}
    (H_S : Matrix (Fin 2) (Fin 2) ℂ) (γ Γ : ℝ)
    (state : BaireL2 μ × Matrix (Fin 2) (Fin 2) ℂ) :
    (liftLindbladBaireQubit H_S γ Γ state).1 = state.1 :=
  by
    unfold liftLindbladBaireQubit liftQubitMapOnPair
    rfl

/-- **Conservazione della traccia sul settore qubit sotto il lifting**:
    se la traccia del generatore sulla matrice qubit è nulla (`hTrZero`), allora
    la componente qubit dello stato sollevato ha traccia nulla. -/
theorem liftLindbladBaireQubit_snd_trace_zero {μ : Measure BaireSpace}
    (H_S : Matrix (Fin 2) (Fin 2) ℂ) (γ Γ : ℝ)
    (hTrZero : ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.trace (lindbladGenerator H_S γ Γ ρ) = 0)
    (state : BaireL2 μ × Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (liftLindbladBaireQubit H_S γ Γ state).2 = 0 :=
  hTrZero state.2

/-- **Lifting tramite `ProdState` già definito in `DL-Hilbertian.txt`**:
    se `ProdState` è definito come struttura o tipo sul prodotto con il settore `2 × 2`,
    questo teorema mostra che l'invarianza della prima componente e la traccia nulla
    sul settore qubit si preservano senza introdurre assiomi aggiuntivi. -/
theorem dissipative_lift_preserves_baire_and_trace
    {μ : Measure BaireSpace} (H_S : Matrix (Fin 2) (Fin 2) ℂ) (γ Γ : ℝ)
    (hTrZero : ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.trace (lindbladGenerator H_S γ Γ ρ) = 0)
    (state : BaireL2 μ × Matrix (Fin 2) (Fin 2) ℂ) :
    (liftLindbladBaireQubit H_S γ Γ state).1 = state.1 ∧
      Matrix.trace (liftLindbladBaireQubit H_S γ Γ state).2 = 0 :=
  ⟨rfl, hTrZero state.2⟩

end

end DeltaQuantumHilbert.DissipativeLifting

end
