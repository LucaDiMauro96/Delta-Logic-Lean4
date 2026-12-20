/-
Copyright (c) 2026 Luca Di Mauro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Di Mauro
-/
module

public import DeltaLog.DeltaLogicBase
import all DeltaLog.DeltaLogicBase
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic
public import Mathlib.SetTheory.ZFC.Basic
public import Mathlib.SetTheory.Cardinal.Ordinal

/-! ## Deduplicazione (Fase 5)

`SetModel`, `CH_set`, `Ccanon_set`, `SetTrajectory`, gli assiomi di cardinalità e
le istanze di `MetaMultiverse`/`SymbolicMultiverse`/`CHMultiverse` sono definiti
**una sola volta**, in `DeltaLogicBase`. Questo file non li ridefinisce:
li importa e li apre qui sotto. -/

open SetModelInstantiation
open SetModelAdmissible
open SetModelTrajectory
open SetModelStabilization
open SetModelDeltaBridge
open SetModelClassBridge


/-!
# Estensione al Caso n = 3 (Qutrit Logico, Matrici 3×3 di Gell-Mann e Ponte con SetModel)
Continua `ImproveModul-DL.txt` estendendo il settore 2×2 (`Step1_VectorAIR_To_AOT` –
`Step4_ChiralGroundStateCH` di `DeltaLogicBase`) al caso 3×3 con 3 canali ordinati
`(A, B, C)` e collegamento diretto a `SetModelInstantiation.CH_set`.
-/

public section

namespace SetModelQuantumN3

open Matrix Complex
open SetModelInstantiation
open SetModelAdmissible
open SetModelTrajectory
open SetModelDeltaBridge

-- ============================================================================
-- 1. Vettore di complessità a 3 componenti (A, B, C) e ordine lessicografico
-- ============================================================================

def LexLt3 (p q : Ordinal.{u} × Ordinal.{u} × Ordinal.{u}) : Prop :=
  p.1 < q.1 ∨
  (p.1 = q.1 ∧ p.2.1 < q.2.1) ∨
  (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 < q.2.2)

structure VectorComplexity3 : Type (u + 1) where
  cA : SetModel.{u} → Ordinal.{u}
  cB : SetModel.{u} → Ordinal.{u}
  cC : SetModel.{u} → Ordinal.{u}

def vecVal3 (V : VectorComplexity3.{u}) (M : SetModel.{u}) :
    Ordinal.{u} × Ordinal.{u} × Ordinal.{u} :=
  (V.cA M, V.cB M, V.cC M)

structure VectorAIR3 : Type (u + 1) where
  V : VectorComplexity3.{u}
  no_lex_decrease : ∀ {M N : SetModel.{u}}, M ↪ₑ N → ¬ LexLt3 (vecVal3 V N) (vecVal3 V M)

/-- Concrete three-component complexity vector for `SetModel`:
`(M.continuum.ord, M.aleph1.ord, 0)`. -/
public noncomputable def setModelVectorComplexity3 : VectorComplexity3.{u} where
  cA M := M.continuum.ord
  cB M := M.aleph1.ord
  cC _ := 0

/-- Along a `SetModel` extension `M ↪ₑ N`, the concrete complexity vector cannot
decrease lexicographically. -/
public theorem setModelVectorComplexity3_non_decreasing {M N : SetModel.{u}}
    (hExt : M ↪ₑ N) :
    ¬ LexLt3 (vecVal3 setModelVectorComplexity3 N)
      (vecVal3 setModelVectorComplexity3 M) := by
  intro hLt
  simp only [LexLt3, vecVal3, setModelVectorComplexity3] at hLt
  rcases hLt with h1 | ⟨_, h2⟩ | ⟨_, _, h3⟩
  · exact absurd h1 (not_lt_of_ge (Cardinal.ord_le_ord.mpr hExt))
  · have hAleph : N.aleph1 = M.aleph1 := N.aleph1_eq.trans M.aleph1_eq.symm
    rw [hAleph] at h2
    exact lt_irrefl _ h2
  · exact lt_irrefl (0 : Ordinal.{u}) h3

def IsTypeBStep3 (V : VectorComplexity3.{u}) (M M_B : SetModel.{u}) : Prop :=
  V.cA M_B = V.cA M ∧ V.cB M_B < V.cB M ∧ V.cC M_B = V.cC M

def IsTypeCStep3 (V : VectorComplexity3.{u}) (M M_C : SetModel.{u}) : Prop :=
  V.cA M_C = V.cA M ∧ V.cB M_C = V.cB M ∧ V.cC M_C < V.cC M

lemma lexLt3_of_typeB (V : VectorComplexity3.{u}) {M M_B : SetModel.{u}}
    (hB : IsTypeBStep3 V M M_B) :
    LexLt3 (vecVal3 V M_B) (vecVal3 V M) := by
  unfold LexLt3 vecVal3
  exact Or.inr (Or.inl ⟨hB.1, hB.2.1⟩)

lemma lexLt3_of_typeC (V : VectorComplexity3.{u}) {M M_C : SetModel.{u}}
    (hC : IsTypeCStep3 V M M_C) :
    LexLt3 (vecVal3 V M_C) (vecVal3 V M) := by
  unfold LexLt3 vecVal3
  exact Or.inr (Or.inr ⟨hC.1, hC.2.1, hC.2.2⟩)

theorem typeB_and_typeC_impossible_under_air3 (A : VectorAIR3.{u})
    {M M_B M_C : SetModel.{u}}
    (hExtB : M ↪ₑ M_B) (hB : IsTypeBStep3 A.V M M_B)
    (hExtC : M ↪ₑ M_C) (hC : IsTypeCStep3 A.V M M_C) :
    False ∧ False :=
  ⟨A.no_lex_decrease hExtB (lexLt3_of_typeB A.V hB),
   A.no_lex_decrease hExtC (lexLt3_of_typeC A.V hC)⟩

-- ============================================================================
-- 2. Algebra 3×3 di Gell-Mann (costruzione esplicita per entrate)
-- ============================================================================

abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ

def gellMann1 : M3 :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 0 then 1
    else 0

def gellMann2 : M3 :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 1 then -Complex.I
    else if i = 1 ∧ j = 0 then Complex.I
    else 0

def gellMann3 : M3 :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then 1
    else if i = 1 ∧ j = 1 then -1
    else 0

def projChannel3 : M3 :=
  Matrix.of fun i j =>
    if i = 2 ∧ j = 2 then 1 else 0

def U_C3 : M3 := gellMann1
def U_L3 : M3 := gellMann3

lemma gellMann1_mul_gellMann3_eq_neg :
    gellMann1 * gellMann3 = - (gellMann3 * gellMann1) := by
  ext i j
  simp [gellMann1, gellMann3, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> norm_num

lemma projChannel3_annihilates_generators :
    projChannel3 * U_C3 = 0 ∧ projChannel3 * U_L3 = 0 := by
  constructor
  · ext i j
    simp [projChannel3, U_C3, gellMann1, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> norm_num <;> simp
  · ext i j
    simp [projChannel3, U_L3, gellMann3, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> norm_num <;> simp

noncomputable def chiCL3 : M3 :=
  ((1 : ℂ) / (2 * Complex.I)) • (U_C3 * U_L3 - U_L3 * U_C3)

theorem chiCL3_eq_neg_gellMann2 :
    chiCL3 = - gellMann2 := by
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hInvI : (Complex.I : ℂ)⁻¹ = -Complex.I := by
    apply inv_eq_of_mul_eq_one_right
    calc
      Complex.I * (-Complex.I) = -(Complex.I * Complex.I) := by ring
      _ = -(-1) := by rw [hI2]
      _ = 1 := by norm_num
  ext i j
  simp only [chiCL3, U_C3, U_L3, gellMann1, gellMann2, gellMann3, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.of_apply, smul_eq_mul, one_div]
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem chiCL3_isHermitian : Matrix.conjTranspose chiCL3 = chiCL3 := by
  rw [chiCL3_eq_neg_gellMann2]
  ext i j
  simp [gellMann2, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem chi3_sq_eq_active_projector :
    chiCL3 * chiCL3 = 1 - projChannel3 := by
  rw [chiCL3_eq_neg_gellMann2]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  ext i j
  simp only [gellMann2, projChannel3, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.neg_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [hI2]

-- ============================================================================
-- 3. Spettro 3×3, Hamiltoniana effettiva H_Q3 e ponte con CH_set
-- ============================================================================

def chiDiag3 : M3 := gellMann3

def H_Q3 (ε δ : ℝ) : M3 :=
  (- (ε : ℂ)) • chiDiag3 + (δ : ℂ) • projChannel3

def rhoGround3 : M3 :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then 1 else 0

lemma trace_rhoGround3_mul_HQ3 (ε δ : ℝ) :
    Matrix.trace (rhoGround3 * H_Q3 ε δ) = - (ε : ℂ) := by
  simp [rhoGround3, H_Q3, chiDiag3, gellMann3, projChannel3,
    Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]

lemma trace_rhoGround3_mul_chiDiag3 :
    Matrix.trace (rhoGround3 * chiDiag3) = 1 := by
  simp [rhoGround3, chiDiag3, gellMann3,
    Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]

theorem energy_gaps_3x3_pos {ε δ : ℝ} (hε : 0 < ε) (hδ : -ε < δ) :
    0 < δ - (-ε) ∧ 0 < ε - (-ε) := by
  exact ⟨by linarith, by linarith⟩

theorem n3_ground_trace (M : SetModel.{u})
    {ε δ : ℝ} (hε : 0 < ε) (hδ : -ε < δ) :
    (CH_set M ↔ Ccanon_set M = (Cardinal.aleph (2 : Ordinal.{u})).ord) ∧
    (0 < δ - (-ε) ∧ 0 < ε - (-ε)) ∧
    Matrix.trace (rhoGround3 * chiDiag3) = 1 :=
  ⟨ch_set_iff_canon M, energy_gaps_3x3_pos hε hδ, trace_rhoGround3_mul_chiDiag3⟩

end SetModelQuantumN3

namespace SetModelQuantumN4

open Matrix Complex
open SetModelInstantiation
open SetModelAdmissible
open SetModelTrajectory
open SetModelDeltaBridge

-- ============================================================================
-- 1. Vettore di complessità a 4 componenti e ordine lessicografico
-- ============================================================================

def LexLt4 (p q : Ordinal.{u} × Ordinal.{u} × Ordinal.{u} × Ordinal.{u}) : Prop :=
  p.1 < q.1 ∨
  (p.1 = q.1 ∧ p.2.1 < q.2.1) ∨
  (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2.1 < q.2.2.1) ∨
  (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2.1 = q.2.2.1 ∧ p.2.2.2 < q.2.2.2)

structure VectorComplexity4 : Type (u + 1) where
  c1 : SetModel.{u} → Ordinal.{u}
  c2 : SetModel.{u} → Ordinal.{u}
  c3 : SetModel.{u} → Ordinal.{u}
  c4 : SetModel.{u} → Ordinal.{u}

def vecVal4 (V : VectorComplexity4.{u}) (M : SetModel.{u}) :
    Ordinal.{u} × Ordinal.{u} × Ordinal.{u} × Ordinal.{u} :=
  (V.c1 M, V.c2 M, V.c3 M, V.c4 M)

structure VectorAIR4 : Type (u + 1) where
  V : VectorComplexity4.{u}
  no_lex_decrease : ∀ {M N : SetModel.{u}}, M ↪ₑ N → ¬ LexLt4 (vecVal4 V N) (vecVal4 V M)

def IsStepDown4 (V : VectorComplexity4.{u}) (M M' : SetModel.{u}) : Prop :=
  V.c1 M' = V.c1 M ∧ V.c2 M' = V.c2 M ∧ V.c3 M' = V.c3 M ∧ V.c4 M' < V.c4 M

lemma lexLt4_of_stepDown4 (V : VectorComplexity4.{u}) {M M' : SetModel.{u}}
    (h : IsStepDown4 V M M') :
    LexLt4 (vecVal4 V M') (vecVal4 V M) := by
  unfold LexLt4 vecVal4
  exact Or.inr (Or.inr (Or.inr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩))

theorem stepDown4_impossible_under_air4 (A : VectorAIR4.{u})
    {M M' : SetModel.{u}} (hExt : M ↪ₑ M') (h : IsStepDown4 A.V M M') :
    False :=
  A.no_lex_decrease hExt (lexLt4_of_stepDown4 A.V h)

-- ============================================================================
-- 2. Algebra 4×4 (settore attivo su (0, 1) + settore secondario su (2, 3))
-- ============================================================================

abbrev M4 := Matrix (Fin 4) (Fin 4) ℂ

/-- Generatore tipo A (Cohen) sul blocco `0, 1` in `M₄(ℂ)`. -/
def opX4 : M4 :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 0 then 1
    else 0

/-- Generatore chirale associato sul blocco `0, 1` in `M₄(ℂ)`. -/
def opY4 : M4 :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 1 then -Complex.I
    else if i = 1 ∧ j = 0 then Complex.I
    else 0

/-- Generatore tipo B (Lévy) sul blocco `0, 1` in `M₄(ℂ)`. -/
def opZ4 : M4 :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then 1
    else if i = 1 ∧ j = 1 then -1
    else 0

/-- Proiettore sul secondo blocco `(2, 3)` (`P₂₃ = |2⟩⟨2| + |3⟩⟨3|`). -/
def projBlock23 : M4 :=
  Matrix.of fun i j =>
    if i = 2 ∧ j = 2 then 1
    else if i = 3 ∧ j = 3 then 1
    else 0

def U_C4 : M4 := opX4
def U_L4 : M4 := opZ4

lemma opX4_mul_opZ4_eq_neg :
    opX4 * opZ4 = - (opZ4 * opX4) := by
  ext i j
  simp [opX4, opZ4, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> norm_num

lemma projBlock23_annihilates_generators :
    projBlock23 * U_C4 = 0 ∧ projBlock23 * U_L4 = 0 := by
  constructor
  · ext i j
    simp [projBlock23, U_C4, opX4, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> norm_num <;> simp
  · ext i j
    simp [projBlock23, U_L4, opZ4, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> norm_num <;> simp

noncomputable def chiCL4 : M4 :=
  ((1 : ℂ) / (2 * Complex.I)) • (U_C4 * U_L4 - U_L4 * U_C4)

theorem chiCL4_eq_neg_opY4 :
    chiCL4 = - opY4 := by
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hInvI : (Complex.I : ℂ)⁻¹ = -Complex.I := by
    apply inv_eq_of_mul_eq_one_right
    calc
      Complex.I * (-Complex.I) = -(Complex.I * Complex.I) := by ring
      _ = -(-1) := by rw [hI2]
      _ = 1 := by norm_num
  ext i j
  simp only [chiCL4, U_C4, U_L4, opX4, opY4, opZ4, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.of_apply, smul_eq_mul, one_div]
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem chiCL4_isHermitian : chiCL4ᴴ = chiCL4 := by
  rw [chiCL4_eq_neg_opY4]
  ext i j
  simp [opY4, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem chi4_sq_eq_block01_projector :
    chiCL4 * chiCL4 = 1 - projBlock23 := by
  rw [chiCL4_eq_neg_opY4]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  ext i j
  simp only [opY4, projBlock23, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.neg_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [hI2]

-- ============================================================================
-- 3. Hamiltoniana 4×4, traccia sullo stato fondamentale e ponte con CH_set
-- ============================================================================

def chiDiag4 : M4 := opZ4

def H_Q4 (ε δ : ℝ) : M4 :=
  (- (ε : ℂ)) • chiDiag4 + (δ : ℂ) • projBlock23

def rhoGround4 : M4 :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then 1 else 0

lemma trace_rhoGround4_mul_HQ4 (ε δ : ℝ) :
    Matrix.trace (rhoGround4 * H_Q4 ε δ) = - (ε : ℂ) := by
  simp [rhoGround4, H_Q4, chiDiag4, opZ4, projBlock23,
    Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four]

lemma trace_rhoGround4_mul_chiDiag4 :
    Matrix.trace (rhoGround4 * chiDiag4) = 1 := by
  simp [rhoGround4, chiDiag4, opZ4,
    Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four]

theorem energy_gaps_4x4_pos {ε δ : ℝ} (hε : 0 < ε) (hδ : -ε < δ) :
    0 < δ - (-ε) ∧ 0 < ε - (-ε) :=
  ⟨by linarith, by linarith⟩

theorem n4_ground_trace (M : SetModel.{u})
    {ε δ : ℝ} (hε : 0 < ε) (hδ : -ε < δ) :
    (CH_set M ↔ Ccanon_set M = (Cardinal.aleph (2 : Ordinal.{u})).ord) ∧
    (0 < δ - (-ε) ∧ 0 < ε - (-ε)) ∧
    Matrix.trace (rhoGround4 * chiDiag4) = 1 :=
  ⟨ch_set_iff_canon M, energy_gaps_4x4_pos hε hδ, trace_rhoGround4_mul_chiDiag4⟩

end SetModelQuantumN4

namespace SetModelQuantumN

open Matrix Complex
open SetModelInstantiation
open SetModelAdmissible
open SetModelTrajectory
open SetModelDeltaBridge

-- ============================================================================
-- 1. Complessità vettoriale su `Fin n` e irreversibilità lessicografica (AIR_n)
-- ============================================================================

/-- Ordine lessicografico stretto su funzioni `Fin n → Ordinal.{u}` (per `n = k + 1`). -/
def LexLtN : ∀ {k : ℕ}, (Fin (k + 1) → Ordinal.{u}) → (Fin (k + 1) → Ordinal.{u}) → Prop
  | 0, f, g => f 0 < g 0
  | k + 1, f, g =>
    f 0 < g 0 ∨
    (f 0 = g 0 ∧ LexLtN (fun i : Fin (k + 1) => f i.succ) (fun i : Fin (k + 1) => g i.succ))

structure VectorComplexityN (k : ℕ) : Type (u + 1) where
  comp : Fin (k + 1) → SetModel.{u} → Ordinal.{u}

def vecValN {k : ℕ} (V : VectorComplexityN.{u} k) (M : SetModel.{u}) :
    Fin (k + 1) → Ordinal.{u} :=
  fun i => V.comp i M

structure VectorAIRN (k : ℕ) : Type (u + 1) where
  V : VectorComplexityN.{u} k
  no_lex_decrease :
    ∀ {M N : SetModel.{u}}, M ↪ₑ N → ¬ LexLtN (vecValN V N) (vecValN V M)

-- ============================================================================
-- 2. Algebra n×n generica (settore attivo `0, 1` + complemento su `Fin n`)
-- ============================================================================

abbrev Mn (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- Generatore di tipo X (Cohen) sul sottospazio `(0, 1)` per `1 < n`. -/
def opXN (n : ℕ) : Mn n :=
  Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 1 then 1
    else if i.val = 1 ∧ j.val = 0 then 1
    else 0

/-- Generatore chirale di tipo Y sul sottospazio `(0, 1)` per `1 < n`. -/
def opYN (n : ℕ) : Mn n :=
  Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 1 then -Complex.I
    else if i.val = 1 ∧ j.val = 0 then Complex.I
    else 0

/-- Generatore di tipo Z (Lévy) sul sottospazio `(0, 1)` per `1 < n`. -/
def opZN (n : ℕ) : Mn n :=
  Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 0 then 1
    else if i.val = 1 ∧ j.val = 1 then -1
    else 0

/-- Proiettore sul complemento del settore attivo `(0, 1)` in `Fin n`. -/
def projComplementN (n : ℕ) : Mn n :=
  Matrix.of fun i j =>
    if i = j ∧ i.val ≠ 0 ∧ i.val ≠ 1 then 1 else 0

def U_CN (n : ℕ) : Mn n := opXN n
def U_LN (n : ℕ) : Mn n := opZN n

lemma sum_fin_support_zero_one {n : ℕ} (hn : 1 < n) (g : Fin n → ℂ)
    (hzero : ∀ x : Fin n, x.val ≠ 0 → x.val ≠ 1 → g x = 0) :
    (∑ x : Fin n, g x) = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne01 : i0 ≠ i1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [i0, i1] at hv
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩)]
  have hrest : (∑ x ∈ (Finset.univ.erase i0).erase i1, g x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
    rcases hx with ⟨hx1, hx0⟩
    apply hzero x
    · intro h0
      apply hx0
      ext
      simpa [i0] using h0
    · intro h1
      apply hx1
      ext
      simpa [i1] using h1
  rw [hrest, add_zero]

/-- Lemma d'appoggio: per ogni `k : ℕ`, la somma su `x : Fin n` di una funzione che vale
    `c` quando `x.val = k` e `0` altrimenti vale `c` se `k < n`, e `0` altrimenti. -/
lemma sum_fin_ite_val (n k : ℕ) (c : ℂ) :
    (∑ x : Fin n, if x.val = k then c else 0) = if _hk : k < n then c else 0 := by
  by_cases hk : k < n
  · rw [dif_pos hk]
    let x0 : Fin n := ⟨k, hk⟩
    rw [Finset.sum_eq_single x0]
    · simp [x0]
    · intro x _ hx
      have hne : x.val ≠ k := fun h => hx (Fin.ext h)
      simp [hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ x0))
  · rw [dif_neg hk]
    apply Finset.sum_eq_zero
    intro x _
    have hne : x.val ≠ k := fun h => hk (h ▸ x.isLt)
    simp [hne]

/-- **Teorema 2 (Ortogonalità del complemento per qualunque `n`)**:
    `projComplementN n` annulla sia `U_CN n` sia `U_LN n`. -/
theorem projComplementN_annihilates_generators (n : ℕ) :
    projComplementN n * U_CN n = 0 ∧ projComplementN n * U_LN n = 0 := by
  constructor
  · ext i j
    simp only [projComplementN, U_CN, opXN, Matrix.mul_apply, Matrix.zero_apply,
      Matrix.of_apply, ite_mul, mul_ite, zero_mul, mul_zero, ite_and]
    by_cases hi0 : i.val = 0
    · simp [hi0]
    · by_cases hi1 : i.val = 1
      · simp [hi1]
      · simp [hi0, hi1]
        apply Finset.sum_eq_zero
        intro x _
        by_cases hix : i = x
        · subst hix
          simp [hi0, hi1]
        · simp [hix]
  · ext i j
    simp only [projComplementN, U_LN, opZN, Matrix.mul_apply, Matrix.zero_apply,
      Matrix.of_apply, ite_mul, mul_ite, zero_mul, mul_zero, ite_and]
    by_cases hi0 : i.val = 0
    · simp [hi0]
    · by_cases hi1 : i.val = 1
      · simp [hi1]
      · simp [hi0, hi1]
        apply Finset.sum_eq_zero
        intro x _
        by_cases hix : i = x
        · subst hix
          simp [hi0, hi1]
        · simp [hix]

/-- Operatore di chiralità `n×n`: commutatore normalizzato `((1 / (2 * I)) • [U_CN n, U_LN n])`. -/
noncomputable def chiCLN (n : ℕ) : Mn n :=
  ((1 : ℂ) / (2 * Complex.I)) • (U_CN n * U_LN n - U_LN n * U_CN n)
private lemma sum_fin_le_one_eval {n : ℕ} (hn : n ≤ 1) (f : Fin n → ℂ) :
    (∑ x : Fin n, f x) = if h0 : 0 < n then f ⟨0, h0⟩ else 0 := by
  rcases n with _ | k
  · simp
  · have hk : k = 0 := by omega
    subst hk
    simp

/-- **Teorema 3 (Identificazione chirale per qualunque `n`)**: `chiCLN n = - opYN n`. -/
theorem chiCLN_eq_neg_opYN (n : ℕ) :
    chiCLN n = - opYN n := by
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  ext i j
  simp only [chiCLN, U_CN, U_LN, opXN, opYN, opZN, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.of_apply,
    smul_eq_mul, one_div, ite_mul, mul_ite, zero_mul, mul_zero]
  by_cases hi0 : i.val = 0
  · by_cases hj1 : j.val = 1
    · simp only [hi0, hj1, ↓reduceIte, zero_ne_one, and_false, and_true, one_ne_zero]
      by_cases hn1 : 1 < n
      · rw [sum_fin_support_zero_one hn1 _ (fun x hx0 hx1 => by simp [hx1]),
            sum_fin_support_zero_one hn1 _ (fun x hx0 hx1 => by simp [hx0])]
        simp only [↓reduceIte, zero_ne_one, and_true, one_ne_zero]
        field_simp [hI0, h2]
        simp
        ring
      · exfalso
        have hj_lt := j.isLt
        omega
    · simp only [hi0, hj1, ↓reduceIte, and_false]
      by_cases hn1 : 1 < n
      · rw [sum_fin_support_zero_one hn1 _ (fun x hx0 hx1 => by simp [hx0]),
            sum_fin_support_zero_one hn1 _ (fun x hx0 hx1 => by simp [hx1])]
        by_cases hj0 : j.val = 0 <;> simp [hj0]
      · have hn_le : n ≤ 1 := Nat.le_of_not_gt hn1
        rw [sum_fin_le_one_eval hn_le, sum_fin_le_one_eval hn_le]
        by_cases h0 : 0 < n <;> by_cases hj0 : j.val = 0 <;> simp [h0, hj0]
  · by_cases hi1 : i.val = 1
    · by_cases hj0 : j.val = 0
      · simp only [hi1, hj0, ↓reduceIte, one_ne_zero, and_false, and_true, zero_ne_one]
        by_cases hn1 : 1 < n
        · rw [sum_fin_support_zero_one hn1 _ (fun x hx0 hx1 => by simp [hx0]),
              sum_fin_support_zero_one hn1 _ (fun x hx0 hx1 => by simp [hx1])]
          simp only [↓reduceIte, one_ne_zero, and_false, and_true, zero_ne_one]
          field_simp [hI0, h2]
          simp
          ring
        · exfalso
          have hi_lt := i.isLt
          omega
      · simp only [hi1, hj0, ↓reduceIte, and_false]
        by_cases hn1 : 1 < n
        · rw [sum_fin_support_zero_one hn1 _ (fun x hx0 hx1 => by simp [hx1]),
              sum_fin_support_zero_one hn1 _ (fun x hx0 hx1 => by simp [hx0])]
          by_cases hj1 : j.val = 1 <;> simp [hj1]
        · have hn_le : n ≤ 1 := Nat.le_of_not_gt hn1
          rw [sum_fin_le_one_eval hn_le, sum_fin_le_one_eval hn_le]
          by_cases h0 : 0 < n <;> by_cases hj1 : j.val = 1 <;> simp [h0, hj1]
    · simp [hi0, hi1]

/-- Autoaggiuntezza di `chiCLN n` per qualunque `n`. -/
theorem chiCLN_isHermitian (n : ℕ) : (chiCLN n)ᴴ = chiCLN n := by
  rw [chiCLN_eq_neg_opYN]
  ext i j
  simp only [opYN, Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.of_apply]
  by_cases hi0 : i.val = 0 <;> by_cases hi1 : i.val = 1 <;>
    by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;>
    simp [hi0, hi1, hj0, hj1]

private lemma opYN_entry_eq {n : ℕ} (i j : Fin n) :
    opYN n i j =
      if i.val = 0 ∧ j.val = 1 then -Complex.I
      else if i.val = 1 ∧ j.val = 0 then Complex.I
      else 0 := by
  simp [opYN, Matrix.of_apply]

private lemma opYN_sq_apply {n : ℕ} (i j : Fin n) :
    (opYN n * opYN n) i j =
      if (i.val = 0 ∧ j.val = 0 ∧ 1 < n) ∨ (i.val = 1 ∧ j.val = 1 ∧ 1 < n) then 1 else 0 := by
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  simp only [Matrix.mul_apply, opYN_entry_eq, ite_mul, mul_ite, zero_mul, mul_zero,
    neg_mul, mul_neg]
  by_cases hn1 : 1 < n
  · rw [sum_fin_support_zero_one hn1 _ (fun x hx0 hx1 => by simp [hx0, hx1])]
    simp only [zero_ne_one, one_ne_zero, and_false, and_true, ↓reduceIte, hn1]
    by_cases hi0 : i.val = 0
    · by_cases hi1 : i.val = 1
      · omega
      · by_cases hj0 : j.val = 0
        · by_cases hj1 : j.val = 1
          · omega
          · simp [hi0, hj0, hI2]
        · by_cases hj1 : j.val = 1
          · simp [hi0, hj1]
          · simp [hi0, hj0, hj1]
    · by_cases hi1 : i.val = 1
      · by_cases hj0 : j.val = 0
        · by_cases hj1 : j.val = 1
          · omega
          · simp [hi1, hj0]
        · by_cases hj1 : j.val = 1
          · simp [hi1, hj1, hI2]
          · simp [hi1, hj0, hj1]
      · by_cases hj0 : j.val = 0
        · by_cases hj1 : j.val = 1
          · omega
          · simp [hi0, hi1, hj0]
        · by_cases hj1 : j.val = 1
          · simp [hi0, hi1, hj1]
          · simp [hi0, hi1, hj0, hj1]
  · have hn_le : n ≤ 1 := Nat.le_of_not_gt hn1
    rw [sum_fin_le_one_eval hn_le]
    by_cases h0 : 0 < n
    · have hj_eq : j.val = 0 := by have := j.isLt; omega
      simp only [h0, ↓reduceIte, hj_eq, zero_ne_one, and_false, and_true, hn1]
      by_cases hi0 : i.val = 0
      · by_cases hi1 : i.val = 1
        · omega
        · simp
      · by_cases hi1 : i.val = 1
        · simp
        · simp
    · exfalso
      have := j.isLt
      omega

-- Opzione A: aggiungere l'ipotesi 1 < n al teorema (se n ≤ 1 non era il regime previsto)
-- theorem chiN_sq_eq_active_projector {n : ℕ} (hn : 1 < n) :
--    chiCLN n * chiCLN n = 1 - projComplementN n := by
--  rw [chiCLN_eq_neg_opYN]
--  have hneg : (-opYN n) * (-opYN n) = opYN n * opYN n := by
--    simp
--  rw [hneg]
--  ext i j
--  rw [opYN_sq_apply]
--  simp only [Matrix.sub_apply, Matrix.one_apply, projComplementN, Matrix.of_apply, hn, and_true]
--  by_cases hij : i = j
--  · subst hij
--    by_cases hi0 : i.val = 0 <;> by_cases hi1 : i.val = 1 <;>
--    simp [hi0, hi1] <;> (try omega)
--  · have hne00 : ¬ (i.val = 0 ∧ j.val = 0) := fun ⟨h0, h0'⟩ => hij (Fin.ext (h0.trans h0'.symm))
--    have hne11 : ¬ (i.val = 1 ∧ j.val = 1) := fun ⟨h1, h1'⟩ => hij (Fin.ext (h1.trans h1'.symm))
--    by_cases hi0 : i.val = 0 <;> by_cases hi1 : i.val = 1 <;>
--     by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;>
--      simp [hij, hi0, hi1, hj0, hj1] <;> (try omega)

-- Opzione B: mantenere (n : ℕ) senza ipotesi, esprimendo il lato destro coerente con opYN_sq_apply
/-- **Teorema 4 (Quadrato chirale per qualunque `n`)**:
    `(chiCLN n) * (chiCLN n) = 1 - projComplementN n`. -/
theorem chiN_sq_eq_active_projector (n : ℕ) :
    chiCLN n * chiCLN n = if 1 < n then 1 - projComplementN n else 0 := by
  rw [chiCLN_eq_neg_opYN]
  have hneg : (-opYN n) * (-opYN n) = opYN n * opYN n := by
    simp
  rw [hneg]
  ext i j
  rw [opYN_sq_apply]
  by_cases hn : 1 < n
  · simp only [hn, ↓reduceIte, Matrix.sub_apply, Matrix.one_apply, projComplementN,
      Matrix.of_apply, and_true]
    by_cases hij : i = j
    · subst hij
      by_cases hi0 : i.val = 0 <;> by_cases hi1 : i.val = 1 <;>
        simp [hi0, hi1]
    · have hne00 : ¬ (i.val = 0 ∧ j.val = 0) := fun ⟨h0, h0'⟩ => hij (Fin.ext (h0.trans h0'.symm))
      have hne11 : ¬ (i.val = 1 ∧ j.val = 1) := fun ⟨h1, h1'⟩ => hij (Fin.ext (h1.trans h1'.symm))
      by_cases hi0 : i.val = 0 <;> by_cases hi1 : i.val = 1 <;>
        by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;>
        simp [hij, hi0, hi1, hj0, hj1] <;> (omega)
  · simp [hn]

-- ============================================================================
-- 3. Hamiltoniana n×n, stato fondamentale e ponte generale con CH_set
-- ============================================================================

def chiDiagN (n : ℕ) : Mn n := opZN n

def H_QN (n : ℕ) (ε δ : ℝ) : Mn n :=
  (- (ε : ℂ)) • chiDiagN n + (δ : ℂ) • projComplementN n

def rhoGroundN (n : ℕ) : Mn n :=
  Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 0 then 1 else 0

theorem trace_rhoGroundN_mul_chiDiagN {n : ℕ} (hn : 0 < n) :
    Matrix.trace (rhoGroundN n * chiDiagN n) = 1 := by
  let i0 : Fin n := ⟨0, hn⟩
  have hi0_val : i0.val = 0 := rfl
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rhoGroundN, chiDiagN,
    opZN, Matrix.of_apply]
  rw [Finset.sum_eq_single i0]
  · rw [Finset.sum_eq_single i0]
    · simp [i0]
    · intro x _ hx_ne
      have hx0 : x.val ≠ 0 := by
        intro h0
        apply hx_ne
        ext
        exact h0.trans hi0_val.symm
      simp [hx0]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i0))
  · intro b _ hb_ne
    have hb0 : b.val ≠ 0 := by
      intro h0
      apply hb_ne
      ext
      exact h0.trans hi0_val.symm
    simp [hb0]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ i0))

theorem energy_gaps_nxn_pos {ε δ : ℝ} (hε : 0 < ε) (hδ : -ε < δ) :
    0 < δ - (-ε) ∧ 0 < ε - (-ε) :=
  ⟨by linarith, by linarith⟩

/-- **Teorema Ponte Generale `n×n` con `SetModel` e `CH_set`**. -/
theorem nxn_ground_trace {n : ℕ} (hn : 0 < n) (M : SetModel.{u})
    {ε δ : ℝ} (hε : 0 < ε) (hδ : -ε < δ) :
    (CH_set M ↔ Ccanon_set M = (Cardinal.aleph (2 : Ordinal.{u})).ord) ∧
    (0 < δ - (-ε) ∧ 0 < ε - (-ε)) ∧
    Matrix.trace (rhoGroundN n * chiDiagN n) = 1 :=
  ⟨ch_set_iff_canon M, energy_gaps_nxn_pos hε hδ, trace_rhoGroundN_mul_chiDiagN hn⟩

end SetModelQuantumN

end

public section

namespace SetModelTrajectoryBridge

open SetModelInstantiation
open SetModelAdmissible
open SetModelTrajectory
open SetModelStabilization
open SetModelDeltaBridge

/-- **Lemma ponte**: lungo una traiettoria `T`, se allo stadio `m` vale `CH_set (T.model m)`
    e da `m` in poi non vengono aggiunti reali (`NoNewRealsFrom T m`), allora `CH_set`
    si conserva in ogni stadio `n ≥ m` e la complessità canonica resta costante. -/
public theorem ch_set_preserved_and_canon_const_from (T : SetTrajectory.{u}) {m n : ℕ}
    (hNoNew : NoNewRealsFrom T m) (hmn : m ≤ n) (hCHm : CH_set (T.model m)) :
    CH_set (T.model n) ∧ Ccanon_set (T.model n) = Ccanon_set (T.model m) := by
  refine ⟨(ch_set_iff_from T hNoNew hmn).mpr hCHm, ?_⟩
  exact canon_stabilizes_from T hNoNew hmn

/-- **Lemma ponte**: se lungo una traiettoria `T` per `m ≤ n` si aggiunge un reale
    (`AddsReal (T.model m) (T.model n)`), allora `CH_set` non può valere in entrambi
    gli stadi `m` e `n`. -/
public theorem not_both_ch_set_of_addsReal_along_traj (T : SetTrajectory.{u}) {m n : ℕ}
    (hAdd : AddsReal (T.model m) (T.model n)) :
    ¬ (CH_set (T.model m) ∧ CH_set (T.model n)) := by
  rintro ⟨hCHm, hCHn⟩
  exact not_ch_at_step_of_addsReal T hCHm hAdd hCHn

end SetModelTrajectoryBridge

namespace SetModelQuantumTrajectoryBridge

open SetModelInstantiation
open SetModelAdmissible
open SetModelTrajectory
open SetModelStabilization
open SetModelQuantumN

/-- Collega il ponte `n×n` sullo stato fondamentale alla conservazione di `CH_set`
    lungo una traiettoria `T` quando da `m` in poi non vengono aggiunti reali. -/
public theorem ch_set_iff_of_noNewReals
    (T : SetTrajectory.{u}) {m k : ℕ} (hNoNew : NoNewRealsFrom T m)
    (hmk : m ≤ k) :
    CH_set (T.model k) ↔ CH_set (T.model m) := by
  exact ch_set_iff_from T hNoNew hmk

end SetModelQuantumTrajectoryBridge

namespace SetModelQuantumAlignment4

open Matrix Complex
open SetModelQuantumN4
open SetModelQuantumN

/-- `opX4` coincide con la restrizione a `Fin 4` di `opXN 4`. -/
lemma opX4_eq_opXN4 : opX4 = opXN 4 := by
  ext i j
  simp only [opX4, opXN, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- `opY4` coincide con la restrizione a `Fin 4` di `opYN 4`. -/
lemma opY4_eq_opYN4 : opY4 = opYN 4 := by
  ext i j
  simp only [opY4, opYN, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- `opZ4` coincide con la restrizione a `Fin 4` di `opZN 4`. -/
lemma opZ4_eq_opZN4 : opZ4 = opZN 4 := by
  ext i j
  simp only [opZ4, opZN, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Il blocco `(2, 3)` in `Fin 4` coincide con il complemento del settore attivo `(0, 1)`. -/
lemma projBlock23_eq_projComplement4 : projBlock23 = projComplementN 4 := by
  ext i j
  simp only [projBlock23, projComplementN, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- L'operatore di chiralità `4×4` coincide con `chiCLN 4`. -/
lemma chiCL4_eq_chiCLN4 : chiCL4 = chiCLN 4 := by
  rw [chiCL4_eq_neg_opY4, chiCLN_eq_neg_opYN 4, opY4_eq_opYN4]

end SetModelQuantumAlignment4

namespace SetModelFiniteQuantumInterface

open Matrix Complex
open SetModelQuantumN

/-- Interfaccia minima in dimensione finita `n`: stato densità `rho` e osservabile `obs`
    su `Mn n`, con valore atteso definito tramite traccia matriciale. -/
structure FiniteStateObs (n : ℕ) where
  rho : Mn n
  obs : Mn n

/-- Valore atteso finito `Tr(rho * obs)` associato a uno `FiniteStateObs n`. -/
def expectation {n : ℕ} (s : FiniteStateObs n) : ℂ :=
  Matrix.trace (s.rho * s.obs)

/-- Configurazione canonica sullo stato fondamentale `rhoGroundN n` e osservabile `chiDiagN n`. -/
def groundStateChiObs (n : ℕ) : FiniteStateObs n where
  rho := rhoGroundN n
  obs := chiDiagN n

/-- Il valore atteso di `chiDiagN n` sullo stato fondamentale `rhoGroundN n` vale `1` per `0 < n`. -/
theorem expectation_groundStateChiObs {n : ℕ} (hn : 0 < n) :
    expectation (groundStateChiObs n) = 1 := by
  simpa [expectation, groundStateChiObs] using trace_rhoGroundN_mul_chiDiagN hn

end SetModelFiniteQuantumInterface

end

namespace TransZFStabilizationAndCanon

open scoped Cardinal

universe u

/-! ## Modelli transitivi interni di `ZFSet`

`TransZFModel` è un insieme transitivo `M ⊆ ZFSet` chiuso per le operazioni
insiemistiche di base. Il punto del modulo: **nessun dato cardinale esterno**
compare nella struttura — in particolare `ω₁` non è `Cardinal.aleph 1`, ma un
elemento del carrier (cfr. `IsInternalOmega1`). -/

public structure TransZFModel : Type (u + 1) where
  /-- Il carrier: l'insieme transitivo di `ZFSet` che rappresenta il modello. -/
  carrier : Set ZFSet.{u}
  transitive : ∀ {x y : ZFSet.{u}}, x ∈ carrier → y ∈ x → y ∈ carrier
  omega_mem : ZFSet.omega ∈ carrier
  pair_mem : ∀ {a b : ZFSet.{u}}, a ∈ carrier → b ∈ carrier → ({a, b} : ZFSet.{u}) ∈ carrier
  union_mem : ∀ {a : ZFSet.{u}}, a ∈ carrier → a.sUnion ∈ carrier
  sep_mem : ∀ {a : ZFSet.{u}} (p : ZFSet.{u} → Prop), a ∈ carrier → ZFSet.sep p a ∈ carrier
  /-- Chiusura per l'insieme delle parti (serve per avere `𝒫(ω)^M` come oggetto interno). -/
  powerset_mem : ∀ {a : ZFSet.{u}}, a ∈ carrier → ZFSet.powerset a ∈ carrier

/-- Estensione tra modelli transitivi: inclusione dei carrier. -/
@[expose] public def TransExt (M N : TransZFModel.{u}) : Prop := M.carrier ⊆ N.carrier

infixl:50 " ↪ₜ " => TransExt

/-- I reali di `M`: i sottoinsiemi di `ω` che appartengono al carrier. -/
public def powersetOmega (M : TransZFModel.{u}) : Set ZFSet.{u} :=
  {x : ZFSet.{u} | x ∈ M.carrier ∧ (x : ZFSet.{u}) ⊆ ZFSet.omega}

public lemma transExt_refl (M : TransZFModel.{u}) : TransExt M M :=
  Set.Subset.rfl

public lemma transExt_trans {M N P : TransZFModel.{u}}
    (hMN : TransExt M N) (hNP : TransExt N P) : TransExt M P :=
  Set.Subset.trans hMN hNP

-- ============================================================
-- Chiusura derivata del carrier
-- ============================================================

/-- Chiusura per separazione su un prodotto: i grafi (e quindi le funzioni
interne) di predicati binari tra due elementi del carrier sono nel carrier. -/
public theorem pairSep_mem (M : TransZFModel.{u}) {a b : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (p : ZFSet.{u} → ZFSet.{u} → Prop) :
    ZFSet.pairSep p a b ∈ M.carrier := by
  have hu : (a ∪ b) ∈ M.carrier := by
    have h := M.union_mem (M.pair_mem ha hb)
    simpa using h
  have hp1 : ZFSet.powerset (a ∪ b) ∈ M.carrier := M.powerset_mem hu
  have hp2 : ZFSet.powerset (ZFSet.powerset (a ∪ b)) ∈ M.carrier := M.powerset_mem hp1
  exact M.sep_mem _ hp2

/-- Chiusura per prodotto cartesiano. -/
public theorem prod_mem (M : TransZFModel.{u}) {a b : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) : ZFSet.prod a b ∈ M.carrier := by
  have h := pairSep_mem M ha hb (fun _ _ => True)
  simpa [ZFSet.prod] using h

/-- Chiusura per intersezione (separazione con il predicato di appartenenza). -/
public theorem inter_mem (M : TransZFModel.{u}) {a b : ZFSet.{u}}
    (ha : a ∈ M.carrier) (_hb : b ∈ M.carrier) : (a ∩ b) ∈ M.carrier := by
  have h := M.sep_mem (fun z => z ∈ b) ha
  simpa using h

/-- **Schema di Replacement (forma interna)**: se `a`, `b` sono nel carrier e `p`
è funzionale su `a` con valori in `b`, allora il grafo `pairSep p a b` e
l'immagine `{y ∈ b | ∃ x ∈ a, p x y}` sono nel carrier.

La restrizione a un codominio `b ∈ M.carrier` è intrinseca: la schema completo
richiederebbe l'immagine in un insieme del modello, che è esattamente ciò che
`b` fornisce. -/
public theorem replacement_mem (M : TransZFModel.{u}) {a b : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (p : ZFSet.{u} → ZFSet.{u} → Prop)
    (_hfun : ∀ x : ZFSet.{u}, x ∈ a → ∃! y : ZFSet.{u}, y ∈ b ∧ p x y) :
    ZFSet.pairSep p a b ∈ M.carrier ∧
      ZFSet.sep (fun y => ∃ x : ZFSet.{u}, x ∈ a ∧ p x y) b ∈ M.carrier :=
  ⟨pairSep_mem M ha hb p, M.sep_mem (fun y => ∃ x : ZFSet.{u}, x ∈ a ∧ p x y) hb⟩

-- ============================================================
-- `𝒫(ω)^M` come oggetto interno
-- ============================================================

/-- L'insieme delle parti di `ω`, come elemento del carrier. -/
public def powersetOmegaObj (_M : TransZFModel.{u}) : ZFSet.{u} := ZFSet.powerset ZFSet.omega

public theorem powersetOmegaObj_mem (M : TransZFModel.{u}) : powersetOmegaObj M ∈ M.carrier :=
  M.powerset_mem M.omega_mem

public theorem mem_powersetOmegaObj {M : TransZFModel.{u}} {x : ZFSet.{u}} :
    x ∈ powersetOmegaObj M ↔ x ⊆ ZFSet.omega := by
  simp [powersetOmegaObj]

/-- I reali di `M` (sottoinsiemi di `ω` nel carrier) sono esattamente gli
elementi interni di `𝒫(ω)^M`. -/
public theorem mem_powersetOmega_iff {M : TransZFModel.{u}} {x : ZFSet.{u}} :
    x ∈ powersetOmega M ↔ x ∈ M.carrier ∧ x ∈ powersetOmegaObj M := by
  simp [powersetOmega, mem_powersetOmegaObj]

-- ============================================================
-- Biezioni interne
-- ============================================================

/-- `f` è una mappa interna da `a` a `b`: sta nel carrier ed è una funzione
totale `a → b` nel senso di `ZFSet.IsFunc`. -/
@[expose] public def IsInternalMap (M : TransZFModel.{u}) (f a b : ZFSet.{u}) : Prop :=
  f ∈ M.carrier ∧ ZFSet.IsFunc a b f

/-- `f` è una biezione interna tra `a` e `b`: mappa interna, suriettiva su `b`,
iniettiva, con grafo interno. -/
@[expose] public def IsInternalBij (M : TransZFModel.{u}) (f a b : ZFSet.{u}) : Prop :=
  IsInternalMap M f a b ∧
    (∀ y : ZFSet.{u}, y ∈ b → ∃ x : ZFSet.{u}, x ∈ a ∧ ZFSet.pair x y ∈ f) ∧
    (∀ x₁ : ZFSet.{u}, x₁ ∈ a → ∀ x₂ : ZFSet.{u}, x₂ ∈ a → ∀ y : ZFSet.{u},
      ZFSet.pair x₁ y ∈ f → ZFSet.pair x₂ y ∈ f → x₁ = x₂)

/-- `a` e `b` sono in biezione **interna** (testimone nel carrier). -/
@[expose] public def InternalBij (M : TransZFModel.{u}) (a b : ZFSet.{u}) : Prop :=
  ∃ f : ZFSet.{u}, IsInternalBij M f a b

/-- Caratterizzazione del grafo identitario interno su `a`:
`pair z w` vi appartiene sse `z = w` e `z ∈ a`. -/
public lemma mem_pairSep_id {a z w : ZFSet.{u}} :
    ZFSet.pair z w ∈ ZFSet.pairSep (fun x y => x = y) a a ↔ z = w ∧ z ∈ a := by
  rw [ZFSet.mem_pairSep]
  constructor
  · rintro ⟨x, hx, y, _hy, he, hxy⟩
    rw [ZFSet.pair_inj] at he
    exact ⟨he.1.trans (hxy.trans he.2.symm), he.1.symm ▸ hx⟩
  · rintro ⟨hzw, hz⟩
    subst hzw
    exact ⟨z, hz, z, hz, rfl, rfl⟩

/-- La relazione di biezione interna è riflessiva su carrier. -/
public theorem internalBij_refl (M : TransZFModel.{u}) {a : ZFSet.{u}}
    (ha : a ∈ M.carrier) : InternalBij M a a := by
  refine ⟨ZFSet.pairSep (fun x y => x = y) a a, ⟨pairSep_mem M ha ha _, ?_⟩, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro z hz
      rw [ZFSet.mem_pairSep] at hz
      obtain ⟨x, hx, y, hy, he, hxy⟩ := hz
      rw [he]
      exact ZFSet.pair_mem_prod.mpr ⟨hx, hxy ▸ hy⟩
    · intro z hz
      refine ⟨z, (mem_pairSep_id).mpr ⟨rfl, hz⟩, ?_⟩
      intro w hw
      exact ((mem_pairSep_id).mp hw).1.symm
  · intro y hy
    exact ⟨y, hy, (mem_pairSep_id).mpr ⟨rfl, hy⟩⟩
  · intro x₁ h₁ x₂ h₂ y hpair₁ hpair₂
    exact ((mem_pairSep_id).mp hpair₁).1.trans ((mem_pairSep_id).mp hpair₂).1.symm

/-- `ω` è in biezione interna con sé stesso (identità). -/
public theorem internalBij_omega (M : TransZFModel.{u}) : InternalBij M ZFSet.omega ZFSet.omega :=
  internalBij_refl M M.omega_mem

-- ============================================================
-- Ordinali interni e `ω₁^M`
-- ============================================================

/-- Ordinale di von Neumann: insieme transitivo i cui elementi sono transitivi. -/
public def IsOrdinal (x : ZFSet.{u}) : Prop :=
  (∀ y : ZFSet.{u}, y ∈ x → y ⊆ x) ∧
    (∀ y : ZFSet.{u}, y ∈ x → ∀ z : ZFSet.{u}, z ∈ y → z ⊆ y)

/-- Ordinale che appartiene al modello. -/
@[expose] public def IsInternalOrdinal (M : TransZFModel.{u}) (x : ZFSet.{u}) : Prop :=
  x ∈ M.carrier ∧ IsOrdinal x

/-- **`ω₁^M`**: il minimo ordinale del modello che non è in biezione interna con `ω`.

Formulazione mediante la caratterizzazione (invece di una scelta): `w` è un
ordinale non numerabile internamente, e ogni ordinale interno non numerabile
contiene `w`. -/
@[expose] public def IsInternalOmega1 (M : TransZFModel.{u}) (w : ZFSet.{u}) : Prop :=
  IsInternalOrdinal M w ∧ ¬ InternalBij M ZFSet.omega w ∧
    ∀ y : ZFSet.{u}, IsInternalOrdinal M y → ¬ InternalBij M ZFSet.omega y → w ⊆ y

/-- **Unicità di `ω₁^M`** (per antisimmetria di `⊆`). -/
public theorem internalOmega1_unique {M : TransZFModel.{u}} {w₁ w₂ : ZFSet.{u}}
    (h₁ : IsInternalOmega1 M w₁) (h₂ : IsInternalOmega1 M w₂) : w₁ = w₂ := by
  have hs₁ : w₁ ⊆ w₂ := h₁.2.2 w₂ h₂.1 h₂.2.1
  have hs₂ : w₂ ⊆ w₁ := h₂.2.2 w₁ h₁.1 h₁.2.1
  exact ZFSet.ext fun z => ⟨fun hz => hs₁ hz, fun hz => hs₂ hz⟩

-- ============================================================
-- `CH_internal`: la versione interna
-- ============================================================

/-- **`CH_internal M`**: `𝒫(ω)^M` è in biezione interna con `ω₁^M`.

Nessuna cardinalità esterna compare: la proposizione è invariante sotto
qualunque ri-etichettatura esterna del carrier (cfr. `ch_internal_congr`). -/
@[expose] public def CH_internal (M : TransZFModel.{u}) : Prop :=
  ∃ w : ZFSet.{u}, IsInternalOmega1 M w ∧ InternalBij M (powersetOmegaObj M) w

/-- Caratterizzazione di `CH_internal` mediante un qualsiasi `ω₁` interno. -/
public theorem ch_internal_iff_bij {M : TransZFModel.{u}} {w : ZFSet.{u}}
    (hw : IsInternalOmega1 M w) :
    CH_internal M ↔ InternalBij M (powersetOmegaObj M) w := by
  constructor
  · rintro ⟨w', hw', hbij⟩
    rwa [internalOmega1_unique hw' hw] at hbij
  · intro h
    exact ⟨w, hw, h⟩

/-- **Invarianza rispetto alla cardinalità esterna**: `CH_internal` dipende solo
dal carrier del modello, non da alcuna funzione cardinale esterna. -/
public theorem ch_internal_congr {M N : TransZFModel.{u}} (h : M.carrier = N.carrier) :
    CH_internal M ↔ CH_internal N := by
  obtain ⟨cM, tM, oM, pM, uM, sM, pwM⟩ := M
  obtain ⟨cN, tN, oN, pN, uN, sN, pwN⟩ := N
  simp only at h
  subst h
  rfl

-- ============================================================
-- La versione esterna (difettosa) e il suo confronto
-- ============================================================

/-- Cardinalità esterna di `𝒫(ω)^M`. -/
@[expose] public noncomputable def continuum_internal (M : TransZFModel.{u}) : Cardinal.{u + 1} :=
  Cardinal.mk {x : ZFSet.{u} // x ∈ powersetOmega M}

/-- **Versione esterna di CH** (mantenuta per confronto): confronta la cardinalità
*esterna* di `𝒫(ω)^M` con il cardinale *esterno* `ℵ₁`.

Su un modello transitivo numerabile `|𝒫(ω)^M| = ℵ₀`, quindi questa proposizione è
*falsa* per ragioni che non hanno nulla a che vedere con CH
(cfr. `not_ch_internal_ext_of_countable`). -/
public noncomputable def CH_internal_ext (M : TransZFModel.{u}) : Prop :=
  continuum_internal M = Cardinal.lift.{u + 1} (Cardinal.aleph (1 : Ordinal.{u}))

/-- Complessità canonica ordinale (esterna) del continuo di `M`. -/
@[expose] public noncomputable def Ccanon (M : TransZFModel.{u}) : Ordinal.{u + 1} :=
  (continuum_internal M).ord

public lemma Ccanon_mono {M N : TransZFModel.{u}} (hExt : M ↪ₜ N) :
    Ccanon M ≤ Ccanon N := by
  unfold Ccanon
  refine Cardinal.ord_le_ord.mpr ?_
  unfold continuum_internal
  exact Cardinal.mk_le_mk_of_subset fun x hx => ⟨hExt hx.1, hx.2⟩

/-- La versione esterna di CH equivale alla forma a soglia su `Ccanon`. -/
public theorem ch_internal_ext_iff_canon (M : TransZFModel.{u}) :
    CH_internal_ext M ↔
      Ccanon M = Ordinal.lift.{u + 1} ((Cardinal.aleph (1 : Ordinal.{u})).ord) := by
  unfold CH_internal_ext Ccanon
  constructor
  · intro h
    exact (congrArg Cardinal.ord h).trans
      (Cardinal.lift_ord (Cardinal.aleph (1 : Ordinal.{u}))).symm
  · intro h
    exact Cardinal.ord_injective
      (h.trans (Cardinal.lift_ord (Cardinal.aleph (1 : Ordinal.{u}))))

/-- **La versione esterna è degenere sui modelli numerabili**: se il carrier è
numerabile allora `|𝒫(ω)^M| ≤ ℵ₀ < ℵ₁`, quindi `CH_internal_ext M` è *falsa* per
una ragione che non ha nulla a che vedere con l'ipotesi del continuo.

Questo è il difetto che la definizione interna `CH_internal` elimina. -/
public theorem not_ch_internal_ext_of_countable (M : TransZFModel.{u})
    (h : M.carrier.Countable) : ¬ CH_internal_ext M := by
  intro hCH
  have hmk : continuum_internal M ≤ Cardinal.mk M.carrier := by
    unfold continuum_internal
    refine Cardinal.mk_le_of_injective
      (f := fun x : {x : ZFSet.{u} // x ∈ powersetOmega M} =>
        (⟨x.1, x.2.1⟩ : M.carrier)) ?_
    intro x y hxy
    apply Subtype.ext
    have hv := congrArg (fun z : M.carrier => (z : ZFSet.{u})) hxy
    simpa using hv
  have hnum : Cardinal.mk M.carrier ≤ Cardinal.aleph (0 : Ordinal.{u + 1}) := by
    simpa using (Cardinal.le_aleph0_iff_set_countable (s := M.carrier)).mpr h
  have hle : continuum_internal M ≤ Cardinal.aleph (0 : Ordinal.{u + 1}) := le_trans hmk hnum
  have hlt : Cardinal.aleph (0 : Ordinal.{u + 1}) < Cardinal.aleph (1 : Ordinal.{u + 1}) :=
    Cardinal.aleph_lt_aleph.mpr (by norm_num)
  have h1 : Cardinal.lift.{u + 1} (Cardinal.aleph (1 : Ordinal.{u})) =
      Cardinal.aleph (1 : Ordinal.{u + 1}) := by
    rw [Cardinal.lift_aleph]
    norm_num
  rw [hCH, h1] at hle
  exact absurd hle (not_le.mpr hlt)

/-- Aggiunta di reali tra due modelli transitivi interni. -/
@[expose] public def AddsReal (M M' : TransZFModel.{u}) : Prop :=
  ∃ r : ZFSet.{u}, r ∈ powersetOmega M' ∧ r ∉ powersetOmega M

/-- Traiettoria discreta di modelli transitivi interni. -/
public structure TransZFTrajectory : Type (u + 1) where
  model : ℕ → TransZFModel.{u}
  step_ext : ∀ n : ℕ, model n ↪ₜ model (n + 1)

public lemma ext_of_le (T : TransZFTrajectory.{u}) {m n : ℕ} (hmn : m ≤ n) :
    T.model m ↪ₜ T.model n := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    exact transExt_refl (T.model 0)
  | succ k ih =>
    by_cases hmk : m ≤ k
    · exact transExt_trans (ih hmk) (T.step_ext k)
    · have hk : m = k + 1 := by omega
      subst hk
      exact transExt_refl (T.model (k + 1))

@[expose] public def NoNewRealsFrom (T : TransZFTrajectory.{u}) (k : ℕ) : Prop :=
  ∀ n : ℕ, k ≤ n → ¬ AddsReal (T.model k) (T.model n)

public lemma powersetOmega_eq_of_noNewRealsFrom (T : TransZFTrajectory.{u}) {k n : ℕ}
    (hNoNew : NoNewRealsFrom T k) (hkn : k ≤ n) :
    powersetOmega (T.model n) = powersetOmega (T.model k) := by
  have hSub : powersetOmega (T.model k) ⊆ powersetOmega (T.model n) := by
    intro r hr
    exact ⟨ext_of_le T hkn hr.1, hr.2⟩
  have hSup : powersetOmega (T.model n) ⊆ powersetOmega (T.model k) := by
    intro r hrN
    by_contra hrNotK
    exact hNoNew n hkn ⟨r, hrN, hrNotK⟩
  exact Set.Subset.antisymm hSup hSub

public lemma continuum_internal_stabilizes_from (T : TransZFTrajectory.{u}) {k n : ℕ}
    (hNoNew : NoNewRealsFrom T k) (hkn : k ≤ n) :
    continuum_internal (T.model n) = continuum_internal (T.model k) := by
  unfold continuum_internal
  exact congrArg
    (fun s : Set ZFSet.{u} => Cardinal.mk {x : ZFSet.{u} // x ∈ s})
    (powersetOmega_eq_of_noNewRealsFrom T hNoNew hkn)

public lemma canon_stabilizes_from (T : TransZFTrajectory.{u}) {k n : ℕ}
    (hNoNew : NoNewRealsFrom T k) (hkn : k ≤ n) :
    Ccanon (T.model n) = Ccanon (T.model k) := by
  unfold Ccanon
  exact congrArg Cardinal.ord (continuum_internal_stabilizes_from T hNoNew hkn)

/-- Invarianza della versione **esterna** di CH lungo una traiettoria senza nuovi
reali. (Per la versione interna questo richiederebbe l'assolutezza delle
biezioni interne, che non è ipotizzata qui.) -/
public theorem ch_internal_ext_iff_from (T : TransZFTrajectory.{u}) {k n : ℕ}
    (hNoNew : NoNewRealsFrom T k) (hkn : k ≤ n) :
    CH_internal_ext (T.model n) ↔ CH_internal_ext (T.model k) := by
  have hCont : continuum_internal (T.model n) = continuum_internal (T.model k) :=
    continuum_internal_stabilizes_from T hNoNew hkn
  unfold CH_internal_ext
  rw [hCont]

-- ============================================================
-- Blueprint: estensioni generiche via ℙ-nomi
-- ============================================================

/-- **Blueprint di un'estensione generica `M[G]` ottenuta per ℙ-nomi.**

I campi `name_*` sono i dati della costruzione (tipo dei nomi, valutazione,
filtro generico); i campi di chiusura `omega_mem … powerset_mem` sono le
*obbligazioni* che il lemma di forcing deve scaricare. Il teorema
`GenericExtension.toTransZFModel` mostra che, una volta scaricate, `M[G]` è un
modello transitivo che estende `M`. La ricorsione sui ℙ-nomi che *costruisce*
`Name` e `val` non è formalizzata qui: questo è il blueprint, non il teorema di
forcing. -/
public structure GenericExtension (M : TransZFModel.{u}) : Type (u + 1) where
  /-- La nozione di forcing. -/
  P : ZFSet.{u}
  P_mem : P ∈ M.carrier
  /-- Il tipo dei ℙ-nomi. -/
  Name : Type u
  /-- La valutazione dei nomi nel filtro generico. -/
  val : Name → ZFSet.{u}
  /-- Il filtro generico (esterno, come insieme di condizioni). -/
  G : Set ZFSet.{u}
  G_sub : ∀ p : ZFSet.{u}, p ∈ G → p ∈ P
  /-- Il carrier di `M[G]`. -/
  carrier : Set ZFSet.{u}
  carrier_ext : M.carrier ⊆ carrier
  val_mem : ∀ τ : Name, val τ ∈ carrier
  transitive : ∀ {x y : ZFSet.{u}}, x ∈ carrier → y ∈ x → y ∈ carrier
  omega_mem : ZFSet.omega ∈ carrier
  pair_mem : ∀ {a b : ZFSet.{u}}, a ∈ carrier → b ∈ carrier → ({a, b} : ZFSet.{u}) ∈ carrier
  union_mem : ∀ {a : ZFSet.{u}}, a ∈ carrier → a.sUnion ∈ carrier
  sep_mem : ∀ {a : ZFSet.{u}} (p : ZFSet.{u} → Prop), a ∈ carrier → ZFSet.sep p a ∈ carrier
  powerset_mem : ∀ {a : ZFSet.{u}}, a ∈ carrier → ZFSet.powerset a ∈ carrier

/-- Un blueprint che scarica le obbligazioni di chiusura produce un modello
transitivo interno. -/
public def GenericExtension.toTransZFModel {M : TransZFModel.{u}} (E : GenericExtension M) :
    TransZFModel.{u} where
  carrier := E.carrier
  transitive := E.transitive
  omega_mem := E.omega_mem
  pair_mem := E.pair_mem
  union_mem := E.union_mem
  sep_mem := E.sep_mem
  powerset_mem := E.powerset_mem

/-- `M[G]` estende `M`. -/
public theorem GenericExtension.ext_toModel {M : TransZFModel.{u}} (E : GenericExtension M) :
    M ↪ₜ E.toTransZFModel := E.carrier_ext

end TransZFStabilizationAndCanon

public section

namespace Step2_WeylChirality

open Matrix Complex

/-- Explicit chiral basis vector `(1, i)` in `Fin 2 → ℂ`. -/
public def psiPlus : Fin 2 → ℂ := ![(1 : ℂ), Complex.I]

/-- Explicit chiral basis vector `(1, -i)` in `Fin 2 → ℂ`. -/
public def psiMinus : Fin 2 → ℂ := ![(1 : ℂ), -Complex.I]

/-- `psiPlus` is an eigenvector of `chiCL = -sigmaY` with eigenvalue `-1`. -/
public theorem chiCL_mulVec_psiPlus :
    chiCL.mulVec psiPlus = (-1 : ℂ) • psiPlus := by
  rw [chiCL_eq_neg_sigmaY]
  ext i
  fin_cases i <;>
    simp [psiPlus, sigmaY, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `psiMinus` is an eigenvector of `chiCL = -sigmaY` with eigenvalue `1`. -/
public theorem chiCL_mulVec_psiMinus :
    chiCL.mulVec psiMinus = (1 : ℂ) • psiMinus := by
  rw [chiCL_eq_neg_sigmaY]
  ext i
  fin_cases i <;>
    simp [psiMinus, sigmaY, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end Step2_WeylChirality

namespace Step5_ChiralBridge

open Matrix Complex Step2_WeylChirality

/-- `psiPlus` is an eigenvector of the chiral Hamiltonian `H ε s` with eigenvalue
`ε * s`. -/
public theorem H_mulVec_psiPlus (ε s : ℝ) :
    H ε s *ᵥ psiPlus = ((ε : ℂ) * (s : ℂ)) • psiPlus := by
  rw [H, Matrix.smul_mulVec, chiCL_mulVec_psiPlus, smul_smul]
  congr 1
  ring

/-- `psiMinus` is an eigenvector of the chiral Hamiltonian `H ε s` with eigenvalue
`-ε * s`. -/
public theorem H_mulVec_psiMinus (ε s : ℝ) :
    H ε s *ᵥ psiMinus = (-((ε : ℂ) * (s : ℂ))) • psiMinus := by
  rw [H, Matrix.smul_mulVec, chiCL_mulVec_psiMinus, smul_smul]
  congr 1
  ring

end Step5_ChiralBridge

end
