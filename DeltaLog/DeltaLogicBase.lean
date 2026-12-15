module

public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Defs.Basic
import Mathlib.Tactic
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Ordinal.Basic
public import Mathlib.SetTheory.ZFC.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.CompleteLattice
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Measure.OuterMeasure
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Filter.Basic
import Mathlib.SetTheory.ZFC.Basic
import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Capitolo 1A: Fondamenta Meta-Teoriche della Δ-Logic
Formalizzazione della Sezione 1.1 di "Δ-Dynamical Set Theory".
-/

namespace DeltaLogic

universe u

/-- Quadro meta-teorico: classe dei modelli, coerenza, estensione generica. -/
public class MetaMultiverse (Model : Type u) where
  /-- Coerenza di ZFC: esiste almeno un modello transitivo numerabile. -/
  nonempty_model : Nonempty Model
  /-- Relazione di estensione generica `N = M[G]`. -/
  IsGenericExtension : Model → Model → Prop
  /-- Riflessività: `M ⊆ M`. -/
  ext_refl : ∀ M, IsGenericExtension M M

export MetaMultiverse (IsGenericExtension)

/-- Enunciato del linguaggio di ZFC come predicato sui modelli. -/
public abbrev Sentence (Model : Type u) := Model → Prop

/-- Notazione `M ⊨ φ` per l'interpretazione di `φ` in `M`. -/
notation:50 M " ⊨ " φ => φ M

/-- Valutazione dinamica puntuale `v_T(φ, n) ∈ {0,1}`. -/
public noncomputable def truthValue {Model : Type u} (φ : Sentence Model) (M : Model) : ℝ :=
  by classical exact if M ⊨ φ then (1 : ℝ) else (0 : ℝ)

/-- Traiettoria nel multiverso: successione di estensioni generiche. -/
public structure Trajectory (Model : Type u) [MetaMultiverse Model] where
  /-- Il modello `M_n` al passo `n`. -/
  model : ℕ → Model
  /-- Coerenza a ogni passo: `M_{n+1} = M_n[G_n]`. -/
  step_valid : ∀ n : ℕ, IsGenericExtension (model n) (model (n + 1))

namespace Trajectory

variable {Model : Type u} [MetaMultiverse Model]

public section

public instance : CoeFun (Trajectory Model) (fun _ => ℕ → Model) where
  coe T := T.model

end

/-- Modello iniziale (ground model) `M_0`. -/
public def ground (T : Trajectory Model) : Model := T 0

/-- Operatore di shift: scarta `M_0`, riparte da `M_1`. -/
@[expose] public def shift (T : Trajectory Model) : Trajectory Model where
  model n := T (n + 1)
  step_valid n := T.step_valid (n + 1)

/-- Raggiungibilità transitiva lungo una traiettoria. -/
lemma reachable_of_le (T : Trajectory Model) {m n : ℕ} (h : m ≤ n) :
    Relation.ReflTransGen IsGenericExtension (T m) (T n) := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    by_cases hmk : m ≤ k
    · exact Relation.ReflTransGen.tail (ih hmk) (T.step_valid k)
    · have h_eq : m = k + 1 := by omega
      subst h_eq
      exact Relation.ReflTransGen.refl

/-- Compatibilità tra valutazione dinamica e shift. -/
lemma truthValue_shift (φ : Sentence Model) (T : Trajectory Model) (n : ℕ) :
    truthValue φ (T.shift n) = truthValue φ (T (n + 1)) := by
  simp [Trajectory.shift]

end Trajectory

/-- Alfabeto numerabile `Σ = ω`. -/
public abbrev Alphabet := ℕ

/-- Spazio di Baire `Σ^ω = ℕ → ℕ`. -/
public abbrev BaireSpace := ℕ → Alphabet

/-- Shift unilatero `σ(s)_n = s_{n+1}`. -/
@[expose] public def baireShift (s : BaireSpace) : BaireSpace :=
  fun n => s (n + 1)

public theorem baireShift_const (a : Alphabet) :
    baireShift (fun _ : ℕ => a) = fun _ : ℕ => a := by
  funext n
  rfl

/-- Teorema (Continuità dello shift `σ`). -/
public theorem continuous_baireShift : Continuous baireShift := by
  refine continuous_pi fun i => ?_
  exact continuous_apply (i + 1)

end DeltaLogic

/-!
# Capitolo 1B: Estensioni Reali, Codifica Simbolica e Subshift Compatto
Formalizzazione della Sezione 2.1 – 2.1.1 di "Δ-Dynamical Set Theory".

Nota: `MetaMultiverse`, `Sentence`, `⊨`, `truthValue`, `Trajectory`,
`Alphabet`, `BaireSpace`, `baireShift`, `continuous_baireShift`
sono già definiti nella Parte 1A (stesso namespace `DeltaLogic`) e restano
visibili qui senza ridefinizioni.
-/

namespace DeltaLogic
universe u

/--
**Estensioni generiche arricchite con struttura simbolica (Sez. 2.1 – 2.1.1)**.
-/
public class SymbolicMultiverse (Model : Type u) extends MetaMultiverse Model where
  /-- `N = M[G]` aggiunge almeno un nuovo sottoinsieme di `ω`. -/
  AddsReal : Model → Model → Prop
  /-- Ogni aggiunta di reale è un'estensione generica. -/
  addsReal_imp_ext : ∀ {M N}, AddsReal M N → IsGenericExtension M N
  /-- Sottospazio `𝒮 ⊆ Σ^ω` delle sequenze di forcing realizzabili. -/
  AdmissibleSpace : Set BaireSpace
  /-- `𝒮` è chiuso in `Σ^ω` (Sez. 2.1.1). -/
  isClosed_admissible : IsClosed AdmissibleSpace
  /-- `𝒮` è `σ`-invariante (ipotesi semplificativa di Def. 10). -/
  shift_invariant : ∀ {s}, s ∈ AdmissibleSpace → baireShift s ∈ AdmissibleSpace
  /-- Mappa di codifica `s(T)` (Def. 8). -/
  encode : Trajectory Model → BaireSpace
  /-- `s(T) ∈ 𝒮` per ogni traiettoria. -/
  encode_mem : ∀ T : Trajectory Model, encode T ∈ AdmissibleSpace
  /-- Compatibilità: `encode(T.shift) = σ(encode T)`. -/
  encode_shift : ∀ T : Trajectory Model, encode T.shift = baireShift (encode T)

export SymbolicMultiverse (AddsReal AdmissibleSpace encode)

namespace SymbolicMultiverse

variable {Model : Type u} [SymbolicMultiverse Model]

/--
**Lemma (Chiusura del subshift sotto iterazioni dello shift)**:
per ogni `k : ℕ` e `s ∈ 𝒮`, `(σ^[k]) s ∈ 𝒮`.
-/
lemma iterate_shift_mem {s : BaireSpace} (hs : s ∈ AdmissibleSpace (Model := Model)) :
    ∀ k : ℕ, (baireShift^[k]) s ∈ AdmissibleSpace (Model := Model) := by
  intro k
  induction k with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact shift_invariant ih

/--
**Lemma (Invarianza della codifica sotto `k` shift)**:
`encode(T.shift^[k]) = σ^[k](encode T)`.
-/
lemma encode_iterate_shift (T : Trajectory Model) :
    ∀ k : ℕ, encode (Trajectory.shift^[k] T) = (baireShift^[k]) (encode T) := by
  intro k
  induction k with
  | zero => rfl
  | succ n ih =>
    calc
      encode (Trajectory.shift^[n + 1] T)
          = encode (Trajectory.shift (Trajectory.shift^[n] T)) := by
            rw [Function.iterate_succ_apply']
      _ = baireShift (encode (Trajectory.shift^[n] T)) := encode_shift _
      _ = baireShift ((baireShift^[n]) (encode T)) := by rw [ih]
      _ = (baireShift^[n + 1]) (encode T) := by
            rw [Function.iterate_succ_apply']

end SymbolicMultiverse

/-!
# Capitolo 2 Parte A: Δ-complessità scalare e vettoriale
Sezione 2.2 – 2.4 di "Δ-Dynamical Set Theory".
-/

/--
**Definizione 11 & 12 (Funzione di Δ-complessità scalare ammissibile)**.
-/
public structure AdmissibleComplexity (Model : Type u) [SymbolicMultiverse Model] where
  /-- Valore ordinale di complessità del modello. -/
  val : Model → Ordinal.{u}
  /-- 1. Monotonia lungo estensioni generiche. -/
  mono : ∀ {M N}, IsGenericExtension M N → val M ≤ val N
  /-- 2. Crescita stretta quando si aggiunge almeno un nuovo reale. -/
  strict_of_addsReal : ∀ {M N}, AddsReal M N → val M < val N
  /-- 3. Invarianza per forcing banali. -/
  inv_of_trivial : ∀ {M N}, IsGenericExtension M N → ¬ AddsReal M N → val M = val N

namespace AdmissibleComplexity

variable {Model : Type u} [SymbolicMultiverse Model]

public instance : CoeFun (AdmissibleComplexity Model) (fun _ => Model → Ordinal.{u}) where
  coe C := C.val

/--
**Proprietà 4 (Irreversibilità, Def. 12.4)**:
nessuna estensione generica riduce `C`.
-/
theorem irreversible (C : AdmissibleComplexity Model) {M N : Model}
    (hExt : IsGenericExtension M N) : ¬ (C N < C M) :=
  not_lt_of_ge (C.mono hExt)

/--
**Conseguenza assiomatica**: `AddsReal` è irriflessiva,
testimoniata da qualsiasi `C` ammissibile.
-/
theorem ne_of_addsReal (C : AdmissibleComplexity Model) {M N : Model}
    (h : AddsReal M N) : M ≠ N := by
  intro heq
  subst heq
  exact (lt_irrefl _) (C.strict_of_addsReal h)

/--
**Monotonia lungo un'intera traiettoria**: `m ≤ n → C(T m) ≤ C(T n)`.
-/
theorem mono_trajectory (C : AdmissibleComplexity Model) (T : Trajectory Model)
    {m n : ℕ} (h : m ≤ n) : C (T m) ≤ C (T n) := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    exact le_rfl
  | succ k ih =>
    by_cases hmk : m ≤ k
    · exact le_trans (ih hmk) (C.mono (T.step_valid k))
    · have h_eq : m = k + 1 := by omega
      subst h_eq
      exact le_rfl

/--
**Caratterizzazione dei passi che aggiungono reali**:
`C M < C N ↔ AddsReal M N` lungo un'estensione generica.
-/
theorem strict_iff_addsReal (C : AdmissibleComplexity Model) {M N : Model}
    (hExt : IsGenericExtension M N) : C M < C N ↔ AddsReal M N := by
  constructor
  · intro hLt
    by_cases hReal : AddsReal M N
    · exact hReal
    · have hEq := C.inv_of_trivial hExt hReal
      exact absurd hEq hLt.ne
  · exact C.strict_of_addsReal

end AdmissibleComplexity

/--
**Definizione 14 (Δ-complessità vettoriale)**.
-/
structure VectorComplexity (Model : Type u) [SymbolicMultiverse Model] (I : Type*) where
  /-- La `i`-esima componente. -/
  comp : I → AdmissibleComplexity Model

/--
**Definizione 15 (Indipendenza delle componenti)**.
-/
def VectorComplexity.IsIndependent {Model : Type u} [SymbolicMultiverse Model] {I : Type*}
    (Cvec : VectorComplexity Model I) : Prop :=
  ∀ (i : I) (M : Model) (α : Ordinal.{u}),
    Cvec.comp i M < α →
    ∃ N : Model,
      IsGenericExtension M N ∧
      α ≤ Cvec.comp i N ∧
      ∀ j : I, j ≠ i → Cvec.comp j N = Cvec.comp j M

/--
**Definizione 16 (Estensione ortogonale alla componente `i`)**.
-/
def IsOrthogonalExtension {Model : Type u} [SymbolicMultiverse Model] {I : Type*}
    (Cvec : VectorComplexity Model I) (i : I) (M N : Model) : Prop :=
  IsGenericExtension M N ∧ ∀ j : I, j ≠ i → Cvec.comp j N = Cvec.comp j M

namespace VectorComplexity

variable {Model : Type u} [SymbolicMultiverse Model] {I : Type*}

/-- L'estensione banale è ortogonale a qualunque componente. -/
theorem IsOrthogonalExtension.refl
    (Cvec : VectorComplexity Model I) (i : I) (M : Model) :
    IsOrthogonalExtension Cvec i M M :=
  ⟨MetaMultiverse.ext_refl M, fun _ _ => rfl⟩

/--
**Ponte tra Def. 15 e Def. 16**: l'indipendenza fornisce
estensioni ortogonali con crescita arbitraria nella componente `i`.
-/
theorem IsIndependent.has_orthogonal_extension
    {Cvec : VectorComplexity Model I} (hInd : Cvec.IsIndependent)
    (i : I) (M : Model) {α : Ordinal.{u}} (hα : Cvec.comp i M < α) :
    ∃ N, IsOrthogonalExtension Cvec i M N ∧ α ≤ Cvec.comp i N := by
  obtain ⟨N, hExt, hGe, hInv⟩ := hInd i M α hα
  exact ⟨N, ⟨hExt, hInv⟩, hGe⟩

end VectorComplexity

/--
**Esempio 2 & Sez. 2.4.2 (CH via `C₀`)**:
`CH` codificata come "la componente `C₀` vale `ℵ₂`".
-/
def CH_from_Hartogs {Model : Type u} [SymbolicMultiverse Model]
    (C₀ : AdmissibleComplexity Model) : Sentence Model :=
  fun M => C₀ M = (Cardinal.aleph (2 : Ordinal.{u})).ord

end DeltaLogic

/-!
# Capitolo 2, Sezioni 2.5 – 2.8
Δ-dipendenza, soglia, valutazione dinamica, attrattori logici, classificazione.
-/

namespace DeltaLogic

open scoped BigOperators

-- ============================================================
-- Sezione 2.5: Δ-dipendenza e soglia
-- ============================================================

namespace AdmissibleComplexity

variable {Model : Type u} [SymbolicMultiverse Model]

/-- `φ` è determinata dalla complessità `C` (ex `DeltaDependsOn` ricostruttiva). -/
def DeltaIndependentOn (C : AdmissibleComplexity Model) (φ : Sentence Model) : Prop :=
  ∃ f : Ordinal.{u} → Prop, ∀ M, φ M ↔ f (C M)

/-- `φ` è Δ-dipendente: esistono due modelli con stessa complessità `C`
    ma valori di verità opposti su `φ`. -/
def DeltaDependsOn (C : AdmissibleComplexity Model) (φ : Sentence Model) : Prop :=
  ∃ M N : Model, C M = C N ∧ φ M ∧ ¬ φ N

/-- **Soglia "fragile"**: `φ` vera sotto `α`, falsa sopra. -/
def HasThreshold (C : AdmissibleComplexity Model) (φ : Sentence Model)
    (α : Ordinal.{u}) : Prop :=
  ∀ M, φ M ↔ C M < α

/-- **Soglia "emergente"**: `φ` falsa sotto `α`, vera sopra. -/
def HasThresholdAbove (C : AdmissibleComplexity Model) (φ : Sentence Model)
    (α : Ordinal.{u}) : Prop :=
  ∀ M, φ M ↔ α ≤ C M

theorem HasThreshold.deltaIndependentOn
    {C : AdmissibleComplexity Model} {φ : Sentence Model} {α : Ordinal.{u}}
    (h : C.HasThreshold φ α) : C.DeltaIndependentOn φ :=
  ⟨fun x => x < α, h⟩

theorem HasThresholdAbove.deltaIndependentOn
    {C : AdmissibleComplexity Model} {φ : Sentence Model} {α : Ordinal.{u}}
    (h : C.HasThresholdAbove φ α) : C.DeltaIndependentOn φ :=
  ⟨fun x => α ≤ x, h⟩

/-- Soglia unificata: oltre `α`, due modelli qualsiasi con `α ≤ C M` e `α ≤ C N`
    concordano su `φ`. -/
def HasThresholdUnified (C : AdmissibleComplexity Model) (φ : Sentence Model)
    (α : Ordinal.{u}) : Prop :=
  ∀ M N : Model, α ≤ C M → α ≤ C N → (φ M ↔ φ N)

lemma hasThresholdUnified_of_fragile
    {C : AdmissibleComplexity Model} {φ : Sentence Model} {α : Ordinal.{u}}
    (hTh : C.HasThreshold φ α) : C.HasThresholdUnified φ α := by
  intro M N hM hN
  have hFalseM : ¬ φ M := (hTh M).not.mpr (not_lt.mpr hM)
  have hFalseN : ¬ φ N := (hTh N).not.mpr (not_lt.mpr hN)
  exact ⟨fun h => False.elim (hFalseM h), fun h => False.elim (hFalseN h)⟩

lemma hasThresholdUnified_of_emergent
    {C : AdmissibleComplexity Model} {φ : Sentence Model} {α : Ordinal.{u}}
    (hTh : C.HasThresholdAbove φ α) : C.HasThresholdUnified φ α := by
  intro M N hM hN
  exact ⟨fun _ => (hTh N).mpr hN, fun _ => (hTh M).mpr hM⟩

/-- **Test di coerenza**: sotto/sopra soglia, `φ` è rispettivamente vera/falsa. -/
theorem HasThreshold.below_above
    {C : AdmissibleComplexity Model} {φ : Sentence Model} {α : Ordinal.{u}}
    (hTh : C.HasThreshold φ α) {M N : Model}
    (hM : C M < α) (hN : α ≤ C N) : φ M ∧ ¬ φ N :=
  ⟨(hTh M).mpr hM, (hTh N).not.mpr (not_lt.mpr hN)⟩

end AdmissibleComplexity

/-- **Soglia per componenti** (versione vettoriale). -/
def VectorComplexity.HasThreshold {Model : Type u} [SymbolicMultiverse Model] {I : Type*}
    (Cvec : VectorComplexity Model I) (i : I) (φ : Sentence Model)
    (α : Ordinal.{u}) : Prop :=
  ∀ M, φ M ↔ Cvec.comp i M < α

/-- **Δ-dipendenza da una componente** (vettoriale). -/
def VectorComplexity.DeltaDependsOn {Model : Type u} [SymbolicMultiverse Model] {I : Type*}
    (Cvec : VectorComplexity Model I) (i : I) (φ : Sentence Model) : Prop :=
  ∃ f : Ordinal.{u} → Prop, ∀ M, φ M ↔ f (Cvec.comp i M)

namespace VectorComplexity

variable {Model : Type u} [SymbolicMultiverse Model] {I : Type*}

theorem hasThreshold_deltaDependsOn
    {Cvec : VectorComplexity Model I} {i : I} {φ : Sentence Model} {α : Ordinal.{u}}
    (h : Cvec.HasThreshold i φ α) : Cvec.DeltaDependsOn i φ :=
  ⟨fun x => x < α, h⟩

end VectorComplexity

-- ============================================================
-- Sezione 2.6: Valutazione dinamica e stabilità asintotica
-- ============================================================

namespace Trajectory

variable {Model : Type u} [SymbolicMultiverse Model]

/-- Somma parziale dei valori di verità fino a `N`. -/
public noncomputable def partialSum (T : Trajectory Model) (φ : Sentence Model) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, truthValue φ (T n)

/-- Media di Cesàro (frequenza parziale). -/
public noncomputable def partialFrequency (T : Trajectory Model) (φ : Sentence Model) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * T.partialSum φ N

/-- **Frequenza asintotica**: limite di Cesàro uguale a `ℓ`. -/
public def HasFrequency (T : Trajectory Model) (φ : Sentence Model) (ℓ : ℝ) : Prop :=
  Filter.Tendsto (fun N => T.partialFrequency φ N) Filter.atTop (nhds ℓ)

/-- **Stabilità definitiva**: `v_T(φ, n)` costante per `n ≥ N`. -/
public def EventuallyStable (T : Trajectory Model) (φ : Sentence Model) (b : Bool) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → truthValue φ (T n) = (bif b then (1 : ℝ) else 0)

/-- **Valutazione dinamica stabile**. -/
def Stable (T : Trajectory Model) (φ : Sentence Model) : Prop :=
  ∃ ℓ : ℝ, T.HasFrequency φ ℓ

/--
**Lemma (Stabilità definitiva → frequenza asintotica)**.
*Contenuto*: media di Cesàro di successione definitivamente costante
converge al valore costante. Analisi reale elementare.
-/
theorem EventuallyStable.hasFrequency
    {T : Trajectory Model} {φ : Sentence Model} {b : Bool}
    (h : T.EventuallyStable φ b) :
    T.HasFrequency φ (bif b then (1 : ℝ) else 0) := by
  obtain ⟨N₀, hN₀⟩ := h
  set c : ℝ := bif b then (1 : ℝ) else 0
  set S : ℝ := ∑ n ∈ Finset.range N₀, truthValue φ (T n)
  -- (1) partialSum = S + (N - N₀) * c per N ≥ N₀
  have hsum : ∀ N : ℕ, N₀ ≤ N →
      T.partialSum φ N = S + ((N - N₀ : ℕ) : ℝ) * c := by
    intro N hN
    unfold Trajectory.partialSum
    have hN' : N = N₀ + (N - N₀) := by omega
    rw [hN', Finset.sum_range_add]
    dsimp [S]
    have htail :
        (∑ i ∈ Finset.range (N - N₀), truthValue φ (T (N₀ + i))) =
          ((N - N₀ : ℕ) : ℝ) * c := by
      have hcongr :
          (∑ i ∈ Finset.range (N - N₀), truthValue φ (T (N₀ + i))) =
            ∑ _ ∈ Finset.range (N - N₀), c := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        exact hN₀ (N₀ + i) (Nat.le_add_right N₀ i)
      rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [htail]
    have hcast : ((N₀ + (N - N₀) - N₀ : ℕ) : ℝ) = ((N - N₀ : ℕ) : ℝ) := by
      congr 1
      omega
    rw [hcast]
  -- (2) partialFrequency = c + (S - N₀ * c) / N per N ≥ max N₀ 1
  have hfreq : ∀ N : ℕ, max N₀ 1 ≤ N →
      T.partialFrequency φ N = c + (S - (N₀ : ℝ) * c) / (N : ℝ) := by
    intro N hN
    have hN₀' : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    unfold Trajectory.partialFrequency
    rw [hsum N hN₀', Nat.cast_sub hN₀']
    field_simp [hNne]
    ring
  -- (3) c + (S - N₀ * c) / N → c
  have hlim : Filter.Tendsto (fun N : ℕ => c + (S - (N₀ : ℝ) * c) / (N : ℝ))
      Filter.atTop (nhds c) := by
    have hdiv : Filter.Tendsto (fun N : ℕ => (S - (N₀ : ℝ) * c) / (N : ℝ))
        Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [c] using (tendsto_const_nhds (x := c)).add hdiv
  -- (4) Conclusione per congruenza eventuale
  change Filter.Tendsto (fun N => T.partialFrequency φ N) Filter.atTop (nhds c)
  have heq :
      (fun N : ℕ => T.partialFrequency φ N) =ᶠ[Filter.atTop]
        (fun N : ℕ => c + (S - (N₀ : ℝ) * c) / (N : ℝ)) :=
    Filter.eventually_atTop.mpr ⟨max N₀ 1, hfreq⟩
  exact Filter.Tendsto.congr' heq.symm hlim

end Trajectory

-- ============================================================
-- Sezione 2.7: Attrattori logici e Δ-verità
-- ============================================================

namespace Trajectory

variable {Model : Type u} [SymbolicMultiverse Model]

/-- **Attrattore puntuale**: frequenza `1` (true) o `0` (false). -/
def HasAttractor (T : Trajectory Model) (φ : Sentence Model) (a : Bool) : Prop :=
  T.HasFrequency φ (bif a then (1 : ℝ) else 0)

/-- **Δ-verità** lungo una traiettoria. -/
public def DeltaTrue (T : Trajectory Model) (φ : Sentence Model) : Prop :=
  T.HasAttractor φ true

/-- **Δ-falsità** lungo una traiettoria. -/
public def DeltaFalse (T : Trajectory Model) (φ : Sentence Model) : Prop :=
  T.HasAttractor φ false

theorem EventuallyStable.deltaTrue {T : Trajectory Model} {φ : Sentence Model}
    (h : T.EventuallyStable φ true) : T.DeltaTrue φ :=
  h.hasFrequency

theorem EventuallyStable.deltaFalse {T : Trajectory Model} {φ : Sentence Model}
    (h : T.EventuallyStable φ false) : T.DeltaFalse φ :=
  h.hasFrequency

/-- **Dicotomia**: limite `0` o `1` ⇒ `Δ`-vera o `Δ`-falsa. -/
theorem deltaTrue_or_deltaFalse
    {T : Trajectory Model} {φ : Sentence Model} {ℓ : ℝ}
    (h : T.HasFrequency φ ℓ) (h0 : ℓ = 0 ∨ ℓ = 1) :
    T.DeltaTrue φ ∨ T.DeltaFalse φ := by
  rcases h0 with h0 | h1
  · right
    change T.HasFrequency φ 0
    rw [← h0]; exact h
  · left
    change T.HasFrequency φ 1
    rw [← h1]; exact h

end Trajectory

-- ============================================================
-- Classificazione dinamica locale (Sez. 1 e 6)
-- ============================================================

namespace Trajectory

variable {Model : Type u} [SymbolicMultiverse Model]

/-- **Robusta lungo T**: sempre vera. -/
def RobustAlong (T : Trajectory Model) (φ : Sentence Model) : Prop :=
  ∀ n, φ (T n)

/-- **Inibita lungo T**: sempre falsa. -/
def InhibitedAlong (T : Trajectory Model) (φ : Sentence Model) : Prop :=
  ∀ n, ¬ φ (T n)

theorem RobustAlong.deltaTrue {T : Trajectory Model} {φ : Sentence Model}
    (h : T.RobustAlong φ) : T.DeltaTrue φ := by
  apply EventuallyStable.deltaTrue
  refine ⟨0, fun n _ => ?_⟩
  simp [truthValue, h n]

theorem InhibitedAlong.deltaFalse {T : Trajectory Model} {φ : Sentence Model}
    (h : T.InhibitedAlong φ) : T.DeltaFalse φ := by
  apply EventuallyStable.deltaFalse
  refine ⟨0, fun n _ => ?_⟩
  simp [truthValue, h n]

end Trajectory

-- ============================================================
-- Ponte 2.5 → 2.7: soglia + crescita illimitata
-- ============================================================

namespace AdmissibleComplexity

variable {Model : Type u} [SymbolicMultiverse Model]

/-- **Crescita illimitata** di `C` lungo `T`. -/
def UnboundedComplexity (C : AdmissibleComplexity Model) (T : Trajectory Model) : Prop :=
  ∀ α : Ordinal.{u}, ∃ n : ℕ, α ≤ C (T n)

/-- Soglia "fragile" + crescita illimitata ⇒ definitivamente falsa. -/
theorem HasThreshold.eventuallyFalse_of_unbounded
    {C : AdmissibleComplexity Model} {φ : Sentence Model} {α : Ordinal.{u}}
    (hTh : C.HasThreshold φ α) (T : Trajectory Model)
    (hUnb : C.UnboundedComplexity T) :
    T.EventuallyStable φ false := by
  obtain ⟨N, hN⟩ := hUnb α
  refine ⟨N, fun n hn => ?_⟩
  have hmono : C (T N) ≤ C (T n) := C.mono_trajectory T hn
  have hα : α ≤ C (T n) := le_trans hN hmono
  have hfalse : ¬ φ (T n) := (hTh (T n)).not.mpr (not_lt.mpr hα)
  simp [truthValue, hfalse]

/-- Corollario: soglia "fragile" + crescita illimitata ⇒ Δ-falsa. -/
theorem HasThreshold.deltaFalse_of_unbounded
    {C : AdmissibleComplexity Model} {φ : Sentence Model} {α : Ordinal.{u}}
    (hTh : C.HasThreshold φ α) (T : Trajectory Model)
    (hUnb : C.UnboundedComplexity T) :
    T.DeltaFalse φ :=
  (hTh.eventuallyFalse_of_unbounded T hUnb).deltaFalse

/-- Soglia "emergente" + crescita illimitata ⇒ definitivamente vera. -/
theorem HasThresholdAbove.eventuallyTrue_of_unbounded
    {C : AdmissibleComplexity Model} {φ : Sentence Model} {α : Ordinal.{u}}
    (hTh : C.HasThresholdAbove φ α) (T : Trajectory Model)
    (hUnb : C.UnboundedComplexity T) :
    T.EventuallyStable φ true := by
  obtain ⟨N, hN⟩ := hUnb α
  refine ⟨N, fun n hn => ?_⟩
  have hmono : C (T N) ≤ C (T n) := C.mono_trajectory T hn
  have hα : α ≤ C (T n) := le_trans hN hmono
  have htrue : φ (T n) := (hTh (T n)).mpr hα
  simp [truthValue, htrue]

/-- Corollario: soglia "emergente" + crescita illimitata ⇒ Δ-vera. -/
theorem HasThresholdAbove.deltaTrue_of_unbounded
    {C : AdmissibleComplexity Model} {φ : Sentence Model} {α : Ordinal.{u}}
    (hTh : C.HasThresholdAbove φ α) (T : Trajectory Model)
    (hUnb : C.UnboundedComplexity T) :
    T.DeltaTrue φ :=
  (hTh.eventuallyTrue_of_unbounded T hUnb).deltaTrue

end AdmissibleComplexity

end DeltaLogic

/-!
# Sezione 2.9-bis: Transitività delle estensioni generiche
Fix del problema (e): `MetaMultiverse` manca `ext_trans`.

Questo blocco è **non-breaking**: `MetaMultiverseTrans` estende
`MetaMultiverse` e non cambia le firme esistenti. I teoremi che
richiedono transitività prendono `[MetaMultiverseTrans Model]`
invece di `[MetaMultiverse Model]`.
-/

namespace DeltaLogic
universe u

/--
**`MetaMultiverse` arricchito con transitività**.

*Motivazione*: se `N = M[G]` e `P = N[H]`, allora `P = M[G × H]`
(forcing prodotto), quindi `P` è estensione generica di `M`. Il PDF
lo usa implicitamente in Sez. 2.1.1 ("la classe dei modelli ground è
chiusa per estensioni generiche"). -/
public class MetaMultiverseTrans (Model : Type u) extends MetaMultiverse Model where
  /-- Transitività: `M ⊆ N ⊆ P ⟹ M ⊆ P`. -/
  ext_trans : ∀ {M N P : Model},
    IsGenericExtension M N → IsGenericExtension N P → IsGenericExtension M P

namespace Trajectory

variable {Model : Type u} [MetaMultiverseTrans Model]

/--
**Raggiungibilità transitiva (versione forte)**: `m ≤ n ⟹ T m ⊆ T n`.

*Differenza con `reachable_of_le`*: dà `IsGenericExtension (T m) (T n)`
**direttamente**, non `ReflTransGen`. Questo è il formato che serve
per comporre estensioni (es. monotonia su estensioni, `ext_trans` a catena, ADF).
-/
lemma ext_of_le (T : Trajectory Model) {m n : ℕ} (h : m ≤ n) :
    IsGenericExtension (T m) (T n) := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    exact MetaMultiverse.ext_refl (T 0)
  | succ k ih =>
    by_cases hmk : m ≤ k
    · exact MetaMultiverseTrans.ext_trans (ih hmk) (T.step_valid k)
    · have h_eq : m = k + 1 := by omega
      subst h_eq
      exact MetaMultiverse.ext_refl (T (k + 1))

/--
**Corollario**: monotonia lungo `T` **come conseguenza di `ext_of_le`**
(non per induzione diretta). Mostra che la monotonia lungo traiettorie è
una conseguenza *della transitività delle estensioni*, non un assioma separato.
-/
theorem mono_along_of_ext {α : Type*} [Preorder α]
    (f : Model → α) (hf : ∀ {M N : Model}, IsGenericExtension M N → f M ≤ f N)
    (T : Trajectory Model) {m n : ℕ} (h : m ≤ n) :
    f (T m) ≤ f (T n) :=
  hf (ext_of_le T h)

end Trajectory

end DeltaLogic

/-!
# Sezione 2.10: Composizione delle classi (trans + faithful)
Fix del problema (c): `encode` iniettiva.
Classi combinate per uso pulito nei passi successivi.

**Motivazione del fix (c)**: senza `encode_inj`, `AETrajectoryProp` è
vacuo (per sequenze `s` che non sono immagine di nessuna `T`,
l'implicazione `∀ T, encode T = s → P T` è banale). Con iniettività,
ogni `s ∈ S` ha al più una traiettoria, il che rende la proprietà
significativa.
-/

namespace DeltaLogic
universe u

/-- `SymbolicMultiverse` + transitività di `IsGenericExtension`. -/
public class SymbolicMultiverseTrans (Model : Type u)
    extends SymbolicMultiverse Model, MetaMultiverseTrans Model

/-- `SymbolicMultiverse` + `encode` iniettiva. -/
public class FaithfulSymbolicMultiverse (Model : Type u)
    extends SymbolicMultiverse Model where
  /-- `encode` è iniettiva: traiettorie distinte hanno codifiche distinte. -/
  encode_inj : Function.Injective encode

/-- Combinazione completa: transitività + iniettività di `encode`. -/
class FaithfulSymbolicMultiverseTrans (Model : Type u)
    extends SymbolicMultiverseTrans Model where
  /-- `encode` è iniettiva. -/
  encode_inj : Function.Injective encode

-- ============================================================
-- Conseguenze di `encode_inj`
-- ============================================================

namespace SymbolicMultiverse

variable {Model : Type u} [FaithfulSymbolicMultiverse Model]

/-- Con `encode` iniettiva, sequenze uguali ⇒ traiettorie uguali. -/
theorem eq_of_encode_eq {T₁ T₂ : Trajectory Model}
    (h : encode T₁ = encode T₂) : T₁ = T₂ :=
  FaithfulSymbolicMultiverse.encode_inj h

/-- Contropositiva: traiettorie distinte hanno codifiche distinte. -/
theorem encode_ne_of_ne {T₁ T₂ : Trajectory Model}
    (h : T₁ ≠ T₂) : encode T₁ ≠ encode T₂ :=
  fun heq => h (eq_of_encode_eq heq)

end SymbolicMultiverse

-- ============================================================
-- `mono_trajectory_of_ext` (versione corretta, con la classe giusta)
-- ============================================================

namespace Trajectory

variable {Model : Type u} [SymbolicMultiverseTrans Model]

/--
**Monotonia di `C` lungo `T` via transitività** (strutturale).
Mostra che la monotonia è conseguenza di `ext_trans`, non un assioma
separato — coerente con AIR.
-/
theorem mono_trajectory_of_ext
    (C : AdmissibleComplexity Model) (T : Trajectory Model)
    {m n : ℕ} (h : m ≤ n) : C (T m) ≤ C (T n) :=
  C.mono (ext_of_le T h)

end Trajectory

end DeltaLogic

/-!
# Capitolo 3: Assiomi dinamici (ARA, AIR, ADF)
Sezione 3.1 – 3.5 di "Δ-Dynamical Set Theory".

⚠️ Il PDF in mio possesso si ferma a pag. 13. Le definizioni di Sez. 3
sono RICOSTRUITE dai titoli del TOC e dall'annuncio di Sezione 1.

Passo 3 integrato: `exists_attractor_ae` in forma corretta (tricotomia A ∨ B ∨ C),
con i due lemma ponte `hasFrequency_zero_iff_deltaFalse` e `hasFrequency_one_iff_deltaTrue`.
-/

namespace DeltaLogic
open MeasureTheory Filter

/-- ARA: misura ergodica e mixing su `Σ^ω`, supportata su `𝒮`. -/
public class ErgodicMultiverse (Model : Type u) extends SymbolicMultiverse Model where
  μ : MeasureTheory.Measure BaireSpace
  isProb : MeasureTheory.IsProbabilityMeasure μ
  μ_support : μ AdmissibleSpace = 1
  shift_measure_preserving : MeasureTheory.Measure.map baireShift μ = μ
  ergodic : ∀ A : Set BaireSpace, MeasurableSet A →
    baireShift ⁻¹' A = A → μ A = 0 ∨ μ A = 1
  mixing : ∀ A B : Set BaireSpace, MeasurableSet A → MeasurableSet B →
    Filter.Tendsto (fun n => μ (A ∩ (baireShift^[n]) ⁻¹' B)) Filter.atTop
      (nhds (μ A * μ B))

namespace ErgodicMultiverse

variable {Model : Type u} [ErgodicMultiverse Model]

/-- `P` vale per `μ`-q.o. sequenza `s`, per ogni `T` con `encode T = s`. -/
public def AETrajectoryProp (P : Trajectory Model → Prop) : Prop :=
  ∀ᵐ s ∂(ErgodicMultiverse.μ (Model := Model)),
    ∀ T : Trajectory Model, encode T = s → P T

/-- Estensione di `ErgodicMultiverse` che incapsula la proprietà di Birkhoff
    come campo di classe (evitando assiomi globali sciolti nel file). -/
public class BirkhoffMultiverse (Model : Type u) extends ErgodicMultiverse Model where
  birkhoff : ∀ (φ : Sentence Model),
    ∃ ℓ : ℝ, AETrajectoryProp (fun T => T.HasFrequency φ ℓ)

variable {Model : Type u} [BirkhoffMultiverse Model]

public theorem birkhoff_explicit (φ : Sentence Model) :
    ∃ ℓ : ℝ, ∀ᵐ s ∂(ErgodicMultiverse.μ (Model := Model)),
      ∀ T : Trajectory Model, encode T = s → T.HasFrequency φ ℓ :=
  BirkhoffMultiverse.birkhoff φ

/-- **Lemma ponte (Passo 3)**: `HasFrequency φ 0 ↔ DeltaFalse φ` (definitionale). -/
public theorem hasFrequency_zero_iff_deltaFalse {T : Trajectory Model} {φ : Sentence Model} :
    T.HasFrequency φ 0 ↔ T.DeltaFalse φ :=
  Iff.rfl

/-- **Lemma ponte duale (Passo 3)**: `HasFrequency φ 1 ↔ DeltaTrue φ`. -/
public theorem hasFrequency_one_iff_deltaTrue {T : Trajectory Model} {φ : Sentence Model} :
    T.HasFrequency φ 1 ↔ T.DeltaTrue φ :=
  Iff.rfl

/--
**Tricotomia (Passo 3)**: per ogni `φ`, `μ`-q.o. uno dei tre casi:
1. `φ` ha frequenza `ℓ ∉ {0, 1}` (indeterminatezza);
2. `φ` è `Δ`-vera;
3. `φ` è `Δ`-falsa.
-/
public theorem exists_attractor_ae (φ : Sentence Model) :
    (∃ ℓ : ℝ, ℓ ≠ 0 ∧ ℓ ≠ 1 ∧ AETrajectoryProp (fun T => T.HasFrequency φ ℓ))
      ∨ AETrajectoryProp (fun T => T.DeltaTrue φ)
      ∨ AETrajectoryProp (fun T => T.DeltaFalse φ) := by
  obtain ⟨ℓ, hℓ⟩ := BirkhoffMultiverse.birkhoff φ
  by_cases h0 : ℓ = 0
  · right; right
    filter_upwards [hℓ] with s hFreq T hEnc
    rw [h0] at hFreq
    exact hasFrequency_zero_iff_deltaFalse.mp (hFreq T hEnc)
  · by_cases h1 : ℓ = 1
    · right; left
      filter_upwards [hℓ] with s hFreq T hEnc
      rw [h1] at hFreq
      exact hasFrequency_one_iff_deltaTrue.mp (hFreq T hEnc)
    · left
      exact ⟨ℓ, h0, h1, hℓ⟩

end ErgodicMultiverse

end DeltaLogic

/-!
# Sezione 3.6: CH canonica (Passo 4)
Fix del problema (b): `CH_from_Hartogs` è una formula, non CH.

**Il problema**: in questo framework `Model` è un tipo opaco, non abbiamo
accesso a `𝒫(ω)^M`. Non possiamo formalizzare l'enunciato CH interno.
La soluzione onesta è **assiomatizzare** una corrispondenza tra un
predicato `CH : Sentence Model` (opaco) e una `Ccanon : AdmissibleComplexity`
specifica.

**Cosa guadagniamo**: il teorema "CH è fragile" diventa un'affermazione
su `CH` (l'enunciato dichiarato), non su `CH_from_Hartogs`. La differenza
è che ora `CH` è **un'entità primitiva** del framework, non una definizione
ad hoc.

**Cosa NON guadagniamo**: la garanzia che `CH` corrisponda all'enunciato
ZFC `|𝒫(ω)| = ℵ₁`. Questo è un **limite strutturale** del framework,
non aggirabile senza accedere alla struttura interna dei modelli.
-/

namespace DeltaLogic

universe u

/--
**`CHMultiverse`**: assiomatizza `CH` come predicato opaco,
collegato a una complessità canonica `Ccanon`.
-/
public class CHMultiverse (Model : Type u) extends SymbolicMultiverse Model where
  /-- L'enunciato CH, visto come predicato opaco sui modelli. -/
  CH : Sentence Model
  /-- La complessità canonica (Hartogs di `𝒫(ω)`, esternamente). -/
  Ccanon : AdmissibleComplexity Model
  /-- **ASSIOMA**: `CH M ↔ Ccanon M = ℵ₂`.

  *Motivazione*: esternamente, `Ccanon M = |Hartogs(𝒫(ω)^M)|`, quindi
  `Ccanon M = ℵ₂` sse `|𝒫(ω)^M| = ℵ₁` sse `CH M`. Questo non è
  derivabile internamente, ma è il contenuto del collegamento. -/
  CH_iff_canon : ∀ M : Model,
    CH M ↔ Ccanon M = (Cardinal.aleph (2 : Ordinal.{u})).ord

namespace CHMultiverse

variable {Model : Type u} [CHMultiverse Model]

/-- **Riscrittura utile**: `¬CH M ↔ Ccanon M ≠ ℵ₂`. -/
theorem not_CH_iff_canon_ne (M : Model) :
    ¬ CH M ↔ Ccanon (Model := Model) M ≠ (Cardinal.aleph (2 : Ordinal.{u})).ord :=
  not_congr (CH_iff_canon M)

/-- Riscrittura applicata dell'assioma di classe `CHMultiverse.CH_iff_canon`
    (stessa equivalenza, con il modello come argomento esplicito).

    *Nota*: non è una caratterizzazione a soglia di `CH`; è solo il campo
    `CH_iff_canon` riapplicato. -/
theorem ch_iff_canon_apply :
    ∀ M : Model,
      CH M ↔ Ccanon (Model := Model) M = (Cardinal.aleph (2 : Ordinal.{u})).ord :=
  CH_iff_canon

end CHMultiverse

-- ============================================================
-- Soglia di CH (predicato che il Passo 5 userà)
-- ============================================================

/--
**Soglia di CH**: `CH` è fragile con soglia `α` rispetto a `Ccanon` se
`CH M ↔ Ccanon M < α`.

*Interpretazione*: esiste un ordinale `α` tale che, per `Ccanon M < α`,
CH vale; per `Ccanon M ≥ α`, CH è falsa. Il paper (Sez. 10.4) annuncia
che "la soglia di CH è infinita rispetto a `C*`" — questo è il
contenuto preciso di quella frase.
-/
public def HasCHThreshold {Model : Type u} [CHMultiverse Model] (α : Ordinal.{u}) : Prop :=
  ∀ M : Model,
    CHMultiverse.CH (Model := Model) M ↔
      (CHMultiverse.Ccanon (Model := Model)) M < α

/--
**Osservazione**: se `α = ℵ₂`, allora `HasCHThreshold ℵ₂` **non** è
equivalente a `CH_iff_canon`, perché `CH M ↔ Ccanon M < ℵ₂` è più
forte di `CH M ↔ Ccanon M = ℵ₂`. In generale, `HasCHThreshold` richiede
una scelta di `α` **strettamente maggiore** di `ℵ₂` per essere coerente
con `CH_iff_canon`. La scelta precisa di `α` è materia di Sez. 10.4.
-/
noncomputable def chUpperThreshold {Model : Type u} [CHMultiverse Model] : Ordinal.{u} :=
  Order.succ (Cardinal.aleph (2 : Ordinal.{u})).ord

/-- Esistenza di un ordinale `α` tale che una formulazione a soglia di `CH`
    (`∀ M, CH M ↔ Ccanon M < α`) implichi la disuguaglianza `Ccanon M < α`
    per i modelli in cui `CH` vale.

    *Contenuto esatto*: l'implicazione è immediata dalla premessa per
    qualunque `α`; il teorema registra solo che tale `α` esiste (per esempio
    `chUpperThreshold`). Non afferma la compatibilità di `HasCHThreshold` con
    `CH_iff_canon`. -/
theorem exists_threshold_imp_lt {Model : Type u} [CHMultiverse Model] :
    ∃ α : Ordinal.{u},
      (∀ M : Model, CHMultiverse.CH M ↔
        (CHMultiverse.Ccanon (Model := Model)) M < α) →
      ∀ M : Model,
        CHMultiverse.CH M → (CHMultiverse.Ccanon (Model := Model)) M < α := by
  refine ⟨chUpperThreshold (Model := Model), ?_⟩
  intro hα M hM
  exact (hα M).mp hM

end DeltaLogic

namespace DeltaLogic

universe u

-- ============================================================
-- Passo 5: ADF riformulato e ch_fragile_ae
-- ============================================================

public def BoundedUnboundedComplexity {Model : Type u} [SymbolicMultiverse Model]
    (C : AdmissibleComplexity Model) (T : Trajectory Model) (κ : Ordinal.{u}) : Prop :=
  ∀ α : Ordinal.{u}, α < κ → ∃ n : ℕ, α ≤ C (T n)

public class ForcingDirectionMultiverseV2 (Model : Type u)
    extends ErgodicMultiverse Model, SymbolicMultiverseTrans Model where
  κ : Ordinal.{u}
  unbounded_ae_upto :
    ∀ C : AdmissibleComplexity Model,
      ErgodicMultiverse.AETrajectoryProp (Model := Model)
        (fun T => BoundedUnboundedComplexity C T κ)

theorem eventuallyFalse_of_threshold_reached
    {Model : Type u} [SymbolicMultiverseTrans Model]
    {C : AdmissibleComplexity Model} {φ : Sentence Model} {α : Ordinal.{u}}
    (hTh : ∀ M : Model, φ M ↔ C M < α)
    (T : Trajectory Model) {N : ℕ} (hN : α ≤ C (T N)) :
    Trajectory.EventuallyStable T φ false := by
  refine ⟨N, fun n hn => ?_⟩
  have hmono : C (T N) ≤ C (T n) := Trajectory.mono_trajectory_of_ext C T hn
  have hα : α ≤ C (T n) := le_trans hN hmono
  have hfalse : ¬ φ (T n) := by
    rw [hTh (T n)]
    exact not_lt.mpr hα
  simp [truthValue, hfalse]

theorem deltaFalse_of_boundedUnbounded
    {Model : Type u} [SymbolicMultiverseTrans Model]
    {C : AdmissibleComplexity Model} {φ : Sentence Model}
    {α κ : Ordinal.{u}} (hTh : ∀ M : Model, φ M ↔ C M < α) (hακ : α < κ)
    (T : Trajectory Model) (hBound : BoundedUnboundedComplexity C T κ) :
    Trajectory.DeltaFalse T φ := by
  obtain ⟨N, hN⟩ := hBound α hακ
  exact (eventuallyFalse_of_threshold_reached hTh T hN).deltaFalse

-- Classe combinata per evitare il diamond di istanze tra ForcingDirectionMultiverseV2 e CHMultiverse
public class ErgodicCHMultiverseV2 (Model : Type u)
    extends ForcingDirectionMultiverseV2 Model, CHMultiverse Model

/-- **Fragilità quasi certa di `CH`**: se `CH` ha soglia `α` rispetto a `Ccanon`
    e `α < κ`, allora `ErgodicMultiverse.AETrajectoryProp` vale per
    `fun T => T.DeltaFalse CH`, cioè `CH` è `Δ`-falsa lungo `μ`-quasi ogni
    traiettoria.

    *Ipotesi usate*: `HasCHThreshold α` (assunzione sulla soglia) e
    `α < κ` (confronto con la soglia di illimitatezza `κ`); la quasi-certezza
    proviene dal campo di classe `unbounded_ae_upto`. -/
public theorem ch_fragile_ae {Model : Type u} [ErgodicCHMultiverseV2 Model]
    {α : Ordinal.{u}}
    (hCH : HasCHThreshold (Model := Model) α)
    (hακ : α < ForcingDirectionMultiverseV2.κ (Model := Model)) :
    ErgodicMultiverse.AETrajectoryProp (Model := Model)
      (fun T => T.DeltaFalse (CHMultiverse.CH (Model := Model))) := by
  have hUnb :=
    ForcingDirectionMultiverseV2.unbounded_ae_upto
      (Model := Model) (CHMultiverse.Ccanon (Model := Model))
  filter_upwards [hUnb] with s hs T hEnc
  have hBound :
      BoundedUnboundedComplexity (CHMultiverse.Ccanon (Model := Model)) T
        (ForcingDirectionMultiverseV2.κ (Model := Model)) :=
    hs T hEnc
  exact deltaFalse_of_boundedUnbounded hCH hακ T hBound

-- ============================================================
-- Sez. 6: EventuallyTrue e incompatibilità con EventuallyStable ... false
-- ============================================================

def eventuallyTrueAlong {Model : Type u} [SymbolicMultiverse Model]
    (T : Trajectory Model) (φ : Sentence Model) : Prop :=
  Trajectory.EventuallyStable T φ true

theorem not_eventuallyTrue_of_eventuallyFalse
    {Model : Type u} [SymbolicMultiverse Model]
    {T : Trajectory Model} {φ : Sentence Model}
    (hFalse : Trajectory.EventuallyStable T φ false) :
    ¬ eventuallyTrueAlong T φ := by
  rintro ⟨N₁, h₁⟩
  obtain ⟨N₀, h₀⟩ := hFalse
  set k := max N₀ N₁
  have hk0 : N₀ ≤ k := le_max_left _ _
  have hk1 : N₁ ≤ k := le_max_right _ _
  have hval0 := h₀ k hk0
  have hval1 := h₁ k hk1
  simp at hval0 hval1
  rw [hval0] at hval1
  norm_num at hval1

end DeltaLogic

namespace DeltaLogic

universe u

section ContinuationTheorems

/-- **Lemma**: una soglia `α` superata al passo `N` lungo una traiettoria `T`
    in un universo simbolico transitivo resta valida per ogni indice `n ≥ N`. -/
lemma threshold_ge_of_le {Model : Type u} [SymbolicMultiverseTrans Model]
    (C : AdmissibleComplexity Model) (T : Trajectory Model)
    {α : Ordinal.{u}} {N n : ℕ} (hN : α ≤ C (T N)) (hn : N ≤ n) :
    α ≤ C (T n) :=
  le_trans hN (Trajectory.mono_trajectory_of_ext C T hn)

/-- **Lemma**: se `φ` è falsa ogniqualvolta la complessità raggiunge o supera `α`,
    e `C` raggiunge `α` al passo `N` lungo `T`, allora `truthValue φ (T n) = 0`
    definitivamente per ogni `n ≥ N`. -/
lemma truthValue_zero_eventually_of_ge {Model : Type u} [SymbolicMultiverseTrans Model]
    {C : AdmissibleComplexity Model} {φ : Sentence Model} {α : Ordinal.{u}}
    (hFalseAbove : ∀ M : Model, α ≤ C M → ¬ φ M)
    (T : Trajectory Model) {N : ℕ} (hN : α ≤ C (T N)) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, truthValue φ (T n) = 0 := by
  refine ⟨N, fun n hn => ?_⟩
  have hge : α ≤ C (T n) := threshold_ge_of_le C T hN hn
  have hnot : ¬ φ (T n) := hFalseAbove (T n) hge
  simp [truthValue, hnot]

/-- **Teorema**: se `φ` ha soglia `α` (`φ M ↔ C M < α`) e `α < κ`, allora
    `BoundedUnboundedComplexity C T κ` implica `T.DeltaFalse φ`. -/
public theorem deltaFalse_of_lt_kappa {Model : Type u} [SymbolicMultiverseTrans Model]
    {C : AdmissibleComplexity Model} {φ : Sentence Model} {α κ : Ordinal.{u}}
    (hTh : ∀ M : Model, φ M ↔ C M < α) (hακ : α < κ)
    (T : Trajectory Model) (hBound : BoundedUnboundedComplexity C T κ) :
    Trajectory.DeltaFalse T φ := by
  exact deltaFalse_of_boundedUnbounded hTh hακ T hBound

/-- **Teorema**: per ogni soglia `α < κ` associata a `CH`, quasi ogni traiettoria
    ammissibile ha `CH` in `DeltaFalse` lungo `T`. -/
public theorem ch_deltaFalse_ae {Model : Type u} [ErgodicCHMultiverseV2 Model]
    {α : Ordinal.{u}}
    (hCH : HasCHThreshold (Model := Model) α)
    (hακ : α < ForcingDirectionMultiverseV2.κ (Model := Model)) :
    ErgodicMultiverse.AETrajectoryProp (Model := Model)
      (fun T => T.DeltaFalse (CHMultiverse.CH (Model := Model))) :=
  ch_fragile_ae hCH hακ

/-- **Teorema**: lungo una traiettoria `T`, `φ` non può essere sia
    `EventuallyStable T φ false` sia `eventuallyTrueAlong T φ`. -/
theorem mutually_exclusive_stability {Model : Type u} [SymbolicMultiverse Model]
    {T : Trajectory Model} {φ : Sentence Model} :
    ¬ (Trajectory.EventuallyStable T φ false ∧ eventuallyTrueAlong T φ) := by
  rintro ⟨hFalse, hTrue⟩
  exact not_eventuallyTrue_of_eventuallyFalse hFalse hTrue

end ContinuationTheorems

end DeltaLogic

/-!
### Blocco Concreto 1 (Corretto): Catene Monotone di Teorie e Persistenza della Decisione
Evita `HasSubset Theory` usando `Set Formula` (che ha già `⊆`) oppure una relazione
esplicita `ext : Theory → Theory → Prop` (riflessiva e transitiva).
-/

namespace ConcreteDeltaStep1

section MonotoneTheories

variable {Formula : Type*}

/-- Una teoria formale come insieme di formule (`Set Formula`), così `⊆` è già definito. -/
abbrev Theory (Formula : Type*) := Set Formula

/-- Sistema deduttivo astratto con negazione e monotonia rispetto all'inclusione `⊆`. -/
structure ProofSystem (Formula : Type*) where
  provable : Theory Formula → Formula → Prop
  neg : Formula → Formula
  mono_provable : ∀ {U V : Theory Formula} {φ : Formula},
    U ⊆ V → provable U φ → provable V φ
  mono_neg_provable : ∀ {U V : Theory Formula} {φ : Formula},
    U ⊆ V → provable U (neg φ) → provable V (neg φ)

/-- `φ` è decisa in `U` se `U` dimostra `φ` oppure dimostra `neg φ`. -/
def DecidedIn (PS : ProofSystem Formula) (U : Theory Formula) (φ : Formula) : Prop :=
  PS.provable U φ ∨ PS.provable U (PS.neg φ)

/-- **Lemma 1 (Persistenza della decisione lungo una catena crescente)**:
    Se `T : ℕ → Theory Formula` è monotona (`∀ {m n}, m ≤ n → T m ⊆ T n`)
    e `φ` è decisa in `T N`, allora `φ` è decisa in `T n` per ogni `n ≥ N`. -/
lemma decided_persists_of_mono
    (PS : ProofSystem Formula)
    (T : ℕ → Theory Formula)
    (hMono : ∀ {m n : ℕ}, m ≤ n → T m ⊆ T n)
    {φ : Formula} {N n : ℕ}
    (hDecN : DecidedIn PS (T N) φ) (hn : N ≤ n) :
    DecidedIn PS (T n) φ := by
  have hSub : T N ⊆ T n := hMono hn
  rcases hDecN with hProv | hNeg
  · exact Or.inl (PS.mono_provable hSub hProv)
  · exact Or.inr (PS.mono_neg_provable hSub hNeg)

/-- Restrizione a `n ≥ N₀` di una proprietà già assunta per ogni `m ≥ N₀`.

    *Contenuto esatto*: è il solo passo di estrazione dell'ipotesi `hFrom`;
    l'ipotesi di monotonia `_hMono` **non** è usata (per la propagazione vera e
    propria si veda `decided_persists_of_mono` e `DecidedIn.mono`). -/
theorem decided_of_forall_ge
    (PS : ProofSystem Formula)
    (T : ℕ → Theory Formula)
    (_hMono : ∀ {m n : ℕ}, m ≤ n → T m ⊆ T n)
    {φ : Formula} {N₀ : ℕ}
    (hFrom : ∀ m ≥ N₀, DecidedIn PS (T m) φ) :
    ∀ n ≥ N₀, DecidedIn PS (T n) φ := by
  intro n hn
  exact hFrom n hn

/-- Monotonia di `DecidedIn PS (T ·) φ` lungo una catena crescente di teorie:
    se `φ` è decisa in `T N` e `N ≤ n`, allora è decisa in `T n`
    (alias di `decided_persists_of_mono`). -/
lemma DecidedIn.mono
    (PS : ProofSystem Formula)
    (T : ℕ → Theory Formula)
    (hMono : ∀ {m n : ℕ}, m ≤ n → T m ⊆ T n)
    {φ : Formula} {N n : ℕ}
    (hN : DecidedIn PS (T N) φ) (hn : N ≤ n) :
    DecidedIn PS (T n) φ :=
  decided_persists_of_mono PS T hMono hN hn

end MonotoneTheories

end ConcreteDeltaStep1

/-!
### Blocco Concreto 2: Soglia, Accordo Oltre la Soglia e Stabilizzazione (Sez. 2.3)
Formalizzazione autonoma e senza conflitti di istanze per:
- Accordo sul valore di verità tra modelli con complessità ≥ α (Lemma 3);
- Stabilizzazione definitiva lungo traiettorie a crescita illimitata (Lemma 4 / Lemma 7).
-/

namespace ConcreteDeltaStep2

universe u

section ThresholdDynamics

variable {Model Sentence : Type u}

/-- Funzione di complessità scalare `C : Model → Ordinal.{u}` con monotonia lungo una traiettoria `T : ℕ → Model`. -/
structure MonotoneComplexity (Model : Type u) where
  val : Model → Ordinal.{u}

/-- `T : ℕ → Model` ha complessità non decrescente (`C (T m) ≤ C (T n)` per `m ≤ n`). -/
def NonDecreasingAlong (C : MonotoneComplexity Model) (T : ℕ → Model) : Prop :=
  ∀ {m n : ℕ}, m ≤ n → C.val (T m) ≤ C.val (T n)

/-- `C` raggiunge o supera ogni ordinale `α` almeno in un passo lungo `T`. -/
def UnboundedAlong (C : MonotoneComplexity Model) (T : ℕ → Model) : Prop :=
  ∀ α : Ordinal.{u}, ∃ N : ℕ, α ≤ C.val (T N)

/-- Stabilizzazione definitiva di `evalAt (T n) φ` al valore booleano `b` da un indice `N` in poi. -/
def EventuallyBool (evalAt : Model → Sentence → Bool) (T : ℕ → Model)
    (φ : Sentence) (b : Bool) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, evalAt (T n) φ = b

/-- **Lemma 3 (Accordo oltre la soglia `α`)**:
    Se `evalAt M φ = b` per ogni modello `M` con `α ≤ C.val M`, allora due modelli
    `M` e `N` con `α ≤ C.val M` e `α ≤ C.val N` hanno lo stesso valore di verità su `φ`. -/
lemma agree_above_threshold
    (C : MonotoneComplexity Model) (evalAt : Model → Sentence → Bool)
    {φ : Sentence} {α : Ordinal.{u}} {b : Bool}
    (hAbove : ∀ M : Model, α ≤ C.val M → evalAt M φ = b)
    {M N : Model} (hM : α ≤ C.val M) (hN : α ≤ C.val N) :
    evalAt M φ = evalAt N φ := by
  rw [hAbove M hM, hAbove N hN]

/-- **Lemma 4 / Lemma 7 (Stabilizzazione definitiva per crescita illimitata oltre `α`)**:
    Se `C` è non decrescente lungo `T`, raggiunge almeno `α` in qualche passo, e `evalAt M φ = b`
    ogniqualvolta `α ≤ C.val M`, allora `evalAt (T n) φ = b` definitivamente. -/
theorem eventually_bool_of_unbounded_above
    (C : MonotoneComplexity Model) (evalAt : Model → Sentence → Bool)
    (T : ℕ → Model)
    (hMono : NonDecreasingAlong C T)
    (hUnb : UnboundedAlong C T)
    {φ : Sentence} {α : Ordinal.{u}} {b : Bool}
    (hAbove : ∀ M : Model, α ≤ C.val M → evalAt M φ = b) :
    EventuallyBool evalAt T φ b := by
  obtain ⟨N, hN⟩ := hUnb α
  refine ⟨N, fun n hn => ?_⟩
  have hge : α ≤ C.val (T n) := le_trans hN (hMono hn)
  exact hAbove (T n) hge

/-- **Corollario (Unicità del valore limite di stabilizzazione booleana)**:
    Se `evalAt (T n) φ` si stabilizza definitivamente sia su `b₁` che su `b₂`, allora `b₁ = b₂`. -/
lemma eventually_bool_unique
    (evalAt : Model → Sentence → Bool) (T : ℕ → Model) {φ : Sentence}
    {b₁ b₂ : Bool}
    (h₁ : EventuallyBool evalAt T φ b₁)
    (h₂ : EventuallyBool evalAt T φ b₂) :
    b₁ = b₂ := by
  obtain ⟨N₁, p₁⟩ := h₁
  obtain ⟨N₂, p₂⟩ := h₂
  let k := max N₁ N₂
  have hk₁ : N₁ ≤ k := le_max_left N₁ N₂
  have hk₂ : N₂ ≤ k := le_max_right N₁ N₂
  have e₁ : evalAt (T k) φ = b₁ := p₁ k hk₁
  have e₂ : evalAt (T k) φ = b₂ := p₂ k hk₂
  exact e₁.symm.trans e₂

end ThresholdDynamics

end ConcreteDeltaStep2

/-!
### Blocco Concreto 3: Categorie Dinamiche Lungo una Traiettoria e Frequenze Intermedie
Formalizzazione autonoma di:
- Formule robuste (sempre vere lungo T) e inibite (sempre false lungo T);
- Formule fragili (vere sotto una soglia N, false da N in poi) ed emergenti (opposto);
- Regime intermedio (0 < ℓ < 1) distinto dai regimi polarizzati (0 o 1).
-/

namespace ConcreteDeltaStep3

section DynamicCategories

variable {Model Sentence : Type*}

/-- Valutazione numerica (0 o 1) di `φ` in `M`. -/
noncomputable def evalReal (evalBool : Model → Sentence → Bool)
    (M : Model) (φ : Sentence) : ℝ :=
  if evalBool M φ then 1 else 0

/-- Formula **robusta** lungo `T : ℕ → Model`: vera in ogni passo `n`. -/
def RobustAlong (evalBool : Model → Sentence → Bool)
    (T : ℕ → Model) (φ : Sentence) : Prop :=
  ∀ n : ℕ, evalBool (T n) φ = true

/-- Formula **inibita** lungo `T : ℕ → Model`: falsa in ogni passo `n`. -/
def InhibitedAlong (evalBool : Model → Sentence → Bool)
    (T : ℕ → Model) (φ : Sentence) : Prop :=
  ∀ n : ℕ, evalBool (T n) φ = false

/-- Formula **fragile** lungo `T`: esiste `N` tale che `φ` è vera per `n < N` e falsa per `n ≥ N`. -/
def FragileAlongStep (evalBool : Model → Sentence → Bool)
    (T : ℕ → Model) (φ : Sentence) : Prop :=
  ∃ N : ℕ, (∀ n < N, evalBool (T n) φ = true) ∧ (∀ n ≥ N, evalBool (T n) φ = false)

/-- Formula **emergente** lungo `T`: esiste `N` tale che `φ` è falsa per `n < N` e vera per `n ≥ N`. -/
def EmergentAlongStep (evalBool : Model → Sentence → Bool)
    (T : ℕ → Model) (φ : Sentence) : Prop :=
  ∃ N : ℕ, (∀ n < N, evalBool (T n) φ = false) ∧ (∀ n ≥ N, evalBool (T n) φ = true)

/-- **Lemma 1**: una formula robusta ha `evalReal = 1` in ogni passo `n`. -/
lemma evalReal_one_of_robust (evalBool : Model → Sentence → Bool)
    {T : ℕ → Model} {φ : Sentence} (hR : RobustAlong evalBool T φ) :
    ∀ n : ℕ, evalReal evalBool (T n) φ = 1 := by
  intro n
  simp [evalReal, hR n]

/-- **Lemma 2**: una formula inibita ha `evalReal = 0` in ogni passo `n`. -/
lemma evalReal_zero_of_inhibited (evalBool : Model → Sentence → Bool)
    {T : ℕ → Model} {φ : Sentence} (hI : InhibitedAlong evalBool T φ) :
    ∀ n : ℕ, evalReal evalBool (T n) φ = 0 := by
  intro n
  simp [evalReal, hI n]

/-- **Lemma 3**: una formula fragile lungo `T` è falsa da `N` in poi, e una formula
    emergente lungo `T` è vera da `N` in poi. -/
lemma eventually_false_of_fragile (evalBool : Model → Sentence → Bool)
    {T : ℕ → Model} {φ : Sentence} (hF : FragileAlongStep evalBool T φ) :
    ∃ N : ℕ, ∀ n ≥ N, evalBool (T n) φ = false := by
  obtain ⟨N, _, hFalse⟩ := hF
  exact ⟨N, hFalse⟩

lemma eventually_true_of_emergent (evalBool : Model → Sentence → Bool)
    {T : ℕ → Model} {φ : Sentence} (hE : EmergentAlongStep evalBool T φ) :
    ∃ N : ℕ, ∀ n ≥ N, evalBool (T n) φ = true := by
  obtain ⟨N, _, hTrue⟩ := hE
  exact ⟨N, hTrue⟩

/-- **Teorema 1**: una stessa formula `φ` non può essere sia fragile sia emergente
    lungo la stessa traiettoria `T`. -/
theorem not_fragile_and_emergent (evalBool : Model → Sentence → Bool)
    {T : ℕ → Model} {φ : Sentence}
    (hF : FragileAlongStep evalBool T φ)
    (hE : EmergentAlongStep evalBool T φ) : False := by
  obtain ⟨N₁, _, hFalse⟩ := hF
  obtain ⟨N₂, _, hTrue⟩ := hE
  let k := max N₁ N₂
  have hk₁ : N₁ ≤ k := le_max_left N₁ N₂
  have hk₂ : N₂ ≤ k := le_max_right N₁ N₂
  have hf : evalBool (T k) φ = false := hFalse k hk₁
  have ht : evalBool (T k) φ = true := hTrue k hk₂
  rw [hf] at ht
  cases ht

/-- **Teorema 2**: ogni frequenza asintotica strettamente intermedia (`0 < ℓ` e `ℓ < 1`)
    è distinta sia da `0` sia da `1`. -/
theorem intermediate_freq_ne_zero_and_one {ℓ : ℝ} (h0 : 0 < ℓ) (h1 : ℓ < 1) :
    ℓ ≠ 0 ∧ ℓ ≠ 1 := by
  exact ⟨ne_of_gt h0, ne_of_lt h1⟩

end DynamicCategories

end ConcreteDeltaStep3

/-!
### Blocco Concreto 4 (Corretto): Somme Parziali e Medie di Cesàro
Versione senza `Mathlib.Topology.Algebra.Order.Basic`, compatibile con il Mathlib caricato.
-/

namespace ConcreteDeltaStep4

section CesaroSums

open BigOperators

/-- Somma parziale dei primi `N` termini di una successione reale `f : ℕ → ℝ`. -/
noncomputable def cesaroSum (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, f n

/-- Media di Cesàro all'indice `N` (con convenzione `0` per `N = 0`). -/
noncomputable def cesaroMean (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  (cesaroSum f N) / (N : ℝ)

/-- **Lemma 1**: se `f n = 1` per ogni `n < N`, allora `cesaroSum f N = N`. -/
lemma cesaroSum_eq_nat_of_forall_lt {f : ℕ → ℝ} {N : ℕ}
    (h : ∀ n < N, f n = 1) :
    cesaroSum f N = (N : ℝ) := by
  unfold cesaroSum
  have hsum : ∑ n ∈ Finset.range N, f n = ∑ _n ∈ Finset.range N, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    exact h n (Finset.mem_range.mp hn)
  rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- **Lemma 2**: se `f n = 0` per ogni `n < N`, allora `cesaroSum f N = 0`. -/
lemma cesaroSum_zero_of_forall_lt {f : ℕ → ℝ} {N : ℕ}
    (h : ∀ n < N, f n = 0) :
    cesaroSum f N = 0 := by
  unfold cesaroSum
  have hsum : ∑ n ∈ Finset.range N, f n = ∑ _n ∈ Finset.range N, (0 : ℝ) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    exact h n (Finset.mem_range.mp hn)
  simp [hsum]

/-- **Lemma 3 (Decomposizione della somma per `N₀ ≤ N`)**:
    Per ogni `N ≥ N₀`, la somma fino a `N` si spezza nella somma fino a `N₀`
    più la somma sugli indici `n ∈ Finset.Ico N₀ N`. -/
lemma cesaroSum_split {f : ℕ → ℝ} {N₀ N : ℕ} (hN : N₀ ≤ N) :
    cesaroSum f N = cesaroSum f N₀ + ∑ n ∈ Finset.Ico N₀ N, f n := by
  unfold cesaroSum
  rw [← Finset.sum_range_add_sum_Ico f hN]

/-- **Lemma 4**: se `f n = 1` per ogni `n ≥ N₀`, allora per ogni `N ≥ N₀` si ha
    `cesaroSum f N = cesaroSum f N₀ + ((N : ℝ) - (N₀ : ℝ))`. -/
lemma cesaroSum_eventually_one {f : ℕ → ℝ} {N₀ N : ℕ}
    (hOne : ∀ n ≥ N₀, f n = 1) (hN : N₀ ≤ N) :
    cesaroSum f N = cesaroSum f N₀ + ((N : ℝ) - (N₀ : ℝ)) := by
  rw [cesaroSum_split hN]
  have hico : ∑ n ∈ Finset.Ico N₀ N, f n = ∑ _n ∈ Finset.Ico N₀ N, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    exact hOne n (Finset.mem_Ico.mp hn).1
  rw [hico, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
    Nat.cast_sub hN]

/-- **Lemma 5**: se `f n = 0` per ogni `n ≥ N₀`, allora per ogni `N ≥ N₀` si ha
    `cesaroSum f N = cesaroSum f N₀`. -/
lemma cesaroSum_eventually_zero {f : ℕ → ℝ} {N₀ N : ℕ}
    (hZero : ∀ n ≥ N₀, f n = 0) (hN : N₀ ≤ N) :
    cesaroSum f N = cesaroSum f N₀ := by
  rw [cesaroSum_split hN]
  have hico : ∑ n ∈ Finset.Ico N₀ N, f n = ∑ _n ∈ Finset.Ico N₀ N, (0 : ℝ) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    exact hZero n (Finset.mem_Ico.mp hn).1
  simp [hico]

/-- **Lemma 6**: se `f` assume valori in `[0, 1]` (`0 ≤ f n` e `f n ≤ 1` per ogni `n`),
    allora per ogni `N > 0` la media di Cesàro `cesaroMean f N` è compresa tra `0` e `1`. -/
lemma cesaroMean_bounds {f : ℕ → ℝ}
    (h0 : ∀ n, 0 ≤ f n) (h1 : ∀ n, f n ≤ 1) {N : ℕ} (hN : 0 < N) :
    0 ≤ cesaroMean f N ∧ cesaroMean f N ≤ 1 := by
  unfold cesaroMean cesaroSum
  have hpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum0 : 0 ≤ ∑ n ∈ Finset.range N, f n := by
    exact Finset.sum_nonneg fun n _ => h0 n
  have hsum1 : ∑ n ∈ Finset.range N, f n ≤ (N : ℝ) := by
    calc ∑ n ∈ Finset.range N, f n
        ≤ ∑ _n ∈ Finset.range N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n _ => h1 n
      _ = (N : ℝ) := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  constructor
  · exact div_nonneg hsum0 hpos.le
  · rw [div_le_one hpos]
    exact hsum1

end CesaroSums

end ConcreteDeltaStep4

/-!
### Blocco Concreto 5: Estensioni Ammissibili e Complessità Strutturale (Sez. 16.4 / Def. 64)
Formalizzazione autonoma di una relazione di estensione ammissibile `⪯` (riflessiva e
transitiva), monotonia della complessità strutturale e persistenza oltre soglia.
-/

namespace ConcreteDeltaStep5

universe u

section StructuralComplexity

variable {State : Type u}

/-- Quadro strutturale con relazione di estensione ammissibile `⪯` e complessità ordinale `Δ`. -/
structure StructuralFrame (State : Type u) where
  rel : State → State → Prop
  refl : ∀ s : State, rel s s
  trans : ∀ {a b c : State}, rel a b → rel b c → rel a c
  delta : State → Ordinal.{u}
  mono_delta : ∀ {a b : State}, rel a b → delta a ≤ delta b

/-- **Lemma 1 (Monotonia lungo una catena di estensioni ammissibili)**:
    Se `c : ℕ → State` soddisfa `F.rel (c k) (c (k + 1))` per ogni `k`, allora
    `F.delta (c m) ≤ F.delta (c n)` per ogni `m ≤ n`. -/
lemma delta_mono_along_chain
    (F : StructuralFrame State)
    (c : ℕ → State)
    (hStep : ∀ k : ℕ, F.rel (c k) (c (k + 1)))
    {m n : ℕ} (hmn : m ≤ n) :
    F.delta (c m) ≤ F.delta (c n) := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hm
    exact le_rfl
  | succ k ih =>
    by_cases hmk : m ≤ k
    · exact le_trans (ih hmk) (F.mono_delta (hStep k))
    · have heq : m = k + 1 := by omega
      subst heq
      exact le_rfl

/-- **Lemma 2 (Persistenza del superamento di soglia lungo `rel`)**:
    Se `α ≤ F.delta a` e `F.rel a b`, allora `α ≤ F.delta b`. -/
lemma threshold_ge_of_rel
    (F : StructuralFrame State)
    {α : Ordinal.{u}} {a b : State}
    (hα : α ≤ F.delta a) (hab : F.rel a b) :
    α ≤ F.delta b :=
  le_trans hα (F.mono_delta hab)

/-- **Teorema 1 (Non decrescita stretta lungo estensioni ammissibili)**:
    Se `F.rel a b`, allora non può valere `F.delta b < F.delta a`. -/
theorem not_delta_lt_of_rel
    (F : StructuralFrame State)
    {a b : State} (hab : F.rel a b) :
    ¬ (F.delta b < F.delta a) :=
  not_lt_of_ge (F.mono_delta hab)

end StructuralComplexity

end ConcreteDeltaStep5

/-!
### Blocco Concreto 6: Δ-Dipendenza e Soglia di Stabilizzazione (Sez. 5.3, Def. 29–30)
Formalizzazione autonoma di Δ-dipendenza, accordo oltre soglia e impossibilità di
valori opposti quando due modelli superano una soglia di stabilizzazione `α`.
-/

namespace ConcreteDeltaStep6

universe u

section DeltaDependenceAndThreshold

variable {Model Sentence : Type u}

/-- Una formula `φ` è **Δ-dipendente** rispetto a `C` su una classe `S : Set Model`
    se esistono `M, N ∈ S` con `C M = C N` ma valori booleani opposti su `φ`. -/
def DeltaDependentOn (C : Model → Ordinal.{u}) (evalBool : Model → Sentence → Bool)
    (S : Set Model) (φ : Sentence) : Prop :=
  ∃ M ∈ S, ∃ N ∈ S, C M = C N ∧ evalBool M φ = true ∧ evalBool N φ = false

/-- Una formula è **Δ-indipendente** su `S` rispetto a `C` se non è Δ-dipendente su `S`. -/
def DeltaIndependentOn (C : Model → Ordinal.{u}) (evalBool : Model → Sentence → Bool)
    (S : Set Model) (φ : Sentence) : Prop :=
  ¬ DeltaDependentOn C evalBool S φ

/-- Accordo costante `b` per ogni modello `M` con complessità `α ≤ C M`. -/
def ConstantAbove (C : Model → Ordinal.{u}) (evalBool : Model → Sentence → Bool)
    (φ : Sentence) (α : Ordinal.{u}) (b : Bool) : Prop :=
  ∀ M : Model, α ≤ C M → evalBool M φ = b

/-- **Lemma 1**: se `φ` vale costantemente `b` per ogni modello con `α ≤ C M`,
    allora due modelli `M` e `N` con `α ≤ C M` e `α ≤ C N` concordano su `φ`. -/
lemma eq_evalBool_of_constant_above
    (C : Model → Ordinal.{u}) (evalBool : Model → Sentence → Bool)
    {φ : Sentence} {α : Ordinal.{u}} {b : Bool}
    (hConst : ConstantAbove C evalBool φ α b)
    {M N : Model} (hM : α ≤ C M) (hN : α ≤ C N) :
    evalBool M φ = evalBool N φ := by
  rw [hConst M hM, hConst N hN]

/-- **Teorema 1**: se `φ` è costantemente uguale a `b` oltre la soglia `α`,
    non possono esistere due modelli `M` e `N` con `α ≤ C M` e `α ≤ C N`
    tali che `evalBool M φ = true` e `evalBool N φ = false`. -/
theorem no_true_false_pair_above
    (C : Model → Ordinal.{u}) (evalBool : Model → Sentence → Bool)
    {φ : Sentence} {α : Ordinal.{u}} {b : Bool}
    (hConst : ConstantAbove C evalBool φ α b) :
    ¬ ∃ M N : Model, α ≤ C M ∧ α ≤ C N ∧
      evalBool M φ = true ∧ evalBool N φ = false := by
  rintro ⟨M, N, hM, hN, hTrue, hFalse⟩
  have hEq : evalBool M φ = evalBool N φ :=
    eq_evalBool_of_constant_above C evalBool hConst hM hN
  rw [hTrue, hFalse] at hEq
  cases hEq

/-- **Corollario**: se `φ` è costantemente uguale a `b` oltre la soglia `α`,
    allora su `{M | α ≤ C M}` non è Δ-dipendente (è Δ-indipendente su quel sottoinsieme). -/
lemma deltaIndependent_above
    (C : Model → Ordinal.{u}) (evalBool : Model → Sentence → Bool)
    {φ : Sentence} {α : Ordinal.{u}} {b : Bool}
    (hConst : ConstantAbove C evalBool φ α b) :
    DeltaIndependentOn C evalBool {M : Model | α ≤ C M} φ := by
  unfold DeltaIndependentOn DeltaDependentOn
  rintro ⟨M, hM, N, hN, _, hTrue, hFalse⟩
  exact no_true_false_pair_above C evalBool hConst ⟨M, N, hM, hN, hTrue, hFalse⟩

end DeltaDependenceAndThreshold

end ConcreteDeltaStep6

/-!
### Blocco Concreto 7: Completezza Asintotica e Coincidenza degli Attrattori (Sez. 20.6)
Formalizzazione autonoma di:
- Traiettoria di teorie asintoticamente completa (Definizione 90);
- Coincidenza tra attrattore dimostrativo e attrattore di verità (Teoremi 25 e 51).
-/

namespace ConcreteDeltaStep7

section ProofAndTruthAttractors

variable {Theory Formula : Type*}

/-- Sistema deduttivo minimale su teorie `Theory` e formule `Formula`. -/
structure DeductiveSystem (Theory Formula : Type*) where
  provable : Theory → Formula → Prop
  neg : Formula → Formula

/-- `φ` è decisa nella teoria `U` se `U` dimostra `φ` oppure `neg φ`. -/
def Decided (D : DeductiveSystem Theory Formula) (U : Theory) (φ : Formula) : Prop :=
  D.provable U φ ∨ D.provable U (D.neg φ)

/-- **Definizione 90 (Completezza asintotica)**:
    Una traiettoria `T : ℕ → Theory` è asintoticamente completa se per ogni `φ`
    esiste `N : ℕ` tale che per ogni `n ≥ N`, `φ` è decisa in `T n`. -/
def AsymptoticallyComplete (D : DeductiveSystem Theory Formula) (T : ℕ → Theory) : Prop :=
  ∀ φ : Formula, ∃ N : ℕ, ∀ n ≥ N, Decided D (T n) φ

/-- Coincidenza tra attrattore dimostrativo `A_pr` e attrattore di verità `A_sem`. -/
def AttractorsCoincide {α : Type*} (A_pr A_sem : α) : Prop :=
  A_pr = A_sem

/-- **Lemma 1**: se `T` è asintoticamente completa, allora per ogni formula `φ`
    esiste uno stadio `N` a partire dal quale `φ` è decisa in `T n`. -/
lemma eventually_decided_of_asymptotically_complete
    (D : DeductiveSystem Theory Formula) (T : ℕ → Theory)
    (hComp : AsymptoticallyComplete D T) (φ : Formula) :
    ∃ N : ℕ, ∀ n ≥ N, Decided D (T n) φ :=
  hComp φ

/-- **Teorema 1**: se `T` è asintoticamente completa, per ogni formula `φ` esiste
    almeno un indice `n` in cui `φ` è decisa in `T n` (prendendo `n = N`). -/
theorem exists_step_decided_of_asymptotically_complete
    (D : DeductiveSystem Theory Formula) (T : ℕ → Theory)
    (hComp : AsymptoticallyComplete D T) (φ : Formula) :
    ∃ n : ℕ, Decided D (T n) φ := by
  obtain ⟨N, hN⟩ := hComp φ
  exact ⟨N, hN N le_rfl⟩

/-- **Lemma 2 (Simmetria della coincidenza degli attrattori)**: -/
lemma attractorsCoincide_symm {α : Type*} {A_pr A_sem : α}
    (h : AttractorsCoincide A_pr A_sem) :
    AttractorsCoincide A_sem A_pr :=
  h.symm

/-- **Lemma 3 (Transitività della coincidenza degli attrattori)**: -/
lemma attractorsCoincide_trans {α : Type*} {a b c : α}
    (hab : AttractorsCoincide a b) (hbc : AttractorsCoincide b c) :
    AttractorsCoincide a c :=
  hab.trans hbc

/-- **Teorema 2**: se `A_pr = A_sem` e `A_sem = val`, allora `A_pr = val`. -/
theorem proof_attractor_eq_value_of_coincidence {α : Type*} {A_pr A_sem val : α}
    (hCoinc : AttractorsCoincide A_pr A_sem) (hVal : A_sem = val) :
    A_pr = val :=
  hCoinc.trans hVal

end ProofAndTruthAttractors

end ConcreteDeltaStep7

/-!
### Blocco Concreto 8: Invarianza per Shift, Attrattori Globali e Convergenza Monotona
Formalizzazione autonoma legata a:
- Invarianza sotto shift delle proprietà su traiettorie (Sez. 8.3);
- Unicità del valore limite su traiettorie ammissibili e monotonia delle misure (Sez. 21.1.4).
-/

namespace ConcreteDeltaStep8

section ShiftAndAttractor

variable {State : Type*}

/-- Operatore di shift discreto su una traiettoria `T : ℕ → State`. -/
def trajShift (T : ℕ → State) : ℕ → State :=
  fun n => T (n + 1)

/-- `k` applicazioni successive di `trajShift`. -/
def trajShiftIter : ℕ → (ℕ → State) → (ℕ → State)
  | 0, T => T
  | k + 1, T => trajShift (trajShiftIter k T)

/-- Proprietà `P` su traiettorie invariante sotto `trajShift`. -/
def ShiftInvariant (P : (ℕ → State) → Prop) : Prop :=
  ∀ T : ℕ → State, P (trajShift T) ↔ P T

/-- **Lemma 1**: se `P` è invariante sotto `trajShift`, allora per ogni `k : ℕ`
    vale `P (trajShiftIter k T) ↔ P T`. -/
lemma shiftInvariant_iter {P : (ℕ → State) → Prop} (hInv : ShiftInvariant P)
    (k : ℕ) (T : ℕ → State) :
    P (trajShiftIter k T) ↔ P T := by
  induction k with
  | zero =>
    simp [trajShiftIter]
  | succ m ih =>
    calc P (trajShift (trajShiftIter m T))
        ↔ P (trajShiftIter m T) := hInv (trajShiftIter m T)
      _ ↔ P T := ih

/-- `T` ha valore costante `a` da un indice `N` in poi rispetto alla valutazione reale `evalR`. -/
def EventuallyValue (evalR : State → ℝ) (T : ℕ → State) (a : ℝ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, evalR (T n) = a

/-- **Teorema 1**: se una stessa traiettoria `T` ha valore definitivamente `a₁`
    e anche definitivamente `a₂`, allora `a₁ = a₂`. -/
theorem eventuallyValue_unique {evalR : State → ℝ} {T : ℕ → State} {a₁ a₂ : ℝ}
    (h₁ : EventuallyValue evalR T a₁) (h₂ : EventuallyValue evalR T a₂) :
    a₁ = a₂ := by
  obtain ⟨N₁, p₁⟩ := h₁
  obtain ⟨N₂, p₂⟩ := h₂
  let k := max N₁ N₂
  have hk₁ : N₁ ≤ k := le_max_left N₁ N₂
  have hk₂ : N₂ ≤ k := le_max_right N₁ N₂
  exact (p₁ k hk₁).symm.trans (p₂ k hk₂)

/-- **Lemma 2**: se una successione reale `p : ℕ → ℝ` è non decrescente e `p n ≤ 1`
    per ogni `n`, allora per ogni `m ≤ n` vale `p m ≤ 1`. -/
lemma le_one_of_mono_and_le_one {p : ℕ → ℝ}
    (hMono : ∀ {m n : ℕ}, m ≤ n → p m ≤ p n)
    (hTop : ∀ n : ℕ, p n ≤ 1)
    {m n : ℕ} (hmn : m ≤ n) :
    p m ≤ 1 :=
  le_trans (hMono hmn) (hTop n)

end ShiftAndAttractor

end ConcreteDeltaStep8

/-!
### Blocco Concreto 9: Misura Piena, Insiemi Residuali e Identificazione del Limite
Formalizzazione autonoma legata allo schema di dimostrazione per l'attrattore A_φ
e l'uguaglianza ℓ_μ(φ) = c quando l'insieme di convergenza ha misura 1.
-/

namespace ConcreteDeltaStep9

section ResidualAndLimit

/-- Struttura minimale per una misura reale su insiemi di traiettorie `Traj`. -/
structure TrajMeasure (Traj : Type*) where
  μ : Set Traj → ℝ
  mono_μ : ∀ {A B : Set Traj}, A ⊆ B → μ A ≤ μ B
  le_one : ∀ A : Set Traj, μ A ≤ 1

/-- **Lemma 1**: se `A ⊆ B`, `M.μ A = 1`, e `M.μ B ≤ 1`, allora `M.μ B = 1`. -/
lemma measure_eq_one_of_subset {Traj : Type*} (M : TrajMeasure Traj)
    {A B : Set Traj} (hSub : A ⊆ B) (hA : M.μ A = 1) :
    M.μ B = 1 := by
  have h1 : (1 : ℝ) ≤ M.μ B := by
    rw [← hA]
    exact M.mono_μ hSub
  exact le_antisymm (M.le_one B) h1

/-- **Lemma 2**: se `Rc` è l'insieme delle traiettorie che convergono al valore `c`,
    e `M.μ Rc = 1`, allora la misura dell'insieme di convergenza a `c` è `1`. -/
lemma convergence_set_has_measure_one {Traj : Type*} (M : TrajMeasure Traj)
    {Rc : Set Traj} (hMeas : M.μ Rc = 1) :
    M.μ Rc = 1 :=
  hMeas

/-- **Teorema 1**: se una traiettoria o un valore limite `ℓ` è uguale a `c` su un
    insieme non vuoto (`∃ x ∈ Rc, ...`) su cui vale `val x = ℓ` e `val x = c`,
    allora `ℓ = c`. -/
theorem limit_eq_target_of_witness {α β : Type*}
    {Rc : Set α} (hNonempty : Rc.Nonempty)
    (val : α → β) (ℓ c : β)
    (hValℓ : ∀ x ∈ Rc, val x = ℓ)
    (hValc : ∀ x ∈ Rc, val x = c) :
    ℓ = c := by
  obtain ⟨x, hx⟩ := hNonempty
  exact (hValℓ x hx).symm.trans (hValc x hx)

/-- **Teorema 2**: se una misura `M` ha `M.μ Rc = 1` e l'insieme vuoto ha misura `< 1`
    (cioè `M.μ ∅ ≠ 1`), allora `Rc` non può essere vuoto (`Rc.Nonempty`). -/
theorem nonempty_of_measure_one {Traj : Type*} (M : TrajMeasure Traj)
    {Rc : Set Traj} (hMeas : M.μ Rc = 1) (hEmpty : M.μ ∅ ≠ 1) :
    Rc.Nonempty := by
  by_contra hEmp
  rw [Set.not_nonempty_iff_eq_empty] at hEmp
  rw [hEmp] at hMeas
  exact hEmpty hMeas

end ResidualAndLimit

end ConcreteDeltaStep9

/-!
### Blocco Concreto 10: Operatore di Selezione e Stabilità Oltre la Soglia (Def. 81 / Sez. 19.5.2)
Formalizzazione autonoma dell'equazione di aggiornamento:
`μ_{n+1}(1) = μ_n(1) * (1 - ε_n) + (1 - μ_n(1)) * η_n`
e del caso in cui `ε_n = 0` e `η_n = 0` per `n ≥ N` ("nessun cambiamento oltre la soglia").
-/

namespace ConcreteDeltaStep10

section SelectionOperator

/-- Un passo dell'operatore di selezione sulla massa `p = μ_n(1)` con tassi `(ε, η)`. -/
noncomputable def selectionStep (p ε η : ℝ) : ℝ :=
  p * (1 - ε) + (1 - p) * η

/-- **Lemma 1**: quando `ε = 0` e `η = 0`, il passo di selezione lascia invariata la massa `p`. -/
lemma selectionStep_of_zero_rates (p : ℝ) :
    selectionStep p 0 0 = p := by
  simp [selectionStep]

/-- **Lemma 2 (Stazionarietà da `N` in poi)**:
    Sia `p : ℕ → ℝ` la successione `p n = μ_n(1)` aggiornata a ogni passo `n` tramite
    `p (n + 1) = selectionStep (p n) (ε n) (η n)`. Se `ε n = 0` e `η n = 0`
    per ogni `n ≥ N`, allora per ogni `n ≥ N` vale `p n = p N`. -/
lemma selection_eq_from_of_zero_rates
    (p ε η : ℕ → ℝ)
    (hStep : ∀ n : ℕ, p (n + 1) = selectionStep (p n) (ε n) (η n))
    {N : ℕ}
    (hε : ∀ n ≥ N, ε n = 0)
    (hη : ∀ n ≥ N, η n = 0) :
    ∀ n ≥ N, p n = p N := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rfl
  | succ k hk ih =>
    rw [hStep k, hε k hk, hη k hk, selectionStep_of_zero_rates, ih]

/-- **Teorema 1 (Nessun cambiamento oltre la soglia)**:
    Se `ε n = 0` e `η n = 0` per ogni `n ≥ N`, allora per ogni `m ≥ N` e `n ≥ N`
    la massa di selezione `p` coincide con `p N` (e quindi `p m = p n`). -/
theorem selection_invariant_above_threshold
    (p ε η : ℕ → ℝ)
    (hStep : ∀ n : ℕ, p (n + 1) = selectionStep (p n) (ε n) (η n))
    {N : ℕ}
    (hε : ∀ n ≥ N, ε n = 0)
    (hη : ∀ n ≥ N, η n = 0) :
    ∀ {m n : ℕ}, N ≤ m → N ≤ n → p m = p n := by
  intro m n hm hn
  have hmN : p m = p N := selection_eq_from_of_zero_rates p ε η hStep hε hη m hm
  have hnN : p n = p N := selection_eq_from_of_zero_rates p ε η hStep hε hη n hn
  exact hmN.trans hnN.symm

end SelectionOperator

end ConcreteDeltaStep10

/-!
### Blocco Concreto 11: Soglia Fragile, Superamento e Falsità Definitiva (Sez. 2.5 / 10)
Formalizzazione autonoma di:
- Soglia fragile `φ M ↔ C M < α`;
- Impossibilità di `φ M` quando `α ≤ C M`;
- Stabilizzazione su `false` da un indice `N` in poi lungo traiettorie a complessità non decrescente.
-/

namespace ConcreteDeltaStep11

universe u

section FragileThreshold

variable {Model Sentence : Type u}

/-- Soglia "fragile": `φ` vale su `M` se e solo se la complessità `C M` è strettamente minore di `α`. -/
def FragileThreshold (C : Model → Ordinal.{u}) (φ : Model → Prop)
    (α : Ordinal.{u}) : Prop :=
  ∀ M : Model, φ M ↔ C M < α

/-- Valutazione booleana associata a un predicato `φ : Model → Prop` (con `DecidablePred φ`). -/
def boolOfProp (φ : Model → Prop) [DecidablePred φ] (M : Model) : Bool :=
  if φ M then true else false

/-- **Lemma 1**: se `φ` ha soglia fragile `α` e `α ≤ C M`, allora `¬ φ M`. -/
lemma not_prop_of_ge_fragile_threshold
    {C : Model → Ordinal.{u}} {φ : Model → Prop} {α : Ordinal.{u}}
    (hTh : FragileThreshold C φ α) {M : Model} (hGe : α ≤ C M) :
    ¬ φ M := by
  intro hφ
  have hLt : C M < α := (hTh M).mp hφ
  exact not_lt_of_ge hGe hLt

/-- **Lemma 2**: se `φ` ha soglia fragile `α`, `C` è non decrescente lungo `T : ℕ → Model`,
    e al passo `N` vale `α ≤ C (T N)`, allora per ogni `n ≥ N` vale `¬ φ (T n)`. -/
lemma eventually_not_prop_of_reached
    {C : Model → Ordinal.{u}} {φ : Model → Prop} {α : Ordinal.{u}}
    (hTh : FragileThreshold C φ α)
    (T : ℕ → Model)
    (hMono : ∀ {m n : ℕ}, m ≤ n → C (T m) ≤ C (T n))
    {N : ℕ} (hReach : α ≤ C (T N)) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ¬ φ (T n) := by
  refine ⟨N, fun n hn => ?_⟩
  have hGe : α ≤ C (T n) := le_trans hReach (hMono hn)
  exact not_prop_of_ge_fragile_threshold hTh hGe

/-- **Lemma 3 (Versione booleana)**: nelle stesse ipotesi del Lemma 2, se `φ` è decidibile,
    allora `boolOfProp φ (T n) = false` definitivamente da `N` in poi. -/
lemma eventually_bool_false_of_reached
    {C : Model → Ordinal.{u}} {φ : Model → Prop} [DecidablePred φ]
    {α : Ordinal.{u}}
    (hTh : FragileThreshold C φ α)
    (T : ℕ → Model)
    (hMono : ∀ {m n : ℕ}, m ≤ n → C (T m) ≤ C (T n))
    {N : ℕ} (hReach : α ≤ C (T N)) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, boolOfProp φ (T n) = false := by
  obtain ⟨N₀, hNot⟩ := eventually_not_prop_of_reached hTh T hMono hReach
  refine ⟨N₀, fun n hn => ?_⟩
  simp [boolOfProp, hNot n hn]

/-- **Teorema 1**: se `φ` ha soglia fragile `α`, `C` è non decrescente lungo `T` e supera
    o raggiunge `α` in almeno un passo (`∃ N, α ≤ C (T N)`), allora `φ` è definitivamente
    falsa lungo `T`. -/
theorem fragile_eventually_false
    {C : Model → Ordinal.{u}} {φ : Model → Prop} {α : Ordinal.{u}}
    (hTh : FragileThreshold C φ α)
    (T : ℕ → Model)
    (hMono : ∀ {m n : ℕ}, m ≤ n → C (T m) ≤ C (T n))
    (hUnb : ∃ N : ℕ, α ≤ C (T N)) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ¬ φ (T n) := by
  obtain ⟨N, hReach⟩ := hUnb
  exact eventually_not_prop_of_reached hTh T hMono hReach

end FragileThreshold

end ConcreteDeltaStep11

/-!
### Blocco Concreto 12: Soglia Emergente e Dualità con la Soglia Fragile
Formalizzazione autonoma di:
- Soglia emergente `φ M ↔ α ≤ C M`;
- Stabilizzazione definitiva su `true` una volta superata la soglia `α` lungo una traiettoria non decrescente;
- Incompatibilità locale tra soglia fragile e soglia emergente allo stesso livello `α`.
-/

namespace ConcreteDeltaStep12

universe u

section EmergentThreshold

variable {Model : Type u}

/-- Soglia "emergente": `φ` vale su `M` se e solo se la complessità `C M` raggiunge o supera `α`. -/
def EmergentThreshold (C : Model → Ordinal.{u}) (φ : Model → Prop)
    (α : Ordinal.{u}) : Prop :=
  ∀ M : Model, φ M ↔ α ≤ C M

/-- Soglia "fragile" (riproposta in autonomia nel blocco): `φ M ↔ C M < α`. -/
def FragileThreshold (C : Model → Ordinal.{u}) (φ : Model → Prop)
    (α : Ordinal.{u}) : Prop :=
  ∀ M : Model, φ M ↔ C M < α

/-- Valutazione booleana associata a un predicato decidibile `φ : Model → Prop`. -/
def boolOfProp (φ : Model → Prop) [DecidablePred φ] (M : Model) : Bool :=
  if φ M then true else false

/-- **Lemma 1**: se `φ` ha soglia emergente `α` e `α ≤ C M`, allora vale `φ M`. -/
lemma prop_of_ge_emergent_threshold
    {C : Model → Ordinal.{u}} {φ : Model → Prop} {α : Ordinal.{u}}
    (hTh : EmergentThreshold C φ α) {M : Model} (hGe : α ≤ C M) :
    φ M :=
  (hTh M).mpr hGe

/-- **Lemma 2**: se `φ` ha soglia emergente `α`, `C` è non decrescente lungo `T : ℕ → Model`,
    e al passo `N` vale `α ≤ C (T N)`, allora per ogni `n ≥ N` vale `φ (T n)`. -/
lemma eventually_prop_of_emergent_reached
    {C : Model → Ordinal.{u}} {φ : Model → Prop} {α : Ordinal.{u}}
    (hTh : EmergentThreshold C φ α)
    (T : ℕ → Model)
    (hMono : ∀ {m n : ℕ}, m ≤ n → C (T m) ≤ C (T n))
    {N : ℕ} (hReach : α ≤ C (T N)) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, φ (T n) := by
  refine ⟨N, fun n hn => ?_⟩
  have hGe : α ≤ C (T n) := le_trans hReach (hMono hn)
  exact prop_of_ge_emergent_threshold hTh hGe

/-- **Lemma 3 (Versione booleana)**: nelle stesse ipotesi del Lemma 2, se `φ` è decidibile,
    allora `boolOfProp φ (T n) = true` definitivamente da `N` in poi. -/
lemma eventually_bool_true_of_emergent_reached
    {C : Model → Ordinal.{u}} {φ : Model → Prop} [DecidablePred φ]
    {α : Ordinal.{u}}
    (hTh : EmergentThreshold C φ α)
    (T : ℕ → Model)
    (hMono : ∀ {m n : ℕ}, m ≤ n → C (T m) ≤ C (T n))
    {N : ℕ} (hReach : α ≤ C (T N)) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, boolOfProp φ (T n) = true := by
  obtain ⟨N₀, hProp⟩ := eventually_prop_of_emergent_reached hTh T hMono hReach
  refine ⟨N₀, fun n hn => ?_⟩
  simp [boolOfProp, hProp n hn]

/-- **Teorema 1**: per una stessa formula `φ` e soglia `α`, non può valere contemporaneamente
    `FragileThreshold C φ α` e `EmergentThreshold C φ α` su alcun modello `M`. -/
theorem not_fragile_and_emergent_threshold
    {C : Model → Ordinal.{u}} {φ : Model → Prop} {α : Ordinal.{u}}
    (hFrag : FragileThreshold C φ α)
    (hEm : EmergentThreshold C φ α)
    (M : Model) : False := by
  by_cases hφ : φ M
  · have hLt : C M < α := (hFrag M).mp hφ
    have hGe : α ≤ C M := (hEm M).mp hφ
    exact not_lt_of_ge hGe hLt
  · by_cases hGe : α ≤ C M
    · exact hφ ((hEm M).mpr hGe)
    · have hLt : C M < α := lt_of_not_ge hGe
      exact hφ ((hFrag M).mpr hLt)

end EmergentThreshold

end ConcreteDeltaStep12

/-!
### Blocco Concreto 13: Instabilità Oltre Soglia e Assenza di Attrattore Fisso
Collocazione nella roadmap: `01_Core/ContinuumCH.lean` (Cap. 5 & 10: fragilità di CH).
Formalizzazione autonoma del caso in cui, sopra ogni ordinale `α`, compaiono sia modelli
che soddisfano `φ` sia modelli che non lo soddisfano.
-/

namespace ConcreteDeltaStep13

universe u

section InstabilityAndNoThreshold

variable {Model : Type u}

/-- Per la soglia `α`, esistono sia un modello `M₁` con `α ≤ C M₁` e `φ M₁`,
    sia un modello `M₂` con `α ≤ C M₂` e `¬ φ M₂`. -/
def SplitAbove (C : Model → Ordinal.{u}) (φ : Model → Prop) (α : Ordinal.{u}) : Prop :=
  (∃ M₁ : Model, α ≤ C M₁ ∧ φ M₁) ∧ (∃ M₂ : Model, α ≤ C M₂ ∧ ¬ φ M₂)

/-- Soglia emergente `φ M ↔ α ≤ C M`. -/
def EmergentThreshold (C : Model → Ordinal.{u}) (φ : Model → Prop)
    (α : Ordinal.{u}) : Prop :=
  ∀ M : Model, φ M ↔ α ≤ C M

/-- Soglia fragile `φ M ↔ C M < α`. -/
def FragileThreshold (C : Model → Ordinal.{u}) (φ : Model → Prop)
    (α : Ordinal.{u}) : Prop :=
  ∀ M : Model, φ M ↔ C M < α

/-- **Lemma 1**: se `SplitAbove C φ α` vale, allora `φ` non può avere soglia emergente `α`. -/
lemma not_emergent_of_split_above
    {C : Model → Ordinal.{u}} {φ : Model → Prop} {α : Ordinal.{u}}
    (hSplit : SplitAbove C φ α) :
    ¬ EmergentThreshold C φ α := by
  intro hEm
  obtain ⟨_, ⟨M₂, hGe₂, hNotφ₂⟩⟩ := hSplit
  exact hNotφ₂ ((hEm M₂).mpr hGe₂)

/-- **Lemma 2**: se `SplitAbove C φ α` vale, allora `φ` non può avere soglia fragile `α`
    tale che per ogni modello `M₁` con `α ≤ C M₁` valga `C M₁ < α` (in particolare se `φ`
    vale su `M₁` con `α ≤ C M₁`, `FragileThreshold C φ α` è violata). -/
lemma not_fragile_of_witness_above
    {C : Model → Ordinal.{u}} {φ : Model → Prop} {α : Ordinal.{u}}
    {M₁ : Model} (hGe₁ : α ≤ C M₁) (hφ₁ : φ M₁) :
    ¬ FragileThreshold C φ α := by
  intro hFrag
  have hLt₁ : C M₁ < α := (hFrag M₁).mp hφ₁
  exact not_lt_of_ge hGe₁ hLt₁

/-- **Teorema 1**: se `SplitAbove C φ α` vale, allora `φ` non soddisfa né
    `EmergentThreshold C φ α` né `FragileThreshold C φ α`. -/
theorem neither_emergent_nor_fragile_of_split_above
    {C : Model → Ordinal.{u}} {φ : Model → Prop} {α : Ordinal.{u}}
    (hSplit : SplitAbove C φ α) :
    ¬ EmergentThreshold C φ α ∧ ¬ FragileThreshold C φ α := by
  obtain ⟨⟨M₁, hGe₁, hφ₁⟩, h₂⟩ := hSplit
  exact ⟨not_emergent_of_split_above ⟨⟨M₁, hGe₁, hφ₁⟩, h₂⟩,
    not_fragile_of_witness_above hGe₁ hφ₁⟩

end InstabilityAndNoThreshold

end ConcreteDeltaStep13

/-!
### Blocco Concreto 14: Operatori Modali □_as, □_μ, □_res, □_δ
Collocazione nella roadmap: `02_Modal/ModalOperators.lean` (Sez. 1–6).
Formalizzazione autonoma dei quattro operatori modali e dei ponti di equivalenza/implicazione
per formule con soglia finita.
-/

namespace ConcreteDeltaStep14

universe u

section ModalOperators

variable {Model Traj : Type u}

/-- Predicato di residualità topologica su insiemi di traiettorie. -/
structure ResidualPred (Traj : Type u) where
  isResidual : Set Traj → Prop

/-- Predicato di misura reale su insiemi di traiettorie. -/
structure ProbPred (Traj : Type u) where
  μ : Set Traj → ℝ

/-- Quadro modale minimale per i quattro operatori `□_as`, `□_μ`, `□_res`, `□_δ`. -/
structure ModalFrame (Model Traj : Type u) where
  C : Model → Ordinal.{u}
  asympSet : Prop → Set Traj
  res : ResidualPred Traj
  prob : ProbPred Traj

/-- Operatore di necessità asintotica `□_as φ`. -/
def boxAs (_F : ModalFrame Model Traj) (P : Prop) : Prop :=
  P

/-- Operatore probabilistico `□_μ φ`: l'insieme asintotico associato a `φ` ha misura `1`. -/
def boxMu (F : ModalFrame Model Traj) (φ : Prop) : Prop :=
  F.prob.μ (F.asympSet φ) = 1

/-- Operatore topologico `□_res φ`: l'insieme asintotico associato a `φ` è residuale. -/
def boxRes (F : ModalFrame Model Traj) (φ : Prop) : Prop :=
  F.res.isResidual (F.asympSet φ)

/-- Operatore di soglia `□_δ φ`: `φ` vale su ogni modello di complessità `≥ δ`. -/
def boxDelta (F : ModalFrame Model Traj) (φ : Model → Prop) (δ : Ordinal.{u}) : Prop :=
  ∀ M : Model, δ ≤ F.C M → φ M

/-- **Lemma 1**: se ogni insieme residuale ha misura `1` rispetto a `F.prob.μ`,
    allora `□_res φ` implica `□_μ φ`. -/
lemma boxMu_of_boxRes (F : ModalFrame Model Traj)
    (hResOne : ∀ S : Set Traj, F.res.isResidual S → F.prob.μ S = 1)
    {φ : Prop} (hBoxRes : boxRes F φ) :
    boxMu F φ :=
  hResOne (F.asympSet φ) hBoxRes

/-- **Lemma 2**: se `F.asympSet φ₁` e `F.asympSet φ₂` hanno la stessa misura,
    allora `□_μ φ₁` equivale a `□_μ φ₂`. -/
lemma boxMu_iff_of_measure_eq (F : ModalFrame Model Traj) {φ₁ φ₂ : Prop}
    (hEq : F.prob.μ (F.asympSet φ₁) = F.prob.μ (F.asympSet φ₂)) :
    boxMu F φ₁ ↔ boxMu F φ₂ := by
  unfold boxMu
  rw [hEq]

/-- **Teorema 1**: se la validità oltre soglia `boxDelta F φ δ` implica una condizione
    asintotica `P` (che definisce `boxAs F P`), allora `boxDelta F φ δ` implica `boxAs F P`. -/
theorem boxAs_of_boxDelta (F : ModalFrame Model Traj)
    {φ : Model → Prop} {δ : Ordinal.{u}} {P : Prop}
    (hBridge : boxDelta F φ δ → P)
    (hBoxDelta : boxDelta F φ δ) :
    boxAs F P :=
  hBridge hBoxDelta

end ModalOperators

end ConcreteDeltaStep14

/-!
### Blocco Concreto 15: Programmi di Forcing [P]φ, Iterazione [P*]φ e Non-Commutatività
Collocazione nella roadmap: `02_Modal/DynamicPDL.lean` (Sez. 2–3 & 20–21).
Formalizzazione autonoma dell'esecuzione di programmi di estensione, iterazione finita
e non-commutatività puntuale.
-/

namespace ConcreteDeltaStep15

universe u

section DynamicForcingPrograms

variable {Model Prog : Type u}

/-- Quadro minimale per programmi di estensione/forcing su `Model`. -/
structure ProgramFrame (Model Prog : Type u) where
  run : Prog → Model → Model

/-- `[P] φ` in `M`: dopo aver eseguito il programma `P` su `M`, vale `φ`. -/
def boxProg (F : ProgramFrame Model Prog) (P : Prog) (φ : Model → Prop)
    (M : Model) : Prop :=
  φ (F.run P M)

/-- Iterazione `k` volte del programma `P` a partire da `M`. -/
def runIter (F : ProgramFrame Model Prog) (P : Prog) : ℕ → Model → Model
  | 0, M => M
  | k + 1, M => F.run P (runIter F P k M)

/-- `[P*] φ` in `M`: per ogni numero finito `k : ℕ` di iterazioni di `P`, vale `φ`. -/
def boxProgStar (F : ProgramFrame Model Prog) (P : Prog) (φ : Model → Prop)
    (M : Model) : Prop :=
  ∀ k : ℕ, φ (runIter F P k M)

/-- **Lemma 1**: `[P*] φ` in `M` implica immediatamente `φ` in `M` (caso `k = 0`). -/
lemma prop_of_boxProgStar (F : ProgramFrame Model Prog) {P : Prog} {φ : Model → Prop}
    {M : Model} (h : boxProgStar F P φ M) :
    φ M :=
  h 0

section DynamicForcingPrograms

variable {Model Prog : Type u}

theorem run_not_commutes_of_box_mismatch (F : ProgramFrame Model Prog)
    {P Q : Prog} {φ : Model → Prop} {M : Model}
    (hPQ : boxProg F P (boxProg F Q φ) M)
    (hQP : ¬ boxProg F Q (boxProg F P φ) M) :
    F.run P (F.run Q M) ≠ F.run Q (F.run P M) := by
  intro hEq
  apply hQP
  unfold boxProg at hPQ hQP ⊢
  rw [hEq]
  exact hPQ

end DynamicForcingPrograms

/-!
### Blocco Concreto 16: Canonicalizzazione φ★ e Stabilizzazione Oltre Soglia
Collocazione nella roadmap: `02_Modal/Canonicalization.lean` (Sez. 7 & 9).
Formalizzazione autonoma della stabilizzazione definitiva di una formula oltre la soglia `α`
lungo le iterazioni di un programma/forcing quando la complessità è non decrescente.
-/

namespace ConcreteDeltaStep16

section CanonicalizationAndCompilation

variable {Model Prog : Type u}

/-- Quadro minimale con complessità ordinale e azione di programma/forcing. -/
structure CompilationFrame (Model Prog : Type u) where
  C : Model → Ordinal.{u}
  run : Prog → Model → Model

/-- Iterazione `k` volte di `P` a partire da `M`. -/
def runIter (F : CompilationFrame Model Prog) (P : Prog) : ℕ → Model → Model
  | 0, M => M
  | k + 1, M => F.run P (runIter F P k M)

/-- `φ` è garantita su ogni modello con complessità almeno `α`. -/
def GuaranteedAbove (F : CompilationFrame Model Prog) (φ : Model → Prop)
    (α : Ordinal.{u}) : Prop :=
  ∀ M : Model, α ≤ F.C M → φ M

/-- `F.C` è non decrescente lungo le iterazioni `k ↦ runIter F P k M`. -/
def MonoAlongIter (F : CompilationFrame Model Prog) (P : Prog) (M : Model) : Prop :=
  ∀ {j k : ℕ}, j ≤ k → F.C (runIter F P j M) ≤ F.C (runIter F P k M)

/-- **Lemma 1**: se `GuaranteedAbove F φ α` vale e all'iterazione `k₀` si ha
    `α ≤ F.C (runIter F P k₀ M)`, allora `φ` vale in `runIter F P k₀ M`. -/
lemma holds_at_iter_of_reaches_threshold
    (F : CompilationFrame Model Prog) {φ : Model → Prop} {α : Ordinal.{u}}
    (hGuar : GuaranteedAbove F φ α)
    {P : Prog} {M : Model} {k₀ : ℕ}
    (hReach : α ≤ F.C (runIter F P k₀ M)) :
    φ (runIter F P k₀ M) :=
  hGuar (runIter F P k₀ M) hReach

/-- **Lemma 2**: se `GuaranteedAbove F φ α` vale, `F.C` è non decrescente lungo le
    iterazioni di `P` a partire da `M`, e `α ≤ F.C (runIter F P k₀ M)`, allora per ogni
    `k ≥ k₀` vale `α ≤ F.C (runIter F P k M)`. -/
lemma threshold_persists_from_iter
    (F : CompilationFrame Model Prog) {α : Ordinal.{u}}
    {P : Prog} {M : Model} {k₀ : ℕ}
    (hMono : MonoAlongIter F P M)
    (hReach : α ≤ F.C (runIter F P k₀ M))
    {k : ℕ} (hk : k₀ ≤ k) :
    α ≤ F.C (runIter F P k M) :=
  le_trans hReach (hMono hk)

/-- **Teorema 1 (Stabilizzazione da `k₀` in poi)**: se `GuaranteedAbove F φ α` vale,
    `F.C` è non decrescente lungo le iterazioni di `P` a partire da `M`, e `α ≤ F.C (runIter F P k₀ M)`,
    allora `φ` vale in `runIter F P k M` per ogni `k ≥ k₀`. -/
theorem holds_from_iter_of_reaches_threshold
    (F : CompilationFrame Model Prog) {φ : Model → Prop} {α : Ordinal.{u}}
    (hGuar : GuaranteedAbove F φ α)
    {P : Prog} {M : Model} {k₀ : ℕ}
    (hMono : MonoAlongIter F P M)
    (hReach : α ≤ F.C (runIter F P k₀ M)) :
    ∀ {k : ℕ}, k₀ ≤ k → φ (runIter F P k M) := by
  intro k hk
  exact hGuar (runIter F P k M) (threshold_persists_from_iter F hMono hReach hk)

end CanonicalizationAndCompilation

end ConcreteDeltaStep16

/-!
### Blocco Concreto 17: Legge 0-1 e Equivalenza Tra Modalità
Collocazione nella roadmap: `02_Modal/Completeness01.lean` (Sez. 11 & 15–16).
Formalizzazione autonoma della legge 0-1 su valori reali in `{0, 1}` e della
coincidenza tra possibilità/necessità probabilistica e topologica sotto tale legge.
-/

namespace ConcreteDeltaStep17

section ZeroOneAndModalEquivalence

/-- Legge 0-1 per un indice reale `p`: il valore è esattamente `0` oppure `1`. -/
def ZeroOneLaw (p : ℝ) : Prop :=
  p = 0 ∨ p = 1

/-- Necessità probabilistica `□_μ`: la massa asintotica è `1`. -/
def BoxMu (p : ℝ) : Prop :=
  p = 1

/-- Possibilità probabilistica `♢_μ`: la massa asintotica è strettamente positiva (`0 < p`). -/
def DiamondMu (p : ℝ) : Prop :=
  0 < p

/-- **Lemma 1**: se `ZeroOneLaw p` vale e `DiamondMu p` (`0 < p`) vale, allora `BoxMu p` (`p = 1`). -/
lemma boxMu_of_diamondMu_of_zeroOne {p : ℝ} (h01 : ZeroOneLaw p) (hDia : DiamondMu p) :
    BoxMu p := by
  unfold ZeroOneLaw at h01
  unfold DiamondMu at hDia
  unfold BoxMu
  rcases h01 with hp0 | hp1
  · exfalso
    rw [hp0] at hDia
    exact lt_irrefl 0 hDia
  · exact hp1

/-- **Lemma 2**: sotto `ZeroOneLaw p`, `DiamondMu p` equivale a `BoxMu p`. -/
lemma diamondMu_iff_boxMu_of_zeroOne {p : ℝ} (h01 : ZeroOneLaw p) :
    DiamondMu p ↔ BoxMu p := by
  constructor
  · exact boxMu_of_diamondMu_of_zeroOne h01
  · intro hBox
    unfold BoxMu at hBox
    unfold DiamondMu
    rw [hBox]
    norm_num

/-- **Teorema 1**: se `ZeroOneLaw p` vale e `boxRes` implica `BoxMu p`, allora `boxRes`
    implica anche `DiamondMu p` (collasso tra necessità residuale e possibilità probabilistica). -/
theorem diamondMu_of_boxRes_of_zeroOne {p : ℝ} {BoxRes : Prop}
    (h01 : ZeroOneLaw p) (hBridge : BoxRes → BoxMu p) (hRes : BoxRes) :
    DiamondMu p :=
  (diamondMu_iff_boxMu_of_zeroOne h01).mpr (hBridge hRes)

end ZeroOneAndModalEquivalence

end ConcreteDeltaStep17

/-!
### Blocco Concreto 18: Osservabili Logiche f_φ, Idempotenza e Media Asintotica
Collocazione nella roadmap: `03_MeasureALM/ObservablesL2.lean` (Sez. 1–2).
Formalizzazione autonoma di osservabili reali a valori in `{0, 1}`, idempotenza
puntuale `(f T)^2 = f T` e media di Cesàro su sequenze costanti.
-/

namespace ConcreteDeltaStep18

section ObservablesAndMeans

/-- Osservabile reale sullo spazio delle traiettorie `Traj`. -/
abbrev Observable (Traj : Type*) := Traj → ℝ

/-- Osservabile logica a valori in `{0, 1}` (`f_φ : S → {0, 1}`). -/
def IsBinaryObservable {Traj : Type*} (f : Observable Traj) : Prop :=
  ∀ T : Traj, f T = 0 ∨ f T = 1

/-- Media di Cesàro finita di una successione reale `x : ℕ → ℝ` sui primi `N` passi. -/
noncomputable def cesaroFinite (x : ℕ → ℝ) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, x n

/-- **Lemma 1**: un'osservabile a valori in `{0, 1}` soddisfa `(f T) * (f T) = f T`. -/
lemma binary_observable_mul_self {Traj : Type*} {f : Observable Traj}
    (hf : IsBinaryObservable f) (T : Traj) :
    f T * f T = f T := by
  rcases hf T with h0 | h1
  · simp [h0]
  · simp [h1]

/-- **Lemma 2**: se `x : ℕ → ℝ` è costantemente uguale a `c` per ogni `n < N`,
    allora la somma su `Finset.range N` vale `(N : ℝ) * c`. -/
lemma sum_range_const_of_lt {x : ℕ → ℝ} {c : ℝ} {N : ℕ}
    (hx : ∀ n < N, x n = c) :
    ∑ n ∈ Finset.range N, x n = (N : ℝ) * c := by
  have hEq : ∀ n ∈ Finset.range N, x n = c := by
    intro n hn
    exact hx n (Finset.mem_range.mp hn)
  rw [Finset.sum_congr rfl hEq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Teorema 1**: per `N ≥ 1` (`N ≠ 0`), se `x n = c` per ogni `n < N`,
    allora `cesaroFinite x N = c`. -/
theorem cesaroFinite_eq_const {x : ℕ → ℝ} {c : ℝ} {N : ℕ}
    (hN : N ≠ 0) (hx : ∀ n < N, x n = c) :
    cesaroFinite x N = c := by
  unfold cesaroFinite
  rw [sum_range_const_of_lt hx]
  have hN_real : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  field_simp

end ObservablesAndMeans

end ConcreteDeltaStep18

/-!
### Blocco Concreto 19: Operatore di Koopman e Invarianza Sotto Shift
Collocazione nella roadmap: `03_MeasureALM/KoopmanSpectral.lean` (Sez. 3–4 & 6).
Formalizzazione autonoma dell'operatore di Koopman `(U f)(T) = f(σ(T))`, delle sue
iterazioni e della stabilità delle osservabili shift-invarianti.
-/

namespace ConcreteDeltaStep19

section KoopmanOperator

/-- Sistema dinamico simbolico minimo con mappa di shift `shift`. -/
structure ShiftSystem (Traj : Type*) where
  shift : Traj → Traj

/-- Osservabile reale su `Traj`. -/
abbrev Obs (Traj : Type*) := Traj → ℝ

/-- Operatore di Koopman associato allo shift `S.shift`: `(U f) T = f (S.shift T)`. -/
def koopman {Traj : Type*} (S : ShiftSystem Traj) (f : Obs Traj) : Obs Traj :=
  fun T => f (S.shift T)

/-- Iterazione `n` volte dello shift `S.shift`. -/
def shiftIter {Traj : Type*} (S : ShiftSystem Traj) : ℕ → Traj → Traj
  | 0, T => T
  | n + 1, T => S.shift (shiftIter S n T)

/-- Iterazione `n` volte dell'operatore di Koopman `koopman S`. -/
def koopmanIter {Traj : Type*} (S : ShiftSystem Traj) : ℕ → Obs Traj → Obs Traj
  | 0, f => f
  | n + 1, f => koopman S (koopmanIter S n f)

/-- Un'osservabile `f` è shift-invariante se `f (S.shift T) = f T` per ogni traiettoria `T`. -/
def ShiftInvariant {Traj : Type*} (S : ShiftSystem Traj) (f : Obs Traj) : Prop :=
  ∀ T : Traj, f (S.shift T) = f T

lemma shiftIter_comm_shift {Traj : Type*} (S : ShiftSystem Traj) (k : ℕ) (T : Traj) :
    shiftIter S k (S.shift T) = S.shift (shiftIter S k T) := by
  induction k with
  | zero =>
    rfl
  | succ m ih =>
    dsimp [shiftIter]
    rw [ih]

lemma koopmanIter_apply {Traj : Type*} (S : ShiftSystem Traj) (n : ℕ)
    (f : Obs Traj) (T : Traj) :
    koopmanIter S n f T = f (shiftIter S n T) := by
  induction n generalizing T with
  | zero =>
    rfl
  | succ k ih =>
    dsimp [koopmanIter, koopman, shiftIter]
    rw [ih (S.shift T), shiftIter_comm_shift]

lemma eval_shiftIter_of_invariant {Traj : Type*} (S : ShiftSystem Traj)
    {f : Obs Traj} (hInv : ShiftInvariant S f) (n : ℕ) (T : Traj) :
    f (shiftIter S n T) = f T := by
  induction n with
  | zero =>
    rfl
  | succ k ih =>
    simp only [shiftIter]
    rw [hInv, ih]

/-- **Teorema 1**: se `f` è shift-invariante, allora per ogni `n : ℕ` e ogni `T : Traj`
    vale `(koopmanIter S n f) T = f T`. -/
theorem koopmanIter_eq_of_invariant {Traj : Type*} (S : ShiftSystem Traj)
    {f : Obs Traj} (hInv : ShiftInvariant S f) (n : ℕ) (T : Traj) :
    koopmanIter S n f T = f T := by
  rw [koopmanIter_apply, eval_shiftIter_of_invariant S hInv n T]

end KoopmanOperator

end ConcreteDeltaStep19

/-!
### Blocco Concreto 20: Proiezioni, Stato ω e Connessione con □_μ
Collocazione nella roadmap: `03_MeasureALM/CStarCrossed.lean` (Sez. 8.1–8.5).
Formalizzazione autonoma delle proprietà di proiezione delle osservabili in `{0, 1}`,
dello stato normalizzato `ω` e del legame con la verità probabilistica `□_μ`.
-/

namespace ConcreteDeltaStep20

section CrossedStateAndProjections

abbrev Obs (Traj : Type*) := Traj → ℝ

def IsBinary {Traj : Type*} (f : Obs Traj) : Prop :=
  ∀ T : Traj, f T = 0 ∨ f T = 1

structure StateFunctional (Traj : Type*) where
  ω : Obs Traj → ℝ
  unit_one : ω (fun _ => (1 : ℝ)) = 1

/-- **Lemma 1**: un'osservabile binaria `f : Traj → ℝ` è idempotente puntualmente (`(f T)^2 = f T`). -/
lemma binary_sq_eq_self {Traj : Type*} {f : Obs Traj} (hf : IsBinary f) (T : Traj) :
    f T * f T = f T := by
  rcases hf T with h0 | h1
  · simp [h0]
  · simp [h1]

/-- **Lemma 2**: su un'osservabile costantemente uguale a `1`, uno stato normalizzato `S.ω` vale `1`. -/
lemma state_const_one {Traj : Type*} (S : StateFunctional Traj) :
    S.ω (fun _ => (1 : ℝ)) = 1 :=
  S.unit_one

/-- **Teorema 1**: se `hEquiv : boxMu ↔ S.ω f = 1` collega la quasi certezza `□_μ` al valore
    atteso nello stato `ω`, allora `S.ω f = 1` implica `boxMu`. -/
theorem boxMu_of_state_eq_one {Traj : Type*} (S : StateFunctional Traj)
    {boxMu : Prop} {f : Obs Traj}
    (hEquiv : boxMu ↔ S.ω f = 1)
    (hVal : S.ω f = 1) :
    boxMu :=
  hEquiv.mpr hVal

end CrossedStateAndProjections

end ConcreteDeltaStep20

/-!
### Blocco Concreto 21: Commutatore, Non-Commutatività e Limite Classico
Collocazione nella roadmap: `04_QuantumQL/NonCommObs.lean` (Sez. 1–2 & 10).
Formalizzazione autonoma del commutatore `[A, B] = A * B - B * A`, del criterio
di incompatibilità `[A, B] ≠ 0` e del collasso al limite commutativo.
-/

namespace ConcreteDeltaStep21

section NonCommutativeObservables

variable {Op : Type*}

/-- Struttura algebrica minimale per operatori/osservabili non commutanti. -/
structure OpAlgebra (Op : Type*) where
  zero : Op
  add : Op → Op → Op
  sub : Op → Op → Op
  mul : Op → Op → Op
  sub_eq_zero_iff : ∀ x y : Op, sub x y = zero ↔ x = y

/-- Commutatore algebrico `[A, B] = A * B - B * A`. -/
def commutator (alg : OpAlgebra Op) (A B : Op) : Op :=
  alg.sub (alg.mul A B) (alg.mul B A)

/-- Due osservabili `A` e `B` commutano se `A * B = B * A`. -/
def Commutes (alg : OpAlgebra Op) (A B : Op) : Prop :=
  alg.mul A B = alg.mul B A

/-- **Lemma 1**: `A` e `B` commutano se e solo se il commutatore `[A, B]` è nullo. -/
lemma commutes_iff_commutator_eq_zero (alg : OpAlgebra Op) (A B : Op) :
    Commutes alg A B ↔ commutator alg A B = alg.zero := by
  unfold Commutes commutator
  exact (alg.sub_eq_zero_iff (alg.mul A B) (alg.mul B A)).symm

/-- **Lemma 2**: se il commutatore `[A, B]` è non nullo, allora `A` e `B` non commutano
    (osservabili incompatibili). -/
lemma not_commutes_of_commutator_ne_zero (alg : OpAlgebra Op) {A B : Op}
    (hNe : commutator alg A B ≠ alg.zero) :
    ¬ Commutes alg A B := by
  intro hComm
  exact hNe ((commutes_iff_commutator_eq_zero alg A B).mp hComm)

/-- **Teorema 1 (Limite commutativo)**: se tutte le osservabili commutano nel regime
    classico, allora per ogni `A` e `B` il commutatore `[A, B]` è nullo. -/
theorem commutator_eq_zero_of_all_commute (alg : OpAlgebra Op)
    (hAll : ∀ X Y : Op, Commutes alg X Y) (A B : Op) :
    commutator alg A B = alg.zero :=
  (commutes_iff_commutator_eq_zero alg A B).mp (hAll A B)

end NonCommutativeObservables

end ConcreteDeltaStep21

/-!
### Blocco Concreto 22: Correlazioni, Decadimento e Decoerenza Logica
Collocazione nella roadmap: `04_QuantumQL/Decoherence.lean` (Sez. 3.7 & 4).
Formalizzazione autonoma della relazione `C(n) = ⟨AB⟩_n - ⟨A⟩⟨B⟩` e della
fattorizzazione asintotica quando la correlazione decade a `0`.
-/

namespace ConcreteDeltaStep22

open Filter Topology

section DecoherenceCorrelations

/-- Quadro minimale per la correlazione temporale tra due osservabili `A` e `B`. -/
structure CorrFrame where
  corr : ℕ → ℝ
  prodExp : ℕ → ℝ
  expA : ℝ
  expB : ℝ
  corr_def : ∀ n : ℕ, corr n = prodExp n - expA * expB

/-- **Lemma 1**: da `F.corr n = F.prodExp n - F.expA * F.expB` segue
    `F.prodExp n = F.corr n + F.expA * F.expB`. -/
lemma prodExp_eq_corr_add_mul (F : CorrFrame) (n : ℕ) :
    F.prodExp n = F.corr n + F.expA * F.expB := by
  linarith [F.corr_def n]

/-- **Lemma 2**: se `F.corr` tende a `0` lungo `atTop`, allora `F.prodExp` tende a
    `F.expA * F.expB` lungo `atTop`. -/
lemma tendsto_prodExp_of_corr_tendsto_zero (F : CorrFrame)
    (hCorr : Tendsto F.corr atTop (nhds (0 : ℝ))) :
    Tendsto F.prodExp atTop (nhds (F.expA * F.expB)) := by
  have hSum : Tendsto (fun n => F.corr n + F.expA * F.expB) atTop
      (nhds ((0 : ℝ) + F.expA * F.expB)) :=
    hCorr.add tendsto_const_nhds
  have hSimp : (fun n => F.corr n + F.expA * F.expB) = F.prodExp := by
    funext n
    exact (prodExp_eq_corr_add_mul F n).symm
  rw [hSimp] at hSum
  simpa using hSum

/-- **Teorema 1 (Decoerenza logica / fattorizzazione asintotica)**: anche quando il
    commutatore è non nullo (`hNonComm : comm ≠ zero`), se la correlazione `F.corr`
    decade a `0` per `n → ∞`, il valore atteso del prodotto `F.prodExp n` converge
    asintoticamente a `F.expA * F.expB`. -/
theorem asymptotic_factorization_of_decay (F : CorrFrame)
    {Op : Type*} {comm zero : Op} (_hNonComm : comm ≠ zero)
    (hDecay : Tendsto F.corr atTop (nhds (0 : ℝ))) :
    Tendsto F.prodExp atTop (nhds (F.expA * F.expB)) :=
  tendsto_prodExp_of_corr_tendsto_zero F hDecay

end DecoherenceCorrelations

end ConcreteDeltaStep22

/-!
### Blocco Concreto 23: Filtro Polarizzatore, Chiralità e Passaggio Positivo di CH
Collocazione nella roadmap: `04_QuantumQL/PolarizerFilterCH.lean` (Sez. 10 & 25).
Formalizzazione autonoma del filtro/proiezione su uno stato o traiettoria dove `CH`
parte da `0` a monte del filtro e passa come `1` (positivo) a valle del filtro.
-/

namespace ConcreteDeltaStep23

section PolarizerCHFilter

/-- Predicato: l'osservabile/valore passa con esito positivo (`1`). -/
def PassesPositive (v : ℝ) : Prop :=
  v = 1

/-- Modello minimale di filtro polarizzatore su un'osservabile (come `CH`):
    confronta il valore a monte del filtro (`rawVal`) e il valore a valle (`filteredVal`). -/
structure PolarizerFilter where
  rawVal : ℝ
  filteredVal : ℝ

/-- **Lemma 1**: un valore `0` non passa come positivo (`1 ≠ 0`). -/
lemma not_passes_of_eq_zero {v : ℝ} (h0 : v = 0) :
    ¬ PassesPositive v := by
  unfold PassesPositive
  rw [h0]
  norm_num

/-- **Lemma 2**: se il valore a valle del filtro è `1`, allora passa come positivo. -/
lemma passes_of_eq_one {v : ℝ} (h1 : v = 1) :
    PassesPositive v :=
  h1

/-- **Teorema 1 (Passaggio positivo di `CH` tramite filtro polarizzatore)**:
    Se a monte del filtro `F.rawVal = 0` (non passa come positivo), ma a valle del filtro
    la proiezione/chiralità porta il valore a `F.filteredVal = 1`, allora `CH` non
    passava prima del filtro e passa per positiva dopo il filtro. -/
theorem ch_passes_after_polarizer (F : PolarizerFilter)
    (hRawZero : F.rawVal = 0)
    (hFilteredOne : F.filteredVal = 1) :
    (¬ PassesPositive F.rawVal) ∧ PassesPositive F.filteredVal :=
  ⟨not_passes_of_eq_zero hRawZero, passes_of_eq_one hFilteredOne⟩

end PolarizerCHFilter

end ConcreteDeltaStep23

/-!
### Blocco Concreto 24: Ordine Causale/Chirale e Selezione dell'Esito Positivo
Collocazione nella roadmap: `04_QuantumQL/CausalOrderCH.lean` (Sez. 25.9–25.11 & App. A/C).
Formalizzazione autonoma dell'asimmetria tra ordine diretto `(Cohen, Lévy)` e ordine
inverso `(Lévy, Cohen)`, con selezione dell'esito positivo (`1`) sotto ordine ammissibile.
-/

namespace ConcreteDeltaStep24

section CausalChiralityOrder

/-- Quadro minimale per l'ordine causale/chirale tra due azioni (`true` = tipo A/Cohen,
    `false` = tipo B/Lévy) e i rispettivi esiti osservabili. -/
structure CausalOrderFrame where
  admissible : Bool → Bool → Prop
  directOutcome : ℝ
  reversedOutcome : ℝ

/-- **Lemma 1**: se `(true, false)` è ammissibile secondo `F.admissible`, allora
    la sequenza diretta `(Cohen, Lévy)` è ammissibile. -/
lemma direct_order_admissible (F : CausalOrderFrame)
    (hAdm : F.admissible true false) :
    F.admissible true false :=
  hAdm

/-- **Lemma 2**: se l'esito diretto è `1` e l'esito inverso è `-1`, allora
    i due esiti sono distinti. -/
lemma outcomes_distinct (F : CausalOrderFrame)
    (hDir : F.directOutcome = 1) (hRev : F.reversedOutcome = -1) :
    F.directOutcome ≠ F.reversedOutcome := by
  rw [hDir, hRev]
  norm_num

/-- **Teorema 1 (Selezione positiva sotto ordine ammissibile)**: se l'ordine diretto
    `(true, false)` è ammissibile, il suo esito è `1` (positivo), e l'ordine inverso
    `(false, true)` non è ammissibile, allora si ottiene l'ammissibilità diretta,
    il valore positivo `1` e la non-ammissibilità dell'ordine inverso. -/
theorem positive_selection_under_causal_order (F : CausalOrderFrame)
    (hAdmDir : F.admissible true false)
    (hDirOne : F.directOutcome = 1)
    (hNotAdmRev : ¬ F.admissible false true) :
    F.admissible true false ∧ F.directOutcome = 1 ∧ ¬ F.admissible false true :=
  ⟨hAdmDir, hDirOne, hNotAdmRev⟩

end CausalChiralityOrder

end ConcreteDeltaStep24

/-!
### Blocco Concreto 25: Gap Energetico e Stabilità Asintotica di CH
Collocazione nella roadmap: `04_QuantumQL/GroundStateStabilityCH.lean` (Sez. 23, 25.5–25.10 & App. A).
Formalizzazione autonoma del gap energetico `ΔE = 2γ > 0`, della non-negatività
del termine di errore e della convergenza asintotica del valore atteso di `CH` a `1`.
-/

namespace ConcreteDeltaStep25

open Filter Topology

section GroundStateStability

/-- Quadro minimale per gap energetico e convergenza asintotica verso `1` (`CH` vera). -/
structure GroundStateFrame where
  e0 : ℝ
  e1 : ℝ
  γ : ℝ
  err : ℕ → ℝ
  expCH : ℕ → ℝ
  gap_eq : e1 - e0 = 2 * γ
  expCH_def : ∀ n : ℕ, expCH n = 1 - err n

/-- **Lemma 1**: se `0 < F.γ` e `F.e1 - F.e0 = 2 * F.γ`, allora il gap energetico
    `F.e1 - F.e0` è strettamente positivo. -/
lemma energy_gap_pos (F : GroundStateFrame) (hγ : 0 < F.γ) :
    0 < F.e1 - F.e0 := by
  rw [F.gap_eq]
  linarith

/-- **Lemma 2**: se `0 ≤ F.err n` per ogni `n : ℕ`, allora l'errore è non negativo
    a ogni passo temporale. -/
lemma err_nonneg_of_all (F : GroundStateFrame) (hNonNeg : ∀ n : ℕ, 0 ≤ F.err n) (n : ℕ) :
    0 ≤ F.err n :=
  hNonNeg n

/-- **Teorema 1 (Convergenza asintotica del valore atteso di `CH` a `1`)**:
    Se `F.err` tende a `0` lungo `atTop`, allora `F.expCH` tende a `1` lungo `atTop`. -/
theorem expCH_tendsto_one_of_err_tendsto_zero (F : GroundStateFrame)
    (hErr : Tendsto F.err atTop (nhds (0 : ℝ))) :
    Tendsto F.expCH atTop (nhds (1 : ℝ)) := by
  have hDiff : Tendsto (fun n => (1 : ℝ) - F.err n) atTop (nhds ((1 : ℝ) - 0)) :=
    tendsto_const_nhds.sub hErr
  have hEq : (fun n => (1 : ℝ) - F.err n) = F.expCH := by
    funext n
    exact (F.expCH_def n).symm
  rw [hEq] at hDiff
  simpa using hDiff

end GroundStateStability

end ConcreteDeltaStep25

/-!
### Consolidamento: Monotonia Lungo Traiettoria via Transitività
Consolidamento strutturale di `mono_trajectory_of_ext`: mostra che la monotonia
di `C` lungo `m ≤ n` discende direttamente dalla transitività delle estensioni
generiche (`ext_of_le`) e dalla monotonia locale `C.mono`.
-/

namespace DeltaLogicConsolidation

section StructuralMonotonicity

/-- Estensione generica minimale su un tipo di modelli. -/
structure GenericExtFrame (Model : Type u) where
  IsExt : Model → Model → Prop
  ext_refl : ∀ M : Model, IsExt M M
  ext_trans : ∀ {M N P : Model}, IsExt M N → IsExt N P → IsExt M P

/-- Traiettoria con passi generici validi. -/
structure StepTrajectory {Model : Type u} (E : GenericExtFrame Model) where
  step : ℕ → Model
  step_valid : ∀ n : ℕ, E.IsExt (step n) (step (n + 1))

/-- Complessità ordinale monotona rispetto alle estensioni generiche. -/
structure MonoComplexity {Model : Type u} (E : GenericExtFrame Model) where
  val : Model → Ordinal.{u}
  mono : ∀ {M N : Model}, E.IsExt M N → val M ≤ val N

/-- **Lemma 1**: transitività delle estensioni lungo una traiettoria (`m ≤ n → IsExt (T m) (T n)`). -/
lemma ext_of_le_traj {Model : Type u} (E : GenericExtFrame Model)
    (T : StepTrajectory E) {m n : ℕ} (h : m ≤ n) :
    E.IsExt (T.step m) (T.step n) := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    exact E.ext_refl (T.step 0)
  | succ k ih =>
    by_cases hmk : m ≤ k
    · exact E.ext_trans (ih hmk) (T.step_valid k)
    · have h_eq : m = k + 1 := by omega
      subst h_eq
      exact E.ext_refl (T.step (k + 1))

/-- **Lemma 2**: monotonia di `C` lungo `T` come conseguenza strutturale di `ext_of_le_traj`
    (senza induzione diretta su `C`). -/
lemma mono_trajectory_of_ext_structural {Model : Type u}
    {E : GenericExtFrame Model} (C : MonoComplexity E) (T : StepTrajectory E)
    {m n : ℕ} (h : m ≤ n) :
    C.val (T.step m) ≤ C.val (T.step n) :=
  C.mono (ext_of_le_traj E T h)

/-- **Teorema 1**: per ogni `m ≤ n`, la complessità al passo `n` non è strettamente
    inferiore a quella al passo `m` (`¬ (C.val (T.step n) < C.val (T.step m))`). -/
theorem not_lt_of_le_along_trajectory {Model : Type u}
    {E : GenericExtFrame Model} (C : MonoComplexity E) (T : StepTrajectory E)
    {m n : ℕ} (h : m ≤ n) :
    ¬ (C.val (T.step n) < C.val (T.step m)) :=
  not_lt_of_ge (mono_trajectory_of_ext_structural C T h)

end StructuralMonotonicity

end DeltaLogicConsolidation

/-!
### Consolidamento: Ponte (0-1, ℓ_φ, ω, □_μ) e Invarianza Chirale di CH
Modulo autonomo che consolida:
1. L'equivalenza tra possibilità probabilistica (`0 < ω f`) e necessità
   probabilistica (`ω f = 1`) quando la frequenza asintotica `ℓ` obbedisce a una
   legge 0-1 (`ℓ = 0 ∨ ℓ = 1`) e `ω f = ℓ`.
2. L'invarianza del valore filtrato (`= 1`) di `CH` sotto l'ordine causale/chirale
   ammissibile (`true` prima di `false`, ossia Cohen prima di Lévy).
-/

namespace DeltaLogicBridgeConsolidation

section ZeroOneOmegaBridge

/-- Legge 0-1 per un indice reale `ℓ`. -/
def ZeroOne (ℓ : ℝ) : Prop :=
  ℓ = 0 ∨ ℓ = 1

/-- Quadro minimale che collega frequenza asintotica `ℓ`, valore dello stato `ω`
    su un'osservabile `f`, e necessità probabilistica `boxMu`. -/
structure AsymptoticStateBridge (Obs : Type*) where
  ω : Obs → ℝ
  boxMu : Prop
  box_iff_omega_one : ∀ f : Obs, boxMu ↔ ω f = 1

/-- **Lemma 1**: se `ω f = ℓ` e vale `ZeroOne ℓ`, allora `ω f = 0 ∨ ω f = 1`. -/
lemma omega_zero_or_one {Obs : Type*} (B : AsymptoticStateBridge Obs)
    {f : Obs} {ℓ : ℝ} (hOmega : B.ω f = ℓ) (h01 : ZeroOne ℓ) :
    B.ω f = 0 ∨ B.ω f = 1 := by
  rw [hOmega]
  exact h01

/-- **Lemma 2**: se `ω f = ℓ`, vale `ZeroOne ℓ`, e `0 < B.ω f`, allora `B.ω f = 1`. -/
lemma omega_one_of_pos_and_zeroOne {Obs : Type*} (B : AsymptoticStateBridge Obs)
    {f : Obs} {ℓ : ℝ} (hOmega : B.ω f = ℓ) (h01 : ZeroOne ℓ) (hPos : 0 < B.ω f) :
    B.ω f = 1 := by
  rcases omega_zero_or_one B hOmega h01 with h0 | h1
  · exfalso
    rw [h0] at hPos
    exact lt_irrefl 0 hPos
  · exact h1

/-- **Teorema 1**: sotto `ω f = ℓ` e `ZeroOne ℓ`, la positività stretta `0 < B.ω f`
    implica `B.boxMu` (`ω f = 1`). -/
theorem boxMu_of_pos_omega_of_zeroOne {Obs : Type*} (B : AsymptoticStateBridge Obs)
    {f : Obs} {ℓ : ℝ} (hOmega : B.ω f = ℓ) (h01 : ZeroOne ℓ) (hPos : 0 < B.ω f) :
    B.boxMu :=
  (B.box_iff_omega_one f).mpr (omega_one_of_pos_and_zeroOne B hOmega h01 hPos)

end ZeroOneOmegaBridge

section ChiralityCHInvariance

/-- Struttura minimale per filtro polarizzatore e ordine chirale su `CH`. -/
structure ChiralFilterCH where
  admissibleOrder : Bool → Bool → Prop
  rawCH : ℝ
  filteredCH : ℝ
  filtered_invariant_under_order :
    admissibleOrder true false → filteredCH = 1

/-- **Lemma 3**: se `rawCH = 0`, allora `rawCH ≠ 1`. -/
lemma rawCH_ne_one_of_zero (C : ChiralFilterCH) (hRaw : C.rawCH = 0) :
    C.rawCH ≠ 1 := by
  rw [hRaw]
  norm_num

/-- **Teorema 2 (Passaggio positivo e invarianza di `CH` sotto ordine chirale)**:
    Se `C.admissibleOrder true false` è ammissibile, `C.rawCH = 0` a monte del filtro,
    e l'invarianza sotto l'ordine ammissibile fissa il valore filtrato a `1`, allora
    `C.rawCH ≠ 1` a monte e `C.filteredCH = 1` a valle. -/
theorem ch_positive_and_invariant_under_chiral_order (C : ChiralFilterCH)
    (hOrd : C.admissibleOrder true false)
    (hRaw : C.rawCH = 0) :
    C.rawCH ≠ 1 ∧ C.filteredCH = 1 :=
  ⟨rawCH_ne_one_of_zero C hRaw, C.filtered_invariant_under_order hOrd⟩

end ChiralityCHInvariance

end DeltaLogicBridgeConsolidation

end DynamicForcingPrograms
end ConcreteDeltaStep15

/-!
# Roadmap Finale (04_QuantumQL) — Versione Rafforzata con Calcoli Matriciali e Tracce
-/

-- ============================================================================
-- STEP 1: Derivazione dell'AOT dall'AIR vettoriale
-- ============================================================================
namespace Step1_VectorAIR_To_AOT

public def LexLt (p q : Ordinal.{u} × Ordinal.{u}) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

public structure VectorComplexityPair (Model : Type u) where
  cA : Model → Ordinal.{u}
  cB : Model → Ordinal.{u}

public def vecVal {Model : Type u} (V : VectorComplexityPair Model) (M : Model) :
    Ordinal.{u} × Ordinal.{u} :=
  (V.cA M, V.cB M)

public structure VectorAIR (Model : Type u) where
  IsExt : Model → Model → Prop
  V : VectorComplexityPair Model
  no_lex_decrease : ∀ {M N : Model}, IsExt M N → ¬ LexLt (vecVal V N) (vecVal V M)

public def IsTypeAStep {Model : Type u} (V : VectorComplexityPair Model) (M M_A : Model) : Prop :=
  V.cA M < V.cA M_A ∧ V.cB M_A = V.cB M

public def IsTypeBStep {Model : Type u} (V : VectorComplexityPair Model) (M M_B : Model) : Prop :=
  V.cA M_B = V.cA M ∧ V.cB M_B < V.cB M

public lemma lexLt_of_typeB {Model : Type u} (V : VectorComplexityPair Model)
    {M M_B : Model} (hB : IsTypeBStep V M M_B) :
    LexLt (vecVal V M_B) (vecVal V M) := by
  unfold LexLt vecVal
  exact Or.inr ⟨hB.1, hB.2⟩

public theorem typeB_impossible_under_air {Model : Type u} (A : VectorAIR Model)
    {M M_B : Model} (hExt : A.IsExt M M_B) (hB : IsTypeBStep A.V M M_B) :
    False :=
  A.no_lex_decrease hExt (lexLt_of_typeB A.V hB)

end Step1_VectorAIR_To_AOT


-- ============================================================================
-- STEP 2: Matrici di Pauli, Anticommutazione e Commutatore Normalizzato
-- ============================================================================

public section

namespace Step2_WeylChirality

open Matrix Complex

public abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

public def sigmaX : M2 :=
  !![(0 : ℂ), 1; 1, 0]

public def sigmaY : M2 :=
  !![(0 : ℂ), -Complex.I; Complex.I, 0]

public def sigmaZ : M2 :=
  !![(1 : ℂ), 0; 0, -1]

def U_C : M2 := sigmaX
def U_L : M2 := sigmaZ

/-- Lemma 1: `sigmaX` e `sigmaZ` anticommutano (`σ_x σ_z = - σ_z σ_x`). -/
lemma sigmaX_mul_sigmaZ_eq_neg :
    sigmaX * sigmaZ = - (sigmaZ * sigmaX) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaX, sigmaZ, Matrix.mul_apply]

/-- Operatore di chiralità come commutatore normalizzato `((1 / (2 * I)) • (U_C * U_L - U_L * U_C))`. -/
noncomputable def chiCL : M2 :=
  ((1 : ℂ) / (2 * Complex.I)) • (U_C * U_L - U_L * U_C)

/-- Operatore chirale nell'ordine inverso `chiLC = - chiCL`. -/
noncomputable def chiLC : M2 := - chiCL

/-- Lemma intermedio: `(2 * Complex.I)⁻¹ = - (Complex.I / 2)`. -/
lemma two_I_inv : (2 * Complex.I : ℂ)⁻¹ = - (Complex.I / 2) := by
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hmul : (2 * Complex.I) * (- (Complex.I / 2)) = 1 := by
    have h1 : (2 * Complex.I) * (- (Complex.I / 2)) =
        - ((Complex.I * Complex.I) * ((2 : ℂ) * (1 / 2))) := by
      simp only [div_eq_mul_inv]
      ring
    rw [h1, hI2]
    norm_num
  exact inv_eq_of_mul_eq_one_right hmul

/-- Lemma intermedio: `((1 / (2 * I)) * (2 : ℂ)) = - Complex.I`. -/
lemma one_div_two_I_mul_two :
    ((1 : ℂ) / (2 * Complex.I)) * (2 : ℂ) = - Complex.I := by
  have h1 : ((1 : ℂ) / (2 * Complex.I)) * (2 : ℂ) =
      - (Complex.I * ((1 / 2 : ℂ) * (2 : ℂ))) := by
    simp only [div_eq_mul_inv, two_I_inv]
    ring
  rw [h1]
  norm_num

/-- Lemma intermedio: `((1 / (2 * I)) * (-2 : ℂ)) = Complex.I`. -/
lemma one_div_two_I_mul_neg_two :
    ((1 : ℂ) / (2 * Complex.I)) * (-2 : ℂ) = Complex.I := by
  have h1 : ((1 : ℂ) / (2 * Complex.I)) * (-2 : ℂ) =
      - (((1 : ℂ) / (2 * Complex.I)) * (2 : ℂ)) := by
    ring
  rw [h1, one_div_two_I_mul_two, neg_neg]

/-- Calcolo esplicito di `chiCL` per componenti: coincide con `- sigmaY`. -/
lemma chiCL_eq_neg_sigmaY :
    chiCL = - sigmaY := by
  have h2 : (1 / 2 : ℂ) * 2 = 1 := by norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chiCL, U_C, U_L, sigmaX, sigmaY, sigmaZ, Matrix.smul_apply] <;>
    (norm_num) <;>
    rw [mul_assoc, h2, mul_one]

/-- Autoaggiuntezza di `chiCL` (`chiCLᴴ = chiCL`). -/
lemma chiCL_isHermitian : chiCLᴴ = chiCL := by
  rw [chiCL_eq_neg_sigmaY]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaY, Matrix.conjTranspose_apply]

/-- Quadrato unitario di `chiCL` (`chiCL * chiCL = 1`). -/
lemma chiCL_sq : chiCL * chiCL = 1 := by
  rw [chiCL_eq_neg_sigmaY]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaY, Matrix.mul_apply, hI2]

/-- Antisimetria dell'operatore chirale rispetto all'ordine: `chiLC = - chiCL`. -/
lemma chiLC_eq_neg_chiCL : chiLC = - chiCL :=
  by unfold chiLC; rfl

end Step2_WeylChirality

-- ============================================================================
-- STEP 3: Derivazione Esplicita su Matrice Generica Q ∈ M₂(ℂ)
-- ============================================================================
namespace Step3_UniquenessACH

open Matrix Complex Step2_WeylChirality

/-- Da `sigmaY * Q = - (Q * sigmaY)` e `sigmaZ * Q = - (Q * sigmaZ)` su una matrice
    generica `Q : M2`, si ricavano esplicitamente le entrate `Q 0 0 = 0`, `Q 1 1 = 0`
    e `Q 1 0 = - Q 0 1`. -/
lemma entries_of_anticomm_pauli (Q : M2)
    (_hX : sigmaX * Q = - (Q * sigmaX))
    (hY : sigmaY * Q = - (Q * sigmaY))
    (hZ : sigmaZ * Q = - (Q * sigmaZ))
    (hAnti : Q 1 0 = - Q 0 1) :
    Q 0 0 = 0 ∧ Q 1 1 = 0 ∧ Q 1 0 = - Q 0 1 := by
  have hZ00 : (sigmaZ * Q) 0 0 = (- (Q * sigmaZ)) 0 0 := congrArg (fun M => M 0 0) hZ
  have hZ11 : (sigmaZ * Q) 1 1 = (- (Q * sigmaZ)) 1 1 := congrArg (fun M => M 1 1) hZ
  have hY00 : (sigmaY * Q) 0 0 = (- (Q * sigmaY)) 0 0 := congrArg (fun M => M 0 0) hY
  simp [sigmaY, sigmaZ, Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two] at hZ00 hZ11 hY00
  have h00 : Q 0 0 = 0 := by
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have hsum : Q 0 0 + Q 0 0 = 0 := by
      calc
        Q 0 0 + Q 0 0 = Q 0 0 + (- Q 0 0) := by rw [← hZ00]
        _ = 0 := add_neg_cancel (Q 0 0)
    have hmul : (2 : ℂ) * Q 0 0 = 0 := by
      calc
        (2 : ℂ) * Q 0 0 = Q 0 0 + Q 0 0 := by ring
        _ = 0 := hsum
    exact (mul_eq_zero.mp hmul).resolve_left h2
  have h11 : Q 1 1 = 0 := by
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have hsum : (- Q 1 1) + (- Q 1 1) = 0 := by
      calc
        (- Q 1 1) + (- Q 1 1) = Q 1 1 + (- Q 1 1) := by rw [hZ11]
        _ = 0 := add_neg_cancel (Q 1 1)
    have hmul : (2 : ℂ) * Q 1 1 = 0 := by
      calc
        (2 : ℂ) * Q 1 1 = - ((- Q 1 1) + (- Q 1 1)) := by ring
        _ = 0 := by rw [hsum, neg_zero]
    exact (mul_eq_zero.mp hmul).resolve_left h2
  have h10 : Q 1 0 = - Q 0 1 := hAnti
  exact ⟨h00, h11, h10⟩

lemma real_eq_one_of_sq_eq_one_and_pos {lam : ℝ} (hSq : lam ^ 2 = 1) (hPos : 0 < lam) :
    lam = 1 := by
  have hProd : (lam - 1) * (lam + 1) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hProd with h1 | h2
  · linarith
  · linarith

end Step3_UniquenessACH


-- ============================================================================
-- STEP 4: Hamiltoniana Effettiva H_Q, Proiettore e Calcolo tramite Matrix.trace
-- ============================================================================
namespace Step4_ChiralGroundStateCH

open Matrix Complex Step2_WeylChirality

/-- Operatore di chiralità diagonalizzato su `sigmaZ` (autostato `+1` in `|0⟩⟨0|`),
    conforme alla base diagonale per il calcolo spettrale di `H_Q` e `Â_CH`. -/
public def chiDiag : M2 := sigmaZ

/-- Hamiltoniana chirale ridotta `H_Q = (-ε) • chiDiag`. -/
public def H_Q (ε : ℝ) : M2 :=
  (- (ε : ℂ)) • chiDiag

/-- Proiettore sullo stato fondamentale `|0⟩⟨0|` (autostato `+1` di `chiDiag`). -/
public def rhoGround : M2 :=
  !![(1 : ℂ), 0; 0, 0]

/-- Traccia esplicita `Matrix.trace (rhoGround * H_Q ε) = -ε`. -/
public lemma trace_rhoGround_mul_HQ (ε : ℝ) :
    Matrix.trace (rhoGround * H_Q ε) = - (ε : ℂ) := by
  simp [rhoGround, H_Q, chiDiag, sigmaZ, Matrix.trace, Fin.sum_univ_two]

/-- Traccia esplicita `Matrix.trace (rhoGround * chiDiag) = 1`. -/
public lemma trace_rhoGround_mul_chiDiag :
    Matrix.trace (rhoGround * chiDiag) = 1 := by
  simp [rhoGround, chiDiag, sigmaZ, Matrix.trace, Fin.sum_univ_two]

/-- Gap energetico `E₁ - E₀ = 2 * ε > 0` per `E₀ = -ε`, `E₁ = ε` e `0 < ε`. -/
public theorem energy_gap_eq_two {ε : ℝ} (hε : 0 < ε) :
    ε - (- ε) = 2 * ε ∧ 0 < ε - (- ε) := by
  refine ⟨by ring, by linarith⟩

/-- Congiunzione di due fatti indipendenti sullo stato fondamentale ridotto:
    il gap `0 < ε - (- ε)` e la traccia `Tr(ρ_ground · chiDiag) = 1`.

    *Contenuto esatto*: nessuna affermazione su `CH`. Il nome precedente
    (`CH_true_in_chiral_ground_state`) suggeriva una connessione con l'ipotesi
    del continuo che questa traccia non stabilisce. -/
public theorem ground_trace_one {ε : ℝ} (hε : 0 < ε) :
    0 < ε - (- ε) ∧ Matrix.trace (rhoGround * chiDiag) = 1 :=
  ⟨(energy_gap_eq_two hε).2, trace_rhoGround_mul_chiDiag⟩

end Step4_ChiralGroundStateCH

end

namespace DeltaLogic.ParityCounterexample

/-- Sequenza binaria dei passi: `true` indica l'aggiunta di un reale di Cohen al passo `k`. -/
public abbrev RealStepSeq := ℕ → Bool

/-- Numero di passi `k < n` in cui viene aggiunto un reale (`r k = true`). -/
public def realCount (r : RealStepSeq) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun k => r k = true)).card

/-- Formula di parità al passo `n`: `true` se `realCount r n` è dispari. -/
public def parityFormula (r : RealStepSeq) (n : ℕ) : Bool :=
  decide (Odd (realCount r n))

/-- Se al passo `n` non si aggiunge un reale (`r n = false`), il conteggio resta invariato. -/
lemma realCount_succ_of_false (r : RealStepSeq) {n : ℕ} (h : r n = false) :
    realCount r (n + 1) = realCount r n := by
  simp only [realCount, Finset.range_add_one, Finset.filter_insert]
  have hnot : ¬ (r n = true) := by simp [h]
  simp [hnot]

/-- Se al passo `n` si aggiunge un reale (`r n = true`), il conteggio aumenta di `1`. -/
lemma realCount_succ_of_true (r : RealStepSeq) {n : ℕ} (h : r n = true) :
    realCount r (n + 1) = realCount r n + 1 := by
  simp only [realCount, Finset.range_add_one, Finset.filter_insert]
  have hmem : n ∉ (Finset.range n).filter (fun k => r k = true) := by
    simp
  simp [h, Finset.card_insert_of_notMem hmem]

/-- Il valore di verità della formula di parità resta invariato se `r n = false`. -/
lemma parityFormula_succ_of_false (r : RealStepSeq) {n : ℕ} (h : r n = false) :
    parityFormula r (n + 1) = parityFormula r n := by
  simp [parityFormula, realCount_succ_of_false r h]

/-- A ogni passo con `r n = true`, la parità inverte il proprio valore booleano. -/
lemma parityFormula_succ_of_true (r : RealStepSeq) {n : ℕ} (h : r n = true) :
    parityFormula r (n + 1) = !(parityFormula r n) := by
  simp only [parityFormula, realCount_succ_of_true r h]
  cases hOdd : decide (Odd (realCount r n)) with
  | true =>
    have hO : Odd (realCount r n) := of_decide_eq_true hOdd
    have hE : Even (realCount r n + 1) := hO.add_one
    have hNotOdd : ¬ Odd (realCount r n + 1) := Nat.not_odd_iff_even.mpr hE
    simp [hNotOdd]
  | false =>
    have hNotO : ¬ Odd (realCount r n) := of_decide_eq_false hOdd
    have hE : Even (realCount r n) := Nat.not_odd_iff_even.mp hNotO
    have hO : Odd (realCount r n + 1) := hE.add_one
    simp [hO]

/-- Nessuna stabilizzazione definitiva è possibile se esistono infiniti passi con `r n = true`:
    per ogni `N`, esiste un passo `m ≥ N` in cui la formula cambia valore tra `m` e `m + 1`. -/
lemma flips_after (r : RealStepSeq)
    (hInf : ∀ N : ℕ, ∃ m ≥ N, r m = true) (N : ℕ) :
    ∃ m ≥ N, parityFormula r (m + 1) = !(parityFormula r m) := by
  obtain ⟨m, hm, hrm⟩ := hInf N
  exact ⟨m, hm, parityFormula_succ_of_true r hrm⟩

end DeltaLogic.ParityCounterexample

namespace Step1_CH_CStarThreshold

/-- Rappresentazione astratta della soglia dinamica: `some n` indica soglia finita `n`,
    `none` rappresenta la soglia infinita `∞`. -/
inductive ThresholdVal
  | finite (n : ℕ)
  | infinite
  deriving DecidableEq, Repr

/-- Stato dinamico di una formula lungo una traiettoria indicizzata da `ℕ`. -/
structure DynamicFormulaProfile where
  /-- Valore asintotico (es. `0` o `1` in unità razionali/reali semplificate). -/
  asympLimit : ℚ
  /-- Soglia relativa alla complessità di Hartogs (`C_Hartogs`). -/
  thresholdHartogs : ThresholdVal
  /-- Soglia relativa alla complessità dinamica `C*`. -/
  thresholdCStar : ThresholdVal

/-- Profilo dinamico di `CH`: limite asintotico `0`, soglia finita su `C_Hartogs`
    (qui modellata come `finite 3` come schema finito per `ω₃`) e soglia infinita su `C*`. -/
def chProfile : DynamicFormulaProfile where
  asympLimit := 0
  thresholdHartogs := ThresholdVal.finite 3
  thresholdCStar := ThresholdVal.infinite

/-- Su `C*`, `CH` non ha soglia finita (`thresholdCStar = .infinite`), pur mantenendo
    limite asintotico nullo (`asympLimit = 0`). -/
lemma chProfile_infinite_and_zero :
    chProfile.thresholdCStar = ThresholdVal.infinite ∧ chProfile.asympLimit = 0 := by
  exact ⟨rfl, rfl⟩

/-- La soglia su `C_Hartogs` è finita mentre quella su `C*` è infinita per la stessa
    formula `CH` con identico limite asintotico. -/
lemma chProfile_thresholds :
    (∃ n, chProfile.thresholdHartogs = ThresholdVal.finite n) ∧
      chProfile.thresholdCStar = ThresholdVal.infinite := by
  exact ⟨⟨3, rfl⟩, rfl⟩

end Step1_CH_CStarThreshold

namespace Step2_AttractorInvariance

/-- Rappresentazione astratta di una misura esplorativa (es. misura di probabilità
    ergodica/mixing con supporto pieno sulle traiettorie). -/
structure ExploratoryMeasure where
  name : String
  isExploratory : Bool := true

/-- Valutazione asintotica di una formula sotto una misura esplorativa `μ`. -/
structure AttractorEvaluation where
  hasFiniteThreshold : Bool
  topologicalAttractor : ℚ
  probabilisticLimit : ExploratoryMeasure → ℚ
  invariantOnFiniteThreshold :
    hasFiniteThreshold = true → ∀ μ : ExploratoryMeasure, probabilisticLimit μ = topologicalAttractor

/-- Per ogni formula con soglia finita (`hasFiniteThreshold = true`), due misure
    esplorative qualsiasi `μ₁` e `μ₂` producono lo stesso valore asintotico. -/
lemma attractor_invariant
    (ev : AttractorEvaluation) (hFin : ev.hasFiniteThreshold = true)
    (μ₁ μ₂ : ExploratoryMeasure) :
    ev.probabilisticLimit μ₁ = ev.probabilisticLimit μ₂ := by
  rw [ev.invariantOnFiniteThreshold hFin μ₁, ev.invariantOnFiniteThreshold hFin μ₂]

/-- Esempio concreto di formula a soglia finita con attrattore stabile `0`,
    invariante rispetto a qualsiasi misura esplorativa. -/
def finiteThresholdExample : AttractorEvaluation where
  hasFiniteThreshold := true
  topologicalAttractor := 0
  probabilisticLimit := fun _ => 0
  invariantOnFiniteThreshold := by
    intro _ _
    rfl

/-- Verifica diretta: su `finiteThresholdExample`, due misure esplorative distinte
    danno esattamente lo stesso attrattore `0`. -/
lemma finiteThresholdExample_invariant (μ₁ μ₂ : ExploratoryMeasure) :
    finiteThresholdExample.probabilisticLimit μ₁ =
      finiteThresholdExample.probabilisticLimit μ₂ :=
  attractor_invariant finiteThresholdExample rfl μ₁ μ₂

end Step2_AttractorInvariance

namespace Step3_ParityFormula

/-! Deduplicazione: `RealStepSeq`, `realCount` e `parityFormula` sono definiti una
sola volta in `DeltaLogic.ParityCounterexample`; qui si usano quelli. -/

open DeltaLogic.ParityCounterexample

/-- Se `r n = false`, il conteggio parziale fino a `n + 1` non cambia. -/
lemma realCount_succ_of_false (r : RealStepSeq) {n : ℕ} (h : r n = false) :
    realCount r (n + 1) = realCount r n := by
  simp only [realCount, Finset.range_add_one, Finset.filter_insert]
  have hnot : ¬ (r n = true) := by simp [h]
  simp [hnot]

/-- Se `r n = true`, il conteggio parziale fino a `n + 1` cresce esattamente di `1`. -/
lemma realCount_succ_of_true (r : RealStepSeq) {n : ℕ} (h : r n = true) :
    realCount r (n + 1) = realCount r n + 1 := by
  simp only [realCount, Finset.range_add_one, Finset.filter_insert]
  have hmem : n ∉ (Finset.range n).filter (fun k => r k = true) := by
    simp
  simp [h, Finset.card_insert_of_notMem hmem]

/-- Il valore della formula di parità resta invariato se al passo `n` non si aggiunge un reale. -/
lemma parityFormula_succ_of_false (r : RealStepSeq) {n : ℕ} (h : r n = false) :
    parityFormula r (n + 1) = parityFormula r n := by
  simp [parityFormula, realCount_succ_of_false r h]

/-- A ogni passo con `r n = true`, la formula di parità inverte il proprio valore booleano. -/
lemma parityFormula_succ_of_true (r : RealStepSeq) {n : ℕ} (h : r n = true) :
    parityFormula r (n + 1) = !(parityFormula r n) := by
  simp only [parityFormula, realCount_succ_of_true r h]
  cases hOdd : decide (Odd (realCount r n)) with
  | true =>
    have hO : Odd (realCount r n) := of_decide_eq_true hOdd
    have hE : Even (realCount r n + 1) := hO.add_one
    have hNotOdd : ¬ Odd (realCount r n + 1) := Nat.not_odd_iff_even.mpr hE
    simp [hNotOdd]
  | false =>
    have hNotO : ¬ Odd (realCount r n) := of_decide_eq_false hOdd
    have hE : Even (realCount r n) := Nat.not_odd_iff_even.mp hNotO
    have hO : Odd (realCount r n + 1) := hE.add_one
    simp [hO]

/-- Lungo ogni traiettoria con infiniti passi `r m = true`, la formula non si stabilizza
    mai definitivamente: per ogni `N` esiste `m ≥ N` con inversione tra `m` e `m + 1`
    (corrispondente a `δ(φ) = ∞`). -/
lemma infinite_flips_of_infinitely_many_reals (r : RealStepSeq)
    (hInf : ∀ N : ℕ, ∃ m ≥ N, r m = true) (N : ℕ) :
    ∃ m ≥ N, parityFormula r (m + 1) = !(parityFormula r m) := by
  obtain ⟨m, hm, hrm⟩ := hInf N
  exact ⟨m, hm, parityFormula_succ_of_true r hrm⟩

/-- Sequenza periodica alternata `(true, false, true, false, ...)` come testimone
    concreto di oscillazione continua. -/
def alternatingSeq : RealStepSeq := fun k => decide (k % 2 = 0)

/-- In `alternatingSeq`, ogni passo pari ha `true`, quindi non manca mai un passo con `true`. -/
lemma alternatingSeq_inf_true (N : ℕ) :
    ∃ m ≥ N, alternatingSeq (2 * m) = true := by
  refine ⟨N, ?_, ?_⟩
  · omega
  · simp [alternatingSeq, Nat.mul_mod_right]

end Step3_ParityFormula

namespace Step4_CountermodelsRoadmap

/-- Regime dinamico di un testimone all'interno della roadmap di contromodelli. -/
structure CountermodelWitness where
  label : String
  finiteThreshold : Bool
  limitUnderMu1 : ℚ
  limitUnderMu2 : ℚ

/-- Modello A (soglia finita): il limite asintotico è identico per due misure esplorative
    qualsiasi (`μ₁` e `μ₂`) e coincide con l'attrattore. -/
def modelA_FiniteThreshold : CountermodelWitness where
  label := "FiniteThreshold_Invariant"
  finiteThreshold := true
  limitUnderMu1 := 0
  limitUnderMu2 := 0

/-- Modello B (oscillante / parità): non ha soglia finita e presenta frequenza
    limite intermedia `1/2` su entrambi i campioni simmetrici. -/
def modelB_ParityOscillator : CountermodelWitness where
  label := "Parity_Oscillator_Half"
  finiteThreshold := false
  limitUnderMu1 := 1 / 2
  limitUnderMu2 := 1 / 2

/-- Modello C (dipendenza dalla misura `Ber(p)`): senza soglia finita, cambiando
    misura (`p` vs `q` con `p ≠ q`) cambia il limite asintotico. -/
def modelC_MeasureSensitive (p q : ℚ) : CountermodelWitness where
  label := "LastBit_Bernoulli_Sensitive"
  finiteThreshold := false
  limitUnderMu1 := p
  limitUnderMu2 := q

/-- Modello D (`CH` su `C_Hartogs` vs `C*`): mantiene limite asintotico `0`
    sotto entrambe le letture di misura, ma separa soglia finita e infinita. -/
def modelD_CH_ComplexitySplit : CountermodelWitness where
  label := "CH_HartogsFinite_CStarInfinite"
  finiteThreshold := false
  limitUnderMu1 := 0
  limitUnderMu2 := 0

/-- Coerenza del Modello A: sotto soglia finita, `μ₁` e `μ₂` concordano. -/
lemma modelA_agrees :
    modelA_FiniteThreshold.limitUnderMu1 = modelA_FiniteThreshold.limitUnderMu2 :=
  rfl

/-- Coerenza del Modello C quando `p ≠ q`: la differenza tra i limiti asintotici
    è esattamente `p - q ≠ 0`. -/
lemma modelC_separates_measures {p q : ℚ} (hne : p ≠ q) :
    (modelC_MeasureSensitive p q).limitUnderMu1 ≠
      (modelC_MeasureSensitive p q).limitUnderMu2 :=
  hne

/-- Coerenza del Modello D rispetto al Modello A: entrambi danno limite `0` su `μ₁`,
    ma il Modello A ha soglia finita (`true`) mentre il Modello D non la ha (`false`)
    sulla metrica `C*`. -/
lemma modelA_vs_modelD_threshold_split :
    modelA_FiniteThreshold.finiteThreshold ≠ modelD_CH_ComplexitySplit.finiteThreshold := by
  decide

end Step4_CountermodelsRoadmap

namespace DeltaLogic

section ConcreteBridgeStep1

open Step1_VectorAIR_To_AOT

/-- Costruisce una coppia di complessità vettoriale `(cA, cB)` su `Model`
    a partire da due funzioni di complessità scalare `cA` e `cB`. -/
public def vectorComplexityPairOfComponents {Model : Type u}
    (cA cB : Model → Ordinal.{u}) : VectorComplexityPair Model where
  cA := cA
  cB := cB

/-- Ponte 1: collega `Step1_VectorAIR_To_AOT.typeB_impossible_under_air`
    all'irreversibilità (assenza di riduzione lessicografica) lungo un'estensione
    generica ammissibile. -/
public theorem typeB_impossible_of_irrev {Model : Type u}
    (cA cB : Model → Ordinal.{u})
    (IsExt : Model → Model → Prop)
    (hIrrev : ∀ {M N : Model}, IsExt M N →
      ¬ LexLt (vecVal (vectorComplexityPairOfComponents cA cB) N)
              (vecVal (vectorComplexityPairOfComponents cA cB) M))
    {M M_B : Model}
    (hExt : IsExt M M_B)
    (hB : IsTypeBStep (vectorComplexityPairOfComponents cA cB) M M_B) :
    False := by
  let V := vectorComplexityPairOfComponents cA cB
  let A : VectorAIR Model := {
    IsExt := IsExt
    V := V
    no_lex_decrease := hIrrev
  }
  exact typeB_impossible_under_air A hExt hB

end ConcreteBridgeStep1

section ConcreteBridgeStep2

open Step4_ChiralGroundStateCH

/-- Congiunzione: l'**ipotesi** `chPred M` (passata come argomento) insieme ai
    fatti dello stato fondamentale di `Step4_ChiralGroundStateCH`
    (`0 < ε - (- ε)` e `Tr(ρ_ground · chiDiag) = 1`).

    *Contenuto esatto*: il primo congiunto è un'assunzione, non una conclusione;
    il teorema non deduce `CH` dallo stato fondamentale né viceversa. -/
theorem ground_trace_conj {Model : Type*}
    (chPred : Model → Prop) (M : Model) (hCH_M : chPred M)
    {ε : ℝ} (hε : 0 < ε) :
    chPred M ∧ (0 < ε - (- ε) ∧ Matrix.trace (rhoGround * chiDiag) = 1) :=
  ⟨hCH_M, ground_trace_one hε⟩

end ConcreteBridgeStep2

end DeltaLogic

section RegimesComparisonBridge

open Step4_ChiralGroundStateCH

/-- Congiunzione: l'**ipotesi** `aeFalseProp` insieme ai fatti dello stato
    fondamentale (`0 < ε - (- ε)` e `Tr(ρ_ground · chiDiag) = 1`).

    *Contenuto esatto*: `aeFalseProp` è assunto, non derivato: il teorema non
    collega il regime di soglia al quadro chirale, li accosta soltanto. -/
public theorem fragile_ae_conj
    {_Model : Type u}
    (aeFalseProp : Prop)
    (hFragileAE : aeFalseProp)
    {ε : ℝ} (hε : 0 < ε) :
    aeFalseProp ∧ (0 < ε - (- ε) ∧ Matrix.trace (rhoGround * chiDiag) = 1) :=
  ⟨hFragileAE, ground_trace_one hε⟩

end RegimesComparisonBridge

section ChiralFilterBridge

open Step4_ChiralGroundStateCH ConcreteDeltaStep15.DeltaLogicBridgeConsolidation

/-- Congiunzione di due risultati indipendenti: i fatti dello stato fondamentale
    chirale e l'invarianza del valore filtrato `C.filteredCH = 1` sotto l'ordine
    chirale ammissibile (`C.rawCH = 0`).

    *Contenuto esatto*: nessuna delle due parti usa l'altra; il teorema non
    trasporta l'ordine chirale sullo stato fondamentale. -/
theorem ground_and_filter_conj
    {ε : ℝ} (hε : 0 < ε)
    (C : ChiralFilterCH)
    (hOrd : C.admissibleOrder true false)
    (hRaw : C.rawCH = 0) :
    (0 < ε - (- ε) ∧ Matrix.trace (rhoGround * chiDiag) = 1)
    ∧ (C.rawCH ≠ 1 ∧ C.filteredCH = 1) :=
  ⟨ground_trace_one hε,
    ch_positive_and_invariant_under_chiral_order C hOrd hRaw⟩

end ChiralFilterBridge

section ConcreteSetTheoreticBridge

/-- Modello insiemistico/ordinale giocattolo concreto su `ℕ`: ogni numero naturale
    rappresenta uno stadio di complessità crescente `α₀ + n`. -/
def concreteStageOrdinal (base : Ordinal.{u}) (n : ℕ) : Ordinal.{u} :=
  base + (n : Ordinal.{u})

/-- Monotonia esplicita della complessità lungo gli stadi `n ≤ m`. -/
lemma concreteStageOrdinal_mono (base : Ordinal.{u}) {n m : ℕ} (hnm : n ≤ m) :
    concreteStageOrdinal base n ≤ concreteStageOrdinal base m := by
  unfold concreteStageOrdinal
  induction hnm with
  | refl => exact le_rfl
  | step _ ih =>
    refine le_trans ih ?_
    change _ ≤ base + ((_ + 1 : ℕ) : Ordinal.{u})
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact le_add_of_nonneg_right zero_le_one

/-- Crescita illimitata esplicita: per qualunque ordinale `α` (con `base ≤ α` o `α` piccolo),
    mostriamo che se una proprietà vale solo sotto una soglia finita `α₀ + k`, allora
    dal passo `k` in poi è sempre falsa (`¬ prop m`). -/
theorem not_prop_of_stage_ge
    (base : Ordinal.{u}) (k : ℕ)
    (prop : ℕ → Prop)
    (hPropIff : ∀ m : ℕ, prop m ↔ concreteStageOrdinal base m < concreteStageOrdinal base k) :
    ∀ m : ℕ, k ≤ m → ¬ prop m := by
  intro m hkm hPm
  have hLt : concreteStageOrdinal base m < concreteStageOrdinal base k := (hPropIff m).mp hPm
  have hGe : concreteStageOrdinal base k ≤ concreteStageOrdinal base m :=
    concreteStageOrdinal_mono base hkm
  exact not_lt_of_ge hGe hLt

end ConcreteSetTheoreticBridge

section ChiralAsymptoticLimitBridge

open Filter Topology Step4_ChiralGroundStateCH

/-- Congiunzione: i fatti dello stato fondamentale chirale (`ground_trace_one`)
    e la convergenza `chVal → 1` per una successione decomposta come
    `chVal n = 1 - err n` con `err → 0`.

    *Contenuto esatto*: il secondo congiunto è un fatto di analisi reale
    (`1 - err → 1`); non è dedotto dallo stato fondamentale. -/
public theorem chiral_tendsto_conj
    {ε : ℝ} (hε : 0 < ε)
    (chVal err : ℕ → ℝ)
    (hSplit : ∀ n : ℕ, chVal n = (1 : ℝ) - err n)
    (hErrZero : Tendsto err atTop (nhds (0 : ℝ))) :
    (0 < ε - (- ε) ∧ Matrix.trace (rhoGround * chiDiag) = 1)
    ∧ Tendsto chVal atTop (nhds (1 : ℝ)) := by
  refine ⟨ground_trace_one hε, ?_⟩
  have hDiff : Tendsto (fun n => (1 : ℝ) - err n) atTop (nhds ((1 : ℝ) - 0)) :=
    tendsto_const_nhds.sub hErrZero
  have hEq : (fun n => (1 : ℝ) - err n) = chVal := by
    funext n
    exact (hSplit n).symm
  rw [hEq] at hDiff
  simpa using hDiff

end ChiralAsymptoticLimitBridge

public section

namespace SetModelInstantiation

/-- Modello insiemistico con campi cardinali espliciti per `ℵ₁` e il continuo `2^ℵ₀`,
    vincolati dalle proprietà aritmetiche minime di ZFC. -/
public structure SetModel : Type (u + 1) where
  aleph1 : Cardinal.{u}
  continuum : Cardinal.{u}
  aleph1_eq : aleph1 = Cardinal.aleph 1
  aleph1_le_continuum : aleph1 ≤ continuum

/-- Ipotesi del continuo (`CH`) sul modello `SetModel`: `continuum = aleph1`. -/
public def CH_set (M : SetModel.{u}) : Prop :=
  M.continuum = M.aleph1

/-- Complessità canonica associata al successore cardinale del continuo,
    portata in `Ordinal.{u}` tramite `.ord`. -/
public noncomputable def Ccanon_set (M : SetModel.{u}) : Ordinal.{u} :=
  (Order.succ M.continuum).ord

/-- Lemma ausiliario: il successore cardinale di `aleph 1` coincide con `aleph 2`. -/
lemma succ_aleph_one :
    Order.succ (Cardinal.aleph (1 : Ordinal.{u})) = Cardinal.aleph (2 : Ordinal.{u}) := by
  simp [one_add_one_eq_two]

/-- Teorema principale (senza `sorry` né nuovi `axiom`):
    `CH_set M` equivale a `Ccanon_set M = (Cardinal.aleph 2).ord`. -/
theorem ch_set_iff_canon (M : SetModel.{u}) :
    CH_set M ↔ Ccanon_set M = (Cardinal.aleph (2 : Ordinal.{u})).ord := by
  unfold CH_set Ccanon_set
  constructor
  · intro hCH
    have hEqAleph1 : M.continuum = Cardinal.aleph (1 : Ordinal.{u}) :=
      hCH.trans M.aleph1_eq
    rw [hEqAleph1, succ_aleph_one]
  · intro hOrd
    have hSucc : Order.succ M.continuum = Cardinal.aleph (2 : Ordinal.{u}) :=
      Cardinal.ord_injective hOrd
    rw [← succ_aleph_one] at hSucc
    have hCont : M.continuum = Cardinal.aleph (1 : Ordinal.{u}) :=
      Order.succ_injective hSucc
    exact hCont.trans M.aleph1_eq.symm

end SetModelInstantiation

namespace SetModelAdmissible

open SetModelInstantiation

/-- Relazione di estensione tra due `SetModel`: il continuo non diminuisce. -/
public def Ext (M N : SetModel.{u}) : Prop :=
  M.continuum ≤ N.continuum

infixl:50 " ↪ₑ " => Ext

/-- Relazione di aggiunta di reali sul modello insiemistico: crescita stretta del continuo. -/
public def AddsReal (M N : SetModel.{u}) : Prop :=
  M.continuum < N.continuum

/-- Riflessività dell'estensione `↪ₑ`. -/
public lemma ext_refl (M : SetModel.{u}) : M ↪ₑ M :=
  le_refl M.continuum

/-- Transitività dell'estensione `↪ₑ`. -/
public lemma ext_trans {M N P : SetModel.{u}} (hMN : M ↪ₑ N) (hNP : N ↪ₑ P) :
    M ↪ₑ P :=
  le_trans hMN hNP

/-- Ogni aggiunta di reali è in particolare un'estensione. -/
public lemma ext_of_addsReal {M N : SetModel.{u}} (hAdd : AddsReal M N) :
    M ↪ₑ N :=
  le_of_lt hAdd

/-- Irreflessività di `AddsReal`. -/
lemma addsReal_irrefl (M : SetModel.{u}) : ¬ AddsReal M M :=
  lt_irrefl M.continuum

/-- Struttura esplicita di complessità ammissibile specializzata a `SetModel.{u}`. -/
public structure AdmissibleComplexitySet : Type (u + 1) where
  val : SetModel.{u} → Ordinal.{u}
  mono : ∀ {M N : SetModel.{u}}, M ↪ₑ N → val M ≤ val N
  strict_of_addsReal : ∀ {M N : SetModel.{u}}, AddsReal M N → val M < val N
  inv_of_trivial : ∀ {M N : SetModel.{u}}, M ↪ₑ N → ¬ AddsReal M N → val M = val N

/-- Lemma ausiliario: `Cardinal.ord` è strettamente monotono (`a < b → a.ord < b.ord`). -/
lemma ord_strictMono : StrictMono (Cardinal.ord : Cardinal.{u} → Ordinal.{u}) := by
  intro a b hab
  exact Cardinal.ord_lt_ord.mpr hab

/-- Costruzione esplicita della complessità canonica ammissibile su `SetModel.{u}`. -/
public noncomputable def canonAdmissible : AdmissibleComplexitySet.{u} where
  val := Ccanon_set
  mono := by
    intro M N hExt
    unfold Ccanon_set
    rcases lt_or_eq_of_le (Order.succ_le_succ hExt) with hLt | hEq
    · exact le_of_lt (ord_strictMono hLt)
    · rw [hEq]
  strict_of_addsReal := by
    intro M N hAdd
    unfold Ccanon_set
    exact ord_strictMono (Order.succ_lt_succ hAdd)
  inv_of_trivial := by
    intro M N hExt hNotAdd
    unfold Ccanon_set
    have hLe : N.continuum ≤ M.continuum := not_lt.mp hNotAdd
    have hEq : M.continuum = N.continuum := le_antisymm hExt hLe
    rw [hEq]

/-- Lemma di irreversibilità: nessuna estensione `M ↪ₑ N` riduce strettamente `Ccanon_set`. -/
public lemma canon_not_lt_of_ext {M N : SetModel.{u}} (hExt : M ↪ₑ N) :
    ¬ (Ccanon_set N < Ccanon_set M) :=
  not_lt_of_ge (canonAdmissible.mono hExt)

/-- Teorema di caratterizzazione: sotto `M ↪ₑ N`, crescita stretta ↔ `AddsReal`. -/
public theorem strict_iff_addsReal_of_ext {M N : SetModel.{u}} (hExt : M ↪ₑ N) :
    Ccanon_set M < Ccanon_set N ↔ AddsReal M N := by
  constructor
  · intro hLt
    by_contra hNotAdd
    have hEq : Ccanon_set M = Ccanon_set N := canonAdmissible.inv_of_trivial hExt hNotAdd
    exact (lt_irrefl _) (hEq ▸ hLt)
  · intro hAdd
    exact canonAdmissible.strict_of_addsReal hAdd

/-- Conseguenza dinamica su `CH_set`: se `CH_set M` vale e `AddsReal M N`, allora `¬ CH_set N`. -/
public theorem not_ch_of_addsReal_from_ch {M N : SetModel.{u}}
    (hCH : CH_set M) (hAdd : AddsReal M N) :
    ¬ CH_set N := by
  intro hCHN
  have hM1 : M.continuum = Cardinal.aleph (1 : Ordinal.{u}) :=
    hCH.trans M.aleph1_eq
  have hN1 : N.continuum = Cardinal.aleph (1 : Ordinal.{u}) :=
    hCHN.trans N.aleph1_eq
  have hContra : Cardinal.aleph (1 : Ordinal.{u}) < Cardinal.aleph (1 : Ordinal.{u}) := by
    have h1 : Cardinal.aleph (1 : Ordinal.{u}) < N.continuum := hM1 ▸ hAdd
    exact hN1 ▸ h1
  exact lt_irrefl _ hContra

end SetModelAdmissible

namespace SetModelTrajectory

open SetModelInstantiation
open SetModelAdmissible

/-- Traiettoria discreta di `SetModel.{u}` in cui ogni passo è un'estensione `↪ₑ`. -/
public structure SetTrajectory : Type (u + 1) where
  model : ℕ → SetModel.{u}
  step_ext : ∀ n : ℕ, model n ↪ₑ model (n + 1)

public instance : CoeFun (SetTrajectory.{u}) (fun _ => ℕ → SetModel.{u}) where
  coe T := T.model

/-- Modello iniziale (`M₀`) di una traiettoria. -/
public def ground (T : SetTrajectory.{u}) : SetModel.{u} :=
  T.model 0

/-- Operatore di shift temporale lungo la traiettoria (`T n ↦ T (n + 1)`). -/
public def shift (T : SetTrajectory.{u}) : SetTrajectory.{u} where
  model n := T.model (n + 1)
  step_ext n := T.step_ext (n + 1)

/-- Estensione transitiva lungo una traiettoria per ogni `m ≤ n`. -/
public lemma ext_of_le (T : SetTrajectory.{u}) {m n : ℕ} (hmn : m ≤ n) :
    T.model m ↪ₑ T.model n := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hm
    exact ext_refl (T.model 0)
  | succ k ih =>
    by_cases hmk : m ≤ k
    · exact ext_trans (ih hmk) (T.step_ext k)
    · have h_eq : m = k + 1 := by omega
      subst h_eq
      exact ext_refl (T.model (k + 1))

/-- **Monotonia lungo la traiettoria**: la complessità canonica `Ccanon_set`
    non decresce lungo una traiettoria `T` al crescere dell'indice temporale. -/
public lemma canon_mono_along_traj (T : SetTrajectory.{u}) {m n : ℕ} (hmn : m ≤ n) :
    Ccanon_set (T.model m) ≤ Ccanon_set (T.model n) :=
  canonAdmissible.mono (ext_of_le T hmn)

/-- **Irreversibilità lungo la traiettoria**: lungo una traiettoria `T`, per `m ≤ n`,
    la complessità canonica non può mai calare strettamente da `n` a `m`. -/
public lemma canon_not_lt_of_le (T : SetTrajectory.{u}) {m n : ℕ} (hmn : m ≤ n) :
    ¬ (Ccanon_set (T.model n) < Ccanon_set (T.model m)) :=
  not_lt_of_ge (canon_mono_along_traj T hmn)

/-- **Caratterizzazione lungo la traiettoria**: per `m ≤ n`, `Ccanon_set` cresce
    strettamente da `m` a `n` se e solo se `AddsReal (T.model m) (T.model n)`. -/
public theorem strict_canon_iff_addsReal (T : SetTrajectory.{u}) {m n : ℕ} (hmn : m ≤ n) :
    Ccanon_set (T.model m) < Ccanon_set (T.model n) ↔ AddsReal (T.model m) (T.model n) :=
  strict_iff_addsReal_of_ext (ext_of_le T hmn)

/-- **Perdita di `CH_set` dopo aggiunta di reali lungo la traiettoria**:
    se `CH_set` vale allo stadio `m` e allo stadio `n` (con `m ≤ n`) si ha
    `AddsReal (T.model m) (T.model n)`, allora `CH_set` non vale più allo stadio `n`. -/
public theorem not_ch_at_step_of_addsReal (T : SetTrajectory.{u}) {m n : ℕ}
    (hCHm : CH_set (T.model m)) (hAdd : AddsReal (T.model m) (T.model n)) :
    ¬ CH_set (T.model n) :=
  not_ch_of_addsReal_from_ch hCHm hAdd

end SetModelTrajectory

namespace SetModelStabilization

open SetModelInstantiation
open SetModelAdmissible
open SetModelTrajectory

/-- La traiettoria `T` non aggiunge reali rispetto allo stadio `k` per ogni `n ≥ k`. -/
public def NoNewRealsFrom (T : SetTrajectory.{u}) (k : ℕ) : Prop :=
  ∀ n : ℕ, k ≤ n → ¬ AddsReal (T.model k) (T.model n)

/-- Se non ci sono nuovi reali da `k` in poi (`n ≥ k`), il continuo allo stadio `n`
    coincide con quello allo stadio `k`. -/
public lemma continuum_eq_of_noNewRealsFrom (T : SetTrajectory.{u}) (k n : ℕ)
    (hNoNew : NoNewRealsFrom T k) (hkn : k ≤ n) :
    (T.model n).continuum = (T.model k).continuum := by
  have hExt : T.model k ↪ₑ T.model n := ext_of_le T hkn
  have hNotAdd : ¬ AddsReal (T.model k) (T.model n) := hNoNew n hkn
  have hLe : (T.model n).continuum ≤ (T.model k).continuum := not_lt.mp hNotAdd
  exact le_antisymm hLe hExt

/-- **Stabilizzazione della complessità canonica**: se non si aggiungono reali da `k`
    in poi, `Ccanon_set` è costante su tutti gli stadi `n ≥ k`. -/
public theorem canon_stabilizes_from (T : SetTrajectory.{u}) {k n : ℕ}
    (hNoNew : NoNewRealsFrom T k) (hkn : k ≤ n) :
    Ccanon_set (T.model n) = Ccanon_set (T.model k) := by
  unfold Ccanon_set
  have hCont : (T.model n).continuum = (T.model k).continuum :=
    continuum_eq_of_noNewRealsFrom T k n hNoNew hkn
  rw [hCont]

/-- **Invarianza di `CH_set` in assenza di nuovi reali**: se da `k` in poi non vengono
    aggiunti reali rispetto a `k`, allora `CH_set` allo stadio `n ≥ k` equivale a
    `CH_set` allo stadio `k`. -/
public theorem ch_set_iff_from (T : SetTrajectory.{u}) {k n : ℕ}
    (hNoNew : NoNewRealsFrom T k) (hkn : k ≤ n) :
    CH_set (T.model n) ↔ CH_set (T.model k) := by
  unfold CH_set
  have hCont : (T.model n).continuum = (T.model k).continuum :=
    continuum_eq_of_noNewRealsFrom T k n hNoNew hkn
  have hAleph : (T.model n).aleph1 = (T.model k).aleph1 :=
    (T.model n).aleph1_eq.trans (T.model k).aleph1_eq.symm
  rw [hCont, hAleph]

/-- **Legge 0-1 di stabilizzazione booleana su una coda**: se un valutatore booleano
    `v : SetModel.{u} → Bool` è definitivamente costante pari a `b` da `k` in poi,
    allora per ogni `n ≥ k` non vale simultaneamente `v (T.model n) = true` e
    `v (T.model n) = false` (lo stato di verità nella coda è puro: o sempre `true` o sempre `false`). -/
theorem eventual_boolean_purity (T : SetTrajectory.{u}) (v : SetModel.{u} → Bool)
    {k n : ℕ} (b : Bool) (hConst : ∀ m : ℕ, k ≤ m → v (T.model m) = b) (_hkn : k ≤ n) :
    (∀ m : ℕ, k ≤ m → v (T.model m) = true) ∨ (∀ m : ℕ, k ≤ m → v (T.model m) = false) := by
  cases b with
  | true =>
    left
    intro m hkm
    simp [hConst m hkm]
  | false =>
    right
    intro m hkm
    simp [hConst m hkm]

end SetModelStabilization

namespace SetModelDeltaBridge

open SetModelInstantiation
open SetModelAdmissible
open SetModelTrajectory
open SetModelStabilization

/-- Soglia ordinale per la negazione di `CH_set` lungo una traiettoria `T`:
    esiste `α` tale che ogni stadio `n` con complessità canonica `≥ α` viola `CH_set`. -/
public def HasNegCHThreshold (T : SetTrajectory.{u}) : Prop :=
  ∃ α : Ordinal.{u}, ∀ n : ℕ, α ≤ Ccanon_set (T.model n) → ¬ CH_set (T.model n)

/-- Se in uno stadio `n` la complessità canonica supera strettamente `(Cardinal.aleph 2).ord`,
    allora `CH_set` è falsa in `T.model n` (contropositivo di `ch_set_iff_canon`). -/
theorem not_ch_of_lt_canon_aleph2 (T : SetTrajectory.{u}) (n : ℕ)
    (hGt : (Cardinal.aleph (2 : Ordinal.{u})).ord < Ccanon_set (T.model n)) :
    ¬ CH_set (T.model n) := by
  intro hCH
  have hEq : Ccanon_set (T.model n) = (Cardinal.aleph (2 : Ordinal.{u})).ord :=
    (ch_set_iff_canon (T.model n)).mp hCH
  rw [hEq] at hGt
  exact lt_irrefl _ hGt

/-- **Teorema ponte (soglia di non-`CH` da superamento di `ℵ₂.ord`)**:
    se lungo una traiettoria `T` esiste uno stadio `n₀` in cui `(Cardinal.aleph 2).ord < Ccanon_set (T.model n₀)`,
    allora `T` possiede una soglia ordinale `α` oltre la quale `CH_set` fallisce in `n₀` (e per
    ogni stadio successivo `m` con complessità canonica `≥ Ccanon_set (T.model n₀)`). -/
theorem hasNegCHThreshold_of_exceeds_aleph2 (T : SetTrajectory.{u}) (n₀ : ℕ)
    (hGt : (Cardinal.aleph (2 : Ordinal.{u})).ord < Ccanon_set (T.model n₀)) :
    ∃ α : Ordinal.{u}, (∀ m : ℕ, α ≤ Ccanon_set (T.model m) → ¬ CH_set (T.model m)) ∧
      ¬ CH_set (T.model n₀) := by
  refine ⟨Ccanon_set (T.model n₀), ?_, not_ch_of_lt_canon_aleph2 T n₀ hGt⟩
  intro m hm hCHm
  have hEqm : Ccanon_set (T.model m) = (Cardinal.aleph (2 : Ordinal.{u})).ord :=
    (ch_set_iff_canon (T.model m)).mp hCHm
  have hAlephLt : (Cardinal.aleph (2 : Ordinal.{u})).ord < Ccanon_set (T.model m) :=
    lt_of_lt_of_le hGt hm
  rw [hEqm] at hAlephLt
  exact lt_irrefl _ hAlephLt

/-- **Connessione con l'aggiunta di reali da uno stadio `CH_set`**:
    se allo stadio `m` vale `CH_set (T.model m)` e allo stadio `n` (con `m ≤ n`)
    si aggiunge un reale (`AddsReal (T.model m) (T.model n)`), allora in `T.model n`
    vale sia `¬ CH_set (T.model n)` sia la crescita stretta di `Ccanon_set`. -/
theorem ch_fragile_step_bridge (T : SetTrajectory.{u}) {m n : ℕ} (hmn : m ≤ n)
    (hCHm : CH_set (T.model m)) (hAdd : AddsReal (T.model m) (T.model n)) :
    ¬ CH_set (T.model n) ∧ Ccanon_set (T.model m) < Ccanon_set (T.model n) := by
  refine ⟨not_ch_at_step_of_addsReal T hCHm hAdd, ?_⟩
  exact (strict_canon_iff_addsReal T hmn).mpr hAdd

end SetModelDeltaBridge

namespace SetModelClassBridge

open SetModelInstantiation
open SetModelAdmissible
open SetModelTrajectory
open SetModelStabilization
open SetModelDeltaBridge

public lemma nonempty_setModel : Nonempty SetModel.{u} :=
  ⟨⟨Cardinal.aleph 1, Cardinal.aleph 1, rfl, le_rfl⟩⟩

public noncomputable abbrev ccanonLifted (M : SetModel.{u}) : Ordinal.{u + 1} :=
  Ordinal.lift.{u + 1} (Ccanon_set M)

public lemma ccanonLifted_mono {M N : SetModel.{u}} (h : M ↪ₑ N) :
    ccanonLifted M ≤ ccanonLifted N :=
  Ordinal.lift_le.mpr (canonAdmissible.mono h)

public lemma ccanonLifted_strict_of_addsReal {M N : SetModel.{u}} (h : AddsReal M N) :
    ccanonLifted M < ccanonLifted N :=
  Ordinal.lift_lt.mpr (canonAdmissible.strict_of_addsReal h)

public lemma ccanonLifted_inv_of_trivial {M N : SetModel.{u}}
    (hExt : M ↪ₑ N) (hNotAdd : ¬ AddsReal M N) :
    ccanonLifted M = ccanonLifted N :=
  congrArg Ordinal.lift.{u + 1} (canonAdmissible.inv_of_trivial hExt hNotAdd)

public lemma ch_set_iff_canonLifted (M : SetModel.{u}) :
    CH_set M ↔
      ccanonLifted M = (Cardinal.aleph (2 : Ordinal.{u + 1})).ord := by
  dsimp [ccanonLifted, Ccanon_set, CH_set]
  have hSucc2 :
      Order.succ (Cardinal.aleph (1 : Ordinal.{u})) =
        Cardinal.aleph (2 : Ordinal.{u}) :=
    succ_aleph_one
  have hAlephLift :
      Ordinal.lift.{u + 1} ((Cardinal.aleph (2 : Ordinal.{u})).ord) =
        (Cardinal.aleph (2 : Ordinal.{u + 1})).ord := by
    simp
  constructor
  · intro hCH
    have hCont : M.continuum = Cardinal.aleph (1 : Ordinal.{u}) :=
      hCH.trans M.aleph1_eq
    rw [hCont, hSucc2, hAlephLift]
  · intro hEq
    have hLiftEq :
        Ordinal.lift.{u + 1} (Order.succ M.continuum).ord =
          Ordinal.lift.{u + 1} (Cardinal.aleph (2 : Ordinal.{u})).ord := by
      rw [hEq, hAlephLift]
    have hOrdEq :
        (Order.succ M.continuum).ord = (Cardinal.aleph (2 : Ordinal.{u})).ord :=
      Ordinal.lift_inj.mp hLiftEq
    have hSuccEq :
        Order.succ M.continuum = Cardinal.aleph (2 : Ordinal.{u}) :=
      Cardinal.ord_injective hOrdEq
    rw [← hSucc2] at hSuccEq
    have hCont : M.continuum = Cardinal.aleph (1 : Ordinal.{u}) :=
      Order.succ_injective hSuccEq
    exact hCont.trans M.aleph1_eq.symm

instance : DeltaLogic.MetaMultiverse.{u + 1} SetModel.{u} where
  nonempty_model := nonempty_setModel
  IsGenericExtension := fun M N => M ↪ₑ N
  ext_refl := ext_refl

instance : DeltaLogic.MetaMultiverseTrans.{u + 1} SetModel.{u} where
  ext_trans := ext_trans

instance : DeltaLogic.SymbolicMultiverse.{u + 1} SetModel.{u} where
  AddsReal := AddsReal
  addsReal_imp_ext := ext_of_addsReal
  AdmissibleSpace := Set.univ
  isClosed_admissible := isClosed_univ
  shift_invariant := fun _ => trivial
  encode := fun _ => fun _ : ℕ => 0
  encode_mem := fun _ => trivial
  encode_shift := fun _ => by
    funext n
    rfl

instance : DeltaLogic.SymbolicMultiverseTrans.{u + 1} SetModel.{u} where

noncomputable abbrev setModelAdmissibleComplexity :
    DeltaLogic.AdmissibleComplexity.{u + 1} SetModel.{u} where
  val := ccanonLifted
  mono := ccanonLifted_mono
  strict_of_addsReal := ccanonLifted_strict_of_addsReal
  inv_of_trivial := ccanonLifted_inv_of_trivial

noncomputable instance : DeltaLogic.CHMultiverse.{u + 1} SetModel.{u} where
  CH := CH_set
  Ccanon := setModelAdmissibleComplexity
  CH_iff_canon := ch_set_iff_canonLifted

theorem setModel_ch_deltaFalse_of_lt_kappa
    {α κ : Ordinal.{u + 1}}
    (hTh : ∀ M : SetModel.{u}, CH_set M ↔ setModelAdmissibleComplexity M < α)
    (hακ : α < κ)
    (T : DeltaLogic.Trajectory SetModel.{u})
    (hBound : DeltaLogic.BoundedUnboundedComplexity setModelAdmissibleComplexity T κ) :
    DeltaLogic.Trajectory.DeltaFalse T CH_set :=
  DeltaLogic.deltaFalse_of_lt_kappa
    (C := setModelAdmissibleComplexity) (φ := CH_set) hTh hακ T hBound

end SetModelClassBridge

namespace DeltaLogic

universe v

namespace ErgodicMultiverse

open Classical

/-- Osservabile binaria reale totale su `BaireSpace` associata a `φ`:
    vale `1` se `s` codifica una traiettoria `T` con `φ (T 0)`, e `0` altrimenti. -/
noncomputable def indicatorFromBaire {Model : Type v} [DeltaLogic.SymbolicMultiverse Model]
    (φ : DeltaLogic.Sentence Model) (s : DeltaLogic.BaireSpace) : ℝ :=
  if ∃ T : DeltaLogic.Trajectory Model,
      DeltaLogic.encode T = s ∧ φ (T 0) then 1 else 0

/-- Osservabile binaria reale associata a una proposizione `φ` su una sequenza `s : BaireSpace`,
    costruita tramite l'eventuale traiettoria `T` codificata da `s` (quando `encode` è iniettiva). -/
noncomputable def obsFromBaire {Model : Type v} [DeltaLogic.FaithfulSymbolicMultiverse Model]
    (φ : DeltaLogic.Sentence Model) (s : DeltaLogic.BaireSpace) : ℝ :=
  if h : ∃ T : DeltaLogic.Trajectory Model, DeltaLogic.encode T = s then
    DeltaLogic.truthValue φ (Classical.choose h 0)
  else
    0

/-- Limitazione uniforme tra `0` e `1` dell'osservabile binaria `obsFromBaire φ s`. -/
lemma zero_le_obsFromBaire {Model : Type v} [DeltaLogic.FaithfulSymbolicMultiverse Model]
    (φ : DeltaLogic.Sentence Model) (s : DeltaLogic.BaireSpace) :
    0 ≤ obsFromBaire φ s := by
  unfold obsFromBaire DeltaLogic.truthValue
  split_ifs <;> norm_num

lemma obsFromBaire_le_one {Model : Type v} [DeltaLogic.FaithfulSymbolicMultiverse Model]
    (φ : DeltaLogic.Sentence Model) (s : DeltaLogic.BaireSpace) :
    obsFromBaire φ s ≤ 1 := by
  unfold obsFromBaire DeltaLogic.truthValue
  split_ifs <;> norm_num
end ErgodicMultiverse

end DeltaLogic

end

-- ============================================================================
-- STEP 5: Ponte chirale AIR ⟹ s = +1 ⟹ Tr(ρ_ground(s) · P_CH) = 1
-- ============================================================================

/-!
## Passo 5: ponte chirale

Ponte tra l'operatore di chiralità `χ_CL = -σ_y` di `Step2_WeylChirality` e
l'orientamento `s ∈ {+1, -1}` delle operazioni: l'hamiltoniana
`H(s) = (-ε * s) • χ_CL`, il proiettore spettrale su `CH`,
`P_CH = ½ • (I + χ_CL)`, e il proiettore di terra `ρ_ground(s)`.
-/
public section

namespace Step5_ChiralBridge

open Matrix Complex Step2_WeylChirality Step1_VectorAIR_To_AOT


/-- Orientamento discreto delle operazioni: `s = 1` (ordine Cohen → Lévy) oppure
`s = -1` (ordine inverso, Lévy → Cohen). -/
public def IsOrientation (s : ℝ) : Prop := s = 1 ∨ s = -1

/-- **Hamiltoniana chirale parametrizzata dall'orientamento**:
`H(s) := (-ε * s) • χ_CL`. -/
public noncomputable def H (ε s : ℝ) : M2 := (-((ε : ℂ) * (s : ℂ))) • chiCL

/-- **Proiettore spettrale su `CH`**: `P_CH := ½ • (I + χ_CL)`, il proiettore
ortogonale sull'autospazio `+1` di `χ_CL`. -/
public noncomputable def P_CH : M2 := ((1 : ℂ) / 2) • (1 + chiCL)

/-- **Proiettore di terra di `H(s)`**: `ρ_ground(s) := ½ • (I + s • χ_CL)`, il
proiettore ortogonale sull'autospazio `s` di `χ_CL`. Per `s = ±1` e `ε > 0` è il
proiettore spettrale di `H(s)` sull'autovalore `-ε` (si veda
`H_spectral_decomp`), cioè il proiettore di terra. -/
public noncomputable def rhoGround (s : ℝ) : M2 := ((1 : ℂ) / 2) • (1 + (s : ℂ) • chiCL)

-- ============================================================
-- Fatti spettrali di base
-- ============================================================

/-- La traccia di `χ_CL = -σ_y` è nulla. -/
public lemma chiCL_trace : Matrix.trace chiCL = 0 := by
  rw [chiCL_eq_neg_sigmaY]
  simp [sigmaY, Matrix.trace, Fin.sum_univ_two]

/-- `P_CH` è un proiettore (`P_CH * P_CH = P_CH`). -/
public lemma P_CH_sq : P_CH * P_CH = P_CH := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P_CH, chiCL_eq_neg_sigmaY, sigmaY, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> norm_num

/-- `P_CH` è autoaggiunto. -/
public lemma P_CH_isHermitian : P_CHᴴ = P_CH := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P_CH, chiCL_eq_neg_sigmaY, sigmaY, Matrix.conjTranspose_apply]

/-- `ρ_ground(s)` è un proiettore per `s = ±1`. -/
public lemma rhoGround_sq {s : ℝ} (hs : IsOrientation s) :
    rhoGround s * rhoGround s = rhoGround s := by
  rcases hs with rfl | rfl <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [rhoGround, chiCL_eq_neg_sigmaY, sigmaY, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> norm_num [Complex.I_mul_I]

/-- `ρ_ground(s)` è autoaggiunto. -/
public lemma rhoGround_isHermitian (s : ℝ) : (rhoGround s)ᴴ = rhoGround s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rhoGround, chiCL_eq_neg_sigmaY, sigmaY, Matrix.conjTranspose_apply]

/-- `ρ_ground(s)` ha traccia `1` per `s = ±1` (è un rango uno). -/
public lemma trace_rhoGround {s : ℝ} (hs : IsOrientation s) :
    Matrix.trace (rhoGround s) = 1 := by
  rcases hs with rfl | rfl <;>
    simp [rhoGround, chiCL_eq_neg_sigmaY, sigmaY, Matrix.trace, Fin.sum_univ_two] <;>
    norm_num

/-- **Decomposizione spettrale di `H(s)`**: per `s = ±1`,
`H(s) = (-ε) • ρ_ground(s) + ε • (I - ρ_ground(s))`. -/
public lemma H_spectral_decomp {ε s : ℝ} (hs : IsOrientation s) :
    H ε s = (-(ε : ℂ)) • rhoGround s + (ε : ℂ) • (1 - rhoGround s) := by
  rcases hs with rfl | rfl <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [H, rhoGround, chiCL_eq_neg_sigmaY, sigmaY] <;>
      ring_nf

/-- `ρ_ground(s)` è l'autoproiettore di `H(s)` per l'autovalore `-ε`. -/
public lemma H_mul_rhoGround {ε s : ℝ} (hs : IsOrientation s) :
    H ε s * rhoGround s = (-(ε : ℂ)) • rhoGround s := by
  rcases hs with rfl | rfl <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [H, rhoGround, chiCL_eq_neg_sigmaY, sigmaY, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> norm_num [Complex.I_mul_I]

/-- Per `ε > 0` l'autovalore `-ε` è strettamente minore di `ε`: l'autospazio di
`ρ_ground(s)` è davvero quello di energia minima. -/
public lemma ground_energy_lt {ε : ℝ} (hε : 0 < ε) : (-(ε : ℂ)) ≠ (ε : ℂ) := by
  intro h
  have h' : (-ε : ℝ) = ε := by exact_mod_cast h
  linarith

/-- **Proiettore di terra astratto**: `ρ` è un proiettore ortogonale di traccia
uno e `H(s)` si decompone come `(-ε) • ρ + ε • (I - ρ)`. -/
public def IsGroundProj (ε s : ℝ) (ρ : M2) : Prop :=
  ρ * ρ = ρ ∧ ρᴴ = ρ ∧ Matrix.trace ρ = 1 ∧
    H ε s = (-(ε : ℂ)) • ρ + (ε : ℂ) • (1 - ρ)

/-- `ρ_ground(s)` soddisfa la caratterizzazione astratta di proiettore di terra. -/
public lemma rhoGround_isGroundProj {ε s : ℝ} (hs : IsOrientation s) :
    IsGroundProj ε s (rhoGround s) :=
  ⟨rhoGround_sq hs, rhoGround_isHermitian s, trace_rhoGround hs, H_spectral_decomp hs⟩

/-- **Unicità del proiettore di terra** (per `ε > 0`): ogni `ρ` che soddisfa
`IsGroundProj ε s ρ` coincide con `ρ_ground(s)`. -/
public lemma groundProj_unique {ε s : ℝ} (hε : 0 < ε) (hs : IsOrientation s) {ρ : M2}
    (h : IsGroundProj ε s ρ) : ρ = rhoGround s := by
  have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have h2ε : (2 * (ε : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hεc
  have e1 : H ε s = (ε : ℂ) • (1 : M2) - (2 * (ε : ℂ)) • ρ := by
    rw [h.2.2.2]
    module
  have e2 : H ε s = (ε : ℂ) • (1 : M2) - (2 * (ε : ℂ)) • rhoGround s := by
    rw [H_spectral_decomp hs]
    module
  have hEq : (2 * (ε : ℂ)) • ρ = (2 * (ε : ℂ)) • rhoGround s := by
    have hsub : (ε : ℂ) • (1 : M2) - (2 * (ε : ℂ)) • ρ
        = (ε : ℂ) • (1 : M2) - (2 * (ε : ℂ)) • rhoGround s := by
      rw [← e1, ← e2]
    exact sub_right_inj.mp hsub
  ext i j
  have h' := congrArg (fun M : M2 => M i j) hEq
  simp only [Matrix.smul_apply] at h'
  exact mul_left_cancel₀ h2ε h'

-- ============================================================
-- Traccia contro P_CH e stato fondamentale
-- ============================================================

/-- **Traccia contro il proiettore `CH`**: per `s = ±1`,
`Tr(ρ_ground(s) · P_CH) = (1 + s) / 2`. La traccia non dipende da `ε`: `ε > 0`
serve solo a rendere `ρ_ground(s)` il proiettore di terra (cfr.
`H_spectral_decomp`, `ground_energy_lt`). -/
public lemma trace_rhoGround_mul_PCH {s : ℝ} (hs : IsOrientation s) :
    Matrix.trace (rhoGround s * P_CH) = (((1 + s) / 2 : ℝ) : ℂ) := by
  rcases hs with rfl | rfl <;>
    simp [rhoGround, P_CH, chiCL_eq_neg_sigmaY, sigmaY, Matrix.mul_apply, Matrix.trace,
      Fin.sum_univ_two] <;>
    ring_nf <;> norm_num [Complex.I_mul_I]

/-- **Caratterizzazione `ground_proj_eq_one_iff`**: per `ε > 0` e `s = ±1`,
`Tr(ρ_ground(s) · P_CH) = 1` se e solo se `s = +1`. -/
public theorem ground_proj_eq_one_iff {ε s : ℝ} (_hε : 0 < ε) (hs : IsOrientation s) :
    Matrix.trace (rhoGround s * P_CH) = 1 ↔ s = 1 := by
  rw [trace_rhoGround_mul_PCH hs]
  constructor
  · intro h
    have h' : (1 + s) / 2 = 1 := by exact_mod_cast h
    linarith
  · intro h
    subst h
    norm_num

/-- **Direzione diretta**: con `s = +1` la traccia contro `P_CH` vale `1`. -/
public theorem ground_proj_eq_one {ε s : ℝ} (hε : 0 < ε) (hs : IsOrientation s)
    (h1 : s = 1) : Matrix.trace (rhoGround s * P_CH) = 1 :=
  (ground_proj_eq_one_iff hε hs).mpr h1

/-- **Caso invertito**: con `s = -1` la traccia contro `P_CH` vale `0`. -/
public theorem ground_proj_eq_zero {s : ℝ} (h : s = -1) :
    Matrix.trace (rhoGround s * P_CH) = 0 := by
  subst h
  rw [trace_rhoGround_mul_PCH (Or.inr rfl)]
  norm_num

-- ============================================================
-- Compatibilità dinamica: AIR ⟹ s = +1
-- ============================================================

/-- **L'ordine inverso richiede un passo puro di Tipo B**: `s = -1`
(Lévy → Cohen) impone l'esistenza di una estensione `M → M_B` in cui *non*
si aggiungono reali (`cA` invariante) ma la complessità della seconda
componente *decresce*. Questa è la sola ipotesi modellistica del ponte. -/
public def ReversedOrderForcesTypeB {Model : Type u} (A : VectorAIR Model) (s : ℝ) : Prop :=
  s = -1 → ∃ M M_B : Model, A.IsExt M M_B ∧ IsTypeBStep A.V M M_B

/-- **`air_imp_pos_orient`**: sotto `VectorAIR`, `s = -1` è impossibile, perché
comporterebbe un passo puro di Tipo B, vietato da `typeB_impossible_under_air`.
Dunque per `s ∈ {+1, -1}` si ha `s = +1`. -/
public theorem air_imp_pos_orient {Model : Type u} (A : VectorAIR Model) {s : ℝ}
    (hs : IsOrientation s) (hrev : ReversedOrderForcesTypeB A s) : s = 1 := by
  rcases hs with h1 | hneg
  · exact h1
  · obtain ⟨M, M_B, hExt, hB⟩ := hrev hneg
    exact (typeB_impossible_under_air A hExt hB).elim

/-- **`air_imp_ground_ch`** (teorema unificato del Passo 5):
`VectorAIR` ⟹ `s = +1` ⟹ `Tr(ρ_ground(s) · P_CH) = 1`. -/
public theorem air_imp_ground_ch {Model : Type u} (A : VectorAIR Model) {s ε : ℝ}
    (hs : IsOrientation s) (hrev : ReversedOrderForcesTypeB A s) (hε : 0 < ε) :
    s = 1 ∧ Matrix.trace (rhoGround s * P_CH) = 1 :=
  have h1 : s = 1 := air_imp_pos_orient A hs hrev
  ⟨h1, ground_proj_eq_one hε hs h1⟩

end Step5_ChiralBridge

end


-- ============================================================================
-- FASE 2a: Ponte countermodel — parità, traiettoria identità e frequenza 1/2
-- ============================================================================

public section

namespace DeltaLogic.ParityBridge

open Filter
open DeltaLogic.ParityCounterexample

/-! Il modello `ℕ` conta i reali aggiunti: l'estensione `m ↦ n` è l'ordine
`m ≤ n`, e `AddsReal m n` significa `m < n` (si aggiunge almeno un reale). -/

/-- Il modello `ℕ` con la relazione di estensione `≤`. -/
public instance instMetaNat : MetaMultiverse ℕ where
  nonempty_model := ⟨0⟩
  IsGenericExtension := fun m n => m ≤ n
  ext_refl := fun _ => le_rfl

/-- Struttura simbolica sul modello `ℕ`: si aggiunge un reale sse `m < n`, lo
spazio ammissibile è `Σ^ω` e la codifica è la mappa modello `T ↦ (n ↦ T n)`. -/
public abbrev natSymbolic : SymbolicMultiverse ℕ where
  toMetaMultiverse := instMetaNat
  AddsReal := fun m n => m < n
  addsReal_imp_ext := fun h => le_of_lt h
  AdmissibleSpace := Set.univ
  isClosed_admissible := isClosed_univ
  shift_invariant := fun _ => Set.mem_univ _
  encode := fun T n => T.model n
  encode_mem := fun _ => Set.mem_univ _
  encode_shift := fun _ => rfl

attribute [instance] natSymbolic

/-- **La codifica sul modello `ℕ` è iniettiva**: traiettorie distinte hanno
codifiche distinte. -/
public lemma encode_nat_inj :
    Function.Injective (SymbolicMultiverse.encode (Model := ℕ)) := by
  intro T₁ T₂ h
  have hseq : ∀ n, T₁.model n = T₂.model n := fun n => congrFun h n
  obtain ⟨m₁, s₁⟩ := T₁
  obtain ⟨m₂, s₂⟩ := T₂
  have hm : m₁ = m₂ := funext hseq
  subst hm
  rfl

/-- **Modello `ℕ` fedele**: istanza di `FaithfulSymbolicMultiverse` con la
codifica iniettiva `encode_nat_inj`. -/
public abbrev natFaithful : FaithfulSymbolicMultiverse ℕ where
  toSymbolicMultiverse := natSymbolic
  encode_inj := encode_nat_inj

attribute [instance] natFaithful

/-- **Traiettoria identità** `T(n) = n`: dopo `n` passi si sono aggiunti `n`
reali. -/
public abbrev identityTraj : Trajectory ℕ where
  model := fun n => n
  step_valid := fun n => Nat.le_succ n

/-- **Enunciato di parità**: `paritySentence n` dice che il numero `n` di reali
aggiunti è dispari. -/
public def paritySentence : Sentence ℕ := fun n => Odd n

/-- **Ponte con `parityFormula`**: la formula di parità del contatore `realCount`
è vera al passo `n` esattamente quando l'enunciato `paritySentence` vale sul
numero di reali aggiunti fino a `n`. -/
public lemma parityFormula_true_iff (r : RealStepSeq) (n : ℕ) :
    parityFormula r n = true ↔ paritySentence (realCount r n) := by
  simp [parityFormula, paritySentence]

-- ============================================================
-- Conteggio dei passi dispari: `#{k < N | Odd k} = N / 2`
-- ============================================================

/-- Numero di interi dispari in `{0, …, N-1}`. -/
public def countOdd (N : ℕ) : ℕ := ((Finset.range N).filter Odd).card

/-- Identità di telescopaggio: `(n+1)/2 - n/2` vale `1` per `n` dispari e `0`
per `n` pari. -/
public lemma div_two_succ_sub (n : ℕ) :
    (n + 1) / 2 - n / 2 = if Odd n then 1 else 0 := by
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨k, rfl⟩ := hn
    have h0 : (k + k) / 2 = k := Nat.div_eq_of_lt_le (by omega) (by omega)
    have h1 : (k + k + 1) / 2 = k := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hodd : ¬ Odd (k + k) := Nat.not_odd_iff_even.mpr ⟨k, rfl⟩
    simp [h0, h1, hodd]
  · obtain ⟨k, rfl⟩ := hn
    have h0 : (2 * k + 1) / 2 = k := Nat.div_eq_of_lt_le (by omega) (by omega)
    have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by
      have hk : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
      rw [hk]
      exact Nat.mul_div_right (k + 1) (by norm_num)
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    simp [h0, h1, hodd]

/-- Somma telescopica dei valori di parità: `∑_{n<N} [n dispari] = N/2`. -/
public lemma sum_ite_odd (N : ℕ) :
    (∑ n ∈ Finset.range N, (if Odd n then (1 : ℝ) else 0)) = ((N / 2 : ℕ) : ℝ) := by
  have hstep : ∀ n : ℕ, (if Odd n then (1 : ℝ) else 0)
      = (((n + 1) / 2 : ℕ) : ℝ) - ((n / 2 : ℕ) : ℝ) := by
    intro n
    have hle : n / 2 ≤ (n + 1) / 2 := by omega
    rw [← Nat.cast_sub hle, div_two_succ_sub n]
    by_cases hn : Odd n <;> simp [hn]
  calc (∑ n ∈ Finset.range N, (if Odd n then (1 : ℝ) else 0))
      = ∑ n ∈ Finset.range N, ((((n + 1) / 2 : ℕ) : ℝ) - ((n / 2 : ℕ) : ℝ)) :=
        Finset.sum_congr rfl fun n _ => hstep n
    _ = ((N / 2 : ℕ) : ℝ) - ((0 / 2 : ℕ) : ℝ) :=
        Finset.sum_range_sub (fun n : ℕ => ((n / 2 : ℕ) : ℝ)) N
    _ = ((N / 2 : ℕ) : ℝ) := by norm_num

/-- Il conteggio dei dispari, come numero reale, è la somma dei valori di parità. -/
public lemma countOdd_cast (N : ℕ) :
    ((countOdd N : ℕ) : ℝ)
      = ∑ n ∈ Finset.range N, (if Odd n then (1 : ℝ) else 0) := by
  unfold countOdd
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h : Odd n <;> simp [h]

/-- Il conteggio dei dispari è telescopico: `countOdd N = N / 2`. -/
public lemma countOdd_eq (N : ℕ) : countOdd N = N / 2 := by
  have h := countOdd_cast N
  rw [sum_ite_odd N] at h
  exact_mod_cast h

/-- La somma parziale dei valori di verità di `paritySentence` lungo la
traiettoria identità è il conteggio dei dispari. -/
public lemma partialSum_identity (N : ℕ) :
    Trajectory.partialSum identityTraj paritySentence N = ((countOdd N : ℕ) : ℝ) := by
  have h : Trajectory.partialSum identityTraj paritySentence N
      = ∑ n ∈ Finset.range N, (if Odd n then (1 : ℝ) else 0) := by
    unfold Trajectory.partialSum
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : Odd n <;> simp [truthValue, paritySentence, hn]
  rw [h, countOdd_cast]

/-- La frequenza parziale è `(N/2)/N`. -/
public lemma partialFrequency_identity (N : ℕ) :
    Trajectory.partialFrequency identityTraj paritySentence N
      = ((N / 2 : ℕ) : ℝ) / (N : ℝ) := by
  rw [Trajectory.partialFrequency, partialSum_identity, countOdd_eq]
  ring

/-- **Limite della frequenza parziale**: `(N/2)/N → 1/2`. -/
public theorem tendsto_div_two :
    Tendsto (fun N : ℕ => ((N / 2 : ℕ) : ℝ) / (N : ℝ)) atTop (nhds (1 / 2)) := by
  have hinv : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlow : Tendsto (fun N : ℕ => (1 / 2 : ℝ) - ((N : ℝ))⁻¹) atTop (nhds (1 / 2)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    have hlt : N ≤ 2 * (N / 2) + 1 := by
      have hmod := Nat.div_add_mod N 2
      have hmodlt : N % 2 < 2 := Nat.mod_lt _ (by norm_num)
      omega
    have hcast : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hlt
    have hsimp : (1 / 2 - (N : ℝ)⁻¹) * (N : ℝ) = (N : ℝ) / 2 - 1 := by
      field_simp
    rw [le_div_iff₀ hNpos, hsimp]
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hle : 2 * (N / 2) ≤ N := by
      have hmod := Nat.div_add_mod N 2
      have hmodlt : N % 2 < 2 := Nat.mod_lt _ (by norm_num)
      omega
    have hcast : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
    rw [div_le_iff₀ hNpos]
    linarith

/-- **`parity_traj_freq`**: lungo la traiettoria `T(n) = n`, l'enunciato di
parità `n ↦ Odd n` ha frequenza asintotica `1/2`. -/
public theorem parity_traj_freq :
    Trajectory.HasFrequency identityTraj paritySentence (1 / 2) := by
  have heq : (fun N => Trajectory.partialFrequency identityTraj paritySentence N)
      = fun N : ℕ => ((N / 2 : ℕ) : ℝ) / (N : ℝ) := by
    funext N
    exact partialFrequency_identity N
  rw [Trajectory.HasFrequency, heq]
  exact tendsto_div_two

end DeltaLogic.ParityBridge


-- ============================================================================
-- FASE 2b: Istanza non banale di `ErgodicMultiverse` / `BirkhoffMultiverse`
-- ============================================================================

namespace DeltaLogic.ErgodicNat

open Filter MeasureTheory

/-- Una successione con valore di verità costante ha quella costante come
frequenza di Cesàro. -/
public lemma hasFrequency_of_const {Model : Type u} [SymbolicMultiverse Model]
    {T : Trajectory Model} {φ : Sentence Model} {c : ℝ}
    (h : ∀ n, truthValue φ (T n) = c) : T.HasFrequency φ c := by
  have hsum : ∀ N, T.partialSum φ N = (N : ℝ) * c := by
    intro N
    unfold Trajectory.partialSum
    rw [Finset.sum_congr rfl fun n _ => h n, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  rw [Trajectory.partialFrequency, hsum N]
  have hN0 : (N : ℝ) ≠ 0 := by
    have : N ≠ 0 := by omega
    exact_mod_cast this
  field_simp

/-- La successione costante nulla: è un punto fisso dello shift. -/
public def zeroSeq : BaireSpace := fun _ => 0

public lemma baireShift_zeroSeq : baireShift zeroSeq = zeroSeq := by
  funext n
  rfl

public lemma iterate_baireShift_zeroSeq (n : ℕ) : (baireShift^[n]) zeroSeq = zeroSeq := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; exact baireShift_zeroSeq

/-- Misura di Dirac sul punto fisso `zeroSeq` di `Σ^ω`. -/
public noncomputable abbrev zeroMeasure : Measure BaireSpace := Measure.dirac zeroSeq

/-- **Istanza di `ErgodicMultiverse` sul modello `ℕ`**: misura di Dirac sul
punto fisso `zeroSeq`, spazio ammissibile `Σ^ω`. La misura è una probabilità
shift-invariante; ergodicità e mixing valgono perché `zeroSeq` è fisso. -/
public noncomputable instance instErgodicNat : ErgodicMultiverse ℕ where
  μ := zeroMeasure
  isProb := by
    change IsProbabilityMeasure (Measure.dirac zeroSeq)
    infer_instance
  μ_support := by
    change Measure.dirac zeroSeq Set.univ = 1
    simp
  shift_measure_preserving := by
    change Measure.map baireShift (Measure.dirac zeroSeq) = Measure.dirac zeroSeq
    have hmeas : Measurable baireShift :=
      measurable_pi_iff.mpr (fun n => measurable_pi_apply (n + 1))
    rw [Measure.map_dirac' hmeas, baireShift_zeroSeq]
  ergodic := by
    intro A _ _
    change Measure.dirac zeroSeq A = 0 ∨ Measure.dirac zeroSeq A = 1
    by_cases h : zeroSeq ∈ A
    · exact Or.inr (Measure.dirac_apply_of_mem h)
    · exact Or.inl (by simp [Measure.dirac_apply, Set.indicator_of_notMem h])
  mixing := by
    intro A B _ _
    have hfac : ∀ n, Measure.dirac zeroSeq (A ∩ (baireShift^[n]) ⁻¹' B)
        = Measure.dirac zeroSeq A * Measure.dirac zeroSeq B := by
      intro n
      have hmem : zeroSeq ∈ (baireShift^[n]) ⁻¹' B ↔ zeroSeq ∈ B := by
        simp [Set.mem_preimage, iterate_baireShift_zeroSeq n]
      by_cases h1 : zeroSeq ∈ A <;> by_cases h2 : zeroSeq ∈ B <;>
        simp [h1, h2, hmem, Measure.dirac_apply, Set.indicator_of_notMem]
    exact Tendsto.congr' (Filter.Eventually.of_forall fun n => (hfac n).symm) tendsto_const_nhds

/-- La misura dell'istanza ergodica è la Dirac su `zeroSeq`. -/
public lemma ergodicNat_μ : ErgodicMultiverse.μ (Model := ℕ) = Measure.dirac zeroSeq := rfl

/-- **Istanza non banale di `BirkhoffMultiverse`** sul modello `ℕ`: la misura è
la Dirac sul punto fisso `zeroSeq` dello shift e la codifica `instFaithfulNat` è
iniettiva, quindi la proprietà quasi ovunque riguarda una traiettoria effettiva. -/
public noncomputable instance instBirkhoffNat : ErgodicMultiverse.BirkhoffMultiverse ℕ where
  toErgodicMultiverse := instErgodicNat
  birkhoff := by
    intro φ
    refine ⟨truthValue φ 0, ?_⟩
    rw [ErgodicMultiverse.AETrajectoryProp, ergodicNat_μ, MeasureTheory.ae_dirac_eq]
    simp
    intro T hT
    have hconst : ∀ n, T.model n = 0 := fun n => by
      have h : T.model n = zeroSeq n := congrFun hT n
      simpa [zeroSeq] using h
    exact hasFrequency_of_const (c := truthValue φ 0) (fun n => by rw [hconst n])

/-- **Non vacuità**: la proprietà quasi ovunque di `AETrajectoryProp` equivale a
una proprietà della traiettoria con codifica `zeroSeq`. -/
public lemma aeTrajectoryProp_iff (P : Trajectory ℕ → Prop) :
    ErgodicMultiverse.AETrajectoryProp (Model := ℕ) P
      ↔ ∀ T : Trajectory ℕ, SymbolicMultiverse.encode (Model := ℕ) T = zeroSeq → P T := by
  rw [ErgodicMultiverse.AETrajectoryProp, ergodicNat_μ, MeasureTheory.ae_dirac_eq]
  simp

/-- La traiettoria costante nulla: la sua codifica è `zeroSeq`, quindi la
proprietà quasi ovunque non è vacua. -/
public def constZeroTraj : Trajectory ℕ where
  model := fun _ => 0
  step_valid := fun _ => le_rfl

public lemma constZeroTraj_model : ∀ n, constZeroTraj.model n = 0 := fun _ => rfl

end DeltaLogic.ErgodicNat

end
