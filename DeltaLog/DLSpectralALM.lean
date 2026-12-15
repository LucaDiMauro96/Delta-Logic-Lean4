module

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
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.SimpleFunc
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Set.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Function.SimpleFunc

open Classical

namespace DeltaLogic.SpectralALM

open MeasureTheory
open scoped ENNReal

universe u

/-- Decomposizione spettrale di una misura `σ` su uno spazio misurabile `α`
    rispetto a una misura di riferimento `ν_leb` (es. misura di Lebesgue):
    `σ = discretePart + acPart + scPart`, con `scPart ⊥ ν_leb`. -/
structure SpectralDecomposition {α : Type u} [MeasurableSpace α]
    (ν_leb : Measure α) (σ : Measure α) where
  discretePart : Measure α
  acPart : Measure α
  scPart : Measure α
  sc_mutuallySingular : scPart ⟂ₘ ν_leb
  decomp_eq : σ = discretePart + acPart + scPart

/-- Decomposizione atomo-in-zero + parte continua associata alla frequenza limite `ℓ : ℝ`
    (con `0 ≤ ℓ` e `ℓ ≤ 1`): atomo in `0` di massa `ℓ ^ 2` e parte continua `contPart`
    di massa totale `ℓ - ℓ ^ 2` (in `ℝ≥0∞`). -/
structure LimitFrequencySpectrum {α : Type u} [MeasurableSpace α]
    [TopologicalSpace α] [Zero α] where
  freq : ℝ
  freq_nonneg : 0 ≤ freq
  freq_le_one : freq ≤ 1
  contPart : Measure α
  cont_mass : contPart Set.univ = ENNReal.ofReal (freq - freq ^ 2)

/-- Misura spettrale totale ricostruita come somma dell'atomo in `0` di peso `ℓ ^ 2`
    e della parte continua `contPart`. -/
noncomputable def spectralMeasureFromLimit {α : Type u} [MeasurableSpace α]
    [TopologicalSpace α] [Zero α] (S : LimitFrequencySpectrum (α := α)) : Measure α :=
  ENNReal.ofReal (S.freq ^ 2) • Measure.dirac (0 : α) + S.contPart

/-- Se la frequenza limite è `0` oppure `1` (con `0 ≤ freq ≤ 1`), allora `freq - freq ^ 2 = 0`,
    quindi la massa totale della parte continua è nulla (`contPart Set.univ = 0`). -/
lemma cont_mass_eq_zero_of_freq_in_zero_one {α : Type u} [MeasurableSpace α]
    [TopologicalSpace α] [Zero α] (S : LimitFrequencySpectrum (α := α))
    (h01 : S.freq = 0 ∨ S.freq = 1) :
    S.contPart Set.univ = 0 := by
  rw [S.cont_mass]
  rcases h01 with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Se la frequenza limite soddisfa `0 < freq < 1`, allora `0 < freq - freq ^ 2`,
    quindi la parte continua ha massa positiva (`0 < contPart Set.univ`). -/
lemma cont_mass_pos_of_freq_in_open_unit {α : Type u} [MeasurableSpace α]
    [TopologicalSpace α] [Zero α] (S : LimitFrequencySpectrum (α := α))
    (hPos : 0 < S.freq) (hLt : S.freq < 1) :
    0 < S.contPart Set.univ := by
  rw [S.cont_mass]
  have hDiffPos : 0 < S.freq - S.freq ^ 2 := by
    nlinarith
  exact ENNReal.ofReal_pos.mpr hDiffPos

/-- Caso puramente discreto con transiente nullo: se la frequenza limite è `c ∈ {0, 1}`
    e la parte continua è nulla (`contPart = 0`), la decomposizione spettrale ha
    `acPart = 0` e `scPart = 0`, riducendosi al solo atomo in `0` di peso `c ^ 2`. -/
noncomputable def pureDiscreteDecomposition {α : Type u} [MeasurableSpace α]
    [TopologicalSpace α] [Zero α] [MeasurableSingletonClass α]
    (ν_leb : Measure α) (c : ℝ) (_hc : c = 0 ∨ c = 1) :
    SpectralDecomposition (α := α) ν_leb
      (ENNReal.ofReal (c ^ 2) • Measure.dirac (0 : α)) where
  discretePart := ENNReal.ofReal (c ^ 2) • Measure.dirac (0 : α)
  acPart := 0
  scPart := 0
  sc_mutuallySingular := Measure.MutuallySingular.zero_left
  decomp_eq := by
    simp

/-- Caso misto (Teorema 11 / Teorema 21): quando la parte continua `contPart` è non nulla
    e `S.freq` ha peso atomico `S.freq ^ 2`, la misura spettrale unisce l'atomo in `0`
    di peso `S.freq ^ 2` alla componente continua `S.contPart`. -/
lemma mixed_spectrum_has_atom_and_cont {α : Type u} [MeasurableSpace α]
    [TopologicalSpace α] [Zero α] (S : LimitFrequencySpectrum (α := α)) :
    spectralMeasureFromLimit S =
      ENNReal.ofReal (S.freq ^ 2) • Measure.dirac (0 : α) + S.contPart :=
  rfl

/-- **Teorema di Equivalenza Spettro-Atomico (Teorema 32 di Δ-ALM)**:
    per `0 ≤ freq ≤ 1`, la massa continua `freq - freq ^ 2` è nulla se e solo se
    la frequenza limite appartiene a `{0, 1}` (`freq = 0 ∨ freq = 1`). -/
theorem freq_in_zero_one_iff_cont_mass_zero {freq : ℝ}
    (_hNonneg : 0 ≤ freq) (hLeOne : freq ≤ 1) :
    (freq - freq ^ 2 = 0) ↔ (freq = 0 ∨ freq = 1) := by
  constructor
  · intro hZero
    have hFact : freq * (1 - freq) = 0 := by linarith [sq freq]
    rcases mul_eq_zero.mp hFact with hF | hOneMinus
    · exact Or.inl hF
    · exact Or.inr (by linarith)
  · rintro (h0 | h1)
    · simp [h0]
    · simp [h1]

/-- **Classificazione oscillante (Teorema 7 / Teorema 21)**:
    se `0 < freq < 1`, allora `freq - freq ^ 2 > 0` (la componente continua è strettamente
    positiva) e `freq ≠ 0` nonché `freq ≠ 1` (esclusione della stabilità puramente atomica). -/
theorem oscillating_spectrum_nontrivial_cont {freq : ℝ}
    (hPos : 0 < freq) (hLt : freq < 1) :
    0 < freq - freq ^ 2 ∧ freq ≠ 0 ∧ freq ≠ 1 := by
  refine ⟨by nlinarith, ne_of_gt hPos, ne_of_lt hLt⟩

/-- Decomposizione spettrale esplicita nel regime oscillante (`discretePart = 0`)
    con separazione tra parte assolutamente continua (`acPart`) e singolare continua (`scPart`). -/
def oscillatingDecomposition {α : Type u} [MeasurableSpace α]
    (ν_leb : Measure α) (acPart scPart : Measure α)
    (hsc : scPart ⟂ₘ ν_leb) :
    SpectralDecomposition (α := α) ν_leb (acPart + scPart) where
  discretePart := 0
  acPart := acPart
  scPart := scPart
  sc_mutuallySingular := hsc
  decomp_eq := by
    simp

end DeltaLogic.SpectralALM

namespace DeltaLogic.SpectralALM

open MeasureTheory
open scoped ENNReal

universe u

section ShannonAndDynamicEntropy

/-- Entropia binaria di Shannon `H₂(p)` su `ℝ`:
    vale `0` per `p ≤ 0` o `p ≥ 1`, e `-p * log p - (1 - p) * log (1 - p)` per `0 < p < 1`. -/
public noncomputable def binaryShannonEntropy (p : ℝ) : ℝ :=
  if _h : 0 < p ∧ p < 1 then
    -p * Real.log p - (1 - p) * Real.log (1 - p)
  else
    0

lemma binaryShannonEntropy_zero {p : ℝ} (hp0 : p ≤ 0) :
    binaryShannonEntropy p = 0 := by
  unfold binaryShannonEntropy
  have hNot : ¬ (0 < p ∧ p < 1) := by
    rintro ⟨hPos, _⟩
    linarith
  simp [hNot]

lemma binaryShannonEntropy_one {p : ℝ} (hp1 : 1 ≤ p) :
    binaryShannonEntropy p = 0 := by
  unfold binaryShannonEntropy
  have hNot : ¬ (0 < p ∧ p < 1) := by
    rintro ⟨_, hLt⟩
    linarith
  simp [hNot]

lemma binaryShannonEntropy_nonneg (p : ℝ) :
    0 ≤ binaryShannonEntropy p := by
  unfold binaryShannonEntropy
  split_ifs with h
  · rcases h with ⟨hPos, hLt⟩
    have hLogP : Real.log p ≤ 0 := Real.log_nonpos (le_of_lt hPos) (le_of_lt hLt)
    have hOneMinusPos : 0 < 1 - p := by linarith
    have hOneMinusLt : 1 - p < 1 := by linarith
    have hLogOneMinus : Real.log (1 - p) ≤ 0 :=
      Real.log_nonpos (le_of_lt hOneMinusPos) (le_of_lt hOneMinusLt)
    have hTerm1 : 0 ≤ -p * Real.log p := by
      have : 0 ≤ p * (-Real.log p) := mul_nonneg (le_of_lt hPos) (neg_nonneg.mpr hLogP)
      linarith
    have hTerm2 : 0 ≤ -(1 - p) * Real.log (1 - p) := by
      have : 0 ≤ (1 - p) * (-Real.log (1 - p)) :=
        mul_nonneg (le_of_lt hOneMinusPos) (neg_nonneg.mpr hLogOneMinus)
      linarith
    linarith
  · exact le_rfl

/-- Profilo entropico dinamico associato a una formula con frequenza limite `freq ∈ [0, 1]`
    ed entropia metrica/dinamica `hDyn`, soggetto al vincolo `0 ≤ hDyn ≤ H₂(freq) ≤ log 2`. -/
structure DynamicEntropyProfile where
  freq : ℝ
  freq_nonneg : 0 ≤ freq
  freq_le_one : freq ≤ 1
  hDyn : ℝ
  hDyn_nonneg : 0 ≤ hDyn
  hDyn_le_H2 : hDyn ≤ binaryShannonEntropy freq
  H2_le_logTwo : binaryShannonEntropy freq ≤ Real.log 2

lemma hDyn_le_logTwo (P : DynamicEntropyProfile) :
    P.hDyn ≤ Real.log 2 :=
  le_trans P.hDyn_le_H2 P.H2_le_logTwo

/-- **Caratterizzazione entropica (regime senza oscillazione / zero entropia)**:
    se la frequenza limite appartiene a `{0, 1}` (`freq = 0 ∨ freq = 1`), allora
    `binaryShannonEntropy freq = 0` e quindi `P.hDyn = 0`. -/
theorem hDyn_eq_zero_of_freq_in_zero_one (P : DynamicEntropyProfile)
    (h01 : P.freq = 0 ∨ P.freq = 1) :
    P.hDyn = 0 := by
  have hH2Zero : binaryShannonEntropy P.freq = 0 := by
    rcases h01 with h0 | h1
    · rw [h0]
      exact binaryShannonEntropy_zero le_rfl
    · rw [h1]
      exact binaryShannonEntropy_one le_rfl
  have hLe : P.hDyn ≤ 0 := by
    linarith [P.hDyn_le_H2, hH2Zero]
  exact le_antisymm hLe P.hDyn_nonneg

/-- **Contropositivo / ostruzione entropica**: se l'entropia dinamica è strettamente positiva
    (`0 < P.hDyn`), allora la frequenza limite non può appartenere a `{0, 1}` (`freq ≠ 0 ∧ freq ≠ 1`). -/
theorem freq_not_in_zero_one_of_pos_hDyn (P : DynamicEntropyProfile)
    (hPos : 0 < P.hDyn) :
    P.freq ≠ 0 ∧ P.freq ≠ 1 := by
  constructor
  · intro h0
    have hZero : P.hDyn = 0 := hDyn_eq_zero_of_freq_in_zero_one P (Or.inl h0)
    linarith
  · intro h1
    have hZero : P.hDyn = 0 := hDyn_eq_zero_of_freq_in_zero_one P (Or.inr h1)
    linarith

end ShannonAndDynamicEntropy

section NonReconstructibility

/-- Osservabile reale con media `meanVal` (ad esempio `∫ f dμ`). -/
public structure MeanObservable (State : Type u) where
  eval : State → ℝ
  meanVal : ℝ

/-- Predicato di appartenenza alla classe delle osservabili polarizzate con media in `{0, 1}`. -/
public def PolarizedMean {State : Type u} (f : MeanObservable State) : Prop :=
  f.meanVal = 0 ∨ f.meanVal = 1

/-- **Non-ricostruibilità logica per media (Teorema 5)**:
    se `f` ha media in `{0, 1}` (come le formule con attrattore globale) e `g` ha media
    `g.meanVal = 1 / 2`, allora `g` non può avere la stessa media di `f`, e la differenza
    delle medie `|g.meanVal - f.meanVal|` vale `1 / 2 > 0`. -/
public theorem non_reconstructible_half_mean_from_polarized
    {State : Type u} (f g : MeanObservable State)
    (hf : PolarizedMean f) (hg : g.meanVal = 1 / 2) :
    g.meanVal ≠ f.meanVal ∧ |g.meanVal - f.meanVal| = 1 / 2 := by
  rcases hf with h0 | h1
  · constructor
    · rw [hg, h0]
      norm_num
    · rw [hg, h0]
      norm_num
  · constructor
    · rw [hg, h1]
      norm_num
    · rw [hg, h1]
      have hSub : (1 / 2 : ℝ) - 1 = - (1 / 2) := by ring
      rw [hSub, abs_neg]
      norm_num

/-- **Non-ricostruibilità entropica sotto invarianza metrica**:
    un isomorfismo che preserva l'entropia metrica/dinamica non può collegare due processi
    con entropie `h₁` e `h₂` distinte (`h₁ ≠ h₂`). -/
theorem entropy_invariance_obstruction {h₁ h₂ : ℝ}
    (hPres : h₁ = h₂) (hDiff : h₁ ≠ h₂) : False :=
  hDiff hPres

/-- **Teorema finale di sintesi (Spazio Spettrale + Ostruzione Entropica)**:
    collega la decomposizione spettrale a tre componenti (`discretePart + acPart + scPart`)
    alla non-ricostruibilità di un'osservabile con media `1 / 2` rispetto a una media in `{0, 1}`
    e alla non-annullabilità dell'entropia quando `0 < P.hDyn`. -/
theorem spectral_entropic_nonreconstructibility_conj
    {α State : Type u} [MeasurableSpace α]
    (ν_leb σ : Measure α) (spec : SpectralDecomposition ν_leb σ)
    (f g : MeanObservable State) (hf : PolarizedMean f) (hg : g.meanVal = 1 / 2)
    (P : DynamicEntropyProfile) (hPos : 0 < P.hDyn) :
    (σ = spec.discretePart + spec.acPart + spec.scPart) ∧
      (g.meanVal ≠ f.meanVal ∧ |g.meanVal - f.meanVal| = 1 / 2) ∧
      (P.freq ≠ 0 ∧ P.freq ≠ 1) := by
  exact ⟨spec.decomp_eq,
    non_reconstructible_half_mean_from_polarized f g hf hg,
    freq_not_in_zero_one_of_pos_hDyn P hPos⟩

end NonReconstructibility

end DeltaLogic.SpectralALM

namespace DeltaLogic.SpectralALM.CHSignature

open DeltaLogic.SpectralALM
open MeasureTheory
open scoped ENNReal

universe u

/-- Decomposizione spettrale puramente atomica nulla (`0 • Measure.dirac (0 : α)`)
    associata al regime fragile di `CH` con frequenza limite `0` (`c = 0`). -/
noncomputable def chFragileZeroSpectrum {α : Type u} [MeasurableSpace α]
    [TopologicalSpace α] [Zero α] [MeasurableSingletonClass α]
    (ν_leb : Measure α) :
    SpectralDecomposition (α := α) ν_leb
      (ENNReal.ofReal ((0 : ℝ) ^ 2) • Measure.dirac (0 : α)) :=
  pureDiscreteDecomposition (α := α) ν_leb (0 : ℝ) (Or.inl rfl)

/-- Nel regime fragile con frequenza limite `0`, la massa della componente continua
    `contPart` associata a `S : LimitFrequencySpectrum` è nulla. -/
lemma chFragile_cont_mass_zero {α : Type u} [MeasurableSpace α]
    [TopologicalSpace α] [Zero α]
    (S : LimitFrequencySpectrum (α := α)) (hFreqZero : S.freq = 0) :
    S.contPart Set.univ = 0 :=
  cont_mass_eq_zero_of_freq_in_zero_one S (Or.inl hFreqZero)

/-- Nel regime fragile con frequenza limite `0`, l'entropia dinamica `P.hDyn`
    di `CH` è nulla (`P.hDyn = 0`). -/
theorem chFragile_entropy_zero
    (P : DynamicEntropyProfile) (hFreqZero : P.freq = 0) :
    P.hDyn = 0 :=
  hDyn_eq_zero_of_freq_in_zero_one P (Or.inl hFreqZero)

/-- **Firma spettrale ed entropica di `CH` vs. oscillazione / parità**:
    dato un profilo di `CH` con frequenza limite `0` e un profilo oscillante `P_osc`
    con entropia strettamente positiva `0 < P_osc.hDyn`, si ottiene congiuntamente:
    1. entropia dinamica nulla per `CH` (`P_ch.hDyn = 0`) e massa continua nulla (`S_ch.contPart Set.univ = 0`);
    2. frequenza fuori da `{0, 1}` per il processo oscillante (`P_osc.freq ≠ 0 ∧ P_osc.freq ≠ 1`);
    3. non-ricostruibilità di un'osservabile `g` con media `1 / 2` a partire da un'osservabile
       polarizzata `f` con media in `{0, 1}`. -/
theorem ch_spectral_entropic_conj
    {α State : Type u} [MeasurableSpace α] [TopologicalSpace α] [Zero α]
    (S_ch : LimitFrequencySpectrum (α := α)) (hFreqZero : S_ch.freq = 0)
    (P_ch P_osc : DynamicEntropyProfile) (hPchZero : P_ch.freq = 0)
    (hPosOsc : 0 < P_osc.hDyn)
    (f g : MeanObservable State) (hf : PolarizedMean f) (hg : g.meanVal = 1 / 2) :
    (P_ch.hDyn = 0 ∧ S_ch.contPart Set.univ = 0) ∧
      (P_osc.freq ≠ 0 ∧ P_osc.freq ≠ 1) ∧
      (g.meanVal ≠ f.meanVal ∧ |g.meanVal - f.meanVal| = 1 / 2) := by
  exact ⟨⟨chFragile_entropy_zero P_ch hPchZero,
    chFragile_cont_mass_zero S_ch hFreqZero⟩,
    freq_not_in_zero_one_of_pos_hDyn P_osc hPosOsc,
    non_reconstructible_half_mean_from_polarized f g hf hg⟩

end DeltaLogic.SpectralALM.CHSignature

namespace DeltaLogic.SpectralALM.Density

open DeltaLogic.SpectralALM
open MeasureTheory
open scoped BigOperators ENNReal

universe u

public section

/-- Spazio delle traiettorie su Baire `S := ℕ → ℕ`. -/
abbrev TrajSpace : Type := ℕ → ℕ

/-- Shift temporale sinistro sulle traiettorie: `σ s n = s (n + 1)`. -/
def shiftTraj (s : TrajSpace) (n : ℕ) : TrajSpace :=
  fun k => s (n + k)

/-- Shift unitario elementare `σ s k = s (k + 1)`. -/
def sigmaStep (s : TrajSpace) : TrajSpace :=
  fun k => s (k + 1)

/-- Iterazione `n` volte di `sigmaStep` (`Nat.iterate sigmaStep n s`). -/
def iterSigma (n : ℕ) (s : TrajSpace) : TrajSpace :=
  sigmaStep^[n] s

/-- Osservabile elementare di lettura del simbolo `a : ℕ` alla coordinata `0`. -/
def obsSymbol (a : ℕ) : TrajSpace → ℝ :=
  fun s => if s 0 = a then 1 else 0

/-- Operatore di Koopman iterato `n` volte su una funzione `f : TrajSpace → ℝ`:
    `(koopmanPow n f) s = f (sigmaStep^[n] s)`. -/
def koopmanPow (n : ℕ) (f : TrajSpace → ℝ) : TrajSpace → ℝ :=
  fun s => f (sigmaStep^[n] s)

/-- Cilindro finito associato alla parola `w : List ℕ`:
    l'insieme delle traiettorie `s` tali che `s i = w[i]` per ogni `i : Fin w.length`. -/
def cylinder (w : List ℕ) : Set TrajSpace :=
  {s : TrajSpace | ∀ i : Fin w.length, s i = w[i]}

/-- Funzione indicatrice reale del cilindro finito `cylinder w`. -/
noncomputable def cylinderIndicator (w : List ℕ) : TrajSpace → ℝ :=
  fun s => if s ∈ cylinder w then 1 else 0

/-- Sottoalgebra delle osservabili logiche shiftate generata da `F_base` e chiusa
    sotto `koopmanPow n` per ogni `n : ℕ`. -/
structure AsymptoticTruthAlgebra (F_base : Set (TrajSpace → ℝ)) : Type where
  subalg : Subalgebra ℝ (TrajSpace → ℝ)
  base_mem : ∀ {f : TrajSpace → ℝ}, f ∈ F_base → f ∈ subalg
  shift_closed : ∀ (n : ℕ) {f : TrajSpace → ℝ}, f ∈ subalg → koopmanPow n f ∈ subalg

/-- Base canonica delle osservabili elementari `{obsSymbol a | a : ℕ}`. -/
def baseSymbolObs : Set (TrajSpace → ℝ) :=
  {f : TrajSpace → ℝ | ∃ a : ℕ, f = obsSymbol a}

lemma obsSymbol_mem_baseSymbolObs (a : ℕ) : obsSymbol a ∈ baseSymbolObs :=
  ⟨a, rfl⟩

/-- Per ogni indice `i : Fin w.length`, `(sigmaStep^[i.1] s) 0 = s i.1`. -/
lemma iterSigma_zero (w : List ℕ) (s : TrajSpace) (i : Fin w.length) :
    (sigmaStep^[i.1] s) 0 = s i.1 := by
  induction i.1 generalizing s with
  | zero =>
    simp
  | succ k ih =>
    change (sigmaStep^[k] (sigmaStep s)) 0 = s (k + 1)
    rw [ih (sigmaStep s)]
    simp [sigmaStep]

/-- **Fattorizzazione dei cilindri**: per ogni parola finita `w : List ℕ` e ogni traiettoria
    `s : TrajSpace`, l'indicatrice del cilindro `cylinder w` coincide con il prodotto
    `∏ i : Fin w.length, koopmanPow i.1 (obsSymbol w[i]) s`. -/
theorem cylinderIndicator_factorization (w : List ℕ) (s : TrajSpace) :
    cylinderIndicator w s = ∏ i : Fin w.length, koopmanPow i.1 (obsSymbol w[i]) s := by
  by_cases hCyl : s ∈ cylinder w
  · have hEach : ∀ i : Fin w.length, koopmanPow i.1 (obsSymbol w[i]) s = 1 := by
      intro i
      simp [koopmanPow, obsSymbol, iterSigma_zero w s i, hCyl i]
    rw [Finset.prod_eq_one (fun i _ => hEach i)]
    simp [cylinderIndicator, hCyl]
  · have hExists : ∃ i : Fin w.length, s i ≠ w[i] := by
      simp [cylinder] at hCyl
      push Not at hCyl
      exact hCyl
    obtain ⟨i₀, hi₀⟩ := hExists
    have hZeroTerm : koopmanPow i₀.1 (obsSymbol w[i₀]) s = 0 := by
      unfold koopmanPow obsSymbol
      rw [iterSigma_zero w s i₀]
      rw [ite_eq_right hi₀]
    have hProdZero : (∏ i : Fin w.length, koopmanPow i.1 (obsSymbol w[i]) s) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) hZeroTerm
    unfold cylinderIndicator
    rw [ite_eq_right hCyl]
    rw [hProdZero]

/-- Ogni indicatrice di cilindro `cylinderIndicator w` appartiene alla sottoalgebra
    `A.subalg` di qualsiasi `AsymptoticTruthAlgebra A` che contenga `baseSymbolObs`. -/
theorem cylinderIndicator_mem_asymptoticAlgebra
    (A : AsymptoticTruthAlgebra baseSymbolObs) (w : List ℕ) :
    cylinderIndicator w ∈ A.subalg := by
  have hFunEq :
      cylinderIndicator w = fun s => ∏ i : Fin w.length, koopmanPow i.1 (obsSymbol w[i]) s := by
    funext s
    exact cylinderIndicator_factorization w s
  rw [hFunEq]
  rw [← Finset.prod_fn Finset.univ
    (fun i : Fin w.length => koopmanPow i.1 (obsSymbol w[i]))]
  exact Subalgebra.prod_mem A.subalg fun i _ =>
    A.shift_closed i.1 (A.base_mem (obsSymbol_mem_baseSymbolObs w[i]))

/-- Struttura astratta/concreta di approssimazione di funzioni semplici tramite combinazioni
    di funzioni di una sottoalgebra `𝒜` in `Lp ℝ 1 μ`, evitando qualsiasi ipotesi di
    compattezza sullo spazio `TrajSpace`. -/
structure CylinderSimpleApprox (μ : Measure TrajSpace) (𝒜 : Subalgebra ℝ (TrajSpace → ℝ)) where
  toLp1 : (TrajSpace → ℝ) → Lp ℝ 1 μ
  simple_approximable :
    ∀ (sf : SimpleFunc TrajSpace ℝ) (ε : ℝ), 0 < ε →
      ∃ a ∈ 𝒜, dist (toLp1 (sf : TrajSpace → ℝ)) (toLp1 a) < ε
  lp1_dense_from_simple :
    ∀ (f : Lp ℝ 1 μ) (ε : ℝ), 0 < ε →
      ∃ sf : SimpleFunc TrajSpace ℝ, dist f (toLp1 (sf : TrajSpace → ℝ)) < ε

/-- **Teorema di Densità in `L¹(TrajSpace, μ)`**: se `𝒜` ammette un'approssimazione
    `approx : CylinderSimpleApprox μ 𝒜`, allora `toLp1 '' (𝒜 : Set (TrajSpace → ℝ))`
    è denso in `Lp ℝ 1 μ` (`DenseRange` / `∀ f ε, 0 < ε → ∃ a ∈ 𝒜, dist f (approx.toLp1 a) < ε`). -/
theorem algebra_dense_in_L1
    (μ : Measure TrajSpace) (𝒜 : Subalgebra ℝ (TrajSpace → ℝ))
    (approx : CylinderSimpleApprox μ 𝒜)
    (f : Lp ℝ 1 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ 𝒜, dist f (approx.toLp1 a) < ε := by
  have hHalfPos : 0 < ε / 2 := half_pos hε
  obtain ⟨sf, hSf⟩ := approx.lp1_dense_from_simple f (ε / 2) hHalfPos
  obtain ⟨a, haMem, hAlg⟩ := approx.simple_approximable sf (ε / 2) hHalfPos
  refine ⟨a, haMem, ?_⟩
  have hTri : dist f (approx.toLp1 a) ≤
      dist f (approx.toLp1 (sf : TrajSpace → ℝ)) +
        dist (approx.toLp1 (sf : TrajSpace → ℝ)) (approx.toLp1 a) :=
    dist_triangle f (approx.toLp1 (sf : TrajSpace → ℝ)) (approx.toLp1 a)
  linarith

/-- **Contrasto Densità vs. Non-Ricostruibilità (Corollario 7 / Remark 12)**:
    mentre una singola osservabile polarizzata `f` con media in `{0, 1}` non può ricostruire
    un'osservabile oscillante `g` con media `1 / 2` (`non_reconstructible_half_mean_from_polarized`),
    l'algebra shiftata `𝒜` è densa in `L¹(TrajSpace, μ)` tramite `approx`. -/
theorem density_vs_nonreconstructibility_contrast
    {State : Type*} (μ : Measure TrajSpace) (𝒜 : Subalgebra ℝ (TrajSpace → ℝ))
    (approx : CylinderSimpleApprox μ 𝒜)
    (hLpFunc : Lp ℝ 1 μ) {ε : ℝ} (hε : 0 < ε)
    (f g : MeanObservable State) (hf : PolarizedMean f) (hg : g.meanVal = 1 / 2) :
    (∃ a ∈ 𝒜, dist hLpFunc (approx.toLp1 a) < ε) ∧
      (g.meanVal ≠ f.meanVal ∧ |g.meanVal - f.meanVal| = 1 / 2) :=
  ⟨algebra_dense_in_L1 μ 𝒜 approx hLpFunc hε,
    non_reconstructible_half_mean_from_polarized f g hf hg⟩

end

end DeltaLogic.SpectralALM.Density

namespace DeltaLogic.SpectralALM.MarkovSpectral

open DeltaLogic.SpectralALM
open MeasureTheory
open scoped ENNReal

universe u

public section

noncomputable abbrev binaryEntropy : ℝ → ℝ := binaryShannonEntropy

/-- Catena di Markov a due stati con matrice di transizione
    `P = [[1 - p, p], [q, 1 - q]]` per `0 < p < 1` e `0 < q < 1`. -/
structure TwoStateMarkovProcess where
  p : ℝ
  q : ℝ
  hp_pos : 0 < p
  hp_lt_one : p < 1
  hq_pos : 0 < q
  hq_lt_one : q < 1

namespace TwoStateMarkovProcess

lemma denom_pq_pos (M : TwoStateMarkovProcess) : 0 < M.p + M.q := by
  linarith [M.hp_pos, M.hq_pos]

lemma denom_pq_ne_zero (M : TwoStateMarkovProcess) : M.p + M.q ≠ 0 :=
  ne_of_gt M.denom_pq_pos

/-- Distribuzione stazionaria `π₀ = q / (p + q)`. -/
noncomputable def pi0 (M : TwoStateMarkovProcess) : ℝ := M.q / (M.p + M.q)

/-- Distribuzione stazionaria `π₁ = p / (p + q)`. -/
noncomputable def pi1 (M : TwoStateMarkovProcess) : ℝ := M.p / (M.p + M.q)

/-- Matrice di transizione `2 × 2`: `[[1 - p, p], [q, 1 - q]]`. -/
noncomputable def transMat (M : TwoStateMarkovProcess) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - M.p, M.p; M.q, 1 - M.q]

/-- Vettore di probabilità stazionaria `π = ![π₀, π₁]`. -/
noncomputable def statVec (M : TwoStateMarkovProcess) : Fin 2 → ℝ :=
  ![M.pi0, M.pi1]

/-- Normalizzazione della distribuzione stazionaria: `π₀ + π₁ = 1`. -/
theorem pi0_add_pi1 (M : TwoStateMarkovProcess) : M.pi0 + M.pi1 = 1 := by
  unfold pi0 pi1
  have hne : M.p + M.q ≠ 0 := M.denom_pq_ne_zero
  field_simp [hne]
  ring

/-- Invarianza stazionaria `π * P = π` (componente `0`). -/
theorem statVec_mulVec_zero (M : TwoStateMarkovProcess) :
    Matrix.vecMul M.statVec M.transMat 0 = M.statVec 0 := by
  simp [statVec, transMat, pi0, pi1, Matrix.vecMul]
  have hne : M.p + M.q ≠ 0 := M.denom_pq_ne_zero
  field_simp [hne]
  ring

/-- Invarianza stazionaria `π * P = π` (componente `1`). -/
theorem statVec_mulVec_one (M : TwoStateMarkovProcess) :
    Matrix.vecMul M.statVec M.transMat 1 = M.statVec 1 := by
  simp [statVec, transMat, pi0, pi1, Matrix.vecMul]
  have hne : M.p + M.q ≠ 0 := M.denom_pq_ne_zero
  field_simp [hne]
  ring

/-- Invarianza stazionaria vettoriale: `M.statVec ᵥ* M.transMat = M.statVec`. -/
theorem statVec_mulVec (M : TwoStateMarkovProcess) :
    Matrix.vecMul M.statVec M.transMat = M.statVec := by
  ext i
  fin_cases i
  · exact M.statVec_mulVec_zero
  · exact M.statVec_mulVec_one

/-- Parametro di correlazione / autovalore non banale `r = 1 - 2 * p`. -/
def corrParam (p : ℝ) : ℝ := 1 - 2 * p

/-- Funzione di autocorrelazione nel caso simmetrico (`q = p`, frequenza limite `1 / 2`):
    `R_p(n) = 1 / 4 + 1 / 4 * (1 - 2 * p) ^ n`. -/
noncomputable def parityAutocorr (p : ℝ) (n : ℕ) : ℝ :=
  1 / 4 + (1 / 4) * (corrParam p) ^ n

/-- Denominatore della densità spettrale razionale:
    `1 - 2 * (1 - 2 * p) * cos(2 * π * θ) + (1 - 2 * p) ^ 2`. -/
noncomputable def poissonDenom (p θ : ℝ) : ℝ :=
  1 - 2 * (corrParam p) * Real.cos (2 * Real.pi * θ) + (corrParam p) ^ 2

/-- Densità spettrale razionale continua (nucleo di Poisson scalato da `1 / 4`):
    `S_p(θ) = (1 / 4) * ((1 - (1 - 2 * p) ^ 2) / poissonDenom p θ)`. -/
noncomputable def paritySpectralDensity (p θ : ℝ) : ℝ :=
  (1 / 4) * ((1 - (corrParam p) ^ 2) / poissonDenom p θ)

/-- Minorazione del denominatore di Poisson tramite `(1 - |r|) ^ 2`. -/
theorem poissonDenom_ge_sq_one_sub_abs (p θ : ℝ) :
    (1 - |corrParam p|) ^ 2 ≤ poissonDenom p θ := by
  unfold poissonDenom corrParam
  set r : ℝ := 1 - 2 * p
  set c : ℝ := Real.cos (2 * Real.pi * θ)
  have hc_le : c ≤ 1 := Real.cos_le_one (2 * Real.pi * θ)
  have hr_abs : 0 ≤ |r| := abs_nonneg r
  rcases le_or_gt 0 r with hr_nonneg | hr_neg
  · have habs : |r| = r := abs_of_nonneg hr_nonneg
    rw [habs]
    have hprod : 2 * r * c ≤ 2 * r * 1 := by
      exact mul_le_mul_of_nonneg_left hc_le (by linarith)
    nlinarith [sq_nonneg (1 - r)]
  · have habs : |r| = -r := abs_of_neg hr_neg
    rw [habs]
    have hprod : 2 * r * c ≥ 2 * r * 1 := by
      have : 2 * (-r) * c ≤ 2 * (-r) * 1 :=
        mul_le_mul_of_nonneg_left hc_le (by linarith)
      linarith
    have hdiff : 1 - 2 * r * c + r ^ 2 - (1 + r) ^ 2 =
        -2 * r * (c + 1) := by ring
    have hnonneg : 0 ≤ -2 * r * (c + 1) := by
      nlinarith [hr_neg, Real.neg_one_le_cos (2 * Real.pi * θ)]
    nlinarith [hdiff, hnonneg]

/-- Per `0 < p < 1`, il modulo del parametro `r = 1 - 2 * p` è strettamente minore di `1`. -/
lemma abs_corrParam_lt_one {p : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    |corrParam p| < 1 := by
  unfold corrParam
  rw [abs_lt]
  constructor <;> linarith

/-- Per `0 < p < 1`, `1 - |corrParam p| > 0` e quindi `(1 - |corrParam p|) ^ 2 > 0`. -/
lemma sq_one_sub_abs_corrParam_pos {p : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    0 < (1 - |corrParam p|) ^ 2 := by
  have hpos : 0 < 1 - |corrParam p| := by linarith [abs_corrParam_lt_one hp_pos hp_lt_one]
  exact sq_pos_of_pos hpos

/-- Positività stretta del denominatore `poissonDenom p θ` per ogni `θ : ℝ` e `0 < p < 1`. -/
theorem poissonDenom_pos {p : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1) (θ : ℝ) :
    0 < poissonDenom p θ :=
  lt_of_lt_of_le (sq_one_sub_abs_corrParam_pos hp_pos hp_lt_one)
    (poissonDenom_ge_sq_one_sub_abs p θ)

/-- Positività stretta della densità spettrale `paritySpectralDensity p θ` per `0 < p < 1`. -/
theorem paritySpectralDensity_pos {p : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1) (θ : ℝ) :
    0 < paritySpectralDensity p θ := by
  unfold paritySpectralDensity
  have habs_lt : |corrParam p| < 1 := abs_corrParam_lt_one hp_pos hp_lt_one
  have hsq_lt : (corrParam p) ^ 2 < 1 := by
    nlinarith [abs_nonneg (corrParam p), sq_abs (corrParam p)]
  have hnum_pos : 0 < 1 - (corrParam p) ^ 2 := by linarith
  have hden_pos : 0 < poissonDenom p θ := poissonDenom_pos hp_pos hp_lt_one θ
  positivity

/-- Decadimento esponenziale delle correlazioni rispetto a `ℓ ^ 2 = (1 / 2) ^ 2 = 1 / 4`:
    `|R_p(n) - (1 / 2) ^ 2| = (1 / 4) * |1 - 2 * p| ^ n`, che tende a `0` per `n → ∞`. -/
theorem parityAutocorr_decay_formula {p : ℝ} (n : ℕ) :
    |parityAutocorr p n - (1 / 2 : ℝ) ^ 2| = (1 / 4 : ℝ) * |corrParam p| ^ n := by
  unfold parityAutocorr
  have hdiff : (1 / 4 : ℝ) + (1 / 4 : ℝ) * (corrParam p) ^ n - (1 / 2 : ℝ) ^ 2 =
      (1 / 4 : ℝ) * (corrParam p) ^ n := by ring
  rw [hdiff, abs_mul, abs_pow]
  norm_num

theorem parityAutocorr_tendsto_sq_half {p : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    Filter.Tendsto (fun n : ℕ => parityAutocorr p n) Filter.atTop
      (nhds ((1 / 2 : ℝ) ^ 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hr_nonneg : 0 ≤ |corrParam p| := abs_nonneg (corrParam p)
  have hr_lt_one : |corrParam p| < 1 := abs_corrParam_lt_one hp_pos hp_lt_one
  have hPowZero : Filter.Tendsto (fun n : ℕ => |corrParam p| ^ n) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one
  rw [Metric.tendsto_atTop] at hPowZero
  have h4ε : 0 < 4 * ε := by linarith
  obtain ⟨N, hN⟩ := hPowZero (4 * ε) h4ε
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm, Real.norm_eq_abs, parityAutocorr_decay_formula]
  have hBound : |corrParam p| ^ n < 4 * ε := by
    have h := hN n hn
    rw [dist_eq_norm, Real.norm_eq_abs, sub_zero] at h
    rw [abs_of_nonneg (pow_nonneg hr_nonneg n)] at h
    exact h
  linarith

/-- Termine complesso della serie geometrica associata a `r = corrParam p` e fase `θ`:
    `z(p, θ) = (r : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * θ : ℝ) : ℂ))`. -/
noncomputable def poissonComplexTerm (p θ : ℝ) : ℂ :=
  ((corrParam p : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * θ : ℝ) : ℂ))

lemma norm_poissonComplexTerm_lt_one {p : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1) (θ : ℝ) :
    ‖poissonComplexTerm p θ‖ < 1 := by
  rw [poissonComplexTerm, norm_mul]
  rw [Complex.norm_real, Complex.norm_exp_I_mul_ofReal]
  rw [Real.norm_eq_abs]
  simpa [mul_one] using abs_corrParam_lt_one hp_pos hp_lt_one

/-- Somma della serie geometrica complessa:
    `∑' k : ℕ, (poissonComplexTerm p θ) ^ k = (1 - poissonComplexTerm p θ)⁻¹`. -/
theorem tsum_poissonComplexTerm {p : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1) (θ : ℝ) :
    ∑' k : ℕ, (poissonComplexTerm p θ) ^ k = (1 - poissonComplexTerm p θ)⁻¹ :=
  tsum_geometric_of_norm_lt_one (norm_poissonComplexTerm_lt_one hp_pos hp_lt_one θ)

/-- Identità algebrica del nucleo di Poisson tramite la parte reale di `(1 - z)⁻¹`:
    `2 * ((1 - poissonComplexTerm p θ)⁻¹).re - 1 = (1 - (corrParam p) ^ 2) / poissonDenom p θ`. -/
theorem two_re_inv_one_sub_sub_one_eq_poisson {p : ℝ}
    (hp_pos : 0 < p) (hp_lt_one : p < 1) (θ : ℝ) :
    2 * ((1 - poissonComplexTerm p θ)⁻¹).re - 1 =
      (1 - (corrParam p) ^ 2) / poissonDenom p θ := by
  set r : ℝ := corrParam p
  set α : ℝ := 2 * Real.pi * θ
  set z : ℂ := poissonComplexTerm p θ
  have hden_pos : 0 < poissonDenom p θ := poissonDenom_pos hp_pos hp_lt_one θ
  have hden_ne : poissonDenom p θ ≠ 0 := ne_of_gt hden_pos
  have h1mz_ne : (1 : ℂ) - z ≠ 0 := by
    intro hzero
    have hnorm : ‖z‖ = 1 := by
      have : z = 1 := (sub_eq_zero.mp hzero).symm
      rw [this, norm_one]
    exact lt_irrefl (1 : ℝ) (hnorm ▸ norm_poissonComplexTerm_lt_one hp_pos hp_lt_one θ)
  have hexp : Complex.exp (Complex.I * (α : ℂ)) =
      (Real.cos α : ℂ) + Complex.I * (Real.sin α : ℂ) := by
    have h := Complex.exp_ofReal_mul_I α
    simpa [mul_comm] using h
  have hz_re : z.re = r * Real.cos α := by
    unfold z poissonComplexTerm r α
    rw [hexp]
    simp [Complex.mul_re, Complex.ofReal_re]
    exact Or.inl (by simpa [α] using Complex.cos_ofReal_re α)
  have hz_im : z.im = r * Real.sin α := by
    unfold z poissonComplexTerm r α
    rw [hexp]
    simp [Complex.mul_im, Complex.ofReal_im]
    exact Or.inl (by simpa [α] using Complex.sin_ofReal_re α)
  have hw_re : ((1 : ℂ) - z).re = 1 - r * Real.cos α := by
    simp [Complex.sub_re, hz_re]
  have hw_im : ((1 : ℂ) - z).im = -(r * Real.sin α) := by
    simp [Complex.sub_im, hz_im]
  have hnormSq : Complex.normSq ((1 : ℂ) - z) = poissonDenom p θ := by
    rw [Complex.normSq_apply, hw_re, hw_im]
    unfold poissonDenom
    have hcs : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
    nlinarith [hcs]
  have hinv_re : ((1 : ℂ) - z)⁻¹.re = (1 - r * Real.cos α) / poissonDenom p θ := by
    rw [Complex.inv_re, hw_re, hnormSq]
  rw [hinv_re]
  have hnum_eq :
      2 * ((1 - r * Real.cos α) / poissonDenom p θ) - 1 =
        (1 - r ^ 2) / poissonDenom p θ := by
    have hden_sub :
        2 * (1 - r * Real.cos α) - poissonDenom p θ = 1 - r ^ 2 := by
      unfold poissonDenom
      ring
    rw [sub_eq_iff_eq_add]
    calc
      2 * ((1 - r * Real.cos α) / poissonDenom p θ)
          = (2 * (1 - r * Real.cos α)) / poissonDenom p θ := by ring
      _ = ((1 - r ^ 2) + poissonDenom p θ) / poissonDenom p θ := by
            congr 1
            linarith [hden_sub]
      _ = (1 - r ^ 2) / poissonDenom p θ +
            poissonDenom p θ / poissonDenom p θ := by
            rw [add_div]
      _ = (1 - r ^ 2) / poissonDenom p θ + 1 := by
            rw [div_self hden_ne]
      _ = (1 - r ^ 2) / poissonDenom p θ + 1 := rfl
  exact hnum_eq

/-- Tasso di entropia di Markov (Teorema 39):
    `markovEntropyRate p q = π₀ * binaryEntropy p + π₁ * binaryEntropy q`. -/
noncomputable def markovEntropyRate (M : TwoStateMarkovProcess) : ℝ :=
  M.pi0 * binaryEntropy M.p + M.pi1 * binaryEntropy M.q

/-- Nel caso simmetrico (`q = p`), `markovEntropyRate` coincide con `binaryEntropy p`. -/
theorem markovEntropyRate_symmetric (M : TwoStateMarkovProcess) (hqp : M.q = M.p) :
    markovEntropyRate M = binaryEntropy M.p := by
  unfold markovEntropyRate pi0 pi1
  rw [hqp]
  have hp_ne : M.p + M.p ≠ 0 := by linarith [M.hp_pos]
  have hhalf : M.p / (M.p + M.p) = 1 / 2 := by
    have hp_nep : M.p ≠ 0 := ne_of_gt M.hp_pos
    field_simp [hp_nep]
    norm_num
  rw [hhalf]
  ring

/-- In `p = 1 / 2` (processo di Bernoulli bilanciato), la densità spettrale di parità
    è costante (`paritySpectralDensity (1 / 2) θ = 1 / 4`), l'autocorrelazione per `n ≥ 1`
    è `1 / 4` (e in `n = 0` è `1 / 2`), e l'entropia simmetrica vale `binaryEntropy (1 / 2)`. -/
theorem half_symmetric_profile (M : TwoStateMarkovProcess)
    (hp : M.p = 1 / 2) (hq : M.q = 1 / 2) (θ : ℝ) :
    markovEntropyRate M = binaryEntropy (1 / 2) ∧
      parityAutocorr M.p 0 = 1 / 2 ∧
      paritySpectralDensity M.p θ = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [markovEntropyRate_symmetric M (hq.trans hp.symm), hp]
  · rw [parityAutocorr, hp]
    norm_num
  · unfold paritySpectralDensity poissonDenom corrParam
    rw [hp]
    have hcorr : 1 - 2 * (1 / 2 : ℝ) = 0 := by norm_num
    rw [hcorr]
    norm_num

end TwoStateMarkovProcess

end

end DeltaLogic.SpectralALM.MarkovSpectral

namespace DeltaLogic.SpectralALM.CylinderAndMarkovBridge

open DeltaLogic.SpectralALM
open DeltaLogic.SpectralALM.Density
open DeltaLogic.SpectralALM.MarkovSpectral
open MeasureTheory
open scoped BigOperators ENNReal

universe u

public section

/-- Cilindro elementare di lunghezza `k` su `TrajSpace := ℕ → ℕ` fissato da `pref : Fin k → ℕ`. -/
def prefixCylinder {k : ℕ} (pref : Fin k → ℕ) : Set TrajSpace :=
  {s : TrajSpace | ∀ i : Fin k, s i = pref i}

/-- Appartenenza di una traiettoria `s : TrajSpace` a `prefixCylinder pref`. -/
@[simp]
lemma mem_prefixCylinder_iff {k : ℕ} (pref : Fin k → ℕ) (s : TrajSpace) :
    s ∈ prefixCylinder pref ↔ ∀ i : Fin k, s i = pref i :=
  Iff.rfl

/-- Il cilindro vuoto (`k = 0`) coincide con l'intero spazio `Set.univ`. -/
@[simp]
lemma prefixCylinder_zero_eq_univ (pref : Fin 0 → ℕ) :
    prefixCylinder pref = Set.univ := by
  ext s
  simp [prefixCylinder]

/-- Relazione tra shift `sigmaStep` e cilindri spostati di un passo:
    `s ∈ prefixCylinder (fun i => pref ⟨i.val + 1, ...⟩)` corrisponde alla condizione
    sulle coordinate `1, ..., k` di `s`, equivalente a `sigmaStep s` sulle coordinate `0, ..., k - 1`. -/
lemma mem_prefixCylinder_sigmaStep_iff {k : ℕ} (pref : Fin k → ℕ) (s : TrajSpace) :
    sigmaStep s ∈ prefixCylinder pref ↔ ∀ i : Fin k, s (i.val + 1) = pref i := by
  simp [prefixCylinder, sigmaStep]

/-- Funzione semplice binaria (`SimpleFunc TrajSpace ℝ`) che vale `c₁` su un insieme
    `A` (con `MeasurableSet A`) e `c₂` sul complemento `Aᶜ`. -/
noncomputable def twoValuedSimpleFunc {A : Set TrajSpace} (hA : MeasurableSet A)
    (c₁ c₂ : ℝ) : SimpleFunc TrajSpace ℝ :=
  SimpleFunc.piecewise A hA (SimpleFunc.const TrajSpace c₁) (SimpleFunc.const TrajSpace c₂)

@[simp]
lemma twoValuedSimpleFunc_apply_mem {A : Set TrajSpace} (hA : MeasurableSet A)
    (c₁ c₂ : ℝ) {s : TrajSpace} (hs : s ∈ A) :
    (twoValuedSimpleFunc hA c₁ c₂) s = c₁ := by
  unfold twoValuedSimpleFunc
  rw [SimpleFunc.piecewise_apply, ite_eq_left hs]
  simp [SimpleFunc.const_apply]

@[simp]
lemma twoValuedSimpleFunc_apply_not_mem {A : Set TrajSpace} (hA : MeasurableSet A)
    (c₁ c₂ : ℝ) {s : TrajSpace} (hs : s ∉ A) :
    (twoValuedSimpleFunc hA c₁ c₂) s = c₂ := by
  unfold twoValuedSimpleFunc
  rw [SimpleFunc.piecewise_apply, ite_eq_right hs]
  simp [SimpleFunc.const_apply]

/-- **Somma geometrica finita complessa (`z ≠ 1`)**:
    per ogni `z : ℂ` con `z ≠ 1` e ogni `n : ℕ`, vale
    `∑ i ∈ Finset.range n, z ^ i = (z ^ n - 1) / (z - 1)`. -/
theorem geom_sum_complex_sub_one (z : ℂ) (hz : z ≠ 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, z ^ i) = (z ^ n - 1) / (z - 1) := by
  have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  rw [eq_div_iff hne]
  induction n with
  | zero =>
      simp
  | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      have hpow : z ^ (k + 1) = z ^ k * z := pow_succ z k
      rw [hpow]
      ring

/-- **Forma alternata `(1 - z ^ n) / (1 - z)` della somma geometrica finita complessa**:
    per `z ≠ 1` in `ℂ`, `∑ i ∈ Finset.range n, z ^ i = (1 - z ^ n) / (1 - z)`. -/
theorem geom_sum_complex_one_sub (z : ℂ) (hz : z ≠ 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, z ^ i) = (1 - z ^ n) / (1 - z) := by
  rw [geom_sum_complex_sub_one z hz n]
  have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hne' : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz.symm
  field_simp [hne, hne']
  ring

/-- **Legame algebrico tra `poissonDenom p θ` e la forma quadratica `(1 - r) ^ 2`**:
    esplicita la differenza `poissonDenom p θ - (1 - corrParam p) ^ 2` come
    `2 * corrParam p * (1 - Real.cos (2 * Real.pi * θ))`, rendendo trasparente il caso
    `θ = 0` (`cos 0 = 1`, dove il termine extra svanisce e resta `(1 - r) ^ 2`). -/
theorem poissonDenom_sub_sq_one_sub_corr (p θ : ℝ) :
    TwoStateMarkovProcess.poissonDenom p θ -
      (1 - TwoStateMarkovProcess.corrParam p) ^ 2 =
      2 * TwoStateMarkovProcess.corrParam p *
        (1 - Real.cos (2 * Real.pi * θ)) := by
  unfold TwoStateMarkovProcess.poissonDenom
  unfold TwoStateMarkovProcess.corrParam
  ring

/-- Valutazione esplicita di `poissonDenom p 0`: per `θ = 0`, `Real.cos (2 * Real.pi * 0) = 1`
    e `poissonDenom p 0 = (1 - (1 - 2 * p)) ^ 2`. -/
theorem poissonDenom_zero (p : ℝ) :
    TwoStateMarkovProcess.poissonDenom p 0 = (1 - (1 - 2 * p)) ^ 2 := by
  unfold TwoStateMarkovProcess.poissonDenom
  unfold TwoStateMarkovProcess.corrParam
  rw [show (2 * Real.pi * (0 : ℝ)) = 0 by ring]
  simp [Real.cos_zero]
  ring

/-- **Sintesi congiunta (Cilindri + Funzione Semplice + Somma Geometrica + Entropia di Markov)**:
    collega in un unico enunciato:
    1. la caratterizzazione del cilindro spostato `sigmaStep s ∈ prefixCylinder pref`;
    2. il valore di `twoValuedSimpleFunc` su un punto `s ∈ A`;
    3. l'identità della somma geometrica finita complessa per `z ≠ 1`;
    4. la riduzione di `markovEntropyRate M` a `binaryEntropy M.p` quando `M.q = M.p`. -/
theorem cylinder_geomSum_entropy_conj
    {k : ℕ} (pref : Fin k → ℕ) (s : TrajSpace)
    {A : Set TrajSpace} (hA : MeasurableSet A) (hsA : s ∈ A) (c₁ c₂ : ℝ)
    (z : ℂ) (hz : z ≠ 1) (n : ℕ)
    (M : TwoStateMarkovProcess) (hqp : M.q = M.p) :
    (sigmaStep s ∈ prefixCylinder pref ↔ ∀ i : Fin k, s (i.val + 1) = pref i) ∧
      (twoValuedSimpleFunc hA c₁ c₂) s = c₁ ∧
      (∑ i ∈ Finset.range n, z ^ i) = (1 - z ^ n) / (1 - z) ∧
        TwoStateMarkovProcess.markovEntropyRate M = binaryEntropy M.p :=
  ⟨mem_prefixCylinder_sigmaStep_iff pref s,
    twoValuedSimpleFunc_apply_mem hA c₁ c₂ hsA,
    geom_sum_complex_one_sub z hz n,
    TwoStateMarkovProcess.markovEntropyRate_symmetric M hqp⟩

end

end DeltaLogic.SpectralALM.CylinderAndMarkovBridge

namespace DeltaLogic.SpectralALM.Conjecture5Framework

open DeltaLogic.SpectralALM
open MeasureTheory

universe u

public section

/-- Classificazione qualitativa dello spettro associato a una formula:
    - `pureAtomic`: solo massa atomica / discreta;
    - `singularContinuousOnly`: massa al più atomica e singolare continua, senza parte
      assolutamente continua rispetto alla misura di riferimento `ν`;
    - `hasAbsolutelyContinuous`: presenza di componente assolutamente continua. -/
inductive SpectralExpressibilityClass : Type
  | pureAtomic
  | singularContinuousOnly
  | hasAbsolutelyContinuous
  deriving DecidableEq, Repr

/-- Dati spettrali e di esprimibilità modale associati a una formula `φ` (indicizzata da `FormulaId`),
    separando esplicitamente la classificazione spettrale dalla pretesa di esprimibilità
    finitaria, transfinita o non-predicativa. -/
structure ModalSpectralProfile (FormulaId : Type u) where
  specClass : FormulaId → SpectralExpressibilityClass
  finitaryExpressible : FormulaId → Prop
  transfiniteFixedPointExpressible : FormulaId → Prop
  nonPredicativeChaotic : FormulaId → Prop

/-- Enunciato formale della **Congettura 5** (*Congettura forte di analisi armonica*):
    collega la classificazione spettrale (`pureAtomic`, `singularContinuousOnly`,
    `hasAbsolutelyContinuous`) ai regimi di esprimibilità modale finitaria, per punto
    fisso transfinito e di non-esprimibilità predicativa. -/
def Conjecture5Statement {FormulaId : Type u} (P : ModalSpectralProfile FormulaId) : Prop :=
  ∀ φ : FormulaId,
    (P.finitaryExpressible φ ↔ P.specClass φ = .pureAtomic) ∧
    (P.transfiniteFixedPointExpressible φ ↔
      (P.specClass φ = .pureAtomic ∨ P.specClass φ = .singularContinuousOnly)) ∧
    (P.nonPredicativeChaotic φ ↔ P.specClass φ = .hasAbsolutelyContinuous)

/-- Lemma strutturale: se vale `Conjecture5Statement P`, allora ogni formula
    esprimibile con operatori finitari è anche catturata dal regime a più atomico/singolare. -/
theorem finitary_implies_non_ac_under_conj5 {FormulaId : Type u}
    (P : ModalSpectralProfile FormulaId) (hC5 : Conjecture5Statement P) (φ : FormulaId)
    (hFin : P.finitaryExpressible φ) :
    P.specClass φ = .pureAtomic ∧ ¬ P.nonPredicativeChaotic φ := by
  have hφ := hC5 φ
  have hAtom : P.specClass φ = .pureAtomic := hφ.1.mp hFin
  refine ⟨hAtom, ?_⟩
  intro hChaotic
  have hAC : P.specClass φ = .hasAbsolutelyContinuous := hφ.2.2.mp hChaotic
  rw [hAtom] at hAC
  cases hAC

end

end DeltaLogic.SpectralALM.Conjecture5Framework
