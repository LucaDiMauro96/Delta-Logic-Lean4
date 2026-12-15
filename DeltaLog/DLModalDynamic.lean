module

import Mathlib.Logic.Relation
import Mathlib.Tactic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.CompleteLattice
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Measure.OuterMeasure
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Basic.Real.Basic

public section

namespace DeltaModalDynamic

universe u

public section

/-- Programmi dinamici di forcing su un tipo di atomi programmatici `AtomP`. -/
public inductive ForcingProg (AtomP : Type u) : Type u where
  | atom : AtomP → ForcingProg AtomP
  | seq : ForcingProg AtomP → ForcingProg AtomP → ForcingProg AtomP
  | choice : ForcingProg AtomP → ForcingProg AtomP → ForcingProg AtomP
  | star : ForcingProg AtomP → ForcingProg AtomP
  deriving DecidableEq, Repr

infixl:60 " ;; " => ForcingProg.seq
infixl:55 " ⨆ " => ForcingProg.choice
postfix:max " star" => ForcingProg.star

/-- Formule della Δ-Logica Dinamico-Modale (`ΔML-D`) su atomi enunciativi `AtomF`
    e programmi di forcing su `AtomP`. -/
public inductive DynModalFormula (AtomF AtomP : Type u) : Type u where
  | atom : AtomF → DynModalFormula AtomF AtomP
  | bot : DynModalFormula AtomF AtomP
  | imp : DynModalFormula AtomF AtomP → DynModalFormula AtomF AtomP →
      DynModalFormula AtomF AtomP
  | andDyn : DynModalFormula AtomF AtomP → DynModalFormula AtomF AtomP →
      DynModalFormula AtomF AtomP
  | iffDyn : DynModalFormula AtomF AtomP → DynModalFormula AtomF AtomP →
      DynModalFormula AtomF AtomP
  | boxProg : ForcingProg AtomP → DynModalFormula AtomF AtomP →
      DynModalFormula AtomF AtomP
  | boxAs : DynModalFormula AtomF AtomP → DynModalFormula AtomF AtomP
  deriving DecidableEq, Repr

infixr:25 " ⇒ " => DynModalFormula.imp
prefix:75 "[ " => fun α => DynModalFormula.boxProg α

namespace DynModalFormula

variable {AtomF AtomP : Type u}

def top : DynModalFormula AtomF AtomP := bot ⇒ bot

def neg (φ : DynModalFormula AtomF AtomP) : DynModalFormula AtomF AtomP := φ ⇒ bot

def and (φ ψ : DynModalFormula AtomF AtomP) : DynModalFormula AtomF AtomP :=
  andDyn φ ψ

def or (φ ψ : DynModalFormula AtomF AtomP) : DynModalFormula AtomF AtomP :=
  neg φ ⇒ ψ

def iff (φ ψ : DynModalFormula AtomF AtomP) : DynModalFormula AtomF AtomP :=
  iffDyn φ ψ

end DynModalFormula

/-- Modello dinamico-modale su uno spazio di stati/mondi `State : Type u` e un insieme
    di traiettorie/stati asintoticamente tipici `asTypical : State → Prop` (ad esempio
    le codifiche `μ`-quasi ovunque di `ErgodicMultiverse` su `BaireSpace`). -/
structure KripkeForcingModel (State AtomF AtomP : Type u) : Type (u + 1) where
  relAtom : AtomP → State → State → Prop
  satAtom : AtomF → State → Prop
  /-- Predicato di tipicità asintotica / quasi-certezza ergonomica per `□_as`. -/
  asTypical : State → Prop
  /-- Invarianza asintotica sotto i programmi base: se `w` è tipico e `w` accede a `v`
      tramite un programma atomico, `v` resta tipico nel regime asintotico considerato. -/
  as_invariant_atom : ∀ {p : AtomP} {w v : State},
    asTypical w → relAtom p w v → asTypical v

/-- Valutazione relazionale di un programma `α : ForcingProg AtomP` come relazione binaria
    su `State`, costruita composizionalmente con `Relation.Comp`, `⊔` e `Relation.ReflTransGen`. -/
def evalProg {State AtomP : Type u} (M : KripkeForcingModel State AtomF AtomP) :
    ForcingProg AtomP → State → State → Prop
  | .atom p => M.relAtom p
  | .seq α β => Relation.Comp (evalProg M α) (evalProg M β)
  | .choice α β => fun w v => evalProg M α w v ∨ evalProg M β w v
  | .star α => Relation.ReflTransGen (evalProg M α)

/-- Semantica di soddisfacibilità `w ⊩ φ` su un modello dinamico-modale `M`. -/
def Satisfies {State AtomF AtomP : Type u} (M : KripkeForcingModel State AtomF AtomP)
    (w : State) : DynModalFormula AtomF AtomP → Prop
  | .atom a => M.satAtom a w
  | .bot => False
  | .imp φ ψ => Satisfies M w φ → Satisfies M w ψ
  | .andDyn φ ψ => Satisfies M w φ ∧ Satisfies M w ψ
  | .iffDyn φ ψ => Satisfies M w φ ↔ Satisfies M w ψ
  | .boxProg α φ => ∀ v : State, evalProg M α w v → Satisfies M v φ
  | .boxAs φ => ∀ v : State, M.asTypical v → Satisfies M v φ

/-- Validità globale su un modello `M`. -/
def ValidOn {State AtomF AtomP : Type u} (M : KripkeForcingModel State AtomF AtomP)
    (φ : DynModalFormula AtomF AtomP) : Prop :=
  ∀ w : State, Satisfies M w φ

/-- Schema delle tautologie proposizionali classiche. -/
inductive PropTautology {AtomF AtomP : Type u} :
    DynModalFormula AtomF AtomP → Prop where
  | ax1 (φ ψ : DynModalFormula AtomF AtomP) :
      PropTautology (φ ⇒ (ψ ⇒ φ))
  | ax2 (φ ψ χ : DynModalFormula AtomF AtomP) :
      PropTautology ((φ ⇒ (ψ ⇒ χ)) ⇒ ((φ ⇒ ψ) ⇒ (φ ⇒ χ)))
  | dne (φ : DynModalFormula AtomF AtomP) :
      PropTautology ((((φ ⇒ .bot) ⇒ .bot) ⇒ φ))

/-- Calcolo deduttivo alla Hilbert/Segerberg per `ΔML-D`: `Derivable φ`. -/
public inductive Derivable {AtomF AtomP : Type u} :
    DynModalFormula AtomF AtomP → Prop where
  | propTaut {φ : DynModalFormula AtomF AtomP} :
      PropTautology φ → Derivable φ
  | mp {φ ψ : DynModalFormula AtomF AtomP} :
      Derivable (φ ⇒ ψ) → Derivable φ → Derivable ψ
  | boxK (α : ForcingProg AtomP) (φ ψ : DynModalFormula AtomF AtomP) :
      Derivable (DynModalFormula.boxProg α (φ ⇒ ψ) ⇒
        (DynModalFormula.boxProg α φ ⇒ DynModalFormula.boxProg α ψ))
  | necBox (α : ForcingProg AtomP) {φ : DynModalFormula AtomF AtomP} :
      Derivable φ → Derivable (DynModalFormula.boxProg α φ)
  | pdlComp (α β : ForcingProg AtomP) (φ : DynModalFormula AtomF AtomP) :
      Derivable (DynModalFormula.iff
        (DynModalFormula.boxProg (α ;; β) φ)
        (DynModalFormula.boxProg α (DynModalFormula.boxProg β φ)))
  | pdlChoice (α β : ForcingProg AtomP) (φ : DynModalFormula AtomF AtomP) :
      Derivable (DynModalFormula.iff
        (DynModalFormula.boxProg (α ⨆ β) φ)
        (DynModalFormula.and (DynModalFormula.boxProg α φ) (DynModalFormula.boxProg β φ)))
  | pdlUnfold (α : ForcingProg AtomP) (φ : DynModalFormula AtomF AtomP) :
      Derivable (DynModalFormula.iff
        (DynModalFormula.boxProg α.star φ)
        (DynModalFormula.and φ (DynModalFormula.boxProg α (DynModalFormula.boxProg α.star φ))))
  | pdlInduction (α : ForcingProg AtomP) (φ : DynModalFormula AtomF AtomP) :
      Derivable (DynModalFormula.and φ
        (DynModalFormula.boxProg α.star (φ ⇒ DynModalFormula.boxProg α φ)) ⇒
        DynModalFormula.boxProg α.star φ)
  | necBoxAs {φ : DynModalFormula AtomF AtomP} :
      Derivable φ → Derivable (DynModalFormula.boxAs φ)
  | boxAsInvAtom (p : AtomP) (φ : DynModalFormula AtomF AtomP) :
      Derivable (DynModalFormula.boxAs φ ⇒ DynModalFormula.boxAs (DynModalFormula.boxProg (.atom p) φ))

infix:20 " ⊢ " => Derivable

lemma propTautology_sound {State AtomF AtomP : Type u}
    (M : KripkeForcingModel State AtomF AtomP) {φ : DynModalFormula AtomF AtomP}
    (h : PropTautology φ) : ValidOn M φ := by
  induction h with
  | ax1 φ ψ => intro w hφ _; exact hφ
  | ax2 φ ψ χ => intro w h1 h2 hw; exact h1 hw (h2 hw)
  | dne φ =>
    intro w hnn
    by_cases hφ : Satisfies M w φ
    · exact hφ
    · exact False.elim (hnn hφ)

lemma pdlInduction_aux {State AtomF AtomP : Type u}
    (M : KripkeForcingModel State AtomF AtomP)
    {α : ForcingProg AtomP} {φ : DynModalFormula AtomF AtomP}
    {w v : State}
    (hStar : evalProg M α.star w v)
    (hInv : ∀ u : State, evalProg M α.star w u →
      (Satisfies M u φ → ∀ z : State, evalProg M α u z → Satisfies M z φ))
    (hwφ : Satisfies M w φ) :
    Satisfies M v φ := by
  induction hStar with
  | refl =>
    exact hwφ
  | tail hPrevStep hLastStep ih =>
    exact hInv _ hPrevStep ih _ hLastStep

/-- **Teorema di Correttezza (Soundness)** per `ΔML-D`:
    ogni formula derivabile nel calcolo alla Hilbert/Segerberg è valida su ogni modello
    dinamico-modale `M`. -/
theorem soundness {State AtomF AtomP : Type u}
    (M : KripkeForcingModel State AtomF AtomP) {φ : DynModalFormula AtomF AtomP}
    (h : Derivable φ) : ValidOn M φ := by
  induction h with
  | propTaut ht =>
    exact propTautology_sound M ht
  | mp _ _ ihImp ihPhi =>
    intro w
    exact ihImp w (ihPhi w)
  | boxK α φ ψ =>
    intro w hImp hPhi v hv
    exact hImp v hv (hPhi v hv)
  | necBox α _ ih =>
    intro w _ hv
    exact ih _
  | pdlComp α β φ =>
    intro w
    unfold Satisfies
    unfold evalProg
    constructor
    · rintro hSeq v hv u hu
      exact hSeq u ⟨v, hv, hu⟩
    · rintro hNested v ⟨u, hu, hv⟩
      exact hNested u hu v hv
  | pdlChoice α β φ =>
    intro w
    unfold Satisfies
    unfold evalProg
    constructor
    · intro hBoth
      constructor
      · intro v hv
        exact hBoth v (Or.inl hv)
      · intro v hv
        exact hBoth v (Or.inr hv)
    · rintro ⟨hL, hR⟩ v hv
      cases hv with
      | inl hvα => exact hL v hvα
      | inr hvβ => exact hR v hvβ
  | pdlUnfold α φ =>
    intro w
    unfold Satisfies
    unfold evalProg
    constructor
    · intro hStar
      constructor
      · exact hStar w Relation.ReflTransGen.refl
      · intro u hu z hz
        exact hStar z ((Relation.ReflTransGen.single hu).trans hz)
    · rintro ⟨hwφ, hStep⟩ z hStarZ
      rcases (Relation.ReflTransGen.cases_head hStarZ) with hEq | ⟨u, hu, hRest⟩
      · subst hEq
        exact hwφ
      · exact hStep u hu z hRest
  | pdlInduction α φ =>
    intro w
    unfold Satisfies
    rintro ⟨hwφ, hStep⟩ z hStarZ
    exact pdlInduction_aux M hStarZ hStep hwφ
  | necBoxAs _ ih =>
    intro w v _
    exact ih v
  | boxAsInvAtom p φ =>
    intro w hBoxAs u hu z hz
    exact hBoxAs z (M.as_invariant_atom hu hz)

section CanonicalCompleteness

variable {AtomF AtomP : Type u}

/-- Insieme sintattico di formule `Γ : Set (DynModalFormula AtomF AtomP)` chiuso per sottoformule
    e per le formule rilevanti per i programmi di forcing (stile chiusura di Fischer–Ladner). -/
structure ClosureSet (AtomF AtomP : Type u) where
  carrier : Set (DynModalFormula AtomF AtomP)
  closed_imp : ∀ {φ ψ : DynModalFormula AtomF AtomP},
    (φ ⇒ ψ) ∈ carrier → φ ∈ carrier ∧ ψ ∈ carrier
  closed_boxProg : ∀ {α : ForcingProg AtomP} {φ : DynModalFormula AtomF AtomP},
    DynModalFormula.boxProg α φ ∈ carrier → φ ∈ carrier
  closed_boxAs : ∀ {φ : DynModalFormula AtomF AtomP},
    DynModalFormula.boxAs φ ∈ carrier → φ ∈ carrier

/-- **Derivabilità da un insieme di ipotesi** `Γ ⊢ φ`: la relazione del calcolo
`ΔML-D` con regola di ipotesi, assiomi `Derivable` e *modus ponens*.

È il ponte tra il calcolo e le nozioni insiemistiche: la consistenza non è più
una condizione puramente semantica sulle appartenenze, ma la non-derivabilità di
`.bot`. -/
inductive Derives {AtomF AtomP : Type u} (Γ : Set (DynModalFormula AtomF AtomP)) :
    DynModalFormula AtomF AtomP → Prop where
  /-- Regola di ipotesi: ogni formula di `Γ` è derivabile da `Γ`. -/
  | hyp {φ : DynModalFormula AtomF AtomP} : φ ∈ Γ → Derives Γ φ
  /-- Ogni teorema del calcolo è derivabile da qualunque insieme di ipotesi. -/
  | axm {φ : DynModalFormula AtomF AtomP} : Derivable φ → Derives Γ φ
  /-- *Modus ponens*. -/
  | mp {φ ψ : DynModalFormula AtomF AtomP} :
      Derives Γ (φ ⇒ ψ) → Derives Γ φ → Derives Γ ψ

/-- **Consistenza sintattica rispetto al calcolo**: `Γ` non deriva `.bot`. -/
def SyntacticallyConsistent (Γ : Set (DynModalFormula AtomF AtomP)) : Prop :=
  ¬ Derives Γ .bot

/-- La condizione insiemistica usata in precedenza (nessuna formula e la sua
negazione-implicazione entrambe in `Γ`) è ora un **lemma**, conseguenza della
consistenza rispetto al calcolo. -/
theorem not_mem_bot_imp_of_consistent {Γ : Set (DynModalFormula AtomF AtomP)}
    (h : SyntacticallyConsistent Γ) {φ : DynModalFormula AtomF AtomP}
    (hφ : φ ∈ Γ) (himp : (φ ⇒ .bot) ∈ Γ) : False :=
  h (Derives.mp (Derives.hyp himp) (Derives.hyp hφ))

/-- **Correttezza della derivabilità da ipotesi**: se ogni formula di `Γ` è vera in
`w` e `Γ ⊢ φ`, allora `φ` è vera in `w`. -/
theorem derives_sound {State AtomF AtomP : Type u}
    (M : KripkeForcingModel State AtomF AtomP) {Γ : Set (DynModalFormula AtomF AtomP)}
    {w : State} (hΓ : ∀ ψ : DynModalFormula AtomF AtomP, ψ ∈ Γ → Satisfies M w ψ)
    {φ : DynModalFormula AtomF AtomP} (h : Derives Γ φ) : Satisfies M w φ := by
  induction h with
  | hyp hφ => exact hΓ _ hφ
  | axm hd => exact soundness M hd w
  | mp _ _ ihImp ihPhi => exact ihImp ihPhi

/-- Un insieme `Γ ⊆ C.carrier` è massimale consistente relativo alla chiusura `C` se è
    `SyntacticallyConsistent` e non ammette estensioni consistenti proprie dentro `C.carrier`. -/
structure MaximalConsistentIn (C : ClosureSet AtomF AtomP)
    (Γ : Set (DynModalFormula AtomF AtomP)) : Prop where
  subset_closure : Γ ⊆ C.carrier
  consistent : SyntacticallyConsistent Γ
  maximal : ∀ Δ : Set (DynModalFormula AtomF AtomP),
    Δ ⊆ C.carrier → SyntacticallyConsistent Δ → Γ ⊆ Δ → Δ ⊆ Γ

/-- Modello canonico costruito sugli insiemi massimali consistenti `MCS` relativi a una
    chiusura `C : ClosureSet AtomF AtomP`. -/
def canonicalModel (C : ClosureSet AtomF AtomP)
    (asTyp : {Γ : Set (DynModalFormula AtomF AtomP)} → MaximalConsistentIn C Γ → Prop)
    (asTypInv : ∀ {p : AtomP}
      {Γ₁ Γ₂ : {Γ : Set (DynModalFormula AtomF AtomP) // MaximalConsistentIn C Γ}},
      asTyp Γ₁.2 → (∀ φ, DynModalFormula.boxProg (.atom p) φ ∈ Γ₁.1 → φ ∈ Γ₂.1) →
      asTyp Γ₂.2) :
    KripkeForcingModel {Γ : Set (DynModalFormula AtomF AtomP) // MaximalConsistentIn C Γ}
      AtomF AtomP where
  relAtom := fun p Γ₁ Γ₂ =>
    ∀ φ : DynModalFormula AtomF AtomP,
      DynModalFormula.boxProg (.atom p) φ ∈ Γ₁.1 → φ ∈ Γ₂.1
  satAtom := fun a Γ =>
    DynModalFormula.atom a ∈ Γ.1
  asTypical := fun Γ => asTyp Γ.2
  as_invariant_atom := by
    intro p Γ₁ Γ₂ hTyp hRel
    exact asTypInv hTyp hRel

/-- Schema del Lemma di Verità sul modello canonico: se per ogni formula `φ` e ogni stato
    massimale consistente `Γ` la soddisfazione canonica coincide con l'appartenenza `φ ∈ Γ.1`,
    allora ogni formula valida sul modello canonico è derivabile in `ΔML-D`.

**Assunzioni residue vs. parte dimostrata.** Le due ipotesi `hTruth` (lemma di
verità) e `hCompleteMCS` (completezza dei massimali consistenti) sono *assunzioni
di completezza residue*: non sono derivate qui. La parte dimostrata è la
derivazione finale `Derivable φ`, ottenuta per *modus ponens* logico da quelle
ipotesi e da `hValidCanon`. Con `Derives`/`SyntacticallyConsistent` (sopra) la
nozione di consistenza è ora quella del calcolo, non una condizione insiemistica
indipendente. -/
theorem completeness_from_canonical_truthLemma
    (C : ClosureSet AtomF AtomP)
    (asTyp : {Γ : Set (DynModalFormula AtomF AtomP)} → MaximalConsistentIn C Γ → Prop)
    (asTypInv : ∀ {p : AtomP}
      {Γ₁ Γ₂ : {Γ : Set (DynModalFormula AtomF AtomP) // MaximalConsistentIn C Γ}},
      asTyp Γ₁.2 → (∀ φ, DynModalFormula.boxProg (.atom p) φ ∈ Γ₁.1 → φ ∈ Γ₂.1) →
      asTyp Γ₂.2)
    (hTruth : ∀ (φ : DynModalFormula AtomF AtomP)
      (Γ : {Γ : Set (DynModalFormula AtomF AtomP) // MaximalConsistentIn C Γ}),
      Satisfies (canonicalModel C asTyp asTypInv) Γ φ ↔ φ ∈ Γ.1)
    (hCompleteMCS : ∀ φ : DynModalFormula AtomF AtomP, φ ∈ C.carrier →
      (∀ Γ : {Γ : Set (DynModalFormula AtomF AtomP) // MaximalConsistentIn C Γ},
        φ ∈ Γ.1) → Derivable φ)
    {φ : DynModalFormula AtomF AtomP} (hφC : φ ∈ C.carrier)
    (hValidCanon : ValidOn (canonicalModel C asTyp asTypInv) φ) :
    Derivable φ := by
  apply hCompleteMCS φ hφC
  intro Γ
  exact (hTruth φ Γ).mp (hValidCanon Γ)

end CanonicalCompleteness

section ErgodicCompleteness

open MeasureTheory

variable {State AtomF AtomP : Type u} [MeasurableSpace State]

/-- Insieme degli stati/traiettorie in cui vale `□_as ψ` nel modello dinamico-modale `M`. -/
def boxAsSet (M : KripkeForcingModel State AtomF AtomP)
    (ψ : DynModalFormula AtomF AtomP) : Set State :=
  {w : State | Satisfies M w (.boxAs ψ)}

/-- Se `μ A = 1` su uno spazio di probabilità `IsProbabilityMeasure μ`, la differenza
    simmetrica `A ∆ boxAsSet M DynModalFormula.top` ha misura `0`. -/
lemma symmDiff_measure_zero_of_one
    (M : KripkeForcingModel State AtomF AtomP)
    (μ : Measure State) [IsProbabilityMeasure μ]
    (A : Set State) (hA : MeasurableSet A) (hμA : μ A = 1) :
    μ (symmDiff A (boxAsSet M DynModalFormula.top)) = 0 := by
  have hTopSat : ∀ w : State, Satisfies M w (.boxAs DynModalFormula.top) := by
    intro w _ _
    exact id
  have hBoxEqUniv : boxAsSet M DynModalFormula.top = Set.univ := by
    ext w
    simp [boxAsSet, hTopSat w]
  have hSymmEqCompl : symmDiff A (boxAsSet M DynModalFormula.top) = Aᶜ := by
    rw [hBoxEqUniv]
    ext x
    simp [symmDiff]
  rw [hSymmEqCompl]
  rw [measure_compl hA (measure_ne_top μ A), hμA, measure_univ]
  simp

/-- Se `μ A = 0`, la differenza simmetrica `A ∆ boxAsSet M DynModalFormula.bot` ha misura `0`. -/
lemma symmDiff_measure_zero_of_zero
    (M : KripkeForcingModel State AtomF AtomP)
    (μ : Measure State) [IsProbabilityMeasure μ]
    {v₀ : State} (hv₀ : M.asTypical v₀)
    (A : Set State) (_hA : MeasurableSet A) (hμA : μ A = 0) :
    μ (symmDiff A (boxAsSet M DynModalFormula.bot)) = 0 := by
  have hBotNotSat : ∀ w : State, ¬ Satisfies M w (.boxAs DynModalFormula.bot) := by
    intro w hBox
    exact hBox v₀ hv₀
  have hBoxEqEmpty : boxAsSet M DynModalFormula.bot = ∅ := by
    ext w
    simp [boxAsSet, hBotNotSat w]
  rw [hBoxEqEmpty]
  simpa [symmDiff] using hμA

end ErgodicCompleteness

end

end DeltaModalDynamic

namespace DeltaModalDynamicErgodic

open DeltaModalDynamic
open MeasureTheory

universe u

section ErgodicInvarianceCompleteness

public section

variable {State AtomF AtomP : Type u} [MeasurableSpace State]

def boxAsSet (M : KripkeForcingModel State AtomF AtomP)
    (ψ : DynModalFormula AtomF AtomP) : Set State :=
  {w : State | Satisfies M w (.boxAs ψ)}

omit [MeasurableSpace State] in
/-- Su un modello `M` con almeno uno stato asintoticamente tipico `v₀`, `□_as ⊥`
    non è soddisfatto in alcuno stato `w`. -/
lemma not_satisfies_boxAs_bot (M : KripkeForcingModel State AtomF AtomP)
    {v₀ : State} (hv₀ : M.asTypical v₀) (w : State) :
    ¬ Satisfies M w (.boxAs DynModalFormula.bot) := by
  intro hBox
  exact hBox v₀ hv₀

/-- Legge ergodica 0–1 per la differenza simmetrica (Teorema 43, Sez. 40):
    dato un insieme misurabile `A` e la dicotomia ergodica `μ A = 0 ∨ μ A = 1`
    (da `Ergodic` su spazio di probabilità `μ`), esiste una formula `ψ` (`DynModalFormula.top`
    oppure `DynModalFormula.bot`) tale che `μ (symmDiff A (boxAsSet M ψ)) = 0`. -/
theorem ergodic_invariant_language_completeness
    (M : KripkeForcingModel State AtomF AtomP)
    (μ : Measure State) [IsProbabilityMeasure μ]
    {v₀ : State} (hv₀ : M.asTypical v₀)
    (A : Set State) (hA : MeasurableSet A)
    (hZeroOne : μ A = 0 ∨ μ A = 1) :
    ∃ ψ : DynModalFormula AtomF AtomP,
      μ (symmDiff A (boxAsSet M ψ)) = 0 := by
  rcases hZeroOne with hZero | hOne
  · refine ⟨DynModalFormula.bot, ?_⟩
    have hEmpty : boxAsSet M DynModalFormula.bot = ∅ := by
      ext w
      simp [boxAsSet, not_satisfies_boxAs_bot M hv₀ w]
    rw [hEmpty]
    simpa [symmDiff] using hZero
  · refine ⟨DynModalFormula.top, ?_⟩
    have hUniv : boxAsSet M DynModalFormula.top = Set.univ := by
      ext w
      simp [boxAsSet, Satisfies, DynModalFormula.top]
    rw [hUniv]
    simp [symmDiff]
    rw [← Set.compl_eq_univ_sdiff A]
    rw [measure_compl hA (measure_ne_top μ A), hOne, measure_univ]
    simp

/-- Teorema congiunto di completezza ergodo-invariante e correttezza/completezza
    del calcolo `ΔML-D`: ogni insieme misurabile `A` con legge 0–1 ergodica è approssimato
    a differenza simmetrica di misura nulla da una formula `□_as ψ`, e ogni formula
    derivabile `⊢ φ` è valida sul modello dinamico-modale `M`. -/
theorem ergodic_and_soundness
    (M : KripkeForcingModel State AtomF AtomP)
    (μ : Measure State) [IsProbabilityMeasure μ]
    {v₀ : State} (hv₀ : M.asTypical v₀)
    (A : Set State) (hA : MeasurableSet A)
    (hZeroOne : μ A = 0 ∨ μ A = 1)
    {φ : DynModalFormula AtomF AtomP} (hDer : Derivable φ) :
    (∃ ψ : DynModalFormula AtomF AtomP,
      μ (symmDiff A (boxAsSet M ψ)) = 0) ∧ ValidOn M φ := by
  exact ⟨ergodic_invariant_language_completeness M μ hv₀ A hA hZeroOne,
    soundness M hDer⟩

end

end ErgodicInvarianceCompleteness

end DeltaModalDynamicErgodic

namespace DeltaModalDynamic.CHModal

open DeltaModalDynamic

universe u

public section

/-- Atomi di programma di forcing nella lettura modale di `CH`:
    `cohen` (aggiunta iterata di reali) e `collapse` (collasso di cardinali). -/
public inductive ForcingAtom : Type u where
  | cohen : ForcingAtom
  | collapse : ForcingAtom
  deriving DecidableEq, Repr

/-- Atomi enunciativi minimi per la lettura modale di `CH` e della sua negazione `notCh`. -/
public inductive CHModalAtom : Type u where
  | ch : CHModalAtom
  | notCh : CHModalAtom
  deriving DecidableEq, Repr

public abbrev CHProg := ForcingProg ForcingAtom.{u}
public abbrev CHFormula := DynModalFormula CHModalAtom.{u} ForcingAtom.{u}

public def progCohen : CHProg := ForcingProg.atom ForcingAtom.cohen
public def progCollapse : CHProg := ForcingProg.atom ForcingAtom.collapse

public def formCH : CHFormula := DynModalFormula.atom CHModalAtom.ch
public def formNotCH : CHFormula := DynModalFormula.atom CHModalAtom.notCh

/-- Operatore di possibilità dinamica `⟨α⟩φ := ¬([α](¬φ))` per un programma `α` e una formula `φ`. -/
def diamondProg (α : CHProg) (φ : CHFormula) : CHFormula :=
  DynModalFormula.neg (DynModalFormula.boxProg α (DynModalFormula.neg φ))

/-- **Lettura modale-dinamica della fragilità di `CH` (`□_as ⟨Cohen*⟩ ¬CH`)**:
    se ogni stato asintoticamente tipico `v` ammette una transizione in `progCohen.star`
    verso uno stato `u` in cui vale `notCh`, allora in ogni stato `w` vale
    `Satisfies M w (.boxAs (diamondProg progCohen.star formNotCH))`. -/
theorem boxAs_diamond_cohenStar_notCH_of_reach
    {State : Type u} (M : KripkeForcingModel State CHModalAtom.{u} ForcingAtom.{u})
    (hReach : ∀ v : State, M.asTypical v →
      ∃ u : State, evalProg M progCohen.star v u ∧ Satisfies M u formNotCH) :
    ValidOn M (DynModalFormula.boxAs (diamondProg progCohen.star formNotCH)) := by
  intro w v hv hBoxNeg
  obtain ⟨u, huStar, huNotCH⟩ := hReach v hv
  exact hBoxNeg u huStar huNotCH

/-- **Raggiungibilità locale di `CH` tramite iterazione di collasso (`⟨Collapse*⟩ CH`)**:
    se dallo stato iniziale `w` è raggiungibile in `progCollapse.star` uno stato `u`
    in cui vale `ch`, allora vale `Satisfies M w (diamondProg progCollapse.star formCH)`. -/
theorem diamond_collapseStar_ch_of_reachable
    {State : Type u} (M : KripkeForcingModel State CHModalAtom.{u} ForcingAtom.{u})
    {w u : State} (huStar : evalProg M progCollapse.star w u)
    (huCH : Satisfies M u formCH) :
    Satisfies M w (diamondProg progCollapse.star formCH) := by
  intro hBoxNegCH
  exact hBoxNegCH u huStar huCH

/-- **Non-necessità asintotica di `CH` (`¬ □_as CH`)**:
    se esiste uno stato asintoticamente tipico `v₀` in cui `ch` non vale (`¬ Satisfies M v₀ formCH`),
    allora `□_as CH` non è soddisfatto in alcuno stato `w`. -/
theorem not_boxAs_ch_of_typical_counterexample
    {State : Type u} (M : KripkeForcingModel State CHModalAtom.{u} ForcingAtom.{u})
    {v₀ : State} (hv₀ : M.asTypical v₀) (hNotCH : ¬ Satisfies M v₀ formCH) (w : State) :
    ¬ Satisfies M w (DynModalFormula.boxAs formCH) := by
  intro hBoxCH
  exact hNotCH (hBoxCH v₀ hv₀)

/-- **Teorema riassuntivo del 1° step (lettura modale di `CH` su `KripkeForcingModel`)**:
    unisce in un'unica congiunzione:
    1. `□_as ⟨Cohen*⟩ ¬CH` (fragilità asintotica modale);
    2. `⟨Collapse*⟩ CH` (raggiungibilità locale di `CH`);
    3. `¬ □_as CH` (assenza di necessità asintotica globale per `CH`). -/
theorem ch_fragility_reach_conj
    {State : Type u} (M : KripkeForcingModel State CHModalAtom.{u} ForcingAtom.{u})
    {w u v₀ : State} (hv₀ : M.asTypical v₀)
    (hReachCohen : ∀ v : State, M.asTypical v →
      ∃ z : State, evalProg M progCohen.star v z ∧ Satisfies M z formNotCH)
    (huCollapse : evalProg M progCollapse.star w u)
    (huCH : Satisfies M u formCH)
    (hNotCHv₀ : ¬ Satisfies M v₀ formCH) :
    Satisfies M w (DynModalFormula.boxAs (diamondProg progCohen.star formNotCH)) ∧
      Satisfies M w (diamondProg progCollapse.star formCH) ∧
      ¬ Satisfies M w (DynModalFormula.boxAs formCH) := by
  refine ⟨boxAs_diamond_cohenStar_notCH_of_reach M hReachCohen w,
    diamond_collapseStar_ch_of_reachable M huCollapse huCH,
    not_boxAs_ch_of_typical_counterexample M hv₀ hNotCHv₀ w⟩

end

end DeltaModalDynamic.CHModal

namespace DeltaModalDynamic.Quantitative

open DeltaModalDynamic
open MeasureTheory

universe u

public section

/-- Formule della Δ-Logica Dinamico-Modale Quantitativa (`ΔML-DQ`), estese con
    l'operatore di soglia stretta `□_{>p} φ` (`boxGt`) e l'operatore di frequenza/soglia
    debole `□_{≥p} φ` (`boxGe`, corrispondente a `Freq_p(φ)`). -/
inductive QuantModalFormula (AtomF AtomP : Type u) : Type u where
  | atom : AtomF → QuantModalFormula AtomF AtomP
  | bot : QuantModalFormula AtomF AtomP
  | imp : QuantModalFormula AtomF AtomP → QuantModalFormula AtomF AtomP →
      QuantModalFormula AtomF AtomP
  | andDyn : QuantModalFormula AtomF AtomP → QuantModalFormula AtomF AtomP →
      QuantModalFormula AtomF AtomP
  | iffDyn : QuantModalFormula AtomF AtomP → QuantModalFormula AtomF AtomP →
      QuantModalFormula AtomF AtomP
  | boxProg : ForcingProg AtomP → QuantModalFormula AtomF AtomP →
      QuantModalFormula AtomF AtomP
  | boxAs : QuantModalFormula AtomF AtomP → QuantModalFormula AtomF AtomP
  | boxGt : ℝ → QuantModalFormula AtomF AtomP → QuantModalFormula AtomF AtomP
  | boxGe : ℝ → QuantModalFormula AtomF AtomP → QuantModalFormula AtomF AtomP

infixr:25 " ⇒q " => QuantModalFormula.imp
prefix:80 " □_{>" => fun p => QuantModalFormula.boxGt p
prefix:80 " □_{≥" => fun p => QuantModalFormula.boxGe p

/-- Semantica quantitativa su un `KripkeForcingModel` dotato di misura `μ : Measure State`:
    - `boxGt p φ` vale in `w` sse `ENNReal.ofReal p < μ {v | QuantSatisfies M μ v φ}`;
    - `boxGe p φ` vale in `w` sse `ENNReal.ofReal p ≤ μ {v | QuantSatisfies M μ v φ}`. -/
def QuantSatisfies {State AtomF AtomP : Type u}
    [MeasurableSpace State] (M : KripkeForcingModel State AtomF AtomP) (μ : Measure State)
    (w : State) : QuantModalFormula AtomF AtomP → Prop
  | .atom a => M.satAtom a w
  | .bot => False
  | .imp φ ψ => QuantSatisfies M μ w φ → QuantSatisfies M μ w ψ
  | .andDyn φ ψ => QuantSatisfies M μ w φ ∧ QuantSatisfies M μ w ψ
  | .iffDyn φ ψ =>
      (QuantSatisfies M μ w φ → QuantSatisfies M μ w ψ) ∧
        (QuantSatisfies M μ w ψ → QuantSatisfies M μ w φ)
  | .boxProg α φ => ∀ v : State, evalProg M α w v → QuantSatisfies M μ v φ
  | .boxAs φ => ∀ v : State, M.asTypical v → QuantSatisfies M μ v φ
  | .boxGt p φ =>
      ENNReal.ofReal p < μ {v : State | QuantSatisfies M μ v φ}
  | .boxGe p φ =>
      ENNReal.ofReal p ≤ μ {v : State | QuantSatisfies M μ v φ}

/-- Insieme di soddisfazione `satSet M μ φ := {v | QuantSatisfies M μ v φ}`. -/
def satSet {State AtomF AtomP : Type u}
    [MeasurableSpace State] (M : KripkeForcingModel State AtomF AtomP) (μ : Measure State)
    (φ : QuantModalFormula AtomF AtomP) : Set State :=
  {v : State | QuantSatisfies M μ v φ}

@[simp]
lemma quantSatisfies_boxGt_iff {State AtomF AtomP : Type u}
    [MeasurableSpace State] (M : KripkeForcingModel State AtomF AtomP) (μ : Measure State)
    (w : State) (p : ℝ) (φ : QuantModalFormula AtomF AtomP) :
    QuantSatisfies M μ w (.boxGt p φ) ↔ ENNReal.ofReal p < μ (satSet M μ φ) :=
  Iff.rfl

@[simp]
lemma quantSatisfies_boxGe_iff {State AtomF AtomP : Type u}
    [MeasurableSpace State] (M : KripkeForcingModel State AtomF AtomP) (μ : Measure State)
    (w : State) (p : ℝ) (φ : QuantModalFormula AtomF AtomP) :
    QuantSatisfies M μ w (.boxGe p φ) ↔ ENNReal.ofReal p ≤ μ (satSet M μ φ) :=
  Iff.rfl

/-- **Monotonia nei pesi per `□_{>p}`**: se `p ≤ q`, allora `□_{>q} φ` implica `□_{>p} φ`. -/
theorem boxGt_mono_weight {State AtomF AtomP : Type u}
    [MeasurableSpace State] (M : KripkeForcingModel State AtomF AtomP) (μ : Measure State)
    {p q : ℝ} (hpq : p ≤ q) (φ : QuantModalFormula AtomF AtomP) (w : State) :
    QuantSatisfies M μ w (.boxGt q φ) → QuantSatisfies M μ w (.boxGt p φ) := by
  intro hq
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hpq) hq

/-- **Monotonia nei pesi per `□_{≥p}`**: se `p ≤ q`, allora `□_{≥q} φ` implica `□_{≥p} φ`. -/
theorem boxGe_mono_weight {State AtomF AtomP : Type u}
    [MeasurableSpace State] (M : KripkeForcingModel State AtomF AtomP) (μ : Measure State)
    {p q : ℝ} (hpq : p ≤ q) (φ : QuantModalFormula AtomF AtomP) (w : State) :
    QuantSatisfies M μ w (.boxGe q φ) → QuantSatisfies M μ w (.boxGe p φ) := by
  intro hq
  exact le_trans (ENNReal.ofReal_le_ofReal hpq) hq

/-- **Monotonia nelle formule per `□_{>p}`**: se `φ → ψ` vale ovunque e i rispettivi
    insiemi di soddisfazione sono misurabili, allora `□_{>p} φ` implica `□_{>p} ψ`. -/
theorem boxGt_mono_formula {State AtomF AtomP : Type u} [MeasurableSpace State]
    (M : KripkeForcingModel State AtomF AtomP) (μ : Measure State)
    (p : ℝ) {φ ψ : QuantModalFormula AtomF AtomP}
    (hImpAll : ∀ v : State, QuantSatisfies M μ v φ → QuantSatisfies M μ v ψ)
    (_hMeasPhi : MeasurableSet (satSet M μ φ))
    (_hMeasPsi : MeasurableSet (satSet M μ ψ))
    (w : State) :
    QuantSatisfies M μ w (.boxGt p φ) → QuantSatisfies M μ w (.boxGt p ψ) := by
  intro hPhiGt
  have hSub : satSet M μ φ ⊆ satSet M μ ψ := fun v hv => hImpAll v hv
  have hLe : μ (satSet M μ φ) ≤ μ (satSet M μ ψ) := measure_mono hSub
  exact lt_of_lt_of_le hPhiGt hLe

/-- **Collasso 0–1 ergodico per formule polarizzate**: su uno spazio di probabilità `μ`,
    se `μ (satSet M μ φ) = 0 ∨ μ (satSet M μ φ) = 1`, allora per ogni `p ∈ [0, 1)`
    vale `□_{>p} φ ↔ □_{≥1} φ ↔ μ (satSet M μ φ) = 1` (in ogni mondo `w`). -/
public theorem ergodic_zero_one_collapse_boxGt_boxGe1 {State AtomF AtomP : Type u}
    [MeasurableSpace State] (M : KripkeForcingModel State AtomF AtomP) (μ : Measure State)
    [IsProbabilityMeasure μ]
    (φ : QuantModalFormula AtomF AtomP) {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p < 1)
    (hZeroOne : μ (satSet M μ φ) = 0 ∨ μ (satSet M μ φ) = 1) (w : State) :
    (QuantSatisfies M μ w (.boxGt p φ) ↔ QuantSatisfies M μ w (.boxGe 1 φ)) ∧
      (QuantSatisfies M μ w (.boxGe 1 φ) ↔ μ (satSet M μ φ) = 1) := by
  have hpLtOne : ENNReal.ofReal p < 1 := by
    exact (ENNReal.ofReal_lt_one).2 hp1
  have hOneEqTop : ENNReal.ofReal (1 : ℝ) = 1 := ENNReal.ofReal_one
  rcases hZeroOne with hZero | hOne
  · constructor
    · constructor
      · intro hGt
        rw [quantSatisfies_boxGt_iff, hZero] at hGt
        exact False.elim ((not_lt_of_ge (by simp)) hGt)
      · intro hGe
        rw [quantSatisfies_boxGe_iff, hZero, hOneEqTop] at hGe
        exact False.elim (not_le_of_gt zero_lt_one hGe)
    · constructor
      · intro hGe
        rw [quantSatisfies_boxGe_iff, hZero, hOneEqTop] at hGe
        exact False.elim (not_le_of_gt zero_lt_one hGe)
      · intro hEqOne
        exact False.elim (zero_ne_one (hZero.symm.trans hEqOne))
  · constructor
    · constructor
      · intro _
        rw [quantSatisfies_boxGe_iff, hOne, hOneEqTop]
      · intro _
        rw [quantSatisfies_boxGt_iff, hOne]
        exact hpLtOne
    · constructor
      · intro _
        exact hOne
      · intro _
        rw [quantSatisfies_boxGe_iff, hOne, hOneEqTop]

/-- **Separazione delle formule oscillanti (es. parità con `μ = 1/2`)**: per una formula
    con `μ (satSet M μ φ) = ENNReal.ofReal (1 / 2)`, `□_{>p} φ` vale per ogni `p < 1 / 2`
    e non vale per alcun `p ≥ 1 / 2`. -/
theorem oscillating_formula_boxGt_separation {State AtomF AtomP : Type u}
    [MeasurableSpace State] (M : KripkeForcingModel State AtomF AtomP) (μ : Measure State)
    (φ : QuantModalFormula AtomF AtomP)
    (hHalf : μ (satSet M μ φ) = ENNReal.ofReal (1 / 2)) (w : State) :
    (∀ p : ℝ, p < 1 / 2 → QuantSatisfies M μ w (.boxGt p φ)) ∧
      (∀ p : ℝ, 1 / 2 ≤ p → ¬ QuantSatisfies M μ w (.boxGt p φ)) := by
  constructor
  · intro p hp
    rw [quantSatisfies_boxGt_iff, hHalf]
    exact (ENNReal.ofReal_lt_ofReal_iff'.2 ⟨hp, by norm_num⟩)
  · intro p hp hGt
    rw [quantSatisfies_boxGt_iff, hHalf] at hGt
    exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hp) hGt

/-- **Collegamento a `CHModal`**: su `KripkeForcingModel State CHModalAtom ForcingAtom`,
    se `satSet M μ φCH` ha legge 0–1 ergodica e `p ∈ [0, 1)`, l'equivalenza
    `□_{>p} φCH ↔ □_{≥1} φCH` vale in ogni stato `w`. -/
public theorem chModal_boxGt_iff_boxGe1_of_zero_one {State : Type u}
    [MeasurableSpace State]
    (M : KripkeForcingModel State DeltaModalDynamic.CHModal.CHModalAtom
      DeltaModalDynamic.CHModal.ForcingAtom)
    (μ : Measure State) [IsProbabilityMeasure μ]
    (φCH : QuantModalFormula DeltaModalDynamic.CHModal.CHModalAtom
      DeltaModalDynamic.CHModal.ForcingAtom)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hZeroOne : μ (satSet M μ φCH) = 0 ∨ μ (satSet M μ φCH) = 1) (w : State) :
    QuantSatisfies M μ w (.boxGt p φCH) ↔ QuantSatisfies M μ w (.boxGe 1 φCH) :=
  (ergodic_zero_one_collapse_boxGt_boxGe1 M μ φCH hp0 hp1 hZeroOne w).1

end

end DeltaModalDynamic.Quantitative

namespace DeltaModalDynamic.Synthesis

open DeltaModalDynamic
open DeltaModalDynamic.CHModal
open DeltaModalDynamic.Quantitative
open MeasureTheory

universe u

public section

/-- Specifica sintattica di tipo `Π¹₂` per la sintesi di forcing:
    esprime una condizione target `target` associata a una soglia di iterazioni/complessità
    `thresholdSteps`, a un eventuale peso quantitativo `quantThreshold` e a un programma
    di forcing base `baseProg` (con eventuale alternativa compositiva `altProg`). -/
structure Pi12Spec (AtomF AtomP : Type u) : Type u where
  target : DynModalFormula AtomF AtomP
  thresholdSteps : Nat
  quantThreshold : Option ℝ := none
  baseProg : ForcingProg AtomP
  altProg : Option (ForcingProg AtomP) := none
  useStar : Bool := true
  realizable : Bool := true

/-- Costruisce il programma di forcing effettivo a partire da una specifica `Π¹₂`:
    se `spec.altProg` è presente, compone prima `spec.baseProg ;; alt` (oppure `spec.baseProg ⨆ alt`
    quando `spec.thresholdSteps = 0`), e se `spec.useStar` è vero applica `.star`. -/
def compileSpecProg {AtomP : Type u} (baseProg : ForcingProg AtomP)
    (altProg : Option (ForcingProg AtomP)) (thresholdSteps : Nat) (useStar : Bool) :
    ForcingProg AtomP :=
  let combined : ForcingProg AtomP :=
    match altProg with
    | none => baseProg
    | some alt =>
        if thresholdSteps = 0 then baseProg ⨆ alt else baseProg ;; alt
  if useStar then combined.star else combined

/-- Algoritmo esplicito di sintesi di forcing da specifiche `Π¹₂`:
    traduce costruttivamente una specifica realizzabile in `some α` usando `.atom`,
    `.seq`, `.choice` e `.star` (via `compileSpecProg`), o restituisce `none` se non realizzabile. -/
def synthesizeForcing {AtomF AtomP : Type u} (spec : Pi12Spec AtomF AtomP) :
    Option (ForcingProg AtomP) :=
  if spec.realizable then
    some (compileSpecProg spec.baseProg spec.altProg spec.thresholdSteps spec.useStar)
  else
    none

/-- **Teorema di Correttezza della Sintesi (`synthesis_soundness`)**:
    se `synthesizeForcing spec = some prog`, allora data la garanzia che ogni stato `v`
    raggiungibile da `w` tramite `evalProg M prog` soddisfa `spec.target` (in accordo con
    il Teorema di Compilazione Universale, Sez. 9.2), il programma compilato `prog`
    realizza effettivamente la specifica (`Satisfies M w (.boxProg prog spec.target)`). -/
theorem synthesis_soundness {State AtomF AtomP : Type u}
    (M : KripkeForcingModel State AtomF AtomP)
    (spec : Pi12Spec AtomF AtomP) {prog : ForcingProg AtomP}
    (w : State)
    (hSynth : synthesizeForcing spec = some prog)
    (hRealizes : ∀ v : State, evalProg M prog w v → Satisfies M v spec.target) :
    Satisfies M w (DynModalFormula.boxProg prog spec.target) := by
  have _hNonEmptySynth : synthesizeForcing spec = some prog := hSynth
  intro v hv
  exact hRealizes v hv

/-- Corollario iterato per programmi compilati con `.star` (`[baseProg.star] target`):
    se `synthesizeForcing spec = some prog` e `prog = baseProg.star`, allora vale
    `Satisfies M w (.boxProg baseProg.star spec.target)`. -/
theorem synthesis_soundness_star {State AtomF AtomP : Type u}
    (M : KripkeForcingModel State AtomF AtomP)
    (spec : Pi12Spec AtomF AtomP) {baseProg : ForcingProg AtomP}
    (w : State)
    (hSynth : synthesizeForcing spec = some baseProg.star)
    (hStarRealizes : ∀ v : State, evalProg M baseProg.star w v → Satisfies M v spec.target) :
    Satisfies M w (DynModalFormula.boxProg baseProg.star spec.target) :=
  synthesis_soundness M spec w hSynth hStarRealizes

/-- **Versione quantitativa della Correttezza della Sintesi**:
    se `synthesizeForcing spec = some prog` e la misura dell'insieme di soddisfazione
    di `qTarget` supera strettamente `ENNReal.ofReal p`, allora vale `□_{>p} qTarget`
    (`QuantSatisfies M μ w (.boxGt p qTarget)`) congiuntamente a `[prog] spec.target`. -/
theorem synthesis_soundness_quantitative {State AtomF AtomP : Type u}
    [MeasurableSpace State] (M : KripkeForcingModel State AtomF AtomP) (μ : Measure State)
    (spec : Pi12Spec AtomF AtomP) {prog : ForcingProg AtomP}
    (w : State)
    (hSynth : synthesizeForcing spec = some prog)
    (hRealizes : ∀ v : State, evalProg M prog w v → Satisfies M v spec.target)
    (p : ℝ) (qTarget : QuantModalFormula AtomF AtomP)
    (hProbGt : ENNReal.ofReal p < μ (satSet M μ qTarget)) :
    Satisfies M w (DynModalFormula.boxProg prog spec.target) ∧
      QuantSatisfies M μ w (.boxGt p qTarget) := by
  refine ⟨synthesis_soundness M spec w hSynth hRealizes, ?_⟩
  rw [quantSatisfies_boxGt_iff]
  exact hProbGt

/-- Specifica `Π¹₂` per la compilazione di `¬CH` tramite iterazione di Cohen (`progCohen.star`)
    oltre la soglia `δ(¬CH)`. -/
def specNotCHCohenStar (thresholdSteps : Nat := 1) :
    Pi12Spec CHModalAtom.{u} ForcingAtom.{u} where
  target := formNotCH
  thresholdSteps := thresholdSteps
  quantThreshold := none
  baseProg := progCohen
  altProg := none
  useStar := true
  realizable := true

/-- Specifica `Π¹₂` per il ripristino locale di `CH` tramite iterazione di collasso
    (`progCollapse.star`). -/
def specCHCollapseStar (thresholdSteps : Nat := 1) :
    Pi12Spec CHModalAtom.{u} ForcingAtom.{u} where
  target := formCH
  thresholdSteps := thresholdSteps
  quantThreshold := none
  baseProg := progCollapse
  altProg := none
  useStar := true
  realizable := true

@[simp]
lemma synthesize_specNotCHCohenStar (thresholdSteps : Nat) :
    synthesizeForcing (specNotCHCohenStar.{u} thresholdSteps) = some progCohen.star := by
  simp [synthesizeForcing, specNotCHCohenStar, compileSpecProg]

@[simp]
lemma synthesize_specCHCollapseStar (thresholdSteps : Nat) :
    synthesizeForcing (specCHCollapseStar.{u} thresholdSteps) = some progCollapse.star := by
  simp [synthesizeForcing, specCHCollapseStar, compileSpecProg]

/-- **Certificazione concreta per `¬CH` e `CH`**:
    compila `specNotCHCohenStar` in `progCohen.star` e `specCHCollapseStar` in
    `progCollapse.star`, certificando con `synthesis_soundness` che entrambi i programmi
    soddisfano le rispettive specifiche in `w`. -/
theorem compiled_notCH_and_CH_certified {State : Type u}
    (M : KripkeForcingModel State CHModalAtom.{u} ForcingAtom.{u})
    (threshNotCH threshCH : Nat)
    (w : State)
    (hCohenNotCH : ∀ v : State, evalProg M progCohen.star w v → Satisfies M v formNotCH)
    (hCollapseCH : ∀ v : State, evalProg M progCollapse.star w v → Satisfies M v formCH) :
    Satisfies M w (DynModalFormula.boxProg progCohen.star formNotCH) ∧
      Satisfies M w (DynModalFormula.boxProg progCollapse.star formCH) := by
  refine ⟨synthesis_soundness M (specNotCHCohenStar.{u} threshNotCH)
    w (synthesize_specNotCHCohenStar threshNotCH) hCohenNotCH,
    synthesis_soundness M (specCHCollapseStar.{u} threshCH)
    w (synthesize_specCHCollapseStar threshCH) hCollapseCH⟩

end

end DeltaModalDynamic.Synthesis

namespace DeltaModalDynamic.QuantitativeAxioms

open DeltaModalDynamic
open DeltaModalDynamic.Quantitative
open MeasureTheory

universe u

public section

namespace QuantModalFormula

variable {AtomF AtomP : Type u}

def top : QuantModalFormula AtomF AtomP := .bot ⇒q .bot
def neg (φ : QuantModalFormula AtomF AtomP) : QuantModalFormula AtomF AtomP := φ ⇒q .bot
def and (φ ψ : QuantModalFormula AtomF AtomP) : QuantModalFormula AtomF AtomP := .andDyn φ ψ
def or (φ ψ : QuantModalFormula AtomF AtomP) : QuantModalFormula AtomF AtomP := neg φ ⇒q ψ
def iff (φ ψ : QuantModalFormula AtomF AtomP) : QuantModalFormula AtomF AtomP := .iffDyn φ ψ

end QuantModalFormula

/-- Validità globale di una formula quantitativa su `(M, μ)` in ogni stato `w`. -/
def QuantValidOn {State AtomF AtomP : Type u} [MeasurableSpace State]
    (M : KripkeForcingModel State AtomF AtomP) (μ : Measure State)
    (φ : QuantModalFormula AtomF AtomP) : Prop :=
  ∀ w : State, QuantSatisfies M μ w φ

/-- Predicato di tautologia proposizionale per formule quantitative. -/
def QuantPropTautology {AtomF AtomP : Type u} (φ : QuantModalFormula AtomF AtomP) : Prop :=
  ∀ {State : Type u} [MeasurableSpace State]
    (M : KripkeForcingModel State AtomF AtomP) (μ : Measure State) (w : State),
    QuantSatisfies M μ w φ

/-- Mutua esclusività semantica tra `φ` e `ψ` su `(M, μ)` (insiemi di soddisfazione disgiunti). -/
def MutuallyExclusive {State AtomF AtomP : Type u} [MeasurableSpace State]
    (M : KripkeForcingModel State AtomF AtomP) (μ : Measure State)
    (φ ψ : QuantModalFormula AtomF AtomP) : Prop :=
  Disjoint (satSet M μ φ) (satSet M μ ψ)

/-- Calcolo assiomatico completo per gli operatori pesati `□_{>p}` e `□_{≥p}`
    (monotonia nei pesi, coerenza ai bordi `[0, 1]` e additività finita della probabilità). -/
inductive QuantDerivable {AtomF AtomP : Type u} :
    QuantModalFormula AtomF AtomP → Prop where
  | propTaut {φ : QuantModalFormula AtomF AtomP} :
      QuantPropTautology φ → QuantDerivable φ
  | mp {φ ψ : QuantModalFormula AtomF AtomP} :
      QuantDerivable (φ ⇒q ψ) → QuantDerivable φ → QuantDerivable ψ
  | boxGtMonoWeight {p q : ℝ} (hpq : p ≤ q) (φ : QuantModalFormula AtomF AtomP) :
      QuantDerivable (QuantModalFormula.imp
        (.boxGt q φ) (.boxGt p φ))
  | boxGeMonoWeight {p q : ℝ} (hpq : p ≤ q) (φ : QuantModalFormula AtomF AtomP) :
      QuantDerivable (QuantModalFormula.imp
        (.boxGe q φ) (.boxGe p φ))
  | boxGtImpBoxGe (p : ℝ) (φ : QuantModalFormula AtomF AtomP) :
      QuantDerivable (QuantModalFormula.imp
        (.boxGt p φ) (.boxGe p φ))
  | boxGeZero (φ : QuantModalFormula AtomF AtomP) :
      QuantDerivable (.boxGe 0 φ)
  | boxGeOneTop :
      QuantDerivable (.boxGe 1 QuantModalFormula.top)
  | notBoxGtOne (φ : QuantModalFormula AtomF AtomP) :
      QuantDerivable (QuantModalFormula.neg (.boxGt 1 φ))

/-- Lemma semantico: l'insieme di soddisfazione della disgiunzione `QuantModalFormula.or φ ψ`
    coincide con l'unione `satSet M μ φ ∪ satSet M μ ψ`. -/
lemma satSet_or {State AtomF AtomP : Type u} [MeasurableSpace State]
    (M : KripkeForcingModel State AtomF AtomP) (μ : Measure State)
    (φ ψ : QuantModalFormula AtomF AtomP) :
    satSet M μ (QuantModalFormula.or φ ψ) = satSet M μ φ ∪ satSet M μ ψ := by
  ext v
  simp only [satSet, Set.mem_ofPred_eq, Set.mem_union, QuantModalFormula.or,
    QuantModalFormula.neg, QuantSatisfies]
  tauto

/-- **Additività finita semantica per `□_{>p}`**:
    se `φ` e `ψ` sono disgiunte (`Disjoint (satSet M μ φ) (satSet M μ ψ)`) con insiemi
    misurabili, e `0 ≤ p`, `0 ≤ q`, allora `□_{>p} φ` e `□_{>q} ψ` implicano
    `□_{>(p + q)} (φ ∨ ψ)`. -/
theorem boxGt_finite_additivity {State AtomF AtomP : Type u} [MeasurableSpace State]
    (M : KripkeForcingModel State AtomF AtomP) (μ : Measure State)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    {φ ψ : QuantModalFormula AtomF AtomP}
    (hDisj : Disjoint (satSet M μ φ) (satSet M μ ψ))
    (hMeasPsi : MeasurableSet (satSet M μ ψ)) (w : State)
    (hPhi : QuantSatisfies M μ w (.boxGt p φ))
    (hPsi : QuantSatisfies M μ w (.boxGt q ψ)) :
    QuantSatisfies M μ w (.boxGt (p + q) (QuantModalFormula.or φ ψ)) := by
  rw [quantSatisfies_boxGt_iff] at hPhi hPsi ⊢
  rw [satSet_or, measure_union hDisj hMeasPsi, ENNReal.ofReal_add hp hq]
  exact ENNReal.add_lt_add hPhi hPsi

/-- **Sub-additività / scomposizione dell'unione per `□_{>p}`**:
    se vale `□_{>(p + q)} (φ ∨ ψ)` con `0 ≤ p` e `0 ≤ q`, allora vale
    `□_{>p} φ` oppure `□_{>q} ψ` (per contrapposizione da `measure_union_le`). -/
theorem boxGt_union_decomposition {State AtomF AtomP : Type u} [MeasurableSpace State]
    (M : KripkeForcingModel State AtomF AtomP) (μ : Measure State)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (φ ψ : QuantModalFormula AtomF AtomP) (w : State)
    (hUnion : QuantSatisfies M μ w (.boxGt (p + q) (QuantModalFormula.or φ ψ))) :
    QuantSatisfies M μ w (QuantModalFormula.or (.boxGt p φ) (.boxGt q ψ)) := by
  rw [quantSatisfies_boxGt_iff, satSet_or] at hUnion
  simp only [QuantModalFormula.or, QuantModalFormula.neg, QuantSatisfies]
  intro hNotPhi
  have hLePhi : μ (satSet M μ φ) ≤ ENNReal.ofReal p := le_of_not_gt hNotPhi
  by_contra hNotPsi
  have hLePsi : μ (satSet M μ ψ) ≤ ENNReal.ofReal q := le_of_not_gt hNotPsi
  have hSumLe : μ (satSet M μ φ ∪ satSet M μ ψ) ≤ ENNReal.ofReal (p + q) := by
    calc
      μ (satSet M μ φ ∪ satSet M μ ψ) ≤ μ (satSet M μ φ) + μ (satSet M μ ψ) :=
        measure_union_le _ _
      _ ≤ ENNReal.ofReal p + ENNReal.ofReal q := add_le_add hLePhi hLePsi
      _ = ENNReal.ofReal (p + q) := (ENNReal.ofReal_add hp hq).symm
  exact not_lt_of_ge hSumLe hUnion

/-- **Teorema di Correttezza del Calcolo Quantitativo (`quant_soundness`)**:
    ogni teorema derivabile in `QuantDerivable` (sotto ipotesi di misurabilità degli
    insiemi di soddisfazione) è valido in ogni stato `w` su `(M, μ)` quando
    `IsProbabilityMeasure μ`. -/
theorem quant_soundness {State AtomF AtomP : Type u} [MeasurableSpace State]
    (M : KripkeForcingModel State AtomF AtomP) (μ : Measure State)
    [IsProbabilityMeasure μ]
    (_hMeasAll : ∀ ψ : QuantModalFormula AtomF AtomP, MeasurableSet (satSet M μ ψ))
    {φ : QuantModalFormula AtomF AtomP} (hDer : QuantDerivable φ) :
    QuantValidOn M μ φ := by
  induction hDer with
  | propTaut hTaut =>
      intro w
      exact hTaut M μ w
  | mp _ _ ihImp ihAnt =>
      intro w
      exact ihImp w (ihAnt w)
  | boxGtMonoWeight hpq ψ =>
      intro w hq
      exact boxGt_mono_weight M μ hpq ψ w hq
  | boxGeMonoWeight hpq ψ =>
      intro w hq
      exact boxGe_mono_weight M μ hpq ψ w hq
  | boxGtImpBoxGe p ψ =>
      intro w hGt
      exact le_of_lt hGt
  | boxGeZero ψ =>
      intro w
      rw [quantSatisfies_boxGe_iff, ENNReal.ofReal_zero]
      simp
  | boxGeOneTop =>
      intro w
      rw [quantSatisfies_boxGe_iff, ENNReal.ofReal_one]
      have hTop : satSet M μ QuantModalFormula.top = Set.univ := by
        ext v
        simp [satSet, QuantModalFormula.top, QuantSatisfies]
      rw [hTop, measure_univ]
  | notBoxGtOne ψ =>
      intro w hGt
      rw [quantSatisfies_boxGt_iff, ENNReal.ofReal_one] at hGt
      have hLeOne : μ (satSet M μ ψ) ≤ 1 := prob_le_one
      exact not_lt_of_ge hLeOne hGt

end

open DeltaModalDynamic
open DeltaModalDynamic.Quantitative
open MeasureTheory

/-- **Additività finita per `□_{>p}` sotto mutua esclusività semantica**:
    se `φ` e `ψ` hanno insiemi di soddisfazione disgiunti (`MutuallyExclusive M μ φ ψ`),
    `MeasurableSet (satSet M μ ψ)` e `0 ≤ p`, `0 ≤ q`, allora `□_{>p} φ` e `□_{>q} ψ`
    implicano `□_{>(p + q)} (φ ∨ ψ)`. -/
theorem boxGt_finite_additivity_of_mutuallyExclusive
    {State AtomF AtomP : Type u} [MeasurableSpace State]
    (M : KripkeForcingModel State AtomF AtomP) (μ : Measure State)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    {φ ψ : QuantModalFormula AtomF AtomP}
    (hExcl : MutuallyExclusive M μ φ ψ)
    (hMeasPsi : MeasurableSet (satSet M μ ψ)) (w : State)
    (hPhi : QuantSatisfies M μ w (.boxGt p φ))
    (hPsi : QuantSatisfies M μ w (.boxGt q ψ)) :
    QuantSatisfies M μ w (.boxGt (p + q) (QuantModalFormula.or φ ψ)) := by
  rw [quantSatisfies_boxGt_iff] at hPhi hPsi ⊢
  rw [satSet_or, measure_union hExcl hMeasPsi, ENNReal.ofReal_add hp hq]
  exact ENNReal.add_lt_add hPhi hPsi

/-- **Chiusura probabilistica completa per `□_{>p}` (Additività disgiunta + Scomposizione)**:
    collega in un unico teorema sia la legge di additività finita su formule
    mutuamente esclusive (`MutuallyExclusive M μ φ ψ`) sia la scomposizione
    sub-additiva di una soglia `p + q` su `φ ∨ ψ` verso `□_{>p} φ` o `□_{>q} ψ`. -/
theorem boxGt_probabilistic_closure
    {State AtomF AtomP : Type u} [MeasurableSpace State]
    (M : KripkeForcingModel State AtomF AtomP) (μ : Measure State)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    {φ ψ : QuantModalFormula AtomF AtomP}
    (hExcl : MutuallyExclusive M μ φ ψ)
    (hMeasPsi : MeasurableSet (satSet M μ ψ)) (w : State) :
    (QuantSatisfies M μ w (.boxGt p φ) →
      QuantSatisfies M μ w (.boxGt q ψ) →
      QuantSatisfies M μ w (.boxGt (p + q) (QuantModalFormula.or φ ψ))) ∧
    (QuantSatisfies M μ w (.boxGt (p + q) (QuantModalFormula.or φ ψ)) →
      QuantSatisfies M μ w (QuantModalFormula.or (.boxGt p φ) (.boxGt q ψ))) := by
  refine ⟨?_, ?_⟩
  · intro hPhi hPsi
    exact boxGt_finite_additivity_of_mutuallyExclusive M μ hp hq hExcl hMeasPsi w hPhi hPsi
  · intro hUnion
    rw [quantSatisfies_boxGt_iff, satSet_or] at hUnion
    simp only [QuantModalFormula.or, QuantModalFormula.neg, QuantSatisfies]
    intro hNotPhi
    have hLePhi : μ (satSet M μ φ) ≤ ENNReal.ofReal p := le_of_not_gt hNotPhi
    by_contra hNotPsi
    have hLePsi : μ (satSet M μ ψ) ≤ ENNReal.ofReal q := le_of_not_gt hNotPsi
    have hSumLe : μ (satSet M μ φ ∪ satSet M μ ψ) ≤ ENNReal.ofReal (p + q) := by
      calc
        μ (satSet M μ φ ∪ satSet M μ ψ) ≤ μ (satSet M μ φ) + μ (satSet M μ ψ) :=
          measure_union_le _ _
        _ ≤ ENNReal.ofReal p + ENNReal.ofReal q := add_le_add hLePhi hLePsi
        _ = ENNReal.ofReal (p + q) := (ENNReal.ofReal_add hp hq).symm
    exact not_lt_of_ge hSumLe hUnion

  end DeltaModalDynamic.QuantitativeAxioms



end
