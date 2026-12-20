/-
Copyright (c) 2026 Luca Di Mauro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Di Mauro
-/
module

import Mathlib.Logic.Relation
import Mathlib.Tactic
public import Mathlib.MeasureTheory.Measure.MeasureSpace
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Data.Real.Basic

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
  | andIntro (φ ψ : DynModalFormula AtomF AtomP) :
      PropTautology (φ ⇒ (ψ ⇒ DynModalFormula.andDyn φ ψ))
  | andLeft (φ ψ : DynModalFormula AtomF AtomP) :
      PropTautology (DynModalFormula.andDyn φ ψ ⇒ φ)
  | andRight (φ ψ : DynModalFormula AtomF AtomP) :
      PropTautology (DynModalFormula.andDyn φ ψ ⇒ ψ)
  | iffIntro (φ ψ : DynModalFormula AtomF AtomP) :
      PropTautology ((φ ⇒ ψ) ⇒ ((ψ ⇒ φ) ⇒ DynModalFormula.iffDyn φ ψ))
  | iffLeft (φ ψ : DynModalFormula AtomF AtomP) :
      PropTautology (DynModalFormula.iffDyn φ ψ ⇒ (φ ⇒ ψ))
  | iffRight (φ ψ : DynModalFormula AtomF AtomP) :
      PropTautology (DynModalFormula.iffDyn φ ψ ⇒ (ψ ⇒ φ))
  | orIntroLeft (φ ψ : DynModalFormula AtomF AtomP) :
      PropTautology (φ ⇒ DynModalFormula.or φ ψ)
  | orIntroRight (φ ψ : DynModalFormula AtomF AtomP) :
      PropTautology (ψ ⇒ DynModalFormula.or φ ψ)
  | orElim (φ ψ χ : DynModalFormula AtomF AtomP) :
      PropTautology ((φ ⇒ χ) ⇒ ((ψ ⇒ χ) ⇒ (DynModalFormula.or φ ψ ⇒ χ)))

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
  | andIntro φ ψ =>
    intro w hφ hψ
    exact ⟨hφ, hψ⟩
  | andLeft φ ψ =>
    intro w h
    exact h.1
  | andRight φ ψ =>
    intro w h
    exact h.2
  | iffIntro φ ψ =>
    intro w hφψ hψφ
    exact ⟨hφψ, hψφ⟩
  | iffLeft φ ψ =>
    intro w h hφ
    exact h.mp hφ
  | iffRight φ ψ =>
    intro w h hψ
    exact h.mpr hψ
  | orIntroLeft φ ψ =>
    intro w hφ hneg
    exact False.elim (hneg hφ)
  | orIntroRight φ ψ =>
    intro w hψ _
    exact hψ
  | orElim φ ψ χ =>
    intro w hφχ hψχ h
    by_cases hφ : Satisfies M w φ
    · exact hφχ hφ
    · exact hψχ (h hφ)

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
-- BEGIN SEC13

section FiniteCanonicalCompleteness

variable {AtomF AtomP : Type u}

local notation "F" => DynModalFormula AtomF AtomP

/-- Derivation of the identity tautology `φ ⇒ φ`. -/
public theorem derivable_imp_self (φ : F) : Derivable (φ ⇒ φ) := by
  have h1 : Derivable ((φ ⇒ ((φ ⇒ φ) ⇒ φ)) ⇒ ((φ ⇒ (φ ⇒ φ)) ⇒ (φ ⇒ φ))) :=
    Derivable.propTaut (PropTautology.ax2 φ (φ ⇒ φ) φ)
  have h2 : Derivable (φ ⇒ ((φ ⇒ φ) ⇒ φ)) :=
    Derivable.propTaut (PropTautology.ax1 φ (φ ⇒ φ))
  have h3 : Derivable ((φ ⇒ (φ ⇒ φ)) ⇒ (φ ⇒ φ)) := Derivable.mp h1 h2
  have h4 : Derivable (φ ⇒ (φ ⇒ φ)) := Derivable.propTaut (PropTautology.ax1 φ φ)
  exact Derivable.mp h3 h4

/-- Ex falso quodlibet in the Hilbert calculus. -/
public theorem derivable_bot_imp (φ : F) : Derivable (.bot ⇒ φ) := by
  let X := DynModalFormula.neg (DynModalFormula.neg φ)
  have hXφ : Derivable (X ⇒ φ) := Derivable.propTaut (PropTautology.dne φ)
  have hbotX : Derivable (.bot ⇒ X) := Derivable.propTaut (PropTautology.ax1 .bot (DynModalFormula.neg φ))
  have hbotImp : Derivable (.bot ⇒ (X ⇒ φ)) :=
    Derivable.mp (Derivable.propTaut (PropTautology.ax1 (X ⇒ φ) .bot)) hXφ
  have hA : Derivable ((.bot ⇒ (X ⇒ φ)) ⇒ ((.bot ⇒ X) ⇒ (.bot ⇒ φ))) :=
    Derivable.propTaut (PropTautology.ax2 .bot X φ)
  exact Derivable.mp (Derivable.mp hA hbotImp) hbotX

/-- If `Γ` derives `φ ⇒ ψ` and `Γ` derives `φ`, then `Γ` derives `ψ`. -/
public theorem Derives.mp' {Γ : Set F} {φ ψ : F}
    (hImp : Derives Γ (φ ⇒ ψ)) (hφ : Derives Γ φ) : Derives Γ ψ :=
  Derives.mp hImp hφ

/-- Monotonicity/weakening for `Derives`. -/
public theorem Derives.mono {Γ Δ : Set F} (h : Γ ⊆ Δ) {φ : F}
    (d : Derives Γ φ) : Derives Δ φ := by
  induction d with
  | hyp hφ => exact Derives.hyp (h hφ)
  | axm hd => exact Derives.axm hd
  | mp _ _ ihImp ihPhi => exact Derives.mp ihImp ihPhi

/-- The deduction theorem for `Derives`: `insert ψ Γ ⊢ φ` iff `Γ ⊢ ψ ⇒ φ`
(one direction used as an equality below). -/
public theorem derives_imp_of_derives_insert {Γ : Set F} {ψ : F} :
    ∀ {φ : F}, Derives (insert ψ Γ) φ → Derives Γ (ψ ⇒ φ) := by
  intro φ h
  refine Derives.rec (Γ := insert ψ Γ) (motive := fun φ _ => Derives Γ (ψ ⇒ φ)) ?_ ?_ ?_ h
  · intro φ hφ
    rcases hφ with hEq | hmem
    · rw [hEq]
      exact Derives.axm (derivable_imp_self ψ)
    · exact Derives.mp (Derives.axm (Derivable.propTaut (PropTautology.ax1 φ ψ)))
        (Derives.hyp hmem)
  · intro φ hd
    exact Derives.mp (Derives.axm (Derivable.propTaut (PropTautology.ax1 φ ψ)))
      (Derives.axm hd)
  · intro φ₁ φ₂ hImp hPhi ihImp ihPhi
    exact Derives.mp
      (Derives.mp (Derives.axm (Derivable.propTaut (PropTautology.ax2 ψ φ₁ φ₂))) ihImp)
      ihPhi

public theorem derives_of_derives_insert {Γ : Set F} {ψ φ : F}
    (h : Derives Γ (ψ ⇒ φ)) : Derives (insert ψ Γ) φ :=
  Derives.mp (Derives.mono (by intro x hx; exact Or.inr hx) h)
    (Derives.hyp (by simp))

public theorem derivable_of_derives_empty {φ : F}
    (h : Derives (∅ : Set F) φ) : Derivable φ := by
  induction h with
  | hyp hφ => exact absurd hφ (by simp)
  | axm hd => exact hd
  | mp _ _ ihImp ihPhi => exact Derivable.mp ihImp ihPhi

public theorem derives_and_intro {Γ : Set F} {φ ψ : F}
    (hφ : Derives Γ φ) (hψ : Derives Γ ψ) :
    Derives Γ (DynModalFormula.andDyn φ ψ) := by
  have h : Derives Γ (φ ⇒ (ψ ⇒ DynModalFormula.andDyn φ ψ)) :=
    Derives.axm (Derivable.propTaut (PropTautology.andIntro φ ψ))
  exact Derives.mp (Derives.mp h hφ) hψ

public theorem derives_and_left {Γ : Set F} {φ ψ : F}
    (h : Derives Γ (DynModalFormula.andDyn φ ψ)) : Derives Γ φ :=
  Derives.mp (Derives.axm (Derivable.propTaut (PropTautology.andLeft φ ψ))) h

public theorem derives_and_right {Γ : Set F} {φ ψ : F}
    (h : Derives Γ (DynModalFormula.andDyn φ ψ)) : Derives Γ ψ :=
  Derives.mp (Derives.axm (Derivable.propTaut (PropTautology.andRight φ ψ))) h

public theorem derives_iff_mp {Γ : Set F} {φ ψ : F}
    (h : Derives Γ (DynModalFormula.iffDyn φ ψ)) : Derives Γ (φ ⇒ ψ) :=
  Derives.mp (Derives.axm (Derivable.propTaut (PropTautology.iffLeft φ ψ))) h

public theorem derives_iff_mpr {Γ : Set F} {φ ψ : F}
    (h : Derives Γ (DynModalFormula.iffDyn φ ψ)) : Derives Γ (ψ ⇒ φ) :=
  Derives.mp (Derives.axm (Derivable.propTaut (PropTautology.iffRight φ ψ))) h

public theorem derives_iff_intro {Γ : Set F} {φ ψ : F}
    (h₁ : Derives Γ (φ ⇒ ψ)) (h₂ : Derives Γ (ψ ⇒ φ)) :
    Derives Γ (DynModalFormula.iffDyn φ ψ) :=
  Derives.mp (Derives.mp (Derives.axm (Derivable.propTaut (PropTautology.iffIntro φ ψ))) h₁) h₂

/-- Ex falso within `Derives`. -/
public theorem derives_bot_elim {Γ : Set F} {φ : F} (hbot : Derives Γ .bot) : Derives Γ φ :=
  Derives.mp (Derives.axm (derivable_bot_imp φ)) hbot

/-- Box distribution over `Derives`: if every `ψ ∈ S` has `Γ ⊢ [α]ψ`, then
`S ⊢ χ` implies `Γ ⊢ [α]χ`. -/
public theorem Derives.box {Γ S : Set F} {α : ForcingProg AtomP} {χ : F}
    (hS : ∀ ψ : F, ψ ∈ S → Derives Γ (DynModalFormula.boxProg α ψ))
    (h : Derives S χ) : Derives Γ (DynModalFormula.boxProg α χ) := by
  induction h with
  | hyp hψ => exact hS _ hψ
  | axm hd => exact Derives.axm (Derivable.necBox α hd)
  | mp hImp hPhi ihImp ihPhi =>
      rename_i φ₁ φ₂
      exact Derives.mp
        (Derives.mp (Derives.axm (Derivable.boxK α φ₁ φ₂)) ihImp) ihPhi

/-- `derivable_bot_imp` at the level of `Derivable`: double negation introduction. -/
public theorem derivable_double_neg_intro (φ : F) :
    Derivable (φ ⇒ DynModalFormula.neg (DynModalFormula.neg φ)) := by
  have hmemNeg : DynModalFormula.neg φ ∈ insert (DynModalFormula.neg φ) (insert φ (∅ : Set F)) := by simp
  have hmemφ : φ ∈ insert (DynModalFormula.neg φ) (insert φ (∅ : Set F)) := by simp
  have hBot : Derives (insert (DynModalFormula.neg φ) (insert φ (∅ : Set F))) .bot :=
    Derives.mp (Derives.hyp hmemNeg) (Derives.hyp hmemφ)
  have h1 : Derives (insert φ (∅ : Set F)) (DynModalFormula.neg (DynModalFormula.neg φ)) :=
    derives_imp_of_derives_insert hBot
  have h2 : Derives (∅ : Set F) (φ ⇒ DynModalFormula.neg (DynModalFormula.neg φ)) :=
    derives_imp_of_derives_insert h1
  exact derivable_of_derives_empty h2

/-- `negComp φ` is the negation-complement of `φ`: the antecedent if `φ` is a
negation `ψ ⇒ ⊥`, and `φ ⇒ ⊥` otherwise. -/
public abbrev negComp : F → F
  | .imp ψ .bot => ψ
  | φ => φ ⇒ .bot

@[simp] theorem negComp_imp_bot (ψ : F) :
    negComp (ψ ⇒ .bot) = ψ := rfl

public theorem negComp_of_not_neg {φ : F}
    (h : ¬ ∃ ψ : F, φ = (ψ ⇒ .bot)) : negComp φ = (φ ⇒ .bot) := by
  cases φ with
  | imp ψ χ =>
      cases χ with
      | bot => exact absurd ⟨ψ, rfl⟩ h
      | atom a => rfl
      | imp a b => rfl
      | andDyn a b => rfl
      | iffDyn a b => rfl
      | boxProg a b => rfl
      | boxAs a => rfl
  | atom a => rfl
  | bot => rfl
  | andDyn a b => rfl
  | iffDyn a b => rfl
  | boxProg a b => rfl
  | boxAs a => rfl

/-- `¬(negComp φ)` classically implies `φ`. -/
public theorem derivable_neg_negComp_imp (φ : F) :
    Derivable ((negComp φ ⇒ .bot) ⇒ φ) := by
  by_cases hex : ∃ ψ : F, φ = (ψ ⇒ .bot)
  · rcases hex with ⟨ψ, rfl⟩
    simpa [negComp] using derivable_imp_self (ψ ⇒ .bot)
  · rw [negComp_of_not_neg hex]
    exact Derivable.propTaut (PropTautology.dne φ)

/-- If `Derives (insert (negComp φ) S) ⊥`, then `Derives S φ`. -/
public theorem derives_of_negComp_insert_bot {S : Set F} {φ : F}
    (h : Derives (insert (negComp φ) S) .bot) : Derives S φ := by
  have h1 : Derives S (negComp φ ⇒ .bot) := derives_imp_of_derives_insert h
  exact Derives.mp (Derives.axm (derivable_neg_negComp_imp φ)) h1

/-- A consistent set cannot contain both `φ` and `negComp φ`. -/
public theorem derives_bot_of_mem_negComp_mem {Γ : Set F} {φ : F}
    (hφ : φ ∈ Γ) (hneg : negComp φ ∈ Γ) : Derives Γ .bot := by
  by_cases hex : ∃ ψ : F, φ = (ψ ⇒ .bot)
  · rcases hex with ⟨ψ, rfl⟩
    have hψ : ψ ∈ Γ := by simpa [negComp] using hneg
    exact Derives.mp (Derives.hyp hφ) (Derives.hyp hψ)
  · have hnc : negComp φ = (φ ⇒ .bot) := negComp_of_not_neg hex
    have himp : (φ ⇒ .bot) ∈ Γ := by simpa [hnc] using hneg
    exact Derives.mp (Derives.hyp himp) (Derives.hyp hφ)

public theorem not_mem_of_negComp_mem_consistent {Γ : Set F} {φ : F}
    (hcons : SyntacticallyConsistent Γ) (hneg : negComp φ ∈ Γ) : φ ∉ Γ :=
  fun hφ => hcons (derives_bot_of_mem_negComp_mem hφ hneg)


/-- A finite syntactic closure set: finite carrier closed under subformulas for
implications, conjunctions, biconditionals, boxes (`□_as` included), under
single negation, and under the program-unfolding formulas needed for the PDL
axioms. -/
public structure FiniteClosureSet (AtomF AtomP : Type u) where
  carrier : Finset (DynModalFormula AtomF AtomP)
  closed_imp : ∀ {φ ψ : DynModalFormula AtomF AtomP},
    (φ ⇒ ψ) ∈ carrier → φ ∈ carrier ∧ ψ ∈ carrier
  closed_andDyn : ∀ {φ ψ : DynModalFormula AtomF AtomP},
    DynModalFormula.andDyn φ ψ ∈ carrier → φ ∈ carrier ∧ ψ ∈ carrier
  closed_iffDyn : ∀ {φ ψ : DynModalFormula AtomF AtomP},
    DynModalFormula.iffDyn φ ψ ∈ carrier → φ ∈ carrier ∧ ψ ∈ carrier
  closed_boxProg : ∀ {α : ForcingProg AtomP} {φ : DynModalFormula AtomF AtomP},
    DynModalFormula.boxProg α φ ∈ carrier → φ ∈ carrier
  closed_boxAs : ∀ {φ : DynModalFormula AtomF AtomP},
    DynModalFormula.boxAs φ ∈ carrier → φ ∈ carrier
  /-- Single-negation closure: a formula is either already a negation or its
  negation belongs to the closure. -/
  closed_neg : ∀ {φ : DynModalFormula AtomF AtomP},
    φ ∈ carrier → (∃ ψ : DynModalFormula AtomF AtomP, φ = (ψ ⇒ .bot)) ∨
      (φ ⇒ .bot) ∈ carrier
  closed_seq : ∀ {α β : ForcingProg AtomP} {φ : DynModalFormula AtomF AtomP},
    DynModalFormula.boxProg (α ;; β) φ ∈ carrier →
    DynModalFormula.boxProg α (DynModalFormula.boxProg β φ) ∈ carrier
  closed_choice : ∀ {α β : ForcingProg AtomP} {φ : DynModalFormula AtomF AtomP},
    DynModalFormula.boxProg (α ⨆ β) φ ∈ carrier →
    DynModalFormula.andDyn (DynModalFormula.boxProg α φ) (DynModalFormula.boxProg β φ) ∈
      carrier
  closed_star : ∀ {α : ForcingProg AtomP} {φ : DynModalFormula AtomF AtomP},
    DynModalFormula.boxProg α.star φ ∈ carrier →
    DynModalFormula.andDyn φ
      (DynModalFormula.boxProg α (DynModalFormula.boxProg α.star φ)) ∈ carrier

/-- Forget finiteness: every `FiniteClosureSet` is a `ClosureSet`. -/
public def FiniteClosureSet.toClosureSet (C : FiniteClosureSet AtomF AtomP) :
    ClosureSet AtomF AtomP where
  carrier := {φ | φ ∈ C.carrier}
  closed_imp := fun h => C.closed_imp h
  closed_boxProg := fun h => C.closed_boxProg h
  closed_boxAs := fun h => C.closed_boxAs h

public theorem FiniteClosureSet.mem_toClosureSet {C : FiniteClosureSet AtomF AtomP}
    {φ : F} : φ ∈ C.toClosureSet.carrier ↔ φ ∈ C.carrier := Iff.rfl

/-- The negation-complement `negComp φ` stays in any finite closure. -/
public theorem FiniteClosureSet.negComp_mem {C : FiniteClosureSet AtomF AtomP} {φ : F}
    (h : φ ∈ C.carrier) : negComp φ ∈ C.carrier := by
  by_cases hex : ∃ ψ : F, φ = (ψ ⇒ .bot)
  · rcases hex with ⟨ψ, rfl⟩
    have h' : negComp (ψ ⇒ .bot) = ψ := rfl
    rw [h']
    exact (C.closed_imp (by simpa using h)).1
  · have hnc : negComp φ = (φ ⇒ .bot) := negComp_of_not_neg hex
    rw [hnc]
    rcases C.closed_neg h with hneg | hneg
    · exact absurd hneg hex
    · exact hneg
/-- A maximal consistent set over a finite closure does not contain `⊥`. -/
public theorem MaximalConsistentIn.bot_not_mem {C : FiniteClosureSet AtomF AtomP}
    {Γ : Set F} (hΓ : MaximalConsistentIn C.toClosureSet Γ) : (.bot : F) ∉ Γ := by
  intro hbot
  exact hΓ.consistent (Derives.hyp hbot)

/-- Deductive closure of a maximal consistent set inside its finite closure. -/
public theorem MaximalConsistentIn.mem_of_derives {C : FiniteClosureSet AtomF AtomP}
    {Γ : Set F} (hΓ : MaximalConsistentIn C.toClosureSet Γ) {φ : F}
    (hφC : φ ∈ C.carrier) (h : Derives Γ φ) : φ ∈ Γ := by
  by_contra hφ
  have hins : insert φ Γ ⊆ C.toClosureSet.carrier := by
    intro x hx
    rcases hx with rfl | hxΓ
    · exact hφC
    · exact hΓ.subset_closure hxΓ
  have hnot : ¬ SyntacticallyConsistent (insert φ Γ) := by
    intro hcons
    have hsub : Γ ⊆ insert φ Γ := by intro x hx; exact Or.inr hx
    have hcontra : insert φ Γ ⊆ Γ := hΓ.maximal (insert φ Γ) hins hcons hsub
    exact hφ (hcontra (Or.inl rfl))
  have hBot : Derives (insert φ Γ) .bot := by
    by_contra hb
    exact hnot hb
  have hImp : Derives Γ (φ ⇒ .bot) := derives_imp_of_derives_insert hBot
  exact hΓ.consistent (Derives.mp hImp h)

/-- For a formula which is not itself a negation, either it or its negation is in
the maximal consistent set. -/
public theorem MaximalConsistentIn.mem_or_negComp_of_not_neg {C : FiniteClosureSet AtomF AtomP}
    {Γ : Set F} (hΓ : MaximalConsistentIn C.toClosureSet Γ) {φ : F}
    (hφC : φ ∈ C.carrier) (hnot : ¬ ∃ ψ : F, φ = (ψ ⇒ .bot)) :
    φ ∈ Γ ∨ negComp φ ∈ Γ := by
  by_cases hφ : φ ∈ Γ
  · exact Or.inl hφ
  · right
    have hnegC : (φ ⇒ .bot) ∈ C.carrier := by
      rcases C.closed_neg hφC with h | h
      · exact absurd h hnot
      · exact h
    have hDer : Derives Γ (φ ⇒ .bot) := by
      have hins : insert φ Γ ⊆ C.toClosureSet.carrier := by
        intro x hx
        rcases hx with rfl | hxΓ
        · exact hφC
        · exact hΓ.subset_closure hxΓ
      have hnotcons : ¬ SyntacticallyConsistent (insert φ Γ) := by
        intro hcons
        have hsub : Γ ⊆ insert φ Γ := by intro x hx; exact Or.inr hx
        have hcontra : insert φ Γ ⊆ Γ := hΓ.maximal (insert φ Γ) hins hcons hsub
        exact hφ (hcontra (Or.inl rfl))
      have hBot : Derives (insert φ Γ) .bot := by
        by_contra hb
        exact hnotcons hb
      exact derives_imp_of_derives_insert hBot
    have hmem : (φ ⇒ .bot) ∈ Γ := hΓ.mem_of_derives hnegC hDer
    simpa [negComp_of_not_neg hnot] using hmem

/-- Single-negation completeness at a maximal consistent set over a finite closure. -/
public theorem MaximalConsistentIn.mem_or_negComp_mem {C : FiniteClosureSet AtomF AtomP}
    {Γ : Set F} (hΓ : MaximalConsistentIn C.toClosureSet Γ) :
    ∀ φ : F, φ ∈ C.carrier → φ ∈ Γ ∨ negComp φ ∈ Γ := by
  intro φ hφC
  induction φ with
  | atom a =>
      exact hΓ.mem_or_negComp_of_not_neg hφC (by intro ⟨ψ, h⟩; cases h)
  | bot =>
      exact hΓ.mem_or_negComp_of_not_neg hφC (by intro ⟨ψ, h⟩; cases h)
  | imp ψ χ ihψ ihχ =>
      by_cases hχ : χ = DynModalFormula.bot
      · subst hχ
        by_cases hφ : (ψ ⇒ DynModalFormula.bot) ∈ Γ
        · exact Or.inl hφ
        · right
          have hψC : ψ ∈ C.carrier := (C.closed_imp hφC).1
          rcases ihψ hψC with hψ | hnegψ
          · simpa [negComp] using hψ
          · exfalso
            by_cases hex : ∃ θ : F, ψ = (θ ⇒ .bot)
            · rcases hex with ⟨θ, rfl⟩
              have hθ : θ ∈ Γ := by simpa [negComp] using hnegψ
              have hDer : Derives Γ ((θ ⇒ .bot) ⇒ .bot) := by
                exact Derives.mp (Derives.axm (derivable_double_neg_intro θ)) (Derives.hyp hθ)
              exact hφ (hΓ.mem_of_derives hφC hDer)
            · have hnc := negComp_of_not_neg hex
              exact hφ (by simpa [hnc] using hnegψ)
      · apply hΓ.mem_or_negComp_of_not_neg hφC
        intro ⟨θ, hEq⟩
        injection hEq with _ hbot
        exact hχ hbot
  | andDyn ψ χ ihψ ihχ =>
      apply hΓ.mem_or_negComp_of_not_neg hφC
      intro ⟨θ, hEq⟩; cases hEq
  | iffDyn ψ χ ihψ ihχ =>
      apply hΓ.mem_or_negComp_of_not_neg hφC
      intro ⟨θ, hEq⟩; cases hEq
  | boxProg α ψ ih =>
      apply hΓ.mem_or_negComp_of_not_neg hφC
      intro ⟨θ, hEq⟩; cases hEq
  | boxAs ψ ih =>
      apply hΓ.mem_or_negComp_of_not_neg hφC
      intro ⟨θ, hEq⟩; cases hEq

/-- If `φ ∈ Γ → ψ ∈ Γ` at a maximal consistent set and `φ` belongs to the
closure, then `Γ ⊢ φ ⇒ ψ`. -/
public theorem MaximalConsistentIn.derives_imp_of_imp_mem {C : FiniteClosureSet AtomF AtomP}
    {Γ : Set F} (hΓ : MaximalConsistentIn C.toClosureSet Γ) {φ ψ : F}
    (hφC : φ ∈ C.carrier) (h : φ ∈ Γ → ψ ∈ Γ) : Derives Γ (φ ⇒ ψ) := by
  apply derives_imp_of_derives_insert
  by_cases hφ : φ ∈ Γ
  · have hψ : ψ ∈ Γ := h hφ
    have hInsEq : insert φ Γ = Γ := by
      ext x; constructor
      · intro hx; rcases hx with rfl | hxΓ
        · exact hφ
        · exact hxΓ
      · intro hx; exact Or.inr hx
    rw [hInsEq]
    exact Derives.hyp hψ
  · have hdual : negComp φ ∈ Γ := (hΓ.mem_or_negComp_mem φ hφC).resolve_left hφ
    have hBot : Derives (insert φ Γ) .bot :=
      derives_bot_of_mem_negComp_mem (φ := φ) (Γ := insert φ Γ) (Or.inl rfl) (Or.inr hdual)
    exact derives_bot_elim hBot

/-- Implication membership at a maximal consistent set. -/
public theorem MaximalConsistentIn.imp_mem_iff {C : FiniteClosureSet AtomF AtomP}
    {Γ : Set F} (hΓ : MaximalConsistentIn C.toClosureSet Γ) {φ ψ : F}
    (hC : (φ ⇒ ψ) ∈ C.carrier) :
    (φ ⇒ ψ) ∈ Γ ↔ (φ ∈ Γ → ψ ∈ Γ) := by
  have hsub := C.closed_imp hC
  constructor
  · intro himp hφ
    exact hΓ.mem_of_derives hsub.2 (Derives.mp (Derives.hyp himp) (Derives.hyp hφ))
  · intro h
    exact hΓ.mem_of_derives hC (hΓ.derives_imp_of_imp_mem hsub.1 h)

/-- Conjunction membership at a maximal consistent set. -/
public theorem MaximalConsistentIn.andDyn_mem_iff {C : FiniteClosureSet AtomF AtomP}
    {Γ : Set F} (hΓ : MaximalConsistentIn C.toClosureSet Γ) {φ ψ : F}
    (hC : DynModalFormula.andDyn φ ψ ∈ C.carrier) :
    DynModalFormula.andDyn φ ψ ∈ Γ ↔ φ ∈ Γ ∧ ψ ∈ Γ := by
  have hsub := C.closed_andDyn hC
  constructor
  · intro h
    refine ⟨hΓ.mem_of_derives hsub.1 ?_, hΓ.mem_of_derives hsub.2 ?_⟩
    · exact Derives.mp (Derives.axm (Derivable.propTaut (PropTautology.andLeft φ ψ)))
        (Derives.hyp h)
    · exact Derives.mp (Derives.axm (Derivable.propTaut (PropTautology.andRight φ ψ)))
        (Derives.hyp h)
  · rintro ⟨hφ, hψ⟩
    exact hΓ.mem_of_derives hC (derives_and_intro (Derives.hyp hφ) (Derives.hyp hψ))

/-- Biconditional membership at a maximal consistent set. -/
public theorem MaximalConsistentIn.iffDyn_mem_iff {C : FiniteClosureSet AtomF AtomP}
    {Γ : Set F} (hΓ : MaximalConsistentIn C.toClosureSet Γ) {φ ψ : F}
    (hC : DynModalFormula.iffDyn φ ψ ∈ C.carrier) :
    DynModalFormula.iffDyn φ ψ ∈ Γ ↔ (φ ∈ Γ ↔ ψ ∈ Γ) := by
  have hsub := C.closed_iffDyn hC
  constructor
  · intro h
    constructor
    · intro hφ
      have hImp : Derives Γ (φ ⇒ ψ) :=
        Derives.mp (Derives.axm (Derivable.propTaut (PropTautology.iffLeft φ ψ))) (Derives.hyp h)
      exact hΓ.mem_of_derives hsub.2 (Derives.mp hImp (Derives.hyp hφ))
    · intro hψ
      have hImp : Derives Γ (ψ ⇒ φ) :=
        Derives.mp (Derives.axm (Derivable.propTaut (PropTautology.iffRight φ ψ))) (Derives.hyp h)
      exact hΓ.mem_of_derives hsub.1 (Derives.mp hImp (Derives.hyp hψ))
  · intro hiff
    apply hΓ.mem_of_derives hC
    exact derives_iff_intro
      (hΓ.derives_imp_of_imp_mem hsub.1 (fun hφ => hiff.mp hφ))
      (hΓ.derives_imp_of_imp_mem hsub.2 (fun hψ => hiff.mpr hψ))

/-- The converse classical implication: `¬ψ` implies the negation-complement of `ψ`. -/
public theorem derivable_neg_imp_negComp (ψ : F) :
    Derivable ((ψ ⇒ .bot) ⇒ negComp ψ) := by
  by_cases hex : ∃ θ : F, ψ = (θ ⇒ .bot)
  · rcases hex with ⟨θ, rfl⟩
    simpa [negComp] using Derivable.propTaut (PropTautology.dne θ)
  · rw [negComp_of_not_neg hex]
    exact derivable_imp_self (ψ ⇒ .bot)

open Classical

/-- One Lindenbaum step: add `ψ` if consistent, otherwise add `negComp ψ`. -/
noncomputable def lindenbaumStep (ψ : F) (S : Set F) : Set F :=
  if _h : SyntacticallyConsistent (insert ψ S) then insert ψ S else insert (negComp ψ) S

/-- Iterate Lindenbaum steps along a finite list of formulas. -/
noncomputable def lindenbaumIterate : List F → Set F → Set F
  | [], S => S
  | ψ :: L, S => lindenbaumIterate L (lindenbaumStep ψ S)

public theorem lindenbaumStep_subset {C : FiniteClosureSet AtomF AtomP}
    {ψ : F} {S : Set F} (hS : S ⊆ C.carrier) (hψC : ψ ∈ C.carrier) :
    lindenbaumStep ψ S ⊆ C.carrier := by
  unfold lindenbaumStep
  split_ifs with h
  · intro x hx
    rcases hx with rfl | hxS
    · exact hψC
    · exact hS hxS
  · intro x hx
    rcases hx with rfl | hxS
    · exact C.negComp_mem hψC
    · exact hS hxS

public theorem lindenbaumStep_contains {ψ : F} {S : Set F} :
    S ⊆ lindenbaumStep ψ S := by
  unfold lindenbaumStep
  split_ifs <;> intro x hx <;> exact Or.inr hx

public theorem lindenbaumStep_consistent {ψ : F} {S : Set F}
    (hS : SyntacticallyConsistent S) : SyntacticallyConsistent (lindenbaumStep ψ S) := by
  unfold lindenbaumStep
  split_ifs with h
  · exact h
  · intro hbad
    have hbot : Derives (insert ψ S) .bot := by
      by_contra hb
      exact h hb
    have hDer : Derives S (ψ ⇒ .bot) := derives_imp_of_derives_insert hbot
    have hDual : Derives S (negComp ψ) :=
      Derives.mp (Derives.axm (derivable_neg_imp_negComp ψ)) hDer
    have hDualBot : Derives S (negComp ψ ⇒ .bot) := derives_imp_of_derives_insert hbad
    exact hS (Derives.mp hDualBot hDual)

public theorem lindenbaumIterate_subset {C : FiniteClosureSet AtomF AtomP}
    {L : List F} {S : Set F} (hL : ∀ ψ ∈ L, ψ ∈ C.carrier) (hS : S ⊆ C.carrier) :
    lindenbaumIterate L S ⊆ C.carrier := by
  induction L generalizing S with
  | nil => simpa [lindenbaumIterate] using hS
  | cons a L ih =>
      simp only [lindenbaumIterate]
      have haC : a ∈ C.carrier := hL a (by simp)
      have hLtail : ∀ ψ ∈ L, ψ ∈ C.carrier := by
        intro ψ hψ; exact hL ψ (by simp [hψ])
      exact ih hLtail (lindenbaumStep_subset hS haC)

public theorem lindenbaumIterate_consistent {L : List F} {S : Set F}
    (hS : SyntacticallyConsistent S) :
    SyntacticallyConsistent (lindenbaumIterate L S) := by
  induction L generalizing S with
  | nil => simpa [lindenbaumIterate] using hS
  | cons a L ih =>
      simp only [lindenbaumIterate]
      exact ih (lindenbaumStep_consistent hS)

public theorem lindenbaumIterate_initial_subset {L : List F} {S : Set F} :
    S ⊆ lindenbaumIterate L S := by
  induction L generalizing S with
  | nil => intro x hx; simpa [lindenbaumIterate] using hx
  | cons a L ih =>
      exact fun x hx => ih (lindenbaumStep_contains hx)

public theorem lindenbaumIterate_decides {L : List F} :
    ∀ {S : Set F} {ψ : F}, ψ ∈ L →
      ψ ∈ lindenbaumIterate L S ∨ negComp ψ ∈ lindenbaumIterate L S := by
  induction L with
  | nil => intro S ψ hψ; cases hψ
  | cons a L ih =>
      intro S ψ hψ
      rcases List.mem_cons.mp hψ with hEq | hmem
      · rw [hEq]
        have hstep : a ∈ lindenbaumStep a S ∨ negComp a ∈ lindenbaumStep a S := by
          unfold lindenbaumStep
          split_ifs with h
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inl rfl)
        rcases hstep with ha | hna
        · exact Or.inl (lindenbaumIterate_initial_subset (L := L) (S := lindenbaumStep a S) ha)
        · exact Or.inr (lindenbaumIterate_initial_subset (L := L) (S := lindenbaumStep a S) hna)
      · exact ih hmem

/-- Lindenbaum extension lemma for a finite closure: every consistent set contained
in the closure extends to a maximal consistent set inside the closure. -/
public theorem lindenbaum_extension (C : FiniteClosureSet AtomF AtomP) {Γ : Set F}
    (hΓC : Γ ⊆ C.carrier) (hΓcons : SyntacticallyConsistent Γ) :
    ∃ Δ : Set F, MaximalConsistentIn C.toClosureSet Δ ∧ Γ ⊆ Δ := by
  let L : List F := C.carrier.toList
  let Δ : Set F := lindenbaumIterate L Γ
  have hLmem : ∀ ψ ∈ L, ψ ∈ C.carrier := by
    intro ψ hψ
    simpa [L] using (Finset.mem_toList.mp hψ)
  refine ⟨Δ, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact lindenbaumIterate_subset (C := C) hLmem hΓC hx
    · exact lindenbaumIterate_consistent hΓcons
    · intro Δ' hΔ'C hΔ'cons hΔsub x hx
      by_contra hxΔ
      have hxC : x ∈ C.carrier := hΔ'C hx
      have hxList : x ∈ L := by
        simpa [L] using (Finset.mem_toList.mpr hxC)
      have hdec := lindenbaumIterate_decides (S := Γ) hxList
      rcases hdec with hxmem | hnegmem
      · exact hxΔ hxmem
      · have hnegΔ' : negComp x ∈ Δ' := hΔsub hnegmem
        exact hΔ'cons (derives_bot_of_mem_negComp_mem hx hnegΔ')
  · exact lindenbaumIterate_initial_subset

/-- If every maximal consistent set over a finite closure contains `φ`, then `φ` is
derivable in the Hilbert calculus. -/
public theorem complete_mcs_of_finite_closure (C : FiniteClosureSet AtomF AtomP)
    {φ : F} (hφC : φ ∈ C.carrier)
    (h : ∀ Γ : {Γ : Set F // MaximalConsistentIn C.toClosureSet Γ}, φ ∈ Γ.1) :
    Derivable φ := by
  by_contra hNot
  let θ : F := negComp φ
  have hθC : θ ∈ C.carrier := C.negComp_mem hφC
  have hsingC : ({θ} : Set F) ⊆ C.carrier := by
    intro x hx
    have hxθ : x = θ := by simpa using hx
    subst hxθ
    exact hθC
  have hsingCons : SyntacticallyConsistent ({θ} : Set F) := by
    intro hbot
    have hins : insert θ (∅ : Set F) = ({θ} : Set F) := by ext x; simp
    have hImp : Derives (∅ : Set F) (θ ⇒ .bot) := by
      apply derives_imp_of_derives_insert
      simpa [hins] using hbot
    have hDer : Derivable (θ ⇒ .bot) := derivable_of_derives_empty hImp
    exact hNot (Derivable.mp (derivable_neg_negComp_imp φ) hDer)
  obtain ⟨Δ, hΔMCS, hθΔ⟩ := lindenbaum_extension C hsingC hsingCons
  have hθmem : θ ∈ Δ := hθΔ (by simp)
  have hφnot : φ ∉ Δ := not_mem_of_negComp_mem_consistent hΔMCS.consistent hθmem
  exact hφnot (h ⟨Δ, hΔMCS⟩)
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false


open Lean Elab Tactic

elab "split_one_hyp" : tactic => do
  withMainContext do
    let lctx ← getLCtx
    let mut found : Option (Name × Expr) := none
    for decl in lctx do
      let ty ← instantiateMVars decl.type
      if ty.isAppOfArity ``And 2 ∨ ty.isAppOfArity ``Or 2 ∨ ty.isAppOfArity ``Exists 2 then
        found := some (decl.userName, ty)
        break
    match found with
    | none => throwError "no hyp to split"
    | some (id, ty) =>
      let idStx := mkIdent id
      let n1 ← mkFreshUserName `hL
      let n2 ← mkFreshUserName `hR
      let s1 := mkIdent n1
      let s2 := mkIdent n2
      if ty.isAppOfArity ``And 2 then
        evalTactic (← `(tactic| obtain ⟨$s1, $s2⟩ := $idStx))
      else if ty.isAppOfArity ``Or 2 then
        evalTactic (← `(tactic| obtain $s1 | $s2 := $idStx))
      else
        evalTactic (← `(tactic| obtain ⟨$s1, $s2⟩ := $idStx))


/-- The conjunction of all closure requirements for a list of formulas. -/
public def ListClosed (L : List F) : Prop :=
  (∀ {φ ψ : F}, (φ ⇒ ψ) ∈ L → φ ∈ L ∧ ψ ∈ L) ∧
  (∀ {φ ψ : F}, DynModalFormula.andDyn φ ψ ∈ L → φ ∈ L ∧ ψ ∈ L) ∧
  (∀ {φ ψ : F}, DynModalFormula.iffDyn φ ψ ∈ L → φ ∈ L ∧ ψ ∈ L) ∧
  (∀ {α : ForcingProg AtomP} {φ : F}, DynModalFormula.boxProg α φ ∈ L → φ ∈ L) ∧
  (∀ {φ : F}, DynModalFormula.boxAs φ ∈ L → φ ∈ L) ∧
  (∀ {φ : F}, φ ∈ L → (∃ ψ : F, φ = (ψ ⇒ .bot)) ∨ (φ ⇒ .bot) ∈ L) ∧
  (∀ {α β : ForcingProg AtomP} {φ : F},
    DynModalFormula.boxProg (α ;; β) φ ∈ L →
    DynModalFormula.boxProg α (DynModalFormula.boxProg β φ) ∈ L) ∧
  (∀ {α β : ForcingProg AtomP} {φ : F},
    DynModalFormula.boxProg (α ⨆ β) φ ∈ L →
    DynModalFormula.andDyn (DynModalFormula.boxProg α φ) (DynModalFormula.boxProg β φ) ∈ L) ∧
  (∀ {α : ForcingProg AtomP} {φ : F},
    DynModalFormula.boxProg α.star φ ∈ L →
    DynModalFormula.andDyn φ
      (DynModalFormula.boxProg α (DynModalFormula.boxProg α.star φ)) ∈ L)

mutual
/-- Fischer–Ladner list closure of a formula. -/
def flList : F → List F
  | .atom a => [.atom a, (.atom a) ⇒ .bot, .bot, (.bot ⇒ .bot)]
  | .bot => [.bot, (.bot ⇒ .bot)]
  | .imp φ ψ =>
      [.imp φ ψ, (φ ⇒ ψ) ⇒ .bot, .bot, (.bot ⇒ .bot)] ++ flList φ ++ flList ψ
  | .andDyn φ ψ =>
      [.andDyn φ ψ, (DynModalFormula.andDyn φ ψ) ⇒ .bot, .bot, (.bot ⇒ .bot)] ++
        flList φ ++ flList ψ
  | .iffDyn φ ψ =>
      [.iffDyn φ ψ, (DynModalFormula.iffDyn φ ψ) ⇒ .bot, .bot, (.bot ⇒ .bot)] ++
        flList φ ++ flList ψ
  | .boxProg α φ =>
      [.boxProg α φ, (DynModalFormula.boxProg α φ) ⇒ .bot, .bot, (.bot ⇒ .bot)] ++
        flbList α φ ++ flList φ
  | .boxAs φ =>
      [.boxAs φ, (DynModalFormula.boxAs φ) ⇒ .bot, .bot, (.bot ⇒ .bot)] ++ flList φ

/-- Fischer–Ladner list closure of a boxed formula, not recursing into the formula
after the box except through the program unfolding formulas. -/
def flbList : ForcingProg AtomP → F → List F
  | .atom p, φ =>
      [.boxProg (.atom p) φ, (DynModalFormula.boxProg (.atom p) φ) ⇒ .bot,
        .bot, (.bot ⇒ .bot)]
  | .seq α β, φ =>
      [.boxProg (α ;; β) φ,
        (DynModalFormula.boxProg (α ;; β) φ) ⇒ .bot,
        .boxProg α (DynModalFormula.boxProg β φ),
        (DynModalFormula.boxProg α (DynModalFormula.boxProg β φ)) ⇒ .bot,
        .boxProg β φ,
        (DynModalFormula.boxProg β φ) ⇒ .bot,
        .bot, (.bot ⇒ .bot)] ++
        flbList α (DynModalFormula.boxProg β φ) ++ flbList β φ
  | .choice α β, φ =>
      [.boxProg (α ⨆ β) φ,
        (DynModalFormula.boxProg (α ⨆ β) φ) ⇒ .bot,
        .boxProg α φ,
        (DynModalFormula.boxProg α φ) ⇒ .bot,
        .boxProg β φ,
        (DynModalFormula.boxProg β φ) ⇒ .bot,
        .andDyn (DynModalFormula.boxProg α φ) (DynModalFormula.boxProg β φ),
        (DynModalFormula.andDyn (DynModalFormula.boxProg α φ)
          (DynModalFormula.boxProg β φ)) ⇒ .bot,
        .bot, (.bot ⇒ .bot)] ++
        flbList α φ ++ flbList β φ
  | .star α, φ =>
      [.boxProg α.star φ,
        (DynModalFormula.boxProg α.star φ) ⇒ .bot,
        .boxProg α (DynModalFormula.boxProg α.star φ),
        (DynModalFormula.boxProg α (DynModalFormula.boxProg α.star φ)) ⇒ .bot,
        .andDyn φ (DynModalFormula.boxProg α (DynModalFormula.boxProg α.star φ)),
        (DynModalFormula.andDyn φ
          (DynModalFormula.boxProg α (DynModalFormula.boxProg α.star φ))) ⇒ .bot,
        .bot, (.bot ⇒ .bot)] ++
        flbList α (DynModalFormula.boxProg α.star φ)
end



@[simp] public theorem flList_mem_self (φ : F) : φ ∈ flList φ := by
  cases φ <;> simp [flList]

@[simp] public theorem flList_bot_mem (φ : F) : (.bot : F) ∈ flList φ := by
  cases φ <;> simp [flList]

@[simp] public theorem flList_bot_imp_bot_mem (φ : F) : ((.bot : F) ⇒ .bot) ∈ flList φ := by
  cases φ <;> simp [flList]

@[simp] public theorem flList_neg_mem (φ : F) : (φ ⇒ .bot) ∈ flList φ := by
  cases φ <;> simp [flList]

@[simp] public theorem flbList_mem_boxProg (α : ForcingProg AtomP) (φ : F) :
    DynModalFormula.boxProg α φ ∈ flbList α φ := by
  cases α <;> simp [flbList]

@[simp] public theorem flbList_bot_mem (α : ForcingProg AtomP) (φ : F) :
    (.bot : F) ∈ flbList α φ := by
  cases α <;> simp [flbList]

@[simp] public theorem flbList_bot_imp_bot_mem (α : ForcingProg AtomP) (φ : F) :
    ((.bot : F) ⇒ .bot) ∈ flbList α φ := by
  cases α <;> simp [flbList]

@[simp] public theorem flbList_neg_mem (α : ForcingProg AtomP) (φ : F) :
    (DynModalFormula.boxProg α φ ⇒ .bot) ∈ flbList α φ := by
  cases α <;> simp [flbList]

@[simp] public theorem flList_imp_left (φ ψ : F) : φ ∈ flList (φ ⇒ ψ) := by simp [flList]
@[simp] public theorem flList_imp_right (φ ψ : F) : ψ ∈ flList (φ ⇒ ψ) := by simp [flList]
@[simp] public theorem flList_and_left (φ ψ : F) :
    φ ∈ flList (DynModalFormula.andDyn φ ψ) := by simp [flList]
@[simp] public theorem flList_and_right (φ ψ : F) :
    ψ ∈ flList (DynModalFormula.andDyn φ ψ) := by simp [flList]
@[simp] public theorem flList_iff_left (φ ψ : F) :
    φ ∈ flList (DynModalFormula.iffDyn φ ψ) := by simp [flList]
@[simp] public theorem flList_iff_right (φ ψ : F) :
    ψ ∈ flList (DynModalFormula.iffDyn φ ψ) := by simp [flList]
@[simp] public theorem flList_boxProg_sub (α : ForcingProg AtomP) (φ : F) :
    φ ∈ flList (DynModalFormula.boxProg α φ) := by simp [flList]
@[simp] public theorem flList_boxAs_sub (φ : F) :
    φ ∈ flList (DynModalFormula.boxAs φ) := by simp [flList]

@[simp] public theorem flbList_seq_nested (α β : ForcingProg AtomP) (φ : F) :
    DynModalFormula.boxProg α (DynModalFormula.boxProg β φ) ∈ flbList (α ;; β) φ := by
  simp [flbList]
@[simp] public theorem flbList_seq_nested_neg (α β : ForcingProg AtomP) (φ : F) :
    (DynModalFormula.boxProg α (DynModalFormula.boxProg β φ) ⇒ .bot) ∈ flbList (α ;; β) φ := by
  simp [flbList]
@[simp] public theorem flbList_seq_right (α β : ForcingProg AtomP) (φ : F) :
    DynModalFormula.boxProg β φ ∈ flbList (α ;; β) φ := by simp [flbList]
@[simp] public theorem flbList_seq_right_neg (α β : ForcingProg AtomP) (φ : F) :
    (DynModalFormula.boxProg β φ ⇒ .bot) ∈ flbList (α ;; β) φ := by simp [flbList]

@[simp] public theorem flbList_choice_left (α β : ForcingProg AtomP) (φ : F) :
    DynModalFormula.boxProg α φ ∈ flbList (α ⨆ β) φ := by simp [flbList]
@[simp] public theorem flbList_choice_left_neg (α β : ForcingProg AtomP) (φ : F) :
    (DynModalFormula.boxProg α φ ⇒ .bot) ∈ flbList (α ⨆ β) φ := by simp [flbList]
@[simp] public theorem flbList_choice_right (α β : ForcingProg AtomP) (φ : F) :
    DynModalFormula.boxProg β φ ∈ flbList (α ⨆ β) φ := by simp [flbList]
@[simp] public theorem flbList_choice_right_neg (α β : ForcingProg AtomP) (φ : F) :
    (DynModalFormula.boxProg β φ ⇒ .bot) ∈ flbList (α ⨆ β) φ := by simp [flbList]
@[simp] public theorem flbList_choice_and (α β : ForcingProg AtomP) (φ : F) :
    DynModalFormula.andDyn (DynModalFormula.boxProg α φ) (DynModalFormula.boxProg β φ) ∈
      flbList (α ⨆ β) φ := by simp [flbList]
@[simp] public theorem flbList_choice_and_neg (α β : ForcingProg AtomP) (φ : F) :
    (DynModalFormula.andDyn (DynModalFormula.boxProg α φ) (DynModalFormula.boxProg β φ) ⇒ .bot) ∈
      flbList (α ⨆ β) φ := by simp [flbList]

@[simp] public theorem flbList_star_nested (α : ForcingProg AtomP) (φ : F) :
    DynModalFormula.boxProg α (DynModalFormula.boxProg α.star φ) ∈ flbList α.star φ := by
  simp [flbList]
@[simp] public theorem flbList_star_nested_neg (α : ForcingProg AtomP) (φ : F) :
    (DynModalFormula.boxProg α (DynModalFormula.boxProg α.star φ) ⇒ .bot) ∈ flbList α.star φ := by
  simp [flbList]
@[simp] public theorem flbList_star_and (α : ForcingProg AtomP) (φ : F) :
    DynModalFormula.andDyn φ (DynModalFormula.boxProg α (DynModalFormula.boxProg α.star φ)) ∈
      flbList α.star φ := by simp [flbList]
@[simp] public theorem flbList_star_and_neg (α : ForcingProg AtomP) (φ : F) :
    (DynModalFormula.andDyn φ (DynModalFormula.boxProg α (DynModalFormula.boxProg α.star φ)) ⇒
      .bot) ∈ flbList α.star φ := by simp [flbList]

public theorem exists_eq_formula (x : F) : ∃ ψ : F, x = ψ := ⟨x, rfl⟩
public theorem exists_neg_formula (x : F) : ∃ ψ : F, (x ⇒ .bot) = (ψ ⇒ .bot) := ⟨x, rfl⟩




public theorem mem_flList_boxProg_self (α : ForcingProg AtomP) (φ : F) :
    ∀ {x : F}, x ∈ flList (DynModalFormula.boxProg α φ) →
      x ∈ flList (DynModalFormula.boxProg α φ) := fun h => h

public theorem mem_flList_seq_of_right {α β : ForcingProg AtomP} {φ : F} {x : F}
    (h : x ∈ flList (DynModalFormula.boxProg β φ)) :
    x ∈ flList (DynModalFormula.boxProg (α ;; β) φ) := by
  simp only [flList, flbList, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false, false_or] at h ⊢
  tauto

public theorem mem_flList_choice_left {α β : ForcingProg AtomP} {φ : F} {x : F}
    (h : x ∈ flList (DynModalFormula.boxProg α φ)) :
    x ∈ flList (DynModalFormula.boxProg (α ⨆ β) φ) := by
  simp only [flList, flbList, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false, false_or] at h ⊢
  tauto

public theorem mem_flList_choice_right {α β : ForcingProg AtomP} {φ : F} {x : F}
    (h : x ∈ flList (DynModalFormula.boxProg β φ)) :
    x ∈ flList (DynModalFormula.boxProg (α ⨆ β) φ) := by
  simp only [flList, flbList, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false, false_or] at h ⊢
  tauto

public theorem mem_flList_imp_left {φ ψ : F} {x : F}
    (h : x ∈ flList φ) : x ∈ flList (φ ⇒ ψ) := by
  simp only [flList, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false, false_or] at h ⊢
  tauto

public theorem mem_flList_imp_right {φ ψ : F} {x : F}
    (h : x ∈ flList ψ) : x ∈ flList (φ ⇒ ψ) := by
  simp only [flList, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false, false_or] at h ⊢
  tauto

public theorem mem_flList_and_left {φ ψ : F} {x : F}
    (h : x ∈ flList φ) : x ∈ flList (DynModalFormula.andDyn φ ψ) := by
  simp only [flList, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false, false_or] at h ⊢
  tauto

public theorem mem_flList_and_right {φ ψ : F} {x : F}
    (h : x ∈ flList ψ) : x ∈ flList (DynModalFormula.andDyn φ ψ) := by
  simp only [flList, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false, false_or] at h ⊢
  tauto

public theorem mem_flList_iff_left {φ ψ : F} {x : F}
    (h : x ∈ flList φ) : x ∈ flList (DynModalFormula.iffDyn φ ψ) := by
  simp only [flList, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false, false_or] at h ⊢
  tauto

public theorem mem_flList_iff_right {φ ψ : F} {x : F}
    (h : x ∈ flList ψ) : x ∈ flList (DynModalFormula.iffDyn φ ψ) := by
  simp only [flList, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false, false_or] at h ⊢
  tauto

public theorem mem_flList_boxAs {φ : F} {x : F}
    (h : x ∈ flList φ) : x ∈ flList (DynModalFormula.boxAs φ) := by
  simp only [flList, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false, false_or] at h ⊢
  tauto

public theorem mem_flList_boxProg {α : ForcingProg AtomP} {φ : F} {x : F}
    (h : x ∈ flList φ) : x ∈ flList (DynModalFormula.boxProg α φ) := by
  simp only [flList, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false, false_or] at h ⊢
  tauto

public theorem mem_flList_boxProg_of_flb {α : ForcingProg AtomP} {φ : F} {x : F}
    (h : x ∈ flbList α φ) : x ∈ flList (DynModalFormula.boxProg α φ) := by
  simp only [flList, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false, false_or] at h ⊢
  tauto


public theorem mem_flList_boxProg_iff (α : ForcingProg AtomP) (φ : F) (x : F) :
    x ∈ flList (DynModalFormula.boxProg α φ) ↔
      x ∈ flList φ ∨ x ∈ flbList α φ ∨
        x = DynModalFormula.boxProg α φ ∨
        x = (DynModalFormula.boxProg α φ ⇒ .bot) ∨
        x = (.bot : F) ∨ x = ((.bot : F) ⇒ .bot) := by
  simp [flList, List.mem_append]
  tauto



public theorem mem_flList_boxProg_star_iff (α : ForcingProg AtomP) (φ : F) (x : F) :
    x ∈ flList (DynModalFormula.boxProg α.star φ) ↔
      x ∈ flList φ ∨
        x = (DynModalFormula.boxProg α.star φ) ∨
        x = ((DynModalFormula.boxProg α.star φ) ⇒ DynModalFormula.bot) ∨
        x = (DynModalFormula.boxProg α (DynModalFormula.boxProg α.star φ)) ∨
        x = ((DynModalFormula.boxProg α (DynModalFormula.boxProg α.star φ)) ⇒ DynModalFormula.bot) ∨
        x = (DynModalFormula.andDyn φ (DynModalFormula.boxProg α (DynModalFormula.boxProg α.star φ))) ∨
        x = ((DynModalFormula.andDyn φ (DynModalFormula.boxProg α (DynModalFormula.boxProg α.star φ))) ⇒ DynModalFormula.bot) ∨
        x = (DynModalFormula.bot) ∨ x = (DynModalFormula.bot ⇒ DynModalFormula.bot) ∨
        x ∈ flbList α (DynModalFormula.boxProg α.star φ) := by
  simp only [flList, flbList, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, false_or]
  tauto

elab "split_boxmem" : tactic => do
  evalTactic (← `(tactic| simp only [mem_flList_boxProg_iff, mem_flList_boxProg_star_iff,
    flbList, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, false_or] at *))


macro "simp_mem" : tactic => `(tactic| simp_all only [
  flList, flbList, List.mem_append, List.mem_cons, List.mem_nil_iff,
  mem_flList_seq_of_right, mem_flList_choice_left, mem_flList_choice_right,
  mem_flList_imp_left, mem_flList_imp_right, mem_flList_and_left, mem_flList_and_right,
  mem_flList_iff_left, mem_flList_iff_right, mem_flList_boxAs, mem_flList_boxProg,
  mem_flList_boxProg_of_flb,
  exists_eq_formula, exists_neg_formula,
  or_false, false_or, or_true, true_or, and_true, true_and, and_false, false_and,
  eq_self_iff_true, exists_eq_left, exists_eq_right, reduceCtorEq,
  DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
  DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
  DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
  ForcingProg.choice.injEq, ForcingProg.star.injEq,
  flList_mem_self, flList_neg_mem, flList_bot_mem, flList_bot_imp_bot_mem,
  flList_imp_left, flList_imp_right, flList_and_left, flList_and_right,
  flList_iff_left, flList_iff_right, flList_boxProg_sub, flList_boxAs_sub,
  flbList_mem_boxProg, flbList_bot_mem, flbList_bot_imp_bot_mem, flbList_neg_mem,
  flbList_seq_nested, flbList_seq_nested_neg, flbList_seq_right, flbList_seq_right_neg,
  flbList_choice_left, flbList_choice_left_neg, flbList_choice_right, flbList_choice_right_neg,
  flbList_choice_and, flbList_choice_and_neg,
  flbList_star_nested, flbList_star_nested_neg, flbList_star_and, flbList_star_and_neg])

macro "simp_mem2" : tactic => `(tactic| simp_all only [
  List.mem_append, List.mem_cons, List.mem_nil_iff,
  exists_eq_formula, exists_neg_formula,
  or_false, false_or, or_true, true_or, and_true, true_and, and_false, false_and,
  eq_self_iff_true, exists_eq_left, exists_eq_right, reduceCtorEq,
  DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
  DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
  DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
  ForcingProg.choice.injEq, ForcingProg.star.injEq,
  flList_mem_self, flList_neg_mem, flList_bot_mem, flList_bot_imp_bot_mem,
  flList_imp_left, flList_imp_right, flList_and_left, flList_and_right,
  flList_iff_left, flList_iff_right, flList_boxProg_sub, flList_boxAs_sub,
  flbList_mem_boxProg, flbList_bot_mem, flbList_bot_imp_bot_mem, flbList_neg_mem,
  flbList_seq_nested, flbList_seq_nested_neg, flbList_seq_right, flbList_seq_right_neg,
  flbList_choice_left, flbList_choice_left_neg, flbList_choice_right, flbList_choice_right_neg,
  flbList_choice_and, flbList_choice_and_neg,
  flbList_star_nested, flbList_star_nested_neg, flbList_star_and, flbList_star_and_neg])

macro "simp_mem3" : tactic => `(tactic| simp only [
  List.mem_append, List.mem_cons, List.mem_nil_iff,
  or_false, false_or, or_true, true_or, and_true, true_and, and_false, false_and,
  eq_self_iff_true,
  reduceCtorEq, DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
  DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
  DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
  ForcingProg.choice.injEq, ForcingProg.star.injEq,
  flList_mem_self, flList_neg_mem, flList_bot_mem, flList_bot_imp_bot_mem,
  flList_imp_left, flList_imp_right, flList_and_left, flList_and_right,
  flList_iff_left, flList_iff_right, flList_boxProg_sub, flList_boxAs_sub,
  flbList_mem_boxProg, flbList_bot_mem, flbList_bot_imp_bot_mem, flbList_neg_mem,
  flbList_seq_nested, flbList_seq_nested_neg, flbList_seq_right, flbList_seq_right_neg,
  flbList_choice_left, flbList_choice_left_neg, flbList_choice_right, flbList_choice_right_neg,
  flbList_choice_and, flbList_choice_and_neg,
  flbList_star_nested, flbList_star_nested_neg, flbList_star_and, flbList_star_and_neg,
])



open Lean Meta Elab Tactic

meta partial def firstExplicitDomain (ty : Expr) : MetaM (Option Expr) := do
  if ty.isForall then
    let bi := ty.bindingInfo!
    if bi == .default then
      return some ty.bindingDomain!
    else
      firstExplicitDomain ty.bindingBody!
  else return none

meta partial def forwardApplyAux (fuel : Nat) : TacticM Unit := do
  if fuel == 0 then return
  withMainContext do
    let lctx ← getLCtx
    let mut hypsArr := #[]
    for decl in lctx do
      hypsArr := hypsArr.push decl
    let mut progress := false
    for f in hypsArr do
      let fty ← instantiateMVars f.type
      match ← firstExplicitDomain fty with
      | none => continue
      | some dom =>
        if !(← isProp dom) then continue
        for h in hypsArr do
          if f.fvarId == h.fvarId then continue
          let hty ← instantiateMVars h.type
          if !(hty.getAppFn.isConstOf ``Membership.mem) then continue
          let fresh ← mkFreshUserName `hf
          let stx ← `(tactic| have $(mkIdent fresh) := $(mkIdent f.userName) $(mkIdent h.userName))
          try
            evalTactic stx
            progress := true
            break
          catch _ => pure ()
    if progress then forwardApplyAux (fuel - 1)

elab "forward_apply" : tactic => forwardApplyAux 1

elab "clear_foralls" : tactic => do
  withMainContext do
    let lctx ← getLCtx
    let mut names : Array Name := #[]
    for decl in lctx do
      let ty ← instantiateMVars decl.type
      if ty.isForall then
        names := names.push decl.userName
    for n in names do
      evalTactic (← `(tactic| clear $(mkIdent n)))


macro "simp_basic" : tactic => `(tactic| simp only [
  List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, false_or,
  or_true, true_or, and_true, true_and, and_false, false_and, eq_self_iff_true,
  reduceCtorEq] at *)

macro "simp_hyp" : tactic => `(tactic| simp_all only [
  List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, false_or,
  or_true, true_or, and_true, true_and, and_false, false_and, eq_self_iff_true,
  reduceCtorEq, DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
  DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
  DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
  ForcingProg.choice.injEq, ForcingProg.star.injEq])

/-- Relative closure: every immediate dependency of a formula in `L` lies in
`B ++ L`. -/
public def ListDepsClosed (B L : List F) : Prop :=
  (∀ {φ ψ : F}, (φ ⇒ ψ) ∈ L → φ ∈ B ++ L ∧ ψ ∈ B ++ L) ∧
  (∀ {φ ψ : F}, DynModalFormula.andDyn φ ψ ∈ L → φ ∈ B ++ L ∧ ψ ∈ B ++ L) ∧
  (∀ {φ ψ : F}, DynModalFormula.iffDyn φ ψ ∈ L → φ ∈ B ++ L ∧ ψ ∈ B ++ L) ∧
  (∀ {α : ForcingProg AtomP} {φ : F}, DynModalFormula.boxProg α φ ∈ L → φ ∈ B ++ L) ∧
  (∀ {φ : F}, DynModalFormula.boxAs φ ∈ L → φ ∈ B ++ L) ∧
  (∀ {φ : F}, φ ∈ L → (∃ ψ : F, φ = (ψ ⇒ .bot)) ∨ (φ ⇒ .bot) ∈ B ++ L) ∧
  (∀ {α β : ForcingProg AtomP} {φ : F},
    DynModalFormula.boxProg (α ;; β) φ ∈ L →
    DynModalFormula.boxProg α (DynModalFormula.boxProg β φ) ∈ B ++ L) ∧
  (∀ {α β : ForcingProg AtomP} {φ : F},
    DynModalFormula.boxProg (α ⨆ β) φ ∈ L →
    DynModalFormula.andDyn (DynModalFormula.boxProg α φ) (DynModalFormula.boxProg β φ) ∈
      B ++ L) ∧
  (∀ {α : ForcingProg AtomP} {φ : F},
    DynModalFormula.boxProg α.star φ ∈ L →
    DynModalFormula.andDyn φ
      (DynModalFormula.boxProg α (DynModalFormula.boxProg α.star φ)) ∈ B ++ L)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 1000000 in
public theorem flbList_deps (α : ForcingProg AtomP) (φ : F) :
    ListDepsClosed (flList φ) (flbList α φ) := by
  induction α generalizing φ with
  | atom p =>
      simp only [flbList, ListDepsClosed, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, false_or]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      ·
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
  | seq α β ihα ihβ =>
      have hα := ihα (DynModalFormula.boxProg β φ)
      have hβ := ihβ φ
      simp only [flbList, ListDepsClosed, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, false_or] at hα hβ ⊢
      rcases hα with ⟨hα1,hα2,hα3,hα4,hα5,hα6,hα7,hα8,hα9⟩
      rcases hβ with ⟨hβ1,hβ2,hβ3,hβ4,hβ5,hβ6,hβ7,hβ8,hβ9⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      ·
        clear hα2 hα3 hα4 hα5 hα6 hα7 hα8 hα9 hβ2 hβ3 hβ4 hβ5 hβ6 hβ7 hβ8 hβ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear hα1 hα3 hα4 hα5 hα6 hα7 hα8 hα9 hβ1 hβ3 hβ4 hβ5 hβ6 hβ7 hβ8 hβ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear hα1 hα2 hα4 hα5 hα6 hα7 hα8 hα9 hβ1 hβ2 hβ4 hβ5 hβ6 hβ7 hβ8 hβ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear hα1 hα2 hα3 hα5 hα6 hα7 hα8 hα9 hβ1 hβ2 hβ3 hβ5 hβ6 hβ7 hβ8 hβ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear hα1 hα2 hα3 hα4 hα6 hα7 hα8 hα9 hβ1 hβ2 hβ3 hβ4 hβ6 hβ7 hβ8 hβ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear hα1 hα2 hα3 hα4 hα5 hα7 hα8 hα9 hβ1 hβ2 hβ3 hβ4 hβ5 hβ7 hβ8 hβ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear hα1 hα2 hα3 hα4 hα5 hα6 hα8 hα9 hβ1 hβ2 hβ3 hβ4 hβ5 hβ6 hβ8 hβ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear hα1 hα2 hα3 hα4 hα5 hα6 hα7 hα9 hβ1 hβ2 hβ3 hβ4 hβ5 hβ6 hβ7 hβ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear hα1 hα2 hα3 hα4 hα5 hα6 hα7 hα8 hβ1 hβ2 hβ3 hβ4 hβ5 hβ6 hβ7 hβ8
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
  | choice α β ihα ihβ =>
      have hα := ihα φ
      have hβ := ihβ φ
      simp only [flbList, ListDepsClosed, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, false_or] at hα hβ ⊢
      rcases hα with ⟨hα1,hα2,hα3,hα4,hα5,hα6,hα7,hα8,hα9⟩
      rcases hβ with ⟨hβ1,hβ2,hβ3,hβ4,hβ5,hβ6,hβ7,hβ8,hβ9⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      ·
        clear hα2 hα3 hα4 hα5 hα6 hα7 hα8 hα9 hβ2 hβ3 hβ4 hβ5 hβ6 hβ7 hβ8 hβ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear hα1 hα3 hα4 hα5 hα6 hα7 hα8 hα9 hβ1 hβ3 hβ4 hβ5 hβ6 hβ7 hβ8 hβ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear hα1 hα2 hα4 hα5 hα6 hα7 hα8 hα9 hβ1 hβ2 hβ4 hβ5 hβ6 hβ7 hβ8 hβ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear hα1 hα2 hα3 hα5 hα6 hα7 hα8 hα9 hβ1 hβ2 hβ3 hβ5 hβ6 hβ7 hβ8 hβ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear hα1 hα2 hα3 hα4 hα6 hα7 hα8 hα9 hβ1 hβ2 hβ3 hβ4 hβ6 hβ7 hβ8 hβ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear hα1 hα2 hα3 hα4 hα5 hα7 hα8 hα9 hβ1 hβ2 hβ3 hβ4 hβ5 hβ7 hβ8 hβ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear hα1 hα2 hα3 hα4 hα5 hα6 hα8 hα9 hβ1 hβ2 hβ3 hβ4 hβ5 hβ6 hβ8 hβ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear hα1 hα2 hα3 hα4 hα5 hα6 hα7 hα9 hβ1 hβ2 hβ3 hβ4 hβ5 hβ6 hβ7 hβ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear hα1 hα2 hα3 hα4 hα5 hα6 hα7 hα8 hβ1 hβ2 hβ3 hβ4 hβ5 hβ6 hβ7 hβ8
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
  | «star» α ih =>
      have hα := ih (DynModalFormula.boxProg α.star φ)
      simp only [flbList, ListDepsClosed, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, false_or] at hα ⊢
      rcases hα with ⟨hα1,hα2,hα3,hα4,hα5,hα6,hα7,hα8,hα9⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      ·
        clear hα2 hα3 hα4 hα5 hα6 hα7 hα8 hα9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try split_boxmem
        all_goals try simp_mem3
        all_goals try (left; exact ⟨_, rfl⟩)
        all_goals try contradiction
        all_goals try simp_hyp
        all_goals try (right; left; assumption)
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try split_boxmem
        all_goals try simp_mem3
        all_goals try (left; exact ⟨_, rfl⟩)
        all_goals try contradiction
        all_goals try simp_hyp
        all_goals try (right; left; assumption)
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try split_boxmem
        all_goals try simp_mem3
        all_goals try (left; exact ⟨_, rfl⟩)
        all_goals try contradiction
        all_goals try simp_hyp
        all_goals try (right; left; assumption)
      ·
        clear hα1 hα3 hα4 hα5 hα6 hα7 hα8 hα9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try split_boxmem
        all_goals try simp_mem3
        all_goals try (left; exact ⟨_, rfl⟩)
        all_goals try contradiction
        all_goals try simp_hyp
        all_goals try (right; left; assumption)
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try split_boxmem
        all_goals try simp_mem3
        all_goals try (left; exact ⟨_, rfl⟩)
        all_goals try contradiction
        all_goals try simp_hyp
        all_goals try (right; left; assumption)
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try split_boxmem
        all_goals try simp_mem3
        all_goals try (left; exact ⟨_, rfl⟩)
        all_goals try contradiction
        all_goals try simp_hyp
        all_goals try (right; left; assumption)
      ·
        clear hα1 hα2 hα4 hα5 hα6 hα7 hα8 hα9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try split_boxmem
        all_goals try simp_mem3
        all_goals try (left; exact ⟨_, rfl⟩)
        all_goals try contradiction
        all_goals try simp_hyp
        all_goals try (right; left; assumption)
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try split_boxmem
        all_goals try simp_mem3
        all_goals try (left; exact ⟨_, rfl⟩)
        all_goals try contradiction
        all_goals try simp_hyp
        all_goals try (right; left; assumption)
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try split_boxmem
        all_goals try simp_mem3
        all_goals try (left; exact ⟨_, rfl⟩)
        all_goals try contradiction
        all_goals try simp_hyp
        all_goals try (right; left; assumption)
      ·
        clear hα1 hα2 hα3 hα5 hα6 hα7 hα8 hα9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try split_boxmem
        all_goals try simp_mem3
        all_goals try (left; exact ⟨_, rfl⟩)
        all_goals try contradiction
        all_goals try simp_hyp
        all_goals try (right; left; assumption)
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try split_boxmem
        all_goals try simp_mem3
        all_goals try (left; exact ⟨_, rfl⟩)
        all_goals try contradiction
        all_goals try simp_hyp
        all_goals try (right; left; assumption)
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try split_boxmem
        all_goals try simp_mem3
        all_goals try (left; exact ⟨_, rfl⟩)
        all_goals try contradiction
        all_goals try simp_hyp
        all_goals try (right; left; assumption)
      ·
        clear hα1 hα2 hα3 hα4 hα6 hα7 hα8 hα9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try split_boxmem
        all_goals try simp_mem3
        all_goals try (left; exact ⟨_, rfl⟩)
        all_goals try contradiction
        all_goals try simp_hyp
        all_goals try (right; left; assumption)
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try split_boxmem
        all_goals try simp_mem3
        all_goals try (left; exact ⟨_, rfl⟩)
        all_goals try contradiction
        all_goals try simp_hyp
        all_goals try (right; left; assumption)
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try split_boxmem
        all_goals try simp_mem3
        all_goals try (left; exact ⟨_, rfl⟩)
        all_goals try contradiction
        all_goals try simp_hyp
        all_goals try (right; left; assumption)
      ·
        clear hα1 hα2 hα3 hα4 hα5 hα7 hα8 hα9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try split_boxmem
        all_goals try simp_mem3
        all_goals try (left; exact ⟨_, rfl⟩)
        all_goals try contradiction
        all_goals try simp_hyp
        all_goals try (right; left; assumption)
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try split_boxmem
        all_goals try simp_mem3
        all_goals try (left; exact ⟨_, rfl⟩)
        all_goals try contradiction
        all_goals try simp_hyp
        all_goals try (right; left; assumption)
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try split_boxmem
        all_goals try simp_mem3
        all_goals try (left; exact ⟨_, rfl⟩)
        all_goals try contradiction
        all_goals try simp_hyp
        all_goals try (right; left; assumption)
      ·
        clear hα1 hα2 hα3 hα4 hα5 hα6 hα8 hα9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try split_boxmem
        all_goals try simp_mem3
        all_goals try (left; exact ⟨_, rfl⟩)
        all_goals try contradiction
        all_goals try simp_hyp
        all_goals try (right; left; assumption)
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try split_boxmem
        all_goals try simp_mem3
        all_goals try (left; exact ⟨_, rfl⟩)
        all_goals try contradiction
        all_goals try simp_hyp
        all_goals try (right; left; assumption)
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try split_boxmem
        all_goals try simp_mem3
        all_goals try (left; exact ⟨_, rfl⟩)
        all_goals try contradiction
        all_goals try simp_hyp
        all_goals try (right; left; assumption)
      ·
        clear hα1 hα2 hα3 hα4 hα5 hα6 hα7 hα9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try split_boxmem
        all_goals try simp_mem3
        all_goals try (left; exact ⟨_, rfl⟩)
        all_goals try contradiction
        all_goals try simp_hyp
        all_goals try (right; left; assumption)
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try split_boxmem
        all_goals try simp_mem3
        all_goals try (left; exact ⟨_, rfl⟩)
        all_goals try contradiction
        all_goals try simp_hyp
        all_goals try (right; left; assumption)
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try split_boxmem
        all_goals try simp_mem3
        all_goals try (left; exact ⟨_, rfl⟩)
        all_goals try contradiction
        all_goals try simp_hyp
        all_goals try (right; left; assumption)
      ·
        clear hα1 hα2 hα3 hα4 hα5 hα6 hα7 hα8
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try split_boxmem
        all_goals try simp_mem3
        all_goals try (left; exact ⟨_, rfl⟩)
        all_goals try contradiction
        all_goals try simp_hyp
        all_goals try (right; left; assumption)
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try split_boxmem
        all_goals try simp_mem3
        all_goals try (left; exact ⟨_, rfl⟩)
        all_goals try contradiction
        all_goals try simp_hyp
        all_goals try (right; left; assumption)
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try split_boxmem
        all_goals try simp_mem3
        all_goals try (left; exact ⟨_, rfl⟩)
        all_goals try contradiction
        all_goals try simp_hyp
        all_goals try (right; left; assumption)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 1000000 in
public theorem flList_deps (φ : F) : ListDepsClosed [] (flList φ) := by
  induction φ with
  | atom a =>
      simp only [flList, ListDepsClosed, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, false_or]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      ·
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
  | bot =>
      simp only [flList, ListDepsClosed, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, false_or]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      ·
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
  | imp ψ χ ihψ ihχ =>
      simp only [flList, ListDepsClosed, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, false_or] at ihψ ihχ ⊢
      rcases ihψ with ⟨ihψ1,ihψ2,ihψ3,ihψ4,ihψ5,ihψ6,ihψ7,ihψ8,ihψ9⟩
      rcases ihχ with ⟨ihχ1,ihχ2,ihχ3,ihχ4,ihχ5,ihχ6,ihχ7,ihχ8,ihχ9⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      ·
        clear ihψ2 ihψ3 ihψ4 ihψ5 ihψ6 ihψ7 ihψ8 ihψ9 ihχ2 ihχ3 ihχ4 ihχ5 ihχ6 ihχ7 ihχ8 ihχ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ3 ihψ4 ihψ5 ihψ6 ihψ7 ihψ8 ihψ9 ihχ1 ihχ3 ihχ4 ihχ5 ihχ6 ihχ7 ihχ8 ihχ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ2 ihψ4 ihψ5 ihψ6 ihψ7 ihψ8 ihψ9 ihχ1 ihχ2 ihχ4 ihχ5 ihχ6 ihχ7 ihχ8 ihχ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ2 ihψ3 ihψ5 ihψ6 ihψ7 ihψ8 ihψ9 ihχ1 ihχ2 ihχ3 ihχ5 ihχ6 ihχ7 ihχ8 ihχ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ2 ihψ3 ihψ4 ihψ6 ihψ7 ihψ8 ihψ9 ihχ1 ihχ2 ihχ3 ihχ4 ihχ6 ihχ7 ihχ8 ihχ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ2 ihψ3 ihψ4 ihψ5 ihψ7 ihψ8 ihψ9 ihχ1 ihχ2 ihχ3 ihχ4 ihχ5 ihχ7 ihχ8 ihχ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ2 ihψ3 ihψ4 ihψ5 ihψ6 ihψ8 ihψ9 ihχ1 ihχ2 ihχ3 ihχ4 ihχ5 ihχ6 ihχ8 ihχ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ2 ihψ3 ihψ4 ihψ5 ihψ6 ihψ7 ihψ9 ihχ1 ihχ2 ihχ3 ihχ4 ihχ5 ihχ6 ihχ7 ihχ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ2 ihψ3 ihψ4 ihψ5 ihψ6 ihψ7 ihψ8 ihχ1 ihχ2 ihχ3 ihχ4 ihχ5 ihχ6 ihχ7 ihχ8
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
  | andDyn ψ χ ihψ ihχ =>
      simp only [flList, ListDepsClosed, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, false_or] at ihψ ihχ ⊢
      rcases ihψ with ⟨ihψ1,ihψ2,ihψ3,ihψ4,ihψ5,ihψ6,ihψ7,ihψ8,ihψ9⟩
      rcases ihχ with ⟨ihχ1,ihχ2,ihχ3,ihχ4,ihχ5,ihχ6,ihχ7,ihχ8,ihχ9⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      ·
        clear ihψ2 ihψ3 ihψ4 ihψ5 ihψ6 ihψ7 ihψ8 ihψ9 ihχ2 ihχ3 ihχ4 ihχ5 ihχ6 ihχ7 ihχ8 ihχ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ3 ihψ4 ihψ5 ihψ6 ihψ7 ihψ8 ihψ9 ihχ1 ihχ3 ihχ4 ihχ5 ihχ6 ihχ7 ihχ8 ihχ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ2 ihψ4 ihψ5 ihψ6 ihψ7 ihψ8 ihψ9 ihχ1 ihχ2 ihχ4 ihχ5 ihχ6 ihχ7 ihχ8 ihχ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ2 ihψ3 ihψ5 ihψ6 ihψ7 ihψ8 ihψ9 ihχ1 ihχ2 ihχ3 ihχ5 ihχ6 ihχ7 ihχ8 ihχ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ2 ihψ3 ihψ4 ihψ6 ihψ7 ihψ8 ihψ9 ihχ1 ihχ2 ihχ3 ihχ4 ihχ6 ihχ7 ihχ8 ihχ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ2 ihψ3 ihψ4 ihψ5 ihψ7 ihψ8 ihψ9 ihχ1 ihχ2 ihχ3 ihχ4 ihχ5 ihχ7 ihχ8 ihχ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ2 ihψ3 ihψ4 ihψ5 ihψ6 ihψ8 ihψ9 ihχ1 ihχ2 ihχ3 ihχ4 ihχ5 ihχ6 ihχ8 ihχ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ2 ihψ3 ihψ4 ihψ5 ihψ6 ihψ7 ihψ9 ihχ1 ihχ2 ihχ3 ihχ4 ihχ5 ihχ6 ihχ7 ihχ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ2 ihψ3 ihψ4 ihψ5 ihψ6 ihψ7 ihψ8 ihχ1 ihχ2 ihχ3 ihχ4 ihχ5 ihχ6 ihχ7 ihχ8
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
  | iffDyn ψ χ ihψ ihχ =>
      simp only [flList, ListDepsClosed, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, false_or] at ihψ ihχ ⊢
      rcases ihψ with ⟨ihψ1,ihψ2,ihψ3,ihψ4,ihψ5,ihψ6,ihψ7,ihψ8,ihψ9⟩
      rcases ihχ with ⟨ihχ1,ihχ2,ihχ3,ihχ4,ihχ5,ihχ6,ihχ7,ihχ8,ihχ9⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      ·
        clear ihψ2 ihψ3 ihψ4 ihψ5 ihψ6 ihψ7 ihψ8 ihψ9 ihχ2 ihχ3 ihχ4 ihχ5 ihχ6 ihχ7 ihχ8 ihχ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ3 ihψ4 ihψ5 ihψ6 ihψ7 ihψ8 ihψ9 ihχ1 ihχ3 ihχ4 ihχ5 ihχ6 ihχ7 ihχ8 ihχ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ2 ihψ4 ihψ5 ihψ6 ihψ7 ihψ8 ihψ9 ihχ1 ihχ2 ihχ4 ihχ5 ihχ6 ihχ7 ihχ8 ihχ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ2 ihψ3 ihψ5 ihψ6 ihψ7 ihψ8 ihψ9 ihχ1 ihχ2 ihχ3 ihχ5 ihχ6 ihχ7 ihχ8 ihχ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ2 ihψ3 ihψ4 ihψ6 ihψ7 ihψ8 ihψ9 ihχ1 ihχ2 ihχ3 ihχ4 ihχ6 ihχ7 ihχ8 ihχ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ2 ihψ3 ihψ4 ihψ5 ihψ7 ihψ8 ihψ9 ihχ1 ihχ2 ihχ3 ihχ4 ihχ5 ihχ7 ihχ8 ihχ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ2 ihψ3 ihψ4 ihψ5 ihψ6 ihψ8 ihψ9 ihχ1 ihχ2 ihχ3 ihχ4 ihχ5 ihχ6 ihχ8 ihχ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ2 ihψ3 ihψ4 ihψ5 ihψ6 ihψ7 ihψ9 ihχ1 ihχ2 ihχ3 ihχ4 ihχ5 ihχ6 ihχ7 ihχ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ2 ihψ3 ihψ4 ihψ5 ihψ6 ihψ7 ihψ8 ihχ1 ihχ2 ihχ3 ihχ4 ihχ5 ihχ6 ihχ7 ihχ8
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
  | boxProg α ψ ihψ =>
      simp only [flList, ListDepsClosed, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, false_or] at ihψ ⊢
      rcases ihψ with ⟨ihψ1,ihψ2,ihψ3,ihψ4,ihψ5,ihψ6,ihψ7,ihψ8,ihψ9⟩
      have hb := flbList_deps α ψ
      simp only [ListDepsClosed] at hb
      rcases hb with ⟨hb1,hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      ·
        clear hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 ihψ2 ihψ3 ihψ4 ihψ5 ihψ6 ihψ7 ihψ8 ihψ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear hb1 hb3 hb4 hb5 hb6 hb7 hb8 hb9 ihψ1 ihψ3 ihψ4 ihψ5 ihψ6 ihψ7 ihψ8 ihψ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear hb1 hb2 hb4 hb5 hb6 hb7 hb8 hb9 ihψ1 ihψ2 ihψ4 ihψ5 ihψ6 ihψ7 ihψ8 ihψ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear hb1 hb2 hb3 hb5 hb6 hb7 hb8 hb9 ihψ1 ihψ2 ihψ3 ihψ5 ihψ6 ihψ7 ihψ8 ihψ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear hb1 hb2 hb3 hb4 hb6 hb7 hb8 hb9 ihψ1 ihψ2 ihψ3 ihψ4 ihψ6 ihψ7 ihψ8 ihψ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear hb1 hb2 hb3 hb4 hb5 hb7 hb8 hb9 ihψ1 ihψ2 ihψ3 ihψ4 ihψ5 ihψ7 ihψ8 ihψ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear hb1 hb2 hb3 hb4 hb5 hb6 hb8 hb9 ihψ1 ihψ2 ihψ3 ihψ4 ihψ5 ihψ6 ihψ8 ihψ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb9 ihψ1 ihψ2 ihψ3 ihψ4 ihψ5 ihψ6 ihψ7 ihψ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 ihψ1 ihψ2 ihψ3 ihψ4 ihψ5 ihψ6 ihψ7 ihψ8
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
  | boxAs ψ ihψ =>
      simp only [flList, ListDepsClosed, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, false_or] at ihψ ⊢
      rcases ihψ with ⟨ihψ1,ihψ2,ihψ3,ihψ4,ihψ5,ihψ6,ihψ7,ihψ8,ihψ9⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      ·
        clear ihψ2 ihψ3 ihψ4 ihψ5 ihψ6 ihψ7 ihψ8 ihψ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ3 ihψ4 ihψ5 ihψ6 ihψ7 ihψ8 ihψ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ2 ihψ4 ihψ5 ihψ6 ihψ7 ihψ8 ihψ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ2 ihψ3 ihψ5 ihψ6 ihψ7 ihψ8 ihψ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ2 ihψ3 ihψ4 ihψ6 ihψ7 ihψ8 ihψ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ2 ihψ3 ihψ4 ihψ5 ihψ7 ihψ8 ihψ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ2 ihψ3 ihψ4 ihψ5 ihψ6 ihψ8 ihψ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ2 ihψ3 ihψ4 ihψ5 ihψ6 ihψ7 ihψ9
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
      ·
        clear ihψ1 ihψ2 ihψ3 ihψ4 ihψ5 ihψ6 ihψ7 ihψ8
        intros
        all_goals simp only [DynModalFormula.imp.injEq, DynModalFormula.andDyn.injEq,
          DynModalFormula.iffDyn.injEq, DynModalFormula.boxProg.injEq,
          DynModalFormula.boxAs.injEq, ForcingProg.atom.injEq, ForcingProg.seq.injEq,
          ForcingProg.choice.injEq, ForcingProg.star.injEq, reduceCtorEq] at *
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try contradiction
        all_goals forward_apply
        all_goals clear_foralls
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction
        all_goals repeat' split_one_hyp
        all_goals subst_vars
        all_goals try simp_mem
        all_goals try contradiction

/-- The finite Fischer–Ladner closure of a formula, packaged as a
`FiniteClosureSet`. -/
public noncomputable def flClosure (φ : F) : FiniteClosureSet AtomF AtomP where
  carrier := (flList φ).toFinset
  closed_imp := by
    intro φ₁ ψ h
    simp only [List.mem_toFinset] at h ⊢
    have hd := (flList_deps φ).1 h
    simpa using hd
  closed_andDyn := by
    intro φ₁ ψ h
    simp only [List.mem_toFinset] at h ⊢
    have hd := (flList_deps φ).2.1 h
    simpa using hd
  closed_iffDyn := by
    intro φ₁ ψ h
    simp only [List.mem_toFinset] at h ⊢
    have hd := (flList_deps φ).2.2.1 h
    simpa using hd
  closed_boxProg := by
    intro α ψ h
    simp only [List.mem_toFinset] at h ⊢
    have hd := (flList_deps φ).2.2.2.1 h
    simpa using hd
  closed_boxAs := by
    intro ψ h
    simp only [List.mem_toFinset] at h ⊢
    have hd := (flList_deps φ).2.2.2.2.1 h
    simpa using hd
  closed_neg := by
    intro ψ h
    simp only [List.mem_toFinset] at h ⊢
    have hd := (flList_deps φ).2.2.2.2.2.1 h
    simpa using hd
  closed_seq := by
    intro α β ψ h
    simp only [List.mem_toFinset] at h ⊢
    have hd := (flList_deps φ).2.2.2.2.2.2.1 h
    simpa using hd
  closed_choice := by
    intro α β ψ h
    simp only [List.mem_toFinset] at h ⊢
    have hd := (flList_deps φ).2.2.2.2.2.2.2.1 h
    simpa using hd
  closed_star := by
    intro α ψ h
    simp only [List.mem_toFinset] at h ⊢
    have hd := (flList_deps φ).2.2.2.2.2.2.2.2 h
    simpa using hd

public theorem flClosure_mem_self (φ : F) : φ ∈ (flClosure φ).carrier := by
  simp [flClosure, flList_mem_self]

section FiniteTruthLemma

open Classical






/-- Finite conjunction of a list of formulas (empty conjunction is `⊤ = ⊥ ⇒ ⊥`). -/
public def listConj : List F → F
  | [] => (.bot ⇒ .bot)
  | a :: l => DynModalFormula.andDyn a (listConj l)

/-- Finite disjunction of a list of formulas (empty disjunction is `⊥`). -/
public def listOr : List F → F
  | [] => .bot
  | a :: l => DynModalFormula.or a (listOr l)

public theorem derives_listConj_of_forall {Γ : Set F} :
    ∀ {L : List F}, (∀ a : F, a ∈ L → Derives Γ a) → Derives Γ (listConj L)
  | [], _ => Derives.axm (derivable_imp_self .bot)
  | a :: l, h =>
      derives_and_intro (h a (by simp))
        (derives_listConj_of_forall (fun b hb => h b (by simp [hb])))

public theorem derives_of_mem_listConj {Γ : Set F} :
    ∀ {L : List F} {a : F}, a ∈ L → Derives Γ (listConj L) → Derives Γ a
  | [], _, h, _ => absurd h (by simp)
  | b :: l, a, h, hconj => by
      rcases List.mem_cons.mp h with rfl | htail
      · exact derives_and_left hconj
      · exact derives_of_mem_listConj htail (derives_and_right hconj)

public theorem derivable_imp_of_derives_singleton {χ φ : F}
    (h : Derives ({χ} : Set F) φ) : Derivable (χ ⇒ φ) := by
  have h' : Derives (insert χ (∅ : Set F)) φ := by simpa using h
  have h1 : Derives (∅ : Set F) (χ ⇒ φ) := derives_imp_of_derives_insert h'
  exact derivable_of_derives_empty h1

public theorem derives_listOr_of_mem {Γ : Set F} :
    ∀ {L : List F} {a : F}, a ∈ L → Derives Γ a → Derives Γ (listOr L)
  | [], _, h, _ => absurd h (by simp)
  | a :: l, x, h, hx => by
      rcases List.mem_cons.mp h with hEq | htail
      · subst hEq
        exact Derives.mp
          (Derives.axm (Derivable.propTaut (PropTautology.orIntroLeft x (listOr l)))) hx
      · have htail' : Derives Γ (listOr l) := derives_listOr_of_mem htail hx
        have hax : Derives Γ (listOr l ⇒ DynModalFormula.or a (listOr l)) :=
          Derives.axm (Derivable.propTaut (PropTautology.ax1 (listOr l) (a ⇒ .bot)))
        simpa [listOr, DynModalFormula.or] using Derives.mp hax htail'

public theorem derives_listOr_imp {Γ : Set F} {θ : F} :
    ∀ {L : List F}, (∀ a : F, a ∈ L → Derives Γ (a ⇒ θ)) →
      Derives Γ (listOr L ⇒ θ)
  | [], _ => Derives.axm (derivable_bot_imp θ)
  | a :: l, h => by
      have ha : Derives Γ (a ⇒ θ) := h a (by simp)
      have hl : Derives Γ (listOr l ⇒ θ) :=
        derives_listOr_imp (fun b hb => h b (by simp [hb]))
      have hElim : Derives Γ ((a ⇒ θ) ⇒ ((listOr l ⇒ θ) ⇒
          (DynModalFormula.or a (listOr l) ⇒ θ))) :=
        Derives.axm (Derivable.propTaut (PropTautology.orElim a (listOr l) θ))
      exact Derives.mp (Derives.mp hElim ha) hl







public theorem MaximalConsistentIn.derives_neg_of_not_mem {C : FiniteClosureSet AtomF AtomP}
    {Γ : Set F} (hΓ : MaximalConsistentIn C.toClosureSet Γ) {φ : F}
    (hφC : φ ∈ C.carrier) (hφ : φ ∉ Γ) : Derives Γ (φ ⇒ .bot) := by
  have hcomp : negComp φ ∈ Γ :=
    (hΓ.mem_or_negComp_mem φ hφC).resolve_left hφ
  by_cases hex : ∃ ψ : F, φ = (ψ ⇒ .bot)
  · rcases hex with ⟨ψ, rfl⟩
    have hψ : ψ ∈ Γ := by simpa [negComp] using hcomp
    exact Derives.mp (Derives.axm (derivable_double_neg_intro ψ)) (Derives.hyp hψ)
  · have hEq : negComp φ = (φ ⇒ .bot) := negComp_of_not_neg hex
    exact Derives.hyp (by rwa [hEq] at hcomp)

/-- Characteristic formula of a maximal consistent set over a finite closure:
the conjunction over all formulas of the closure, taking `φ` if `φ ∈ Δ` and `¬φ`
otherwise. -/
public noncomputable def mcsChar (C : FiniteClosureSet AtomF AtomP) (Δ : Set F) : F :=
  listConj ((C.carrier.toList).map (fun φ => if φ ∈ Δ then φ else (φ ⇒ .bot)))

public theorem mem_mcsChar_list (C : FiniteClosureSet AtomF AtomP) (Δ : Set F) {φ : F}
    (hφ : φ ∈ C.carrier) :
    (if φ ∈ Δ then φ else (φ ⇒ .bot)) ∈
      (C.carrier.toList).map (fun ψ => if ψ ∈ Δ then ψ else (ψ ⇒ .bot)) := by
  exact List.mem_map.mpr ⟨φ, Finset.mem_toList.mpr hφ, rfl⟩

public theorem derives_mcsChar_of_mcs (C : FiniteClosureSet AtomF AtomP) {Δ : Set F}
    (hΔ : MaximalConsistentIn C.toClosureSet Δ) :
    Derives Δ (mcsChar C Δ) := by
  unfold mcsChar
  apply derives_listConj_of_forall
  intro x hx
  rcases List.mem_map.mp hx with ⟨φ, hφlist, rfl⟩
  have hφC : φ ∈ C.carrier := Finset.mem_toList.mp hφlist
  by_cases hφ : φ ∈ Δ
  · simp only [if_pos hφ]
    exact Derives.hyp hφ
  · simp only [if_neg hφ]
    exact hΔ.derives_neg_of_not_mem hφC hφ

public theorem derives_mem_of_mcsChar (C : FiniteClosureSet AtomF AtomP) {Γ : Set F} {Δ : Set F}
    {φ : F} (hφC : φ ∈ C.carrier) (hφ : φ ∈ Δ)
    (h : Derives Γ (mcsChar C Δ)) : Derives Γ φ := by
  have hmem := mem_mcsChar_list C Δ hφC
  have hentry : (if φ ∈ Δ then φ else (φ ⇒ .bot)) = φ := if_pos hφ
  rw [← hentry]
  exact derives_of_mem_listConj hmem h

public theorem derivable_mcsChar_imp (C : FiniteClosureSet AtomF AtomP) {Δ : Set F}
    (hΔ : MaximalConsistentIn C.toClosureSet Δ) {θ : F}
    (h : Derives Δ θ) : Derivable (mcsChar C Δ ⇒ θ) := by
  apply derivable_imp_of_derives_singleton
  refine Derives.rec (Γ := Δ)
    (motive := fun φ _ => Derives ({mcsChar C Δ} : Set F) φ) ?_ ?_ ?_ h
  · intro φ hφ
    exact derives_mem_of_mcsChar C (hΔ.subset_closure hφ) hφ
      (Derives.hyp (by simp))
  · intro φ hd
    exact Derives.axm hd
  · intro φ₁ φ₂ _ _ ihImp ihPhi
    exact Derives.mp ihImp ihPhi

public noncomputable def mcsEnum (C : FiniteClosureSet AtomF AtomP) :
    List {Γ : Set F // MaximalConsistentIn C.toClosureSet Γ} :=
  (C.carrier.powerset.toList).filterMap (fun (s : Finset F) =>
    if h : MaximalConsistentIn C.toClosureSet (s : Set F) then
      some ⟨(s : Set F), h⟩
    else none)

public theorem mem_mcsEnum (C : FiniteClosureSet AtomF AtomP)
    (Γ : {Γ : Set F // MaximalConsistentIn C.toClosureSet Γ}) :
    Γ ∈ mcsEnum C := by
  let s : Finset F := C.carrier.filter (fun φ => φ ∈ Γ.1)
  have hs_pow : s ∈ C.carrier.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hs_list : s ∈ C.carrier.powerset.toList := Finset.mem_toList.mpr hs_pow
  have hset : (s : Set F) = Γ.1 := by
    ext φ
    simp only [Finset.mem_coe, s, Finset.mem_filter]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨Γ.2.subset_closure h, h⟩
  have hMCSI : MaximalConsistentIn C.toClosureSet (s : Set F) := by
    rw [hset]; exact Γ.2
  unfold mcsEnum
  rw [List.mem_filterMap]
  refine ⟨s, hs_list, ?_⟩
  rw [dif_pos hMCSI]
  exact congrArg some (Subtype.ext hset)







public theorem lindenbaumStep_subset_union (C : FiniteClosureSet AtomF AtomP) {ψ : F}
    (hψC : ψ ∈ C.carrier) {T : Set F} :
    lindenbaumStep ψ T ⊆ T ∪ (C.carrier : Set F) := by
  unfold lindenbaumStep
  split_ifs <;> intro x hx <;> rcases hx with rfl | hxT
  · exact Or.inr hψC
  · exact Or.inl hxT
  · exact Or.inr (C.negComp_mem hψC)
  · exact Or.inl hxT

public theorem lindenbaumIterate_subset_union (C : FiniteClosureSet AtomF AtomP) :
    ∀ {L : List F} {T : Set F}, (∀ ψ ∈ L, ψ ∈ C.carrier) →
      lindenbaumIterate L T ⊆ T ∪ (C.carrier : Set F)
  | [], T, _ => by
      intro x hx
      exact Or.inl hx
  | a :: L, T, hL => by
      intro x hx
      have haC : a ∈ C.carrier := hL a (by simp)
      have hLtail : ∀ ψ ∈ L, ψ ∈ C.carrier := fun ψ hψ => hL ψ (by simp [hψ])
      have hx' : x ∈ lindenbaumStep a T ∪ (C.carrier : Set F) :=
        lindenbaumIterate_subset_union C hLtail hx
      rcases hx' with hxstep | hxC
      · rcases lindenbaumStep_subset_union C haC hxstep with hxT | hxC'
        · exact Or.inl hxT
        · exact Or.inr hxC'
      · exact Or.inr hxC

public theorem finite_mcs_with_background (C : FiniteClosureSet AtomF AtomP) {T : Set F}
    (hT : SyntacticallyConsistent T) :
    ∃ D : Set F, MaximalConsistentIn C.toClosureSet D ∧
      SyntacticallyConsistent (T ∪ D) ∧ T ∩ (C.carrier : Set F) ⊆ D := by
  let L : List F := C.carrier.toList
  let S : Set F := lindenbaumIterate L T
  let D : Set F := S ∩ (C.carrier : Set F)
  have hLmem : ∀ ψ ∈ L, ψ ∈ C.carrier := by
    intro ψ hψ
    exact Finset.mem_toList.mp hψ
  have hScons : SyntacticallyConsistent S :=
    lindenbaumIterate_consistent (L := L) (S := T) hT
  have hTsub : T ⊆ S := lindenbaumIterate_initial_subset (L := L) (S := T)
  have hSsub : S ⊆ T ∪ (C.carrier : Set F) :=
    lindenbaumIterate_subset_union C hLmem
  have hDsubC : D ⊆ C.carrier := fun _ hx => hx.2
  have hDcons : SyntacticallyConsistent D := by
    intro hbot
    exact hScons (Derives.mono (fun x hx => hx.1) hbot)
  have hmax : ∀ E : Set F, E ⊆ C.carrier → SyntacticallyConsistent E →
      D ⊆ E → E ⊆ D := by
    intro E hEC hEcons hDE x hxE
    have hxC : x ∈ C.carrier := hEC hxE
    have hxList : x ∈ L := Finset.mem_toList.mpr hxC
    have hdec := lindenbaumIterate_decides (L := L) (S := T) hxList
    rcases hdec with hxS | hnegS
    · exact ⟨hxS, hxC⟩
    · exact False.elim (hEcons (derives_bot_of_mem_negComp_mem hxE
        (hDE ⟨hnegS, C.negComp_mem hxC⟩)))
  refine ⟨D, ⟨hDsubC, hDcons, hmax⟩, ?_, ?_⟩
  · intro hbot
    apply hScons
    refine Derives.mono ?_ hbot
    intro x hx
    rcases hx with hxT | hxD
    · exact hTsub hxT
    · exact hxD.1
  · intro x hx
    exact ⟨hTsub hx.1, hx.2⟩





public theorem derives_finite_support {Γ : Set F} {φ : F} (h : Derives Γ φ) :
    ∃ L : List F, (∀ x ∈ L, x ∈ Γ) ∧ Derives {x : F | x ∈ L} φ := by
  refine Derives.rec (Γ := Γ)
    (motive := fun ψ _ => ∃ L : List F,
      (∀ x ∈ L, x ∈ Γ) ∧ Derives {x : F | x ∈ L} ψ) ?_ ?_ ?_ h
  · intro ψ hψ
    refine ⟨[ψ], ?_, ?_⟩
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact hψ
    · exact Derives.hyp (by simp)
  · intro ψ hd
    exact ⟨[], by simp, Derives.axm hd⟩
  · intro ψ₁ ψ₂ _ _ ih1 ih2
    rcases ih1 with ⟨L1, hL1, hD1⟩
    rcases ih2 with ⟨L2, hL2, hD2⟩
    refine ⟨L1 ++ L2, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hL1 x hx
      · exact hL2 x hx
    · have hsub1 : {x : F | x ∈ L1} ⊆ {x : F | x ∈ L1 ++ L2} := by
        intro x hx
        exact List.mem_append.mpr (Or.inl hx)
      have hsub2 : {x : F | x ∈ L2} ⊆ {x : F | x ∈ L1 ++ L2} := by
        intro x hx
        exact List.mem_append.mpr (Or.inr hx)
      exact Derives.mp (Derives.mono hsub1 hD1) (Derives.mono hsub2 hD2)







section CanonicalHelpers
variable (C : FiniteClosureSet AtomF AtomP)
variable (asTyp : {Γ : Set (DynModalFormula AtomF AtomP)} →
  MaximalConsistentIn C.toClosureSet Γ → Prop)
variable (asTypInv : ∀ {p : AtomP}
  {Γ₁ Γ₂ : {Γ : Set (DynModalFormula AtomF AtomP) //
    MaximalConsistentIn C.toClosureSet Γ}},
  asTyp Γ₁.2 →
    (∀ φ : DynModalFormula AtomF AtomP,
      DynModalFormula.boxProg (.atom p) φ ∈ Γ₁.1 → φ ∈ Γ₂.1) →
  asTyp Γ₂.2)

local notation "M" => canonicalModel C.toClosureSet asTyp asTypInv

public theorem mcs_mem_boxProg_seq {Γ : Set F} (hΓ : MaximalConsistentIn C.toClosureSet Γ)
    {α β : ForcingProg AtomP} {φ : F}
    (h : DynModalFormula.boxProg (α ;; β) φ ∈ Γ) :
    DynModalFormula.boxProg α (DynModalFormula.boxProg β φ) ∈ Γ := by
  have hC : DynModalFormula.boxProg α (DynModalFormula.boxProg β φ) ∈ C.carrier :=
    C.closed_seq (hΓ.subset_closure h)
  apply hΓ.mem_of_derives hC
  exact Derives.mp (derives_iff_mp (Derives.axm (Derivable.pdlComp α β φ))) (Derives.hyp h)

public theorem mcs_mem_boxProg_choice {Γ : Set F} (hΓ : MaximalConsistentIn C.toClosureSet Γ)
    {α β : ForcingProg AtomP} {φ : F}
    (h : DynModalFormula.boxProg (α ⨆ β) φ ∈ Γ) :
    DynModalFormula.boxProg α φ ∈ Γ ∧ DynModalFormula.boxProg β φ ∈ Γ := by
  have hC : DynModalFormula.andDyn (DynModalFormula.boxProg α φ)
      (DynModalFormula.boxProg β φ) ∈ C.carrier :=
    C.closed_choice (hΓ.subset_closure h)
  have hAnd : Derives Γ (DynModalFormula.andDyn (DynModalFormula.boxProg α φ)
      (DynModalFormula.boxProg β φ)) :=
    Derives.mp (derives_iff_mp (Derives.axm (Derivable.pdlChoice α β φ))) (Derives.hyp h)
  have hsub := C.closed_andDyn hC
  exact ⟨hΓ.mem_of_derives hsub.1 (derives_and_left hAnd),
    hΓ.mem_of_derives hsub.2 (derives_and_right hAnd)⟩

public theorem mcs_mem_boxProg_star {Γ : Set F} (hΓ : MaximalConsistentIn C.toClosureSet Γ)
    {α : ForcingProg AtomP} {φ : F}
    (h : DynModalFormula.boxProg α.star φ ∈ Γ) :
    φ ∈ Γ ∧ DynModalFormula.boxProg α (DynModalFormula.boxProg α.star φ) ∈ Γ := by
  have hC : DynModalFormula.andDyn φ
      (DynModalFormula.boxProg α (DynModalFormula.boxProg α.star φ)) ∈ C.carrier :=
    C.closed_star (hΓ.subset_closure h)
  have hAnd : Derives Γ (DynModalFormula.andDyn φ
      (DynModalFormula.boxProg α (DynModalFormula.boxProg α.star φ))) :=
    Derives.mp (derives_iff_mp (Derives.axm (Derivable.pdlUnfold α φ))) (Derives.hyp h)
  have hsub := C.closed_andDyn hC
  exact ⟨hΓ.mem_of_derives hsub.1 (derives_and_left hAnd),
    hΓ.mem_of_derives hsub.2 (derives_and_right hAnd)⟩

/-- Atomic box-introduction for the canonical relation over a finite closure. -/
public theorem canonical_boxProg_atom_intro (p : AtomP) (θ : F)
    (Γ : {Γ : Set F // MaximalConsistentIn C.toClosureSet Γ})
    (h : ∀ Δ : {Δ : Set F // MaximalConsistentIn C.toClosureSet Δ},
      evalProg M (.atom p) Γ Δ → Derives Δ.1 θ) :
    Derives Γ.1 (DynModalFormula.boxProg (.atom p) θ) := by
  let B : Set F := {ψ : F | DynModalFormula.boxProg (.atom p) ψ ∈ Γ.1}
  let T : Set F := B ∪ {ψ : F | ψ = (θ ⇒ .bot)}
  by_cases hcons : SyntacticallyConsistent T
  · obtain ⟨D, hD, hTDcons, hTD⟩ := finite_mcs_with_background C hcons
    let Δ : {Δ : Set F // MaximalConsistentIn C.toClosureSet Δ} := ⟨D, hD⟩
    have hrel : evalProg M (.atom p) Γ Δ := by
      intro ψ hψ
      have hψC : ψ ∈ C.carrier := C.closed_boxProg (Γ.2.subset_closure hψ)
      exact hTD ⟨Or.inl hψ, hψC⟩
    have hDer : Derives D θ := h Δ hrel
    have hBot : Derives (T ∪ D) .bot := by
      have h1 : Derives (T ∪ D) θ :=
        Derives.mono (fun x hx => Or.inr hx) hDer
      have h2 : Derives (T ∪ D) (θ ⇒ .bot) :=
        Derives.hyp (Or.inl (Or.inr rfl))
      exact Derives.mp h2 h1
    exact False.elim (hTDcons hBot)
  · have hTbot : Derives T .bot := by
      by_contra hb
      exact hcons hb
    obtain ⟨L, hLT, hLbot⟩ := derives_finite_support hTbot
    let B0 : Set F := {ψ : F | ψ ∈ L ∧ ψ ≠ (θ ⇒ .bot)}
    have hB0B : B0 ⊆ B := by
      intro ψ hψ
      have hψT : ψ ∈ T := hLT ψ hψ.1
      rcases hψT with hψB | hψEq
      · exact hψB
      · exact False.elim (hψ.2 hψEq)
    have hsub : {x : F | x ∈ L} ⊆ insert (θ ⇒ .bot) B0 := by
      intro x hx
      by_cases hxeq : x = (θ ⇒ .bot)
      · exact Or.inl hxeq
      · exact Or.inr ⟨hx, hxeq⟩
    have hInsBot : Derives (insert (θ ⇒ .bot) B0) .bot :=
      Derives.mono hsub hLbot
    have hDbl : Derives B0 ((θ ⇒ .bot) ⇒ .bot) :=
      derives_imp_of_derives_insert hInsBot
    have hθ : Derives B0 θ :=
      Derives.mp (Derives.axm (Derivable.propTaut (PropTautology.dne θ))) hDbl
    exact Derives.box (α := .atom p) (χ := θ)
      (fun ψ hψ => Derives.hyp (hB0B hψ)) hθ

end CanonicalHelpers







section CanonicalBoxElim
variable (C : FiniteClosureSet AtomF AtomP)
variable (asTyp : {Γ : Set (DynModalFormula AtomF AtomP)} →
  MaximalConsistentIn C.toClosureSet Γ → Prop)
variable (asTypInv : ∀ {p : AtomP}
  {Γ₁ Γ₂ : {Γ : Set (DynModalFormula AtomF AtomP) //
    MaximalConsistentIn C.toClosureSet Γ}},
  asTyp Γ₁.2 →
    (∀ φ : DynModalFormula AtomF AtomP,
      DynModalFormula.boxProg (.atom p) φ ∈ Γ₁.1 → φ ∈ Γ₂.1) →
  asTyp Γ₂.2)

local notation "M" => canonicalModel C.toClosureSet asTyp asTypInv

public theorem canonical_boxProg_elim (α : ForcingProg AtomP) :
    ∀ {φ : F} {Γ Δ : {Γ : Set F // MaximalConsistentIn C.toClosureSet Γ}},
      DynModalFormula.boxProg α φ ∈ Γ.1 → evalProg M α Γ Δ → φ ∈ Δ.1 := by
  induction α with
  | atom p =>
      intro φ Γ Δ hbox hrel
      exact hrel φ hbox
  | seq α β ihα ihβ =>
      intro φ Γ Δ hbox hrel
      rcases hrel with ⟨Ξ, hαrel, hβrel⟩
      have hseq : DynModalFormula.boxProg α (DynModalFormula.boxProg β φ) ∈ Γ.1 :=
        mcs_mem_boxProg_seq C Γ.2 hbox
      have hβmem : DynModalFormula.boxProg β φ ∈ Ξ.1 :=
        ihα (φ := DynModalFormula.boxProg β φ) hseq hαrel
      exact ihβ hβmem hβrel
  | choice α β ihα ihβ =>
      intro φ Γ Δ hbox hrel
      have hboth := mcs_mem_boxProg_choice C Γ.2 hbox
      rcases hrel with hrelα | hrelβ
      · exact ihα hboth.1 hrelα
      · exact ihβ hboth.2 hrelβ
  | «star» α ih =>
      intro φ Γ Δ hbox hrel
      have hstep : ∀ Ξ : {Ξ : Set F // MaximalConsistentIn C.toClosureSet Ξ},
          Relation.ReflTransGen (evalProg M α) Γ Ξ →
            DynModalFormula.boxProg α.star φ ∈ Ξ.1 := by
        intro Ξ hΞ
        refine Relation.ReflTransGen.rec
          (motive := fun Ξ _ => DynModalFormula.boxProg α.star φ ∈ Ξ.1) ?_ ?_ hΞ
        · exact hbox
        · intro b c hbc hstep_b ihb
          have hcomp : DynModalFormula.boxProg α (DynModalFormula.boxProg α.star φ) ∈ b.1 :=
            (mcs_mem_boxProg_star C b.2 ihb).2
          exact ih (φ := DynModalFormula.boxProg α.star φ) hcomp hstep_b
      have hstar_mem : DynModalFormula.boxProg α.star φ ∈ Δ.1 := hstep Δ hrel
      exact (mcs_mem_boxProg_star C Δ.2 hstar_mem).1

end CanonicalBoxElim







public theorem derivable_listOr_imp {θ : F} :
    ∀ {L : List F}, (∀ a : F, a ∈ L → Derivable (a ⇒ θ)) →
      Derivable (listOr L ⇒ θ) := by
  intro L h
  apply derivable_of_derives_empty
  exact derives_listOr_imp (Γ := ∅) (fun a ha => Derives.axm (h a ha))

section CanonicalBoxIntro
variable (C : FiniteClosureSet AtomF AtomP)
variable (asTyp : {Γ : Set (DynModalFormula AtomF AtomP)} →
  MaximalConsistentIn C.toClosureSet Γ → Prop)
variable (asTypInv : ∀ {p : AtomP}
  {Γ₁ Γ₂ : {Γ : Set (DynModalFormula AtomF AtomP) //
    MaximalConsistentIn C.toClosureSet Γ}},
  asTyp Γ₁.2 →
    (∀ φ : DynModalFormula AtomF AtomP,
      DynModalFormula.boxProg (.atom p) φ ∈ Γ₁.1 → φ ∈ Γ₂.1) →
  asTyp Γ₂.2)

local notation "M" => canonicalModel C.toClosureSet asTyp asTypInv

/-- Box introduction for every program and arbitrary formula, over the canonical
model of a finite closure. -/
public theorem canonical_boxProg_intro (α : ForcingProg AtomP) :
    ∀ {θ : F} {Γ : {Γ : Set F // MaximalConsistentIn C.toClosureSet Γ}},
      (∀ Δ : {Δ : Set F // MaximalConsistentIn C.toClosureSet Δ},
        evalProg M α Γ Δ → Derives Δ.1 θ) →
      Derives Γ.1 (DynModalFormula.boxProg α θ) := by
  induction α with
  | atom p =>
      intro θ Γ h
      exact canonical_boxProg_atom_intro C asTyp asTypInv p θ Γ h
  | seq α β ihα ihβ =>
      intro θ Γ h
      have hβ : ∀ Ξ : {Ξ : Set F // MaximalConsistentIn C.toClosureSet Ξ},
          evalProg M α Γ Ξ → Derives Ξ.1 (DynModalFormula.boxProg β θ) := by
        intro Ξ hΞ
        apply ihβ (θ := θ) (Γ := Ξ)
        intro Δ hΔ
        exact h Δ ⟨Ξ, hΞ, hΔ⟩
      have hα : Derives Γ.1 (DynModalFormula.boxProg α (DynModalFormula.boxProg β θ)) :=
        ihα (θ := DynModalFormula.boxProg β θ) (Γ := Γ) hβ
      exact Derives.mp
        (derives_iff_mpr (Derives.axm (Derivable.pdlComp α β θ))) hα
  | choice α β ihα ihβ =>
      intro θ Γ h
      have hα : Derives Γ.1 (DynModalFormula.boxProg α θ) := by
        apply ihα (θ := θ) (Γ := Γ)
        intro Δ hΔ
        exact h Δ (Or.inl hΔ)
      have hβ : Derives Γ.1 (DynModalFormula.boxProg β θ) := by
        apply ihβ (θ := θ) (Γ := Γ)
        intro Δ hΔ
        exact h Δ (Or.inr hΔ)
      have hAnd : Derives Γ.1 (DynModalFormula.andDyn
          (DynModalFormula.boxProg α θ) (DynModalFormula.boxProg β θ)) :=
        derives_and_intro hα hβ
      exact Derives.mp
        (derives_iff_mpr (Derives.axm (Derivable.pdlChoice α β θ))) hAnd
  | «star» α ih =>
      intro θ Γ h
      let Slist : List {Δ : Set F // MaximalConsistentIn C.toClosureSet Δ} :=
        (mcsEnum C).filterMap (fun (Δ : {Δ : Set F // MaximalConsistentIn C.toClosureSet Δ}) =>
          if hΔ : evalProg M α.star Γ Δ then some Δ else none)
      have memS : ∀ Δ : {Δ : Set F // MaximalConsistentIn C.toClosureSet Δ},
          Δ ∈ Slist ↔ evalProg M α.star Γ Δ := by
        intro Δ
        unfold Slist
        rw [List.mem_filterMap]
        constructor
        · rintro ⟨Δ', _, hsome⟩
          by_cases hrel : evalProg M α.star Γ Δ'
          · simp only [dif_pos hrel] at hsome
            injection hsome with hEq
            subst hEq
            exact hrel
          · simp only [dif_neg hrel] at hsome
            cases hsome
        · intro hrel
          refine ⟨Δ, mem_mcsEnum C Δ, ?_⟩
          simp only [dif_pos hrel]
      let chiList : F :=
        listOr (Slist.map (fun Δ : {Δ : Set F // MaximalConsistentIn C.toClosureSet Δ} =>
          mcsChar C Δ.1))
      have hΓS : Γ ∈ Slist := (memS Γ).mpr Relation.ReflTransGen.refl
      have hΓchi : Derives Γ.1 chiList := by
        apply derives_listOr_of_mem
        · exact List.mem_map.mpr ⟨Γ, hΓS, rfl⟩
        · exact derives_mcsChar_of_mcs C Γ.2
      have hStep : ∀ Δ : {Δ : Set F // MaximalConsistentIn C.toClosureSet Δ},
          Δ ∈ Slist → Derives Δ.1 (DynModalFormula.boxProg α chiList) := by
        intro Δ hΔ
        apply ih (θ := chiList) (Γ := Δ)
        intro Ξ hΞ
        have hΞS : Ξ ∈ Slist := by
          apply (memS Ξ).mpr
          exact Relation.ReflTransGen.tail ((memS Δ).mp hΔ) hΞ
        apply derives_listOr_of_mem
        · exact List.mem_map.mpr ⟨Ξ, hΞS, rfl⟩
        · exact derives_mcsChar_of_mcs C Ξ.2
      have hImp : Derivable (chiList ⇒ DynModalFormula.boxProg α chiList) := by
        apply derivable_listOr_imp
        intro a ha
        rcases List.mem_map.mp ha with ⟨Δ, hΔ, rfl⟩
        exact derivable_mcsChar_imp C Δ.2 (hStep Δ hΔ)
      have hNec : Derivable (DynModalFormula.boxProg α.star
          (chiList ⇒ DynModalFormula.boxProg α chiList)) :=
        Derivable.necBox α.star hImp
      have hStarChi : Derives Γ.1 (DynModalFormula.boxProg α.star chiList) := by
        have hAnd : Derives Γ.1 (DynModalFormula.andDyn chiList
            (DynModalFormula.boxProg α.star (chiList ⇒ DynModalFormula.boxProg α chiList))) :=
          derives_and_intro hΓchi (Derives.axm hNec)
        exact Derives.mp (Derives.axm (Derivable.pdlInduction α chiList)) hAnd
      have hImpTheta : Derivable (chiList ⇒ θ) := by
        apply derivable_listOr_imp
        intro a ha
        rcases List.mem_map.mp ha with ⟨Δ, hΔ, rfl⟩
        exact derivable_mcsChar_imp C Δ.2 (h Δ ((memS Δ).mp hΔ))
      have hNecTheta : Derivable (DynModalFormula.boxProg α.star (chiList ⇒ θ)) :=
        Derivable.necBox α.star hImpTheta
      have hK : Derivable (DynModalFormula.boxProg α.star (chiList ⇒ θ) ⇒
          (DynModalFormula.boxProg α.star chiList ⇒
            DynModalFormula.boxProg α.star θ)) :=
        Derivable.boxK α.star chiList θ
      exact Derives.mp (Derives.mp (Derives.axm hK) (Derives.axm hNecTheta)) hStarChi

end CanonicalBoxIntro







section CanonicalTruth
variable (C : FiniteClosureSet AtomF AtomP)
variable (asTyp : {Γ : Set (DynModalFormula AtomF AtomP)} →
  MaximalConsistentIn C.toClosureSet Γ → Prop)
variable (asTypInv : ∀ {p : AtomP}
  {Γ₁ Γ₂ : {Γ : Set (DynModalFormula AtomF AtomP) //
    MaximalConsistentIn C.toClosureSet Γ}},
  asTyp Γ₁.2 →
    (∀ φ : DynModalFormula AtomF AtomP,
      DynModalFormula.boxProg (.atom p) φ ∈ Γ₁.1 → φ ∈ Γ₂.1) →
  asTyp Γ₂.2)

local notation "M" => canonicalModel C.toClosureSet asTyp asTypInv

/-- Truth lemma for the canonical model over a finite closure, for all formulas in
the closure, under the explicit canonical `□_as` hypothesis. -/
public theorem canonical_truth_lemma
    (hBoxAs : ∀ {Γ : {Γ : Set F // MaximalConsistentIn C.toClosureSet Γ}} {ψ : F},
      DynModalFormula.boxAs ψ ∈ C.carrier →
      (DynModalFormula.boxAs ψ ∈ Γ.1 ↔
        ∀ Δ : {Δ : Set F // MaximalConsistentIn C.toClosureSet Δ},
          asTyp Δ.2 → ψ ∈ Δ.1)) :
    ∀ (φ : F), φ ∈ C.carrier → ∀ Γ : {Γ : Set F // MaximalConsistentIn C.toClosureSet Γ},
      Satisfies M Γ φ ↔ φ ∈ Γ.1 := by
  intro φ
  induction φ with
  | atom a =>
      intro _ Γ
      simp [Satisfies, canonicalModel]
  | bot =>
      intro _ Γ
      simp [Satisfies, Γ.2.bot_not_mem]
  | imp ψ χ ihψ ihχ =>
      intro hC Γ
      have hsplit := C.closed_imp hC
      rw [Satisfies, Γ.2.imp_mem_iff hC]
      simp only [ihψ hsplit.1 Γ, ihχ hsplit.2 Γ]
  | andDyn ψ χ ihψ ihχ =>
      intro hC Γ
      have hsplit := C.closed_andDyn hC
      rw [Satisfies, Γ.2.andDyn_mem_iff hC]
      simp only [ihψ hsplit.1 Γ, ihχ hsplit.2 Γ]
  | iffDyn ψ χ ihψ ihχ =>
      intro hC Γ
      have hsplit := C.closed_iffDyn hC
      rw [Satisfies, Γ.2.iffDyn_mem_iff hC]
      simp only [ihψ hsplit.1 Γ, ihχ hsplit.2 Γ]
  | boxProg α ψ ih =>
      intro hC Γ
      have hψC := C.closed_boxProg hC
      constructor
      · intro hsat
        by_contra hnot
        apply hnot
        apply Γ.2.mem_of_derives hC
        apply canonical_boxProg_intro C asTyp asTypInv α
        intro Δ hrel
        exact Derives.hyp ((ih hψC Δ).mp (hsat Δ hrel))
      · intro hbox Δ hrel
        exact (ih hψC Δ).mpr
          (canonical_boxProg_elim C asTyp asTypInv α hbox hrel)
  | boxAs ψ ih =>
      intro hC Γ
      have hψC := C.closed_boxAs hC
      have hRHS : (∀ Δ : {Δ : Set F // MaximalConsistentIn C.toClosureSet Δ},
          asTyp Δ.2 → Satisfies M Δ ψ) ↔
          (∀ Δ : {Δ : Set F // MaximalConsistentIn C.toClosureSet Δ},
            asTyp Δ.2 → ψ ∈ Δ.1) := by
        constructor
        · intro H Δ htyp
          exact (ih hψC Δ).mp (H Δ htyp)
        · intro H Δ htyp
          exact (ih hψC Δ).mpr (H Δ htyp)
      rw [Satisfies]
      change (∀ Δ : {Δ : Set F // MaximalConsistentIn C.toClosureSet Δ},
          asTyp Δ.2 → Satisfies M Δ ψ) ↔ DynModalFormula.boxAs ψ ∈ Γ.1
      rw [hRHS]
      exact (hBoxAs (Γ := Γ) hC).symm

end CanonicalTruth







section CanonicalCompletenessFinal
variable (C : FiniteClosureSet AtomF AtomP)
variable (asTyp : {Γ : Set (DynModalFormula AtomF AtomP)} →
  MaximalConsistentIn C.toClosureSet Γ → Prop)
variable (asTypInv : ∀ {p : AtomP}
  {Γ₁ Γ₂ : {Γ : Set (DynModalFormula AtomF AtomP) //
    MaximalConsistentIn C.toClosureSet Γ}},
  asTyp Γ₁.2 →
    (∀ φ : DynModalFormula AtomF AtomP,
      DynModalFormula.boxProg (.atom p) φ ∈ Γ₁.1 → φ ∈ Γ₂.1) →
  asTyp Γ₂.2)

/-- Completeness from the canonical truth lemma for a finite closure: any formula in
the closure valid on the canonical model is derivable. -/
public theorem complete_of_finite_closure
    (hBoxAs : ∀ {Γ : {Γ : Set F // MaximalConsistentIn C.toClosureSet Γ}} {ψ : F},
      DynModalFormula.boxAs ψ ∈ C.carrier →
      (DynModalFormula.boxAs ψ ∈ Γ.1 ↔
        ∀ Δ : {Δ : Set F // MaximalConsistentIn C.toClosureSet Δ},
          asTyp Δ.2 → ψ ∈ Δ.1))
    {φ : F} (hφC : φ ∈ C.carrier)
    (hValid : ValidOn (canonicalModel C.toClosureSet asTyp asTypInv) φ) :
    Derivable φ := by
  apply complete_mcs_of_finite_closure C hφC
  intro Γ
  exact (canonical_truth_lemma C asTyp asTypInv hBoxAs φ hφC Γ).mp (hValid Γ)

end CanonicalCompletenessFinal

/-- Completeness for the finite Fischer–Ladner closure of a single formula, under
the explicit canonical `□_as` hypothesis. -/
public theorem flClosure_complete (φ : F)
    (asTyp : {Γ : Set (DynModalFormula AtomF AtomP)} →
      MaximalConsistentIn (flClosure φ).toClosureSet Γ → Prop)
    (asTypInv : ∀ {p : AtomP}
      {Γ₁ Γ₂ : {Γ : Set (DynModalFormula AtomF AtomP) //
        MaximalConsistentIn (flClosure φ).toClosureSet Γ}},
      asTyp Γ₁.2 →
        (∀ ψ : DynModalFormula AtomF AtomP,
          DynModalFormula.boxProg (.atom p) ψ ∈ Γ₁.1 → ψ ∈ Γ₂.1) →
      asTyp Γ₂.2)
    (hBoxAs : ∀ {Γ : {Γ : Set F // MaximalConsistentIn (flClosure φ).toClosureSet Γ}} {ψ : F},
      DynModalFormula.boxAs ψ ∈ (flClosure φ).carrier →
      (DynModalFormula.boxAs ψ ∈ Γ.1 ↔
        ∀ Δ : {Δ : Set F // MaximalConsistentIn (flClosure φ).toClosureSet Δ},
          asTyp Δ.2 → ψ ∈ Δ.1))
    (hValid : ValidOn
      (canonicalModel (flClosure φ).toClosureSet asTyp asTypInv) φ) :
    Derivable φ :=
  complete_of_finite_closure (flClosure φ) asTyp asTypInv hBoxAs
    (flClosure_mem_self φ) hValid


end FiniteTruthLemma

end FiniteCanonicalCompleteness
-- END SEC13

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

/-- Imbeds a qualitative dynamic-modal formula into the quantitative language,
preserving all qualitative constructors. -/
public def embedFormula {AtomF AtomP : Type u} :
    DynModalFormula AtomF AtomP → QuantModalFormula AtomF AtomP
  | .atom a => .atom a
  | .bot => .bot
  | .imp φ ψ => .imp (embedFormula φ) (embedFormula ψ)
  | .andDyn φ ψ => .andDyn (embedFormula φ) (embedFormula ψ)
  | .iffDyn φ ψ => .iffDyn (embedFormula φ) (embedFormula ψ)
  | .boxProg α φ => .boxProg α (embedFormula φ)
  | .boxAs φ => .boxAs (embedFormula φ)

/-- The embedding preserves qualitative satisfaction at every world. -/
public theorem quantSatisfies_embedFormula {State AtomF AtomP : Type u}
    [MeasurableSpace State] (M : KripkeForcingModel State AtomF AtomP) (μ : Measure State) :
    ∀ (φ : DynModalFormula AtomF AtomP) (w : State),
      QuantSatisfies M μ w (embedFormula φ) ↔ Satisfies M w φ := by
  intro φ
  induction φ with
  | atom a =>
      intro w
      simp [embedFormula, QuantSatisfies, Satisfies]
  | bot =>
      intro w
      simp [embedFormula, QuantSatisfies, Satisfies]
  | imp φ ψ ihφ ihψ =>
      intro w
      simp only [embedFormula, QuantSatisfies, Satisfies, ihφ w, ihψ w]
  | andDyn φ ψ ihφ ihψ =>
      intro w
      simp only [embedFormula, QuantSatisfies, Satisfies, ihφ w, ihψ w]
  | iffDyn φ ψ ihφ ihψ =>
      intro w
      simp only [embedFormula, QuantSatisfies, Satisfies, ihφ w, ihψ w]
      constructor
      · intro h
        exact ⟨h.1, h.2⟩
      · intro h
        exact ⟨h.mp, h.mpr⟩
  | boxProg α φ ih =>
      intro w
      simp only [embedFormula, QuantSatisfies, Satisfies]
      constructor
      · intro h v hv
        exact (ih v).mp (h v hv)
      · intro h v hv
        exact (ih v).mpr (h v hv)
  | boxAs φ ih =>
      intro w
      simp only [embedFormula, QuantSatisfies, Satisfies]
      constructor
      · intro h v hv
        exact (ih v).mp (h v hv)
      · intro h v hv
        exact (ih v).mpr (h v hv)

/-- Satisfaction sets are preserved by `embedFormula`. -/
public theorem satSet_embedFormula {State AtomF AtomP : Type u}
    [MeasurableSpace State] (M : KripkeForcingModel State AtomF AtomP) (μ : Measure State)
    (φ : DynModalFormula AtomF AtomP) :
    satSet M μ (embedFormula φ) = {v : State | Satisfies M v φ} := by
  ext v
  exact quantSatisfies_embedFormula M μ φ v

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

/-- **Monotonia nelle formule per `□_{>p}`**: se `φ → ψ` vale ovunque, allora
    `□_{>p} φ` implica `□_{>p} ψ`. -/
theorem boxGt_mono_formula {State AtomF AtomP : Type u} [MeasurableSpace State]
    (M : KripkeForcingModel State AtomF AtomP) (μ : Measure State)
    (p : ℝ) {φ ψ : QuantModalFormula AtomF AtomP}
    (hImpAll : ∀ v : State, QuantSatisfies M μ v φ → QuantSatisfies M μ v ψ)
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
    (φ : QuantModalFormula AtomF AtomP) {p : ℝ} (hp1 : p < 1)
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
    se `satSet M μ φCH` ha legge 0–1 ergodica e `p < 1`, l'equivalenza
    `□_{>p} φCH ↔ □_{≥1} φCH` vale in ogni stato `w`. -/
public theorem chModal_boxGt_iff_boxGe1_of_zero_one {State : Type u}
    [MeasurableSpace State]
    (M : KripkeForcingModel State DeltaModalDynamic.CHModal.CHModalAtom
      DeltaModalDynamic.CHModal.ForcingAtom)
    (μ : Measure State) [IsProbabilityMeasure μ]
    (φCH : QuantModalFormula DeltaModalDynamic.CHModal.CHModalAtom
      DeltaModalDynamic.CHModal.ForcingAtom)
    {p : ℝ} (hp1 : p < 1)
    (hZeroOne : μ (satSet M μ φCH) = 0 ∨ μ (satSet M μ φCH) = 1) (w : State) :
    QuantSatisfies M μ w (.boxGt p φCH) ↔ QuantSatisfies M μ w (.boxGe 1 φCH) :=
  (ergodic_zero_one_collapse_boxGt_boxGe1 M μ φCH hp1 hZeroOne w).1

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

/-- Quantitative synthesis from a `Π¹₂` specification: when the specification is
realizable and carries a real threshold `p`, it returns the compiled forcing program
together with the quantitative threshold formula `□_{>p} (embedFormula spec.target)`. -/
public def synthesizeQuantitativeForcing {AtomF AtomP : Type u}
    (spec : Pi12Spec AtomF AtomP) :
    Option (ForcingProg AtomP × QuantModalFormula AtomF AtomP) :=
  match spec.quantThreshold with
  | some p =>
      if spec.realizable then
        some (compileSpecProg spec.baseProg spec.altProg spec.thresholdSteps spec.useStar,
          QuantModalFormula.boxGt p (embedFormula spec.target))
      else none
  | none => none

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

/-- **Soundness of quantitative synthesis**: if `synthesizeQuantitativeForcing spec`
returns `(prog, qForm)`, and the measure of the target set exceeds `ENNReal.ofReal p`
for the threshold `p` stored in `spec.quantThreshold`, then `qForm` holds at every
world in the measured model `(M, μ)`. This connects the `quantThreshold` field directly
to the quantitative component of `synthesis_soundness_quantitative`. -/
public theorem synthesizeQuantitativeForcing_sound {State AtomF AtomP : Type u}
    [MeasurableSpace State] (M : KripkeForcingModel State AtomF AtomP) (μ : Measure State)
    (spec : Pi12Spec AtomF AtomP) {prog : ForcingProg AtomP}
    {qForm : QuantModalFormula AtomF AtomP} {p : ℝ}
    (hSynth : synthesizeQuantitativeForcing spec = some (prog, qForm))
    (hThresh : spec.quantThreshold = some p)
    (hProb : ENNReal.ofReal p < μ {v : State | Satisfies M v spec.target})
    (w : State) :
    QuantSatisfies M μ w qForm := by
  unfold synthesizeQuantitativeForcing at hSynth
  rw [hThresh] at hSynth
  split_ifs at hSynth with hReal
  · simp only [Option.some.injEq, Prod.mk.injEq] at hSynth
    rw [← hSynth.2, quantSatisfies_boxGt_iff, satSet_embedFormula]
    exact hProb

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
    ogni teorema derivabile in `QuantDerivable` è valido in ogni stato `w` su `(M, μ)`
    quando `IsProbabilityMeasure μ`. -/
theorem quant_soundness {State AtomF AtomP : Type u} [MeasurableSpace State]
    (M : KripkeForcingModel State AtomF AtomP) (μ : Measure State)
    [IsProbabilityMeasure μ]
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
