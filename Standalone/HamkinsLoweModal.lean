/-
Copyright (c) 2026 Luca Di Mauro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Di Mauro
-/
module

public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.SetNotationForOrder
import Mathlib.Tactic
import Mathlib.Order.Zorn

/-!
# Modal core of the modal logic of forcing (S4.2)

This standalone module formalizes the modal-combinatorial core of Hamkins and Löwe's
*The modal logic of forcing* (2008): the normal modal logic S4.2, its finite canonical
model and finite-model completeness, and the structural theory of buttons, switches and
ratchets in S4.2 frames.  It has no project dependencies: all imports are standard
Mathlib4 modules.

The literal box-unboxing relation on raw finite-closure relative maximal consistent
sets is not in general transitive (a proof would need a formula such as `□□ψ` outside
the chosen finite closure).  Accordingly, the canonical relation is developed on full
maximal consistent sets, and finite completeness is obtained by a rooted finite
filtration through the subformula closure. -/

public section

namespace HamkinsLoweModal

universe u


/-! ## Syntax -/

/-- Propositional modal formulas over a type of atoms `α`. -/
public inductive ModalFormula (α : Type u) : Type u where
  | var : α → ModalFormula α
  | bot : ModalFormula α
  | imp : ModalFormula α → ModalFormula α → ModalFormula α
  | box : ModalFormula α → ModalFormula α
  deriving DecidableEq, Repr

noncomputable local instance decEqModalFormula (α : Type u) : DecidableEq (ModalFormula α) :=
  Classical.decEq (ModalFormula α)

infixr:25 " ⇒ " => ModalFormula.imp

namespace ModalFormula

variable {α : Type u}

/-- Top. -/
public def top : ModalFormula α := .imp .bot .bot

/-- Negation. -/
public def neg (φ : ModalFormula α) : ModalFormula α := .imp φ .bot

/-- Diamond, the dual of box: `◇φ := ¬□¬φ`. -/
public def dia (φ : ModalFormula α) : ModalFormula α :=
  neg (box (neg φ))

/-- Conjunction, encoded by implication and falsity. -/
public def and (φ ψ : ModalFormula α) : ModalFormula α :=
  neg (φ ⇒ neg ψ)

/-- Disjunction, encoded by implication and falsity. -/
public def or (φ ψ : ModalFormula α) : ModalFormula α :=
  neg φ ⇒ ψ

/-- Biconditional, encoded by conjunction of implications. -/
public def iff (φ ψ : ModalFormula α) : ModalFormula α :=
  and (φ ⇒ ψ) (ψ ⇒ φ)

end ModalFormula

/-- Root-level aliases for the modal abbreviations. -/
public abbrev box {α : Type u} (φ : ModalFormula α) : ModalFormula α :=
  ModalFormula.box φ

public abbrev neg {α : Type u} (φ : ModalFormula α) : ModalFormula α :=
  ModalFormula.neg φ

public abbrev dia {α : Type u} (φ : ModalFormula α) : ModalFormula α :=
  ModalFormula.dia φ

public abbrev top {α : Type u} : ModalFormula α :=
  ModalFormula.top

/-! ## Kripke frames and satisfaction -/

/-- A Kripke frame with a valuation: `R` is accessibility and `V` is the atomic valuation. -/
public structure ModalFrame (W : Type u) (α : Type u) : Type (u + 1) where
  R : W → W → Prop
  V : α → W → Prop

/-- Satisfaction of a modal formula at a world of a Kripke frame. -/
public def Satisfies {W α : Type u} (F : ModalFrame W α) (w : W) :
    ModalFormula α → Prop
  | .var a => F.V a w
  | .bot => False
  | .imp φ ψ => Satisfies F w φ → Satisfies F w ψ
  | .box φ => ∀ v : W, F.R w v → Satisfies F v φ

/-- Diamond is the classical existential modality. -/
public theorem satisfies_dia_iff {W α : Type u} (F : ModalFrame W α) (w : W)
    (φ : ModalFormula α) :
    Satisfies F w (ModalFormula.dia φ) ↔ ∃ v : W, F.R w v ∧ Satisfies F v φ := by
  classical
  unfold ModalFormula.dia ModalFormula.neg
  simp only [Satisfies]
  constructor
  · intro h
    by_contra hnex
    apply h
    intro v hv hP
    exact hnex ⟨v, hv, hP⟩
  · rintro ⟨v, hv, hP⟩ h
    exact h v hv hP

/-- Frame properties defining S4.2. -/
public def IsReflexive {W α : Type u} (F : ModalFrame W α) : Prop :=
  ∀ w : W, F.R w w

public def IsTransitive {W α : Type u} (F : ModalFrame W α) : Prop :=
  ∀ w u v : W, F.R w u → F.R u v → F.R w v

public def IsDirected {W α : Type u} (F : ModalFrame W α) : Prop :=
  ∀ w u v : W, F.R w u → F.R w v → ∃ z : W, F.R u z ∧ F.R v z

/-- The class of reflexive, transitive, directed frames, i.e. S4.2 frames. -/
public structure IsS42Frame {W α : Type u} (F : ModalFrame W α) : Prop where
  refl : IsReflexive F
  trans : IsTransitive F
  directed : IsDirected F

/-! ## Propositional tautologies and the Hilbert calculus S4.2 -/

/-- Semantic evaluation of a formula as a propositional tautology: variables and boxed
formulas are treated as propositional atoms, while implication and bottom are classical. -/
public def evalTaut {α : Type u} (v : ModalFormula α → Prop) :
    ModalFormula α → Prop
  | .var a => v (.var a)
  | .bot => False
  | .imp φ ψ => evalTaut v φ → evalTaut v ψ
  | .box φ => v (.box φ)

/-- A formula is a propositional tautology when it is true under every assignment to its
propositional atoms (variables and boxed subformulas). -/
public def PropTautology {α : Type u} (φ : ModalFormula α) : Prop :=
  ∀ v : ModalFormula α → Prop, evalTaut v φ

/-- The Hilbert calculus S4.2: classical tautologies, modus ponens, the K schema and
necessitation for `□`, the T and 4 axioms, and the convergence/Geach axiom `.2`
`◇□φ → □◇φ`. -/
public inductive S42Derivable {α : Type u} : ModalFormula α → Prop where
  | propTaut {φ : ModalFormula α} : PropTautology φ → S42Derivable φ
  | mp {φ ψ : ModalFormula α} :
      S42Derivable (φ ⇒ ψ) → S42Derivable φ → S42Derivable ψ
  | boxK (φ ψ : ModalFormula α) :
      S42Derivable (ModalFormula.box (φ ⇒ ψ) ⇒
        (ModalFormula.box φ ⇒ ModalFormula.box ψ))
  | nec {φ : ModalFormula α} :
      S42Derivable φ → S42Derivable (ModalFormula.box φ)
  | axT (φ : ModalFormula α) :
      S42Derivable (ModalFormula.box φ ⇒ φ)
  | ax4 (φ : ModalFormula α) :
      S42Derivable (ModalFormula.box φ ⇒ ModalFormula.box (ModalFormula.box φ))
  | ax2 (φ : ModalFormula α) :
      S42Derivable (ModalFormula.dia (ModalFormula.box φ) ⇒
        ModalFormula.box (ModalFormula.dia φ))

/-- Derivability from a set of hypotheses `Γ`. -/
public inductive Derives {α : Type u} (Γ : Set (ModalFormula α)) :
    ModalFormula α → Prop where
  | hyp {φ : ModalFormula α} : φ ∈ Γ → Derives Γ φ
  | axm {φ : ModalFormula α} : S42Derivable φ → Derives Γ φ
  | mp {φ ψ : ModalFormula α} :
      Derives Γ (φ ⇒ ψ) → Derives Γ φ → Derives Γ ψ

/-- Syntactic consistency: `Γ` does not derive `⊥`. -/
public def SyntacticallyConsistent {α : Type u} (Γ : Set (ModalFormula α)) : Prop :=
  ¬ Derives Γ .bot

/-! ## Basic classical derivations -/

public theorem propTaut_ax1 {α : Type u} (φ ψ : ModalFormula α) :
    PropTautology (φ ⇒ (ψ ⇒ φ)) := by
  intro v hφ hψ
  exact hφ

public theorem propTaut_ax2 {α : Type u} (φ ψ χ : ModalFormula α) :
    PropTautology ((φ ⇒ (ψ ⇒ χ)) ⇒ ((φ ⇒ ψ) ⇒ (φ ⇒ χ))) := by
  intro v h1 h2 hφ
  exact h1 hφ (h2 hφ)

public theorem propTaut_dne {α : Type u} (φ : ModalFormula α) :
    PropTautology (((φ ⇒ .bot) ⇒ .bot) ⇒ φ) := by
  intro v h
  by_contra hφ
  exact h hφ

public theorem derivable_imp_self {α : Type u} (φ : ModalFormula α) :
    S42Derivable (φ ⇒ φ) := by
  have h1 : S42Derivable ((φ ⇒ ((φ ⇒ φ) ⇒ φ)) ⇒
      ((φ ⇒ (φ ⇒ φ)) ⇒ (φ ⇒ φ))) :=
    S42Derivable.propTaut (propTaut_ax2 φ (φ ⇒ φ) φ)
  have h2 : S42Derivable (φ ⇒ ((φ ⇒ φ) ⇒ φ)) :=
    S42Derivable.propTaut (propTaut_ax1 φ (φ ⇒ φ))
  have h3 : S42Derivable ((φ ⇒ (φ ⇒ φ)) ⇒ (φ ⇒ φ)) :=
    S42Derivable.mp h1 h2
  have h4 : S42Derivable (φ ⇒ (φ ⇒ φ)) :=
    S42Derivable.propTaut (propTaut_ax1 φ φ)
  exact S42Derivable.mp h3 h4

public theorem derivable_bot_imp {α : Type u} (φ : ModalFormula α) :
    S42Derivable (.bot ⇒ φ) :=
  S42Derivable.propTaut (by intro v; simp [evalTaut])

public theorem Derives.mono {α : Type u} {Γ Δ : Set (ModalFormula α)}
    (h : Γ ⊆ Δ) {φ : ModalFormula α} (d : Derives Γ φ) : Derives Δ φ := by
  induction d with
  | hyp hφ => exact Derives.hyp (h hφ)
  | axm hd => exact Derives.axm hd
  | mp _ _ ihImp ihPhi => exact Derives.mp ihImp ihPhi

public theorem derives_imp_of_derives_insert {α : Type u}
    {Γ : Set (ModalFormula α)} {ψ : ModalFormula α} :
    ∀ {φ : ModalFormula α}, Derives (insert ψ Γ) φ → Derives Γ (ψ ⇒ φ) := by
  intro φ h
  refine Derives.rec (Γ := insert ψ Γ) (motive := fun φ _ => Derives Γ (ψ ⇒ φ))
    ?_ ?_ ?_ h
  · intro φ hφ
    rcases hφ with hEq | hmem
    · rw [hEq]
      exact Derives.axm (derivable_imp_self ψ)
    · exact Derives.mp (Derives.axm (S42Derivable.propTaut (propTaut_ax1 φ ψ)))
        (Derives.hyp hmem)
  · intro φ hd
    exact Derives.mp (Derives.axm (S42Derivable.propTaut (propTaut_ax1 φ ψ)))
      (Derives.axm hd)
  · intro φ₁ φ₂ hImp hPhi ihImp ihPhi
    exact Derives.mp
      (Derives.mp (Derives.axm (S42Derivable.propTaut (propTaut_ax2 ψ φ₁ φ₂))) ihImp)
      ihPhi

public theorem derivable_of_derives_empty {α : Type u} {φ : ModalFormula α}
    (h : Derives (∅ : Set (ModalFormula α)) φ) : S42Derivable φ := by
  induction h with
  | hyp hφ => exact absurd hφ (by simp)
  | axm hd => exact hd
  | mp _ _ ihImp ihPhi => exact S42Derivable.mp ihImp ihPhi

public theorem derives_bot_elim {α : Type u} {Γ : Set (ModalFormula α)}
    {φ : ModalFormula α} (hbot : Derives Γ .bot) : Derives Γ φ :=
  Derives.mp (Derives.axm (derivable_bot_imp φ)) hbot

/-- Distribution of `□` over derivability from a set of hypotheses. -/
public theorem Derives.box {α : Type u} {Γ S : Set (ModalFormula α)}
    {χ : ModalFormula α}
    (hS : ∀ ψ : ModalFormula α, ψ ∈ S → Derives Γ (ModalFormula.box ψ))
    (h : Derives S χ) : Derives Γ (ModalFormula.box χ) := by
  induction h with
  | hyp hψ => exact hS _ hψ
  | axm hd => exact Derives.axm (S42Derivable.nec hd)
  | mp hImp hPhi ihImp ihPhi =>
      rename_i φ₁ φ₂
      exact Derives.mp
        (Derives.mp (Derives.axm (S42Derivable.boxK φ₁ φ₂)) ihImp) ihPhi

public theorem derives_of_derives_insert {α : Type u}
    {Γ : Set (ModalFormula α)} {ψ φ : ModalFormula α}
    (h : Derives Γ (ψ ⇒ φ)) : Derives (insert ψ Γ) φ :=
  Derives.mp (Derives.mono (by intro x hx; exact Or.inr hx) h)
    (Derives.hyp (by simp))

public theorem derivable_double_neg_intro {α : Type u} (φ : ModalFormula α) :
    S42Derivable (φ ⇒ ModalFormula.neg (ModalFormula.neg φ)) := by
  have hmemNeg : ModalFormula.neg φ ∈
      insert (ModalFormula.neg φ) (insert φ (∅ : Set (ModalFormula α))) := by simp
  have hmemφ : φ ∈ insert (ModalFormula.neg φ) (insert φ (∅ : Set (ModalFormula α))) := by simp
  have hBot : Derives (insert (ModalFormula.neg φ) (insert φ (∅ : Set (ModalFormula α)))) .bot :=
    Derives.mp (Derives.hyp hmemNeg) (Derives.hyp hmemφ)
  have h1 : Derives (insert φ (∅ : Set (ModalFormula α)))
      (ModalFormula.neg (ModalFormula.neg φ)) :=
    derives_imp_of_derives_insert hBot
  have h2 : Derives (∅ : Set (ModalFormula α))
      (φ ⇒ ModalFormula.neg (ModalFormula.neg φ)) :=
    derives_imp_of_derives_insert h1
  exact derivable_of_derives_empty h2

public theorem derivable_neg_neg_imp {α : Type u} (φ : ModalFormula α) :
    S42Derivable (((φ ⇒ .bot) ⇒ .bot) ⇒ φ) :=
  S42Derivable.propTaut (propTaut_dne φ)

/-! ## Soundness of S4.2 -/

public theorem propTautology_sound {W α : Type u} (F : ModalFrame W α)
    {φ : ModalFormula α} (h : PropTautology φ) : ∀ w : W, Satisfies F w φ := by
  intro w
  let v : ModalFormula α → Prop := fun ψ => Satisfies F w ψ
  have hφ : evalTaut v φ := h v
  -- For atoms and boxed formulas, `evalTaut v` agrees with `Satisfies`; structural induction.
  have agree : ∀ ψ : ModalFormula α, evalTaut v ψ ↔ Satisfies F w ψ := by
    intro ψ
    induction ψ with
    | var a => simp [evalTaut, v, Satisfies]
    | bot => simp [evalTaut, Satisfies]
    | imp φ ψ ihφ ihψ => simp [evalTaut, Satisfies, ihφ, ihψ]
    | box φ ih => simp [evalTaut, v, Satisfies]
  exact (agree φ).mp hφ

public theorem s42_soundness {W α : Type u} (F : ModalFrame W α)
    (hF : IsS42Frame F) {φ : ModalFormula α} (h : S42Derivable φ) :
    ∀ w : W, Satisfies F w φ := by
  induction h with
  | propTaut ht => exact propTautology_sound F ht
  | mp _ _ ihImp ihPhi =>
      intro w
      exact ihImp w (ihPhi w)
  | boxK φ ψ =>
      intro w hImp hPhi v hv
      exact hImp v hv (hPhi v hv)
  | nec _ ih =>
      intro w v hv
      exact ih v
  | axT φ =>
      intro w hbox
      exact hbox w (hF.refl w)
  | ax4 φ =>
      intro w hbox v hv u hu
      exact hbox u (hF.trans w v u hv hu)
  | ax2 φ =>
      intro w hDiaBox
      rcases (satisfies_dia_iff F w (ModalFormula.box φ)).mp hDiaBox with
        ⟨v, hwv, hBox⟩
      intro u hwu
      rcases hF.directed w v u hwv hwu with ⟨z, hvz, huz⟩
      exact (satisfies_dia_iff F u φ).mpr ⟨z, huz, hBox z hvz⟩

public theorem derives_sound {W α : Type u} (F : ModalFrame W α)
    (hF : IsS42Frame F) {Γ : Set (ModalFormula α)} {w : W}
    (hΓ : ∀ ψ, ψ ∈ Γ → Satisfies F w ψ) {φ : ModalFormula α}
    (h : Derives Γ φ) : Satisfies F w φ := by
  induction h with
  | hyp hφ => exact hΓ _ hφ
  | axm hd => exact s42_soundness F hF hd w
  | mp _ _ ihImp ihPhi => exact ihImp ihPhi

/-! ## Buttons, switches, and ratchets -/

/-- A button in a frame: from every world some successor is a universal `φ`-world. -/
public def IsButton {W α : Type u} (F : ModalFrame W α) (φ : ModalFormula α) : Prop :=
  ∀ w : W, Satisfies F w (ModalFormula.dia (ModalFormula.box φ))

/-- A switch: in every extension both `φ` and `¬φ` remain possible. -/
public def IsSwitch {W α : Type u} (F : ModalFrame W α) (φ : ModalFormula α) : Prop :=
  ∀ w : W,
    Satisfies F w (ModalFormula.box (ModalFormula.dia φ)) ∧
    Satisfies F w (ModalFormula.box (ModalFormula.dia (ModalFormula.neg φ)))

/-- An infinite ratchet: every entry is a button, later entries imply earlier ones,
and an entry which is false can be made true without yet making the next entry
true. This is the sequence form of the Hamkins--Löwe ratchet conditions. -/
public def IsRatchet {W α : Type u} (F : ModalFrame W α)
    (b : ℕ → ModalFormula α) : Prop :=
  (∀ n : ℕ, IsButton F (b n)) ∧
    (∀ m n : ℕ, m ≤ n → ∀ w : W,
      Satisfies F w (ModalFormula.imp (b n) (b m))) ∧
    (∀ n : ℕ, ∀ w : W, ¬ Satisfies F w (b n) →
      ∃ v : W, F.R w v ∧ Satisfies F v (b n) ∧
        ¬ Satisfies F v (b (n + 1)))

/-- Truth of a pushed button persists along a transitive accessibility relation. -/
public theorem box_persistent_of_transitive {W α : Type u} (F : ModalFrame W α)
    {φ : ModalFormula α} (hR : IsTransitive F) {w v : W}
    (hwv : F.R w v) (hpushed : Satisfies F w (ModalFormula.box φ)) :
    Satisfies F v (ModalFormula.box φ) := by
  intro z hvz
  exact hpushed z (hR w v z hwv hvz)

/-- Once a button is pushed, it stays pushed in every accessible world. -/
public theorem button_permanence {W α : Type u} (F : ModalFrame W α)
    {φ : ModalFormula α} (hR : IsTransitive F) (_hbutton : IsButton F φ) :
    ∀ w v : W, F.R w v → Satisfies F w (ModalFormula.box φ) →
      Satisfies F v (ModalFormula.box φ) := by
  intro w v hwv hpushed
  exact box_persistent_of_transitive F hR hwv hpushed

/-- Formula-shaped version of `button_permanence`. -/
public theorem button_permanence_formula {W α : Type u} (F : ModalFrame W α)
    {φ : ModalFormula α} (hR : IsTransitive F) (w : W) :
    Satisfies F w (ModalFormula.imp (ModalFormula.box φ)
      (ModalFormula.box (ModalFormula.box φ))) := by
  intro hpushed v hwv
  exact box_persistent_of_transitive F hR hwv hpushed

/-- In an S4.2 frame a pressed button remains pressed (`□φ → □□φ`). -/
public theorem button_permanence_box {W α : Type u} (F : ModalFrame W α)
    (hF : IsS42Frame F) {φ : ModalFormula α} {w : W}
    (h : Satisfies F w (ModalFormula.box φ)) :
    Satisfies F w (ModalFormula.box (ModalFormula.box φ)) := by
  intro v hv u hu
  exact h u (hF.trans w v u hv hu)

/-- No switch can be a button (nor can the negation of a switch be a button), provided
every world has at least one successor. -/
public theorem switch_not_button {W α : Type u} [Nonempty W] (F : ModalFrame W α)
    {φ : ModalFormula α} (hSw : IsSwitch F φ)
    (_hSer : ∀ w : W, ∃ v : W, F.R w v) :
    ¬ IsButton F φ ∧ ¬ IsButton F (ModalFormula.neg φ) := by
  classical
  let w0 : W := Classical.choice inferInstance
  constructor
  · intro hBtn
    rcases (satisfies_dia_iff F w0 (ModalFormula.box φ)).mp (hBtn w0) with
      ⟨v, hv, hBox⟩
    have hDiaNot : Satisfies F v (ModalFormula.dia (ModalFormula.neg φ)) :=
      (hSw w0).2 v hv
    rcases (satisfies_dia_iff F v (ModalFormula.neg φ)).mp hDiaNot with
      ⟨z, hvz, hnotφz⟩
    exact hnotφz (hBox z hvz)
  · intro hBtn
    rcases (satisfies_dia_iff F w0
        (ModalFormula.box (ModalFormula.neg φ))).mp (hBtn w0) with
      ⟨v, hv, hBoxNeg⟩
    have hDia : Satisfies F v (ModalFormula.dia φ) := (hSw w0).1 v hv
    rcases (satisfies_dia_iff F v φ).mp hDia with ⟨z, hvz, hφz⟩
    exact (hBoxNeg z hvz) hφz

/-! ## Two-world switch realization for CH -/

/-- The two states of the explicit CH switch frame. -/
public inductive CHState : Type
  | w_CH
  | w_notCH
  deriving DecidableEq, Repr

public instance CHState.instFintype : Fintype CHState where
  elems := {CHState.w_CH, CHState.w_notCH}
  complete := by intro x; cases x <;> simp

/-- The two-world frame in which `CH` is true at `w_CH` and false at `w_notCH`; the
accessibility relation is universal. -/
public abbrev w_CH : CHState := CHState.w_CH

public abbrev w_notCH : CHState := CHState.w_notCH

public def CHSwitchFrame : ModalFrame CHState Unit where
  R := fun _ _ => True
  V := fun _ w => w = w_CH

public theorem CHSwitchFrame_isS42 : IsS42Frame CHSwitchFrame := by
  refine ⟨?_, ?_, ?_⟩
  · intro w; trivial
  · intro w u v hwu huv; trivial
  · intro w u v hwu hwv; exact ⟨CHState.w_CH, trivial, trivial⟩

/-- Explicit witness that `CH` is a switch on a two-world reflexive--transitive--directed
frame. -/
public theorem CHState_card : Fintype.card CHState = 2 := by decide

public theorem switch_realization_two_world :
    IsSwitch CHSwitchFrame (ModalFormula.var ()) := by
  intro w
  constructor
  · intro v hv
    apply (satisfies_dia_iff CHSwitchFrame v (ModalFormula.var ())).mpr
    exact ⟨w_CH, trivial, by simp [CHSwitchFrame, Satisfies]⟩
  · intro v hv
    apply (satisfies_dia_iff CHSwitchFrame v (ModalFormula.neg (ModalFormula.var ()))).mpr
    refine ⟨w_notCH, trivial, ?_⟩
    intro h
    cases h


/-! ## Maximal consistent sets and finite subformula closure -/

/-- Empty derivability agrees with theoremhood. -/
public theorem derivable_of_derives_empty' {α : Type u} {φ : ModalFormula α}
    (h : Derives (∅ : Set (ModalFormula α)) φ) : S42Derivable φ :=
  derivable_of_derives_empty h

/-- The top formula is derivable. -/
public theorem derivable_top {α : Type u} :
    S42Derivable (ModalFormula.top : ModalFormula α) :=
  S42Derivable.propTaut (by intro v; simp [evalTaut, ModalFormula.top])

/-- Conjunction introduction as a theorem. -/
public theorem derivable_and_intro {α : Type u} (φ ψ : ModalFormula α) :
    S42Derivable (φ ⇒ (ψ ⇒ ModalFormula.and φ ψ)) :=
  S42Derivable.propTaut (by
    intro v
    simp [evalTaut, ModalFormula.and, ModalFormula.neg]
    tauto)

public theorem derivable_and_left {α : Type u} (φ ψ : ModalFormula α) :
    S42Derivable (ModalFormula.and φ ψ ⇒ φ) :=
  S42Derivable.propTaut (by
    intro v
    simp [evalTaut, ModalFormula.and, ModalFormula.neg]
    tauto)

public theorem derivable_and_right {α : Type u} (φ ψ : ModalFormula α) :
    S42Derivable (ModalFormula.and φ ψ ⇒ ψ) :=
  S42Derivable.propTaut (by
    intro v
    simp [evalTaut, ModalFormula.and, ModalFormula.neg])

public theorem derives_and_intro {α : Type u} {Γ : Set (ModalFormula α)} {φ ψ : ModalFormula α}
    (hφ : Derives Γ φ) (hψ : Derives Γ ψ) :
    Derives Γ (ModalFormula.and φ ψ) :=
  Derives.mp (Derives.mp (Derives.axm (derivable_and_intro φ ψ)) hφ) hψ

public theorem derives_and_left {α : Type u} {Γ : Set (ModalFormula α)} {φ ψ : ModalFormula α}
    (h : Derives Γ (ModalFormula.and φ ψ)) : Derives Γ φ :=
  Derives.mp (Derives.axm (derivable_and_left φ ψ)) h

public theorem derives_and_right {α : Type u} {Γ : Set (ModalFormula α)} {φ ψ : ModalFormula α}
    (h : Derives Γ (ModalFormula.and φ ψ)) : Derives Γ ψ :=
  Derives.mp (Derives.axm (derivable_and_right φ ψ)) h

/-- Finite support: every derivation uses only finitely many hypotheses. -/
public theorem derives_finite_support {α : Type u} {Γ : Set (ModalFormula α)}
    {φ : ModalFormula α} (h : Derives Γ φ) :
    ∃ L : List (ModalFormula α), (∀ x ∈ L, x ∈ Γ) ∧
      Derives {x : ModalFormula α | x ∈ L} φ := by
  refine Derives.rec (Γ := Γ)
    (motive := fun ψ _ => ∃ L : List (ModalFormula α),
      (∀ x ∈ L, x ∈ Γ) ∧ Derives {x : ModalFormula α | x ∈ L} ψ) ?_ ?_ ?_ h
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
    · have hsub1 : {x : ModalFormula α | x ∈ L1} ⊆
          {x : ModalFormula α | x ∈ L1 ++ L2} := by
        intro x hx
        exact List.mem_append.mpr (Or.inl hx)
      have hsub2 : {x : ModalFormula α | x ∈ L2} ⊆
          {x : ModalFormula α | x ∈ L1 ++ L2} := by
        intro x hx
        exact List.mem_append.mpr (Or.inr hx)
      exact Derives.mp (Derives.mono hsub1 hD1) (Derives.mono hsub2 hD2)

/-- A maximal consistent set relative to a finite closure: syntactically consistent,
complete, and deciding every formula of the closure.  (The completeness clause is global,
so restriction to any closure is automatic.) -/
public def MaximalConsistentIn {α : Type u} (C : Finset (ModalFormula α))
    (Γ : Set (ModalFormula α)) : Prop :=
  SyntacticallyConsistent Γ ∧
    (∀ φ : ModalFormula α, φ ∈ Γ ∨ (φ ⇒ .bot) ∈ Γ) ∧
    (∀ φ : ModalFormula α, φ ∈ C → φ ∈ Γ ∨ (φ ⇒ .bot) ∈ Γ)

public theorem MaximalConsistentIn.consistent {α : Type u}
    {C : Finset (ModalFormula α)} {Γ : Set (ModalFormula α)}
    (hΓ : MaximalConsistentIn C Γ) : SyntacticallyConsistent Γ := hΓ.1

public theorem MaximalConsistentIn.decides {α : Type u}
    {C : Finset (ModalFormula α)} {Γ : Set (ModalFormula α)}
    (hΓ : MaximalConsistentIn C Γ) (φ : ModalFormula α) :
    φ ∈ Γ ∨ (φ ⇒ .bot) ∈ Γ := hΓ.2.1 φ

public theorem MaximalConsistentIn.mem_of_derives {α : Type u}
    {C : Finset (ModalFormula α)} {Γ : Set (ModalFormula α)}
    (hΓ : MaximalConsistentIn C Γ) {φ : ModalFormula α} (h : Derives Γ φ) : φ ∈ Γ := by
  by_contra hφ
  have hnot : (φ ⇒ .bot) ∈ Γ := (hΓ.decides φ).resolve_left hφ
  exact hΓ.consistent (Derives.mp (Derives.hyp hnot) h)

public theorem MaximalConsistentIn.imp_mem_iff {α : Type u}
    {C : Finset (ModalFormula α)} {Γ : Set (ModalFormula α)}
    (hΓ : MaximalConsistentIn C Γ) {φ ψ : ModalFormula α} :
    (φ ⇒ ψ) ∈ Γ ↔ (φ ∈ Γ → ψ ∈ Γ) := by
  classical
  constructor
  · intro himp hφ
    exact hΓ.mem_of_derives (Derives.mp (Derives.hyp himp) (Derives.hyp hφ))
  · intro h
    by_contra hnot
    have hneg : ((φ ⇒ ψ) ⇒ .bot) ∈ Γ := (hΓ.decides (φ ⇒ ψ)).resolve_left hnot
    by_cases hφ : φ ∈ Γ
    · have hψ : ψ ∈ Γ := h hφ
      have hder : Derives Γ (φ ⇒ ψ) :=
        Derives.mp (Derives.axm (S42Derivable.propTaut (propTaut_ax1 ψ φ)))
          (Derives.hyp hψ)
      exact hΓ.consistent (Derives.mp (Derives.hyp hneg) hder)
    · have hnotφ : (φ ⇒ .bot) ∈ Γ := (hΓ.decides φ).resolve_left hφ
      have hder : Derives Γ (φ ⇒ ψ) :=
        Derives.mp (Derives.axm (S42Derivable.propTaut (by
          intro v
          simp [evalTaut]
          tauto))) (Derives.hyp hnotφ)
      exact hΓ.consistent (Derives.mp (Derives.hyp hneg) hder)

public theorem MaximalConsistentIn.bot_not_mem {α : Type u}
    {C : Finset (ModalFormula α)} {Γ : Set (ModalFormula α)}
    (hΓ : MaximalConsistentIn C Γ) : (.bot : ModalFormula α) ∉ Γ := by
  intro hbot
  exact hΓ.consistent (Derives.hyp hbot)

public theorem MaximalConsistentIn.neg_mem_iff_not_mem {α : Type u}
    {C : Finset (ModalFormula α)} {Γ : Set (ModalFormula α)}
    (hΓ : MaximalConsistentIn C Γ) (φ : ModalFormula α) :
    (φ ⇒ .bot) ∈ Γ ↔ φ ∉ Γ := by
  constructor
  · intro hneg hφ
    exact hΓ.consistent (Derives.mp (Derives.hyp hneg) (Derives.hyp hφ))
  · intro hnot
    exact (hΓ.decides φ).resolve_left hnot

/-- Lindenbaum extension for the full language: every syntactically consistent set extends
to a maximal consistent set (and hence to one deciding every finite closure). -/
public theorem finite_mcs_extension {α : Type u} (C : Finset (ModalFormula α))
    {T : Set (ModalFormula α)} (hT : SyntacticallyConsistent T) :
    ∃ Γ : Set (ModalFormula α), MaximalConsistentIn C Γ ∧ T ⊆ Γ := by
  classical
  let S : Set (Set (ModalFormula α)) :=
    {Γ | T ⊆ Γ ∧ SyntacticallyConsistent Γ}
  have hS : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hchain hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · intro x hx
      rcases hne with ⟨s, hs⟩
      exact Set.mem_sUnion_of_mem ((hc hs).1 hx) hs
    · intro hbot
      rcases derives_finite_support hbot with ⟨L, hL, hDL⟩
      have hLmem : ∀ x ∈ L, ∃ s ∈ c, x ∈ s := by
        intro x hx
        rcases Set.mem_sUnion.mp (hL x hx) with ⟨s, hs, hxs⟩
        exact ⟨s, hs, hxs⟩
      have hfin : ∀ L : List (ModalFormula α),
          (∀ x ∈ L, ∃ s ∈ c, x ∈ s) → ∃ s ∈ c, ∀ x ∈ L, x ∈ s := by
        intro L
        induction L with
        | nil =>
            intro _
            rcases hne with ⟨s, hs⟩
            exact ⟨s, hs, by simp⟩
        | cons a L ih =>
            intro hmem
            rcases hmem a (by simp) with ⟨sa, hsa, ha⟩
            rcases ih (fun x hx => hmem x (by simp [hx])) with ⟨sL, hsL, hLmem'⟩
            rcases hchain.total hsa hsL with hsub | hsub
            · exact ⟨sL, hsL, fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact hsub ha
                · exact hLmem' x hx'⟩
            · exact ⟨sa, hsa, fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact ha
                · exact hsub (hLmem' x hx')⟩
      rcases hfin L hLmem with ⟨s, hs, hLs⟩
      have hsCons : SyntacticallyConsistent s := (hc hs).2
      exact hsCons (Derives.mono (by intro x hx; exact hLs x hx) hDL)
  rcases zorn_subset_nonempty S hS T ⟨by intro x hx; exact hx, hT⟩ with
    ⟨m, hTm, hmMax⟩
  have hmS : m ∈ S := hmMax.prop
  have hmCons : SyntacticallyConsistent m := hmS.2
  have hmClosed : ∀ {ψ : ModalFormula α}, Derives m ψ → ψ ∈ m := by
    intro ψ hψ
    by_contra hnot
    have hinsCons : SyntacticallyConsistent (insert ψ m) := by
      intro hbot
      have hder : Derives m (ψ ⇒ .bot) := derives_imp_of_derives_insert hbot
      exact hmCons (Derives.mp hder hψ)
    have hinsS : insert ψ m ∈ S := by
      refine ⟨?_, hinsCons⟩
      intro x hx
      exact Set.mem_insert_iff.mpr (Or.inr (hTm hx))
    have hsub : insert ψ m ⊆ m := hmMax.2 hinsS (Set.subset_insert ψ m)
    exact hnot (hsub (Set.mem_insert ψ m))
  have hmComplete : ∀ φ : ModalFormula α, φ ∈ m ∨ (φ ⇒ .bot) ∈ m := by
    intro φ
    by_cases hφ : φ ∈ m
    · exact Or.inl hφ
    · right
      by_contra hneg
      have hinsCons : SyntacticallyConsistent (insert φ m) := by
        intro hbot
        have hder : Derives m (φ ⇒ .bot) := derives_imp_of_derives_insert hbot
        exact hneg (hmClosed hder)
      have hinsS : insert φ m ∈ S := by
        refine ⟨?_, hinsCons⟩
        intro x hx
        exact Set.mem_insert_iff.mpr (Or.inr (hTm hx))
      have hsub : insert φ m ⊆ m := hmMax.2 hinsS (Set.subset_insert φ m)
      exact hφ (hsub (Set.mem_insert φ m))
  exact ⟨m, ⟨hmCons, hmComplete, fun φ _ => hmComplete φ⟩, hTm⟩


/-! ## Full canonical model and the canonical relation -/

/-- Monotonicity of derivability with respect to derivability from a set. -/
public theorem Derives.of_forall_derives {α : Type u} {Γ Δ : Set (ModalFormula α)}
    (h : ∀ ψ ∈ Γ, Derives Δ ψ) {φ : ModalFormula α} (d : Derives Γ φ) : Derives Δ φ := by
  induction d with
  | hyp hφ => exact h _ hφ
  | axm hd => exact Derives.axm hd
  | mp _ _ ihImp ihPhi => exact Derives.mp ihImp ihPhi

/-- Finite conjunction of a list of formulas. -/
public def listConj {α : Type u} : List (ModalFormula α) → ModalFormula α
  | [] => ModalFormula.top
  | a :: l => ModalFormula.and a (listConj l)

public theorem derives_listConj_of_forall {α : Type u} {Γ : Set (ModalFormula α)} :
    ∀ {L : List (ModalFormula α)},
      (∀ a : ModalFormula α, a ∈ L → Derives Γ a) → Derives Γ (listConj L)
  | [], _ => Derives.axm derivable_top
  | a :: l, h =>
      derives_and_intro (h a (by simp))
        (derives_listConj_of_forall (Γ := Γ) (L := l)
          (fun b hb => h b (by simp [hb])))

public theorem derives_of_mem_listConj {α : Type u} {Γ : Set (ModalFormula α)} :
    ∀ {L : List (ModalFormula α)} {a : ModalFormula α},
      a ∈ L → Derives Γ (listConj L) → Derives Γ a
  | [], _, ha, _ => by simp at ha
  | a :: l, b, hb, h => by
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact derives_and_left h
      · exact derives_of_mem_listConj hb' (derives_and_right h)

/-- Box distribution over finite conjunctions. -/
public theorem derives_box_listConj {α : Type u} {Γ : Set (ModalFormula α)}
    {L : List (ModalFormula α)}
    (h : ∀ a ∈ L, Derives Γ (ModalFormula.box a)) :
    Derives Γ (ModalFormula.box (listConj L)) := by
  induction L with
  | nil =>
      exact Derives.axm (S42Derivable.nec derivable_top)
  | cons a l ih =>
      have ha : Derives Γ (ModalFormula.box a) := h a (by simp)
      have hl : Derives Γ (ModalFormula.box (listConj l)) :=
        ih (fun b hb => h b (by simp [hb]))
      have hand : Derives {a, listConj l} (ModalFormula.and a (listConj l)) := by
        exact derives_and_intro (Derives.hyp (by simp)) (Derives.hyp (by simp))
      have hbox : Derives Γ (ModalFormula.box (ModalFormula.and a (listConj l))) := by
        refine Derives.box (Γ := Γ) (S := {a, listConj l}) ?_ hand
        intro χ hχ
        rcases (by simpa using hχ : χ = a ∨ χ = listConj l) with rfl | rfl
        · exact ha
        · exact hl
      exact hbox

/-- From inconsistency of a finite union of hypotheses, derive the corresponding nested
implication between their finite conjunctions. -/
public theorem derivable_listConj_imp_of_derives_bot {α : Type u}
    {L₁ L₂ : List (ModalFormula α)}
    (h : Derives {x : ModalFormula α | x ∈ L₁ ++ L₂} .bot) :
    S42Derivable (listConj L₁ ⇒ (listConj L₂ ⇒ .bot)) := by
  have hder : Derives (insert (listConj L₂) (insert (listConj L₁) ∅)) .bot := by
    refine Derives.of_forall_derives ?_ h
    intro x hx
    rcases List.mem_append.mp hx with hx₁ | hx₂
    · exact derives_of_mem_listConj hx₁ (Derives.hyp (by simp))
    · exact derives_of_mem_listConj hx₂ (Derives.hyp (by simp))
  have h1 : Derives (insert (listConj L₁) ∅) (listConj L₂ ⇒ .bot) :=
    derives_imp_of_derives_insert hder
  have h2 : Derives (∅ : Set (ModalFormula α))
      (listConj L₁ ⇒ (listConj L₂ ⇒ .bot)) :=
    derives_imp_of_derives_insert h1
  exact derivable_of_derives_empty h2

/-- The finite subformula closure of a modal formula. -/
public noncomputable def subformulaClosure {α : Type u} (φ : ModalFormula α) :
    Finset (ModalFormula α) :=
  match φ with
  | φ@(.var _) => {φ}
  | φ@.bot => {φ}
  | φ@(.imp ψ χ) => insert φ (subformulaClosure ψ ∪ subformulaClosure χ)
  | φ@(.box ψ) => insert φ (subformulaClosure ψ)

public theorem mem_subformulaClosure_self {α : Type u} (φ : ModalFormula α) :
    φ ∈ subformulaClosure φ := by
  cases φ <;> simp [subformulaClosure]

public theorem mem_subformulaClosure_imp_left {α : Type u} {ψ χ : ModalFormula α} :
    ψ ∈ subformulaClosure (ModalFormula.imp ψ χ) := by
  simp [subformulaClosure, mem_subformulaClosure_self]

public theorem mem_subformulaClosure_imp_right {α : Type u} {ψ χ : ModalFormula α} :
    χ ∈ subformulaClosure (ModalFormula.imp ψ χ) := by
  simp [subformulaClosure, mem_subformulaClosure_self]

public theorem mem_subformulaClosure_box {α : Type u} {ψ : ModalFormula α} :
    ψ ∈ subformulaClosure (ModalFormula.box ψ) := by
  simp [subformulaClosure, mem_subformulaClosure_self]

public theorem subformulaClosure_mono {α : Type u} {ψ χ : ModalFormula α}
    (h : χ ∈ subformulaClosure ψ) : subformulaClosure χ ⊆ subformulaClosure ψ := by
  induction ψ with
  | var a =>
      simp only [subformulaClosure, Finset.mem_singleton] at h
      subst h
      exact Finset.Subset.rfl
  | bot =>
      simp only [subformulaClosure, Finset.mem_singleton] at h
      subst h
      exact Finset.Subset.rfl
  | imp ψ χ ihψ ihχ =>
      simp only [subformulaClosure, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | hψ | hχ
      · exact Finset.Subset.rfl
      · have hsub := ihψ hψ
        intro ξ hξ
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hsub hξ))
      · have hsub := ihχ hχ
        intro ξ hξ
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (hsub hξ))
  | box ψ ihψ =>
      simp only [subformulaClosure, Finset.mem_insert] at h
      rcases h with rfl | hψ
      · exact Finset.Subset.rfl
      · have hsub := ihψ hψ
        intro ξ hξ
        exact Finset.mem_insert_of_mem (hsub hξ)

/-- The canonical accessibility relation on maximal consistent sets. -/
public def R_can {α : Type u} (Γ Δ : Set (ModalFormula α)) : Prop :=
  ∀ ψ : ModalFormula α, ModalFormula.box ψ ∈ Γ → ψ ∈ Δ

/-- The full canonical model over maximal consistent sets. -/
public noncomputable def canonicalModel {α : Type u} (C : Finset (ModalFormula α)) :
    ModalFrame {Γ : Set (ModalFormula α) // MaximalConsistentIn C Γ} α where
  R := fun Γ Δ => R_can Γ.1 Δ.1
  V := fun a Γ => ModalFormula.var a ∈ Γ.1

/-- Truth lemma for the full canonical model: every formula is true at a maximal consistent
world precisely when it belongs to that world. -/
public theorem canonical_truth_lemma {α : Type u} (C : Finset (ModalFormula α))
    (Γ : {Γ : Set (ModalFormula α) // MaximalConsistentIn C Γ})
    (φ : ModalFormula α) :
    Satisfies (canonicalModel C) Γ φ ↔ φ ∈ Γ.1 := by
  induction φ generalizing Γ with
  | var a => rfl
  | bot => simp [Satisfies, Γ.2.bot_not_mem]
  | imp φ ψ ihφ ihψ =>
      rw [Satisfies, Γ.2.imp_mem_iff]
      simp only [ihφ, ihψ]
  | box φ ih =>
      constructor
      · intro hsat
        by_contra hnot
        let S : Set (ModalFormula α) :=
          {ψ : ModalFormula α | ModalFormula.box ψ ∈ Γ.1} ∪ {φ ⇒ .bot}
        have hSeq : S = insert (φ ⇒ .bot)
            {ψ : ModalFormula α | ModalFormula.box ψ ∈ Γ.1} := by
          ext x
          simp [S]
        have hScons : SyntacticallyConsistent S := by
          intro hbot
          have hbot' : Derives (insert (φ ⇒ .bot)
              {ψ : ModalFormula α | ModalFormula.box ψ ∈ Γ.1}) .bot := by
            simpa [hSeq] using hbot
          have hder : Derives {ψ : ModalFormula α | ModalFormula.box ψ ∈ Γ.1}
              ((φ ⇒ .bot) ⇒ .bot) := derives_imp_of_derives_insert hbot'
          have hφder : Derives {ψ : ModalFormula α | ModalFormula.box ψ ∈ Γ.1} φ :=
            Derives.mp (Derives.axm (derivable_neg_neg_imp φ)) hder
          have hboxder : Derives Γ.1 (ModalFormula.box φ) := by
            refine Derives.box (Γ := Γ.1)
              (S := {ψ : ModalFormula α | ModalFormula.box ψ ∈ Γ.1}) ?_ hφder
            intro ψ hψ
            exact Derives.hyp hψ
          exact hnot (Γ.2.mem_of_derives hboxder)
        rcases finite_mcs_extension C hScons with ⟨Δ, hΔMCS, hSsub⟩
        let Δw : {Γ : Set (ModalFormula α) // MaximalConsistentIn C Γ} := ⟨Δ, hΔMCS⟩
        have hR : R_can Γ.1 Δ := by
          intro ψ hψ
          exact hSsub (by simp [S, hψ])
        have hsatΔ : Satisfies (canonicalModel C) Δw φ := hsat Δw hR
        have hφΔ : φ ∈ Δ := (ih Δw).mp hsatΔ
        have hnegφΔ : (φ ⇒ .bot) ∈ Δ := hSsub (by simp [S])
        exact hΔMCS.consistent (Derives.mp (Derives.hyp hnegφΔ) (Derives.hyp hφΔ))
      · intro hbox Δ hR
        exact (ih Δ).mpr (hR φ hbox)

/-- Distribution of `□` over a derivable implication. -/
public theorem derivable_box_imp_of_derivable_imp {α : Type u} {φ ψ : ModalFormula α}
    (h : S42Derivable (φ ⇒ ψ)) :
    S42Derivable (ModalFormula.box φ ⇒ ModalFormula.box ψ) :=
  S42Derivable.mp (S42Derivable.boxK φ ψ) (S42Derivable.nec h)

public theorem canonical_R_refl {α : Type u} {C : Finset (ModalFormula α)}
    {Γ : Set (ModalFormula α)} (hΓ : MaximalConsistentIn C Γ) :
    R_can Γ Γ := by
  intro ψ hψ
  exact hΓ.mem_of_derives
    (Derives.mp (Derives.axm (S42Derivable.axT ψ)) (Derives.hyp hψ))

public theorem canonical_R_trans {α : Type u} {C : Finset (ModalFormula α)}
    {Γ Δ Ε : Set (ModalFormula α)}
    (hΓ : MaximalConsistentIn C Γ) :
    R_can Γ Δ → R_can Δ Ε → R_can Γ Ε := by
  intro h₁ h₂ ψ hψ
  have hboxbox : ModalFormula.box (ModalFormula.box ψ) ∈ Γ := by
    exact hΓ.mem_of_derives
      (Derives.mp (Derives.axm (S42Derivable.ax4 ψ)) (Derives.hyp hψ))
  have hboxΔ : ModalFormula.box ψ ∈ Δ := h₁ (ModalFormula.box ψ) hboxbox
  exact h₂ ψ hboxΔ

public theorem canonical_R_directed {α : Type u} {C : Finset (ModalFormula α)}
    {Γ Δ₁ Δ₂ : Set (ModalFormula α)}
    (hΓ : MaximalConsistentIn C Γ)
    (hΔ₁ : MaximalConsistentIn C Δ₁)
    (hΔ₂ : MaximalConsistentIn C Δ₂)
    (hR₁ : R_can Γ Δ₁) (hR₂ : R_can Γ Δ₂) :
    ∃ Δ₃ : Set (ModalFormula α), MaximalConsistentIn C Δ₃ ∧
      R_can Δ₁ Δ₃ ∧ R_can Δ₂ Δ₃ := by
  classical
  let S₁ : Set (ModalFormula α) := {ψ | ModalFormula.box ψ ∈ Δ₁}
  let S₂ : Set (ModalFormula α) := {ψ | ModalFormula.box ψ ∈ Δ₂}
  let T : Set (ModalFormula α) := S₁ ∪ S₂
  have hTcons : SyntacticallyConsistent T := by
    intro hbot
    rcases derives_finite_support hbot with ⟨L, hL, hDL⟩
    let L₁ : List (ModalFormula α) := L.filter (fun ψ => ModalFormula.box ψ ∈ Δ₁)
    let L₂ : List (ModalFormula α) := L.filter (fun ψ => ModalFormula.box ψ ∈ Δ₂)
    have hLsub : {x : ModalFormula α | x ∈ L} ⊆
        {x : ModalFormula α | x ∈ L₁ ++ L₂} := by
      intro x hx
      have hxT : x ∈ T := hL x hx
      rcases hxT with hx1 | hx2
      · have hxL : x ∈ L := hx
        have hxbox : ModalFormula.box x ∈ Δ₁ := by simpa [S₁] using hx1
        have hxL1 : x ∈ L₁ := by simp [L₁, hxL, hxbox]
        exact List.mem_append.mpr (Or.inl hxL1)
      · have hxL : x ∈ L := hx
        have hxbox : ModalFormula.box x ∈ Δ₂ := by simpa [S₂] using hx2
        have hxL2 : x ∈ L₂ := by simp [L₂, hxL, hxbox]
        exact List.mem_append.mpr (Or.inr hxL2)
    have hDL' : Derives {x : ModalFormula α | x ∈ L₁ ++ L₂} .bot :=
      Derives.mono hLsub hDL
    let a : ModalFormula α := listConj L₁
    let b : ModalFormula α := listConj L₂
    have hab : S42Derivable (a ⇒ (b ⇒ .bot)) :=
      derivable_listConj_imp_of_derives_bot hDL'
    have hboxaDer : Derives Δ₁ (ModalFormula.box a) := by
      refine derives_box_listConj (Γ := Δ₁) ?_
      intro ψ hψ
      have hψbox : ModalFormula.box ψ ∈ Δ₁ := by simpa using (List.mem_filter.mp hψ).2
      exact Derives.hyp hψbox
    have hboxa : ModalFormula.box a ∈ Δ₁ := hΔ₁.mem_of_derives hboxaDer
    have hboxbDer : Derives Δ₂ (ModalFormula.box b) := by
      refine derives_box_listConj (Γ := Δ₂) ?_
      intro ψ hψ
      have hψbox : ModalFormula.box ψ ∈ Δ₂ := by simpa using (List.mem_filter.mp hψ).2
      exact Derives.hyp hψbox
    have hboxb : ModalFormula.box b ∈ Δ₂ := hΔ₂.mem_of_derives hboxbDer
    have hdiaboxa : ModalFormula.dia (ModalFormula.box a) ∈ Γ := by
      by_contra hnot
      have hneg : (ModalFormula.dia (ModalFormula.box a) ⇒ .bot) ∈ Γ :=
        (hΓ.decides _).resolve_left hnot
      have hboxnegDer : Derives Γ
          (ModalFormula.box (ModalFormula.neg (ModalFormula.box a))) := by
        have htaut : S42Derivable
            ((ModalFormula.dia (ModalFormula.box a) ⇒ .bot) ⇒
              ModalFormula.box (ModalFormula.neg (ModalFormula.box a))) := by
          simpa [ModalFormula.dia, ModalFormula.neg] using
            derivable_neg_neg_imp (ModalFormula.box (ModalFormula.neg (ModalFormula.box a)))
        exact Derives.mp (Derives.axm htaut) (Derives.hyp hneg)
      have hboxneg : ModalFormula.box (ModalFormula.neg (ModalFormula.box a)) ∈ Γ :=
        hΓ.mem_of_derives hboxnegDer
      have hnegboxa : (ModalFormula.box a ⇒ .bot) ∈ Δ₁ := by
        simpa [ModalFormula.neg] using hR₁ (ModalFormula.neg (ModalFormula.box a)) hboxneg
      exact hΔ₁.consistent (Derives.mp (Derives.hyp hnegboxa) (Derives.hyp hboxa))
    have hboxdia : ModalFormula.box (ModalFormula.dia a) ∈ Γ := by
      have hder : Derives Γ (ModalFormula.box (ModalFormula.dia a)) :=
        Derives.mp (Derives.axm (S42Derivable.ax2 a)) (Derives.hyp hdiaboxa)
      exact hΓ.mem_of_derives hder
    have hdiaΔ₂ : ModalFormula.dia a ∈ Δ₂ := hR₂ (ModalFormula.dia a) hboxdia
    have hbneg : S42Derivable (b ⇒ ModalFormula.neg a) := by
      have hcp : S42Derivable ((a ⇒ (b ⇒ .bot)) ⇒ (b ⇒ (a ⇒ .bot))) := by
        apply S42Derivable.propTaut
        intro v
        simp [evalTaut]
        tauto
      exact S42Derivable.mp hcp hab
    have hboxbneg : ModalFormula.box (ModalFormula.neg a) ∈ Δ₂ := by
      have hder : Derives Δ₂ (ModalFormula.box (ModalFormula.neg a)) := by
        have hboximp : S42Derivable
            (ModalFormula.box b ⇒ ModalFormula.box (ModalFormula.neg a)) :=
          derivable_box_imp_of_derivable_imp hbneg
        exact Derives.mp (Derives.axm hboximp) (Derives.hyp hboxb)
      exact hΔ₂.mem_of_derives hder
    have hnegboxa : (ModalFormula.box (ModalFormula.neg a) ⇒ .bot) ∈ Δ₂ := by
      simpa [ModalFormula.dia, ModalFormula.neg] using hdiaΔ₂
    exact hΔ₂.consistent (Derives.mp (Derives.hyp hnegboxa) (Derives.hyp hboxbneg))
  rcases finite_mcs_extension C hTcons with ⟨Δ₃, hΔ₃, hTsub⟩
  refine ⟨Δ₃, hΔ₃, ?_, ?_⟩
  · intro ψ hψ
    exact hTsub (by simp [T, S₁, hψ])
  · intro ψ hψ
    exact hTsub (by simp [T, S₂, hψ])

/-! ## Rooted finite filtration and finite-model completeness -/

namespace RootedFiltration

variable {W α : Type u}

/-- Formulas in a finite closure, as a finite type. -/
public abbrev ClosureFormula (Φ : Finset (ModalFormula α)) :=
  {ψ : ModalFormula α // ψ ∈ Φ}

/-- Truth code of a world on the finite closure. -/
@[expose] public noncomputable def truthCode (F : ModalFrame W α)
    (Φ : Finset (ModalFormula α)) (w : W) : ClosureFormula Φ → Bool := by
  classical
  exact fun ψ => decide (Satisfies F w ψ.1)

/-- Worlds of the rooted filtration: realized truth codes on the closure. -/
public abbrev FiltWorld (F : ModalFrame W α) (Φ : Finset (ModalFormula α)) (r : W) :=
  {f : ClosureFormula Φ → Bool // ∃ w : W, F.R r w ∧ f = truthCode F Φ w}

public noncomputable instance finiteFiltWorld (F : ModalFrame W α)
    (Φ : Finset (ModalFormula α)) (r : W) : Finite (FiltWorld F Φ r) := by
  unfold FiltWorld ClosureFormula
  infer_instance

variable {F : ModalFrame W α} {Φ : Finset (ModalFormula α)} {r : W}

/-- A representative world of a filtration code. -/
public noncomputable def rep (A : FiltWorld F Φ r) : W := Classical.choose A.2

public theorem rep_reachable (A : FiltWorld F Φ r) : F.R r (rep (F := F) (Φ := Φ) (r := r) A) :=
  (Classical.choose_spec A.2).1

public theorem rep_code (A : FiltWorld F Φ r) :
    truthCode F Φ (rep (F := F) (Φ := Φ) (r := r) A) = A.1 :=
  (Classical.choose_spec A.2).2.symm

/-- The code of a reachable world. -/
@[expose] public noncomputable def codeWorld (F : ModalFrame W α) (Φ : Finset (ModalFormula α))
    (r : W) (w : W) (hw : F.R r w) : FiltWorld F Φ r :=
  ⟨truthCode F Φ w, ⟨w, hw, rfl⟩⟩

@[simp] public theorem codeWorld_value (w : W) (hw : F.R r w) :
    (codeWorld (Φ := Φ) F r w hw).1 = truthCode F Φ w := rfl

public theorem codeWorld_rep_code (w : W) (hw : F.R r w) :
    truthCode F Φ (rep (codeWorld (Φ := Φ) F r w hw)) = truthCode F Φ w := by
  rw [rep_code]
  rfl

public theorem codeWorld_rep_iff (w : W) (hw : F.R r w) (ψ : ModalFormula α)
    (hψ : ψ ∈ Φ) :
    Satisfies F (rep (codeWorld (Φ := Φ) F r w hw)) ψ ↔ Satisfies F w ψ := by
  have h := congrFun (codeWorld_rep_code (Φ := Φ) (F := F) (r := r) w hw) ⟨ψ, hψ⟩
  simpa only [truthCode, decide_eq_decide] using h

public theorem codeWorld_rep (A : FiltWorld F Φ r) :
    codeWorld F Φ r (rep (F := F) (Φ := Φ) (r := r) A)
      (rep_reachable (F := F) (Φ := Φ) (r := r) A) = A := by
  apply Subtype.ext
  exact rep_code A

/-- The S4-compatible filtration relation: boxed closure formulas persist. -/
public def Rel (F : ModalFrame W α) (Φ : Finset (ModalFormula α)) (r : W)
    (A B : FiltWorld F Φ r) : Prop :=
  ∀ ψ : ModalFormula α, ModalFormula.box ψ ∈ Φ →
    Satisfies F (rep (F := F) (Φ := Φ) (r := r) A) (ModalFormula.box ψ) →
    Satisfies F (rep (F := F) (Φ := Φ) (r := r) B) (ModalFormula.box ψ)

/-- The finite filtered frame. -/
public noncomputable def frame (F : ModalFrame W α) (Φ : Finset (ModalFormula α))
    (r : W) : ModalFrame (FiltWorld F Φ r) α where
  R := Rel F Φ r
  V := fun a A => Satisfies F (rep (F := F) (Φ := Φ) (r := r) A) (ModalFormula.var a)

public theorem rel_refl (A : FiltWorld F Φ r) :
    Rel F Φ r A A := by
  intro ψ _ h
  exact h

public theorem rel_trans {A B C : FiltWorld F Φ r}
    (hAB : Rel F Φ r A B) (hBC : Rel F Φ r B C) : Rel F Φ r A C := by
  intro ψ hψ hA
  exact hBC ψ hψ (hAB ψ hψ hA)

public theorem rel_of_original (htrans : IsTransitive F) {u v : W}
    (huv : F.R u v) (hu : F.R r u) (hv : F.R r v) :
    Rel F Φ r (codeWorld F Φ r u hu) (codeWorld F Φ r v hv) := by
  intro ψ hψ huBox
  have huBox' : Satisfies F u (ModalFormula.box ψ) :=
    (codeWorld_rep_iff (F := F) (Φ := Φ) (r := r) u hu (ModalFormula.box ψ) hψ).mp huBox
  have hvBox' : Satisfies F v (ModalFormula.box ψ) := by
    intro z hz
    exact huBox' z (htrans u v z huv hz)
  exact (codeWorld_rep_iff (F := F) (Φ := Φ) (r := r) v hv (ModalFormula.box ψ) hψ).mpr hvBox'

public theorem rel_of_original_reps (htrans : IsTransitive F) {A B : FiltWorld F Φ r}
    (hAB : F.R (rep A) (rep B)) : Rel F Φ r A B := by
  intro ψ _ hA z hz
  exact hA z (htrans _ _ _ hAB hz)

public theorem frame_reflexive : IsReflexive (frame F Φ r) := rel_refl

public theorem frame_transitive : IsTransitive (frame F Φ r) := by
  intro A B C hAB hBC
  exact rel_trans hAB hBC

public theorem frame_directed (htrans : IsTransitive F) (hdir : IsDirected F) :
    IsDirected (frame F Φ r) := by
  intro _ A B _ _
  obtain ⟨z, hAz, hBz⟩ := hdir r (rep A) (rep B) (rep_reachable A) (rep_reachable B)
  have hrz : F.R r z := htrans r (rep A) z (rep_reachable A) hAz
  refine ⟨codeWorld F Φ r z hrz, ?_, ?_⟩
  · intro ψ hψ hA
    have hzBox : Satisfies F z (ModalFormula.box ψ) := by
      intro t hzt
      exact hA t (htrans _ _ _ hAz hzt)
    exact (codeWorld_rep_iff (F := F) (Φ := Φ) (r := r) z hrz (ModalFormula.box ψ) hψ).mpr hzBox
  · intro ψ hψ hB
    have hzBox : Satisfies F z (ModalFormula.box ψ) := by
      intro t hzt
      exact hB t (htrans _ _ _ hBz hzt)
    exact (codeWorld_rep_iff (F := F) (Φ := Φ) (r := r) z hrz (ModalFormula.box ψ) hψ).mpr hzBox

/-- Truth is preserved on the finite closure by rooted filtration. -/
public theorem truth (hrefl : IsReflexive F) (htrans : IsTransitive F)
    (hclosed : ∀ θ : ModalFormula α, θ ∈ Φ → subformulaClosure θ ⊆ Φ) :
    ∀ (ψ : ModalFormula α), ψ ∈ Φ → ∀ (w : W) (hw : F.R r w),
      Satisfies (frame F Φ r) (codeWorld F Φ r w hw) ψ ↔ Satisfies F w ψ := by
  intro ψ
  induction ψ with
  | var a =>
      intro hψ w hw
      exact codeWorld_rep_iff (F := F) (Φ := Φ) (r := r) w hw (ModalFormula.var a) hψ
  | bot =>
      intro _ w hw
      rfl
  | imp ψ χ ihψ ihχ =>
      intro hψχ w hw
      have hψ : ψ ∈ Φ := hclosed _ hψχ mem_subformulaClosure_imp_left
      have hχ : χ ∈ Φ := hclosed _ hψχ mem_subformulaClosure_imp_right
      change (Satisfies (frame F Φ r) (codeWorld F Φ r w hw) ψ →
        Satisfies (frame F Φ r) (codeWorld F Φ r w hw) χ) ↔
        (Satisfies F w ψ → Satisfies F w χ)
      rw [ihψ hψ w hw, ihχ hχ w hw]
  | box ψ ihψ =>
      intro hboxΦ w hw
      have hψ : ψ ∈ Φ := hclosed _ hboxΦ mem_subformulaClosure_box
      constructor
      · intro hfiltered v hwv
        have hrv : F.R r v := htrans r w v hw hwv
        have hrel : Rel F Φ r (codeWorld F Φ r w hw) (codeWorld F Φ r v hrv) :=
          rel_of_original htrans hwv hw hrv
        exact (ihψ hψ v hrv).mp (hfiltered (codeWorld F Φ r v hrv) hrel)
      · intro horiginal B hrel
        rw [← codeWorld_rep (F := F) (Φ := Φ) (r := r) B]
        apply (ihψ hψ (rep B) (rep_reachable B)).mpr
        have hsource : Satisfies F (rep (codeWorld F Φ r w hw)) (ModalFormula.box ψ) :=
          (codeWorld_rep_iff (F := F) (Φ := Φ) (r := r) w hw
            (ModalFormula.box ψ) hboxΦ).mpr horiginal
        have htarget : Satisfies F (rep B) (ModalFormula.box ψ) :=
          hrel ψ hboxΦ hsource
        exact htarget (rep B) (hrefl (rep B))

/-- A countermodel to `φ` yields a finite S4.2 countermodel by rooted filtration. -/
public theorem finite_countermodel (F : ModalFrame W α)
    (hrefl : IsReflexive F) (htrans : IsTransitive F) (hdir : IsDirected F)
    (φ : ModalFormula α) (r : W) (hr : ¬ Satisfies F r φ) :
    ∃ (W' : Type u) (G : ModalFrame W' α),
      Finite W' ∧ IsS42Frame G ∧ ∃ w : W', ¬ Satisfies G w φ := by
  let Φ := subformulaClosure φ
  let G : ModalFrame (FiltWorld F Φ r) α := frame F Φ r
  have hfin : Finite (FiltWorld F Φ r) := inferInstance
  have hs42 : IsS42Frame G :=
    ⟨frame_reflexive, frame_transitive, frame_directed htrans hdir⟩
  refine ⟨FiltWorld F Φ r, G, hfin, hs42, codeWorld F Φ r r (hrefl r), ?_⟩
  intro hvalid
  exact hr ((truth hrefl htrans (fun θ hθ => subformulaClosure_mono hθ) φ
      (mem_subformulaClosure_self φ) r (hrefl r)).mp hvalid)

/-- Validity on all finite S4.2 frames implies validity on every S4.2 frame. -/
public theorem valid_of_finite_valid {φ : ModalFormula α}
    (hfinite : ∀ {W' : Type u} (G : ModalFrame W' α), Finite W' → IsS42Frame G →
      ∀ w : W', Satisfies G w φ)
    (F : ModalFrame W α) (hF : IsS42Frame F) (w : W) : Satisfies F w φ := by
  by_contra hw
  obtain ⟨W', G, hfin, hG, v, hv⟩ :=
    finite_countermodel F hF.refl hF.trans hF.directed φ w hw
  exact hv (hfinite G hfin hG v)

end RootedFiltration

/-- The full canonical frame is an S4.2 frame. -/
public theorem canonicalModel_isS42 {α : Type u} (C : Finset (ModalFormula α)) :
    IsS42Frame (canonicalModel C) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Γ
    exact canonical_R_refl Γ.2
  · intro Γ Δ Ε hΓΔ hΔΕ
    exact canonical_R_trans Γ.2 hΓΔ hΔΕ
  · intro Γ Δ₁ Δ₂ hR₁ hR₂
    rcases canonical_R_directed Γ.2 Δ₁.2 Δ₂.2 hR₁ hR₂ with ⟨Δ₃, hΔ₃, hR₁', hR₂'⟩
    exact ⟨⟨Δ₃, hΔ₃⟩, hR₁', hR₂'⟩

/-- Finite-model completeness for S4.2: if `φ` is valid on every finite
reflexive, transitive, directed Kripke frame, then `S42Derivable φ`. -/
public theorem s42_finite_completeness {α : Type u} {φ : ModalFormula α}
    (hfinite : ∀ {W : Type u} (G : ModalFrame W α), Finite W → IsS42Frame G →
      ∀ w : W, Satisfies G w φ) : S42Derivable φ := by
  classical
  by_contra hnot
  have hnegCons : SyntacticallyConsistent ({ModalFormula.neg φ} : Set (ModalFormula α)) := by
    intro hbot
    have hins : Derives (insert (ModalFormula.neg φ) (∅ : Set (ModalFormula α))) .bot := by
      simpa using hbot
    have hder : Derives (∅ : Set (ModalFormula α)) (ModalFormula.neg φ ⇒ .bot) :=
      derives_imp_of_derives_insert hins
    have hdouble : S42Derivable (ModalFormula.neg φ ⇒ .bot) :=
      derivable_of_derives_empty hder
    have hφ : S42Derivable φ :=
      S42Derivable.mp (derivable_neg_neg_imp φ) hdouble
    exact hnot hφ
  let C : Finset (ModalFormula α) := subformulaClosure φ
  rcases finite_mcs_extension C hnegCons with ⟨Γ, hΓMCS, hΓsub⟩
  have hnegΓ : ModalFormula.neg φ ∈ Γ := hΓsub (by simp)
  have hφnot : φ ∉ Γ := by
    intro hφ
    have hbot : Derives Γ .bot := Derives.mp (Derives.hyp hnegΓ) (Derives.hyp hφ)
    exact hΓMCS.consistent hbot
  let Γw : {Γ : Set (ModalFormula α) // MaximalConsistentIn C Γ} := ⟨Γ, hΓMCS⟩
  have hΓnotSat : ¬ Satisfies (canonicalModel C) Γw φ := by
    intro hsat
    exact hφnot ((canonical_truth_lemma C Γw φ).mp hsat)
  have hCanS42 : IsS42Frame (canonicalModel C) := canonicalModel_isS42 C
  obtain ⟨W', G, hfin, hGs42, w, hw⟩ :=
    RootedFiltration.finite_countermodel (canonicalModel C)
      hCanS42.refl hCanS42.trans hCanS42.directed φ Γw hΓnotSat
  exact hw (hfinite G hfin hGs42 w)
end HamkinsLoweModal
end
