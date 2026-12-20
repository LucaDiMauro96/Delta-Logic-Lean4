/-
Copyright (c) 2026 Luca Di Mauro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Di Mauro
-/
module

public import DeltaLog.DeltaLogicBase
public import DeltaLog.ImproveModel
public import DeltaLog.DLModalDynamic
public import Mathlib.SetTheory.ZFC.Basic
public import Mathlib.SetTheory.ZFC.Rank
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.Tactic

/-!
# Internal `ℙ`-names and generic extensions over `TransZFModel`

This module is **additive**: it does not touch `DeltaLogicBase`, `ImproveModel`,
`DLHilbertian`, `DLModalDynamic` or `DLSpectralALM`.  It supplies the two layers
that were still missing from the Δ-logic formalisation.

## Part 1 — `ℙ`-names and `M[G]`

`TransZFModel` (`ImproveModel.lean`) axiomatises a transitive set of `ZFSet`s
closed under pairing, union, separation and power set, i.e. a model of ZF
**without Replacement** (its `replacement_mem` needs the codomain to be an
element of the model already).  On top of it we build

* `ForcingPoset M` — a forcing notion internal to `M`;
* `IsMGenericFilter M ℙ G` — `M`-genericity of an external filter `G`;
* `checkName`, `GName` — canonical and generic names, by well-founded
  recursion on `ZFSet.rank` (the recursor behind `ZFSet.inductionOn`);
* `valG` — the valuation `valG G τ = { valG G σ | ∃ p ∈ G, ⟨σ, p⟩ ∈ τ }`;
* `mgCarrier M ℙ G` — the carrier of `M[G]`;
* `PNameGenericExtension` — the bundle of closure obligations which, once
  discharged, yields `M[G]` as a `TransZFModel` extending `M`.

The one obligation that is *not* derivable from the fields of `TransZFModel` is
Replacement: closure of `M` under `checkName` (equivalently under ranges of
internal families).  It is isolated as `IsReplacementClosed` / `NameClosed`, and
`checkName_mem_of_bound` shows exactly what a discharge has to supply.

## Part 2 — the Δ-logic hierarchy over `TransZFModel`

`MetaMultiverseTrans` and `SymbolicMultiverseTrans` are instantiated on
`TransZFModel`, with `TransExt` as generic extension and `AddsRealExt` — a new
subset of `ω` *together with* the inclusion, since
`TransZFStabilizationAndCanon.AddsReal` alone carries no inclusion and so cannot
feed `addsReal_imp_ext` — as the added-real relation.  The main theorems of
`DeltaLogicBase` are then specialised: `transZF_canon_irreversible` and
`transZF_ch_deltaFalse_of_lt_kappa` (`deltaFalse_of_lt_kappa` on `TransZFModel`),
and `transZF_soundness` (`DeltaModalDynamic.soundness` on the forcing frame).

`AdmissibleComplexity` on `TransZFModel` with `val := Ccanon` is built from
`CanonInvariant` (proved, §8) and one hypothesis, `StrictCanon`.  Only the latter
is assumed, and it is not a gap: it is *false* in general, since on a countable
model `|𝒫(ω)^M| ≤ ℵ₀` on both sides (§10).

With `TransExt`, `IsInternalMap`, `IsInternalBij`, `InternalBij`,
`IsInternalOrdinal`, `IsInternalOmega1`, `CH_internal`, `AddsReal`,
`NoNewRealsFrom`, `continuum_internal` and `Ccanon` exposed in `ImproveModel`,
§9 also carries
`InternalBij.trans` (composition of internal bijections), the internal Lévy
collapse on `M ↪ₜ M[G]`, and `levy_collapse_refutes_ch_internal`.
-/

namespace DeltaForcing

open TransZFStabilizationAndCanon

universe u

public section

/-! ## §0.  Well-founded recursion on `ZFSet`

`ZFSet.inductionOn` is `WellFounded.induction` for the membership relation; for
recursion into `Type` we use the same well-founded order, transported along
`ZFSet.rank`. -/

/-- Membership is contained in rank decrease, so rank gives a well-founded
order on `ZFSet` suitable for recursion into `Type`. -/
public theorem wf_rankLt :
    WellFounded (InvImage (· < ·) ZFSet.rank : ZFSet.{u} → ZFSet.{u} → Prop) :=
  InvImage.wf _ (WellFoundedRelation.wf : WellFounded (· < · : Ordinal → Ordinal → Prop))

/-- The first component of a pair occurring in a set has strictly smaller rank. -/
public theorem rank_lt_of_pair_mem {σ p τ : ZFSet.{u}} (h : ZFSet.pair σ p ∈ τ) :
    ZFSet.rank σ < ZFSet.rank τ := by
  have h1 : ZFSet.rank σ < ZFSet.rank (ZFSet.pair σ p) := by
    have hmem : σ ∈ ZFSet.sUnion (ZFSet.pair σ p) := by
      refine ZFSet.mem_sUnion.mpr ⟨{σ}, ?_, by simp⟩
      simp [ZFSet.pair]
    calc ZFSet.rank σ < ZFSet.rank (ZFSet.sUnion (ZFSet.pair σ p)) :=
          ZFSet.rank_lt_of_mem hmem
      _ ≤ ZFSet.rank (ZFSet.pair σ p) := ZFSet.rank_sUnion_le _
  exact lt_trans h1 (ZFSet.rank_lt_of_mem h)

/-! ## §1.  Forcing notions and `M`-generic filters -/

/-- A forcing notion internal to `M`: the carrier `P` is an element of `M`, the
order `le` is a preorder on it whose graph is automatically internal
(`leGraph_mem`), and `one` is a top element. -/
public structure ForcingPoset (M : TransZFModel.{u}) : Type (u + 1) where
  /-- The underlying set of conditions. -/
  P : ZFSet.{u}
  /-- `P` is an element of the model. -/
  P_mem : P ∈ M.carrier
  /-- The preorder on conditions. -/
  le : ZFSet.{u} → ZFSet.{u} → Prop
  /-- The top condition. -/
  one : ZFSet.{u}
  /-- The top condition is a condition. -/
  one_mem : one ∈ P
  /-- Reflexivity on `P`. -/
  le_refl : ∀ {p : ZFSet.{u}}, p ∈ P → le p p
  /-- Transitivity on `P`. -/
  le_trans : ∀ {p q r : ZFSet.{u}}, p ∈ P → q ∈ P → r ∈ P → le p q → le q r → le p r
  /-- `one` is the top condition. -/
  one_le : ∀ {p : ZFSet.{u}}, p ∈ P → le p one

namespace ForcingPoset

variable {M : TransZFModel.{u}}

/-- The top condition belongs to the model. -/
public theorem one_mem_carrier (ℙ : ForcingPoset M) : ℙ.one ∈ M.carrier :=
  M.transitive ℙ.P_mem ℙ.one_mem

/-- Every condition belongs to the model. -/
public theorem mem_carrier (ℙ : ForcingPoset M) {p : ZFSet.{u}} (hp : p ∈ ℙ.P) :
    p ∈ M.carrier :=
  M.transitive ℙ.P_mem hp

/-- The graph of the order is an element of the model: this is what makes the
order *internal*. -/
public theorem leGraph_mem (ℙ : ForcingPoset M) :
    ZFSet.pairSep (fun p q => ℙ.le p q) ℙ.P ℙ.P ∈ M.carrier :=
  pairSep_mem M ℙ.P_mem ℙ.P_mem _

end ForcingPoset

/-- `D` is dense in `ℙ`. -/
public def IsDenseIn {M : TransZFModel.{u}} (ℙ : ForcingPoset M) (D : ZFSet.{u}) : Prop :=
  ∀ p : ZFSet.{u}, p ∈ ℙ.P → ∃ q : ZFSet.{u}, q ∈ D ∧ ℙ.le q p

/-- An `M`-generic filter on `ℙ`: a filter meeting every dense set that belongs
to `M`.  `G` is an *external* set of conditions — the generic filter is not
expected to be an element of `M`. -/
public structure IsMGenericFilter {M : TransZFModel.{u}} (ℙ : ForcingPoset M)
    (G : Set ZFSet.{u}) : Prop where
  /-- The top condition belongs to the filter. -/
  one_mem : ℙ.one ∈ G
  /-- The filter consists of conditions. -/
  subset : G ⊆ ℙ.P
  /-- Upward closure. -/
  upward : ∀ {p q : ZFSet.{u}}, p ∈ G → q ∈ ℙ.P → ℙ.le p q → q ∈ G
  /-- Any two conditions of `G` have a common lower bound in `G`. -/
  compatible : ∀ {p q : ZFSet.{u}}, p ∈ G → q ∈ G →
    ∃ r : ZFSet.{u}, r ∈ G ∧ ℙ.le r p ∧ ℙ.le r q
  /-- Genericity: `G` meets every dense set lying in `M`. -/
  dense : ∀ D : ZFSet.{u}, D ∈ M.carrier → IsDenseIn ℙ D →
    ∃ q : ZFSet.{u}, q ∈ D ∧ q ∈ G

/-! ## §2.  Canonical names

`checkName x = { ⟨checkName y, 1⟩ | y ∈ x }` is defined by well-founded
recursion on `ZFSet.rank`.  The recursion is into `Type`, so `ZFSet.inductionOn`
(which eliminates only into `Prop`) is not enough by itself; `wf_rankLt` is the
same membership order presented in the form needed for `WellFounded.fix`. -/

/-- **Canonical name** for a set `x`: the set of pairs `⟨checkName y, 1⟩` for
`y ∈ x`.  Valuated by a filter containing `1`, it returns `x`. -/
public noncomputable def checkName {M : TransZFModel.{u}} (ℙ : ForcingPoset M)
    (x : ZFSet.{u}) : ZFSet.{u} :=
  wf_rankLt.fix (C := fun _ => ZFSet.{u}) (fun x ih =>
    ZFSet.range (fun y : ↥x => ZFSet.pair (ih y.1 (ZFSet.rank_lt_of_mem y.2)) ℙ.one)) x

/-- Defining equation of `checkName`. -/
public theorem checkName_def {M : TransZFModel.{u}} (ℙ : ForcingPoset M)
    (x : ZFSet.{u}) :
    checkName ℙ x = ZFSet.range (fun y : ↥x => ZFSet.pair (checkName ℙ y.1) ℙ.one) := by
  conv_lhs => unfold checkName
  rw [WellFounded.fix_eq]
  rfl

/-- Membership in a canonical name. -/
public theorem mem_checkName {M : TransZFModel.{u}} {ℙ : ForcingPoset M}
    {x z : ZFSet.{u}} :
    z ∈ checkName ℙ x ↔ ∃ y ∈ x, z = ZFSet.pair (checkName ℙ y) ℙ.one := by
  rw [checkName_def, ZFSet.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.1, y.2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩

/-- If `B` is an internal set containing every `⟨checkName y, 1⟩` for `y ∈ x`,
then `checkName x` is the separation of `B` by that property.  This is the form
in which the closure obligation `checkName_mem` is discharged. -/
public theorem checkName_eq_sep {M : TransZFModel.{u}} {ℙ : ForcingPoset M}
    {x B : ZFSet.{u}}
    (hsub : ∀ y ∈ x, ZFSet.pair (checkName ℙ y) ℙ.one ∈ B) :
    checkName ℙ x =
      ZFSet.sep (fun z => ∃ y ∈ x, z = ZFSet.pair (checkName ℙ y) ℙ.one) B := by
  refine ZFSet.ext fun z => ?_
  rw [mem_checkName, ZFSet.mem_sep]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hsub y hy, y, hy, rfl⟩
  · rintro ⟨_, y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩

/-- **`checkName` lands in the model, given an internal bound.**  This is the
concrete content of the Replacement obligation: `TransZFModel.replacement_mem`
needs the codomain `B` up front. -/
public theorem checkName_mem_of_bound {M : TransZFModel.{u}} {ℙ : ForcingPoset M}
    {x B : ZFSet.{u}} (hB : B ∈ M.carrier)
    (hsub : ∀ y ∈ x, ZFSet.pair (checkName ℙ y) ℙ.one ∈ B) :
    checkName ℙ x ∈ M.carrier := by
  rw [checkName_eq_sep hsub]
  exact M.sep_mem _ hB

/-! ## §3.  The generic name `Ǧ` -/

/-- **The generic name**: `Ǧ = { ⟨checkName p, p⟩ | p ∈ ℙ }`. -/
public noncomputable def GName {M : TransZFModel.{u}} (ℙ : ForcingPoset M) : ZFSet.{u} :=
  ZFSet.range (fun p : ↥ℙ.P => ZFSet.pair (checkName ℙ p.1) p.1)

/-- Membership in the generic name. -/
public theorem mem_GName {M : TransZFModel.{u}} {ℙ : ForcingPoset M} {z : ZFSet.{u}} :
    z ∈ GName ℙ ↔ ∃ p ∈ ℙ.P, z = ZFSet.pair (checkName ℙ p) p := by
  rw [GName, ZFSet.mem_range]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.1, p.2, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩

/-! ## §4.  The valuation `valG`

`valG G τ = { valG G σ | ∃ p ∈ G, ⟨σ, p⟩ ∈ τ }`, again by well-founded
recursion on `ZFSet.rank`.  The index type records the pair `⟨σ, p⟩` explicitly
so that no choice is needed in the defining equation. -/

/-- Indexing type for the valuation: pairs `⟨σ, p⟩` occurring in `τ` with
`p ∈ G`. -/
public abbrev ValIdx (τ : ZFSet.{u}) (G : Set ZFSet.{u}) : Type (u + 1) :=
  {q : ZFSet.{u} × ZFSet.{u} // ZFSet.pair q.1 q.2 ∈ τ ∧ q.2 ∈ G}

public instance valIdxSmall (τ : ZFSet.{u}) (G : Set ZFSet.{u}) : Small.{u} (ValIdx τ G) :=
  small_of_injective
    (f := fun q : ValIdx τ G => (⟨ZFSet.pair q.1.1 q.1.2, q.2.1⟩ : ↥τ))
    (fun a b h => by
      have h' : (⟨ZFSet.pair a.1.1 a.1.2, a.2.1⟩ : ↥τ) =
          ⟨ZFSet.pair b.1.1 b.1.2, b.2.1⟩ := h
      obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp (congrArg Subtype.val h')
      exact Subtype.ext (Prod.ext h1 h2))

/-- **Valuation of a name** by a filter `G`. -/
public noncomputable def valG (G : Set ZFSet.{u}) (τ : ZFSet.{u}) : ZFSet.{u} :=
  wf_rankLt.fix (C := fun _ => ZFSet.{u}) (fun τ ih =>
    ZFSet.range (fun q : ValIdx τ G => ih q.1.1 (rank_lt_of_pair_mem q.2.1))) τ

/-- Defining equation of `valG`. -/
public theorem valG_def (G : Set ZFSet.{u}) (τ : ZFSet.{u}) :
    valG G τ = ZFSet.range (fun q : ValIdx τ G => valG G q.1.1) := by
  conv_lhs => unfold valG
  rw [WellFounded.fix_eq]
  rfl

/-- Membership in a valuation. -/
public theorem mem_valG {G : Set ZFSet.{u}} {τ x : ZFSet.{u}} :
    x ∈ valG G τ ↔ ∃ σ p : ZFSet.{u}, ZFSet.pair σ p ∈ τ ∧ p ∈ G ∧ x = valG G σ := by
  rw [valG_def, ZFSet.mem_range]
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.1.1, q.1.2, q.2.1, q.2.2, rfl⟩
  · rintro ⟨σ, p, hp, hG, rfl⟩
    exact ⟨⟨(σ, p), hp, hG⟩, rfl⟩

/-! ## §5.  `ℙ`-names -/

/-- **`IsPName ℙ τ`**: every element of `τ` is a pair `⟨σ, p⟩` with `p ∈ ℙ` and
`σ` a name.  Stated as the least predicate closed under that rule, which is the
same class as the one obtained by recursion on `ZFSet.rank` (each `σ` occurring
in `τ` has strictly smaller rank).  Being a least fixed point, it supports the
rule-induction principle `IsPName.elim`. -/
public def IsPName {M : TransZFModel.{u}} (ℙ : ForcingPoset M) (τ : ZFSet.{u}) : Prop :=
  ∀ Q : ZFSet.{u} → Prop,
    (∀ τ : ZFSet.{u},
      (∀ z ∈ τ, ∃ σ p : ZFSet.{u}, p ∈ ℙ.P ∧ z = ZFSet.pair σ p ∧ Q σ) → Q τ) → Q τ

namespace IsPName

variable {M : TransZFModel.{u}} {ℙ : ForcingPoset M}

/-- Introduction rule. -/
public theorem intro {τ : ZFSet.{u}}
    (h : ∀ z ∈ τ, ∃ σ p : ZFSet.{u}, p ∈ ℙ.P ∧ z = ZFSet.pair σ p ∧ IsPName ℙ σ) :
    IsPName ℙ τ :=
  fun Q hQ => hQ τ fun z hz => by
    obtain ⟨σ, p, hp, he, hσ⟩ := h z hz
    exact ⟨σ, p, hp, he, hσ Q hQ⟩

/-- Rule induction (equivalently: minimality of the class of names). -/
public theorem elim {Q : ZFSet.{u} → Prop}
    (hQ : ∀ τ : ZFSet.{u},
      (∀ z ∈ τ, ∃ σ p : ZFSet.{u}, p ∈ ℙ.P ∧ z = ZFSet.pair σ p ∧ Q σ) → Q τ)
    {τ : ZFSet.{u}} (h : IsPName ℙ τ) : Q τ :=
  h Q hQ

/-- Characterisation of names by their elements. -/
public theorem iff {τ : ZFSet.{u}} :
    IsPName ℙ τ ↔
      ∀ z ∈ τ, ∃ σ p : ZFSet.{u}, p ∈ ℙ.P ∧ z = ZFSet.pair σ p ∧ IsPName ℙ σ := by
  refine ⟨fun h => ?_, fun h => IsPName.intro h⟩
  · refine elim (Q := fun τ =>
      ∀ z ∈ τ, ∃ σ p : ZFSet.{u}, p ∈ ℙ.P ∧ z = ZFSet.pair σ p ∧ IsPName ℙ σ) ?_ h
    intro τ hτ z hz
    obtain ⟨σ, p, hp, he, hQ⟩ := hτ z hz
    exact ⟨σ, p, hp, he, IsPName.intro hQ⟩

/-- The first component of a pair occurring in a name is again a name. -/
public theorem of_pair_mem {τ σ p : ZFSet.{u}} (h : IsPName ℙ τ)
    (hp : ZFSet.pair σ p ∈ τ) : IsPName ℙ σ := by
  obtain ⟨σ', p', -, he, hσ'⟩ := iff.mp h _ hp
  obtain ⟨rfl, -⟩ := ZFSet.pair_inj.mp he
  exact hσ'

end IsPName

/-- The empty set is a name. -/
public theorem isPName_empty {M : TransZFModel.{u}} (ℙ : ForcingPoset M) :
    IsPName ℙ (∅ : ZFSet.{u}) :=
  IsPName.intro fun z hz => absurd hz (ZFSet.notMem_empty z)

/-- Canonical names are names. -/
public theorem isPName_checkName {M : TransZFModel.{u}} (ℙ : ForcingPoset M)
    (x : ZFSet.{u}) : IsPName ℙ (checkName ℙ x) := by
  refine wf_rankLt.induction (C := fun x => IsPName ℙ (checkName ℙ x)) x ?_
  intro x ih
  refine IsPName.intro fun z hz => ?_
  rw [mem_checkName] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact ⟨checkName ℙ y, ℙ.one, ℙ.one_mem, rfl, ih y (ZFSet.rank_lt_of_mem hy)⟩

/-- The generic name is a name. -/
public theorem isPName_GName {M : TransZFModel.{u}} (ℙ : ForcingPoset M) :
    IsPName ℙ (GName ℙ) := by
  refine IsPName.intro fun z hz => ?_
  rw [mem_GName] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  exact ⟨checkName ℙ p, p, hp, rfl, isPName_checkName ℙ p⟩

/-- **The canonical name of `x` evaluates to `x`** under any filter containing
the top condition. -/
public theorem valG_checkName {M : TransZFModel.{u}} (ℙ : ForcingPoset M)
    {G : Set ZFSet.{u}} (hone : ℙ.one ∈ G) (x : ZFSet.{u}) :
    valG G (checkName ℙ x) = x := by
  refine wf_rankLt.induction (C := fun x => valG G (checkName ℙ x) = x) x ?_
  intro x ih
  refine ZFSet.ext fun z => ?_
  simp only [mem_valG, mem_checkName]
  constructor
  · rintro ⟨σ, p, ⟨y, hy, he⟩, -, rfl⟩
    obtain ⟨hσ, -⟩ := ZFSet.pair_inj.mp he
    rw [hσ, ih y (ZFSet.rank_lt_of_mem hy)]
    exact hy
  · intro hz
    exact ⟨checkName ℙ z, ℙ.one, ⟨z, hz, rfl⟩, hone,
      (ih z (ZFSet.rank_lt_of_mem hz)).symm⟩

/-- **The generic name evaluates to the generic filter**: `valG G Ǧ` is the
internal set of conditions in `G`. -/
public theorem valG_GName {M : TransZFModel.{u}} (ℙ : ForcingPoset M)
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G) :
    valG G (GName ℙ) = ZFSet.sep (fun p => p ∈ G) ℙ.P := by
  refine ZFSet.ext fun z => ?_
  simp only [mem_valG, ZFSet.mem_sep, mem_GName]
  constructor
  · rintro ⟨σ, p, ⟨q, hq, he⟩, hpG, rfl⟩
    obtain ⟨hσ, hp⟩ := ZFSet.pair_inj.mp he
    rw [hσ, valG_checkName ℙ hG.one_mem q]
    exact ⟨hq, hp ▸ hpG⟩
  · rintro ⟨hzP, hzG⟩
    exact ⟨checkName ℙ z, z, ⟨z, hzP, rfl⟩, hzG, (valG_checkName ℙ hG.one_mem z).symm⟩

/-! ## §6.  The carrier of `M[G]` -/

/-- **The carrier of `M[G]`**: the values of all internal names under `G`. -/
public def mgCarrier {M : TransZFModel.{u}} (ℙ : ForcingPoset M)
    (G : Set ZFSet.{u}) : Set ZFSet.{u} :=
  {x | ∃ τ : ZFSet.{u}, τ ∈ M.carrier ∧ IsPName ℙ τ ∧ valG G τ = x}

/-- Every value of an internal name lies in `M[G]`. -/
public theorem val_mem_mgCarrier {M : TransZFModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} {τ : ZFSet.{u}} (hM : τ ∈ M.carrier) (hN : IsPName ℙ τ) :
    valG G τ ∈ mgCarrier ℙ G :=
  ⟨τ, hM, hN, rfl⟩

/-- **Closure of `M` under the canonical-name recursion.**  This is Replacement
for `M`: `TransZFModel.replacement_mem` supplies it only when the codomain is
already an element of `M`, so it cannot be derived from the fields of
`TransZFModel`.  `nameClosed_of_replacementClosed` discharges it from the full
Replacement axiom. -/
public structure NameClosed {M : TransZFModel.{u}} (ℙ : ForcingPoset M) : Prop where
  /-- `M` is closed under `checkName`. -/
  checkName_mem : ∀ {x : ZFSet.{u}}, x ∈ M.carrier → checkName ℙ x ∈ M.carrier
  /-- The generic name is internal. -/
  gName_mem : GName ℙ ∈ M.carrier

/-- **Replacement for a transitive model**: the range of an internal family is
internal.  `TransZFModel` axiomatises ZF without this axiom. -/
public def IsReplacementClosed (M : TransZFModel.{u}) : Prop :=
  ∀ (α : Type (u + 1)) [Small.{u} α] (f : α → ZFSet.{u}),
    (∀ i : α, f i ∈ M.carrier) → ZFSet.range f ∈ M.carrier

/-- Kuratowski pairs of elements of the model lie in the model. -/
public theorem pair_mem_pair (M : TransZFModel.{u}) {a b : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) : ZFSet.pair a b ∈ M.carrier := by
  have h1 : ({a} : ZFSet.{u}) ∈ M.carrier := by simpa using M.pair_mem ha ha
  have h2 : ({a, b} : ZFSet.{u}) ∈ M.carrier := M.pair_mem ha hb
  simpa [ZFSet.pair] using M.pair_mem h1 h2

/-- Replacement implies closure of `M` under `checkName`. -/
public theorem checkName_mem_of_replacementClosed {M : TransZFModel.{u}}
    {ℙ : ForcingPoset M} (hM : IsReplacementClosed M) {x : ZFSet.{u}}
    (hx : x ∈ M.carrier) : checkName ℙ x ∈ M.carrier := by
  refine wf_rankLt.induction (C := fun x => x ∈ M.carrier → checkName ℙ x ∈ M.carrier) x ?_ hx
  intro x ih hx
  rw [checkName_def]
  refine hM (↥x) (fun y => ZFSet.pair (checkName ℙ y.1) ℙ.one) fun y => ?_
  exact pair_mem_pair M (ih y.1 (ZFSet.rank_lt_of_mem y.2) (M.transitive hx y.2))
    ℙ.one_mem_carrier

/-- Replacement implies that the generic name is internal. -/
public theorem gName_mem_of_replacementClosed {M : TransZFModel.{u}} (ℙ : ForcingPoset M)
    (hM : IsReplacementClosed M) : GName ℙ ∈ M.carrier := by
  rw [GName]
  refine hM (↥ℙ.P) (fun p => ZFSet.pair (checkName ℙ p.1) p.1) fun p => ?_
  exact pair_mem_pair M (checkName_mem_of_replacementClosed hM (ℙ.mem_carrier p.2))
    (ℙ.mem_carrier p.2)

/-- Replacement discharges `NameClosed`. -/
public theorem nameClosed_of_replacementClosed {M : TransZFModel.{u}} (ℙ : ForcingPoset M)
    (hM : IsReplacementClosed M) : NameClosed ℙ where
  checkName_mem hx := checkName_mem_of_replacementClosed hM hx
  gName_mem := gName_mem_of_replacementClosed ℙ hM

/-- **`M ⊆ M[G]`**: every element of `M` is the value of its canonical name. -/
public theorem subset_mgCarrier {M : TransZFModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hN : NameClosed ℙ) (hG : IsMGenericFilter ℙ G) :
    M.carrier ⊆ mgCarrier ℙ G :=
  fun _ hx =>
    ⟨checkName ℙ _, hN.checkName_mem hx, isPName_checkName ℙ _, valG_checkName ℙ hG.one_mem _⟩

/-- The generic filter itself, seen internally, is an element of `M[G]`. -/
public theorem gName_val_mem {M : TransZFModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hN : NameClosed ℙ) : valG G (GName ℙ) ∈ mgCarrier ℙ G :=
  val_mem_mgCarrier hN.gName_mem (isPName_GName ℙ)

/-! ## §7.  Binary names, and the model `M[G]` -/

/-- The name `{⟨σ, 1⟩, ⟨τ, 1⟩}`, which evaluates to the unordered pair
`{valG G σ, valG G τ}`. -/
public noncomputable def upName {M : TransZFModel.{u}} (ℙ : ForcingPoset M)
    (σ τ : ZFSet.{u}) : ZFSet.{u} :=
  {ZFSet.pair σ ℙ.one, ZFSet.pair τ ℙ.one}

public theorem isPName_upName {M : TransZFModel.{u}} {ℙ : ForcingPoset M}
    {σ τ : ZFSet.{u}} (hσ : IsPName ℙ σ) (hτ : IsPName ℙ τ) :
    IsPName ℙ (upName ℙ σ τ) := by
  refine IsPName.intro fun z hz => ?_
  rw [upName, ZFSet.mem_pair] at hz
  rcases hz with rfl | rfl
  · exact ⟨σ, ℙ.one, ℙ.one_mem, rfl, hσ⟩
  · exact ⟨τ, ℙ.one, ℙ.one_mem, rfl, hτ⟩

public theorem upName_mem {M : TransZFModel.{u}} {ℙ : ForcingPoset M} {σ τ : ZFSet.{u}}
    (hσ : σ ∈ M.carrier) (hτ : τ ∈ M.carrier) : upName ℙ σ τ ∈ M.carrier :=
  M.pair_mem (pair_mem_pair M hσ ℙ.one_mem_carrier)
    (pair_mem_pair M hτ ℙ.one_mem_carrier)

public theorem valG_upName {M : TransZFModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hone : ℙ.one ∈ G) (σ τ : ZFSet.{u}) :
    valG G (upName ℙ σ τ) = {valG G σ, valG G τ} := by
  refine ZFSet.ext fun z => ?_
  simp only [mem_valG, ZFSet.mem_pair]
  constructor
  · rintro ⟨σ', p, hp, hpG, rfl⟩
    rw [upName, ZFSet.mem_pair] at hp
    rcases hp with he | he
    · obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
      exact Or.inl rfl
    · obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
      exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨σ, ℙ.one, by rw [upName, ZFSet.mem_pair]; exact Or.inl rfl, hone, rfl⟩
    · exact ⟨τ, ℙ.one, by rw [upName, ZFSet.mem_pair]; exact Or.inr rfl, hone, rfl⟩

/-- **The obligations that make `mgCarrier` a model of ZF**, together with
genericity of `G`.

`generic` and `names` are the data; `union_mem`, `sep_mem` and `powerset_mem`
are the residual obligations on `M[G]`; `carrier_small` records that the ground
model is a *set* rather than a proper class (this is what makes the collection
of internal names a small type, as `GenericExtension.Name` demands).  Everything
else — `transitive`, `omega_mem`, `pair_mem` — is *derived* below. -/
public structure PNameGenericExtension {M : TransZFModel.{u}} (ℙ : ForcingPoset M)
    (G : Set ZFSet.{u}) : Prop where
  /-- `G` is `M`-generic. -/
  generic : IsMGenericFilter ℙ G
  /-- `M` is closed under the name recursion and contains `Ǧ`. -/
  names : NameClosed ℙ
  /-- The ground model is a set. -/
  carrier_small : Small.{u} ↥M.carrier
  /-- `M[G]` is closed under unions. -/
  union_mem : ∀ {a : ZFSet.{u}}, a ∈ mgCarrier ℙ G → ZFSet.sUnion a ∈ mgCarrier ℙ G
  /-- `M[G]` is closed under separation. -/
  sep_mem : ∀ {a : ZFSet.{u}} (p : ZFSet.{u} → Prop), a ∈ mgCarrier ℙ G →
    ZFSet.sep p a ∈ mgCarrier ℙ G
  /-- `M[G]` is closed under power sets. -/
  powerset_mem : ∀ {a : ZFSet.{u}}, a ∈ mgCarrier ℙ G → ZFSet.powerset a ∈ mgCarrier ℙ G

namespace PNameGenericExtension

variable {M : TransZFModel.{u}} {ℙ : ForcingPoset M} {G : Set ZFSet.{u}}

/-- The internal names form a small type: they are a subtype of the ground
model, which is a set. -/
public theorem names_small (E : PNameGenericExtension ℙ G) :
    Small.{u} {τ : ZFSet.{u} // τ ∈ M.carrier ∧ IsPName ℙ τ} := by
  exact @small_of_injective _ ↥M.carrier E.carrier_small
    (fun τ : {τ : ZFSet.{u} // τ ∈ M.carrier ∧ IsPName ℙ τ} =>
      (⟨τ.1, τ.2.1⟩ : ↥M.carrier))
    (fun a b h => Subtype.ext (congrArg (fun z : ↥M.carrier => (z : ZFSet.{u})) h))

/-- `M[G]` is transitive. -/
public theorem transitive (_E : PNameGenericExtension ℙ G) {x y : ZFSet.{u}}
    (hx : x ∈ mgCarrier ℙ G) (hy : y ∈ x) : y ∈ mgCarrier ℙ G := by
  obtain ⟨τ, hτM, hτN, rfl⟩ := hx
  simp only [mem_valG] at hy
  obtain ⟨σ, p, hpτ, -, rfl⟩ := hy
  have hpair : ZFSet.pair σ p ∈ M.carrier := M.transitive hτM hpτ
  have hsing : ({σ} : ZFSet.{u}) ∈ M.carrier := M.transitive hpair (by simp [ZFSet.pair])
  exact val_mem_mgCarrier (M.transitive hsing (by simp)) (IsPName.of_pair_mem hτN hpτ)

/-- `ω ∈ M[G]`. -/
public theorem omega_mem (E : PNameGenericExtension ℙ G) :
    ZFSet.omega ∈ mgCarrier ℙ G := by
  rw [← valG_checkName ℙ E.generic.one_mem ZFSet.omega]
  exact val_mem_mgCarrier (E.names.checkName_mem M.omega_mem) (isPName_checkName ℙ _)

/-- `M[G]` is closed under unordered pairs. -/
public theorem pair_mem (E : PNameGenericExtension ℙ G) {a b : ZFSet.{u}}
    (ha : a ∈ mgCarrier ℙ G) (hb : b ∈ mgCarrier ℙ G) :
    ({a, b} : ZFSet.{u}) ∈ mgCarrier ℙ G := by
  obtain ⟨σ, hσM, hσN, rfl⟩ := ha
  obtain ⟨τ, hτM, hτN, rfl⟩ := hb
  rw [← valG_upName E.generic.one_mem]
  exact val_mem_mgCarrier (upName_mem hσM hτM) (isPName_upName hσN hτN)

/-- **`PNameGenericExtension` is an instance of the blueprinted
`GenericExtension`**: the names are the internal names, shrunk to `Type u`, and
the valuation is `valG G`. -/
public noncomputable def toGenericExtension (E : PNameGenericExtension ℙ G) :
    GenericExtension M := by
  letI := E.names_small
  exact
    { P := ℙ.P
      P_mem := ℙ.P_mem
      Name := Shrink {τ : ZFSet.{u} // τ ∈ M.carrier ∧ IsPName ℙ τ}
      val := fun nm => valG G ((equivShrink _).symm nm).1
      G := G
      G_sub := E.generic.subset
      carrier := mgCarrier ℙ G
      carrier_ext := subset_mgCarrier E.names E.generic
      val_mem := fun nm => by
        obtain ⟨hM, hN⟩ := ((equivShrink _).symm nm).2
        exact val_mem_mgCarrier hM hN
      transitive := fun hx hy => E.transitive hx hy
      omega_mem := E.omega_mem
      pair_mem := fun ha hb => E.pair_mem ha hb
      union_mem := fun ha => E.union_mem ha
      sep_mem := fun p ha => E.sep_mem p ha
      powerset_mem := fun ha => E.powerset_mem ha }

/-- **`M[G]` is a transitive model of ZF**, given the closure obligations. -/
public noncomputable def toTransZFModel (E : PNameGenericExtension ℙ G) :
    TransZFModel.{u} :=
  E.toGenericExtension.toTransZFModel

/-- **`M` embeds in `M[G]`.** -/
public theorem ext_toModel (E : PNameGenericExtension ℙ G) : M ↪ₜ E.toTransZFModel :=
  GenericExtension.ext_toModel E.toGenericExtension

/-- The generic filter, seen internally, is an element of `M[G]`. -/
public theorem gName_mem_model (E : PNameGenericExtension ℙ G) :
    valG G (GName ℙ) ∈ mgCarrier ℙ G :=
  gName_val_mem E.names

end PNameGenericExtension

/-! ## §8.  The Δ-logic hierarchy on `TransZFModel` -/

open DeltaLogic

/-- The full universe as a `TransZFModel`: its carrier is `Set.univ`, so every
closure field holds trivially.  It witnesses `MetaMultiverse.nonempty_model`. -/
public def fullTransZFModel : TransZFModel.{u} where
  carrier := Set.univ
  transitive := fun _ _ => Set.mem_univ _
  omega_mem := Set.mem_univ _
  pair_mem := fun _ _ => Set.mem_univ _
  union_mem := fun _ => Set.mem_univ _
  sep_mem := fun _ _ => Set.mem_univ _
  powerset_mem := fun _ => Set.mem_univ _

/-- **`TransZFModel` is a transitive meta-multiverse**, with `TransExt` as
generic extension.  This is `MetaMultiverseTrans` instantiated on the internal
models of `ImproveModel`. -/
public instance instMetaMultiverseTrans : MetaMultiverseTrans.{u + 1} TransZFModel.{u} where
  nonempty_model := ⟨fullTransZFModel⟩
  IsGenericExtension := TransExt
  ext_refl := transExt_refl
  ext_trans := fun h₁ h₂ => transExt_trans h₁ h₂

/-- `M[G]` adds a real *and* extends `M`.  `TransZFStabilizationAndCanon.AddsReal`
alone carries no inclusion, which `SymbolicMultiverse.addsReal_imp_ext` needs. -/
public structure AddsRealExt (M N : TransZFModel.{u}) : Prop where
  /-- A new subset of `ω` appears. -/
  addsReal : TransZFStabilizationAndCanon.AddsReal M N
  /-- The extension relation holds. -/
  ext : TransExt M N

/-- **`TransZFModel` is a transitive symbolic multiverse**: the admissible space
is `Set.univ`, and the trajectory of a model is coded by the constant zero
sequence (which is legitimate — injectivity of `encode` is *not* required by
`SymbolicMultiverseTrans`). -/
public instance instSymbolicMultiverseTrans :
    SymbolicMultiverseTrans.{u + 1} TransZFModel.{u} where
  nonempty_model := ⟨fullTransZFModel⟩
  IsGenericExtension := TransExt
  ext_refl := transExt_refl
  ext_trans := fun h₁ h₂ => transExt_trans h₁ h₂
  AddsReal := AddsRealExt
  addsReal_imp_ext := fun h => h.ext
  AdmissibleSpace := Set.univ
  isClosed_admissible := isClosed_univ
  shift_invariant := fun _ => Set.mem_univ _
  encode := fun _ _ => 0
  encode_mem := fun _ => Set.mem_univ _
  encode_shift := fun _ => (baireShift_const 0).symm

/-! ### The canonical complexity `Ccanon` as an admissible complexity -/

/-- The two-step trajectory `M, N, N, N, …` attached to an extension `M ↪ₜ N`.

It exists so that the trajectory-level lemmas of `ImproveModel`
(`canon_stabilizes_from`, `powersetOmega_eq_of_noNewRealsFrom`) become available
for a *single* extension step. -/
public abbrev twoStepTrajectory {M N : TransZFModel.{u}} (h : TransExt M N) :
    TransZFTrajectory.{u} where
  model := fun n => Nat.rec M (fun _ _ => N) n
  step_ext := fun n => by
    cases n with
    | zero => exact h
    | succ _ => exact transExt_refl N

/-- **An extension that adds no subset of `ω` leaves `Ccanon` unchanged.**

This is the `AdmissibleComplexity.inv_of_trivial` field of `Ccanon`.  The proof
routes through `powersetOmega_eq_of_noNewRealsFrom` on the two-step trajectory:
`¬ AddsReal M N` is exactly the hypothesis of `NoNewRealsFrom … 0`, and the
stabilisation of `𝒫(ω)` gives the stabilisation of `continuum_internal`, hence of
`Ccanon`. -/
public theorem CanonInvariant {M N : TransZFModel.{u}} (hExt : TransExt M N)
    (hNoNew : ¬ AddsRealExt M N) : Ccanon M = Ccanon N := by
  have hNoReal : ¬ TransZFStabilizationAndCanon.AddsReal M N :=
    fun hA => hNoNew ⟨hA, hExt⟩
  have hNoNew' : NoNewRealsFrom (twoStepTrajectory hExt) 0 := by
    intro n _
    cases n with
    | zero =>
      exact fun hcon => by
        obtain ⟨r, hr, hr'⟩ := hcon
        exact hr' hr
    | succ _ => simpa using hNoReal
  have hP := powersetOmega_eq_of_noNewRealsFrom (twoStepTrajectory hExt)
    (k := 0) (n := 1) hNoNew' (by norm_num)
  have hstep : continuum_internal ((twoStepTrajectory hExt).model 0) =
      continuum_internal ((twoStepTrajectory hExt).model 1) := by
    unfold continuum_internal
    rw [hP]
  unfold Ccanon
  exact congrArg Cardinal.ord hstep

/-- **`Ccanon` is bounded by `(ℵ₀).ord` on a countable model.**  The external
cardinality of `𝒫(ω)^M` is at most the cardinality of the carrier, and a
countable carrier has cardinality `≤ ℵ₀`.  This is the degeneracy that makes
`StrictCanon` unprovable: `Ccanon` cannot exceed `(ℵ₀).ord` on countable models,
so it cannot record the `ℵ₀ → ℵ₁` jump that forcing is meant to produce. -/
public theorem Ccanon_le_of_countable {M : TransZFModel.{u}} (h : M.carrier.Countable) :
    Ccanon M ≤ (Cardinal.aleph (0 : Ordinal.{u + 1})).ord := by
  have hmk : continuum_internal M ≤ Cardinal.mk M.carrier := by
    unfold continuum_internal
    refine Cardinal.mk_le_of_injective
      (f := fun x : {x : ZFSet.{u} // x ∈ powersetOmega M} =>
        (⟨x.1, (mem_powersetOmega_iff.mp x.2).1⟩ : M.carrier)) ?_
    intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : M.carrier => (z : ZFSet.{u})) hxy
  have hnum : Cardinal.mk M.carrier ≤ Cardinal.aleph (0 : Ordinal.{u + 1}) := by
    simpa using (Cardinal.le_aleph0_iff_set_countable (s := M.carrier)).mpr h
  unfold Ccanon
  exact Cardinal.ord_le_ord.mpr (le_trans hmk hnum)

/-- **The one bridge fact that has to be assumed**: a new subset of `ω` strictly
increases the canonical complexity.

It is not a theorem, and cannot be: on countable models `|𝒫(ω)^M| ≤ ℵ₀` on both
sides, so `Ccanon M = Ccanon N` even though a real is added — the same degeneracy
that `not_ch_internal_ext_of_countable` records.  `mono` and `inv_of_trivial`
are proved, from `Ccanon_mono` and `CanonInvariant`. -/
public def StrictCanon : Prop :=
  ∀ {M N : TransZFModel.{u}}, AddsRealExt M N → Ccanon M < Ccanon N

/-- **The canonical complexity as an admissible complexity**, given the
strict-growth hypothesis.  `mono` is discharged by `Ccanon_mono` and
`inv_of_trivial` by `CanonInvariant`. -/
public noncomputable def transZFAdmissibleComplexity (hstrict : StrictCanon.{u}) :
    AdmissibleComplexity.{u + 1} TransZFModel.{u} where
  val := Ccanon
  mono := fun hExt => Ccanon_mono hExt
  strict_of_addsReal := fun hA => hstrict hA
  inv_of_trivial := fun hExt hNo => CanonInvariant hExt hNo

/-- **Irreversibility of `Ccanon`**: no generic extension decreases the canonical
complexity.  This is `DeltaLogic.AdmissibleComplexity.irreversible` for
`TransZFModel`; that lemma is not exported from `DeltaLogicBase` (it is a
`theorem` without `public`), so it is restated and reproved here by the same
one-line argument. -/
public theorem transZF_canon_irreversible {M N : TransZFModel.{u}} (h : TransExt M N) :
    ¬ (Ccanon N < Ccanon M) :=
  not_lt_of_ge (Ccanon_mono h)

/-- **Cohen extensions never decrease `Ccanon`.** -/
public theorem cohen_addsReal_and_canon_mono {M N : TransZFModel.{u}}
    (h : AddsRealExt M N) : AddsRealExt M N ∧ Ccanon M ≤ Ccanon N :=
  ⟨h, Ccanon_mono h.ext⟩

/-- **Cohen extensions add a real and strictly increase `Ccanon`**, given the
strict-growth hypothesis.  The two halves are kept separate because only
monotonicity is unconditional. -/
public theorem cohen_addsReal_and_strict_canon {M N : TransZFModel.{u}}
    (hstrict : StrictCanon.{u}) (hA : AddsRealExt M N) :
    AddsRealExt M N ∧ Ccanon M < Ccanon N :=
  ⟨hA, hstrict hA⟩

/-- **`CH` is `Δ`-false beyond its threshold**, on `TransZFModel`: if `φ` is the
threshold predicate of `Ccanon` at `α` and `α < κ`, then any trajectory whose
canonical complexity is unbounded below `κ` has `φ` eventually false, hence
`Δ`-false.  This is `DeltaLogic.deltaFalse_of_lt_kappa` instantiated on
`TransZFModel`. -/
public theorem transZF_ch_deltaFalse_of_lt_kappa (hstrict : StrictCanon.{u})
    {φ : Sentence TransZFModel.{u}} {α κ : Ordinal.{u + 1}}
    (hTh : ∀ M : TransZFModel.{u}, φ M ↔ Ccanon M < α) (hακ : α < κ)
    (T : Trajectory TransZFModel.{u})
    (hBound : BoundedUnboundedComplexity (transZFAdmissibleComplexity hstrict) T κ) :
    T.DeltaFalse φ :=
  deltaFalse_of_lt_kappa (C := transZFAdmissibleComplexity hstrict) hTh hακ T hBound

/-! ### The modal frame of forcing over `TransZFModel` -/

/-- **The Kripke frame of forcing over `TransZFModel`.**

States are transitive models, the atomic programs all denote the generic-extension
relation `↪ₜ` (this is the only atom of the frame), atomic formulas are supplied
by `val`, and `□_as` quantifies over the models whose canonical complexity is at
least `α`.  Asymptotic typicality is invariant because `Ccanon` is monotone along
`↪ₜ` (`Ccanon_mono`). -/
public noncomputable def transZFKripke (α : Ordinal.{u + 1})
    (AtomF AtomP : Type (u + 1)) (val : AtomF → TransZFModel.{u} → Prop) :
    DeltaModalDynamic.KripkeForcingModel (TransZFModel.{u}) AtomF AtomP where
  relAtom _ M N := M ↪ₜ N
  satAtom a M := val a M
  asTypical M := α ≤ Ccanon M
  as_invariant_atom := by
    intro _ w v hw hv
    exact le_trans hw (Ccanon_mono hv)

/-- **Soundness of the dynamic modal logic of forcing on `TransZFModel`**: every
derivable PDL law is valid on the frame `transZFKripke`.  This is
`DeltaModalDynamic.soundness` specialised to the forcing frame. -/
public theorem transZF_soundness (α : Ordinal.{u + 1})
    (AtomF AtomP : Type (u + 1)) (val : AtomF → TransZFModel.{u} → Prop)
    {φ : DeltaModalDynamic.DynModalFormula AtomF AtomP}
    (h : DeltaModalDynamic.Derivable φ) :
    DeltaModalDynamic.ValidOn (transZFKripke α AtomF AtomP val) φ :=
  DeltaModalDynamic.soundness (transZFKripke α AtomF AtomP val) h

/-! ## §9.  Internal bijections and the internal Lévy collapse

The `@[expose]` annotations on `IsInternalMap`, `IsInternalBij`, `InternalBij`,
`IsInternalOrdinal`, `IsInternalOmega1`, `CH_internal`, `AddsReal`,
`NoNewRealsFrom`, `continuum_internal` and `Ccanon` make these definitions
transparent here, so bijections can be composed and `CH_internal` can be
destructured. -/

/-- The graph witnessing an internal bijection belongs to the model, and is a
total functional relation `a → b` that is surjective onto `b`. -/
public theorem InternalBij.exists_internal_witness {M : TransZFModel.{u}}
    {a b : ZFSet.{u}} (h : InternalBij M a b) :
    ∃ f : ZFSet.{u}, f ∈ M.carrier ∧ ZFSet.IsFunc a b f ∧
      (∀ y ∈ b, ∃ x ∈ a, ZFSet.pair x y ∈ f) := by
  obtain ⟨f, ⟨hfM, hfsub, hfex⟩, hfsurj, -⟩ := h
  exact ⟨f, hfM, ⟨hfsub, hfex⟩, hfsurj⟩

/-- **Internal bijections compose.**  The composite graph is the internal set of
pairs `⟨x, z⟩` for which some `y` links `x` to `z`; it is an element of `M` by
`pairSep_mem`.  Membership of `a` and `c` in the model is needed to bound that
separation — `IsInternalBij` constrains only the graph, not its domain. -/
public theorem InternalBij.trans {M : TransZFModel.{u}} {a b c : ZFSet.{u}}
    (ha : a ∈ M.carrier) (hc : c ∈ M.carrier)
    (hab : InternalBij M a b) (hbc : InternalBij M b c) : InternalBij M a c := by
  obtain ⟨f, ⟨hfM, hfsub, hfex⟩, hfsurj, hfinj⟩ := hab
  obtain ⟨g, ⟨hgM, hgsub, hgex⟩, hgsurj, hginj⟩ := hbc
  have hfprod : ∀ {x y : ZFSet.{u}}, ZFSet.pair x y ∈ f → x ∈ a ∧ y ∈ b :=
    fun hxy => ZFSet.pair_mem_prod.mp (hfsub hxy)
  have hgprod : ∀ {x y : ZFSet.{u}}, ZFSet.pair x y ∈ g → x ∈ b ∧ y ∈ c :=
    fun hxy => ZFSet.pair_mem_prod.mp (hgsub hxy)
  set h : ZFSet.{u} := ZFSet.pairSep (fun x z => ∃ y : ZFSet.{u},
      ZFSet.pair x y ∈ f ∧ ZFSet.pair y z ∈ g) a c with hh
  have hmem : h ∈ M.carrier := pairSep_mem M ha hc _
  have memcomp : ∀ {x z : ZFSet.{u}}, ZFSet.pair x z ∈ h ↔
      ∃ y : ZFSet.{u}, ZFSet.pair x y ∈ f ∧ ZFSet.pair y z ∈ g := by
    intro x z
    rw [hh, ZFSet.mem_pairSep]
    constructor
    · rintro ⟨x', _, z', _, he, y, hxy, hyz⟩
      rw [ZFSet.pair_inj] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨y, hxy, hyz⟩
    · rintro ⟨y, hxy, hyz⟩
      exact ⟨x, (hfprod hxy).1, z, (hgprod hyz).2, rfl, y, hxy, hyz⟩
  refine ⟨h, ⟨hmem, ?_, ?_⟩, ?_, ?_⟩
  · -- the composite graph is contained in `a × c`
    intro z hz
    rw [hh, ZFSet.mem_pairSep] at hz
    obtain ⟨x, hx, z', _, rfl, y, hxy, hyz⟩ := hz
    exact ZFSet.pair_mem_prod.mpr ⟨hx, (hgprod hyz).2⟩
  · -- totality and uniqueness
    intro x hx
    obtain ⟨y, hxy, huniq⟩ := hfex x hx
    obtain ⟨z, hyz, zuq⟩ := hgex y (hfprod hxy).2
    refine ⟨z, memcomp.mpr ⟨y, hxy, hyz⟩, ?_⟩
    intro z' hz'
    rw [memcomp] at hz'
    obtain ⟨y', hx'y', hy'z'⟩ := hz'
    rw [huniq y' hx'y'] at hy'z'
    exact zuq z' hy'z'
  · -- surjectivity onto `c`
    intro z hz
    obtain ⟨y, hyb, hyz⟩ := hgsurj z hz
    obtain ⟨x, hxa, hxy⟩ := hfsurj y hyb
    exact ⟨x, hxa, memcomp.mpr ⟨y, hxy, hyz⟩⟩
  · -- injectivity
    intro x₁ hx₁ x₂ hx₂ z hz₁ hz₂
    rw [memcomp] at hz₁ hz₂
    obtain ⟨y₁, hx₁y₁, hy₁z⟩ := hz₁
    obtain ⟨y₂, hx₂y₂, hy₂z⟩ := hz₂
    have hEq : y₁ = y₂ :=
      hginj y₁ (hfprod hx₁y₁).2 y₂ (hfprod hx₂y₂).2 z hy₁z hy₂z
    rw [hEq] at hx₁y₁
    exact hfinj x₁ hx₁ x₂ hx₂ y₂ hx₁y₁ hx₂y₂

/-- **No subset of `ω` is lost in an extension**: the reals of `M` are reals of
any model whose carrier contains `M.carrier`. -/
public theorem powersetOmega_subset {M N : TransZFModel.{u}}
    (h : M.carrier ⊆ N.carrier) : powersetOmega M ⊆ powersetOmega N := by
  intro x hx
  rw [mem_powersetOmega_iff] at hx ⊢
  exact ⟨h hx.1, mem_powersetOmegaObj.mpr (mem_powersetOmegaObj.mp hx.2)⟩

/-- **The internal Lévy collapse.**

Let `κ` be an ordinal of `M` that is *not* internally countable there
(`¬ InternalBij M ω κ`), and suppose that in the extension `N` there is an
internal bijection `f ∈ N.carrier` between `ω` and `κ`
(`InternalBij N ω κ`).  Then

* `κ` remains an ordinal of `M` and stays non-countable *in `M`*;
* it becomes internally countable *in `N`* — the witness `f` is in `N.carrier`
  by `InternalBij.exists_internal_witness`;
* no subset of `ω` is lost along the way, `𝒫(ω)^M ⊆ 𝒫(ω)^N`.

The first two conjuncts restate the hypotheses; the content of the lemma is that
the collapse is *compatible* with the extension, i.e. the last conjunct, and the
payoff for `CH` is `levy_collapse_refutes_ch_internal` below. -/
public theorem levy_collapse_internalBij {M N : TransZFModel.{u}} {κ : ZFSet.{u}}
    (hsub : M.carrier ⊆ N.carrier) (hκ : κ ∈ M.carrier)
    (hnot : ¬ InternalBij M ZFSet.omega κ) (hbij : InternalBij N ZFSet.omega κ) :
    κ ∈ M.carrier ∧ ¬ InternalBij M ZFSet.omega κ ∧ InternalBij N ZFSet.omega κ ∧
      powersetOmega M ⊆ powersetOmega N :=
  ⟨hκ, hnot, hbij, powersetOmega_subset hsub⟩

/-- **The internal Lévy collapse on `M ↪ₜ M[G]`.**

The extension is `M[G]` from Part 1.  If `κ` is an ordinal of `M` that is not
internally countable there, and `M[G]` carries an internal bijection between `ω`
and `κ`, then `κ` becomes internally countable in `M[G]` and **no real of `M` is
lost**: `𝒫(ω)^M ⊆ 𝒫(ω)^{M[G]}`.  This is the `powersetOmega`-phrased form; the
carrier inclusion `M.carrier ⊆ M[G].carrier` that it rests on is the unfolding of
`M ↪ₜ M[G]`. -/
public theorem levy_collapse_mgCarrier {M : TransZFModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (E : PNameGenericExtension ℙ G) {κ : ZFSet.{u}}
    (hκ : κ ∈ M.carrier) (hnot : ¬ InternalBij M ZFSet.omega κ)
    (hbij : InternalBij E.toTransZFModel ZFSet.omega κ) :
    M ↪ₜ E.toTransZFModel ∧ κ ∈ M.carrier ∧ ¬ InternalBij M ZFSet.omega κ ∧
      InternalBij E.toTransZFModel ZFSet.omega κ ∧
      powersetOmega M ⊆ powersetOmega E.toTransZFModel :=
  ⟨E.ext_toModel, levy_collapse_internalBij E.ext_toModel hκ hnot hbij⟩

/-- **The Lévy collapse refutes `CH_internal`.**  If the continuum of `N` is in
internal bijection with `ω`, then it cannot be in internal bijection with `ω₁^N`:
composing the two internal bijections would put `ω` in bijection with `ω₁^N`,
which `IsInternalOmega1` excludes. -/
public theorem levy_collapse_refutes_ch_internal {N : TransZFModel.{u}}
    (h : InternalBij N ZFSet.omega (powersetOmegaObj N)) : ¬ CH_internal N := by
  intro hCH
  obtain ⟨w, hw, hbij⟩ := hCH
  exact hw.2.1 (InternalBij.trans N.omega_mem hw.1.1 h hbij)

/-! ## §10.  Note on the one remaining hypothesis

`StrictCanon` is the only fact still carried as a hypothesis, and it is not a
gap in the formalisation but a statement that cannot be expected to hold:
`Ccanon_le_of_countable` shows `Ccanon M ≤ (ℵ₀).ord` whenever the carrier of `M`
is countable, so the *external* cardinality of `𝒫(ω)^M` is pinned below `ℵ₁` and
cannot record the `ℵ₀ → ℵ₁` jump that forcing is meant to produce.  A complexity
that witnesses strict growth has to be defined **internally** (as
`InternalBij M ω w`, i.e. through `CH_internal`), not through the external
cardinality of the model's reals.

Everything else in the Δ-logic hierarchy on `TransZFModel` is unconditional:
`mono` (`Ccanon_mono`), `inv_of_trivial` (`CanonInvariant`), irreversibility
(`transZF_canon_irreversible`), `deltaFalse_of_lt_kappa`
(`transZF_ch_deltaFalse_of_lt_kappa`), and soundness of the dynamic modal logic
(`transZF_soundness`).

`TransExt` is exposed as well, so `M ↪ₜ N` and `M.carrier ⊆ N.carrier` are
interchangeable here; `levy_collapse_mgCarrier` accordingly concludes
`powersetOmega M ⊆ powersetOmega M[G]` verbatim.
-/

/-! ## §11. Cohen forcing and Rasiowa–Sikorski -/

/-- The von Neumann natural numbers as `ZFSet`s: `natZ 0 = ∅` and
`natZ (n+1) = insert (natZ n) (natZ n)`. -/
public noncomputable def natZ : ℕ → ZFSet.{u}
  | 0 => ∅
  | n + 1 => insert (natZ n) (natZ n)

public theorem natZ_zero : natZ (0 : ℕ) = (∅ : ZFSet.{u}) := by simp [natZ]

public theorem natZ_succ (n : ℕ) : natZ (n + 1) = insert (natZ n) (natZ n) := by
  simp [natZ]

public theorem natZ_eq_mk (n : ℕ) : natZ n = ZFSet.mk (PSet.ofNat n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show insert (natZ n) (natZ n) = ZFSet.mk (PSet.ofNat (n + 1))
      rw [ih]; rfl

public theorem natZ_mem_omega (n : ℕ) : natZ n ∈ ZFSet.omega := by
  induction n with
  | zero => exact ZFSet.omega_zero
  | succ n ih => exact ZFSet.omega_succ ih

public theorem natZ_rank (n : ℕ) : ZFSet.rank (natZ n) = (n : Ordinal.{u}) := by
  induction n with
  | zero => simp [natZ]
  | succ n ih =>
      show ZFSet.rank (insert (natZ n) (natZ n)) = ((n + 1 : ℕ) : Ordinal.{u})
      rw [ZFSet.rank_insert, ih, Nat.cast_add, Nat.cast_one]
      simp

public theorem natZ_injective : Function.Injective (natZ : ℕ → ZFSet.{u}) := by
  intro m n h
  have hrank := congrArg ZFSet.rank h
  rw [natZ_rank, natZ_rank] at hrank
  exact_mod_cast hrank

public theorem mem_natZ_iff {x : ZFSet.{u}} {n : ℕ} :
    x ∈ natZ n ↔ ∃ k < n, x = natZ k := by
  induction n with
  | zero => simp [natZ]
  | succ n ih =>
      show x ∈ insert (natZ n) (natZ n) ↔ ∃ k < n + 1, x = natZ k
      rw [ZFSet.mem_insert_iff, ih]
      constructor
      · rintro (rfl | ⟨k, hk, rfl⟩)
        · exact ⟨n, Nat.lt_succ_self n, rfl⟩
        · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact Or.inr ⟨k, hlt, rfl⟩
        · exact Or.inl rfl

public theorem natZ_mem_natZ_iff {m n : ℕ} : natZ m ∈ natZ n ↔ m < n := by
  rw [mem_natZ_iff]
  constructor
  · rintro ⟨k, hk, h⟩
    have := natZ_injective h
    subst this
    exact hk
  · intro h
    exact ⟨m, h, rfl⟩

public theorem natZ_subset_natZ_iff {m k : ℕ} : natZ m ⊆ natZ k ↔ m ≤ k := by
  constructor
  · intro h
    by_contra hle
    have hlt : k < m := Nat.lt_of_not_le hle
    have hm : natZ k ∈ natZ m := natZ_mem_natZ_iff.mpr hlt
    have hk : natZ k ∈ natZ k := h hm
    exact (natZ_mem_natZ_iff.mp hk).false
  · intro h x hx
    rw [mem_natZ_iff] at hx ⊢
    obtain ⟨j, hj, rfl⟩ := hx
    exact ⟨j, lt_of_lt_of_le hj h, rfl⟩

public theorem natZ_subset_omega (n : ℕ) : natZ n ⊆ ZFSet.omega := by
  intro x hx
  rw [mem_natZ_iff] at hx
  obtain ⟨j, _, rfl⟩ := hx
  exact natZ_mem_omega j

public theorem mem_omega_iff {x : ZFSet.{u}} : x ∈ ZFSet.omega ↔ ∃ n : ℕ, x = natZ n := by
  constructor
  · intro h
    rw [ZFSet.omega] at h
    have hx : x = ZFSet.mk x.out := (ZFSet.mk_out x).symm
    rw [hx] at h
    rw [ZFSet.mk_mem_iff] at h
    rw [PSet.mem_def] at h
    obtain ⟨b, hb⟩ := h
    change ULift ℕ at b
    have hb' : PSet.Equiv x.out (PSet.ofNat b.down) := hb
    refine ⟨b.down, ?_⟩
    calc x = ZFSet.mk x.out := (ZFSet.mk_out x).symm
      _ = ZFSet.mk (PSet.ofNat b.down) := ZFSet.sound hb'
      _ = natZ b.down := (natZ_eq_mk b.down).symm
  · rintro ⟨n, rfl⟩
    exact natZ_mem_omega n

/-- The two-element set `2 = {∅, {∅}}`, the codomain of Cohen conditions. -/
public noncomputable def cohenTwo : ZFSet.{u} := natZ 2

/-- Embedding of `Bool` into `ZFSet`: `false ↦ ∅`, `true ↦ {∅}`. -/
public noncomputable def boolZ : Bool → ZFSet.{u}
  | true => natZ 1
  | false => natZ 0

public theorem mem_cohenTwo_iff {x : ZFSet.{u}} : x ∈ cohenTwo ↔ ∃ b : Bool, x = boolZ b := by
  unfold cohenTwo
  rw [mem_natZ_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    interval_cases k
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · rintro ⟨b, rfl⟩
    cases b
    · exact ⟨0, by norm_num, rfl⟩
    · exact ⟨1, by norm_num, rfl⟩

public theorem boolZ_mem_cohenTwo (b : Bool) : boolZ b ∈ cohenTwo := by
  rw [mem_cohenTwo_iff]; exact ⟨b, rfl⟩

public theorem boolZ_injective : Function.Injective (boolZ : Bool → ZFSet.{u}) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exfalso
    have h' : natZ 0 = natZ 1 := by simpa [boolZ] using h
    exact absurd (natZ_injective h') (by norm_num)
  · exfalso
    have h' : natZ 1 = natZ 0 := by simpa [boolZ] using h
    exact absurd (natZ_injective h') (by norm_num)
  · rfl

public theorem isFunc_mem_dom {x y f z w : ZFSet.{u}} (h : ZFSet.IsFunc x y f)
    (hw : ZFSet.pair z w ∈ f) : z ∈ x := by
  have hsub := h.1 hw
  rw [ZFSet.mem_prod] at hsub
  obtain ⟨a, ha, b, hb, heq⟩ := hsub
  rw [ZFSet.pair_inj] at heq
  rw [heq.1]
  exact ha

public theorem isFunc_mem_cod {x y f z w : ZFSet.{u}} (h : ZFSet.IsFunc x y f)
    (hw : ZFSet.pair z w ∈ f) : w ∈ y := by
  have hsub := h.1 hw
  rw [ZFSet.mem_prod] at hsub
  obtain ⟨a, ha, b, hb, heq⟩ := hsub
  rw [ZFSet.pair_inj] at heq
  rw [heq.2]
  exact hb

public theorem isFunc_value_unique {x y f z w₁ w₂ : ZFSet.{u}} (h : ZFSet.IsFunc x y f)
    (h1 : ZFSet.pair z w₁ ∈ f) (h2 : ZFSet.pair z w₂ ∈ f) : w₁ = w₂ := by
  have hz : z ∈ x := isFunc_mem_dom h h1
  obtain ⟨w, _, huniq⟩ := h.2 z hz
  exact (huniq w₁ h1).trans (huniq w₂ h2).symm

open Classical in
public noncomputable def funcVal (f z : ZFSet.{u}) : ZFSet.{u} :=
  if h : ∃ w, ZFSet.pair z w ∈ f then Classical.choose h else ∅

public theorem isFunc_funcVal_eq {x y f z w : ZFSet.{u}} (h : ZFSet.IsFunc x y f)
    (hw : ZFSet.pair z w ∈ f) : funcVal f z = w := by
  have hex : ∃ w', ZFSet.pair z w' ∈ f := ⟨w, hw⟩
  simp only [funcVal, dif_pos hex]
  exact isFunc_value_unique h (Classical.choose_spec hex) hw

public theorem isFunc_funcVal_mem {x y f z : ZFSet.{u}} (h : ZFSet.IsFunc x y f)
    (hz : z ∈ x) : funcVal f z ∈ y := by
  obtain ⟨w, hw, _⟩ := h.2 z hz
  rw [isFunc_funcVal_eq h hw]
  exact isFunc_mem_cod h hw

/-- The concrete set of Cohen conditions `Add(ω, 1)`: finite partial functions
from `ω` to `2`, encoded as ZFSet functions `f : natZ n → cohenTwo`. -/
public noncomputable def CohenCondSet : ZFSet.{u} :=
  ZFSet.sep (fun f => ∃ n : ℕ, ZFSet.IsFunc (natZ n) cohenTwo f)
    (ZFSet.powerset (ZFSet.prod ZFSet.omega cohenTwo))

/-- The type of finite Cohen conditions `Add(ω, 1)`, packaged as the subtype
of `ZFSet` consisting of elements of `CohenCondSet`. -/
public abbrev CohenCond : Type (u + 1) := { f : ZFSet.{u} // f ∈ CohenCondSet }

public theorem mem_CohenCondSet_iff {f : ZFSet.{u}} :
    f ∈ CohenCondSet ↔ ∃ n : ℕ, ZFSet.IsFunc (natZ n) cohenTwo f := by
  unfold CohenCondSet
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨_, n, hn⟩; exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    refine ⟨?_, n, hn⟩
    rw [ZFSet.mem_powerset]
    intro z hz
    have hsub := hn.1 hz
    rw [ZFSet.mem_prod] at hsub ⊢
    obtain ⟨a, ha, b, hb, heq⟩ := hsub
    exact ⟨a, natZ_subset_omega n ha, b, hb, heq⟩

public theorem cohenTwo_mem_carrier (M : TransZFModel.{u}) : cohenTwo ∈ M.carrier :=
  M.transitive M.omega_mem (natZ_mem_omega 2)

public theorem prod_omega_cohenTwo_mem_carrier (M : TransZFModel.{u}) :
    ZFSet.prod ZFSet.omega cohenTwo ∈ M.carrier := by
  unfold ZFSet.prod
  exact pairSep_mem M M.omega_mem (cohenTwo_mem_carrier M) _

public theorem CohenCondSet_mem_carrier (M : TransZFModel.{u}) : CohenCondSet ∈ M.carrier := by
  unfold CohenCondSet
  exact M.sep_mem _ (M.powerset_mem (prod_omega_cohenTwo_mem_carrier M))

public noncomputable def cohenOne : ZFSet.{u} := (∅ : ZFSet.{u})

public theorem isFunc_empty : ZFSet.IsFunc (∅ : ZFSet.{u}) cohenTwo (∅ : ZFSet.{u}) := by
  constructor
  · intro z hz; exact absurd hz (ZFSet.notMem_empty z)
  · intro z hz; exact absurd hz (ZFSet.notMem_empty z)

public theorem cohenOne_mem_CohenCondSet : cohenOne ∈ CohenCondSet := by
  rw [mem_CohenCondSet_iff]
  refine ⟨0, ?_⟩
  exact isFunc_empty

/-- **Concrete Cohen forcing `Add(ω, 1)`** as an internal forcing notion in `M`.
The carrier is `CohenCondSet ∈ M.carrier`, the order is extension of graphs
(`le p q := q ⊆ p`), the top condition is the empty function `cohenOne = ∅`. -/
public noncomputable def cohenForcingPoset (M : TransZFModel.{u}) : ForcingPoset M where
  P := CohenCondSet
  P_mem := CohenCondSet_mem_carrier M
  le := fun p q => q ⊆ p
  one := cohenOne
  one_mem := cohenOne_mem_CohenCondSet
  le_refl := by intro p _ x hx; exact hx
  le_trans := by intro p q r _ _ _ hpq hqr x hx; exact hpq (hqr hx)
  one_le := by intro p _; exact ZFSet.empty_subset p

/-- The two one-point conditions forcing the value of the `0`-th Cohen
coordinate to `b`. -/
public noncomputable def cohenZero (b : Bool) : ZFSet.{u} :=
  ({ZFSet.pair (natZ 0) (boolZ b)} : ZFSet.{u})

public theorem isFunc_cohenZero (b : Bool) :
    ZFSet.IsFunc (natZ 1) cohenTwo (cohenZero b) := by
  constructor
  · intro z hz
    simp only [cohenZero, ZFSet.mem_singleton] at hz
    rw [hz]
    exact ZFSet.pair_mem_prod.mpr ⟨natZ_mem_natZ_iff.mpr (by norm_num), boolZ_mem_cohenTwo b⟩
  · intro z hz
    rw [show natZ 1 = insert (natZ 0) (natZ 0) from rfl, ZFSet.mem_insert_iff] at hz
    have hz0 : z = natZ 0 := by
      rcases hz with rfl | hz
      · rfl
      · exact absurd hz (ZFSet.notMem_empty z)
    subst hz0
    refine ⟨boolZ b, ?_, ?_⟩
    · simp [cohenZero]
    · intro w hw
      simp only [cohenZero, ZFSet.mem_singleton, ZFSet.pair_inj] at hw
      exact hw.2

public theorem cohenZero_mem_CohenCondSet (b : Bool) : cohenZero b ∈ CohenCondSet := by
  rw [mem_CohenCondSet_iff]
  exact ⟨1, isFunc_cohenZero b⟩

/-- **Non-triviality**: the one-point conditions `cohenZero true` and
`cohenZero false` have no common extension in `CohenCondSet`. -/
public theorem cohenZero_incompatible :
    ¬ ∃ r : ZFSet.{u}, r ∈ CohenCondSet ∧ cohenZero true ⊆ r ∧ cohenZero false ⊆ r := by
  rintro ⟨r, hr, htrue, hfalse⟩
  rw [mem_CohenCondSet_iff] at hr
  obtain ⟨m, hm⟩ := hr
  have h1 : ZFSet.pair (natZ 0) (boolZ true) ∈ r := by
    apply htrue
    simp [cohenZero]
  have h2 : ZFSet.pair (natZ 0) (boolZ false) ∈ r := by
    apply hfalse
    simp [cohenZero]
  have hval := isFunc_value_unique hm h1 h2
  have := boolZ_injective hval
  exact Bool.noConfusion this




open Classical in
public noncomputable def extendFun (m j : ℕ) (bv : Bool) (f z : ZFSet.{u}) : ZFSet.{u} :=
  if z ∈ natZ m then funcVal f z
  else if z = natZ j then boolZ bv
  else boolZ false

/-- **Extension lemma**: every condition on `natZ m` extends to a condition
on `natZ k` taking the prescribed value `boolZ bv` at the fresh coordinate
`natZ j` (`m ≤ j < k`). -/
public theorem isFunc_extend_fresh {m k j : ℕ} {f : ZFSet.{u}} {bv : Bool}
    (hf : ZFSet.IsFunc (natZ m) cohenTwo f) (hmj : m ≤ j) (hjk : j < k) :
    ∃ q : ZFSet.{u}, ZFSet.IsFunc (natZ k) cohenTwo q ∧ f ⊆ q ∧
      ZFSet.pair (natZ j) (boolZ bv) ∈ q := by
  have hdef : ZFSet.Definable₁ (extendFun m j bv f) := Classical.allZFSetDefinable _
  refine ⟨ZFSet.map (extendFun m j bv f) (natZ k), ?_, ?_, ?_⟩
  · rw [ZFSet.map_isFunc]
    intro z hz
    unfold extendFun
    by_cases hzm : z ∈ natZ m
    · rw [if_pos hzm]
      exact isFunc_funcVal_mem hf hzm
    · rw [if_neg hzm]
      by_cases hzj : z = natZ j
      · rw [if_pos hzj]
        exact boolZ_mem_cohenTwo bv
      · rw [if_neg hzj]
        exact boolZ_mem_cohenTwo false
  · intro w hw
    have hsub := hf.1 hw
    rw [ZFSet.mem_prod] at hsub
    obtain ⟨a, ha, b, hb, rfl⟩ := hsub
    rw [ZFSet.mem_map]
    obtain ⟨k', hk', rfl⟩ := mem_natZ_iff.mp ha
    refine ⟨natZ k', ?_, ?_⟩
    · exact natZ_mem_natZ_iff.mpr (lt_of_lt_of_le hk' (le_trans hmj (le_of_lt hjk)))
    · have hval : extendFun m j bv f (natZ k') = b := by
        unfold extendFun
        rw [if_pos ha]
        exact isFunc_funcVal_eq hf hw
      rw [hval]
  · rw [ZFSet.mem_map]
    refine ⟨natZ j, natZ_mem_natZ_iff.mpr hjk, ?_⟩
    show ZFSet.pair (natZ j) (extendFun m j bv f (natZ j)) = ZFSet.pair (natZ j) (boolZ bv)
    have hjm : natZ j ∉ natZ m := by
      intro hmem
      exact absurd (natZ_mem_natZ_iff.mp hmem) (not_lt.mpr hmj)
    unfold extendFun
    rw [if_neg hjm, if_pos rfl]

/-- The dense set `D_n = { p ∈ Add(ω, 1) | n ∈ dom(p) }`, encoded as a `ZFSet`. -/
public noncomputable def denseDomain (n : ℕ) : ZFSet.{u} :=
  ZFSet.sep (fun p => ∃ b : Bool, ZFSet.pair (natZ n) (boolZ b) ∈ p) CohenCondSet

public theorem mem_denseDomain {n : ℕ} {p : ZFSet.{u}} :
    p ∈ denseDomain n ↔
      p ∈ CohenCondSet ∧ ∃ b : Bool, ZFSet.pair (natZ n) (boolZ b) ∈ p := by
  simp [denseDomain]

/-- **Density of the coordinate sets**: `D_n` is dense in the Cohen poset. -/
public theorem isDenseIn_denseDomain (M : TransZFModel.{u}) (n : ℕ) :
    IsDenseIn (cohenForcingPoset M) (denseDomain n) := by
  unfold IsDenseIn
  intro p hp
  have hp' : p ∈ CohenCondSet := hp
  rw [mem_CohenCondSet_iff] at hp'
  obtain ⟨m, hm⟩ := hp'
  by_cases hnm : n < m
  · have hnmem : natZ n ∈ natZ m := natZ_mem_natZ_iff.mpr hnm
    obtain ⟨w, hw, _⟩ := hm.2 (natZ n) hnmem
    have hw2 : w ∈ cohenTwo := isFunc_mem_cod hm hw
    rw [mem_cohenTwo_iff] at hw2
    obtain ⟨b, rfl⟩ := hw2
    refine ⟨p, ?_, ?_⟩
    · rw [mem_denseDomain]
      exact ⟨hp, b, hw⟩
    · exact fun x hx => hx
  · have hmn : m ≤ n := Nat.le_of_not_lt hnm
    obtain ⟨q, hq, hsub, hmem⟩ := isFunc_extend_fresh (k := n + 1) (j := n) hm hmn (Nat.lt_succ_self n) (bv := true)
    refine ⟨q, ?_, ?_⟩
    · rw [mem_denseDomain]
      exact ⟨by rw [mem_CohenCondSet_iff]; exact ⟨n + 1, hq⟩, true, hmem⟩
    · exact hsub




/-- A filter on a forcing poset `ℙ`: it contains the top condition, is upward
closed, consists of conditions, and any two of its conditions have a common
lower bound in the filter. -/
public structure IsFilter {M : TransZFModel.{u}} (ℙ : ForcingPoset M)
    (G : Set ZFSet.{u}) : Prop where
  one_mem : ℙ.one ∈ G
  subset : G ⊆ ℙ.P
  upward : ∀ {p q : ZFSet.{u}}, p ∈ G → q ∈ ℙ.P → ℙ.le p q → q ∈ G
  compatible : ∀ {p q : ZFSet.{u}}, p ∈ G → q ∈ G →
    ∃ r : ZFSet.{u}, r ∈ G ∧ ℙ.le r p ∧ ℙ.le r q

/-- The descending chain `p₀ ≥ p₁ ≥ ...` built by recursion, with
`p₀ = 1`, `p_{n+1} ∈ D_n` and `p_{n+1} ≤ p_n`. -/
public noncomputable def denseChain {M : TransZFModel.{u}} (ℙ : ForcingPoset M)
    (D : ℕ → ZFSet.{u}) (hD : ∀ n, IsDenseIn ℙ (D n))
    (hDsub : ∀ n, D n ⊆ ℙ.P) : ℕ → {p : ZFSet.{u} // p ∈ ℙ.P}
  | 0 => ⟨ℙ.one, ℙ.one_mem⟩
  | n + 1 =>
      let prev := denseChain ℙ D hD hDsub n
      let q := Classical.choose (hD n prev.1 prev.2)
      have hq := Classical.choose_spec (hD n prev.1 prev.2)
      ⟨q, hDsub n hq.1⟩

public theorem denseChain_zero {M : TransZFModel.{u}} (ℙ : ForcingPoset M)
    (D : ℕ → ZFSet.{u}) (hD : ∀ n, IsDenseIn ℙ (D n))
    (hDsub : ∀ n, D n ⊆ ℙ.P) :
    (denseChain ℙ D hD hDsub 0).1 = ℙ.one := by
  simp [denseChain]

public theorem denseChain_mem {M : TransZFModel.{u}} (ℙ : ForcingPoset M)
    (D : ℕ → ZFSet.{u}) (hD : ∀ n, IsDenseIn ℙ (D n))
    (hDsub : ∀ n, D n ⊆ ℙ.P) (n : ℕ) :
    (denseChain ℙ D hD hDsub n).1 ∈ ℙ.P :=
  (denseChain ℙ D hD hDsub n).2

public theorem denseChain_step {M : TransZFModel.{u}} (ℙ : ForcingPoset M)
    (D : ℕ → ZFSet.{u}) (hD : ∀ n, IsDenseIn ℙ (D n))
    (hDsub : ∀ n, D n ⊆ ℙ.P) (n : ℕ) :
    (denseChain ℙ D hD hDsub (n + 1)).1 ∈ D n ∧
      ℙ.le (denseChain ℙ D hD hDsub (n + 1)).1 (denseChain ℙ D hD hDsub n).1 := by
  show Classical.choose (hD n (denseChain ℙ D hD hDsub n).1 (denseChain ℙ D hD hDsub n).2) ∈ D n ∧
    ℙ.le (Classical.choose (hD n (denseChain ℙ D hD hDsub n).1 (denseChain ℙ D hD hDsub n).2))
      (denseChain ℙ D hD hDsub n).1
  exact Classical.choose_spec (hD n (denseChain ℙ D hD hDsub n).1 (denseChain ℙ D hD hDsub n).2)

public theorem denseChain_le_of_le {M : TransZFModel.{u}} (ℙ : ForcingPoset M)
    (D : ℕ → ZFSet.{u}) (hD : ∀ n, IsDenseIn ℙ (D n))
    (hDsub : ∀ n, D n ⊆ ℙ.P) {a b : ℕ} (hab : a ≤ b) :
    ℙ.le (denseChain ℙ D hD hDsub b).1 (denseChain ℙ D hD hDsub a).1 := by
  induction b with
  | zero =>
      have ha : a = 0 := Nat.le_zero.mp hab
      subst ha
      exact ℙ.le_refl (denseChain_mem ℙ D hD hDsub 0)
  | succ b ih =>
      rcases Nat.lt_or_eq_of_le hab with hlt | heq
      · have hab' : a ≤ b := Nat.le_of_lt_succ hlt
        exact ℙ.le_trans (denseChain_mem ℙ D hD hDsub (b + 1))
          (denseChain_mem ℙ D hD hDsub b) (denseChain_mem ℙ D hD hDsub a)
          (denseChain_step ℙ D hD hDsub b).2 (ih hab')
      · subst heq
        exact ℙ.le_refl (denseChain_mem ℙ D hD hDsub (b + 1))

/-- The upward closure `G = { q ∈ ℙ.P | ∃ n, p_n ≤ q }` of the chain. -/
public noncomputable def denseFilter {M : TransZFModel.{u}} (ℙ : ForcingPoset M)
    (D : ℕ → ZFSet.{u}) (hD : ∀ n, IsDenseIn ℙ (D n))
    (hDsub : ∀ n, D n ⊆ ℙ.P) : Set ZFSet.{u} :=
  fun q => q ∈ ℙ.P ∧ ∃ n : ℕ, ℙ.le (denseChain ℙ D hD hDsub n).1 q

public theorem mem_denseFilter_iff {M : TransZFModel.{u}} (ℙ : ForcingPoset M)
    (D : ℕ → ZFSet.{u}) (hD : ∀ n, IsDenseIn ℙ (D n))
    (hDsub : ∀ n, D n ⊆ ℙ.P) {q : ZFSet.{u}} :
    q ∈ denseFilter ℙ D hD hDsub ↔
      q ∈ ℙ.P ∧ ∃ n : ℕ, ℙ.le (denseChain ℙ D hD hDsub n).1 q := Iff.rfl

/-- The upward closure of the chain is a filter. -/
public theorem denseFilter_isFilter {M : TransZFModel.{u}} (ℙ : ForcingPoset M)
    (D : ℕ → ZFSet.{u}) (hD : ∀ n, IsDenseIn ℙ (D n))
    (hDsub : ∀ n, D n ⊆ ℙ.P) :
    IsFilter ℙ (denseFilter ℙ D hD hDsub) where
  one_mem := by
    refine ⟨ℙ.one_mem, 0, ?_⟩
    rw [denseChain_zero]
    exact ℙ.le_refl ℙ.one_mem
  subset := fun _ hq => hq.1
  upward := by
    intro p q hpG hqP hle
    obtain ⟨hpP, n, hn⟩ := hpG
    refine ⟨hqP, n, ?_⟩
    exact ℙ.le_trans (denseChain_mem ℙ D hD hDsub n) hpP hqP hn hle
  compatible := by
    intro p q hpG hqG
    obtain ⟨hpP, n, hn⟩ := hpG
    obtain ⟨hqP, m, hm⟩ := hqG
    let k := max n m
    refine ⟨(denseChain ℙ D hD hDsub k).1, ?_, ?_, ?_⟩
    · refine ⟨denseChain_mem ℙ D hD hDsub k, k, ?_⟩
      exact ℙ.le_refl (denseChain_mem ℙ D hD hDsub k)
    · exact ℙ.le_trans (denseChain_mem ℙ D hD hDsub k) (denseChain_mem ℙ D hD hDsub n) hpP
        (denseChain_le_of_le ℙ D hD hDsub (Nat.le_max_left n m)) hn
    · exact ℙ.le_trans (denseChain_mem ℙ D hD hDsub k) (denseChain_mem ℙ D hD hDsub m) hqP
        (denseChain_le_of_le ℙ D hD hDsub (Nat.le_max_right n m)) hm

/-- The filter meets every dense set `D n`. -/
public theorem denseFilter_meets {M : TransZFModel.{u}} (ℙ : ForcingPoset M)
    (D : ℕ → ZFSet.{u}) (hD : ∀ n, IsDenseIn ℙ (D n))
    (hDsub : ∀ n, D n ⊆ ℙ.P) (n : ℕ) :
    ∃ q : ZFSet.{u}, q ∈ denseFilter ℙ D hD hDsub ∧ q ∈ D n := by
  refine ⟨(denseChain ℙ D hD hDsub (n + 1)).1, ?_, (denseChain_step ℙ D hD hDsub n).1⟩
  refine ⟨denseChain_mem ℙ D hD hDsub (n + 1), n + 1, ?_⟩
  exact ℙ.le_refl (denseChain_mem ℙ D hD hDsub (n + 1))

/-- **Rasiowa–Sikorski lemma (countable family)**: every countable sequence of
dense subsets of `ℙ` admits a filter meeting each of them. -/
public theorem exists_generic_filter_of_countable_dense {M : TransZFModel.{u}}
    (ℙ : ForcingPoset M) (D : ℕ → ZFSet.{u})
    (hD : ∀ n, IsDenseIn ℙ (D n)) (hDsub : ∀ n, D n ⊆ ℙ.P) :
    ∃ G : Set ZFSet.{u}, IsFilter ℙ G ∧ ∀ n, ∃ q : ZFSet.{u}, q ∈ G ∧ q ∈ D n :=
  ⟨denseFilter ℙ D hD hDsub, denseFilter_isFilter ℙ D hD hDsub,
    denseFilter_meets ℙ D hD hDsub⟩




/-- For a real `y : ℕ → Bool`, the dense set of conditions forcing a
disagreement with `y`. -/
public noncomputable def cohenDenseDiff (y : ℕ → Bool) : ZFSet.{u} :=
  ZFSet.sep (fun p => ∃ n : ℕ, ∃ b : Bool,
      b ≠ y n ∧ ZFSet.pair (natZ n) (boolZ b) ∈ p) CohenCondSet

public theorem mem_cohenDenseDiff {y : ℕ → Bool} {p : ZFSet.{u}} :
    p ∈ cohenDenseDiff y ↔
      p ∈ CohenCondSet ∧ ∃ n : ℕ, ∃ b : Bool,
        b ≠ y n ∧ ZFSet.pair (natZ n) (boolZ b) ∈ p := by
  simp [cohenDenseDiff]

/-- The disagreement set is dense: given `p` with domain `natZ m`, extend `p`
at the fresh coordinate `m` with the opposite bit `!y m`. -/
public theorem isDenseIn_cohenDenseDiff (M : TransZFModel.{u}) (y : ℕ → Bool) :
    IsDenseIn (cohenForcingPoset M) (cohenDenseDiff y) := by
  unfold IsDenseIn
  intro p hp
  have hp' : p ∈ CohenCondSet := hp
  rw [mem_CohenCondSet_iff] at hp'
  obtain ⟨m, hm⟩ := hp'
  obtain ⟨q, hq, hsub, hmem⟩ :=
    isFunc_extend_fresh (k := m + 1) (j := m) hm (le_refl m) (Nat.lt_succ_self m) (bv := !y m)
  refine ⟨q, ?_, ?_⟩
  · rw [mem_cohenDenseDiff]
    refine ⟨?_, m, !y m, ?_, hmem⟩
    · rw [mem_CohenCondSet_iff]; exact ⟨m + 1, hq⟩
    · cases y m <;> simp
  · exact hsub

open Classical in
/-- The Cohen real `c : ℕ → Bool` determined by a filter `G`: `c n = true`
iff `G` contains a condition with `⟨n, true⟩`. -/
public noncomputable def cohenReal (G : Set ZFSet.{u}) (n : ℕ) : Bool :=
  if ∃ p : ZFSet.{u}, p ∈ G ∧ ZFSet.pair (natZ n) (boolZ true) ∈ p then true else false

/-- A condition in the filter determines the value of the Cohen real at every
coordinate in its domain. -/
public theorem cohenReal_eq_of_mem (M : TransZFModel.{u}) {G : Set ZFSet.{u}}
    (hG : IsFilter (cohenForcingPoset M) G) {p : ZFSet.{u}} (hp : p ∈ G)
    {n : ℕ} {b : Bool} (h : ZFSet.pair (natZ n) (boolZ b) ∈ p) :
    cohenReal G n = b := by
  classical
  cases b with
  | false =>
      have hnot : ¬ ∃ q : ZFSet.{u}, q ∈ G ∧ ZFSet.pair (natZ n) (boolZ true) ∈ q := by
        rintro ⟨q, hqG, hq⟩
        obtain ⟨r, hrG, hle_p, hle_q⟩ := hG.compatible hp hqG
        have h1 : ZFSet.pair (natZ n) (boolZ false) ∈ r := hle_p h
        have h2 : ZFSet.pair (natZ n) (boolZ true) ∈ r := hle_q hq
        have hrP : r ∈ (cohenForcingPoset M).P := hG.subset hrG
        have hrP' : r ∈ CohenCondSet := hrP
        rw [mem_CohenCondSet_iff] at hrP'
        obtain ⟨m, hm⟩ := hrP'
        have hval := isFunc_value_unique hm h1 h2
        exact Bool.noConfusion (boolZ_injective hval)
      show (if ∃ p : ZFSet.{u}, p ∈ G ∧ ZFSet.pair (natZ n) (boolZ true) ∈ p then true else false) = false
      rw [if_neg hnot]
  | true =>
      show (if ∃ p : ZFSet.{u}, p ∈ G ∧ ZFSet.pair (natZ n) (boolZ true) ∈ p then true else false) = true
      rw [if_pos ⟨p, hp, h⟩]

/-- **Cohen real avoiding a countable family**: for every sequence
`x : ℕ → ℕ → Bool` of reals there is a filter whose Cohen real differs from
every `x e`. -/
public theorem exists_cohen_real_avoiding_countable (M : TransZFModel.{u}) (x : ℕ → ℕ → Bool) :
    ∃ G : Set ZFSet.{u}, IsFilter (cohenForcingPoset M) G ∧
      ∀ e : ℕ, ∃ n : ℕ, cohenReal G n ≠ x e n := by
  let D : ℕ → ZFSet.{u} := fun e => cohenDenseDiff (x e)
  have hD : ∀ e, IsDenseIn (cohenForcingPoset M) (D e) :=
    fun e => isDenseIn_cohenDenseDiff M (x e)
  have hDsub : ∀ e, D e ⊆ (cohenForcingPoset M).P := by
    intro e p hp
    rw [show D e = cohenDenseDiff (x e) from rfl, mem_cohenDenseDiff] at hp
    exact hp.1
  obtain ⟨G, hG, hmeet⟩ := exists_generic_filter_of_countable_dense (cohenForcingPoset M) D hD hDsub
  refine ⟨G, hG, ?_⟩
  intro e
  obtain ⟨q, hqG, hqD⟩ := hmeet e
  rw [show D e = cohenDenseDiff (x e) from rfl, mem_cohenDenseDiff] at hqD
  obtain ⟨_, n, b, hb, hpair⟩ := hqD
  refine ⟨n, ?_⟩
  rw [cohenReal_eq_of_mem M hG hqG hpair]
  exact hb

public theorem denseDomain_subset (M : TransZFModel.{u}) (n : ℕ) :
    denseDomain n ⊆ (cohenForcingPoset M).P :=
  fun _ hp => (mem_denseDomain.mp hp).1

/-- Cohen forcing admits a filter meeting all coordinate dense sets `D_n`. -/
public theorem exists_generic_filter_cohen (M : TransZFModel.{u}) :
    ∃ G : Set ZFSet.{u}, IsFilter (cohenForcingPoset M) G ∧
      ∀ n : ℕ, ∃ q : ZFSet.{u}, q ∈ G ∧ q ∈ denseDomain n :=
  exists_generic_filter_of_countable_dense (cohenForcingPoset M) denseDomain
    (isDenseIn_denseDomain M) (denseDomain_subset M)

/-- If a sequence `D : ℕ → ZFSet` enumerates all dense subsets of `ℙ` lying in
`M`, then the Rasiowa–Sikorski filter is an `M`-generic filter. -/
public theorem exists_mGenericFilter_of_countable_dense {M : TransZFModel.{u}}
    (ℙ : ForcingPoset M) (D : ℕ → ZFSet.{u})
    (hD : ∀ n, IsDenseIn ℙ (D n)) (hDsub : ∀ n, D n ⊆ ℙ.P)
    (hcover : ∀ D' : ZFSet.{u}, D' ∈ M.carrier → IsDenseIn ℙ D' → ∃ n, D n = D') :
    ∃ G : Set ZFSet.{u}, IsMGenericFilter ℙ G := by
  obtain ⟨G, hG, hmeet⟩ := exists_generic_filter_of_countable_dense ℙ D hD hDsub
  refine ⟨G, ?_⟩
  refine { one_mem := hG.one_mem, subset := hG.subset, upward := hG.upward,
           compatible := hG.compatible, dense := ?_ }
  intro D' hD'M hD'dense
  obtain ⟨n, hn⟩ := hcover D' hD'M hD'dense
  obtain ⟨q, hqG, hqD⟩ := hmeet n
  exact ⟨q, by rwa [← hn], hqG⟩

/-! ## §12. Atomic forcing relation and the Atomic Truth Lemma -/

/-- The lexicographic product of the rank order on `ZFSet` with itself is well-founded. -/
public theorem wf_pair_lex :
    WellFounded (Prod.Lex (InvImage (· < ·) ZFSet.rank : ZFSet.{u} → ZFSet.{u} → Prop)
      (InvImage (· < ·) ZFSet.rank)) :=
  wf_rankLt.prod_lex wf_rankLt

/-- Auxiliary well-founded recursion on pairs of names `(τ₁, τ₂)` ordered
lexicographically by `ZFSet.rank`, defining the forcing relation for equality
(Kunen's bidirectional refinement condition). -/
public noncomputable def forcesEqFun {M : TransZFModel.{u}} (ℙ : ForcingPoset M) :
    ZFSet.{u} × ZFSet.{u} → ZFSet.{u} → Prop :=
  (wf_rankLt.prod_lex wf_rankLt).fix
    (C := fun _ => ZFSet.{u} → Prop)
    (fun ⟨τ₁, τ₂⟩ ih p =>
      (∀ σ q : ZFSet.{u}, (hσq : ZFSet.pair σ q ∈ τ₁) →
        ∀ r : ZFSet.{u}, r ∈ ℙ.P → ℙ.le r p → ℙ.le r q →
          ∃ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ τ₂ ∧
            ∃ s : ZFSet.{u}, s ∈ ℙ.P ∧ ℙ.le s r ∧ ℙ.le s q' ∧
              ih (σ, σ') (Prod.Lex.left (b₁ := σ') (b₂ := τ₂) (rank_lt_of_pair_mem hσq)) s)
      ∧
      (∀ σ' q' : ZFSet.{u}, (hσ'q' : ZFSet.pair σ' q' ∈ τ₂) →
        ∀ r : ZFSet.{u}, r ∈ ℙ.P → ℙ.le r p → ℙ.le r q' →
          ∃ σ q : ZFSet.{u}, ∃ hσq : ZFSet.pair σ q ∈ τ₁,
            ∃ s : ZFSet.{u}, s ∈ ℙ.P ∧ ℙ.le s r ∧ ℙ.le s q ∧
              ih (σ, σ') (Prod.Lex.left (b₁ := σ') (b₂ := τ₂) (rank_lt_of_pair_mem hσq)) s))

/-- **Atomic forcing of equality**: `forcesEq ℙ p τ₁ τ₂` says that `p` forces
`τ₁ = τ₂`.  It is the Kunen bidirectional refinement condition: below `p`,
every pair `⟨σ, q⟩ ∈ τ₁` is matched by a pair `⟨σ', q'⟩ ∈ τ₂` with a common
refinement forcing `σ = σ'`, and symmetrically. -/
public noncomputable def forcesEq {M : TransZFModel.{u}} (ℙ : ForcingPoset M)
    (p τ₁ τ₂ : ZFSet.{u}) : Prop :=
  forcesEqFun ℙ (τ₁, τ₂) p

/-- Defining equation of `forcesEq`. -/
public theorem forcesEq_def {M : TransZFModel.{u}} (ℙ : ForcingPoset M)
    (p τ₁ τ₂ : ZFSet.{u}) :
    forcesEq ℙ p τ₁ τ₂ ↔
      (∀ σ q : ZFSet.{u}, ZFSet.pair σ q ∈ τ₁ →
        ∀ r : ZFSet.{u}, r ∈ ℙ.P → ℙ.le r p → ℙ.le r q →
          ∃ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ τ₂ ∧
            ∃ s : ZFSet.{u}, s ∈ ℙ.P ∧ ℙ.le s r ∧ ℙ.le s q' ∧
              forcesEq ℙ s σ σ')
      ∧
      (∀ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ τ₂ →
        ∀ r : ZFSet.{u}, r ∈ ℙ.P → ℙ.le r p → ℙ.le r q' →
          ∃ σ q : ZFSet.{u}, ∃ (_ : ZFSet.pair σ q ∈ τ₁),
            ∃ s : ZFSet.{u}, s ∈ ℙ.P ∧ ℙ.le s r ∧ ℙ.le s q ∧
              forcesEq ℙ s σ σ') := by
  unfold forcesEq
  conv_lhs => unfold forcesEqFun
  rw [WellFounded.fix_eq]
  constructor <;> intro h <;> exact h

/-- **Atomic forcing of membership**: `forcesMem ℙ p τ₁ τ₂` says that `p`
forces `τ₁ ∈ τ₂`, i.e. below `p` the conditions `r` that force `τ₁ = σ'`
for some pair `⟨σ', q'⟩ ∈ τ₂` with `r ≤ q'` are dense. -/
public noncomputable def forcesMem {M : TransZFModel.{u}} (ℙ : ForcingPoset M)
    (p τ₁ τ₂ : ZFSet.{u}) : Prop :=
  ∀ q : ZFSet.{u}, q ∈ ℙ.P → ℙ.le q p →
    ∃ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ τ₂ ∧
      ∃ r : ZFSet.{u}, r ∈ ℙ.P ∧ ℙ.le r q ∧ ℙ.le r q' ∧ forcesEq ℙ r τ₁ σ'

/-- Defining equation of `forcesMem`. -/
public theorem forcesMem_def {M : TransZFModel.{u}} (ℙ : ForcingPoset M)
    (p τ₁ τ₂ : ZFSet.{u}) :
    forcesMem ℙ p τ₁ τ₂ ↔
      ∀ q : ZFSet.{u}, q ∈ ℙ.P → ℙ.le q p →
        ∃ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ τ₂ ∧
          ∃ r : ZFSet.{u}, r ∈ ℙ.P ∧ ℙ.le r q ∧ ℙ.le r q' ∧ forcesEq ℙ r τ₁ σ' := by
  simp [forcesMem]

/-- If `τ ∈ M.carrier` and `⟨σ, p⟩ ∈ τ`, then both `σ` and `p` belong to `M.carrier`. -/
public theorem mem_carrier_of_pair_mem {M : TransZFModel.{u}} {σ p τ : ZFSet.{u}}
    (hτ : τ ∈ M.carrier) (h : ZFSet.pair σ p ∈ τ) :
    σ ∈ M.carrier ∧ p ∈ M.carrier := by
  have hpair : ZFSet.pair σ p ∈ M.carrier := M.transitive hτ h
  have hsing : ({σ} : ZFSet.{u}) ∈ ZFSet.pair σ p := by simp [ZFSet.pair]
  have hsing_c : ({σ} : ZFSet.{u}) ∈ M.carrier := M.transitive hpair hsing
  have hσ : σ ∈ ({σ} : ZFSet.{u}) := by simp
  have hpair2 : ({σ, p} : ZFSet.{u}) ∈ ZFSet.pair σ p := by simp [ZFSet.pair]
  have hpair2_c : ({σ, p} : ZFSet.{u}) ∈ M.carrier := M.transitive hpair hpair2
  have hp : p ∈ ({σ, p} : ZFSet.{u}) := by simp
  exact ⟨M.transitive hsing_c hσ, M.transitive hpair2_c hp⟩

/-- The second component of a pair occurring in a `ℙ`-name is a condition. -/
public theorem isPName_cond_mem {M : TransZFModel.{u}} {ℙ : ForcingPoset M}
    {τ σ p : ZFSet.{u}} (h : IsPName ℙ τ) (hp : ZFSet.pair σ p ∈ τ) : p ∈ ℙ.P := by
  obtain ⟨σ', p', hp', he, _⟩ := IsPName.iff.mp h (ZFSet.pair σ p) hp
  obtain ⟨_, rfl⟩ := ZFSet.pair_inj.mp he
  exact hp'

/-- **Strengthening for equality forcing**: if `p ⊩ τ₁ = τ₂` and `q ≤ p` is a
condition, then `q ⊩ τ₁ = τ₂`. -/
public theorem forcesEq_mono {M : TransZFModel.{u}} (ℙ : ForcingPoset M)
    {p q τ₁ τ₂ : ZFSet.{u}} (hp : p ∈ ℙ.P) (h : forcesEq ℙ p τ₁ τ₂)
    (hq : q ∈ ℙ.P) (hqp : ℙ.le q p) : forcesEq ℙ q τ₁ τ₂ := by
  rw [forcesEq_def] at h ⊢
  constructor
  · intro σ q₀ hσq r hrP hrq hrq₀
    exact h.1 σ q₀ hσq r hrP (ℙ.le_trans hrP hq hp hrq hqp) hrq₀
  · intro σ' q' hσ'q' r hrP hrq hrq'
    exact h.2 σ' q' hσ'q' r hrP (ℙ.le_trans hrP hq hp hrq hqp) hrq'

/-- **Strengthening for membership forcing**: if `p ⊩ τ₁ ∈ τ₂` and `q ≤ p` is a
condition, then `q ⊩ τ₁ ∈ τ₂`. -/
public theorem forcesMem_mono {M : TransZFModel.{u}} (ℙ : ForcingPoset M)
    {p q τ₁ τ₂ : ZFSet.{u}} (hp : p ∈ ℙ.P) (h : forcesMem ℙ p τ₁ τ₂)
    (hq : q ∈ ℙ.P) (hqp : ℙ.le q p) : forcesMem ℙ q τ₁ τ₂ := by
  intro r hrP hrq
  exact h r hrP (ℙ.le_trans hrP hq hp hrq hqp)

/-- **Reflexivity of equality forcing**: every condition forces `τ = τ`. -/
public theorem forcesEq_refl {M : TransZFModel.{u}} (ℙ : ForcingPoset M) :
    ∀ τ : ZFSet.{u}, ∀ p : ZFSet.{u}, p ∈ ℙ.P → forcesEq ℙ p τ τ := by
  intro τ
  refine wf_rankLt.induction (C := fun τ => ∀ p : ZFSet.{u}, p ∈ ℙ.P → forcesEq ℙ p τ τ) τ ?_
  intro τ ih p hp
  rw [forcesEq_def]
  constructor
  · intro σ q hσq r hrP hrp hrq
    exact ⟨σ, q, hσq, r, hrP, ℙ.le_refl hrP, hrq, ih σ (rank_lt_of_pair_mem hσq) r hrP⟩
  · intro σ' q' hσ'q' r hrP hrp hrq'
    exact ⟨σ', q', hσ'q', r, hrP, ℙ.le_refl hrP, hrq', ih σ' (rank_lt_of_pair_mem hσ'q') r hrP⟩

/-- `DenseBelow ℙ p S` says that the predicate `S` is dense below the condition `p`. -/
public def DenseBelow {M : TransZFModel.{u}} (ℙ : ForcingPoset M) (p : ZFSet.{u})
    (S : ZFSet.{u} → Prop) : Prop :=
  ∀ q : ZFSet.{u}, q ∈ ℙ.P → ℙ.le q p → ∃ r : ZFSet.{u}, r ∈ ℙ.P ∧ ℙ.le r q ∧ S r

/-- **Density lemma for membership forcing**: if the conditions below `p` that
force `τ₁ ∈ τ₂` are dense below `p`, then `p ⊩ τ₁ ∈ τ₂`. -/
public theorem forcesMem_of_dense {M : TransZFModel.{u}} (ℙ : ForcingPoset M)
    {p τ₁ τ₂ : ZFSet.{u}}
    (h : DenseBelow ℙ p (fun q => forcesMem ℙ q τ₁ τ₂)) : forcesMem ℙ p τ₁ τ₂ := by
  intro q hqP hqp
  obtain ⟨r, hrP, hrq, hrMem⟩ := h q hqP hqp
  obtain ⟨σ', q', hpair, s, hsP, hsr, hsq', hE⟩ := hrMem r hrP (ℙ.le_refl hrP)
  exact ⟨σ', q', hpair, s, hsP, ℙ.le_trans hsP hrP hqP hsr hrq, hsq', hE⟩

/-- **Density lemma for equality forcing**: if the conditions below `p` that
force `τ₁ = τ₂` are dense below `p`, then `p ⊩ τ₁ = τ₂`. -/
public theorem forcesEq_of_dense {M : TransZFModel.{u}} (ℙ : ForcingPoset M)
    {p τ₁ τ₂ : ZFSet.{u}} (hN₁ : IsPName ℙ τ₁) (hN₂ : IsPName ℙ τ₂)
    (h : DenseBelow ℙ p (fun q => forcesEq ℙ q τ₁ τ₂)) : forcesEq ℙ p τ₁ τ₂ := by
  rw [forcesEq_def]
  constructor
  · intro σ q hσq r hrP hrp hrq
    obtain ⟨t, htP, htr, htEq⟩ := h r hrP hrp
    rw [forcesEq_def] at htEq
    have hqP : q ∈ ℙ.P := isPName_cond_mem hN₁ hσq
    obtain ⟨σ', q', hpair', s, hsP, hst, hsq', hE⟩ :=
      htEq.1 σ q hσq t htP (ℙ.le_refl htP) (ℙ.le_trans htP hrP hqP htr hrq)
    exact ⟨σ', q', hpair', s, hsP, ℙ.le_trans hsP htP hrP hst htr, hsq', hE⟩
  · intro σ' q' hσ'q' r hrP hrp hrq'
    obtain ⟨t, htP, htr, htEq⟩ := h r hrP hrp
    rw [forcesEq_def] at htEq
    have hq'P : q' ∈ ℙ.P := isPName_cond_mem hN₂ hσ'q'
    obtain ⟨σ, q, hσq, s, hsP, hst, hsq, hE⟩ :=
      htEq.2 σ' q' hσ'q' t htP (ℙ.le_refl htP) (ℙ.le_trans htP hrP hq'P htr hrq')
    exact ⟨σ, q, hσq, s, hsP, ℙ.le_trans hsP htP hrP hst htr, hsq, hE⟩

/-- If `D` is dense below a condition `p` belonging to a generic filter `G`, then
some condition in `G` satisfies `D`. -/
public theorem exists_mem_of_denseBelow {M : TransZFModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G)
    {p : ZFSet.{u}} (hpG : p ∈ G) {D : ZFSet.{u} → Prop}
    (hD : ∀ q : ZFSet.{u}, q ∈ ℙ.P → ℙ.le q p → ∃ r : ZFSet.{u}, r ∈ ℙ.P ∧ ℙ.le r q ∧ D r) :
    ∃ r : ZFSet.{u}, r ∈ G ∧ D r := by
  let E : ZFSet.{u} :=
    ZFSet.sep (fun r => D r ∨ ∀ s : ZFSet.{u}, s ∈ ℙ.P → ℙ.le s r → ℙ.le s p → False) ℙ.P
  have hE_mem : E ∈ M.carrier := M.sep_mem _ ℙ.P_mem
  have hE_dense : IsDenseIn ℙ E := by
    intro q hqP
    by_cases hcompat : ∃ s : ZFSet.{u}, s ∈ ℙ.P ∧ ℙ.le s q ∧ ℙ.le s p
    · obtain ⟨s, hsP, hsq, hsp⟩ := hcompat
      obtain ⟨r, hrP, hrs, hDr⟩ := hD s hsP hsp
      refine ⟨r, ?_, ?_⟩
      · rw [show E = ZFSet.sep (fun r => D r ∨ ∀ s : ZFSet.{u}, s ∈ ℙ.P → ℙ.le s r → ℙ.le s p → False) ℙ.P from rfl,
          ZFSet.mem_sep]
        exact ⟨hrP, Or.inl hDr⟩
      · exact ℙ.le_trans hrP hsP hqP hrs hsq
    · refine ⟨q, ?_, ℙ.le_refl hqP⟩
      rw [show E = ZFSet.sep (fun r => D r ∨ ∀ s : ZFSet.{u}, s ∈ ℙ.P → ℙ.le s r → ℙ.le s p → False) ℙ.P from rfl,
        ZFSet.mem_sep]
      refine ⟨hqP, Or.inr ?_⟩
      intro s hsP hsq hsp
      exact hcompat ⟨s, hsP, hsq, hsp⟩
  obtain ⟨r, hrE, hrG⟩ := hG.dense E hE_mem hE_dense
  rw [show E = ZFSet.sep (fun r => D r ∨ ∀ s : ZFSet.{u}, s ∈ ℙ.P → ℙ.le s r → ℙ.le s p → False) ℙ.P from rfl,
    ZFSet.mem_sep] at hrE
  rcases hrE.2 with hDr | hincompat
  · exact ⟨r, hrG, hDr⟩
  · exfalso
    obtain ⟨t, htG, htr, htp⟩ := hG.compatible hrG hpG
    exact hincompat t (hG.subset htG) htr htp

/-- Simultaneous well-founded induction on the lexicographic rank of the pair
`(τ₁, τ₂)`, proving the Atomic Truth Lemma for equality and membership. -/
public theorem atomic_truth_aux {M : TransZFModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G) :
    ∀ x : ZFSet.{u} × ZFSet.{u},
      x.1 ∈ M.carrier → x.2 ∈ M.carrier →
      IsPName ℙ x.1 → IsPName ℙ x.2 →
      ((∃ p : ZFSet.{u}, p ∈ G ∧ forcesEq ℙ p x.1 x.2) ↔ valG G x.1 = valG G x.2) ∧
      ((∃ p : ZFSet.{u}, p ∈ G ∧ forcesMem ℙ p x.1 x.2) ↔ valG G x.1 ∈ valG G x.2) := by
  intro x
  refine (wf_rankLt.prod_lex wf_rankLt).induction
    (C := fun x : ZFSet.{u} × ZFSet.{u} =>
      x.1 ∈ M.carrier → x.2 ∈ M.carrier →
      IsPName ℙ x.1 → IsPName ℙ x.2 →
      ((∃ p : ZFSet.{u}, p ∈ G ∧ forcesEq ℙ p x.1 x.2) ↔ valG G x.1 = valG G x.2) ∧
      ((∃ p : ZFSet.{u}, p ∈ G ∧ forcesMem ℙ p x.1 x.2) ↔ valG G x.1 ∈ valG G x.2)) x ?_
  rintro ⟨τ₁, τ₂⟩ ih hM₁ hM₂ hN₁ hN₂
  -- induction hypothesis for pairs (σ, σ') with rank σ < rank τ₁
  have ih_pair : ∀ (σ σ' : ZFSet.{u}), ZFSet.rank σ < ZFSet.rank τ₁ →
      σ ∈ M.carrier → σ' ∈ M.carrier → IsPName ℙ σ → IsPName ℙ σ' →
      ((∃ p : ZFSet.{u}, p ∈ G ∧ forcesEq ℙ p σ σ') ↔ valG G σ = valG G σ') ∧
      ((∃ p : ZFSet.{u}, p ∈ G ∧ forcesMem ℙ p σ σ') ↔ valG G σ ∈ valG G σ') := by
    intro σ σ' hrank hσM hσ'M hσN hσ'N
    exact ih (σ, σ') (Prod.Lex.left (b₁ := σ') (b₂ := τ₂) hrank) hσM hσ'M hσN hσ'N
  -- induction hypothesis for pairs (τ₁, σ') with rank σ' < rank τ₂
  have ih_snd : ∀ (σ' : ZFSet.{u}), ZFSet.rank σ' < ZFSet.rank τ₂ →
      σ' ∈ M.carrier → IsPName ℙ σ' →
      ((∃ p : ZFSet.{u}, p ∈ G ∧ forcesEq ℙ p τ₁ σ') ↔ valG G τ₁ = valG G σ') := by
    intro σ' hrank hσ'M hσ'N
    exact (ih (τ₁, σ') (Prod.Lex.right (a := τ₁) (b₁ := σ') (b₂ := τ₂) hrank) hM₁ hσ'M hN₁ hσ'N).1

  -- membership forward
  have mem_forward : (∃ p : ZFSet.{u}, p ∈ G ∧ forcesMem ℙ p τ₁ τ₂) → valG G τ₁ ∈ valG G τ₂ := by
    rintro ⟨p, hpG, hp⟩
    have hpP : p ∈ ℙ.P := hG.subset hpG
    let D : ZFSet.{u} → Prop := fun r =>
      ∃ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ τ₂ ∧ ℙ.le r q' ∧ forcesEq ℙ r τ₁ σ'
    have hD : ∀ q : ZFSet.{u}, q ∈ ℙ.P → ℙ.le q p →
        ∃ r : ZFSet.{u}, r ∈ ℙ.P ∧ ℙ.le r q ∧ D r := by
      intro q hqP hqp
      obtain ⟨σ', q', hpair2, r, hrP, hrq, hrq', hEq⟩ := hp q hqP hqp
      exact ⟨r, hrP, hrq, ⟨σ', q', hpair2, hrq', hEq⟩⟩
    obtain ⟨r, hrG, σ', q', hpair2, hrq', hEq⟩ := exists_mem_of_denseBelow hG hpG hD
    have hrP : r ∈ ℙ.P := hG.subset hrG
    have hq'P : q' ∈ ℙ.P := isPName_cond_mem hN₂ hpair2
    have hq'G : q' ∈ G := hG.upward hrG hq'P hrq'
    have hσ'M : σ' ∈ M.carrier := (mem_carrier_of_pair_mem hM₂ hpair2).1
    have hσ'N : IsPName ℙ σ' := IsPName.of_pair_mem hN₂ hpair2
    have hrank : ZFSet.rank σ' < ZFSet.rank τ₂ := rank_lt_of_pair_mem hpair2
    have heqval : valG G τ₁ = valG G σ' := (ih_snd σ' hrank hσ'M hσ'N).mp ⟨r, hrG, hEq⟩
    rw [mem_valG]
    exact ⟨σ', q', hpair2, hq'G, heqval⟩

  -- membership backward
  have mem_backward : valG G τ₁ ∈ valG G τ₂ → (∃ p : ZFSet.{u}, p ∈ G ∧ forcesMem ℙ p τ₁ τ₂) := by
    intro hmem
    rw [mem_valG] at hmem
    obtain ⟨σ', q', hpair2, hq'G, hval⟩ := hmem
    have hσ'M : σ' ∈ M.carrier := (mem_carrier_of_pair_mem hM₂ hpair2).1
    have hσ'N : IsPName ℙ σ' := IsPName.of_pair_mem hN₂ hpair2
    have hrank : ZFSet.rank σ' < ZFSet.rank τ₂ := rank_lt_of_pair_mem hpair2
    obtain ⟨q, hqG, hEq⟩ := (ih_snd σ' hrank hσ'M hσ'N).mpr hval
    have hqP : q ∈ ℙ.P := hG.subset hqG
    have hq'P : q' ∈ ℙ.P := isPName_cond_mem hN₂ hpair2
    obtain ⟨r, hrG, hrq, hrq'⟩ := hG.compatible hqG hq'G
    have hrP : r ∈ ℙ.P := hG.subset hrG
    refine ⟨r, hrG, ?_⟩
    intro s hsP hsr
    have hsq : ℙ.le s q := ℙ.le_trans hsP hrP hqP hsr hrq
    have hsq' : ℙ.le s q' := ℙ.le_trans hsP hrP hq'P hsr hrq'
    have hEqs : forcesEq ℙ s τ₁ σ' := forcesEq_mono ℙ hqP hEq hsP hsq
    exact ⟨σ', q', hpair2, s, hsP, ℙ.le_refl hsP, hsq', hEqs⟩

  -- equality forward
  have eq_forward : (∃ p : ZFSet.{u}, p ∈ G ∧ forcesEq ℙ p τ₁ τ₂) → valG G τ₁ = valG G τ₂ := by
    rintro ⟨p, hpG, hp⟩
    have hpP : p ∈ ℙ.P := hG.subset hpG
    have hpdef := (forcesEq_def ℙ p τ₁ τ₂).mp hp
    apply ZFSet.ext
    intro x
    constructor
    · -- x ∈ valG τ₁ → x ∈ valG τ₂
      intro hx
      rw [mem_valG] at hx ⊢
      obtain ⟨σ, q, hσq, hqG, rfl⟩ := hx
      let D : ZFSet.{u} → Prop := fun r =>
        (∀ s : ZFSet.{u}, s ∈ ℙ.P → ℙ.le s r → ℙ.le s q → False) ∨
        ∃ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ τ₂ ∧ ℙ.le r q' ∧ forcesEq ℙ r σ σ'
      have hD : ∀ r : ZFSet.{u}, r ∈ ℙ.P → ℙ.le r p →
          ∃ t : ZFSet.{u}, t ∈ ℙ.P ∧ ℙ.le t r ∧ D t := by
        intro r hrP hrp
        by_cases hcompat : ∃ s : ZFSet.{u}, s ∈ ℙ.P ∧ ℙ.le s r ∧ ℙ.le s q
        · obtain ⟨s, hsP, hsr, hsq⟩ := hcompat
          have hsp : ℙ.le s p := ℙ.le_trans hsP hrP hpP hsr hrp
          obtain ⟨σ', q', hσ'q', t, htP, hts, htq', htEq⟩ := hpdef.1 σ q hσq s hsP hsp hsq
          refine ⟨t, htP, ℙ.le_trans htP hsP hrP hts hsr, Or.inr ?_⟩
          exact ⟨σ', q', hσ'q', htq', htEq⟩
        · refine ⟨r, hrP, ℙ.le_refl hrP, Or.inl ?_⟩
          intro s hsP hsr hsq
          exact hcompat ⟨s, hsP, hsr, hsq⟩
      obtain ⟨r, hrG, hDr⟩ := exists_mem_of_denseBelow hG hpG hD
      have hrP : r ∈ ℙ.P := hG.subset hrG
      have hqP : q ∈ ℙ.P := isPName_cond_mem hN₁ hσq
      rcases hDr with hincompat | ⟨σ', q', hσ'q', hrq', hrEq⟩
      · exfalso
        obtain ⟨t, htG, htr, htq⟩ := hG.compatible hrG hqG
        exact hincompat t (hG.subset htG) htr htq
      · have hσM : σ ∈ M.carrier := (mem_carrier_of_pair_mem hM₁ hσq).1
        have hσN : IsPName ℙ σ := IsPName.of_pair_mem hN₁ hσq
        have hσ'M : σ' ∈ M.carrier := (mem_carrier_of_pair_mem hM₂ hσ'q').1
        have hσ'N : IsPName ℙ σ' := IsPName.of_pair_mem hN₂ hσ'q'
        have hrank : ZFSet.rank σ < ZFSet.rank τ₁ := rank_lt_of_pair_mem hσq
        have hvalσσ' : valG G σ = valG G σ' :=
          (ih_pair σ σ' hrank hσM hσ'M hσN hσ'N).1.mp ⟨r, hrG, hrEq⟩
        have hq'P : q' ∈ ℙ.P := isPName_cond_mem hN₂ hσ'q'
        have hq'G : q' ∈ G := hG.upward hrG hq'P hrq'
        exact ⟨σ', q', hσ'q', hq'G, hvalσσ'⟩
    · -- x ∈ valG τ₂ → x ∈ valG τ₁
      intro hx
      rw [mem_valG] at hx ⊢
      obtain ⟨σ, q, hσq, hqG, rfl⟩ := hx
      let D : ZFSet.{u} → Prop := fun r =>
        (∀ s : ZFSet.{u}, s ∈ ℙ.P → ℙ.le s r → ℙ.le s q → False) ∨
        ∃ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ τ₁ ∧ ℙ.le r q' ∧ forcesEq ℙ r σ' σ
      have hD : ∀ r : ZFSet.{u}, r ∈ ℙ.P → ℙ.le r p →
          ∃ t : ZFSet.{u}, t ∈ ℙ.P ∧ ℙ.le t r ∧ D t := by
        intro r hrP hrp
        by_cases hcompat : ∃ s : ZFSet.{u}, s ∈ ℙ.P ∧ ℙ.le s r ∧ ℙ.le s q
        · obtain ⟨s, hsP, hsr, hsq⟩ := hcompat
          have hsp : ℙ.le s p := ℙ.le_trans hsP hrP hpP hsr hrp
          obtain ⟨σ', q', hσ'q', t, htP, hts, htq', htEq⟩ := hpdef.2 σ q hσq s hsP hsp hsq
          refine ⟨t, htP, ℙ.le_trans htP hsP hrP hts hsr, Or.inr ?_⟩
          exact ⟨σ', q', hσ'q', htq', htEq⟩
        · refine ⟨r, hrP, ℙ.le_refl hrP, Or.inl ?_⟩
          intro s hsP hsr hsq
          exact hcompat ⟨s, hsP, hsr, hsq⟩
      obtain ⟨r, hrG, hDr⟩ := exists_mem_of_denseBelow hG hpG hD
      have hrP : r ∈ ℙ.P := hG.subset hrG
      have hqP : q ∈ ℙ.P := isPName_cond_mem hN₂ hσq
      rcases hDr with hincompat | ⟨σ', q', hσ'q', hrq', hrEq⟩
      · exfalso
        obtain ⟨t, htG, htr, htq⟩ := hG.compatible hrG hqG
        exact hincompat t (hG.subset htG) htr htq
      · have hσM : σ ∈ M.carrier := (mem_carrier_of_pair_mem hM₂ hσq).1
        have hσN : IsPName ℙ σ := IsPName.of_pair_mem hN₂ hσq
        have hσ'M : σ' ∈ M.carrier := (mem_carrier_of_pair_mem hM₁ hσ'q').1
        have hσ'N : IsPName ℙ σ' := IsPName.of_pair_mem hN₁ hσ'q'
        have hrank : ZFSet.rank σ' < ZFSet.rank τ₁ := rank_lt_of_pair_mem hσ'q'
        have hval : valG G σ' = valG G σ :=
          (ih_pair σ' σ hrank hσ'M hσM hσ'N hσN).1.mp ⟨r, hrG, hrEq⟩
        have hq'P : q' ∈ ℙ.P := isPName_cond_mem hN₁ hσ'q'
        have hq'G : q' ∈ G := hG.upward hrG hq'P hrq'
        exact ⟨σ', q', hσ'q', hq'G, hval.symm⟩

  constructor
  · constructor
    · exact eq_forward
    · -- equality backward
      intro hval
      let D : ZFSet.{u} → Prop := fun r =>
        forcesEq ℙ r τ₁ τ₂ ∨
        (∃ σ₁ q₁ : ZFSet.{u}, ZFSet.pair σ₁ q₁ ∈ τ₁ ∧ ℙ.le r q₁ ∧
          ∀ t : ZFSet.{u}, t ∈ ℙ.P → ℙ.le t r →
            ∀ σ₂ q₂ : ZFSet.{u}, ZFSet.pair σ₂ q₂ ∈ τ₂ →
              ¬ (ℙ.le t q₂ ∧ forcesEq ℙ t σ₁ σ₂)) ∨
        (∃ σ₂ q₂ : ZFSet.{u}, ZFSet.pair σ₂ q₂ ∈ τ₂ ∧ ℙ.le r q₂ ∧
          ∀ t : ZFSet.{u}, t ∈ ℙ.P → ℙ.le t r →
            ∀ σ₁ q₁ : ZFSet.{u}, ZFSet.pair σ₁ q₁ ∈ τ₁ →
              ¬ (ℙ.le t q₁ ∧ forcesEq ℙ t σ₁ σ₂))
      have hDense : ∀ q : ZFSet.{u}, q ∈ ℙ.P → ℙ.le q ℙ.one →
          ∃ r : ZFSet.{u}, r ∈ ℙ.P ∧ ℙ.le r q ∧ D r := by
        intro q hqP _
        by_cases hEq : forcesEq ℙ q τ₁ τ₂
        · exact ⟨q, hqP, ℙ.le_refl hqP, Or.inl hEq⟩
        · have hnot : ¬ ((∀ σ q₁ : ZFSet.{u}, ZFSet.pair σ q₁ ∈ τ₁ →
              ∀ r : ZFSet.{u}, r ∈ ℙ.P → ℙ.le r q → ℙ.le r q₁ →
                ∃ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ τ₂ ∧
                  ∃ s : ZFSet.{u}, s ∈ ℙ.P ∧ ℙ.le s r ∧ ℙ.le s q' ∧ forcesEq ℙ s σ σ') ∧
            (∀ σ' q' : ZFSet.{u}, ZFSet.pair σ' q' ∈ τ₂ →
              ∀ r : ZFSet.{u}, r ∈ ℙ.P → ℙ.le r q → ℙ.le r q' →
                ∃ σ q₁ : ZFSet.{u}, ∃ (_ : ZFSet.pair σ q₁ ∈ τ₁),
                  ∃ s : ZFSet.{u}, s ∈ ℙ.P ∧ ℙ.le s r ∧ ℙ.le s q₁ ∧ forcesEq ℙ s σ σ')) :=
            fun h => hEq ((forcesEq_def ℙ q τ₁ τ₂).mpr h)
          rw [not_and_or] at hnot
          rcases hnot with hC1 | hC2
          · push Not at hC1
            obtain ⟨σ₁, q₁, hpair1, r, hrP, hrq, hrq₁, hno⟩ := hC1
            refine ⟨r, hrP, hrq, Or.inr (Or.inl ?_)⟩
            refine ⟨σ₁, q₁, hpair1, hrq₁, ?_⟩
            intro t htP htr σ₂ q₂ hpair2 hconj
            exact hno σ₂ q₂ hpair2 t htP htr hconj.1 hconj.2
          · push Not at hC2
            obtain ⟨σ₂, q₂, hpair2, r, hrP, hrq, hrq₂, hno⟩ := hC2
            refine ⟨r, hrP, hrq, Or.inr (Or.inr ?_)⟩
            refine ⟨σ₂, q₂, hpair2, hrq₂, ?_⟩
            intro t htP htr σ₁ q₁ hpair1 hconj
            exact hno σ₁ q₁ hpair1 t htP htr hconj.1 hconj.2
      obtain ⟨p, hpG, hDp⟩ := exists_mem_of_denseBelow hG hG.one_mem hDense
      have hpP : p ∈ ℙ.P := hG.subset hpG
      rcases hDp with hEq | hleft | hright
      · exact ⟨p, hpG, hEq⟩
      · obtain ⟨σ₁, q₁, hpair1, hpq₁, hno⟩ := hleft
        have hq₁P : q₁ ∈ ℙ.P := isPName_cond_mem hN₁ hpair1
        have hq₁G : q₁ ∈ G := hG.upward hpG hq₁P hpq₁
        have hmem1 : valG G σ₁ ∈ valG G τ₁ := by
          rw [mem_valG]; exact ⟨σ₁, q₁, hpair1, hq₁G, rfl⟩
        rw [hval] at hmem1
        rw [mem_valG] at hmem1
        obtain ⟨σ₂, q₂, hpair2, hq₂G, hval12⟩ := hmem1
        have hσ₁M : σ₁ ∈ M.carrier := (mem_carrier_of_pair_mem hM₁ hpair1).1
        have hσ₁N : IsPName ℙ σ₁ := IsPName.of_pair_mem hN₁ hpair1
        have hσ₂M : σ₂ ∈ M.carrier := (mem_carrier_of_pair_mem hM₂ hpair2).1
        have hσ₂N : IsPName ℙ σ₂ := IsPName.of_pair_mem hN₂ hpair2
        have hrank : ZFSet.rank σ₁ < ZFSet.rank τ₁ := rank_lt_of_pair_mem hpair1
        obtain ⟨q, hqG, hqEq⟩ := (ih_pair σ₁ σ₂ hrank hσ₁M hσ₂M hσ₁N hσ₂N).1.mpr hval12
        have hqP : q ∈ ℙ.P := hG.subset hqG
        have hq₂P : q₂ ∈ ℙ.P := isPName_cond_mem hN₂ hpair2
        obtain ⟨r₁, hr₁G, hr₁p, hr₁q⟩ := hG.compatible hpG hqG
        obtain ⟨r, hrG, hr₁, hrq₂⟩ := hG.compatible hr₁G hq₂G
        have hr₁P : r₁ ∈ ℙ.P := hG.subset hr₁G
        have hrP : r ∈ ℙ.P := hG.subset hrG
        have hrp : ℙ.le r p := ℙ.le_trans hrP hr₁P hpP hr₁ hr₁p
        have hrq : ℙ.le r q := ℙ.le_trans hrP hr₁P hqP hr₁ hr₁q
        have hrEq : forcesEq ℙ r σ₁ σ₂ := forcesEq_mono ℙ hqP hqEq hrP hrq
        exact absurd ⟨hrq₂, hrEq⟩ (hno r hrP hrp σ₂ q₂ hpair2)
      · obtain ⟨σ₂, q₂, hpair2, hpq₂, hno⟩ := hright
        have hq₂P : q₂ ∈ ℙ.P := isPName_cond_mem hN₂ hpair2
        have hq₂G : q₂ ∈ G := hG.upward hpG hq₂P hpq₂
        have hmem2 : valG G σ₂ ∈ valG G τ₂ := by
          rw [mem_valG]; exact ⟨σ₂, q₂, hpair2, hq₂G, rfl⟩
        rw [← hval] at hmem2
        rw [mem_valG] at hmem2
        obtain ⟨σ₁, q₁, hpair1, hq₁G, hval12⟩ := hmem2
        have hσ₁M : σ₁ ∈ M.carrier := (mem_carrier_of_pair_mem hM₁ hpair1).1
        have hσ₁N : IsPName ℙ σ₁ := IsPName.of_pair_mem hN₁ hpair1
        have hσ₂M : σ₂ ∈ M.carrier := (mem_carrier_of_pair_mem hM₂ hpair2).1
        have hσ₂N : IsPName ℙ σ₂ := IsPName.of_pair_mem hN₂ hpair2
        have hrank : ZFSet.rank σ₁ < ZFSet.rank τ₁ := rank_lt_of_pair_mem hpair1
        obtain ⟨q, hqG, hqEq⟩ := (ih_pair σ₁ σ₂ hrank hσ₁M hσ₂M hσ₁N hσ₂N).1.mpr hval12.symm
        have hqP : q ∈ ℙ.P := hG.subset hqG
        have hq₁P : q₁ ∈ ℙ.P := isPName_cond_mem hN₁ hpair1
        obtain ⟨r₁, hr₁G, hr₁p, hr₁q⟩ := hG.compatible hpG hqG
        obtain ⟨r, hrG, hr₁, hrq₁⟩ := hG.compatible hr₁G hq₁G
        have hr₁P : r₁ ∈ ℙ.P := hG.subset hr₁G
        have hrP : r ∈ ℙ.P := hG.subset hrG
        have hrp : ℙ.le r p := ℙ.le_trans hrP hr₁P hpP hr₁ hr₁p
        have hrq : ℙ.le r q := ℙ.le_trans hrP hr₁P hqP hr₁ hr₁q
        have hrEq : forcesEq ℙ r σ₁ σ₂ := forcesEq_mono ℙ hqP hqEq hrP hrq
        exact absurd ⟨hrq₁, hrEq⟩ (hno r hrP hrp σ₁ q₁ hpair1)
  · constructor
    · exact mem_forward
    · exact mem_backward

/-- **Atomic Truth Lemma for equality**: for an `M`-generic filter `G` and
`ℙ`-names `τ₁, τ₂ ∈ M.carrier`, some condition in `G` forces `τ₁ = τ₂` if and
only if `τ₁` and `τ₂` have the same valuation under `G`. -/
public theorem atomic_truth_eq {M : TransZFModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G)
    {τ₁ τ₂ : ZFSet.{u}} (hM₁ : τ₁ ∈ M.carrier) (hM₂ : τ₂ ∈ M.carrier)
    (hN₁ : IsPName ℙ τ₁) (hN₂ : IsPName ℙ τ₂) :
    (∃ p : ZFSet.{u}, p ∈ G ∧ forcesEq ℙ p τ₁ τ₂) ↔ valG G τ₁ = valG G τ₂ :=
  (atomic_truth_aux hG (τ₁, τ₂) hM₁ hM₂ hN₁ hN₂).1

/-- **Atomic Truth Lemma for membership**: for an `M`-generic filter `G` and
`ℙ`-names `τ₁, τ₂ ∈ M.carrier`, some condition in `G` forces `τ₁ ∈ τ₂` if and
only if `valG G τ₁ ∈ valG G τ₂`. -/
public theorem atomic_truth_mem {M : TransZFModel.{u}} {ℙ : ForcingPoset M}
    {G : Set ZFSet.{u}} (hG : IsMGenericFilter ℙ G)
    {τ₁ τ₂ : ZFSet.{u}} (hM₁ : τ₁ ∈ M.carrier) (hM₂ : τ₂ ∈ M.carrier)
    (hN₁ : IsPName ℙ τ₁) (hN₂ : IsPName ℙ τ₂) :
    (∃ p : ZFSet.{u}, p ∈ G ∧ forcesMem ℙ p τ₁ τ₂) ↔ valG G τ₁ ∈ valG G τ₂ :=
  (atomic_truth_aux hG (τ₁, τ₂) hM₁ hM₂ hN₁ hN₂).2

end

end DeltaForcing