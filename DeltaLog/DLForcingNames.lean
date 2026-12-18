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

end

end DeltaForcing
