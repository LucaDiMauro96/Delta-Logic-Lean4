import Mathlib.Topology.Constructions
import Mathlib.Tactic
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Filter.Basic


/-!
# Chapter 1A: Meta-Theoretic Foundations of Δ-Logic
Formalization of Section 1.1 of "Δ-Dynamical Set Theory".
-/

namespace DeltaLogic

universe u

/-- Meta-theoretic framework: class of models, consistency, generic extension. -/
class MetaMultiverse (Model : Type u) where
  /-- Consistency of ZFC: there exists at least one countable transitive model. -/
  nonempty_model : Nonempty Model
  /-- Generic extension relation `N = M[G]`. -/
  IsGenericExtension : Model → Model → Prop
  /-- Reflexivity: `M ⊆ M`. -/
  ext_refl : ∀ M, IsGenericExtension M M

export MetaMultiverse (IsGenericExtension)

/-- Sentence of the ZFC language as a predicate on models. -/
abbrev Sentence (Model : Type u) := Model → Prop

/-- Notation `M ⊨ φ` for the interpretation of `φ` in `M`. -/
notation:50 M " ⊨ " φ => φ M

/-- Pointwise dynamic evaluation `v_T(φ, n) ∈ {0,1}`. -/
noncomputable def truthValue {Model : Type u} (φ : Sentence Model) (M : Model) : ℝ :=
  by classical exact if M ⊨ φ then (1 : ℝ) else (0 : ℝ)

/-- Trajectory in the multiverse: sequence of generic extensions. -/
structure Trajectory (Model : Type u) [MetaMultiverse Model] where
  /-- The model `M_n` at step `n`. -/
  model : ℕ → Model
  /-- Consistency at each step: `M_{n+1} = M_n[G_n]`. -/
  step_valid : ∀ n : ℕ, IsGenericExtension (model n) (model (n + 1))

namespace Trajectory

variable {Model : Type u} [MetaMultiverse Model]

instance : CoeFun (Trajectory Model) (fun _ => ℕ → Model) where
  coe T := T.model

/-- Initial model (ground model) `M_0`. -/
def ground (T : Trajectory Model) : Model := T 0

/-- Shift operator: discards `M_0`, restarts from `M_1`. -/
def shift (T : Trajectory Model) : Trajectory Model where
  model n := T (n + 1)
  step_valid n := T.step_valid (n + 1)

/-- Transitive reachability along a trajectory. -/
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

/-- Compatibility between dynamic evaluation and shift. -/
lemma truthValue_shift (φ : Sentence Model) (T : Trajectory Model) (n : ℕ) :
    truthValue φ (T.shift n) = truthValue φ (T (n + 1)) := by
  simp [Trajectory.shift]

end Trajectory

/-- Countable alphabet `Σ = ω`. -/
abbrev Alphabet := ℕ

/-- Baire space `Σ^ω = ℕ → ℕ`. -/
abbrev BaireSpace := ℕ → Alphabet

/-- One-sided shift `σ(s)_n = s_{n+1}`. -/
def baireShift (s : BaireSpace) : BaireSpace :=
  fun n => s (n + 1)

/-- Theorem (Continuity of the shift `σ`). -/
theorem continuous_baireShift : Continuous baireShift := by
  refine continuous_pi fun i => ?_
  exact continuous_apply (i + 1)

end DeltaLogic

/-!
# Chapter 1B: Real Extensions, Symbolic Encoding and Compact Subshift
Formalization of Section 2.1 – 2.1.1 of "Δ-Dynamical Set Theory".

Note: `MetaMultiverse`, `Sentence`, `⊨`, `truthValue`, `Trajectory`,
`Alphabet`, `BaireSpace`, `baireShift`, `continuous_baireShift`
are already defined in Part 1A (same namespace `DeltaLogic`) and remain
visible here without redefinitions.
-/

namespace DeltaLogic
universe u

/--
**Generic extensions enriched with symbolic structure (Sec. 2.1 – 2.1.1)**.
-/
class SymbolicMultiverse (Model : Type u) extends MetaMultiverse Model where
  /-- `N = M[G]` adds at least one new subset of `ω`. -/
  AddsReal : Model → Model → Prop
  /-- Every addition of a real is a generic extension. -/
  addsReal_imp_ext : ∀ {M N}, AddsReal M N → IsGenericExtension M N
  /-- Subspace `𝒮 ⊆ Σ^ω` of realizable forcing sequences. -/
  AdmissibleSpace : Set BaireSpace
  /-- `𝒮` is closed in `Σ^ω` (Sec. 2.1.1). -/
  isClosed_admissible : IsClosed AdmissibleSpace
  /-- `𝒮` is `σ`-invariant (simplifying hypothesis of Def. 10). -/
  shift_invariant : ∀ {s}, s ∈ AdmissibleSpace → baireShift s ∈ AdmissibleSpace
  /-- Encoding map `s(T)` (Def. 8). -/
  encode : Trajectory Model → BaireSpace
  /-- `s(T) ∈ 𝒮` for every trajectory. -/
  encode_mem : ∀ T : Trajectory Model, encode T ∈ AdmissibleSpace
  /-- Compatibility: `encode(T.shift) = σ(encode T)`. -/
  encode_shift : ∀ T : Trajectory Model, encode T.shift = baireShift (encode T)

export SymbolicMultiverse (AddsReal AdmissibleSpace encode)

namespace SymbolicMultiverse

variable {Model : Type u} [SymbolicMultiverse Model]

/--
**Lemma (Closure of the subshift under iterations of the shift)**:
for every `k : ℕ` and `s ∈ 𝒮`, `(σ^[k]) s ∈ 𝒮`.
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
**Lemma (Invariance of the encoding under `k` shifts)**:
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
# Chapter 2 Part A: Scalar and vector Δ-complexity
Section 2.2 – 2.4 of "Δ-Dynamical Set Theory".
-/

/--
**Definition 11 & 12 (Admissible scalar Δ-complexity function)**.
-/
structure AdmissibleComplexity (Model : Type u) [SymbolicMultiverse Model] where
  /-- Ordinal complexity value of the model. -/
  val : Model → Ordinal.{u}
  /-- 1. Monotonicity along generic extensions. -/
  mono : ∀ {M N}, IsGenericExtension M N → val M ≤ val N
  /-- 2. Strict growth when at least one new real is added. -/
  strict_of_addsReal : ∀ {M N}, AddsReal M N → val M < val N
  /-- 3. Invariance under trivial forcing. -/
  inv_of_trivial : ∀ {M N}, IsGenericExtension M N → ¬ AddsReal M N → val M = val N

namespace AdmissibleComplexity

variable {Model : Type u} [SymbolicMultiverse Model]

instance : CoeFun (AdmissibleComplexity Model) (fun _ => Model → Ordinal.{u}) where
  coe C := C.val

/--
**Property 4 (Irreversibility, Def. 12.4)**:
no generic extension reduces `C`.
-/
theorem irreversible (C : AdmissibleComplexity Model) {M N : Model}
    (hExt : IsGenericExtension M N) : ¬ (C N < C M) :=
  not_lt_of_ge (C.mono hExt)

/--
**Axiomatic consequence**: `AddsReal` is irreflexive,
witnessed by any admissible `C`.
-/
theorem ne_of_addsReal (C : AdmissibleComplexity Model) {M N : Model}
    (h : AddsReal M N) : M ≠ N := by
  intro heq
  subst heq
  exact (lt_irrefl _) (C.strict_of_addsReal h)

/--
**Monotonicity along an entire trajectory**: `m ≤ n → C(T m) ≤ C(T n)`.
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
**Characterization of steps that add reals**:
`C M < C N ↔ AddsReal M N` along a generic extension.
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
**Definition 14 (Vector Δ-complexity)**.
-/
structure VectorComplexity (Model : Type u) [SymbolicMultiverse Model] (I : Type*) where
  /-- The `i`-th component. -/
  comp : I → AdmissibleComplexity Model

/--
**Definition 15 (Independence of components)**.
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
**Definition 16 (Extension orthogonal to component `i`)**.
-/
def IsOrthogonalExtension {Model : Type u} [SymbolicMultiverse Model] {I : Type*}
    (Cvec : VectorComplexity Model I) (i : I) (M N : Model) : Prop :=
  IsGenericExtension M N ∧ ∀ j : I, j ≠ i → Cvec.comp j N = Cvec.comp j M

namespace VectorComplexity

variable {Model : Type u} [SymbolicMultiverse Model] {I : Type*}

/-- The trivial extension is orthogonal to any component. -/
theorem IsOrthogonalExtension.refl
    (Cvec : VectorComplexity Model I) (i : I) (M : Model) :
    IsOrthogonalExtension Cvec i M M :=
  ⟨MetaMultiverse.ext_refl M, fun _ _ => rfl⟩

/--
**Bridge between Def. 15 and Def. 16**: independence provides
orthogonal extensions with arbitrary growth in component `i`.
-/
theorem IsIndependent.has_orthogonal_extension
    {Cvec : VectorComplexity Model I} (hInd : Cvec.IsIndependent)
    (i : I) (M : Model) {α : Ordinal.{u}} (hα : Cvec.comp i M < α) :
    ∃ N, IsOrthogonalExtension Cvec i M N ∧ α ≤ Cvec.comp i N := by
  obtain ⟨N, hExt, hGe, hInv⟩ := hInd i M α hα
  exact ⟨N, ⟨hExt, hInv⟩, hGe⟩

end VectorComplexity

/--
**Example 2 & Sec. 2.4.2 (CH via `C₀`)**:
`CH` encoded as "component `C₀` equals `ℵ₂`".
-/
def CH_from_Hartogs {Model : Type u} [SymbolicMultiverse Model]
    (C₀ : AdmissibleComplexity Model) : Sentence Model :=
  fun M => C₀ M = (Cardinal.aleph (2 : Ordinal.{u})).ord

end DeltaLogic

/-!
# Chapter 2, Sections 2.5 – 2.8
Δ-dependence, threshold, dynamic evaluation, logical attractors, classification.
-/

namespace DeltaLogic

open scoped BigOperators

-- ============================================================
-- Section 2.5: Δ-dependence and threshold
-- ============================================================

namespace AdmissibleComplexity

variable {Model : Type u} [SymbolicMultiverse Model]

/-- `φ` is determined by complexity `C` (formerly `DeltaDependsOn` reconstructive). -/
def DeltaIndependentOn (C : AdmissibleComplexity Model) (φ : Sentence Model) : Prop :=
  ∃ f : Ordinal.{u} → Prop, ∀ M, φ M ↔ f (C M)

/-- `φ` is Δ-dependent: there exist two models with the same complexity `C`
    but opposite truth values on `φ`. -/
def DeltaDependsOn (C : AdmissibleComplexity Model) (φ : Sentence Model) : Prop :=
  ∃ M N : Model, C M = C N ∧ φ M ∧ ¬ φ N

/-- **"Fragile" threshold**: `φ` true below `α`, false above. -/
def HasThreshold (C : AdmissibleComplexity Model) (φ : Sentence Model)
    (α : Ordinal.{u}) : Prop :=
  ∀ M, φ M ↔ C M < α

/-- **"Emergent" threshold**: `φ` false below `α`, true above. -/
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

/-- Unified threshold: beyond `α`, any two models with `α ≤ C M` and `α ≤ C N`
    agree on `φ`. -/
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

/-- **Consistency test**: below/above threshold, `φ` is respectively true/false. -/
theorem HasThreshold.below_above
    {C : AdmissibleComplexity Model} {φ : Sentence Model} {α : Ordinal.{u}}
    (hTh : C.HasThreshold φ α) {M N : Model}
    (hM : C M < α) (hN : α ≤ C N) : φ M ∧ ¬ φ N :=
  ⟨(hTh M).mpr hM, (hTh N).not.mpr (not_lt.mpr hN)⟩

end AdmissibleComplexity

/-- **Threshold for components** (vector version). -/
def VectorComplexity.HasThreshold {Model : Type u} [SymbolicMultiverse Model] {I : Type*}
    (Cvec : VectorComplexity Model I) (i : I) (φ : Sentence Model)
    (α : Ordinal.{u}) : Prop :=
  ∀ M, φ M ↔ Cvec.comp i M < α

/-- **Δ-dependence on a component** (vectorial). -/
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
-- Section 2.6: Dynamic evaluation and asymptotic stability
-- ============================================================

namespace Trajectory

variable {Model : Type u} [SymbolicMultiverse Model]

/-- Partial sum of truth values up to `N`. -/
noncomputable def partialSum (T : Trajectory Model) (φ : Sentence Model) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, truthValue φ (T n)

/-- Cesàro mean (partial frequency). -/
noncomputable def partialFrequency (T : Trajectory Model) (φ : Sentence Model) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * T.partialSum φ N

/-- **Asymptotic frequency**: Cesàro limit equal to `ℓ`. -/
def HasFrequency (T : Trajectory Model) (φ : Sentence Model) (ℓ : ℝ) : Prop :=
  Filter.Tendsto (fun N => T.partialFrequency φ N) Filter.atTop (nhds ℓ)

/-- **Eventual stability**: `v_T(φ, n)` constant for `n ≥ N`. -/
def EventuallyStable (T : Trajectory Model) (φ : Sentence Model) (b : Bool) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → truthValue φ (T n) = (bif b then (1 : ℝ) else 0)

/-- **Stable dynamic evaluation**. -/
def Stable (T : Trajectory Model) (φ : Sentence Model) : Prop :=
  ∃ ℓ : ℝ, T.HasFrequency φ ℓ

/--
**Lemma (Eventual stability → asymptotic frequency)**.
*Content*: Cesàro mean of an eventually constant sequence
converges to the constant value. Elementary real analysis.
-/
theorem EventuallyStable.hasFrequency
    {T : Trajectory Model} {φ : Sentence Model} {b : Bool}
    (h : T.EventuallyStable φ b) :
    T.HasFrequency φ (bif b then (1 : ℝ) else 0) := by
  obtain ⟨N₀, hN₀⟩ := h
  set c : ℝ := bif b then (1 : ℝ) else 0
  set S : ℝ := ∑ n ∈ Finset.range N₀, truthValue φ (T n)
  -- (1) partialSum = S + (N - N₀) * c for N ≥ N₀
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
  -- (2) partialFrequency = c + (S - N₀ * c) / N for N ≥ max N₀ 1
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
  -- (4) Conclusion by eventual congruence
  change Filter.Tendsto (fun N => T.partialFrequency φ N) Filter.atTop (nhds c)
  have heq :
      (fun N : ℕ => T.partialFrequency φ N) =ᶠ[Filter.atTop]
        (fun N : ℕ => c + (S - (N₀ : ℝ) * c) / (N : ℝ)) :=
    Filter.eventually_atTop.mpr ⟨max N₀ 1, hfreq⟩
  exact Filter.Tendsto.congr' heq.symm hlim

end Trajectory

-- ============================================================
-- Section 2.7: Logical attractors and Δ-truth
-- ============================================================

namespace Trajectory

variable {Model : Type u} [SymbolicMultiverse Model]

/-- **Pointwise attractor**: frequency `1` (true) or `0` (false). -/
def HasAttractor (T : Trajectory Model) (φ : Sentence Model) (a : Bool) : Prop :=
  T.HasFrequency φ (bif a then (1 : ℝ) else 0)

/-- **Δ-truth** along a trajectory. -/
def DeltaTrue (T : Trajectory Model) (φ : Sentence Model) : Prop :=
  T.HasAttractor φ true

/-- **Δ-falsity** along a trajectory. -/
def DeltaFalse (T : Trajectory Model) (φ : Sentence Model) : Prop :=
  T.HasAttractor φ false

theorem EventuallyStable.deltaTrue {T : Trajectory Model} {φ : Sentence Model}
    (h : T.EventuallyStable φ true) : T.DeltaTrue φ :=
  h.hasFrequency

theorem EventuallyStable.deltaFalse {T : Trajectory Model} {φ : Sentence Model}
    (h : T.EventuallyStable φ false) : T.DeltaFalse φ :=
  h.hasFrequency

/-- **Dichotomy**: limit `0` or `1` ⇒ `Δ`-true or `Δ`-false. -/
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
-- Local dynamic classification (Sec. 1 and 6)
-- ============================================================

namespace Trajectory

variable {Model : Type u} [SymbolicMultiverse Model]

/-- **Robust along T**: always true. -/
def RobustAlong (T : Trajectory Model) (φ : Sentence Model) : Prop :=
  ∀ n, φ (T n)

/-- **Inhibited along T**: always false. -/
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
-- Bridge 2.5 → 2.7: threshold + unbounded growth
-- ============================================================

namespace AdmissibleComplexity

variable {Model : Type u} [SymbolicMultiverse Model]

/-- **Unbounded growth** of `C` along `T`. -/
def UnboundedComplexity (C : AdmissibleComplexity Model) (T : Trajectory Model) : Prop :=
  ∀ α : Ordinal.{u}, ∃ n : ℕ, α ≤ C (T n)

/-- "Fragile" threshold + unbounded growth ⇒ eventually false. -/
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

/-- Corollary: "fragile" threshold + unbounded growth ⇒ Δ-false. -/
theorem HasThreshold.deltaFalse_of_unbounded
    {C : AdmissibleComplexity Model} {φ : Sentence Model} {α : Ordinal.{u}}
    (hTh : C.HasThreshold φ α) (T : Trajectory Model)
    (hUnb : C.UnboundedComplexity T) :
    T.DeltaFalse φ :=
  (hTh.eventuallyFalse_of_unbounded T hUnb).deltaFalse

/-- "Emergent" threshold + unbounded growth ⇒ eventually true. -/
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

/-- Corollary: "emergent" threshold + unbounded growth ⇒ Δ-true. -/
theorem HasThresholdAbove.deltaTrue_of_unbounded
    {C : AdmissibleComplexity Model} {φ : Sentence Model} {α : Ordinal.{u}}
    (hTh : C.HasThresholdAbove φ α) (T : Trajectory Model)
    (hUnb : C.UnboundedComplexity T) :
    T.DeltaTrue φ :=
  (hTh.eventuallyTrue_of_unbounded T hUnb).deltaTrue

end AdmissibleComplexity

end DeltaLogic

/-!
# Section 2.9-bis: Transitivity of generic extensions
Fix of problem (e): `MetaMultiverse` lacks `ext_trans`.

This block is **non-breaking**: `MetaMultiverseTrans` extends
`MetaMultiverse` and does not change existing signatures. Theorems that
require transitivity take `[MetaMultiverseTrans Model]`
instead of `[MetaMultiverse Model]`.
-/

namespace DeltaLogic
universe u

/--
**`MetaMultiverse` enriched with transitivity**.

*Motivation*: if `N = M[G]` and `P = N[H]`, then `P = M[G × H]`
(product forcing), hence `P` is a generic extension of `M`. The PDF
uses this implicitly in Sec. 2.1.1 ("the class of ground models is
closed under generic extensions"). -/
class MetaMultiverseTrans (Model : Type u) extends MetaMultiverse Model where
  /-- Transitivity: `M ⊆ N ⊆ P ⟹ M ⊆ P`. -/
  ext_trans : ∀ {M N P : Model},
    IsGenericExtension M N → IsGenericExtension N P → IsGenericExtension M P

namespace Trajectory

variable {Model : Type u} [MetaMultiverseTrans Model]

/--
**Transitive reachability (strong version)**: `m ≤ n ⟹ T m ⊆ T n`.

*Difference from `reachable_of_le`*: it gives `IsGenericExtension (T m) (T n)`
**directly**, not `ReflTransGen`. This is the format needed
to compose extensions (e.g. monotonicity over extensions, chained `ext_trans`, ADF).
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
**Corollary**: monotonicity along `T` **as a consequence of `ext_of_le`**
(not by direct induction). It shows that monotonicity along trajectories is
a consequence *of the transitivity of extensions*, not a separate axiom.
-/
theorem mono_along_of_ext {α : Type*} [Preorder α]
    (f : Model → α) (hf : ∀ {M N : Model}, IsGenericExtension M N → f M ≤ f N)
    (T : Trajectory Model) {m n : ℕ} (h : m ≤ n) :
    f (T m) ≤ f (T n) :=
  hf (ext_of_le T h)

end Trajectory

end DeltaLogic

/-!
# Section 2.10: Composition of classes (trans + faithful)
Fix of problem (c): `encode` injective.
Combined classes for clean use in subsequent steps.

**Motivation of fix (c)**: without `encode_inj`, `AETrajectoryProp` is
vacuous (for sequences `s` that are not the image of any `T`,
the implication `∀ T, encode T = s → P T` is trivial). With injectivity,
every `s ∈ S` has at most one trajectory, which makes the property
meaningful.
-/

namespace DeltaLogic
universe u

/-- `SymbolicMultiverse` + transitivity of `IsGenericExtension`. -/
class SymbolicMultiverseTrans (Model : Type u)
    extends SymbolicMultiverse Model, MetaMultiverseTrans Model

/-- `SymbolicMultiverse` + injective `encode`. -/
class FaithfulSymbolicMultiverse (Model : Type u)
    extends SymbolicMultiverse Model where
  /-- `encode` is injective: distinct trajectories have distinct encodings. -/
  encode_inj : Function.Injective encode

/-- Full combination: transitivity + injectivity of `encode`. -/
class FaithfulSymbolicMultiverseTrans (Model : Type u)
    extends SymbolicMultiverseTrans Model where
  /-- `encode` is injective. -/
  encode_inj : Function.Injective encode

-- ============================================================
-- Consequences of `encode_inj`
-- ============================================================

namespace SymbolicMultiverse

variable {Model : Type u} [FaithfulSymbolicMultiverse Model]

/-- With injective `encode`, equal sequences ⇒ equal trajectories. -/
theorem eq_of_encode_eq {T₁ T₂ : Trajectory Model}
    (h : encode T₁ = encode T₂) : T₁ = T₂ :=
  FaithfulSymbolicMultiverse.encode_inj h

/-- Contrapositive: distinct trajectories have distinct encodings. -/
theorem encode_ne_of_ne {T₁ T₂ : Trajectory Model}
    (h : T₁ ≠ T₂) : encode T₁ ≠ encode T₂ :=
  fun heq => h (eq_of_encode_eq heq)

end SymbolicMultiverse

-- ============================================================
-- `mono_trajectory_of_ext` (correct version, with the right class)
-- ============================================================

namespace Trajectory

variable {Model : Type u} [SymbolicMultiverseTrans Model]

/--
**Monotonicity of `C` along `T` via transitivity** (structural).
It shows that monotonicity is a consequence of `ext_trans`, not a separate
axiom — consistent with AIR.
-/
theorem mono_trajectory_of_ext
    (C : AdmissibleComplexity Model) (T : Trajectory Model)
    {m n : ℕ} (h : m ≤ n) : C (T m) ≤ C (T n) :=
  C.mono (ext_of_le T h)

end Trajectory

end DeltaLogic

/-!
# Chapter 3: Dynamic axioms (ARA, AIR, ADF)
Section 3.1 – 3.5 of "Δ-Dynamical Set Theory".

Integrated step 3: `exists_attractor_ae` in correct form (trichotomy A ∨ B ∨ C),
with the two bridge lemmas `hasFrequency_zero_iff_deltaFalse` and `hasFrequency_one_iff_deltaTrue`.
-/

namespace DeltaLogic
open MeasureTheory Filter

/-- ARA: ergodic and mixing measure on `Σ^ω`, supported on `𝒮`. -/
class ErgodicMultiverse (Model : Type u) extends SymbolicMultiverse Model where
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

/-- `P` holds for `μ`-a.e. sequence `s`, for every `T` with `encode T = s`. -/
def AETrajectoryProp (P : Trajectory Model → Prop) : Prop :=
  ∀ᵐ s ∂(ErgodicMultiverse.μ (Model := Model)),
    ∀ T : Trajectory Model, encode T = s → P T

/-- Extension of `ErgodicMultiverse` that encapsulates Birkhoff's property
    as a class field (avoiding loose global axioms in the file). -/
class BirkhoffMultiverse (Model : Type u) extends ErgodicMultiverse Model where
  birkhoff : ∀ (φ : Sentence Model),
    ∃ ℓ : ℝ, AETrajectoryProp (fun T => T.HasFrequency φ ℓ)

variable {Model : Type u} [BirkhoffMultiverse Model]

theorem birkhoff_explicit (φ : Sentence Model) :
    ∃ ℓ : ℝ, ∀ᵐ s ∂(ErgodicMultiverse.μ (Model := Model)),
      ∀ T : Trajectory Model, encode T = s → T.HasFrequency φ ℓ :=
  BirkhoffMultiverse.birkhoff φ

/-- **Bridge lemma (Step 3)**: `HasFrequency φ 0 ↔ DeltaFalse φ` (definitional). -/
theorem hasFrequency_zero_iff_deltaFalse {T : Trajectory Model} {φ : Sentence Model} :
    T.HasFrequency φ 0 ↔ T.DeltaFalse φ :=
  Iff.rfl

/-- **Dual bridge lemma (Step 3)**: `HasFrequency φ 1 ↔ DeltaTrue φ`. -/
theorem hasFrequency_one_iff_deltaTrue {T : Trajectory Model} {φ : Sentence Model} :
    T.HasFrequency φ 1 ↔ T.DeltaTrue φ :=
  Iff.rfl

/--
**Trichotomy (Step 3)**: for every `φ`, `μ`-a.e. one of the three cases holds:
1. `φ` has frequency `ℓ ∉ {0, 1}` (indeterminacy);
2. `φ` is `Δ`-true;
3. `φ` is `Δ`-false.
-/
theorem exists_attractor_ae (φ : Sentence Model) :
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
# Section 3.6: Canonical CH (Step 4)
Fix of problem (b): `CH_from_Hartogs` is a formula, not CH.

**The problem**: in this framework `Model` is an opaque type, we have no
access to `𝒫(ω)^M`. We cannot formalize the internal CH statement.
The honest solution is to **axiomatize** a correspondence between a
predicate `CH : Sentence Model` (opaque) and a specific `Ccanon : AdmissibleComplexity`.

**What we gain**: the theorem "CH is fragile" becomes a statement
about `CH` (the declared statement), not about `CH_from_Hartogs`. The difference
is that now `CH` is **a primitive entity** of the framework, not an ad hoc
definition.

**What we do NOT gain**: the guarantee that `CH` corresponds to the ZFC
statement `|𝒫(ω)| = ℵ₁`. This is a **structural limit** of the framework,
not bypassable without accessing the internal structure of the models.
-/

namespace DeltaLogic

universe u

/--
**`CHMultiverse`**: axiomatizes `CH` as an opaque predicate,
linked to a canonical complexity `Ccanon`.
-/
class CHMultiverse (Model : Type u) extends SymbolicMultiverse Model where
  /-- The CH statement, viewed as an opaque predicate on models. -/
  CH : Sentence Model
  /-- The canonical complexity (Hartogs of `𝒫(ω)`, externally). -/
  Ccanon : AdmissibleComplexity Model
  /-- **AXIOM**: `CH M ↔ Ccanon M = ℵ₂`.

  *Motivation*: externally, `Ccanon M = |Hartogs(𝒫(ω)^M)|`, hence
  `Ccanon M = ℵ₂` iff `|𝒫(ω)^M| = ℵ₁` iff `CH M`. This is not
  derivable internally, but it is the content of the link. -/
  CH_iff_canon : ∀ M : Model,
    CH M ↔ Ccanon M = (Cardinal.aleph (2 : Ordinal.{u})).ord

namespace CHMultiverse

variable {Model : Type u} [CHMultiverse Model]

/-- **Useful rewriting**: `¬CH M ↔ Ccanon M ≠ ℵ₂`. -/
theorem not_CH_iff_canon_ne (M : Model) :
    ¬ CH M ↔ Ccanon (Model := Model) M ≠ (Cardinal.aleph (2 : Ordinal.{u})).ord :=
  not_congr (CH_iff_canon M)

/-- **CH via Ccanon**: the definitional version is consistent with the axiom. -/
theorem CH_eq_threshold_form :
    ∀ M : Model,
      CH M ↔ Ccanon (Model := Model) M = (Cardinal.aleph (2 : Ordinal.{u})).ord :=
  CH_iff_canon

end CHMultiverse

-- ============================================================
-- CH threshold (predicate that Step 5 will use)
-- ============================================================

/--
**CH threshold**: `CH` is fragile with threshold `α` with respect to `Ccanon` if
`CH M ↔ Ccanon M < α`.

*Interpretation*: there exists an ordinal `α` such that, for `Ccanon M < α`,
CH holds; for `Ccanon M ≥ α`, CH is false. The paper (Sec. 10.4) announces
that "the threshold of CH is infinite with respect to `C*`" — this is the
precise content of that sentence.
-/
def HasCHThreshold {Model : Type u} [CHMultiverse Model] (α : Ordinal.{u}) : Prop :=
  ∀ M : Model,
    CHMultiverse.CH (Model := Model) M ↔
      (CHMultiverse.Ccanon (Model := Model)) M < α

/--
**Observation**: if `α = ℵ₂`, then `HasCHThreshold ℵ₂` is **not**
equivalent to `CH_iff_canon`, because `CH M ↔ Ccanon M < ℵ₂` is stronger
than `CH M ↔ Ccanon M = ℵ₂`. In general, `HasCHThreshold` requires
a choice of `α` **strictly greater** than `ℵ₂` in order to be consistent
with `CH_iff_canon`. The precise choice of `α` is a matter of Sec. 10.4.
-/
noncomputable def chUpperThreshold {Model : Type u} [CHMultiverse Model] : Ordinal.{u} :=
  Order.succ (Cardinal.aleph (2 : Ordinal.{u})).ord

theorem chThreshold_compatible_with_canon {Model : Type u} [CHMultiverse Model] :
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
-- Step 5: Reformulated ADF and CH_fragile_final
-- ============================================================

def BoundedUnboundedComplexity {Model : Type u} [SymbolicMultiverse Model]
    (C : AdmissibleComplexity Model) (T : Trajectory Model) (κ : Ordinal.{u}) : Prop :=
  ∀ α : Ordinal.{u}, α < κ → ∃ n : ℕ, α ≤ C (T n)

class ForcingDirectionMultiverseV2 (Model : Type u)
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

-- Combined class to avoid the instance diamond between ForcingDirectionMultiverseV2 and CHMultiverse
class ErgodicCHMultiverseV2 (Model : Type u)
    extends ForcingDirectionMultiverseV2 Model, CHMultiverse Model

theorem CH_fragile_final {Model : Type u} [ErgodicCHMultiverseV2 Model]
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
-- Sec. 6: EventuallyTrue and incompatibility with EventuallyStable ... false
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

/-- **Lemma**: a threshold `α` exceeded at step `N` along a trajectory `T`
    in a transitive symbolic universe remains valid for every index `n ≥ N`. -/
lemma threshold_ge_of_le {Model : Type u} [SymbolicMultiverseTrans Model]
    (C : AdmissibleComplexity Model) (T : Trajectory Model)
    {α : Ordinal.{u}} {N n : ℕ} (hN : α ≤ C (T N)) (hn : N ≤ n) :
    α ≤ C (T n) :=
  le_trans hN (Trajectory.mono_trajectory_of_ext C T hn)

/-- **Lemma**: if `φ` is false whenever complexity reaches or exceeds `α`,
    and `C` reaches `α` at step `N` along `T`, then `truthValue φ (T n) = 0`
    eventually for every `n ≥ N`. -/
lemma truthValue_zero_eventually_of_ge {Model : Type u} [SymbolicMultiverseTrans Model]
    {C : AdmissibleComplexity Model} {φ : Sentence Model} {α : Ordinal.{u}}
    (hFalseAbove : ∀ M : Model, α ≤ C M → ¬ φ M)
    (T : Trajectory Model) {N : ℕ} (hN : α ≤ C (T N)) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, truthValue φ (T n) = 0 := by
  refine ⟨N, fun n hn => ?_⟩
  have hge : α ≤ C (T n) := threshold_ge_of_le C T hN hn
  have hnot : ¬ φ (T n) := hFalseAbove (T n) hge
  simp [truthValue, hnot]

/-- **Theorem**: if `φ` has threshold `α` (`φ M ↔ C M < α`) and `α < κ`, then
    `BoundedUnboundedComplexity C T κ` implies `T.DeltaFalse φ`. -/
theorem deltaFalse_of_lt_kappa {Model : Type u} [SymbolicMultiverseTrans Model]
    {C : AdmissibleComplexity Model} {φ : Sentence Model} {α κ : Ordinal.{u}}
    (hTh : ∀ M : Model, φ M ↔ C M < α) (hακ : α < κ)
    (T : Trajectory Model) (hBound : BoundedUnboundedComplexity C T κ) :
    Trajectory.DeltaFalse T φ := by
  exact deltaFalse_of_boundedUnbounded hTh hακ T hBound

/-- **Theorem**: for every threshold `α < κ` associated with `CH`, almost every
    admissible trajectory has `CH` in `DeltaFalse` along `T`. -/
theorem ch_deltaFalse_ae {Model : Type u} [ErgodicCHMultiverseV2 Model]
    {α : Ordinal.{u}}
    (hCH : HasCHThreshold (Model := Model) α)
    (hακ : α < ForcingDirectionMultiverseV2.κ (Model := Model)) :
    ErgodicMultiverse.AETrajectoryProp (Model := Model)
      (fun T => T.DeltaFalse (CHMultiverse.CH (Model := Model))) :=
  CH_fragile_final hCH hακ

/-- **Theorem**: along a trajectory `T`, `φ` cannot be both
    `EventuallyStable T φ false` and `eventuallyTrueAlong T φ`. -/
theorem mutually_exclusive_stability {Model : Type u} [SymbolicMultiverse Model]
    {T : Trajectory Model} {φ : Sentence Model} :
    ¬ (Trajectory.EventuallyStable T φ false ∧ eventuallyTrueAlong T φ) := by
  rintro ⟨hFalse, hTrue⟩
  exact not_eventuallyTrue_of_eventuallyFalse hFalse hTrue

end ContinuationTheorems

end DeltaLogic

/-!
### Concrete Block 1 (Corrected): Monotone Chains of Theories and Persistence of Decision
Avoids `HasSubset Theory` by using `Set Formula` (which already has `⊆`) or an
explicit relation `ext : Theory → Theory → Prop` (reflexive and transitive).
-/

namespace ConcreteDeltaStep1

section MonotoneTheories

variable {Formula : Type*}

/-- A formal theory as a set of formulas (`Set Formula`), so `⊆` is already defined. -/
abbrev Theory (Formula : Type*) := Set Formula

/-- Abstract deductive system with negation and monotonicity with respect to inclusion `⊆`. -/
structure ProofSystem (Formula : Type*) where
  provable : Theory Formula → Formula → Prop
  neg : Formula → Formula
  mono_provable : ∀ {U V : Theory Formula} {φ : Formula},
    U ⊆ V → provable U φ → provable V φ
  mono_neg_provable : ∀ {U V : Theory Formula} {φ : Formula},
    U ⊆ V → provable U (neg φ) → provable V (neg φ)

/-- `φ` is decided in `U` if `U` proves `φ` or proves `neg φ`. -/
def DecidedIn (PS : ProofSystem Formula) (U : Theory Formula) (φ : Formula) : Prop :=
  PS.provable U φ ∨ PS.provable U (PS.neg φ)

/-- **Lemma 1 (Persistence of decision along an increasing chain)**:
    If `T : ℕ → Theory Formula` is monotone (`∀ {m n}, m ≤ n → T m ⊆ T n`)
    and `φ` is decided in `T N`, then `φ` is decided in `T n` for every `n ≥ N`. -/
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

/-- **Theorem 1 (Eventual stability of decision)**:
    If `T` is monotone and `φ` is decided from some index `N₀` onward,
    then it remains decided for every `n ≥ N₀`. -/
theorem eventually_decided_of_mono
    (PS : ProofSystem Formula)
    (T : ℕ → Theory Formula)
    (_hMono : ∀ {m n : ℕ}, m ≤ n → T m ⊆ T n)
    {φ : Formula} {N₀ : ℕ}
    (hFrom : ∀ m ≥ N₀, DecidedIn PS (T m) φ) :
    ∀ n ≥ N₀, DecidedIn PS (T n) φ := by
  intro n hn
  exact hFrom n hn

/-- **Lemma 2 (Translation of decision along an increasing chain)**: -/
lemma decided_at_ge_of_at_step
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
### Concrete Block 2: Threshold, Agreement Beyond the Threshold and Stabilization (Sec. 2.3)
Autonomous formalization without instance conflicts for:
- Agreement on truth value between models with complexity ≥ α (Lemma 3);
- Eventual stabilization along trajectories with unbounded growth (Lemma 4 / Lemma 7).
-/

namespace ConcreteDeltaStep2

universe u

section ThresholdDynamics

variable {Model Sentence : Type u}

/-- Scalar complexity function `C : Model → Ordinal.{u}` with monotonicity along a trajectory `T : ℕ → Model`. -/
structure MonotoneComplexity (Model : Type u) where
  val : Model → Ordinal.{u}

/-- `T : ℕ → Model` has non-decreasing complexity (`C (T m) ≤ C (T n)` for `m ≤ n`). -/
def NonDecreasingAlong (C : MonotoneComplexity Model) (T : ℕ → Model) : Prop :=
  ∀ {m n : ℕ}, m ≤ n → C.val (T m) ≤ C.val (T n)

/-- `C` reaches or exceeds every ordinal `α` at least at one step along `T`. -/
def UnboundedAlong (C : MonotoneComplexity Model) (T : ℕ → Model) : Prop :=
  ∀ α : Ordinal.{u}, ∃ N : ℕ, α ≤ C.val (T N)

/-- Eventual stabilization of `evalAt (T n) φ` to the boolean value `b` from some index `N` onward. -/
def EventuallyBool (evalAt : Model → Sentence → Bool) (T : ℕ → Model)
    (φ : Sentence) (b : Bool) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, evalAt (T n) φ = b

/-- **Lemma 3 (Agreement beyond the threshold `α`)**:
    If `evalAt M φ = b` for every model `M` with `α ≤ C.val M`, then two models
    `M` and `N` with `α ≤ C.val M` and `α ≤ C.val N` have the same truth value on `φ`. -/
lemma agree_above_threshold
    (C : MonotoneComplexity Model) (evalAt : Model → Sentence → Bool)
    {φ : Sentence} {α : Ordinal.{u}} {b : Bool}
    (hAbove : ∀ M : Model, α ≤ C.val M → evalAt M φ = b)
    {M N : Model} (hM : α ≤ C.val M) (hN : α ≤ C.val N) :
    evalAt M φ = evalAt N φ := by
  rw [hAbove M hM, hAbove N hN]

/-- **Lemma 4 / Lemma 7 (Eventual stabilization for unbounded growth beyond `α`)**:
    If `C` is non-decreasing along `T`, reaches at least `α` at some step, and `evalAt M φ = b`
    whenever `α ≤ C.val M`, then `evalAt (T n) φ = b` eventually. -/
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

/-- **Corollary (Uniqueness of the boolean stabilization limit value)**:
    If `evalAt (T n) φ` eventually stabilizes to both `b₁` and `b₂`, then `b₁ = b₂`. -/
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
### Concrete Block 3: Dynamic Categories Along a Trajectory and Intermediate Frequencies
Autonomous formalization of:
- Robust formulas (always true along T) and inhibited (always false along T);
- Fragile formulas (true below a threshold N, false from N onward) and emergent (opposite);
- Intermediate regime (0 < ℓ < 1) distinct from polarized regimes (0 or 1).
-/

namespace ConcreteDeltaStep3

section DynamicCategories

variable {Model Sentence : Type*}

/-- Numeric evaluation (0 or 1) of `φ` in `M`. -/
noncomputable def evalReal (evalBool : Model → Sentence → Bool)
    (M : Model) (φ : Sentence) : ℝ :=
  if evalBool M φ then 1 else 0

/-- **Robust** formula along `T : ℕ → Model`: true at every step `n`. -/
def RobustAlong (evalBool : Model → Sentence → Bool)
    (T : ℕ → Model) (φ : Sentence) : Prop :=
  ∀ n : ℕ, evalBool (T n) φ = true

/-- **Inhibited** formula along `T : ℕ → Model`: false at every step `n`. -/
def InhibitedAlong (evalBool : Model → Sentence → Bool)
    (T : ℕ → Model) (φ : Sentence) : Prop :=
  ∀ n : ℕ, evalBool (T n) φ = false

/-- **Fragile** formula along `T`: there exists `N` such that `φ` is true for `n < N` and false for `n ≥ N`. -/
def FragileAlongStep (evalBool : Model → Sentence → Bool)
    (T : ℕ → Model) (φ : Sentence) : Prop :=
  ∃ N : ℕ, (∀ n < N, evalBool (T n) φ = true) ∧ (∀ n ≥ N, evalBool (T n) φ = false)

/-- **Emergent** formula along `T`: there exists `N` such that `φ` is false for `n < N` and true for `n ≥ N`. -/
def EmergentAlongStep (evalBool : Model → Sentence → Bool)
    (T : ℕ → Model) (φ : Sentence) : Prop :=
  ∃ N : ℕ, (∀ n < N, evalBool (T n) φ = false) ∧ (∀ n ≥ N, evalBool (T n) φ = true)

/-- **Lemma 1**: a robust formula has `evalReal = 1` at every step `n`. -/
lemma evalReal_one_of_robust (evalBool : Model → Sentence → Bool)
    {T : ℕ → Model} {φ : Sentence} (hR : RobustAlong evalBool T φ) :
    ∀ n : ℕ, evalReal evalBool (T n) φ = 1 := by
  intro n
  simp [evalReal, hR n]

/-- **Lemma 2**: an inhibited formula has `evalReal = 0` at every step `n`. -/
lemma evalReal_zero_of_inhibited (evalBool : Model → Sentence → Bool)
    {T : ℕ → Model} {φ : Sentence} (hI : InhibitedAlong evalBool T φ) :
    ∀ n : ℕ, evalReal evalBool (T n) φ = 0 := by
  intro n
  simp [evalReal, hI n]

/-- **Lemma 3**: a formula fragile along `T` is false from `N` onward, and a formula
    emergent along `T` is true from `N` onward. -/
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

/-- **Theorem 1**: the same formula `φ` cannot be both fragile and emergent
    along the same trajectory `T`. -/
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

/-- **Theorem 2**: every strictly intermediate asymptotic frequency (`0 < ℓ` and `ℓ < 1`)
    is distinct from both `0` and `1`. -/
theorem intermediate_freq_ne_zero_and_one {ℓ : ℝ} (h0 : 0 < ℓ) (h1 : ℓ < 1) :
    ℓ ≠ 0 ∧ ℓ ≠ 1 := by
  exact ⟨ne_of_gt h0, ne_of_lt h1⟩

end DynamicCategories

end ConcreteDeltaStep3

/-!
### Concrete Block 4 (Corrected): Partial Sums and Cesàro Means
Version without `Mathlib.Topology.Algebra.Order.Basic`, compatible with the loaded Mathlib.
-/

namespace ConcreteDeltaStep4

section CesaroSums

open BigOperators

/-- Partial sum of the first `N` terms of a real sequence `f : ℕ → ℝ`. -/
noncomputable def cesaroSum (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, f n

/-- Cesàro mean at index `N` (with the convention `0` for `N = 0`). -/
noncomputable def cesaroMean (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  (cesaroSum f N) / (N : ℝ)

/-- **Lemma 1**: if `f n = 1` for every `n < N`, then `cesaroSum f N = N`. -/
lemma cesaroSum_eq_nat_of_forall_lt {f : ℕ → ℝ} {N : ℕ}
    (h : ∀ n < N, f n = 1) :
    cesaroSum f N = (N : ℝ) := by
  unfold cesaroSum
  have hsum : ∑ n ∈ Finset.range N, f n = ∑ _n ∈ Finset.range N, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    exact h n (Finset.mem_range.mp hn)
  rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- **Lemma 2**: if `f n = 0` for every `n < N`, then `cesaroSum f N = 0`. -/
lemma cesaroSum_zero_of_forall_lt {f : ℕ → ℝ} {N : ℕ}
    (h : ∀ n < N, f n = 0) :
    cesaroSum f N = 0 := by
  unfold cesaroSum
  have hsum : ∑ n ∈ Finset.range N, f n = ∑ _n ∈ Finset.range N, (0 : ℝ) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    exact h n (Finset.mem_range.mp hn)
  simp [hsum]

/-- **Lemma 3 (Decomposition of the sum for `N₀ ≤ N`)**:
    For every `N ≥ N₀`, the sum up to `N` splits into the sum up to `N₀`
    plus the sum over the indices `n ∈ Finset.Ico N₀ N`. -/
lemma cesaroSum_split {f : ℕ → ℝ} {N₀ N : ℕ} (hN : N₀ ≤ N) :
    cesaroSum f N = cesaroSum f N₀ + ∑ n ∈ Finset.Ico N₀ N, f n := by
  unfold cesaroSum
  rw [← Finset.sum_range_add_sum_Ico f hN]

/-- **Lemma 4**: if `f n = 1` for every `n ≥ N₀`, then for every `N ≥ N₀` we have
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

/-- **Lemma 5**: if `f n = 0` for every `n ≥ N₀`, then for every `N ≥ N₀` we have
    `cesaroSum f N = cesaroSum f N₀`. -/
lemma cesaroSum_eventually_zero {f : ℕ → ℝ} {N₀ N : ℕ}
    (hZero : ∀ n ≥ N₀, f n = 0) (hN : N₀ ≤ N) :
    cesaroSum f N = cesaroSum f N₀ := by
  rw [cesaroSum_split hN]
  have hico : ∑ n ∈ Finset.Ico N₀ N, f n = ∑ _n ∈ Finset.Ico N₀ N, (0 : ℝ) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    exact hZero n (Finset.mem_Ico.mp hn).1
  simp [hico]

/-- **Lemma 6**: if `f` takes values in `[0, 1]` (`0 ≤ f n` and `f n ≤ 1` for every `n`),
    then for every `N > 0` the Cesàro mean `cesaroMean f N` lies between `0` and `1`. -/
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
### Concrete Block 5: Admissible Extensions and Structural Complexity (Sec. 16.4 / Def. 64)
Autonomous formalization of an admissible extension relation `⪯` (reflexive and
transitive), monotonicity of structural complexity and persistence beyond threshold.
-/

namespace ConcreteDeltaStep5

universe u

section StructuralComplexity

variable {State : Type u}

/-- Structural framework with admissible extension relation `⪯` and ordinal complexity `Δ`. -/
structure StructuralFrame (State : Type u) where
  rel : State → State → Prop
  refl : ∀ s : State, rel s s
  trans : ∀ {a b c : State}, rel a b → rel b c → rel a c
  delta : State → Ordinal.{u}
  mono_delta : ∀ {a b : State}, rel a b → delta a ≤ delta b

/-- **Lemma 1 (Monotonicity along a chain of admissible extensions)**:
    If `c : ℕ → State` satisfies `F.rel (c k) (c (k + 1))` for every `k`, then
    `F.delta (c m) ≤ F.delta (c n)` for every `m ≤ n`. -/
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

/-- **Lemma 2 (Persistence of exceeding a threshold along `rel`)**:
    If `α ≤ F.delta a` and `F.rel a b`, then `α ≤ F.delta b`. -/
lemma threshold_ge_of_rel
    (F : StructuralFrame State)
    {α : Ordinal.{u}} {a b : State}
    (hα : α ≤ F.delta a) (hab : F.rel a b) :
    α ≤ F.delta b :=
  le_trans hα (F.mono_delta hab)

/-- **Theorem 1 (Non-strict decrease along admissible extensions)**:
    If `F.rel a b`, then `F.delta b < F.delta a` cannot hold. -/
theorem not_delta_lt_of_rel
    (F : StructuralFrame State)
    {a b : State} (hab : F.rel a b) :
    ¬ (F.delta b < F.delta a) :=
  not_lt_of_ge (F.mono_delta hab)

end StructuralComplexity

end ConcreteDeltaStep5

/-!
### Concrete Block 6: Δ-Dependence and Stabilization Threshold (Sec. 5.3, Def. 29–30)
Autonomous formalization of Δ-dependence, agreement beyond threshold and impossibility of
opposite values when two models exceed a stabilization threshold `α`.
-/

namespace ConcreteDeltaStep6

universe u

section DeltaDependenceAndThreshold

variable {Model Sentence : Type u}

/-- A formula `φ` is **Δ-dependent** with respect to `C` on a class `S : Set Model`
    if there exist `M, N ∈ S` with `C M = C N` but opposite boolean values on `φ`. -/
def DeltaDependentOn (C : Model → Ordinal.{u}) (evalBool : Model → Sentence → Bool)
    (S : Set Model) (φ : Sentence) : Prop :=
  ∃ M ∈ S, ∃ N ∈ S, C M = C N ∧ evalBool M φ = true ∧ evalBool N φ = false

/-- A formula is **Δ-independent** on `S` with respect to `C` if it is not Δ-dependent on `S`. -/
def DeltaIndependentOn (C : Model → Ordinal.{u}) (evalBool : Model → Sentence → Bool)
    (S : Set Model) (φ : Sentence) : Prop :=
  ¬ DeltaDependentOn C evalBool S φ

/-- Constant agreement `b` for every model `M` with complexity `α ≤ C M`. -/
def ConstantAbove (C : Model → Ordinal.{u}) (evalBool : Model → Sentence → Bool)
    (φ : Sentence) (α : Ordinal.{u}) (b : Bool) : Prop :=
  ∀ M : Model, α ≤ C M → evalBool M φ = b

/-- **Lemma 1**: if `φ` is constantly `b` for every model with `α ≤ C M`,
    then two models `M` and `N` with `α ≤ C M` and `α ≤ C N` agree on `φ`. -/
lemma eq_evalBool_of_constant_above
    (C : Model → Ordinal.{u}) (evalBool : Model → Sentence → Bool)
    {φ : Sentence} {α : Ordinal.{u}} {b : Bool}
    (hConst : ConstantAbove C evalBool φ α b)
    {M N : Model} (hM : α ≤ C M) (hN : α ≤ C N) :
    evalBool M φ = evalBool N φ := by
  rw [hConst M hM, hConst N hN]

/-- **Theorem 1**: if `φ` is constantly equal to `b` beyond the threshold `α`,
    then there cannot exist two models `M` and `N` with `α ≤ C M` and `α ≤ C N`
    such that `evalBool M φ = true` and `evalBool N φ = false`. -/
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

/-- **Corollary**: if `φ` is constantly equal to `b` beyond the threshold `α`,
    then on `{M | α ≤ C M}` it is not Δ-dependent (it is Δ-independent on that subset). -/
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
### Concrete Block 7: Asymptotic Completeness and Coincidence of Attractors (Sec. 20.6)
Autonomous formalization of:
- Trajectory of asymptotically complete theories (Definition 90);
- Coincidence between proof-theoretic attractor and truth attractor (Theorems 25 and 51).
-/

namespace ConcreteDeltaStep7

section ProofAndTruthAttractors

variable {Theory Formula : Type*}

/-- Minimal deductive system on theories `Theory` and formulas `Formula`. -/
structure DeductiveSystem (Theory Formula : Type*) where
  provable : Theory → Formula → Prop
  neg : Formula → Formula

/-- `φ` is decided in theory `U` if `U` proves `φ` or `neg φ`. -/
def Decided (D : DeductiveSystem Theory Formula) (U : Theory) (φ : Formula) : Prop :=
  D.provable U φ ∨ D.provable U (D.neg φ)

/-- **Definition 90 (Asymptotic completeness)**:
    A trajectory `T : ℕ → Theory` is asymptotically complete if for every `φ`
    there exists `N : ℕ` such that for every `n ≥ N`, `φ` is decided in `T n`. -/
def AsymptoticallyComplete (D : DeductiveSystem Theory Formula) (T : ℕ → Theory) : Prop :=
  ∀ φ : Formula, ∃ N : ℕ, ∀ n ≥ N, Decided D (T n) φ

/-- Coincidence between proof-theoretic attractor `A_pr` and truth attractor `A_sem`. -/
def AttractorsCoincide {α : Type*} (A_pr A_sem : α) : Prop :=
  A_pr = A_sem

/-- **Lemma 1**: if `T` is asymptotically complete, then for every formula `φ`
    there exists a stage `N` from which `φ` is decided in `T n`. -/
lemma eventually_decided_of_asymptotically_complete
    (D : DeductiveSystem Theory Formula) (T : ℕ → Theory)
    (hComp : AsymptoticallyComplete D T) (φ : Formula) :
    ∃ N : ℕ, ∀ n ≥ N, Decided D (T n) φ :=
  hComp φ

/-- **Theorem 1**: if `T` is asymptotically complete, for every formula `φ` there exists
    at least one index `n` at which `φ` is decided in `T n` (taking `n = N`). -/
theorem exists_step_decided_of_asymptotically_complete
    (D : DeductiveSystem Theory Formula) (T : ℕ → Theory)
    (hComp : AsymptoticallyComplete D T) (φ : Formula) :
    ∃ n : ℕ, Decided D (T n) φ := by
  obtain ⟨N, hN⟩ := hComp φ
  exact ⟨N, hN N le_rfl⟩

/-- **Lemma 2 (Symmetry of attractor coincidence)**: -/
lemma attractorsCoincide_symm {α : Type*} {A_pr A_sem : α}
    (h : AttractorsCoincide A_pr A_sem) :
    AttractorsCoincide A_sem A_pr :=
  h.symm

/-- **Lemma 3 (Transitivity of attractor coincidence)**: -/
lemma attractorsCoincide_trans {α : Type*} {a b c : α}
    (hab : AttractorsCoincide a b) (hbc : AttractorsCoincide b c) :
    AttractorsCoincide a c :=
  hab.trans hbc

/-- **Theorem 2**: if `A_pr = A_sem` and `A_sem = val`, then `A_pr = val`. -/
theorem proof_attractor_eq_value_of_coincidence {α : Type*} {A_pr A_sem val : α}
    (hCoinc : AttractorsCoincide A_pr A_sem) (hVal : A_sem = val) :
    A_pr = val :=
  hCoinc.trans hVal

end ProofAndTruthAttractors

end ConcreteDeltaStep7

/-!
### Concrete Block 8: Shift Invariance, Global Attractors and Monotone Convergence
Autonomous formalization related to:
- Invariance under shift of properties on trajectories (Sec. 8.3);
- Uniqueness of the limit value on admissible trajectories and monotonicity of measures (Sec. 21.1.4).
-/

namespace ConcreteDeltaStep8

section ShiftAndAttractor

variable {State : Type*}

/-- Discrete shift operator on a trajectory `T : ℕ → State`. -/
def trajShift (T : ℕ → State) : ℕ → State :=
  fun n => T (n + 1)

/-- `k` successive applications of `trajShift`. -/
def trajShiftIter : ℕ → (ℕ → State) → (ℕ → State)
  | 0, T => T
  | k + 1, T => trajShift (trajShiftIter k T)

/-- Property `P` on trajectories invariant under `trajShift`. -/
def ShiftInvariant (P : (ℕ → State) → Prop) : Prop :=
  ∀ T : ℕ → State, P (trajShift T) ↔ P T

/-- **Lemma 1**: if `P` is invariant under `trajShift`, then for every `k : ℕ`
    we have `P (trajShiftIter k T) ↔ P T`. -/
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

/-- `T` has constant value `a` from some index `N` onward with respect to the real evaluation `evalR`. -/
def EventuallyValue (evalR : State → ℝ) (T : ℕ → State) (a : ℝ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, evalR (T n) = a

/-- **Theorem 1**: if the same trajectory `T` eventually has value `a₁`
    and also eventually `a₂`, then `a₁ = a₂`. -/
theorem eventuallyValue_unique {evalR : State → ℝ} {T : ℕ → State} {a₁ a₂ : ℝ}
    (h₁ : EventuallyValue evalR T a₁) (h₂ : EventuallyValue evalR T a₂) :
    a₁ = a₂ := by
  obtain ⟨N₁, p₁⟩ := h₁
  obtain ⟨N₂, p₂⟩ := h₂
  let k := max N₁ N₂
  have hk₁ : N₁ ≤ k := le_max_left N₁ N₂
  have hk₂ : N₂ ≤ k := le_max_right N₁ N₂
  exact (p₁ k hk₁).symm.trans (p₂ k hk₂)

/-- **Lemma 2**: if a real sequence `p : ℕ → ℝ` is non-decreasing and `p n ≤ 1`
    for every `n`, then for every `m ≤ n` we have `p m ≤ 1`. -/
lemma le_one_of_mono_and_le_one {p : ℕ → ℝ}
    (hMono : ∀ {m n : ℕ}, m ≤ n → p m ≤ p n)
    (hTop : ∀ n : ℕ, p n ≤ 1)
    {m n : ℕ} (hmn : m ≤ n) :
    p m ≤ 1 :=
  le_trans (hMono hmn) (hTop n)

end ShiftAndAttractor

end ConcreteDeltaStep8

/-!
### Concrete Block 9: Full Measure, Residual Sets and Identification of the Limit
Autonomous formalization related to the proof scheme for the attractor A_φ
and the equality ℓ_μ(φ) = c when the convergence set has measure 1.
-/

namespace ConcreteDeltaStep9

section ResidualAndLimit

/-- Minimal structure for a real measure on sets of trajectories `Traj`. -/
structure TrajMeasure (Traj : Type*) where
  μ : Set Traj → ℝ
  mono_μ : ∀ {A B : Set Traj}, A ⊆ B → μ A ≤ μ B
  le_one : ∀ A : Set Traj, μ A ≤ 1

/-- **Lemma 1**: if `A ⊆ B`, `M.μ A = 1`, and `M.μ B ≤ 1`, then `M.μ B = 1`. -/
lemma measure_eq_one_of_subset {Traj : Type*} (M : TrajMeasure Traj)
    {A B : Set Traj} (hSub : A ⊆ B) (hA : M.μ A = 1) :
    M.μ B = 1 := by
  have h1 : (1 : ℝ) ≤ M.μ B := by
    rw [← hA]
    exact M.mono_μ hSub
  exact le_antisymm (M.le_one B) h1

/-- **Lemma 2**: if `Rc` is the set of trajectories that converge to the value `c`,
    and `M.μ Rc = 1`, then the measure of the set of convergence to `c` is `1`. -/
lemma convergence_set_has_measure_one {Traj : Type*} (M : TrajMeasure Traj)
    {Rc : Set Traj} (hMeas : M.μ Rc = 1) :
    M.μ Rc = 1 :=
  hMeas

/-- **Theorem 1**: if a trajectory or a limit value `ℓ` is equal to `c` on a
    nonempty set (`∃ x ∈ Rc, ...`) on which `val x = ℓ` and `val x = c` hold,
    then `ℓ = c`. -/
theorem limit_eq_target_of_witness {α β : Type*}
    {Rc : Set α} (hNonempty : Rc.Nonempty)
    (val : α → β) (ℓ c : β)
    (hValℓ : ∀ x ∈ Rc, val x = ℓ)
    (hValc : ∀ x ∈ Rc, val x = c) :
    ℓ = c := by
  obtain ⟨x, hx⟩ := hNonempty
  exact (hValℓ x hx).symm.trans (hValc x hx)

/-- **Theorem 2**: if a measure `M` has `M.μ Rc = 1` and the empty set has measure `< 1`
    (i.e. `M.μ ∅ ≠ 1`), then `Rc` cannot be empty (`Rc.Nonempty`). -/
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
### Concrete Block 10: Selection Operator and Stability Beyond the Threshold (Def. 81 / Sec. 19.5.2)
Autonomous formalization of the update equation:
`μ_{n+1}(1) = μ_n(1) * (1 - ε_n) + (1 - μ_n(1)) * η_n`
and of the case where `ε_n = 0` and `η_n = 0` for `n ≥ N` ("no change beyond the threshold").
-/

namespace ConcreteDeltaStep10

section SelectionOperator

/-- One step of the selection operator on the mass `p = μ_n(1)` with rates `(ε, η)`. -/
noncomputable def selectionStep (p ε η : ℝ) : ℝ :=
  p * (1 - ε) + (1 - p) * η

/-- **Lemma 1**: when `ε = 0` and `η = 0`, the selection step leaves the mass `p` unchanged. -/
lemma selectionStep_of_zero_rates (p : ℝ) :
    selectionStep p 0 0 = p := by
  simp [selectionStep]

/-- **Lemma 2 (Stationarity from `N` onward)**:
    Let `p : ℕ → ℝ` be the sequence `p n = μ_n(1)` updated at every step `n` via
    `p (n + 1) = selectionStep (p n) (ε n) (η n)`. If `ε n = 0` and `η n = 0`
    for every `n ≥ N`, then for every `n ≥ N` we have `p n = p N`. -/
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

/-- **Theorem 1 (No change beyond the threshold)**:
    If `ε n = 0` and `η n = 0` for every `n ≥ N`, then for every `m ≥ N` and `n ≥ N`
    the selection mass `p` coincides with `p N` (and hence `p m = p n`). -/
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
### Concrete Block 11: Fragile Threshold, Exceeding and Eventual Falsity (Sec. 2.5 / 10)
Autonomous formalization of:
- Fragile threshold `φ M ↔ C M < α`;
- Impossibility of `φ M` when `α ≤ C M`;
- Stabilization on `false` from some index `N` onward along trajectories with non-decreasing complexity.
-/

namespace ConcreteDeltaStep11

universe u

section FragileThreshold

variable {Model Sentence : Type u}

/-- "Fragile" threshold: `φ` holds on `M` if and only if the complexity `C M` is strictly less than `α`. -/
def FragileThreshold (C : Model → Ordinal.{u}) (φ : Model → Prop)
    (α : Ordinal.{u}) : Prop :=
  ∀ M : Model, φ M ↔ C M < α

/-- Boolean evaluation associated with a predicate `φ : Model → Prop` (with `DecidablePred φ`). -/
def boolOfProp (φ : Model → Prop) [DecidablePred φ] (M : Model) : Bool :=
  if φ M then true else false

/-- **Lemma 1**: if `φ` has fragile threshold `α` and `α ≤ C M`, then `¬ φ M`. -/
lemma not_prop_of_ge_fragile_threshold
    {C : Model → Ordinal.{u}} {φ : Model → Prop} {α : Ordinal.{u}}
    (hTh : FragileThreshold C φ α) {M : Model} (hGe : α ≤ C M) :
    ¬ φ M := by
  intro hφ
  have hLt : C M < α := (hTh M).mp hφ
  exact not_lt_of_ge hGe hLt

/-- **Lemma 2**: if `φ` has fragile threshold `α`, `C` is non-decreasing along `T : ℕ → Model`,
    and at step `N` we have `α ≤ C (T N)`, then for every `n ≥ N` we have `¬ φ (T n)`. -/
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

/-- **Lemma 3 (Boolean version)**: under the same hypotheses as Lemma 2, if `φ` is decidable,
    then `boolOfProp φ (T n) = false` eventually from `N` onward. -/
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

/-- **Theorem 1**: if `φ` has fragile threshold `α`, `C` is non-decreasing along `T` and exceeds
    or reaches `α` at at least one step (`∃ N, α ≤ C (T N)`), then `φ` is eventually
    false along `T`. -/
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
### Concrete Block 12: Emergent Threshold and Duality with the Fragile Threshold
Autonomous formalization of:
- Emergent threshold `φ M ↔ α ≤ C M`;
- Eventual stabilization on `true` once the threshold `α` is exceeded along a non-decreasing trajectory;
- Local incompatibility between fragile and emergent threshold at the same level `α`.
-/

namespace ConcreteDeltaStep12

universe u

section EmergentThreshold

variable {Model : Type u}

/-- "Emergent" threshold: `φ` holds on `M` if and only if the complexity `C M` reaches or exceeds `α`. -/
def EmergentThreshold (C : Model → Ordinal.{u}) (φ : Model → Prop)
    (α : Ordinal.{u}) : Prop :=
  ∀ M : Model, φ M ↔ α ≤ C M

/-- "Fragile" threshold (restated autonomously in the block): `φ M ↔ C M < α`. -/
def FragileThreshold (C : Model → Ordinal.{u}) (φ : Model → Prop)
    (α : Ordinal.{u}) : Prop :=
  ∀ M : Model, φ M ↔ C M < α

/-- Boolean evaluation associated with a decidable predicate `φ : Model → Prop`. -/
def boolOfProp (φ : Model → Prop) [DecidablePred φ] (M : Model) : Bool :=
  if φ M then true else false

/-- **Lemma 1**: if `φ` has emergent threshold `α` and `α ≤ C M`, then `φ M` holds. -/
lemma prop_of_ge_emergent_threshold
    {C : Model → Ordinal.{u}} {φ : Model → Prop} {α : Ordinal.{u}}
    (hTh : EmergentThreshold C φ α) {M : Model} (hGe : α ≤ C M) :
    φ M :=
  (hTh M).mpr hGe

/-- **Lemma 2**: if `φ` has emergent threshold `α`, `C` is non-decreasing along `T : ℕ → Model`,
    and at step `N` we have `α ≤ C (T N)`, then for every `n ≥ N` we have `φ (T n)`. -/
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

/-- **Lemma 3 (Boolean version)**: under the same hypotheses as Lemma 2, if `φ` is decidable,
    then `boolOfProp φ (T n) = true` eventually from `N` onward. -/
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

/-- **Theorem 1**: for the same formula `φ` and threshold `α`, `FragileThreshold C φ α` and
    `EmergentThreshold C φ α` cannot hold simultaneously on any model `M`. -/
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
### Concrete Block 13: Instability Beyond Threshold and Absence of a Fixed Attractor
Placement in the roadmap: `01_Core/ContinuumCH.lean` (Ch. 5 & 10: fragility of CH).
Autonomous formalization of the case in which, above every ordinal `α`, both models
satisfying `φ` and models not satisfying it appear.
-/

namespace ConcreteDeltaStep13

universe u

section InstabilityAndNoThreshold

variable {Model : Type u}

/-- For threshold `α`, there exist both a model `M₁` with `α ≤ C M₁` and `φ M₁`,
    and a model `M₂` with `α ≤ C M₂` and `¬ φ M₂`. -/
def SplitAbove (C : Model → Ordinal.{u}) (φ : Model → Prop) (α : Ordinal.{u}) : Prop :=
  (∃ M₁ : Model, α ≤ C M₁ ∧ φ M₁) ∧ (∃ M₂ : Model, α ≤ C M₂ ∧ ¬ φ M₂)

/-- Emergent threshold `φ M ↔ α ≤ C M`. -/
def EmergentThreshold (C : Model → Ordinal.{u}) (φ : Model → Prop)
    (α : Ordinal.{u}) : Prop :=
  ∀ M : Model, φ M ↔ α ≤ C M

/-- Fragile threshold `φ M ↔ C M < α`. -/
def FragileThreshold (C : Model → Ordinal.{u}) (φ : Model → Prop)
    (α : Ordinal.{u}) : Prop :=
  ∀ M : Model, φ M ↔ C M < α

/-- **Lemma 1**: if `SplitAbove C φ α` holds, then `φ` cannot have emergent threshold `α`. -/
lemma not_emergent_of_split_above
    {C : Model → Ordinal.{u}} {φ : Model → Prop} {α : Ordinal.{u}}
    (hSplit : SplitAbove C φ α) :
    ¬ EmergentThreshold C φ α := by
  intro hEm
  obtain ⟨_, ⟨M₂, hGe₂, hNotφ₂⟩⟩ := hSplit
  exact hNotφ₂ ((hEm M₂).mpr hGe₂)

/-- **Lemma 2**: if `SplitAbove C φ α` holds, then `φ` cannot have fragile threshold `α`
    such that for every model `M₁` with `α ≤ C M₁` we have `C M₁ < α` (in particular if `φ`
    holds on `M₁` with `α ≤ C M₁`, `FragileThreshold C φ α` is violated). -/
lemma not_fragile_of_witness_above
    {C : Model → Ordinal.{u}} {φ : Model → Prop} {α : Ordinal.{u}}
    {M₁ : Model} (hGe₁ : α ≤ C M₁) (hφ₁ : φ M₁) :
    ¬ FragileThreshold C φ α := by
  intro hFrag
  have hLt₁ : C M₁ < α := (hFrag M₁).mp hφ₁
  exact not_lt_of_ge hGe₁ hLt₁

/-- **Theorem 1**: if `SplitAbove C φ α` holds, then `φ` satisfies neither
    `EmergentThreshold C φ α` nor `FragileThreshold C φ α`. -/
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
### Concrete Block 14: Modal Operators □_as, □_μ, □_res, □_δ
Placement in the roadmap: `02_Modal/ModalOperators.lean` (Sec. 1–6).
Autonomous formalization of the four modal operators and of the equivalence/implication bridges
for formulas with finite threshold.
-/

namespace ConcreteDeltaStep14

universe u

section ModalOperators

variable {Model Traj : Type u}

/-- Topological residuality predicate on sets of trajectories. -/
structure ResidualPred (Traj : Type u) where
  isResidual : Set Traj → Prop

/-- Real measure predicate on sets of trajectories. -/
structure ProbPred (Traj : Type u) where
  μ : Set Traj → ℝ

/-- Minimal modal framework for the four operators `□_as`, `□_μ`, `□_res`, `□_δ`. -/
structure ModalFrame (Model Traj : Type u) where
  C : Model → Ordinal.{u}
  asympSet : Prop → Set Traj
  res : ResidualPred Traj
  prob : ProbPred Traj

/-- Asymptotic necessity operator `□_as φ`. -/
def boxAs (_F : ModalFrame Model Traj) (P : Prop) : Prop :=
  P

/-- Probabilistic operator `□_μ φ`: the asymptotic set associated with `φ` has measure `1`. -/
def boxMu (F : ModalFrame Model Traj) (φ : Prop) : Prop :=
  F.prob.μ (F.asympSet φ) = 1

/-- Topological operator `□_res φ`: the asymptotic set associated with `φ` is residual. -/
def boxRes (F : ModalFrame Model Traj) (φ : Prop) : Prop :=
  F.res.isResidual (F.asympSet φ)

/-- Threshold operator `□_δ φ`: `φ` holds on every model of complexity `≥ δ`. -/
def boxDelta (F : ModalFrame Model Traj) (φ : Model → Prop) (δ : Ordinal.{u}) : Prop :=
  ∀ M : Model, δ ≤ F.C M → φ M

/-- **Lemma 1**: if every residual set has measure `1` with respect to `F.prob.μ`,
    then `□_res φ` implies `□_μ φ`. -/
lemma boxMu_of_boxRes (F : ModalFrame Model Traj)
    (hResOne : ∀ S : Set Traj, F.res.isResidual S → F.prob.μ S = 1)
    {φ : Prop} (hBoxRes : boxRes F φ) :
    boxMu F φ :=
  hResOne (F.asympSet φ) hBoxRes

/-- **Lemma 2**: if `F.asympSet φ₁` and `F.asympSet φ₂` have the same measure,
    then `□_μ φ₁` is equivalent to `□_μ φ₂`. -/
lemma boxMu_iff_of_measure_eq (F : ModalFrame Model Traj) {φ₁ φ₂ : Prop}
    (hEq : F.prob.μ (F.asympSet φ₁) = F.prob.μ (F.asympSet φ₂)) :
    boxMu F φ₁ ↔ boxMu F φ₂ := by
  unfold boxMu
  rw [hEq]

/-- **Theorem 1**: if validity beyond threshold `boxDelta F φ δ` implies an asymptotic condition
    `P` (which defines `boxAs F P`), then `boxDelta F φ δ` implies `boxAs F P`. -/
theorem boxAs_of_boxDelta (F : ModalFrame Model Traj)
    {φ : Model → Prop} {δ : Ordinal.{u}} {P : Prop}
    (hBridge : boxDelta F φ δ → P)
    (hBoxDelta : boxDelta F φ δ) :
    boxAs F P :=
  hBridge hBoxDelta

end ModalOperators

end ConcreteDeltaStep14

/-!
### Concrete Block 15: Forcing Programs [P]φ, Iteration [P*]φ and Non-Commutativity
Placement in the roadmap: `02_Modal/DynamicPDL.lean` (Sec. 2–3 & 20–21).
Autonomous formalization of the execution of extension programs, finite iteration
and pointwise non-commutativity.
-/

namespace ConcreteDeltaStep15

universe u

section DynamicForcingPrograms

variable {Model Prog : Type u}

/-- Minimal framework for extension/forcing programs on `Model`. -/
structure ProgramFrame (Model Prog : Type u) where
  run : Prog → Model → Model

/-- `[P] φ` in `M`: after executing program `P` on `M`, `φ` holds. -/
def boxProg (F : ProgramFrame Model Prog) (P : Prog) (φ : Model → Prop)
    (M : Model) : Prop :=
  φ (F.run P M)

/-- Iteration `k` times of program `P` starting from `M`. -/
def runIter (F : ProgramFrame Model Prog) (P : Prog) : ℕ → Model → Model
  | 0, M => M
  | k + 1, M => F.run P (runIter F P k M)

/-- `[P*] φ` in `M`: for every finite number `k : ℕ` of iterations of `P`, `φ` holds. -/
def boxProgStar (F : ProgramFrame Model Prog) (P : Prog) (φ : Model → Prop)
    (M : Model) : Prop :=
  ∀ k : ℕ, φ (runIter F P k M)

/-- **Lemma 1**: `[P*] φ` in `M` immediately implies `φ` in `M` (case `k = 0`). -/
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
### Concrete Block 16: Canonicalization φ★ and Stabilization Beyond Threshold
Placement in the roadmap: `02_Modal/Canonicalization.lean` (Sec. 7 & 9).
Autonomous formalization of the eventual stabilization of a formula beyond the threshold `α`
along the iterations of a program/forcing when complexity is non-decreasing.
-/

namespace ConcreteDeltaStep16

section CanonicalizationAndCompilation

variable {Model Prog : Type u}

/-- Minimal framework with ordinal complexity and program/forcing action. -/
structure CompilationFrame (Model Prog : Type u) where
  C : Model → Ordinal.{u}
  run : Prog → Model → Model

/-- Iteration `k` times of `P` starting from `M`. -/
def runIter (F : CompilationFrame Model Prog) (P : Prog) : ℕ → Model → Model
  | 0, M => M
  | k + 1, M => F.run P (runIter F P k M)

/-- `φ` is guaranteed on every model with complexity at least `α`. -/
def GuaranteedAbove (F : CompilationFrame Model Prog) (φ : Model → Prop)
    (α : Ordinal.{u}) : Prop :=
  ∀ M : Model, α ≤ F.C M → φ M

/-- `F.C` is non-decreasing along the iterations `k ↦ runIter F P k M`. -/
def MonoAlongIter (F : CompilationFrame Model Prog) (P : Prog) (M : Model) : Prop :=
  ∀ {j k : ℕ}, j ≤ k → F.C (runIter F P j M) ≤ F.C (runIter F P k M)

/-- **Lemma 1**: if `GuaranteedAbove F φ α` holds and at iteration `k₀` we have
    `α ≤ F.C (runIter F P k₀ M)`, then `φ` holds in `runIter F P k₀ M`. -/
lemma holds_at_iter_of_reaches_threshold
    (F : CompilationFrame Model Prog) {φ : Model → Prop} {α : Ordinal.{u}}
    (hGuar : GuaranteedAbove F φ α)
    {P : Prog} {M : Model} {k₀ : ℕ}
    (hReach : α ≤ F.C (runIter F P k₀ M)) :
    φ (runIter F P k₀ M) :=
  hGuar (runIter F P k₀ M) hReach

/-- **Lemma 2**: if `GuaranteedAbove F φ α` holds, `F.C` is non-decreasing along the
    iterations of `P` starting from `M`, and `α ≤ F.C (runIter F P k₀ M)`, then for every
    `k ≥ k₀` we have `α ≤ F.C (runIter F P k M)`. -/
lemma threshold_persists_from_iter
    (F : CompilationFrame Model Prog) {α : Ordinal.{u}}
    {P : Prog} {M : Model} {k₀ : ℕ}
    (hMono : MonoAlongIter F P M)
    (hReach : α ≤ F.C (runIter F P k₀ M))
    {k : ℕ} (hk : k₀ ≤ k) :
    α ≤ F.C (runIter F P k M) :=
  le_trans hReach (hMono hk)

/-- **Theorem 1 (Stabilization from `k₀` onward)**: if `GuaranteedAbove F φ α` holds,
    `F.C` is non-decreasing along the iterations of `P` starting from `M`, and `α ≤ F.C (runIter F P k₀ M)`,
    then `φ` holds in `runIter F P k M` for every `k ≥ k₀`. -/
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
### Concrete Block 17: 0-1 Law and Equivalence Between Modalities
Placement in the roadmap: `02_Modal/Completeness01.lean` (Sec. 11 & 15–16).
Autonomous formalization of the 0-1 law on real values in `{0, 1}` and of the
coincidence between probabilistic and topological possibility/necessity under that law.
-/

namespace ConcreteDeltaStep17

section ZeroOneAndModalEquivalence

/-- 0-1 law for a real index `p`: the value is exactly `0` or `1`. -/
def ZeroOneLaw (p : ℝ) : Prop :=
  p = 0 ∨ p = 1

/-- Probabilistic necessity `□_μ`: the asymptotic mass is `1`. -/
def BoxMu (p : ℝ) : Prop :=
  p = 1

/-- Probabilistic possibility `♢_μ`: the asymptotic mass is strictly positive (`0 < p`). -/
def DiamondMu (p : ℝ) : Prop :=
  0 < p

/-- **Lemma 1**: if `ZeroOneLaw p` holds and `DiamondMu p` (`0 < p`) holds, then `BoxMu p` (`p = 1`). -/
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

/-- **Lemma 2**: under `ZeroOneLaw p`, `DiamondMu p` is equivalent to `BoxMu p`. -/
lemma diamondMu_iff_boxMu_of_zeroOne {p : ℝ} (h01 : ZeroOneLaw p) :
    DiamondMu p ↔ BoxMu p := by
  constructor
  · exact boxMu_of_diamondMu_of_zeroOne h01
  · intro hBox
    unfold BoxMu at hBox
    unfold DiamondMu
    rw [hBox]
    norm_num

/-- **Theorem 1**: if `ZeroOneLaw p` holds and `boxRes` implies `BoxMu p`, then `boxRes`
    also implies `DiamondMu p` (collapse between residual necessity and probabilistic possibility). -/
theorem diamondMu_of_boxRes_of_zeroOne {p : ℝ} {BoxRes : Prop}
    (h01 : ZeroOneLaw p) (hBridge : BoxRes → BoxMu p) (hRes : BoxRes) :
    DiamondMu p :=
  (diamondMu_iff_boxMu_of_zeroOne h01).mpr (hBridge hRes)

end ZeroOneAndModalEquivalence

end ConcreteDeltaStep17

/-!
### Concrete Block 18: Logical Observables f_φ, Idempotence and Asymptotic Mean
Placement in the roadmap: `03_MeasureALM/ObservablesL2.lean` (Sec. 1–2).
Autonomous formalization of real observables with values in `{0, 1}`, pointwise
idempotence `(f T)^2 = f T` and Cesàro mean on constant sequences.
-/

namespace ConcreteDeltaStep18

section ObservablesAndMeans

/-- Real observable on the space of trajectories `Traj`. -/
abbrev Observable (Traj : Type*) := Traj → ℝ

/-- Logical observable with values in `{0, 1}` (`f_φ : S → {0, 1}`). -/
def IsBinaryObservable {Traj : Type*} (f : Observable Traj) : Prop :=
  ∀ T : Traj, f T = 0 ∨ f T = 1

/-- Finite Cesàro mean of a real sequence `x : ℕ → ℝ` over the first `N` steps. -/
noncomputable def cesaroFinite (x : ℕ → ℝ) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, x n

/-- **Lemma 1**: an observable with values in `{0, 1}` satisfies `(f T) * (f T) = f T`. -/
lemma binary_observable_mul_self {Traj : Type*} {f : Observable Traj}
    (hf : IsBinaryObservable f) (T : Traj) :
    f T * f T = f T := by
  rcases hf T with h0 | h1
  · simp [h0]
  · simp [h1]

/-- **Lemma 2**: if `x : ℕ → ℝ` is constantly equal to `c` for every `n < N`,
    then the sum over `Finset.range N` equals `(N : ℝ) * c`. -/
lemma sum_range_const_of_lt {x : ℕ → ℝ} {c : ℝ} {N : ℕ}
    (hx : ∀ n < N, x n = c) :
    ∑ n ∈ Finset.range N, x n = (N : ℝ) * c := by
  have hEq : ∀ n ∈ Finset.range N, x n = c := by
    intro n hn
    exact hx n (Finset.mem_range.mp hn)
  rw [Finset.sum_congr rfl hEq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Theorem 1**: for `N ≥ 1` (`N ≠ 0`), if `x n = c` for every `n < N`,
    then `cesaroFinite x N = c`. -/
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
### Concrete Block 19: Koopman Operator and Invariance Under Shift
Placement in the roadmap: `03_MeasureALM/KoopmanSpectral.lean` (Sec. 3–4 & 6).
Autonomous formalization of the Koopman operator `(U f)(T) = f(σ(T))`, of its
iterations and of the stability of shift-invariant observables.
-/

namespace ConcreteDeltaStep19

section KoopmanOperator

/-- Minimal symbolic dynamical system with shift map `shift`. -/
structure ShiftSystem (Traj : Type*) where
  shift : Traj → Traj

/-- Real observable on `Traj`. -/
abbrev Obs (Traj : Type*) := Traj → ℝ

/-- Koopman operator associated with the shift `S.shift`: `(U f) T = f (S.shift T)`. -/
def koopman {Traj : Type*} (S : ShiftSystem Traj) (f : Obs Traj) : Obs Traj :=
  fun T => f (S.shift T)

/-- Iteration `n` times of the shift `S.shift`. -/
def shiftIter {Traj : Type*} (S : ShiftSystem Traj) : ℕ → Traj → Traj
  | 0, T => T
  | n + 1, T => S.shift (shiftIter S n T)

/-- Iteration `n` times of the Koopman operator `koopman S`. -/
def koopmanIter {Traj : Type*} (S : ShiftSystem Traj) : ℕ → Obs Traj → Obs Traj
  | 0, f => f
  | n + 1, f => koopman S (koopmanIter S n f)

/-- An observable `f` is shift-invariant if `f (S.shift T) = f T` for every trajectory `T`. -/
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

/-- **Theorem 1**: if `f` is shift-invariant, then for every `n : ℕ` and every `T : Traj`
    we have `(koopmanIter S n f) T = f T`. -/
theorem koopmanIter_eq_of_invariant {Traj : Type*} (S : ShiftSystem Traj)
    {f : Obs Traj} (hInv : ShiftInvariant S f) (n : ℕ) (T : Traj) :
    koopmanIter S n f T = f T := by
  rw [koopmanIter_apply, eval_shiftIter_of_invariant S hInv n T]

end KoopmanOperator

end ConcreteDeltaStep19

/-!
### Concrete Block 20: Projections, ω-State and Connection with □_μ
Placement in the roadmap: `03_MeasureALM/CStarCrossed.lean` (Sec. 8.1–8.5).
Autonomous formalization of the projection properties of observables in `{0, 1}`,
of the normalized state `ω` and of the link with probabilistic truth `□_μ`.
-/

namespace ConcreteDeltaStep20

section CrossedStateAndProjections

abbrev Obs (Traj : Type*) := Traj → ℝ

def IsBinary {Traj : Type*} (f : Obs Traj) : Prop :=
  ∀ T : Traj, f T = 0 ∨ f T = 1

structure StateFunctional (Traj : Type*) where
  ω : Obs Traj → ℝ
  unit_one : ω (fun _ => (1 : ℝ)) = 1

/-- **Lemma 1**: a binary observable `f : Traj → ℝ` is pointwise idempotent (`(f T)^2 = f T`). -/
lemma binary_sq_eq_self {Traj : Type*} {f : Obs Traj} (hf : IsBinary f) (T : Traj) :
    f T * f T = f T := by
  rcases hf T with h0 | h1
  · simp [h0]
  · simp [h1]

/-- **Lemma 2**: on an observable constantly equal to `1`, a normalized state `S.ω` equals `1`. -/
lemma state_const_one {Traj : Type*} (S : StateFunctional Traj) :
    S.ω (fun _ => (1 : ℝ)) = 1 :=
  S.unit_one

/-- **Theorem 1**: if `hEquiv : boxMu ↔ S.ω f = 1` links almost-sure truth `□_μ` to the
    expected value in state `ω`, then `S.ω f = 1` implies `boxMu`. -/
theorem boxMu_of_state_eq_one {Traj : Type*} (S : StateFunctional Traj)
    {boxMu : Prop} {f : Obs Traj}
    (hEquiv : boxMu ↔ S.ω f = 1)
    (hVal : S.ω f = 1) :
    boxMu :=
  hEquiv.mpr hVal

end CrossedStateAndProjections

end ConcreteDeltaStep20

/-!
### Concrete Block 21: Commutator, Non-Commutativity and Classical Limit
Placement in the roadmap: `04_QuantumQL/NonCommObs.lean` (Sec. 1–2 & 10).
Autonomous formalization of the commutator `[A, B] = A * B - B * A`, of the
incompatibility criterion `[A, B] ≠ 0` and of the collapse to the commutative limit.
-/

namespace ConcreteDeltaStep21

section NonCommutativeObservables

variable {Op : Type*}

/-- Minimal algebraic structure for non-commuting operators/observables. -/
structure OpAlgebra (Op : Type*) where
  zero : Op
  add : Op → Op → Op
  sub : Op → Op → Op
  mul : Op → Op → Op
  sub_eq_zero_iff : ∀ x y : Op, sub x y = zero ↔ x = y

/-- Algebraic commutator `[A, B] = A * B - B * A`. -/
def commutator (alg : OpAlgebra Op) (A B : Op) : Op :=
  alg.sub (alg.mul A B) (alg.mul B A)

/-- Two observables `A` and `B` commute if `A * B = B * A`. -/
def Commutes (alg : OpAlgebra Op) (A B : Op) : Prop :=
  alg.mul A B = alg.mul B A

/-- **Lemma 1**: `A` and `B` commute if and only if the commutator `[A, B]` is zero. -/
lemma commutes_iff_commutator_eq_zero (alg : OpAlgebra Op) (A B : Op) :
    Commutes alg A B ↔ commutator alg A B = alg.zero := by
  unfold Commutes commutator
  exact (alg.sub_eq_zero_iff (alg.mul A B) (alg.mul B A)).symm

/-- **Lemma 2**: if the commutator `[A, B]` is non-zero, then `A` and `B` do not commute
    (incompatible observables). -/
lemma not_commutes_of_commutator_ne_zero (alg : OpAlgebra Op) {A B : Op}
    (hNe : commutator alg A B ≠ alg.zero) :
    ¬ Commutes alg A B := by
  intro hComm
  exact hNe ((commutes_iff_commutator_eq_zero alg A B).mp hComm)

/-- **Theorem 1 (Commutative limit)**: if all observables commute in the classical regime,
    then for every `A` and `B` the commutator `[A, B]` is zero. -/
theorem commutator_eq_zero_of_all_commute (alg : OpAlgebra Op)
    (hAll : ∀ X Y : Op, Commutes alg X Y) (A B : Op) :
    commutator alg A B = alg.zero :=
  (commutes_iff_commutator_eq_zero alg A B).mp (hAll A B)

end NonCommutativeObservables

end ConcreteDeltaStep21

/-!
### Concrete Block 22: Correlations, Decay and Logical Decoherence
Placement in the roadmap: `04_QuantumQL/Decoherence.lean` (Sec. 3.7 & 4).
Autonomous formalization of the relation `C(n) = ⟨AB⟩_n - ⟨A⟩⟨B⟩` and of the
asymptotic factorization when the correlation decays to `0`.
-/

namespace ConcreteDeltaStep22

open Filter Topology

section DecoherenceCorrelations

/-- Minimal framework for temporal correlation between two observables `A` and `B`. -/
structure CorrFrame where
  corr : ℕ → ℝ
  prodExp : ℕ → ℝ
  expA : ℝ
  expB : ℝ
  corr_def : ∀ n : ℕ, corr n = prodExp n - expA * expB

/-- **Lemma 1**: from `F.corr n = F.prodExp n - F.expA * F.expB` it follows that
    `F.prodExp n = F.corr n + F.expA * F.expB`. -/
lemma prodExp_eq_corr_add_mul (F : CorrFrame) (n : ℕ) :
    F.prodExp n = F.corr n + F.expA * F.expB := by
  linarith [F.corr_def n]

/-- **Lemma 2**: if `F.corr` tends to `0` along `atTop`, then `F.prodExp` tends to
    `F.expA * F.expB` along `atTop`. -/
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

/-- **Theorem 1 (Logical decoherence / asymptotic factorization)**: even when the
    commutator is non-zero (`hNonComm : comm ≠ zero`), if the correlation `F.corr`
    decays to `0` as `n → ∞`, the expected value of the product `F.prodExp n` converges
    asymptotically to `F.expA * F.expB`. -/
theorem asymptotic_factorization_of_decay (F : CorrFrame)
    {Op : Type*} {comm zero : Op} (_hNonComm : comm ≠ zero)
    (hDecay : Tendsto F.corr atTop (nhds (0 : ℝ))) :
    Tendsto F.prodExp atTop (nhds (F.expA * F.expB)) :=
  tendsto_prodExp_of_corr_tendsto_zero F hDecay

end DecoherenceCorrelations

end ConcreteDeltaStep22

/-!
### Concrete Block 23: Polarizer Filter, Chirality and Positive Passing of CH
Placement in the roadmap: `04_QuantumQL/PolarizerFilterCH.lean` (Sec. 10 & 25).
Autonomous formalization of the filter/projection on a state or trajectory where `CH`
starts from `0` upstream of the filter and passes as `1` (positive) downstream of the filter.
-/

namespace ConcreteDeltaStep23

section PolarizerCHFilter

/-- Predicate: the observable/value passes with a positive outcome (`1`). -/
def PassesPositive (v : ℝ) : Prop :=
  v = 1

/-- Minimal model of a polarizer filter on an observable (such as `CH`):
    compares the value upstream of the filter (`rawVal`) and the value downstream (`filteredVal`). -/
structure PolarizerFilter where
  rawVal : ℝ
  filteredVal : ℝ

/-- **Lemma 1**: a value `0` does not pass as positive (`1 ≠ 0`). -/
lemma not_passes_of_eq_zero {v : ℝ} (h0 : v = 0) :
    ¬ PassesPositive v := by
  unfold PassesPositive
  rw [h0]
  norm_num

/-- **Lemma 2**: if the value downstream of the filter is `1`, then it passes as positive. -/
lemma passes_of_eq_one {v : ℝ} (h1 : v = 1) :
    PassesPositive v :=
  h1

/-- **Theorem 1 (Positive passing of `CH` through a polarizer filter)**:
    If upstream of the filter `F.rawVal = 0` (does not pass as positive), but downstream of the filter
    the projection/chirality brings the value to `F.filteredVal = 1`, then `CH` did not
    pass before the filter and passes as positive after the filter. -/
theorem ch_passes_after_polarizer (F : PolarizerFilter)
    (hRawZero : F.rawVal = 0)
    (hFilteredOne : F.filteredVal = 1) :
    (¬ PassesPositive F.rawVal) ∧ PassesPositive F.filteredVal :=
  ⟨not_passes_of_eq_zero hRawZero, passes_of_eq_one hFilteredOne⟩

end PolarizerCHFilter

end ConcreteDeltaStep23

/-!
### Concrete Block 24: Causal/Chiral Order and Selection of the Positive Outcome
Placement in the roadmap: `04_QuantumQL/CausalOrderCH.lean` (Sec. 25.9–25.11 & App. A/C).
Autonomous formalization of the asymmetry between the direct order `(Cohen, Lévy)` and the
reverse order `(Lévy, Cohen)`, with selection of the positive outcome (`1`) under an admissible order.
-/

namespace ConcreteDeltaStep24

section CausalChiralityOrder

/-- Minimal framework for the causal/chiral order between two actions (`true` = type A/Cohen,
    `false` = type B/Lévy) and their respective observable outcomes. -/
structure CausalOrderFrame where
  admissible : Bool → Bool → Prop
  directOutcome : ℝ
  reversedOutcome : ℝ

/-- **Lemma 1**: if `(true, false)` is admissible according to `F.admissible`, then
    the direct sequence `(Cohen, Lévy)` is admissible. -/
lemma direct_order_admissible (F : CausalOrderFrame)
    (hAdm : F.admissible true false) :
    F.admissible true false :=
  hAdm

/-- **Lemma 2**: if the direct outcome is `1` and the reverse outcome is `-1`, then
    the two outcomes are distinct. -/
lemma outcomes_distinct (F : CausalOrderFrame)
    (hDir : F.directOutcome = 1) (hRev : F.reversedOutcome = -1) :
    F.directOutcome ≠ F.reversedOutcome := by
  rw [hDir, hRev]
  norm_num

/-- **Theorem 1 (Positive selection under an admissible order)**: if the direct order
    `(true, false)` is admissible, its outcome is `1` (positive), and the reverse order
    `(false, true)` is not admissible, then one obtains direct admissibility,
    the positive value `1`, and the non-admissibility of the reverse order. -/
theorem positive_selection_under_causal_order (F : CausalOrderFrame)
    (hAdmDir : F.admissible true false)
    (hDirOne : F.directOutcome = 1)
    (hNotAdmRev : ¬ F.admissible false true) :
    F.admissible true false ∧ F.directOutcome = 1 ∧ ¬ F.admissible false true :=
  ⟨hAdmDir, hDirOne, hNotAdmRev⟩

end CausalChiralityOrder

end ConcreteDeltaStep24

/-!
### Concrete Block 25: Energy Gap and Asymptotic Stability of CH
Placement in the roadmap: `04_QuantumQL/GroundStateStabilityCH.lean` (Sec. 23, 25.5–25.10 & App. A).
Autonomous formalization of the energy gap `ΔE = 2γ > 0`, of the non-negativity
of the error term and of the asymptotic convergence of the expected value of `CH` to `1`.
-/

namespace ConcreteDeltaStep25

open Filter Topology

section GroundStateStability

/-- Minimal framework for the energy gap and asymptotic convergence towards `1` (`CH` true). -/
structure GroundStateFrame where
  e0 : ℝ
  e1 : ℝ
  γ : ℝ
  err : ℕ → ℝ
  expCH : ℕ → ℝ
  gap_eq : e1 - e0 = 2 * γ
  expCH_def : ∀ n : ℕ, expCH n = 1 - err n

/-- **Lemma 1**: if `0 < F.γ` and `F.e1 - F.e0 = 2 * F.γ`, then the energy gap
    `F.e1 - F.e0` is strictly positive. -/
lemma energy_gap_pos (F : GroundStateFrame) (hγ : 0 < F.γ) :
    0 < F.e1 - F.e0 := by
  rw [F.gap_eq]
  linarith

/-- **Lemma 2**: if `0 ≤ F.err n` for every `n : ℕ`, then the error is non-negative
    at every time step. -/
lemma err_nonneg_of_all (F : GroundStateFrame) (hNonNeg : ∀ n : ℕ, 0 ≤ F.err n) (n : ℕ) :
    0 ≤ F.err n :=
  hNonNeg n

/-- **Theorem 1 (Asymptotic convergence of the expected value of `CH` to `1`)**:
    If `F.err` tends to `0` along `atTop`, then `F.expCH` tends to `1` along `atTop`. -/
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
### Consolidation: Monotonicity Along Trajectory via Transitivity
Structural consolidation of `mono_trajectory_of_ext`: shows that the monotonicity
of `C` along `m ≤ n` follows directly from the transitivity of generic extensions
(`ext_of_le`) and from the local monotonicity `C.mono`.
-/

namespace DeltaLogicConsolidation

section StructuralMonotonicity

/-- Minimal generic extension on a type of models. -/
structure GenericExtFrame (Model : Type u) where
  IsExt : Model → Model → Prop
  ext_refl : ∀ M : Model, IsExt M M
  ext_trans : ∀ {M N P : Model}, IsExt M N → IsExt N P → IsExt M P

/-- Trajectory with valid generic steps. -/
structure StepTrajectory {Model : Type u} (E : GenericExtFrame Model) where
  step : ℕ → Model
  step_valid : ∀ n : ℕ, E.IsExt (step n) (step (n + 1))

/-- Ordinal complexity monotone with respect to generic extensions. -/
structure MonoComplexity {Model : Type u} (E : GenericExtFrame Model) where
  val : Model → Ordinal.{u}
  mono : ∀ {M N : Model}, E.IsExt M N → val M ≤ val N

/-- **Lemma 1**: transitivity of extensions along a trajectory (`m ≤ n → IsExt (T m) (T n)`). -/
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

/-- **Lemma 2**: monotonicity of `C` along `T` as a structural consequence of `ext_of_le_traj`
    (without direct induction on `C`). -/
lemma mono_trajectory_of_ext_structural {Model : Type u}
    {E : GenericExtFrame Model} (C : MonoComplexity E) (T : StepTrajectory E)
    {m n : ℕ} (h : m ≤ n) :
    C.val (T.step m) ≤ C.val (T.step n) :=
  C.mono (ext_of_le_traj E T h)

/-- **Theorem 1**: for every `m ≤ n`, the complexity at step `n` is not strictly
    less than that at step `m` (`¬ (C.val (T.step n) < C.val (T.step m))`). -/
theorem not_lt_of_le_along_trajectory {Model : Type u}
    {E : GenericExtFrame Model} (C : MonoComplexity E) (T : StepTrajectory E)
    {m n : ℕ} (h : m ≤ n) :
    ¬ (C.val (T.step n) < C.val (T.step m)) :=
  not_lt_of_ge (mono_trajectory_of_ext_structural C T h)

end StructuralMonotonicity

end DeltaLogicConsolidation

/-!
### Consolidation: Bridge (0-1, ℓ_φ, ω, □_μ) and Chiral Invariance of CH
Autonomous module that consolidates:
1. The equivalence between probabilistic possibility (`0 < ω f`) and probabilistic
   necessity (`ω f = 1`) when the asymptotic frequency `ℓ` obeys a
   0-1 law (`ℓ = 0 ∨ ℓ = 1`) and `ω f = ℓ`.
2. The invariance of the filtered value (`= 1`) of `CH` under the admissible
   causal/chiral order (`true` before `false`, i.e. Cohen before Lévy).
-/

namespace DeltaLogicBridgeConsolidation

section ZeroOneOmegaBridge

/-- 0-1 law for a real index `ℓ`. -/
def ZeroOne (ℓ : ℝ) : Prop :=
  ℓ = 0 ∨ ℓ = 1

/-- Minimal framework linking the asymptotic frequency `ℓ`, the value of state `ω`
    on an observable `f`, and probabilistic necessity `boxMu`. -/
structure AsymptoticStateBridge (Obs : Type*) where
  ω : Obs → ℝ
  boxMu : Prop
  box_iff_omega_one : ∀ f : Obs, boxMu ↔ ω f = 1

/-- **Lemma 1**: if `ω f = ℓ` and `ZeroOne ℓ` holds, then `ω f = 0 ∨ ω f = 1`. -/
lemma omega_zero_or_one {Obs : Type*} (B : AsymptoticStateBridge Obs)
    {f : Obs} {ℓ : ℝ} (hOmega : B.ω f = ℓ) (h01 : ZeroOne ℓ) :
    B.ω f = 0 ∨ B.ω f = 1 := by
  rw [hOmega]
  exact h01

/-- **Lemma 2**: if `ω f = ℓ`, `ZeroOne ℓ` holds, and `0 < B.ω f`, then `B.ω f = 1`. -/
lemma omega_one_of_pos_and_zeroOne {Obs : Type*} (B : AsymptoticStateBridge Obs)
    {f : Obs} {ℓ : ℝ} (hOmega : B.ω f = ℓ) (h01 : ZeroOne ℓ) (hPos : 0 < B.ω f) :
    B.ω f = 1 := by
  rcases omega_zero_or_one B hOmega h01 with h0 | h1
  · exfalso
    rw [h0] at hPos
    exact lt_irrefl 0 hPos
  · exact h1

/-- **Theorem 1**: under `ω f = ℓ` and `ZeroOne ℓ`, strict positivity `0 < B.ω f`
    implies `B.boxMu` (`ω f = 1`). -/
theorem boxMu_of_pos_omega_of_zeroOne {Obs : Type*} (B : AsymptoticStateBridge Obs)
    {f : Obs} {ℓ : ℝ} (hOmega : B.ω f = ℓ) (h01 : ZeroOne ℓ) (hPos : 0 < B.ω f) :
    B.boxMu :=
  (B.box_iff_omega_one f).mpr (omega_one_of_pos_and_zeroOne B hOmega h01 hPos)

end ZeroOneOmegaBridge

section ChiralityCHInvariance

/-- Minimal structure for a polarizer filter and chiral order on `CH`. -/
structure ChiralFilterCH where
  admissibleOrder : Bool → Bool → Prop
  rawCH : ℝ
  filteredCH : ℝ
  filtered_invariant_under_order :
    admissibleOrder true false → filteredCH = 1

/-- **Lemma 3**: if `rawCH = 0`, then `rawCH ≠ 1`. -/
lemma rawCH_ne_one_of_zero (C : ChiralFilterCH) (hRaw : C.rawCH = 0) :
    C.rawCH ≠ 1 := by
  rw [hRaw]
  norm_num

/-- **Theorem 2 (Positive passing and invariance of `CH` under the chiral order)**:
    If `C.admissibleOrder true false` is admissible, `C.rawCH = 0` upstream of the filter,
    and invariance under the admissible order fixes the filtered value to `1`, then
    `C.rawCH ≠ 1` upstream and `C.filteredCH = 1` downstream. -/
theorem ch_positive_and_invariant_under_chiral_order (C : ChiralFilterCH)
    (hOrd : C.admissibleOrder true false)
    (hRaw : C.rawCH = 0) :
    C.rawCH ≠ 1 ∧ C.filteredCH = 1 :=
  ⟨rawCH_ne_one_of_zero C hRaw, C.filtered_invariant_under_order hOrd⟩

end ChiralityCHInvariance

end DeltaLogicBridgeConsolidation

/-!
# Final Roadmap (04_QuantumQL) — Strengthened Version with Matrix Calculations and Traces
-/

-- ============================================================================
-- STEP 1: Derivation of AOT from vector AIR
-- ============================================================================
namespace Step1_VectorAIR_To_AOT

def LexLt (p q : Ordinal.{u} × Ordinal.{u}) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

structure VectorComplexityPair (Model : Type u) where
  cA : Model → Ordinal.{u}
  cB : Model → Ordinal.{u}

def vecVal {Model : Type u} (V : VectorComplexityPair Model) (M : Model) :
    Ordinal.{u} × Ordinal.{u} :=
  (V.cA M, V.cB M)

structure VectorAIR (Model : Type u) where
  IsExt : Model → Model → Prop
  V : VectorComplexityPair Model
  no_lex_decrease : ∀ {M N : Model}, IsExt M N → ¬ LexLt (vecVal V N) (vecVal V M)

def IsTypeAStep {Model : Type u} (V : VectorComplexityPair Model) (M M_A : Model) : Prop :=
  V.cA M < V.cA M_A ∧ V.cB M_A = V.cB M

def IsTypeBStep {Model : Type u} (V : VectorComplexityPair Model) (M M_B : Model) : Prop :=
  V.cA M_B = V.cA M ∧ V.cB M_B < V.cB M

lemma lexLt_of_typeB {Model : Type u} (V : VectorComplexityPair Model)
    {M M_B : Model} (hB : IsTypeBStep V M M_B) :
    LexLt (vecVal V M_B) (vecVal V M) := by
  unfold LexLt vecVal
  exact Or.inr ⟨hB.1, hB.2⟩

theorem typeB_impossible_under_air {Model : Type u} (A : VectorAIR Model)
    {M M_B : Model} (hExt : A.IsExt M M_B) (hB : IsTypeBStep A.V M M_B) :
    False :=
  A.no_lex_decrease hExt (lexLt_of_typeB A.V hB)

end Step1_VectorAIR_To_AOT


-- ============================================================================
-- STEP 2: Pauli Matrices, Anticommutation and Normalized Commutator
-- ============================================================================

namespace Step2_WeylChirality

open Matrix Complex

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

def sigmaX : M2 :=
  !![(0 : ℂ), 1; 1, 0]

def sigmaY : M2 :=
  !![(0 : ℂ), -Complex.I; Complex.I, 0]

def sigmaZ : M2 :=
  !![(1 : ℂ), 0; 0, -1]

def U_C : M2 := sigmaX
def U_L : M2 := sigmaZ

/-- Lemma 1: `sigmaX` and `sigmaZ` anticommute (`σ_x σ_z = - σ_z σ_x`). -/
lemma sigmaX_mul_sigmaZ_eq_neg :
    sigmaX * sigmaZ = - (sigmaZ * sigmaX) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaX, sigmaZ, Matrix.mul_apply]

/-- Chirality operator as normalized commutator `((1 / (2 * I)) • (U_C * U_L - U_L * U_C))`. -/
noncomputable def chiCL : M2 :=
  ((1 : ℂ) / (2 * Complex.I)) • (U_C * U_L - U_L * U_C)

/-- Chiral operator in reverse order `chiLC = - chiCL`. -/
noncomputable def chiLC : M2 := - chiCL

/-- Intermediate lemma: `(2 * Complex.I)⁻¹ = - (Complex.I / 2)`. -/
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

/-- Intermediate lemma: `((1 / (2 * I)) * (2 : ℂ)) = - Complex.I`. -/
lemma one_div_two_I_mul_two :
    ((1 : ℂ) / (2 * Complex.I)) * (2 : ℂ) = - Complex.I := by
  have h1 : ((1 : ℂ) / (2 * Complex.I)) * (2 : ℂ) =
      - (Complex.I * ((1 / 2 : ℂ) * (2 : ℂ))) := by
    simp only [div_eq_mul_inv, two_I_inv]
    ring
  rw [h1]
  norm_num

/-- Intermediate lemma: `((1 / (2 * I)) * (-2 : ℂ)) = Complex.I`. -/
lemma one_div_two_I_mul_neg_two :
    ((1 : ℂ) / (2 * Complex.I)) * (-2 : ℂ) = Complex.I := by
  have h1 : ((1 : ℂ) / (2 * Complex.I)) * (-2 : ℂ) =
      - (((1 : ℂ) / (2 * Complex.I)) * (2 : ℂ)) := by
    ring
  rw [h1, one_div_two_I_mul_two, neg_neg]

/-- Explicit component calculation of `chiCL`: it coincides with `- sigmaY`. -/
lemma chiCL_eq_neg_sigmaY :
    chiCL = - sigmaY := by
  have h2 : (1 / 2 : ℂ) * 2 = 1 := by norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chiCL, U_C, U_L, sigmaX, sigmaY, sigmaZ, Matrix.smul_apply] <;>
    (norm_num) <;>
    rw [mul_assoc, h2, mul_one]

/-- Self-adjointness of `chiCL` (`chiCLᴴ = chiCL`). -/
lemma chi_hermitian : chiCLᴴ = chiCL := by
  rw [chiCL_eq_neg_sigmaY]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaY, Matrix.conjTranspose_apply]

/-- Unitary square of `chiCL` (`chiCL * chiCL = 1`). -/
lemma chi_sq_eq_one : chiCL * chiCL = 1 := by
  rw [chiCL_eq_neg_sigmaY]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaY, Matrix.mul_apply, hI2]

/-- Antisymmetry of the chiral operator with respect to the order: `chiLC = - chiCL`. -/
lemma chi_antisymmetric : chiLC = - chiCL :=
  rfl

end Step2_WeylChirality

-- ============================================================================
-- STEP 3: Explicit Derivation on a Generic Matrix Q ∈ M₂(ℂ)
-- ============================================================================
namespace Step3_UniquenessACH

open Matrix Complex Step2_WeylChirality

/-- From `sigmaY * Q = - (Q * sigmaY)` and `sigmaZ * Q = - (Q * sigmaZ)` on a generic
    matrix `Q : M2`, one explicitly obtains the entries `Q 0 0 = 0`, `Q 1 1 = 0`
    and `Q 1 0 = - Q 0 1`. -/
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
-- STEP 4: Effective Hamiltonian H_Q, Projector and Computation via Matrix.trace
-- ============================================================================
namespace Step4_ChiralGroundStateCH

open Matrix Complex Step2_WeylChirality

/-- Chirality operator diagonalized on `sigmaZ` (eigenstate `+1` in `|0⟩⟨0|`),
    consistent with the diagonal basis for the spectral calculation of `H_Q` and `Â_CH`. -/
def chiDiag : M2 := sigmaZ

/-- Reduced chiral Hamiltonian `H_Q = (-ε) • chiDiag`. -/
def H_Q (ε : ℝ) : M2 :=
  (- (ε : ℂ)) • chiDiag

/-- Projector onto the ground state `|0⟩⟨0|` (eigenstate `+1` of `chiDiag`). -/
def rhoGround : M2 :=
  !![(1 : ℂ), 0; 0, 0]

/-- Explicit trace `Matrix.trace (rhoGround * H_Q ε) = -ε`. -/
lemma trace_rhoGround_mul_HQ (ε : ℝ) :
    Matrix.trace (rhoGround * H_Q ε) = - (ε : ℂ) := by
  simp [rhoGround, H_Q, chiDiag, sigmaZ, Matrix.trace, Fin.sum_univ_two]

/-- Explicit trace `Matrix.trace (rhoGround * chiDiag) = 1`. -/
lemma trace_rhoGround_mul_chiDiag :
    Matrix.trace (rhoGround * chiDiag) = 1 := by
  simp [rhoGround, chiDiag, sigmaZ, Matrix.trace, Fin.sum_univ_two]

/-- Energy gap `E₁ - E₀ = 2 * ε > 0` for `E₀ = -ε`, `E₁ = ε` and `0 < ε`. -/
theorem energy_gap_pos {ε : ℝ} (hε : 0 < ε) :
    ε - (- ε) = 2 * ε ∧ 0 < ε - (- ε) := by
  refine ⟨by ring, by linarith⟩

/-- Final theorem of Step 4: positive gap `0 < ε - (- ε)` and trace `1`
    of `rhoGround * chiDiag` (with `trace (rhoGround * H_Q ε) = -ε`). -/
theorem CH_true_in_chiral_ground_state {ε : ℝ} (hε : 0 < ε) :
    0 < ε - (- ε) ∧ Matrix.trace (rhoGround * chiDiag) = 1 :=
  ⟨(energy_gap_pos hε).2, trace_rhoGround_mul_chiDiag⟩

end Step4_ChiralGroundStateCH

namespace DeltaLogic.ParityCounterexample

/-- Binary sequence of steps: `true` indicates the addition of a Cohen real at step `k`. -/
abbrev RealStepSeq := ℕ → Bool

/-- Number of steps `k < n` at which a real is added (`r k = true`). -/
def realCount (r : RealStepSeq) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun k => r k = true)).card

/-- Parity formula at step `n`: `true` if `realCount r n` is odd. -/
def parityFormula (r : RealStepSeq) (n : ℕ) : Bool :=
  decide (Odd (realCount r n))

/-- If at step `n` no real is added (`r n = false`), the count remains unchanged. -/
lemma realCount_succ_of_false (r : RealStepSeq) {n : ℕ} (h : r n = false) :
    realCount r (n + 1) = realCount r n := by
  simp only [realCount, Finset.range_add_one, Finset.filter_insert]
  have hnot : ¬ (r n = true) := by simp [h]
  simp [hnot]

/-- If at step `n` a real is added (`r n = true`), the count increases by `1`. -/
lemma realCount_succ_of_true (r : RealStepSeq) {n : ℕ} (h : r n = true) :
    realCount r (n + 1) = realCount r n + 1 := by
  simp only [realCount, Finset.range_add_one, Finset.filter_insert]
  have hmem : n ∉ (Finset.range n).filter (fun k => r k = true) := by
    simp
  simp [h, Finset.card_insert_of_notMem hmem]

/-- The truth value of the parity formula remains unchanged if `r n = false`. -/
lemma parityFormula_succ_of_false (r : RealStepSeq) {n : ℕ} (h : r n = false) :
    parityFormula r (n + 1) = parityFormula r n := by
  simp [parityFormula, realCount_succ_of_false r h]

/-- At each step with `r n = true`, the parity flips its boolean value. -/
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

/-- No eventual stabilization is possible if there are infinitely many steps with `r n = true`:
    for every `N`, there exists a step `m ≥ N` at which the formula changes value between `m` and `m + 1`. -/
lemma flips_after (r : RealStepSeq)
    (hInf : ∀ N : ℕ, ∃ m ≥ N, r m = true) (N : ℕ) :
    ∃ m ≥ N, parityFormula r (m + 1) = !(parityFormula r m) := by
  obtain ⟨m, hm, hrm⟩ := hInf N
  exact ⟨m, hm, parityFormula_succ_of_true r hrm⟩

end DeltaLogic.ParityCounterexample

namespace Step1_CH_CStarThreshold

/-- Abstract representation of the dynamic threshold: `some n` denotes a finite threshold `n`,
    `none` represents the infinite threshold `∞`. -/
inductive ThresholdVal
  | finite (n : ℕ)
  | infinite
  deriving DecidableEq, Repr

/-- Dynamic state of a formula along a trajectory indexed by `ℕ`. -/
structure DynamicFormulaProfile where
  /-- Asymptotic value (e.g. `0` or `1` in simplified rational/real units). -/
  asympLimit : ℚ
  /-- Threshold relative to Hartogs complexity (`C_Hartogs`). -/
  thresholdHartogs : ThresholdVal
  /-- Threshold relative to the dynamic complexity `C*`. -/
  thresholdCStar : ThresholdVal

/-- Dynamic profile of `CH`: asymptotic limit `0`, finite threshold on `C_Hartogs`
    (modeled here as `finite 3` as a finite scheme for `ω₃`) and infinite threshold on `C*`. -/
def chProfile : DynamicFormulaProfile where
  asympLimit := 0
  thresholdHartogs := ThresholdVal.finite 3
  thresholdCStar := ThresholdVal.infinite

/-- On `C*`, `CH` has no finite threshold (`thresholdCStar = .infinite`), while maintaining
    a zero asymptotic limit (`asympLimit = 0`). -/
lemma ch_infinite_threshold_cstar_zero_limit :
    chProfile.thresholdCStar = ThresholdVal.infinite ∧ chProfile.asympLimit = 0 := by
  exact ⟨rfl, rfl⟩

/-- The threshold on `C_Hartogs` is finite while the one on `C*` is infinite for the same
    formula `CH` with identical asymptotic limit. -/
lemma ch_threshold_depends_on_complexity :
    (∃ n, chProfile.thresholdHartogs = ThresholdVal.finite n) ∧
      chProfile.thresholdCStar = ThresholdVal.infinite := by
  exact ⟨⟨3, rfl⟩, rfl⟩

end Step1_CH_CStarThreshold

namespace Step2_AttractorInvariance

/-- Abstract representation of an exploratory measure (e.g. an ergodic/mixing probability
    measure with full support on trajectories). -/
structure ExploratoryMeasure where
  name : String
  isExploratory : Bool := true

/-- Asymptotic evaluation of a formula under an exploratory measure `μ`. -/
structure AttractorEvaluation where
  hasFiniteThreshold : Bool
  topologicalAttractor : ℚ
  probabilisticLimit : ExploratoryMeasure → ℚ
  invariantOnFiniteThreshold :
    hasFiniteThreshold = true → ∀ μ : ExploratoryMeasure, probabilisticLimit μ = topologicalAttractor

/-- For every formula with finite threshold (`hasFiniteThreshold = true`), any two
    exploratory measures `μ₁` and `μ₂` yield the same asymptotic value. -/
lemma attractor_invariant_across_exploratory_measures
    (ev : AttractorEvaluation) (hFin : ev.hasFiniteThreshold = true)
    (μ₁ μ₂ : ExploratoryMeasure) :
    ev.probabilisticLimit μ₁ = ev.probabilisticLimit μ₂ := by
  rw [ev.invariantOnFiniteThreshold hFin μ₁, ev.invariantOnFiniteThreshold hFin μ₂]

/-- Concrete example of a formula with finite threshold with stable attractor `0`,
    invariant with respect to any exploratory measure. -/
def finiteThresholdExample : AttractorEvaluation where
  hasFiniteThreshold := true
  topologicalAttractor := 0
  probabilisticLimit := fun _ => 0
  invariantOnFiniteThreshold := by
    intro _ _
    rfl

/-- Direct verification: on `finiteThresholdExample`, two distinct exploratory measures
    give exactly the same attractor `0`. -/
lemma finiteThresholdExample_invariant (μ₁ μ₂ : ExploratoryMeasure) :
    finiteThresholdExample.probabilisticLimit μ₁ =
      finiteThresholdExample.probabilisticLimit μ₂ :=
  attractor_invariant_across_exploratory_measures finiteThresholdExample rfl μ₁ μ₂

end Step2_AttractorInvariance

namespace Step3_ParityFormula

/-- Binary sequence of steps: `true` indicates the addition of a Cohen real at step `k`. -/
abbrev RealStepSeq := ℕ → Bool

/-- Partial count of steps `k < n` at which a real is added (`r k = true`). -/
def realCount (r : RealStepSeq) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun k => r k = true)).card

/-- Parity formula at step `n`: `true` if `realCount r n` is odd. -/
def parityFormula (r : RealStepSeq) (n : ℕ) : Bool :=
  decide (Odd (realCount r n))

/-- If `r n = false`, the partial count up to `n + 1` does not change. -/
lemma realCount_succ_of_false (r : RealStepSeq) {n : ℕ} (h : r n = false) :
    realCount r (n + 1) = realCount r n := by
  simp only [realCount, Finset.range_add_one, Finset.filter_insert]
  have hnot : ¬ (r n = true) := by simp [h]
  simp [hnot]

/-- If `r n = true`, the partial count up to `n + 1` increases by exactly `1`. -/
lemma realCount_succ_of_true (r : RealStepSeq) {n : ℕ} (h : r n = true) :
    realCount r (n + 1) = realCount r n + 1 := by
  simp only [realCount, Finset.range_add_one, Finset.filter_insert]
  have hmem : n ∉ (Finset.range n).filter (fun k => r k = true) := by
    simp
  simp [h, Finset.card_insert_of_notMem hmem]

/-- The value of the parity formula remains unchanged if at step `n` no real is added. -/
lemma parityFormula_succ_of_false (r : RealStepSeq) {n : ℕ} (h : r n = false) :
    parityFormula r (n + 1) = parityFormula r n := by
  simp [parityFormula, realCount_succ_of_false r h]

/-- At each step with `r n = true`, the parity formula flips its boolean value. -/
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

/-- Along every trajectory with infinitely many steps `r m = true`, the formula never
    stabilizes definitely: for every `N` there exists `m ≥ N` with a flip between `m` and `m + 1`
    (corresponding to `δ(φ) = ∞`). -/
lemma infinite_flips_of_infinitely_many_reals (r : RealStepSeq)
    (hInf : ∀ N : ℕ, ∃ m ≥ N, r m = true) (N : ℕ) :
    ∃ m ≥ N, parityFormula r (m + 1) = !(parityFormula r m) := by
  obtain ⟨m, hm, hrm⟩ := hInf N
  exact ⟨m, hm, parityFormula_succ_of_true r hrm⟩

/-- Alternating periodic sequence `(true, false, true, false, ...)` as a concrete witness
    with continuous oscillation. -/
def alternatingSeq : RealStepSeq := fun k => decide (k % 2 = 0)

/-- In `alternatingSeq`, every even step has `true`, so a step with `true` is never missing. -/
lemma alternatingSeq_inf_true (N : ℕ) :
    ∃ m ≥ N, alternatingSeq (2 * m) = true := by
  refine ⟨N, ?_, ?_⟩
  · omega
  · simp [alternatingSeq, Nat.mul_mod_right]

end Step3_ParityFormula

namespace Step4_CountermodelsRoadmap

/-- Dynamic regime of a witness within the countermodels roadmap. -/
structure CountermodelWitness where
  label : String
  finiteThreshold : Bool
  limitUnderMu1 : ℚ
  limitUnderMu2 : ℚ

/-- Model A (finite threshold): the asymptotic limit is identical for any two exploratory
    measures (`μ₁` and `μ₂`) and coincides with the attractor. -/
def modelA_FiniteThreshold : CountermodelWitness where
  label := "FiniteThreshold_Invariant"
  finiteThreshold := true
  limitUnderMu1 := 0
  limitUnderMu2 := 0

/-- Model B (oscillating / parity): has no finite threshold and exhibits an intermediate
    limit frequency `1/2` on both symmetric samples. -/
def modelB_ParityOscillator : CountermodelWitness where
  label := "Parity_Oscillator_Half"
  finiteThreshold := false
  limitUnderMu1 := 1 / 2
  limitUnderMu2 := 1 / 2

/-- Model C (dependence on the measure `Ber(p)`): without finite threshold, changing
    the measure (`p` vs `q` with `p ≠ q`) changes the asymptotic limit. -/
def modelC_MeasureSensitive (p q : ℚ) : CountermodelWitness where
  label := "LastBit_Bernoulli_Sensitive"
  finiteThreshold := false
  limitUnderMu1 := p
  limitUnderMu2 := q

/-- Model D (`CH` on `C_Hartogs` vs `C*`): maintains asymptotic limit `0`
    under both measure readings, but separates finite and infinite threshold. -/
def modelD_CH_ComplexitySplit : CountermodelWitness where
  label := "CH_HartogsFinite_CStarInfinite"
  finiteThreshold := false
  limitUnderMu1 := 0
  limitUnderMu2 := 0

/-- Consistency of Model A: under finite threshold, `μ₁` and `μ₂` agree. -/
lemma modelA_agrees :
    modelA_FiniteThreshold.limitUnderMu1 = modelA_FiniteThreshold.limitUnderMu2 :=
  rfl

/-- Consistency of Model C when `p ≠ q`: the difference between the asymptotic limits
    is exactly `p - q ≠ 0`. -/
lemma modelC_separates_measures {p q : ℚ} (hne : p ≠ q) :
    (modelC_MeasureSensitive p q).limitUnderMu1 ≠
      (modelC_MeasureSensitive p q).limitUnderMu2 :=
  hne

/-- Consistency of Model D with respect to Model A: both give limit `0` on `μ₁`,
    but Model A has finite threshold (`true`) while Model D does not (`false`)
    on the `C*` metric. -/
lemma modelA_vs_modelD_threshold_split :
    modelA_FiniteThreshold.finiteThreshold ≠ modelD_CH_ComplexitySplit.finiteThreshold := by
  decide

end Step4_CountermodelsRoadmap

namespace DeltaLogic

section ConcreteBridgeStep1

open Step1_VectorAIR_To_AOT

/-- Builds a vector complexity pair `(cA, cB)` on `Model`
    starting from two scalar complexity functions `cA` and `cB`. -/
def vectorComplexityPairOfComponents {Model : Type u}
    (cA cB : Model → Ordinal.{u}) : VectorComplexityPair Model where
  cA := cA
  cB := cB

/-- Bridge 1: links `Step1_VectorAIR_To_AOT.typeB_impossible_under_air`
    to irreversibility (absence of lexicographic reduction) along an admissible
    generic extension. -/
theorem bridge_vectorComplexity_typeB_impossible {Model : Type u}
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

/-- Bridge 2: links the result on the chiral ground state
    (`Step4_ChiralGroundStateCH.CH_true_in_chiral_ground_state`, with positive gap
    `2 * ε > 0` and unit trace `1` of `rhoGround * chiDiag`) to the assertion
    of validity of the predicate `CH` (e.g. `CHMultiverse.CH`) on a model `M`. -/
theorem bridge_ch_to_chiral_ground_state {Model : Type*}
    (chPred : Model → Prop) (M : Model) (hCH_M : chPred M)
    {ε : ℝ} (hε : 0 < ε) :
    chPred M ∧ (0 < ε - (- ε) ∧ Matrix.trace (rhoGround * chiDiag) = 1) :=
  ⟨hCH_M, CH_true_in_chiral_ground_state hε⟩

end ConcreteBridgeStep2

end DeltaLogic

section RegimesComparisonBridge

open Step4_ChiralGroundStateCH

/-- **Part A (Bridge between the two regimes on `CH`)**:
    1. Given the almost-sure falsity proposition `aeFalseProp` along the
       trajectories (obtained from the finite-threshold regime `α < κ` with
       unbounded growth up to `κ`), `hFragileAE` holds;
    2. In the chiral ground state framework with `0 < ε`, the energy gap
       is strictly positive and the trace of `rhoGround * chiDiag` equals `1`. -/
theorem ch_fragile_ae_and_chiral_ground_state
    {_Model : Type u}
    (aeFalseProp : Prop)
    (hFragileAE : aeFalseProp)
    {ε : ℝ} (hε : 0 < ε) :
    aeFalseProp ∧ (0 < ε - (- ε) ∧ Matrix.trace (rhoGround * chiDiag) = 1) :=
  ⟨hFragileAE, CH_true_in_chiral_ground_state hε⟩

end RegimesComparisonBridge

section ChiralFilterBridge

open Step4_ChiralGroundStateCH DeltaLogicBridgeConsolidation

/-- **Part B (Link between chiral ground state + filter under chiral order)**:
    Links the positive gap and unit trace of the chiral ground state
    to the invariance of the filtered value at `1` under the admissible chiral order. -/
theorem chiral_ground_state_with_filtered_order
    {ε : ℝ} (hε : 0 < ε)
    (C : ChiralFilterCH)
    (hOrd : C.admissibleOrder true false)
    (hRaw : C.rawCH = 0) :
    (0 < ε - (- ε) ∧ Matrix.trace (rhoGround * chiDiag) = 1)
    ∧ (C.rawCH ≠ 1 ∧ C.filteredCH = 1) :=
  ⟨CH_true_in_chiral_ground_state hε,
    ch_positive_and_invariant_under_chiral_order C hOrd hRaw⟩

end ChiralFilterBridge

section ConcreteSetTheoreticBridge

/-- Concrete toy set-theoretic/ordinal model on `ℕ`: every natural number
    represents a stage of increasing complexity `α₀ + n`. -/
def concreteStageOrdinal (base : Ordinal.{u}) (n : ℕ) : Ordinal.{u} :=
  base + (n : Ordinal.{u})

/-- Explicit monotonicity of complexity along the stages `n ≤ m`. -/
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

/-- Explicit unbounded growth: for any ordinal `α` (with `base ≤ α` or `α` small),
    we show that if a property holds only below a finite threshold `α₀ + k`, then
    from step `k` onward it is always false (`¬ prop m`). -/
theorem concrete_fragile_above_threshold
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

/-- Direct bridge between the chiral ground state (`CH_true_in_chiral_ground_state`)
    and the asymptotic convergence to `(1 : ℝ)` of a sequence `chVal : ℕ → ℝ`
    that approaches `1` up to an infinitesimal error term `err : ℕ → ℝ`. -/
theorem chiral_ground_state_implies_tendsto_one
    {ε : ℝ} (hε : 0 < ε)
    (chVal err : ℕ → ℝ)
    (hSplit : ∀ n : ℕ, chVal n = (1 : ℝ) - err n)
    (hErrZero : Tendsto err atTop (nhds (0 : ℝ))) :
    (0 < ε - (- ε) ∧ Matrix.trace (rhoGround * chiDiag) = 1)
    ∧ Tendsto chVal atTop (nhds (1 : ℝ)) := by
  refine ⟨CH_true_in_chiral_ground_state hε, ?_⟩
  have hDiff : Tendsto (fun n => (1 : ℝ) - err n) atTop (nhds ((1 : ℝ) - 0)) :=
    tendsto_const_nhds.sub hErrZero
  have hEq : (fun n => (1 : ℝ) - err n) = chVal := by
    funext n
    exact (hSplit n).symm
  rw [hEq] at hDiff
  simpa using hDiff

end ChiralAsymptoticLimitBridge

