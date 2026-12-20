/-
Copyright (c) 2026 Luca Di Mauro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Di Mauro
-/
module

public import DeltaLog.DeltaLogicBase
-- `import all` gives access to the equation lemma `AETrajectoryProp.eq_1` of the
-- (non-`@[expose]`) definition in `DeltaLogicBase`, so that `AETrajectoryProp`
-- can be unfolded here without modifying the original module.
import all DeltaLog.DeltaLogicBase
public import DeltaLog.ImproveModel
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.ZeroOne
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Tactic

/-!
# A non-trivial concrete instance of the ergodic–CH multiverse

This module is additive: it does not touch `DeltaLogicBase`, `ImproveModel`,
`DLHilbertian`, `DLModalDynamic`, `DLSpectralALM` or `DLForcingNames`.  It
constructs concrete instances of the multiverse classes of `DeltaLogicBase` on
which the continuum hypothesis really changes truth value along trajectories
and where the measure is the genuine Bernoulli product measure, not a Dirac
mass at a constant sequence.

## The three layers

* **The cardinal tower.**  States are ordinals, read as the number of
  Cohen-style real-adding stages performed on top of a ground model satisfying
  `CH`.  At level `α` the continuum is
  `towerContinuum α = Cardinal.aleph (1 + lift α)`, so at `α = 0` the continuum
  is `ℵ₁` and `CH` holds, and at every `α ≠ 0` the continuum is at least `ℵ₂`
  and `CH` fails.  The canonical complexity is
  `towerCcanon α = (Order.succ (towerContinuum α)).ord = (ℵ_{2+α}).ord`, and
  `CH` is *proved* (not assumed) to be the threshold predicate
  `towerCH α ↔ towerCcanon α = (ℵ₂).ord`, equivalent to `α = 0`
  (`towerCH_iff_level_zero`); the threshold is `α₀ = (ℵ₃).ord`, for which
  `tower_hasCHThreshold` proves `HasCHThreshold α₀`.
* **The Bernoulli measure.**  `bernoulli` is the infinite product measure
  `⊗_{n : ℕ} (½ δ₀ + ½ δ₁)` on `BaireSpace = ℕ → ℕ`.  It is a probability
  measure, it is shift invariant (`shift_measure_preserving`), it is mixing
  (`mixing`, proved on cylinders and extended to all measurable sets by a
  π–λ argument) and hence ergodic (`ergodic`).  The admissible space is
  `{0,1}^ℕ`, which is closed, shift invariant and of measure one.
* **The coding.**  A trajectory is a nondecreasing sequence of levels.  Put
  `towerJump β = Ordinal.omega (β + 1) = (Cardinal.aleph (β + 1)).ord`, the
  next initial ordinal above the `β`-th aleph, and
  `towerEncode T k = 1` iff `towerJump (T k) ≤ T (k + 1)`.
  The code is shift equivariant and lands in `{0,1}^ℕ`.  Almost every code has
  infinitely many `1`s; two `1`s force the level at the second jump to reach at
  least `ω_ω = (ℵ_ω).ord`.  Since every admissible complexity dominates the
  canonical embedding `β ↦ lift β` (`lift_le_admissibleComplexity`), along any
  trajectory with infinitely many `1`s every admissible complexity is unbounded
  below `κ = towerKappa = (ℵ_ω).ord` (`tower_unbounded_ae_upto`).

## What is proved and what is not

`tower_unbounded_ae_upto`, `shift_measure_preserving`, `mixing`, `ergodic`,
the `CHMultiverse` fields, the `ForcingDirectionMultiverseV2` fields and the
`ErgodicCHMultiverseV2` instance are all proved; applying
`DeltaLogic.ch_fragile_ae` yields `tower_ch_fragile_ae`, a statement about
`CardinalTowerModel` with no class hypothesis left.  The threshold form of the
Birkhoff law that is actually true is `tower_birkhoff_threshold` (downward
`Ccanon`-thresholds below `κ` have frequency `0`) and
`tower_birkhoff_threshold_ge` (upward thresholds below `κ` have frequency `1`).

Two points of the request are *not* achievable and are documented in §11: the
coding is not injective (`encode_not_injective`: the constant trajectories at
levels `0` and `1` have the same all-zero code, and injectivity is impossible on
cardinality grounds because the space of trajectories is much larger than
`{0,1}^ℕ`), and consequently the `birkhoff` field of `BirkhoffMultiverse` —
which quantifies over *all* predicates on the model space — cannot be
discharged for a non-degenerate instance: for `φ = "is a successor ordinal"` the
freedom in choosing the intermediate levels makes any prescribed frequency
attainable inside a single code fibre, so no single `ℓ` works for `μ`-a.e.
code.  Only the threshold/monotone fragment above is proved.
-/

namespace DeltaLogic.NonTrivial

open MeasureTheory Filter
open scoped ENNReal Topology

universe u

/-! ## §1.  The fair coin and its infinite product -/

/-- The fair coin measure on `ℕ`: mass `1/2` at `0` and mass `1/2` at `1`. -/
public noncomputable def coinMeasure : Measure ℕ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℕ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℕ)

public instance coinMeasure.instIsProbabilityMeasure : IsProbabilityMeasure coinMeasure := by
  constructor
  simp only [coinMeasure, Measure.add_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

public lemma coinMeasure_singleton_zero : coinMeasure {0} = 1 / 2 := by
  simp [coinMeasure]

public lemma coinMeasure_singleton_one : coinMeasure {1} = 1 / 2 := by
  simp [coinMeasure]

public lemma coinMeasure_univ : coinMeasure Set.univ = 1 := by simp

/-- The Bernoulli product measure `⊗_{n : ℕ} (½ δ₀ + ½ δ₁)` on the Baire space
`ℕ → ℕ`. -/
public noncomputable def bernoulli : Measure BaireSpace :=
  Measure.infinitePi (fun _ : ℕ => coinMeasure)

public instance bernoulli.instIsProbabilityMeasure : IsProbabilityMeasure bernoulli := by
  unfold bernoulli
  infer_instance

/-- A box (finite cylinder) has the product of the coordinate measures. -/
public lemma bernoulli_pi {s : Finset ℕ} {t : ℕ → Set ℕ}
    (ht : ∀ i ∈ s, MeasurableSet (t i)) :
    bernoulli (Set.pi (s : Set ℕ) t) = ∏ i ∈ s, coinMeasure (t i) :=
  Measure.infinitePi_pi (fun _ : ℕ => coinMeasure) ht

public lemma measurableSet_pi_finset {s : Finset ℕ} {t : ℕ → Set ℕ}
    (ht : ∀ i ∈ s, MeasurableSet (t i)) :
    MeasurableSet (Set.pi (s : Set ℕ) t) :=
  MeasurableSet.pi s.countable_toSet fun i hi => ht i hi

/-- Every coordinate is measurable, and so is the shift. -/
public lemma measurable_baireShift : Measurable (baireShift : BaireSpace → BaireSpace) := by
  refine measurable_pi_iff.mpr fun n => ?_
  exact measurable_pi_apply (n + 1)

public lemma measurable_baireShift_iterate (n : ℕ) :
    Measurable ((baireShift : BaireSpace → BaireSpace)^[n]) :=
  measurable_baireShift.iterate n

public lemma baireShift_iterate_apply (n : ℕ) (s : BaireSpace) (k : ℕ) :
    ((baireShift : BaireSpace → BaireSpace)^[n]) s k = s (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    simp only [baireShift, ih]
    ring_nf

/-! ## §2.  The admissible space `{0,1}^ℕ` -/

/-- The admissible space: the sequences taking values `0` or `1`. -/
public def admissibleSpace : Set BaireSpace := {s : BaireSpace | ∀ n : ℕ, s n ≤ 1}

public lemma admissibleSpace_eq_iInter :
    admissibleSpace = ⋂ n : ℕ, {s : BaireSpace | s n ≤ 1} := by
  ext s; simp [admissibleSpace]

public lemma isClosed_admissibleSpace : IsClosed admissibleSpace := by
  rw [admissibleSpace_eq_iInter]
  refine isClosed_iInter fun n => ?_
  have hclosed : IsClosed {x : ℕ | x ≤ 1} :=
    Set.Finite.isClosed (Set.toFinite ({x : ℕ | x ≤ 1} : Set ℕ))
  have hcont : Continuous (fun s : BaireSpace => s n) := continuous_apply n
  exact IsClosed.preimage hcont hclosed

public lemma shift_mem_admissibleSpace {s : BaireSpace} (hs : s ∈ admissibleSpace) :
    baireShift s ∈ admissibleSpace := by
  intro n
  exact hs (n + 1)

public lemma coinMeasure_le_one : coinMeasure {x : ℕ | x ≤ 1} = 1 := by
  have h : {x : ℕ | x ≤ 1} = ({0, 1} : Set ℕ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have h0 : (0 : ℕ) ∈ ({0, 1} : Set ℕ) := by simp
  have h1 : (1 : ℕ) ∈ ({0, 1} : Set ℕ) := by simp
  rw [h]
  simp only [coinMeasure, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply,
    h0, h1, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

public lemma coinMeasure_ne_one_set : coinMeasure {x : ℕ | x ≠ 1} = 1 / 2 := by
  have h : {x : ℕ | x ≠ 1} = ({1} : Set ℕ)ᶜ := by
    ext x; simp
  rw [h]
  simp [coinMeasure]

/-- Every coordinate is almost surely `≤ 1`. -/
public lemma ae_coordinate_le_one (n : ℕ) :
    ∀ᵐ s ∂bernoulli, s n ≤ 1 := by
  rw [ae_iff]
  have h : {s : BaireSpace | ¬ (s n ≤ 1)} =
      (fun s : BaireSpace => s n) ⁻¹' {x : ℕ | ¬ (x ≤ 1)} := rfl
  rw [h, ← Measure.map_apply (measurable_pi_apply n) (MeasurableSet.of_discrete)]
  unfold bernoulli
  rw [Measure.infinitePi_map_eval]
  have hcompl : {x : ℕ | ¬ (x ≤ 1)} = ({x : ℕ | x ≤ 1})ᶜ := rfl
  rw [hcompl, measure_compl (MeasurableSet.of_discrete) (measure_ne_top coinMeasure _),
    coinMeasure_le_one, measure_univ, tsub_self]

/-- The admissible space has full measure. -/
public lemma measure_admissibleSpace : bernoulli admissibleSpace = 1 := by
  rw [admissibleSpace_eq_iInter]
  have hfin : ∀ n : ℕ, bernoulli (⋂ k ∈ Finset.range n, {s : BaireSpace | s k ≤ 1}) = 1 := by
    intro n
    have hset : (⋂ k ∈ Finset.range n, {s : BaireSpace | s k ≤ 1}) =
        Set.pi (((Finset.range n : Finset ℕ)) : Set ℕ) (fun _ => {x : ℕ | x ≤ 1}) := by
      ext s
      simp [Set.mem_pi, Finset.mem_range]
    rw [hset, bernoulli_pi (fun _ _ => MeasurableSet.of_discrete)]
    simp [coinMeasure_le_one]
  have hanti : Antitone (fun n : ℕ => ⋂ k ∈ Finset.range n, {s : BaireSpace | s k ≤ 1}) := by
    intro a b hab s hs
    simp only [Set.mem_iInter, Finset.mem_range] at hs ⊢
    exact fun k hk => hs k (lt_of_lt_of_le hk hab)
  have hinter : (⋂ n : ℕ, ⋂ k ∈ Finset.range n, {s : BaireSpace | s k ≤ 1}) =
      ⋂ k : ℕ, {s : BaireSpace | s k ≤ 1} := by
    ext s
    simp only [Set.mem_iInter, Finset.mem_range]
    constructor
    · intro h k
      exact h (k + 1) k (Nat.lt_succ_self k)
    · intro h n k _
      exact h k
  have hmeas : ∀ k : ℕ, MeasurableSet {s : BaireSpace | s k ≤ 1} := by
    intro k
    exact MeasurableSet.preimage (t := {x : ℕ | x ≤ 1}) MeasurableSet.of_discrete
      (measurable_pi_apply k)
  have hlim := tendsto_measure_iInter_atTop (μ := bernoulli)
    (s := fun n : ℕ => ⋂ k ∈ Finset.range n, {s : BaireSpace | s k ≤ 1})
    (fun n => (MeasurableSet.biInter (Finset.countable_toSet _) (fun k _ => hmeas k)).nullMeasurableSet)
    hanti ⟨0, by simp⟩
  have hlim' : Tendsto (fun n : ℕ => bernoulli (⋂ k ∈ Finset.range n, {s : BaireSpace | s k ≤ 1}))
      atTop (nhds 1) := by
    simp only [hfin]
    exact tendsto_const_nhds
  rw [← hinter]
  exact tendsto_nhds_unique hlim hlim'

/-! ## §3.  Shift invariance of the Bernoulli measure -/

/-- The preimage of a box under the shift is a box on the shifted finite set of
coordinates. -/
public lemma shift_preimage_pi {s : Finset ℕ} {t : ℕ → Set ℕ} :
    baireShift ⁻¹' Set.pi (s : Set ℕ) t =
      Set.pi (((s.image (fun i => i + 1)) : Finset ℕ) : Set ℕ)
        (fun j => t (j - 1)) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image, baireShift]
  constructor
  · rintro hx j ⟨i, hi, rfl⟩
    have h : i + 1 - 1 = i := by omega
    rw [h]
    exact hx i hi
  · intro hx i hi
    have h := hx (i + 1) ⟨i, hi, rfl⟩
    have h2 : i + 1 - 1 = i := by omega
    rwa [h2] at h

/-- **Shift invariance** of the Bernoulli measure. -/
public theorem shift_measure_preserving :
    Measure.map baireShift bernoulli = bernoulli := by
  refine Measure.eq_infinitePi (fun _ : ℕ => coinMeasure) (fun s t ht => ?_)
  rw [Measure.map_apply measurable_baireShift (measurableSet_pi_finset fun i _ => ht i)]
  rw [shift_preimage_pi]
  rw [bernoulli_pi (fun j _ => ht (j - 1))]
  rw [Finset.prod_image (s := s) (g := fun i => i + 1)
    (f := fun j => coinMeasure (t (j - 1)))
    (by intro a _ b _ hab; simp only at hab; omega)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : i + 1 - 1 = i := by omega
  rw [h]

/-! ## §4.  Almost every code has infinitely many `1`s -/

/-- The measure of a finite set of coordinates being different from `1`. -/
public lemma bernoulli_ne_one_finset (F : Finset ℕ) :
    bernoulli (Set.pi (F : Set ℕ) (fun _ => {x : ℕ | x ≠ 1})) = (1 / 2 : ℝ≥0∞) ^ F.card := by
  rw [bernoulli_pi (fun _ _ => MeasurableSet.of_discrete)]
  rw [Finset.prod_congr rfl (fun i _ => coinMeasure_ne_one_set)]
  simp

/-- **Almost every code has infinitely many `1`s.** -/
public theorem ae_infinitely_many_ones :
    ∀ᵐ s ∂bernoulli, ∀ N : ℕ, ∃ k ≥ N, s k = 1 := by
  rw [ae_iff]
  set F : ℕ → ℕ → Set BaireSpace := fun N m =>
    Set.pi (((Finset.range m).image (fun k => N + k) : Finset ℕ) : Set ℕ)
      (fun _ => {x : ℕ | x ≠ 1}) with hF
  have hbad : {s : BaireSpace | ¬ (∀ N : ℕ, ∃ k ≥ N, s k = 1)} =
      ⋃ N : ℕ, ⋂ m : ℕ, F N m := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, hF, Set.mem_pi,
      Finset.mem_coe]
    constructor
    · intro h
      rw [not_forall] at h
      obtain ⟨N, hN⟩ := h
      refine ⟨N, fun m j hj => ?_⟩
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
      exact fun h1 => hN ⟨N + k, Nat.le_add_right N k, h1⟩
    · intro h
      obtain ⟨N, hN⟩ := h
      intro hall
      obtain ⟨k, hk, hk1⟩ := hall N
      have hmem : N + (k - N) ∈ (Finset.range (k - N + 1)).image (fun k => N + k) :=
        Finset.mem_image.mpr ⟨k - N, Finset.mem_range.mpr (Nat.lt_succ_self _), rfl⟩
      have h := hN (k - N + 1) (N + (k - N)) hmem
      have heq : N + (k - N) = k := by omega
      exact h (by rw [heq]; exact hk1)
  rw [hbad]
  refine measure_iUnion_null fun N => ?_
  have hanti : Antitone (fun m : ℕ => F N m) := by
    intro a b hab s hs
    simp only [hF, Set.mem_pi, Finset.mem_coe] at hs ⊢
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    exact hs (N + k) (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hk) hab), rfl⟩)
  have hmeas : ∀ m : ℕ, MeasurableSet (F N m) :=
    fun m => measurableSet_pi_finset fun _ _ => MeasurableSet.of_discrete
  have hlim := tendsto_measure_iInter_atTop (μ := bernoulli)
    (s := fun m : ℕ => F N m) (fun m => (hmeas m).nullMeasurableSet) hanti ⟨0, by simp⟩
  have hcard : ∀ m : ℕ, ((Finset.range m).image (fun k => N + k)).card = m := by
    intro m
    rw [Finset.card_image_of_injOn]
    · simp
    · intro a _ b _ hab
      simp only at hab
      omega
  have hval : ∀ m : ℕ, bernoulli (F N m) = (1 / 2 : ℝ≥0∞) ^ m := by
    intro m
    simp only [hF]
    rw [bernoulli_ne_one_finset, hcard m]
  have hlim' : Tendsto (fun m : ℕ => bernoulli (F N m)) atTop (nhds 0) := by
    simp only [hval]
    exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact tendsto_nhds_unique hlim hlim'

/-! ## §5.  Boxes and mixing -/

/-- A *box* is a finite conjunction of coordinate conditions. -/
public def IsBox (A : Set BaireSpace) : Prop :=
  ∃ (s : Finset ℕ) (t : ℕ → Set ℕ), (∀ i, MeasurableSet (t i)) ∧ A = Set.pi (s : Set ℕ) t

public lemma isBox_empty : IsBox (∅ : Set BaireSpace) := by
  refine ⟨{0}, fun _ => ∅, fun _ => MeasurableSet.empty, ?_⟩
  ext x
  simp

public lemma isBox_univ : IsBox (Set.univ : Set BaireSpace) := by
  refine ⟨∅, fun _ => Set.univ, fun _ => MeasurableSet.univ, ?_⟩
  ext x
  simp

public lemma isBox_measurable {A : Set BaireSpace} (hA : IsBox A) : MeasurableSet A := by
  obtain ⟨s, t, ht, rfl⟩ := hA
  exact measurableSet_pi_finset fun i _ => ht i

public lemma isBox_inter {A B : Set BaireSpace} (hA : IsBox A) (hB : IsBox B) :
    IsBox (A ∩ B) := by
  obtain ⟨s, t, ht, rfl⟩ := hA
  obtain ⟨u, v, hv, rfl⟩ := hB
  refine ⟨s ∪ u, fun i =>
      (if i ∈ s then t i else Set.univ) ∩ (if i ∈ u then v i else Set.univ),
    fun i => ?_, ?_⟩
  · by_cases hs : i ∈ s <;> by_cases hu : i ∈ u <;>
      simp [hs, hu]
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases Finset.mem_union.mp hj with hj | hj
      · by_cases hu : j ∈ u
        · simp only [hj, hu, if_pos]
          exact ⟨h1 j hj, h2 j hu⟩
        · simp only [hj, hu, if_pos, if_neg, not_false_eq_true,
            Set.mem_univ, and_true]
          exact h1 j hj
      · by_cases hs : j ∈ s
        · simp only [hs, hj, if_pos]
          exact ⟨h1 j hs, h2 j hj⟩
        · simp only [hs, hj, if_neg, not_false_eq_true, if_pos,
            Set.mem_univ, true_and]
          exact h2 j hj
    · intro h
      constructor
      · intro j hj
        have hmem := h j (Finset.mem_union.mpr (Or.inl hj))
        by_cases hu : j ∈ u
        · simp only [hj, hu, if_pos] at hmem
          exact hmem.1
        · simp only [hj, hu, if_pos, if_neg, not_false_eq_true,
            Set.mem_univ, and_true] at hmem
          exact hmem
      · intro j hj
        have hmem := h j (Finset.mem_union.mpr (Or.inr hj))
        by_cases hs : j ∈ s
        · simp only [hs, hj, if_pos] at hmem
          exact hmem.2
        · simp only [hs, hj, if_neg, not_false_eq_true, if_pos,
            Set.mem_univ, true_and] at hmem
          exact hmem

public lemma isBox_proj (i : ℕ) {S : Set ℕ} (hS : MeasurableSet S) :
    IsBox ((fun x : BaireSpace => x i) ⁻¹' S) := by
  refine ⟨{i}, fun j => if j = i then S else Set.univ, fun j => ?_, ?_⟩
  · change MeasurableSet (if j = i then S else Set.univ)
    by_cases h : j = i
    · rw [if_pos h]; exact hS
    · rw [if_neg h]; exact MeasurableSet.univ
  · ext x
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_singleton]
    constructor
    · intro h j hj
      subst hj
      simp [h]
    · intro h
      simpa using h i rfl

/-- The box π-system generates the product σ-algebra. -/
public lemma generateFrom_isBox :
    MeasurableSpace.generateFrom {B : Set BaireSpace | IsBox B} = MeasurableSpace.pi := by
  refine le_antisymm ?_ ?_
  · apply MeasurableSpace.generateFrom_le
    rintro B hB
    exact isBox_measurable hB
  · rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply MeasurableSpace.generateFrom_mono
    rintro B ⟨i, S, hS, rfl⟩
    exact isBox_proj i hS

public lemma isPiSystem_isBox : IsPiSystem {B : Set BaireSpace | IsBox B} := by
  rintro A hA B hB _
  exact isBox_inter hA hB

/-- **λ-system induction over the boxes**: a property of measurable sets that
holds for the empty set, for every box, is stable under complements and under
countable disjoint unions, holds for every measurable set. -/
public lemma measurable_induction_box {P : Set BaireSpace → Prop}
    (h_empty : P ∅)
    (h_box : ∀ A : Set BaireSpace, IsBox A → P A)
    (h_compl : ∀ A : Set BaireSpace, MeasurableSet A → P A → P Aᶜ)
    (h_iUnion : ∀ f : ℕ → Set BaireSpace, Pairwise (Function.onFun Disjoint f) →
      (∀ i, MeasurableSet (f i)) → (∀ i, P (f i)) → P (⋃ i, f i))
    {A : Set BaireSpace} (hA : MeasurableSet A) : P A :=
  MeasurableSpace.induction_on_inter generateFrom_isBox.symm isPiSystem_isBox
    h_empty h_box h_compl h_iUnion A hA

/-- Independence of two boxes on disjoint sets of coordinates. -/
public lemma box_inter_box {s u : Finset ℕ} (hdisj : Disjoint s u) {t v : ℕ → Set ℕ}
    (ht : ∀ i, MeasurableSet (t i)) (hv : ∀ i, MeasurableSet (v i)) :
    bernoulli (Set.pi (s : Set ℕ) t ∩ Set.pi (u : Set ℕ) v) =
      bernoulli (Set.pi (s : Set ℕ) t) * bernoulli (Set.pi (u : Set ℕ) v) := by
  have hset : Set.pi (s : Set ℕ) t ∩ Set.pi (u : Set ℕ) v =
      Set.pi (((s ∪ u : Finset ℕ)) : Set ℕ) (fun j => if j ∈ s then t j else v j) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩ j (hj | hj)
      · simp only [hj, if_pos]
        exact h1 j hj
      · have hjs : j ∉ s := fun h => Finset.disjoint_left.mp hdisj h hj
        simp only [hjs, if_neg, not_false_eq_true]
        exact h2 j hj
    · intro h
      constructor
      · intro j hj
        have := h j (Or.inl hj)
        simpa [hj] using this
      · intro j hj
        have hjs : j ∉ s := fun h' => Finset.disjoint_right.mp hdisj hj h'
        have := h j (Or.inr hj)
        simpa [hjs] using this
  rw [hset, bernoulli_pi (fun j _ => by
      by_cases h : j ∈ s
      · simp only [h, if_pos]; exact ht j
      · simp only [h, if_neg, not_false_eq_true]; exact hv j),
    bernoulli_pi (fun i _ => ht i), bernoulli_pi (fun i _ => hv i),
    Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun j hj => ?_
    simp [hj]
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hjs : j ∉ s := fun h' => Finset.disjoint_right.mp hdisj hj h'
    simp [hjs]

/-- The shift of a box is a box on the shifted set of coordinates. -/
public lemma preimage_shift_iterate_pi (n : ℕ) {u : Finset ℕ} {v : ℕ → Set ℕ} :
    ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' Set.pi (u : Set ℕ) v =
      Set.pi (((u.image (fun i => i + n)) : Finset ℕ) : Set ℕ) (fun j => v (j - n)) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image]
  constructor
  · rintro hx j ⟨i, hi, rfl⟩
    have h := hx i hi
    rw [baireShift_iterate_apply] at h
    have heq : i + n - n = i := by omega
    rwa [heq]
  · intro hx i hi
    have h := hx (i + n) ⟨i, hi, rfl⟩
    have heq : i + n - n = i := by omega
    rw [heq] at h
    rwa [baireShift_iterate_apply]

/-- Measures are preserved by every iterate of the shift. -/
public lemma map_baireShift_iterate (n : ℕ) :
    Measure.map ((baireShift : BaireSpace → BaireSpace)^[n]) bernoulli = bernoulli := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ']
    rw [← Measure.map_map (g := (baireShift : BaireSpace → BaireSpace))
      (f := (baireShift : BaireSpace → BaireSpace)^[m]) measurable_baireShift
      (measurable_baireShift.iterate m), ih]
    exact shift_measure_preserving

public lemma measure_preimage_shift_iterate (n : ℕ) {B : Set BaireSpace}
    (hB : MeasurableSet B) :
    bernoulli (((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B) = bernoulli B := by
  rw [← Measure.map_apply (measurable_baireShift.iterate n) hB, map_baireShift_iterate]

/-- Splitting a countable union into the first `N` terms and the tail. -/
public lemma iUnion_eq_biUnion_range_add (f : ℕ → Set BaireSpace) (N : ℕ) :
    (⋃ i, f i) = (⋃ i ∈ Finset.range N, f i) ∪ (⋃ i, f (i + N)) := by
  ext x
  constructor
  · intro hx
    rw [Set.mem_iUnion] at hx
    obtain ⟨i, hi⟩ := hx
    by_cases h : i < N
    · exact Or.inl (Set.mem_biUnion (Finset.mem_range.mpr h) hi)
    · refine Or.inr (Set.mem_iUnion.mpr ⟨i - N, ?_⟩)
      have heq : i - N + N = i := by omega
      rwa [heq]
  · intro hx
    rcases hx with hx | hx
    · rw [Set.mem_iUnion] at hx
      obtain ⟨i, hi⟩ := hx
      rw [Set.mem_iUnion] at hi
      obtain ⟨_, hi⟩ := hi
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    · rw [Set.mem_iUnion] at hx
      obtain ⟨i, hi⟩ := hx
      exact Set.mem_iUnion.mpr ⟨i + N, hi⟩

/-- The measure of a finite disjoint union of measurable sets. -/
public lemma measure_biUnion_range {μ : Measure BaireSpace} {f : ℕ → Set BaireSpace}
    (hdisj : Pairwise (Function.onFun Disjoint f)) (hmeas : ∀ i, MeasurableSet (f i)) (N : ℕ) :
    μ (⋃ i ∈ Finset.range N, f i) = ∑ i ∈ Finset.range N, μ (f i) := by
  refine measure_biUnion_finset ?_ fun b _ => hmeas b
  intro a _ b _ hab
  exact hdisj hab

/-- **Box versus box**: for a box `A` and a box `B`, the correlation
`μ (A ∩ shift⁻ⁿ B)` equals `μ A * μ B` as soon as `n` is larger than every
coordinate on which `A` depends. -/
public theorem mixing_box_box {A B : Set BaireSpace} (hA : IsBox A) (hB : IsBox B) :
    (fun n : ℕ => bernoulli (A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B))
      =ᶠ[atTop] fun _ => bernoulli A * bernoulli B := by
  obtain ⟨s, t, ht, rfl⟩ := hA
  obtain ⟨u, v, hv, rfl⟩ := hB
  filter_upwards [eventually_ge_atTop (s.sup id + 1)] with n hn
  have hpre : ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹'
      Set.pi (u : Set ℕ) v =
      Set.pi (((u.image (fun i => i + n)) : Finset ℕ) : Set ℕ) (fun j => v (j - n)) :=
    preimage_shift_iterate_pi n
  have hdisj : Disjoint s (u.image (fun i => i + n)) := by
    rw [Finset.disjoint_left]
    intro a ha hmem
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
    have h1 : i + n ≤ s.sup id := Finset.le_sup (f := id) ha
    omega
  rw [hpre, box_inter_box hdisj ht (fun j => hv (j - n))]
  rw [← preimage_shift_iterate_pi n,
    measure_preimage_shift_iterate n (measurableSet_pi_finset fun i _ => hv i)]

/-- **Mixing, box on the left**: for a fixed box `A`, the correlation with the
shifted indicator of an arbitrary measurable set tends to `μ A * μ B`. -/
public theorem mixing_box_left {A : Set BaireSpace} (hA : IsBox A) :
    ∀ B : Set BaireSpace, MeasurableSet B →
      Tendsto (fun n : ℕ => bernoulli (A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B))
        atTop (nhds (bernoulli A * bernoulli B)) := by
  have hAmeas : MeasurableSet A := isBox_measurable hA
  intro B hB
  refine measurable_induction_box (P := fun B : Set BaireSpace => Tendsto (fun n : ℕ =>
    bernoulli (A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B)) atTop
      (nhds (bernoulli A * bernoulli B))) ?h0 ?hbox ?hcompl ?hUnion hB
  · have hzero : (fun n : ℕ => bernoulli (A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹'
        (∅ : Set BaireSpace))) = fun _ => (0 : ℝ≥0∞) := by
      funext n; simp
    have hz : bernoulli A * bernoulli (∅ : Set BaireSpace) = 0 := by simp
    rw [hzero, hz]
    exact tendsto_const_nhds
  · intro B hB
    exact tendsto_const_nhds.congr' (mixing_box_box hA hB).symm
  · intro B hB hP
    have hEq : ∀ n : ℕ, bernoulli (A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' Bᶜ) =
        bernoulli A - bernoulli (A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B) := by
      intro n
      have hmeasB : MeasurableSet (((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B) :=
        (measurable_baireShift.iterate n) hB
      have hset : A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' Bᶜ =
          A \ (A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_sdiff]
        tauto
      rw [hset, measure_sdiff Set.inter_subset_left
        (hAmeas.inter hmeasB).nullMeasurableSet (measure_ne_top _ _)]
    have hBc : bernoulli Bᶜ = 1 - bernoulli B := by
      rw [measure_compl hB (measure_ne_top bernoulli B), measure_univ]
    have hmul : bernoulli A * bernoulli Bᶜ = bernoulli A - bernoulli A * bernoulli B := by
      rw [hBc, ENNReal.mul_sub (fun _ _ => by simp), mul_one]
    have hlim : Tendsto (fun n : ℕ => (bernoulli A) -
        bernoulli (A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B)) atTop
        (nhds (bernoulli A - bernoulli A * bernoulli B)) := by
      have hsub := ENNReal.tendsto_sub (a := bernoulli A) (b := bernoulli A * bernoulli B)
        (Or.inl (by simp))
      exact hsub.comp (tendsto_const_nhds.prodMk_nhds hP)
    rw [hmul]
    have hfun : (fun n : ℕ => bernoulli (A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' Bᶜ)) =
        fun n : ℕ => bernoulli A -
          bernoulli (A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B) := funext hEq
    rw [hfun]
    exact hlim
  · intro f hdisj hmeas hP
    set g : ℕ → ℕ → ℝ≥0∞ := fun i n =>
      bernoulli (A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' f i) with hg
    set c : ℕ → ℝ≥0∞ := fun i => bernoulli A * bernoulli (f i) with hc
    have hmeasP : ∀ (n : ℕ) (i : ℕ),
        MeasurableSet (A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' f i) :=
      fun n i => hAmeas.inter ((measurable_baireShift.iterate n) (hmeas i))
    have hcount : ∀ n : ℕ, bernoulli (A ∩
        ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' (⋃ i, f i)) = ∑' i, g i n := by
      intro n
      have hset : A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' (⋃ i, f i) =
          ⋃ i, (A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' f i) := by
        rw [Set.preimage_iUnion, Set.inter_iUnion]
      rw [hset]
      exact measure_iUnion (fun a b hab => Set.disjoint_left.mpr fun x hx1 hx2 =>
        Set.disjoint_left.mp (hdisj hab) hx1.2 hx2.2) (hmeasP n)
    have htarget : bernoulli A * bernoulli (⋃ i, f i) = ∑' i, c i := by
      rw [measure_iUnion hdisj hmeas, ENNReal.tsum_mul_left]
    -- uniform tail bound
    have htail : ∀ N n : ℕ, ∑' i, g (i + N) n ≤ bernoulli (⋃ i, f (i + N)) := by
      intro N n
      have hunion : (⋃ i, f (i + N)) = ⋃ i, f (i + N) := rfl
      have hreindex : (fun i => f (i + N)) = fun i => f (i + N) := rfl
      have hsplit' : ∀ n : ℕ, bernoulli (A ∩
          ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' (⋃ i, f (i + N))) =
          ∑' i, g (i + N) n := by
        intro n
        have hset : A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' (⋃ i, f (i + N)) =
            ⋃ i, (A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' f (i + N)) := by
          rw [Set.preimage_iUnion, Set.inter_iUnion]
        rw [hset]
        exact measure_iUnion (fun a b hab => Set.disjoint_left.mpr fun x hx1 hx2 =>
          Set.disjoint_left.mp (hdisj (by omega)) hx1.2 hx2.2) (fun i => hmeasP n (i + N))
      rw [← hsplit' n]
      refine le_trans (measure_mono Set.inter_subset_right) ?_
      rw [measure_preimage_shift_iterate n (MeasurableSet.iUnion fun i => hmeas (i + N))]
    -- the tail measures tend to zero
    have hanti : Antitone (fun N : ℕ => ⋃ i, f (i + N)) := by
      intro a b hab
      refine Set.iUnion_subset fun i x hx => ?_
      refine Set.mem_iUnion.mpr ⟨i + (b - a), ?_⟩
      have heq : i + (b - a) + a = i + b := by omega
      rwa [heq]
    have hinter : (⋂ N : ℕ, ⋃ i, f (i + N)) = (∅ : Set BaireSpace) := by
      refine Set.eq_empty_of_forall_notMem fun x hx => ?_
      rw [Set.mem_iInter] at hx
      obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hx 0)
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hx (i₀ + 1))
      exact Set.disjoint_left.mp (hdisj (by omega : i₀ ≠ i + (i₀ + 1))) hi₀ hi
    have htail0 : Tendsto (fun N : ℕ => bernoulli (⋃ i, f (i + N))) atTop (nhds 0) := by
      have h := tendsto_measure_iInter_atTop (μ := bernoulli)
        (s := fun N : ℕ => ⋃ i, f (i + N))
        (fun N => (MeasurableSet.iUnion fun i => hmeas (i + N)).nullMeasurableSet) hanti
        ⟨0, measure_ne_top _ _⟩
      rw [hinter, measure_empty] at h
      exact h
    -- split bound
    have hbound : ∀ N n : ℕ, bernoulli (A ∩
        ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' (⋃ i, f i)) ≤
        (∑ i ∈ Finset.range N, g i n) + bernoulli (⋃ i, f (i + N)) := by
      intro N n
      have hset : A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' (⋃ i, f i) =
          ⋃ i, (A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' f i) := by
        rw [Set.preimage_iUnion, Set.inter_iUnion]
      rw [hset]
      have hsub : (⋃ i, (A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' f i)) ⊆
          (⋃ i ∈ Finset.range N, (A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' f i)) ∪
          (A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' (⋃ i, f (i + N))) := by
        intro x hx
        rw [Set.mem_iUnion] at hx
        obtain ⟨i, hi⟩ := hx
        by_cases h : i < N
        · exact Or.inl (Set.mem_biUnion (Finset.mem_range.mpr h) hi)
        · refine Or.inr ⟨hi.1, ?_⟩
          refine Set.mem_iUnion.mpr ⟨i - N, ?_⟩
          have heq : i - N + N = i := by omega
          rw [heq]
          exact hi.2
      refine le_trans (measure_mono hsub) (le_trans (measure_union_le _ _) ?_)
      have hcard : bernoulli (⋃ i ∈ Finset.range N,
          (A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' f i)) =
          ∑ i ∈ Finset.range N, g i n := by
        rw [measure_biUnion_range]
        · intro a b hab
          exact Set.disjoint_left.mpr fun x hx1 hx2 =>
            Set.disjoint_left.mp (hdisj hab) hx1.2 hx2.2
        · exact fun i => hmeasP n i
      rw [hcard]
      exact add_le_add (le_refl _) (le_trans (measure_mono Set.inter_subset_right)
        (by rw [measure_preimage_shift_iterate n
          (MeasurableSet.iUnion fun i => hmeas (i + N))]))
    -- liminf and limsup
    have hS : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, c i) atTop (nhds (∑' i, c i)) :=
      (ENNReal.summable (f := c)).hasSum.tendsto_sum_nat
    have hinf : (∑' i, c i) ≤ Filter.liminf (fun n : ℕ => bernoulli (A ∩
        ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' (⋃ i, f i))) atTop := by
      rw [ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun N => ?_
      have hsumN : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range N, g i n) atTop
          (nhds (∑ i ∈ Finset.range N, c i)) :=
        tendsto_finsetSum (Finset.range N) fun i _ => hP i
      rw [← hsumN.liminf_eq]
      exact Filter.liminf_le_liminf (Eventually.of_forall fun n => by
        simp only [hcount]
        exact ENNReal.sum_le_tsum (Finset.range N))
    have hlimsup : Filter.limsup (fun n : ℕ => bernoulli (A ∩
        ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' (⋃ i, f i))) atTop ≤ ∑' i, c i := by
      have htot : Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, c i) +
          bernoulli (⋃ i, f (i + N))) atTop (nhds ((∑' i, c i) + 0)) :=
        hS.add htail0
      rw [add_zero] at htot
      have hle : Filter.limsup (fun n : ℕ => bernoulli (A ∩
          ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' (⋃ i, f i))) atTop ≤
          Filter.liminf (fun N : ℕ => (∑ i ∈ Finset.range N, c i) +
          bernoulli (⋃ i, f (i + N))) atTop := by
        apply Filter.le_liminf_of_le
          (u := fun N : ℕ => (∑ i ∈ Finset.range N, c i) + bernoulli (⋃ i, f (i + N)))
          (a := Filter.limsup (fun n : ℕ => bernoulli (A ∩
            ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' (⋃ i, f i))) atTop)
        exact Eventually.of_forall fun N => by
          have hsumN : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range N, g i n) atTop
              (nhds (∑ i ∈ Finset.range N, c i)) :=
            tendsto_finsetSum (Finset.range N) fun i _ => hP i
          have hlimsupN : Filter.limsup (fun n : ℕ => (∑ i ∈ Finset.range N, g i n) +
              bernoulli (⋃ i, f (i + N))) atTop =
              (∑ i ∈ Finset.range N, c i) + bernoulli (⋃ i, f (i + N)) :=
            (hsumN.add tendsto_const_nhds).limsup_eq
          rw [← hlimsupN]
          exact Filter.limsup_le_limsup (Eventually.of_forall fun n => hbound N n)
      rwa [htot.liminf_eq] at hle
    -- conclude
    have hg_tendsto : Tendsto (fun n : ℕ => ∑' i, g i n) atTop (nhds (∑' i, c i)) := by
      refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
      · simp only [hcount] at hinf
        exact hinf
      · simp only [hcount] at hlimsup
        exact hlimsup
    rw [htarget]
    have hfun : (fun n : ℕ => bernoulli (A ∩
        ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' (⋃ i, f i))) =
        fun n : ℕ => ∑' i, g i n := funext hcount
    rw [hfun]
    exact hg_tendsto

/-- **Mixing, measurable on the left**: for a fixed measurable `B`, the
correlation with the shifted indicator of an arbitrary measurable set tends to
`μ A * μ B`.  This is the second application of the λ-system principle, the
first being `mixing_box_left`. -/
public theorem mixing_left (B : Set BaireSpace) (hB : MeasurableSet B) :
    ∀ A : Set BaireSpace, MeasurableSet A →
      Tendsto (fun n : ℕ => bernoulli (A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B))
        atTop (nhds (bernoulli A * bernoulli B)) := by
  intro A hA
  refine measurable_induction_box (P := fun A : Set BaireSpace => Tendsto (fun n : ℕ =>
    bernoulli (A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B)) atTop
      (nhds (bernoulli A * bernoulli B))) ?h0 ?hbox ?hcompl ?hUnion hA
  · have hzero : (fun n : ℕ => bernoulli ((∅ : Set BaireSpace) ∩
        ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B)) = fun _ => (0 : ℝ≥0∞) := by
      funext n; simp
    have hz : bernoulli (∅ : Set BaireSpace) * bernoulli B = 0 := by simp
    rw [hzero, hz]
    exact tendsto_const_nhds
  · intro A hA
    exact mixing_box_left hA B hB
  · intro A hA hP
    have hEq : ∀ n : ℕ, bernoulli (Aᶜ ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B) =
        bernoulli B - bernoulli (A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B) := by
      intro n
      have hmeasn : MeasurableSet (((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B) :=
        (measurable_baireShift.iterate n) hB
      have hset : Aᶜ ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B =
          (((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B) \
            (A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
        tauto
      rw [hset, measure_sdiff (s₁ := ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B)
        (s₂ := A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B)
        Set.inter_subset_right (hA.inter hmeasn).nullMeasurableSet
        (measure_ne_top _ _), measure_preimage_shift_iterate n hB]
    have hAc : bernoulli Aᶜ = 1 - bernoulli A := by
      rw [measure_compl hA (measure_ne_top bernoulli A), measure_univ]
    have hmul : bernoulli Aᶜ * bernoulli B = bernoulli B - bernoulli A * bernoulli B := by
      rw [hAc, ENNReal.sub_mul (fun _ _ => by simp), one_mul]
    have hlim : Tendsto (fun n : ℕ => bernoulli B -
        bernoulli (A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B)) atTop
        (nhds (bernoulli B - bernoulli A * bernoulli B)) := by
      have hsub := ENNReal.tendsto_sub (a := bernoulli B) (b := bernoulli A * bernoulli B)
        (Or.inr (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)))
      exact hsub.comp (tendsto_const_nhds.prodMk_nhds hP)
    rw [hmul]
    have hfun : (fun n : ℕ => bernoulli (Aᶜ ∩
        ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B)) =
        fun n : ℕ => bernoulli B -
          bernoulli (A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B) := funext hEq
    rw [hfun]
    exact hlim
  · intro f hdisj hmeas hP
    set g : ℕ → ℕ → ℝ≥0∞ := fun i n =>
      bernoulli (f i ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B) with hg
    set c : ℕ → ℝ≥0∞ := fun i => bernoulli (f i) * bernoulli B with hc
    have hmeasP : ∀ (n : ℕ) (i : ℕ),
        MeasurableSet (f i ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B) :=
      fun n i => (hmeas i).inter ((measurable_baireShift.iterate n) hB)
    have hcount : ∀ n : ℕ, bernoulli ((⋃ i, f i) ∩
        ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B) = ∑' i, g i n := by
      intro n
      have hset : (⋃ i, f i) ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B =
          ⋃ i, (f i ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B) :=
        Set.iUnion_inter _ _
      rw [hset]
      exact measure_iUnion (fun a b hab => Set.disjoint_left.mpr fun x hx1 hx2 =>
        Set.disjoint_left.mp (hdisj hab) hx1.1 hx2.1) (hmeasP n)
    have htarget : bernoulli (⋃ i, f i) * bernoulli B = ∑' i, c i := by
      rw [measure_iUnion hdisj hmeas, ENNReal.tsum_mul_right]
    have htail : ∀ N n : ℕ, ∑' i, g (i + N) n ≤ bernoulli (⋃ i, f (i + N)) := by
      intro N n
      have hsplit' : bernoulli ((⋃ i, f (i + N)) ∩
          ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B) = ∑' i, g (i + N) n := by
        have hset : (⋃ i, f (i + N)) ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B =
            ⋃ i, (f (i + N) ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B) :=
          Set.iUnion_inter _ _
        rw [hset]
        exact measure_iUnion (fun a b hab => Set.disjoint_left.mpr fun x hx1 hx2 =>
          Set.disjoint_left.mp (hdisj (by omega)) hx1.1 hx2.1) (fun i => hmeasP n (i + N))
      rw [← hsplit']
      exact measure_mono Set.inter_subset_left
    have hanti : Antitone (fun N : ℕ => ⋃ i, f (i + N)) := by
      intro a b hab
      refine Set.iUnion_subset fun i x hx => ?_
      refine Set.mem_iUnion.mpr ⟨i + (b - a), ?_⟩
      have heq : i + (b - a) + a = i + b := by omega
      rwa [heq]
    have hinter : (⋂ N : ℕ, ⋃ i, f (i + N)) = (∅ : Set BaireSpace) := by
      refine Set.eq_empty_of_forall_notMem fun x hx => ?_
      rw [Set.mem_iInter] at hx
      obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hx 0)
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hx (i₀ + 1))
      exact Set.disjoint_left.mp (hdisj (by omega : i₀ ≠ i + (i₀ + 1))) hi₀ hi
    have htail0 : Tendsto (fun N : ℕ => bernoulli (⋃ i, f (i + N))) atTop (nhds 0) := by
      have h := tendsto_measure_iInter_atTop (μ := bernoulli)
        (s := fun N : ℕ => ⋃ i, f (i + N))
        (fun N => (MeasurableSet.iUnion fun i => hmeas (i + N)).nullMeasurableSet) hanti
        ⟨0, measure_ne_top _ _⟩
      rw [hinter, measure_empty] at h
      exact h
    have hbound : ∀ N n : ℕ, bernoulli ((⋃ i, f i) ∩
        ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B) ≤
        (∑ i ∈ Finset.range N, g i n) + bernoulli (⋃ i, f (i + N)) := by
      intro N n
      have hset : (⋃ i, f i) ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B =
          ⋃ i, (f i ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B) :=
        Set.iUnion_inter _ _
      rw [hset]
      have hsub : (⋃ i, (f i ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B)) ⊆
          (⋃ i ∈ Finset.range N, (f i ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B)) ∪
          (⋃ i, f (i + N)) := by
        intro x hx
        rw [Set.mem_iUnion] at hx
        obtain ⟨i, hi⟩ := hx
        by_cases h : i < N
        · exact Or.inl (Set.mem_biUnion (Finset.mem_range.mpr h) hi)
        · refine Or.inr (Set.mem_iUnion.mpr ⟨i - N, ?_⟩)
          have heq : i - N + N = i := by omega
          rw [heq]
          exact hi.1
      refine le_trans (measure_mono hsub) (le_trans (measure_union_le _ _) ?_)
      have hcard : bernoulli (⋃ i ∈ Finset.range N,
          (f i ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B)) =
          ∑ i ∈ Finset.range N, g i n := by
        rw [measure_biUnion_range]
        · intro a b hab
          exact Set.disjoint_left.mpr fun x hx1 hx2 =>
            Set.disjoint_left.mp (hdisj hab) hx1.1 hx2.1
        · exact fun i => hmeasP n i
      rw [hcard]
    have hS : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, c i) atTop (nhds (∑' i, c i)) :=
      (ENNReal.summable (f := c)).hasSum.tendsto_sum_nat
    have hinf : (∑' i, c i) ≤ Filter.liminf (fun n : ℕ => bernoulli ((⋃ i, f i) ∩
        ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B)) atTop := by
      rw [ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun N => ?_
      have hsumN : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range N, g i n) atTop
          (nhds (∑ i ∈ Finset.range N, c i)) :=
        tendsto_finsetSum (Finset.range N) fun i _ => hP i
      rw [← hsumN.liminf_eq]
      exact Filter.liminf_le_liminf (Eventually.of_forall fun n => by
        simp only [hcount]
        exact ENNReal.sum_le_tsum (Finset.range N))
    have hlimsup : Filter.limsup (fun n : ℕ => bernoulli ((⋃ i, f i) ∩
        ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B)) atTop ≤ ∑' i, c i := by
      have htot : Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, c i) +
          bernoulli (⋃ i, f (i + N))) atTop (nhds ((∑' i, c i) + 0)) :=
        hS.add htail0
      rw [add_zero] at htot
      have hle : Filter.limsup (fun n : ℕ => bernoulli ((⋃ i, f i) ∩
          ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B)) atTop ≤
          Filter.liminf (fun N : ℕ => (∑ i ∈ Finset.range N, c i) +
          bernoulli (⋃ i, f (i + N))) atTop := by
        apply Filter.le_liminf_of_le
          (u := fun N : ℕ => (∑ i ∈ Finset.range N, c i) + bernoulli (⋃ i, f (i + N)))
          (a := Filter.limsup (fun n : ℕ => bernoulli ((⋃ i, f i) ∩
            ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B)) atTop)
        exact Eventually.of_forall fun N => by
          have hsumN : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range N, g i n) atTop
              (nhds (∑ i ∈ Finset.range N, c i)) :=
            tendsto_finsetSum (Finset.range N) fun i _ => hP i
          have hlimsupN : Filter.limsup (fun n : ℕ => (∑ i ∈ Finset.range N, g i n) +
              bernoulli (⋃ i, f (i + N))) atTop =
              (∑ i ∈ Finset.range N, c i) + bernoulli (⋃ i, f (i + N)) :=
            (hsumN.add tendsto_const_nhds).limsup_eq
          rw [← hlimsupN]
          exact Filter.limsup_le_limsup (Eventually.of_forall fun n => hbound N n)
      rwa [htot.liminf_eq] at hle
    have hg_tendsto : Tendsto (fun n : ℕ => ∑' i, g i n) atTop (nhds (∑' i, c i)) := by
      refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
      · simp only [hcount] at hinf
        exact hinf
      · simp only [hcount] at hlimsup
        exact hlimsup
    rw [htarget]
    have hfun : (fun n : ℕ => bernoulli ((⋃ i, f i) ∩
        ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B)) =
        fun n : ℕ => ∑' i, g i n := funext hcount
    rw [hfun]
    exact hg_tendsto

/-- **Mixing** of the Bernoulli measure for the shift, in the form required by
`ErgodicMultiverse.mixing`. -/
public theorem mixing :
    ∀ A B : Set BaireSpace, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ => bernoulli (A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' B))
        atTop (nhds (bernoulli A * bernoulli B)) :=
  fun A B hA hB => mixing_left B hB A hA

/-! ## §6.  Ergodicity -/

/-- **Ergodicity** of the Bernoulli measure, deduced from mixing. -/
public theorem ergodic :
    ∀ A : Set BaireSpace, MeasurableSet A → baireShift ⁻¹' A = A →
      bernoulli A = 0 ∨ bernoulli A = 1 := by
  intro A hA hinv
  have hmix := mixing A A hA hA
  have hpre : ∀ n : ℕ, ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' A = A := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ']
      rw [Set.preimage_comp, hinv, ih]
  have heq : ∀ n : ℕ, bernoulli (A ∩ ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' A) =
      bernoulli A := by
    intro n
    rw [hpre n, Set.inter_self]
  have hconst : (fun n : ℕ => bernoulli (A ∩
      ((baireShift : BaireSpace → BaireSpace)^[n]) ⁻¹' A)) = fun _ => bernoulli A :=
    funext heq
  rw [hconst] at hmix
  have hidem : bernoulli A * bernoulli A = bernoulli A :=
    tendsto_nhds_unique hmix tendsto_const_nhds
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hne0, hne1⟩ := hcon
  have hpos : (0 : ℝ≥0∞) < bernoulli A := pos_iff_ne_zero.mpr hne0
  have hlt : bernoulli A < 1 := lt_of_le_of_ne prob_le_one hne1
  have hstrict : bernoulli A * bernoulli A < 1 * bernoulli A :=
    ENNReal.mul_lt_mul_left hne0 (measure_ne_top bernoulli A) hlt
  rw [one_mul] at hstrict
  rw [hidem] at hstrict
  exact lt_irrefl _ hstrict

/-! ## §7.  The cardinal tower model -/

/-- The **cardinal tower model**: states are ordinals, read as the number of
Cohen-style real-adding stages performed on top of a ground model satisfying
`CH`. -/
public abbrev CardinalTowerModel : Type (u + 1) := Ordinal.{u}

/-- The continuum at level `α`: `ℵ_{1+α}` (read in the next universe, as the
complexity is valued there). -/
@[expose] public noncomputable def towerContinuum (α : Ordinal.{u}) : Cardinal.{u + 1} :=
  Cardinal.aleph (1 + Ordinal.lift.{u + 1} α)

/-- The canonical complexity at level `α`: `(ℵ_{2+α}).ord`. -/
@[expose] public noncomputable def towerCcanon (α : Ordinal.{u}) : Ordinal.{u + 1} :=
  (Order.succ (towerContinuum α)).ord

/-- The continuum hypothesis at level `α`. -/
@[expose] public def towerCH (α : Ordinal.{u}) : Prop :=
  towerCcanon α = (Cardinal.aleph (2 : Ordinal.{u + 1})).ord

public lemma towerCcanon_eq (α : Ordinal.{u}) :
    towerCcanon α = (Cardinal.aleph (1 + Ordinal.lift.{u + 1} α + 1)).ord := by
  simp only [towerCcanon, towerContinuum, Cardinal.succ_aleph]

/-- `1 + α + 1 = 2` forces `α = 0`. -/
public lemma one_add_add_one_eq_two {α : Ordinal.{v}} (h : (1 : Ordinal.{v}) + α + 1 = 2) :
    α = 0 := by
  by_contra hne
  have h1 : (1 : Ordinal.{v}) ≤ α := Order.one_le_iff_ne_zero.mpr hne
  have h2 : (3 : Ordinal.{v}) ≤ 1 + α + 1 := by
    have h2 : (1 : Ordinal.{v}) + 1 ≤ 1 + α := by gcongr
    have h3 : ((1 : Ordinal.{v}) + 1) + 1 ≤ (1 + α) + 1 := by gcongr
    rwa [show ((1 : Ordinal.{v}) + 1) + 1 = (3 : Ordinal.{v}) from by norm_num] at h3
  rw [h] at h2
  norm_num at h2

/-- `1 + α + 1 = 1` forces `α = 0`. -/
public lemma one_add_add_one_eq_one {α : Ordinal.{v}} (h : (1 : Ordinal.{v}) + α + 1 = 1) :
    α = 0 := by
  by_contra hne
  have h1 : (1 : Ordinal.{v}) ≤ α := Order.one_le_iff_ne_zero.mpr hne
  have h2 : (3 : Ordinal.{v}) ≤ 1 + α + 1 := by
    have h2 : (1 : Ordinal.{v}) + 1 ≤ 1 + α := by gcongr
    have h3 : ((1 : Ordinal.{v}) + 1) + 1 ≤ (1 + α) + 1 := by gcongr
    rwa [show ((1 : Ordinal.{v}) + 1) + 1 = (3 : Ordinal.{v}) from by norm_num] at h3
  rw [h] at h2
  norm_num at h2

/-- **`CH` holds exactly at level `0`.** -/
public theorem towerCH_iff_level_zero {α : Ordinal.{u}} :
    towerCH α ↔ α = 0 := by
  simp only [towerCH, towerCcanon_eq]
  rw [Cardinal.ord_inj]
  constructor
  · intro h
    have h2 : (1 : Ordinal.{u + 1}) + Ordinal.lift.{u + 1} α + 1 = 2 := by
      have hle : Cardinal.aleph (1 + Ordinal.lift.{u + 1} α + 1) ≤ Cardinal.aleph 2 :=
        le_of_eq h
      have hge : Cardinal.aleph 2 ≤ Cardinal.aleph (1 + Ordinal.lift.{u + 1} α + 1) :=
        ge_of_eq h
      exact le_antisymm ((Cardinal.aleph_le_aleph).mp hle) ((Cardinal.aleph_le_aleph).mp hge)
    have hlift : Ordinal.lift.{u + 1} α = 0 := one_add_add_one_eq_two h2
    have h0 : Ordinal.lift.{u + 1} α = Ordinal.lift.{u + 1} (0 : Ordinal.{u}) := by
      rwa [Ordinal.lift_zero]
    exact Ordinal.lift_inj.mp h0
  · rintro rfl
    have hone : (1 : Ordinal.{u + 1}) + Ordinal.lift.{u + 1} (0 : Ordinal.{u}) + 1 = 2 := by
      rw [Ordinal.lift_zero]
      norm_num
    rw [hone]


/-! ## §8.  The tower as a symbolic multiverse -/

/-- The generic-extension relation on the tower: `a ≤ b`. -/
@[expose] public def towerExt (a b : Ordinal.{u}) : Prop := a ≤ b

/-- The fair coin product model has a meta-multiverse structure: levels are
ordinals and `IsGenericExtension` is `≤`. -/
public instance instMetaMultiverseTower : MetaMultiverse CardinalTowerModel.{u} where
  nonempty_model := ⟨0⟩
  IsGenericExtension := towerExt
  ext_refl := fun _ => le_rfl

@[simp] public lemma towerIsGenericExtension_iff {a b : Ordinal.{u}} :
    IsGenericExtension (Model := CardinalTowerModel.{u}) a b ↔ a ≤ b := Iff.rfl

/-- The jump of the tower: `β ↦ ω_{β+1}`, the next initial ordinal after the
`β`-th aleph. -/
@[expose] public noncomputable def towerJump (β : Ordinal.{u}) : Ordinal.{u} :=
  Ordinal.omega (β + 1)

@[simp] public lemma towerJump_eq (β : Ordinal.{u}) :
    towerJump β = (Cardinal.aleph (β + 1)).ord := by
  simp [towerJump]

public lemma lt_towerJump (β : Ordinal.{u}) : β < towerJump β := by
  have h1 : β < β + 1 := by
    have := Order.lt_succ β
    rwa [Order.succ_eq_add_one] at this
  exact lt_of_lt_of_le h1 (Ordinal.le_omega_self (β + 1))

public lemma towerJump_mono {β γ : Ordinal.{u}} (h : β ≤ γ) :
    towerJump β ≤ towerJump γ := by
  have h' : β + 1 ≤ γ + 1 := by gcongr
  exact Ordinal.omega_le_omega.mpr h'

public lemma towerJump_strictMono {β γ : Ordinal.{u}} (h : β < γ) :
    towerJump β < towerJump γ := by
  have h1 : β + 1 ≤ γ := by
    have := Order.succ_le_iff.mpr h
    rwa [Order.succ_eq_add_one] at this
  have h2 : γ < γ + 1 := by
    have := Order.lt_succ γ
    rwa [Order.succ_eq_add_one] at this
  exact Ordinal.omega_lt_omega.mpr (lt_of_le_of_lt h1 h2)

public lemma towerJump_zero_le (β : Ordinal.{u}) : towerJump 0 ≤ towerJump β :=
  towerJump_mono zero_le

/-- The step code of a sequence of levels: `1` when the next level jumps past
`ω_{β+1}` where `β` is the current level, `0` otherwise. -/
@[expose] public noncomputable def towerEncode (f : ℕ → Ordinal.{u}) : BaireSpace :=
  fun k => if towerJump (f k) ≤ f (k + 1) then 1 else 0

public lemma towerEncode_mem (f : ℕ → Ordinal.{u}) : towerEncode f ∈ admissibleSpace := by
  intro k
  simp only [towerEncode]
  split_ifs <;> simp

public lemma towerEncode_shift (f : ℕ → Ordinal.{u}) :
    towerEncode (fun n => f (n + 1)) = baireShift (towerEncode f) := by
  funext k
  simp only [towerEncode, baireShift]

public lemma towerEncode_one_le_jump {f : ℕ → Ordinal.{u}} {k : ℕ}
    (h : towerEncode f k = 1) : towerJump (f k) ≤ f (k + 1) := by
  by_contra hlt
  have h0 : towerEncode f k = 0 := by
    simp only [towerEncode]
    rw [if_neg hlt]
  rw [h0] at h
  norm_num at h

/-- **The tower as a symbolic multiverse**: adds-a-real is strict increase of
level, the admissible space is `{0,1}^ℕ`, and the code is `towerEncode`. -/
public noncomputable instance instSymbolicMultiverseTower : SymbolicMultiverse CardinalTowerModel.{u} where
  nonempty_model := ⟨0⟩
  IsGenericExtension := towerExt
  ext_refl := fun _ => le_rfl
  AddsReal := fun a b => a < b
  addsReal_imp_ext := fun h => le_of_lt h
  AdmissibleSpace := admissibleSpace
  isClosed_admissible := isClosed_admissibleSpace
  shift_invariant := shift_mem_admissibleSpace
  encode := fun T => towerEncode T.model
  encode_mem := fun T => towerEncode_mem T.model
  encode_shift := fun T => by
    have h := towerEncode_shift T.model
    simpa [Trajectory.shift] using h

@[simp] public lemma towerAddsReal_iff {a b : Ordinal.{u}} :
    AddsReal (Model := CardinalTowerModel.{u}) a b ↔ a < b := Iff.rfl

public lemma towerEncode_eq (T : Trajectory CardinalTowerModel.{u}) :
    encode T = towerEncode T.model := rfl

public noncomputable instance instSymbolicMultiverseTransTower :
    SymbolicMultiverseTrans CardinalTowerModel.{u} where
  ext_trans := by
    intro M N P h1 h2
    exact le_trans (show M ≤ N from h1) (show N ≤ P from h2)

/-- The canonical complexity `α ↦ (ℵ_{2+α}).ord` of the tower is admissible. -/
@[expose] public noncomputable def towerAdmissibleComplexity :
    AdmissibleComplexity CardinalTowerModel.{u} where
  val := towerCcanon
  mono := by
    intro M N h
    rw [towerCcanon_eq, towerCcanon_eq, Cardinal.ord_le_ord, Cardinal.aleph_le_aleph]
    have h' : Ordinal.lift.{u + 1} M ≤ Ordinal.lift.{u + 1} N :=
      (Ordinal.lift_le).mpr (show M ≤ N from h)
    exact add_le_add_left (add_le_add_right h' 1) 1
  strict_of_addsReal := by
    intro M N h
    rw [towerCcanon_eq, towerCcanon_eq, Cardinal.ord_lt_ord, Cardinal.aleph_lt_aleph]
    have h' : Ordinal.lift.{u + 1} M < Ordinal.lift.{u + 1} N :=
      (Ordinal.lift_lt).mpr (show M < N from h)
    have h1 : 1 + Ordinal.lift.{u + 1} M < 1 + Ordinal.lift.{u + 1} N :=
      add_lt_add_right h' 1
    have h2 : 1 + Ordinal.lift.{u + 1} M + 1 ≤ 1 + Ordinal.lift.{u + 1} N :=
      Order.add_one_le_iff.mpr h1
    have h3 : 1 + Ordinal.lift.{u + 1} N < 1 + Ordinal.lift.{u + 1} N + 1 := by
      simp
    exact lt_of_le_of_lt h2 h3
  inv_of_trivial := by
    intro M N hExt hno
    have hle : M ≤ N := hExt
    have hge : N ≤ M := not_lt.mp hno
    rw [le_antisymm hle hge]

/-- **The tower with the Bernoulli measure is an ergodic multiverse.** -/
public noncomputable instance instErgodicMultiverseTower :
    ErgodicMultiverse CardinalTowerModel.{u} where
  μ := bernoulli
  isProb := bernoulli.instIsProbabilityMeasure
  μ_support := measure_admissibleSpace
  shift_measure_preserving := shift_measure_preserving
  ergodic := ergodic
  mixing := mixing

/-- Every admissible complexity dominates the canonical tower embedding
`β ↦ lift β`.  (Proved by transfinite induction: if `C β < lift β`, then
`C β = lift γ` for some `γ < β`, contradicting strict monotonicity.) -/
public theorem lift_le_admissibleComplexity (C : AdmissibleComplexity CardinalTowerModel.{u})
    (β : Ordinal.{u}) : Ordinal.lift.{u + 1} β ≤ C β := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨γ, hγβ, hγlift⟩ := Ordinal.lt_lift_iff.mp hcon
    have h1 : Ordinal.lift.{u + 1} γ ≤ C γ := ih γ hγβ
    have h2 : C γ < C β := C.strict_of_addsReal hγβ
    rw [← hγlift] at h2
    exact (lt_irrefl _) (lt_of_le_of_lt h1 h2)

/-- The ordinals below `ω_ω = (ℵ_ω).ord`: the tower reaches all of them after
two jumps. -/
@[expose] public noncomputable def towerKappa : Ordinal.{u + 1} :=
  (Cardinal.aleph (Ordinal.omega0 : Ordinal.{u + 1})).ord

@[simp] public lemma towerKappa_eq :
    towerKappa = Ordinal.omega (Ordinal.omega0 : Ordinal.{u + 1}) := by
  simp [towerKappa]


/-! ## §9.  Growth of the tower and the CH threshold -/

/-- Monotonicity of the model sequence along a trajectory. -/
public lemma towerTrajectory_mono (T : Trajectory CardinalTowerModel.{u}) {m n : ℕ}
    (h : m ≤ n) : T.model m ≤ T.model n := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    exact le_rfl
  | succ k ih =>
    by_cases hmk : m ≤ k
    · exact le_trans (ih hmk) (show T.model k ≤ T.model (k + 1) from T.step_valid k)
    · have hmk' : m = k + 1 := by omega
      subst hmk'
      exact le_rfl

/-- **Two jumps reach `κ`**: if the code of `T` has a `1` at step `k` and again
at a later step `l`, then the level at step `l + 1`, lifted to the complexity
universe, is at least `κ = (ℵ_ω).ord`. -/
public lemma towerKappa_le_lift_of_two_ones (T : Trajectory CardinalTowerModel.{u})
    {k l : ℕ} (hkl : k < l) (hk : encode T k = 1) (hl : encode T l = 1) :
    towerKappa ≤ Ordinal.lift.{u + 1, u} (T.model (l + 1)) := by
  have hk' : towerEncode T.model k = 1 := hk
  have hl' : towerEncode T.model l = 1 := hl
  have hk1 : towerJump (T.model k) ≤ T.model (k + 1) := towerEncode_one_le_jump hk'
  have hl1 : towerJump (T.model l) ≤ T.model (l + 1) := towerEncode_one_le_jump hl'
  have hfirst : towerJump 0 ≤ T.model (k + 1) :=
    le_trans (towerJump_zero_le (T.model k)) hk1
  have hmono : T.model (k + 1) ≤ T.model l := towerTrajectory_mono T (by omega)
  have hsecond : towerJump (towerJump 0) ≤ T.model (l + 1) :=
    le_trans (towerJump_mono (le_trans hfirst hmono)) hl1
  have hκ : Ordinal.omega (Ordinal.omega0 : Ordinal.{u}) ≤ towerJump (towerJump 0) := by
    apply Ordinal.omega_le_omega.mpr
    have h0 : Ordinal.omega (1 : Ordinal.{u}) = towerJump 0 := by simp [towerJump]
    calc Ordinal.omega0 ≤ Ordinal.omega (1 : Ordinal.{u}) :=
          le_of_lt Ordinal.omega0_lt_omega_one
      _ = towerJump 0 := h0
      _ ≤ towerJump 0 + 1 := by
          rw [← Order.succ_eq_add_one]
          exact Order.le_succ _
  have hfinal : Ordinal.omega (Ordinal.omega0 : Ordinal.{u}) ≤ T.model (l + 1) :=
    le_trans hκ hsecond
  rw [towerKappa_eq]
  have hlift : Ordinal.lift.{u + 1} (Ordinal.omega (Ordinal.omega0 : Ordinal.{u})) =
      Ordinal.omega (Ordinal.omega0 : Ordinal.{u + 1}) := by simp
  rw [← hlift]
  exact (Ordinal.lift_le).mpr hfinal

/-- **`unbounded_ae_upto` for `κ = (ℵ_ω).ord`**: for every admissible complexity
`C`, `bernoulli`-almost every code is the code of trajectories along which `C`
is unbounded below `κ`. -/
public theorem tower_unbounded_ae_upto :
    ∀ C : AdmissibleComplexity CardinalTowerModel.{u},
      ErgodicMultiverse.AETrajectoryProp (Model := CardinalTowerModel.{u})
        (fun T => BoundedUnboundedComplexity C T towerKappa) := by
  intro C
  rw [ErgodicMultiverse.AETrajectoryProp.eq_1]
  filter_upwards [ae_infinitely_many_ones] with s hs T hTs
  intro α hα
  obtain ⟨k, _, hk⟩ := hs 0
  obtain ⟨l, hl_ge, hl⟩ := hs (k + 1)
  have hkl : k < l := by omega
  have hsk : encode T k = 1 := by rw [hTs]; exact hk
  have hsl : encode T l = 1 := by rw [hTs]; exact hl
  have hbig := towerKappa_le_lift_of_two_ones T hkl hsk hsl
  have hαlift : α ≤ Ordinal.lift.{u + 1} (T.model (l + 1)) :=
    le_trans (le_of_lt hα) hbig
  have hbound := lift_le_admissibleComplexity C (T.model (l + 1))
  exact ⟨l + 1, le_trans hαlift hbound⟩

/-- **`CH` at threshold `(ℵ₃).ord`**: `towerCcanon α < (ℵ₃).ord` exactly when
`α = 0`, i.e. exactly when `CH` holds at level `α`. -/
public lemma towerCcanon_lt_aleph_three_iff (α : Ordinal.{u}) :
    towerCcanon α < (Cardinal.aleph (3 : Ordinal.{u + 1})).ord ↔ α = 0 := by
  rw [towerCcanon_eq, Cardinal.ord_lt_ord, Cardinal.aleph_lt_aleph]
  constructor
  · intro h
    by_contra hne
    have hne' : Ordinal.lift.{u + 1} α ≠ 0 := by
      intro h0
      exact hne (Ordinal.lift_inj.mp (by rwa [Ordinal.lift_zero]))
    have h1 : (1 : Ordinal.{u + 1}) ≤ Ordinal.lift.{u + 1} α :=
      Order.one_le_iff_ne_zero.mpr hne'
    have h2 : (1 : Ordinal.{u + 1}) + 1 ≤ 1 + Ordinal.lift.{u + 1} α :=
      add_le_add_right h1 1
    have h3 : ((1 : Ordinal.{u + 1}) + 1) + 1 ≤ (1 + Ordinal.lift.{u + 1} α) + 1 :=
      add_le_add_left h2 1
    have h3' : (3 : Ordinal.{u + 1}) ≤ 1 + Ordinal.lift.{u + 1} α + 1 := by
      rwa [show ((1 : Ordinal.{u + 1}) + 1) + 1 = 3 from by norm_num] at h3
    exact (not_lt_of_ge h3') h
  · rintro rfl
    rw [Ordinal.lift_zero]
    norm_num

public noncomputable instance instCHMultiverseTower :
    CHMultiverse CardinalTowerModel.{u} where
  CH := towerCH
  Ccanon := towerAdmissibleComplexity
  CH_iff_canon := fun _ => Iff.rfl

public lemma towerCH_zero : towerCH (0 : Ordinal.{u}) :=
  towerCH_iff_level_zero.mpr rfl

public lemma towerCH_one_false : ¬ towerCH (1 : Ordinal.{u}) := by
  rw [towerCH_iff_level_zero]
  norm_num

/-- The trajectory that starts at level `0` (where `CH` holds) and moves to
level `1` (where `CH` fails) at the first step. -/
@[expose] public def towerCHFlipTrajectory : Trajectory (CardinalTowerModel.{u}) where
  model := fun n => if n = 0 then (0 : Ordinal.{u}) else 1
  step_valid := by
    intro n
    rw [towerIsGenericExtension_iff]
    by_cases hn : n = 0
    · subst hn
      simp
    · have hn' : n + 1 ≠ 0 := by omega
      simp [hn]

/-- **`CH` really changes truth value**: there is a trajectory with `CH` true at
level `0` and false at level `1`. -/
public theorem tower_ch_changes_truth :
    ∃ T : Trajectory (CardinalTowerModel.{u}),
      towerCH (T.model 0) ∧ ¬ towerCH (T.model 1) := by
  refine ⟨towerCHFlipTrajectory, ?_, ?_⟩
  · rw [show towerCHFlipTrajectory.model 0 = (0 : Ordinal.{u}) from rfl]
    exact towerCH_zero
  · rw [show towerCHFlipTrajectory.model 1 = (1 : Ordinal.{u}) from rfl]
    exact towerCH_one_false

/-- **`HasCHThreshold` at `(ℵ₃).ord`** on the tower. -/
public theorem tower_hasCHThreshold :
    HasCHThreshold (Model := CardinalTowerModel.{u})
      ((Cardinal.aleph (3 : Ordinal.{u + 1})).ord) := by
  intro M
  change towerCH M ↔ towerCcanon M < (Cardinal.aleph (3 : Ordinal.{u + 1})).ord
  rw [towerCH_iff_level_zero]
  exact (towerCcanon_lt_aleph_three_iff M).symm

public lemma aleph_three_ord_lt_towerKappa :
    (Cardinal.aleph (3 : Ordinal.{u + 1})).ord < towerKappa := by
  rw [towerKappa_eq]
  have h : (Cardinal.aleph (3 : Ordinal.{u + 1})).ord =
      Ordinal.omega (3 : Ordinal.{u + 1}) := by simp
  rw [h]
  exact Ordinal.omega_lt_omega.mpr (Ordinal.natCast_lt_omega0 3)

/-! ## §10.  The forcing-direction and ergodic–CH multiverse instances -/

public noncomputable instance instForcingDirectionMultiverseV2Tower :
    ForcingDirectionMultiverseV2 CardinalTowerModel.{u} where
  ext_trans := by
    intro M N P h1 h2
    exact le_trans (show M ≤ N from h1) (show N ≤ P from h2)
  κ := towerKappa
  unbounded_ae_upto := tower_unbounded_ae_upto

public noncomputable instance instErgodicCHMultiverseV2Tower :
    ErgodicCHMultiverseV2 CardinalTowerModel.{u} where
  CH := towerCH
  Ccanon := towerAdmissibleComplexity
  CH_iff_canon := fun _ => Iff.rfl

/-- **Almost-sure fragility of `CH` on the tower**: along `bernoulli`-a.e. code,
`CH` is `Δ`-false.  This is `DeltaLogic.ch_fragile_ae` applied to the concrete
`ErgodicCHMultiverseV2` instance, with threshold `(ℵ₃).ord < κ = (ℵ_ω).ord`. -/
public theorem tower_ch_fragile_ae :
    ErgodicMultiverse.AETrajectoryProp (Model := CardinalTowerModel.{u})
      (fun T => T.DeltaFalse (CHMultiverse.CH (Model := CardinalTowerModel.{u}))) :=
  DeltaLogic.ch_fragile_ae.{u + 1} (Model := CardinalTowerModel.{u})
    (α := (Cardinal.aleph (3 : Ordinal.{u + 1})).ord)
    tower_hasCHThreshold aleph_three_ord_lt_towerKappa

/-- **Birkhoff law for threshold sentences below `κ`**: every sentence that is
the `Ccanon`-threshold predicate at some `α < κ` has frequency `0` for
`bernoulli`-a.e. code. -/
public theorem tower_birkhoff_threshold {φ : Sentence CardinalTowerModel.{u}}
    {α : Ordinal.{u + 1}} (hφ : ∀ M : Ordinal.{u}, φ M ↔ towerCcanon M < α)
    (hα : α < towerKappa) :
    ErgodicMultiverse.AETrajectoryProp (Model := CardinalTowerModel.{u})
      (fun T => T.HasFrequency φ 0) := by
  rw [ErgodicMultiverse.AETrajectoryProp.eq_1]
  filter_upwards [tower_unbounded_ae_upto towerAdmissibleComplexity] with s hs T hTs
  have hd : Trajectory.DeltaFalse T φ :=
    DeltaLogic.deltaFalse_of_lt_kappa (C := towerAdmissibleComplexity)
      (φ := φ) (α := α) (κ := towerKappa) hφ hα T (hs T hTs)
  simpa [Trajectory.DeltaFalse, Trajectory.HasAttractor] using hd


/-! ## §11.  What cannot be achieved

Two requested items are impossible for a non-degenerate instance and are
recorded here rather than silently assumed.

* **No injective coding.**  `encode_not_injective` proves that the constant
  trajectories at levels `0` and `1` have the same all-zero code.  This is not
  an artefact of the chosen formula: the type of trajectories of
  `CardinalTowerModel` is vastly larger than `{0,1}^ℕ`, so no injective map into
  `BaireSpace` can exist.  What the coding does satisfy is shift equivariance
  (`encode_shift`).

* **No full `BirkhoffMultiverse` field.**  The class
  `ErgodicMultiverse.BirkhoffMultiverse` asks for a single `birkhoff` witness
  covering *every* sentence `φ : Ordinal → Prop`, i.e. every subset of the model
  space.  For the tower coding this fails already for the sentence "is a
  successor ordinal": at each step `k` the defining condition
  `towerJump (T k) ≤ T (k + 1)` (when the code is `1`) or its failure (when the
  code is `0`) still leaves room for both a successor and a limit ordinal above
  the current level and below `ω_{T k + 1}`; choosing the intermediate levels
  accordingly inside a fixed code fibre realises any prescribed Cesàro
  frequency.  Hence no single `ℓ` can work for `bernoulli`-a.e. code, and the
  universal `birkhoff` field cannot be discharged.  The threshold fragment that
  does hold is proved above as `tower_birkhoff_threshold` (frequency `0`) and
  `tower_birkhoff_threshold_ge` (frequency `1`).

The remarks in this paragraph are not formalised; the theorems
`encode_not_injective`, `tower_birkhoff_threshold` and
`tower_birkhoff_threshold_ge` are.
-/

/-- The constant trajectory at level `α`. -/
@[expose] public def towerConstTrajectory (α : Ordinal.{u}) :
    Trajectory (CardinalTowerModel.{u}) where
  model := fun _ => α
  step_valid := fun _ => by
    rw [towerIsGenericExtension_iff]

/-- The constant trajectory has the all-zero code (its level never jumps past
`ω_{α+1}`). -/
public lemma towerEncode_const (α : Ordinal.{u}) :
    towerEncode (fun _ : ℕ => α) = fun _ : ℕ => 0 := by
  funext k
  simp only [towerEncode]
  rw [if_neg (not_le.mpr (lt_towerJump α))]

public lemma encode_towerConstTrajectory (α : Ordinal.{u}) :
    encode (towerConstTrajectory α) = fun _ : ℕ => 0 := by
  rw [towerEncode_eq]
  exact towerEncode_const α

/-- **The coding is not injective**: constant trajectories at different levels
have the same (all-zero) code.  Hence no faithful encoding is obtained here;
injectivity of `encode` is incompatible with the non-trivial growth built in
§9 (an injective shift-equivariant coding would make `Trajectory` a subset of
`{0,1}^ℕ`, which is too small for the class of all nondecreasing sequences of
ordinals). -/
public theorem encode_not_injective :
    ¬ Function.Injective (encode (Model := CardinalTowerModel.{u})) := by
  intro hinj
  have h0 := encode_towerConstTrajectory (0 : Ordinal.{u})
  have h1 := encode_towerConstTrajectory (1 : Ordinal.{u})
  have heq : encode (towerConstTrajectory (0 : Ordinal.{u})) =
      encode (towerConstTrajectory (1 : Ordinal.{u})) := by rw [h0, h1]
  have hT := hinj heq
  have hval := congrFun (congrArg (fun T : Trajectory (CardinalTowerModel.{u}) => T.model) hT) 0
  have h0' : (towerConstTrajectory (0 : Ordinal.{u})).model 0 = 0 := rfl
  have h1' : (towerConstTrajectory (1 : Ordinal.{u})).model 0 = 1 := rfl
  rw [h0', h1'] at hval
  exact absurd hval (by norm_num)

/-- **Birkhoff law for upward threshold sentences below `κ`**: if
`φ M ↔ α ≤ towerCcanon M` with `α < κ`, then `φ` is eventually true along
`bernoulli`-a.e. code, hence has frequency `1`. -/
public theorem tower_birkhoff_threshold_ge {φ : Sentence (CardinalTowerModel.{u})}
    {α : Ordinal.{u + 1}} (hφ : ∀ M : Ordinal.{u}, φ M ↔ α ≤ towerCcanon M)
    (hα : α < towerKappa) :
    ErgodicMultiverse.AETrajectoryProp (Model := CardinalTowerModel.{u})
      (fun T => T.HasFrequency φ 1) := by
  rw [ErgodicMultiverse.AETrajectoryProp.eq_1]
  filter_upwards [tower_unbounded_ae_upto towerAdmissibleComplexity] with s hs T hTs
  have hbound : BoundedUnboundedComplexity towerAdmissibleComplexity T towerKappa :=
    hs T hTs
  obtain ⟨N, hN⟩ := hbound α hα
  have hmono : ∀ n ≥ N, α ≤ towerAdmissibleComplexity (T.model n) := by
    intro n hn
    have hle : T.model N ≤ T.model n := towerTrajectory_mono T hn
    have := towerAdmissibleComplexity.mono (show IsGenericExtension (T.model N) (T.model n) from hle)
    exact le_trans hN this
  have hstab : T.EventuallyStable φ true := by
    refine ⟨N, fun n hn => ?_⟩
    have h1 : φ (T.model n) := (hφ (T.model n)).mpr (hmono n hn)
    simp [truthValue, h1]
  simpa using hstab.hasFrequency

/-! ## §12. Kolmogorov 0–1 law and finite-prefix invariance -/

/-- The fair coin measure on `Bool`: mass `1/2` at `false` and `1/2` at `true`. -/
public noncomputable def fairBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

public instance fairBool.instIsProbabilityMeasure : IsProbabilityMeasure fairBool := by
  constructor
  rw [show (Set.univ : Set Bool) = {false, true} by ext b; cases b <;> simp]
  have hmem_false : (false : Bool) ∈ ({false, true} : Set Bool) := by simp
  have hmem_true : (true : Bool) ∈ ({false, true} : Set Bool) := by simp
  simp only [fairBool, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply,
    hmem_false, hmem_true, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

public lemma fairBool_false : fairBool {false} = 1 / 2 := by
  simp [fairBool]

public lemma fairBool_true : fairBool {true} = 1 / 2 := by
  simp [fairBool]

public lemma fairBool_univ : fairBool Set.univ = 1 := measure_univ

/-- The Bernoulli product measure `⊗_{n : ℕ} (½ δ_false + ½ δ_true)` on `ℕ → Bool`. -/
public noncomputable def bernoulliProductMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => fairBool)

public instance bernoulliProductMeasure.instIsProbabilityMeasure :
    IsProbabilityMeasure bernoulliProductMeasure := by
  unfold bernoulliProductMeasure
  infer_instance

/-- Alias for the existing Bernoulli measure on Baire space. -/
public noncomputable abbrev bernoulliMeasure : Measure BaireSpace := bernoulli

/-- Coordinatewise embedding of `ℕ → Bool` into Baire space (`true ↦ 1`, `false ↦ 0`). -/
public def boolToBaire (b : ℕ → Bool) : BaireSpace :=
  fun n => if b n then 1 else 0

public lemma measurable_boolToBaire : Measurable (boolToBaire : (ℕ → Bool) → BaireSpace) := by
  rw [measurable_pi_iff]
  intro n
  exact (measurable_of_countable (fun b : Bool => if b then 1 else 0)).comp
    (measurable_pi_apply n)

public lemma map_boolToBaire_bernoulliProductMeasure :
    Measure.map boolToBaire bernoulliProductMeasure = bernoulli := by
  let f : Bool → ℕ := fun b => if b then 1 else 0
  have hf : Measurable f := measurable_of_countable f
  have hmap : fairBool.map f = coinMeasure := by
    ext s hs
    simp only [Measure.map_apply hf hs, fairBool, coinMeasure, Measure.add_apply,
      Measure.smul_apply, smul_eq_mul]
    by_cases h0 : (0 : ℕ) ∈ s <;> by_cases h1 : (1 : ℕ) ∈ s <;>
      simp [f, h0, h1]
  have h : boolToBaire = fun b : ℕ → Bool => fun n => f (b n) := by
    funext b n
    simp [boolToBaire, f]
  rw [h]
  change Measure.map (fun b : ℕ → Bool => fun n => f (b n))
    (Measure.infinitePi (fun _ : ℕ => fairBool)) = bernoulli
  rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ => fairBool) (f := fun _ : ℕ => f) (fun _ => hf)]
  have hfun : (fun _ : ℕ => fairBool.map f) = fun _ : ℕ => coinMeasure := by
    funext n; exact hmap
  rw [hfun]
  rfl

/-- The tail projection from `ℕ → Bool` to the coordinates at least `n`. -/
public def tailProjBool (n : ℕ) (ω : ℕ → Bool) : {k : ℕ // n ≤ k} → Bool :=
  fun k => ω k.1

/-- The tail σ-algebra on `ℕ → Bool`. -/
@[instance_reducible] public def tailSigma : MeasurableSpace (ℕ → Bool) :=
  ⨅ n : ℕ, MeasurableSpace.comap (tailProjBool n) inferInstance

public def IsTailEvent (E : Set (ℕ → Bool)) : Prop :=
  MeasurableSet[tailSigma] E

public lemma tailSigma_eq_limsup :
    tailSigma = limsup (fun i : ℕ =>
      MeasurableSpace.comap (fun ω : ℕ → Bool => ω i) inferInstance) atTop := by
  have hterm : ∀ n : ℕ,
      MeasurableSpace.comap (tailProjBool n) inferInstance =
        ⨆ i : ℕ, ⨆ (_ : i ≥ n),
          MeasurableSpace.comap (fun ω : ℕ → Bool => ω i) inferInstance := by
    intro n
    rw [iSup_subtype']
    have h := @MeasurableSpace.comap_process_pi (ℕ → Bool) {k : ℕ // n ≤ k}
      (fun _ => Bool) (fun _ => inferInstance)
      (fun (a : {k : ℕ // n ≤ k}) (ω : ℕ → Bool) => ω a.1)
    rw [show tailProjBool n = (fun (b : ℕ → Bool) (a : {k : ℕ // n ≤ k}) => b a.1) from rfl]
    exact h
  rw [tailSigma, limsup_eq_iInf_iSup_of_nat]
  exact le_antisymm (iInf_mono fun n => le_of_eq (hterm n))
    (iInf_mono fun n => le_of_eq (hterm n).symm)

public lemma tailSigma_le_pi : tailSigma ≤ (inferInstance : MeasurableSpace (ℕ → Bool)) := by
  rw [tailSigma]
  refine iInf_le_of_le 0 ?_
  exact (measurable_pi_iff.mpr fun k => measurable_pi_apply k.1).comap_le

/-- **Kolmogorov's 0–1 law** for the fair coin product measure on `ℕ → Bool`. -/
public theorem kolmogorov_zero_one_law {E : Set (ℕ → Bool)}
    (hE : IsTailEvent E) :
    bernoulliProductMeasure E = 0 ∨ bernoulliProductMeasure E = 1 := by
  have hIndepFun : ProbabilityTheory.iIndepFun (fun i (ω : ℕ → Bool) => ω i) bernoulliProductMeasure := by
    simpa [bernoulliProductMeasure] using (ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ => fairBool)
      (X := fun (_ : ℕ) (b : Bool) => b) (fun _ => measurable_id))
  have hIndep : ProbabilityTheory.iIndep (fun i : ℕ =>
      MeasurableSpace.comap (fun ω : ℕ → Bool => ω i) inferInstance)
      bernoulliProductMeasure := by
    rw [← ProbabilityTheory.iIndepFun_iff_iIndep
      (fun _ : ℕ => (inferInstance : MeasurableSpace Bool))]
    exact hIndepFun
  have htail : MeasurableSet[limsup (fun i : ℕ =>
      MeasurableSpace.comap (fun ω : ℕ → Bool => ω i) inferInstance) atTop] E := by
    rw [← tailSigma_eq_limsup]
    exact hE
  exact ProbabilityTheory.measure_zero_or_one_of_measurableSet_limsup_atTop
    (s := fun i : ℕ => MeasurableSpace.comap (fun ω : ℕ → Bool => ω i) inferInstance)
    (m0 := (inferInstance : MeasurableSpace (ℕ → Bool)))
    (μ := bernoulliProductMeasure)
    (fun n => (measurable_pi_apply n).comap_le) hIndep htail

/-- The tail projection from Baire space to the coordinates at least `n`. -/
public def tailProjBaire (n : ℕ) (ω : BaireSpace) : {k : ℕ // n ≤ k} → ℕ :=
  fun k => ω k.1

/-- The tail σ-algebra on Baire space. -/
@[instance_reducible] public def tailSigmaBaire : MeasurableSpace BaireSpace :=
  ⨅ n : ℕ, MeasurableSpace.comap (tailProjBaire n) inferInstance

public def IsTailEventBaire (E : Set BaireSpace) : Prop :=
  MeasurableSet[tailSigmaBaire] E

public lemma tailSigmaBaire_eq_limsup :
    tailSigmaBaire = limsup (fun i : ℕ =>
      MeasurableSpace.comap (fun ω : BaireSpace => ω i) inferInstance) atTop := by
  have hterm : ∀ n : ℕ,
      MeasurableSpace.comap (tailProjBaire n) inferInstance =
        ⨆ i : ℕ, ⨆ (_ : i ≥ n),
          MeasurableSpace.comap (fun ω : BaireSpace => ω i) inferInstance := by
    intro n
    rw [iSup_subtype']
    have h := @MeasurableSpace.comap_process_pi BaireSpace {k : ℕ // n ≤ k}
      (fun _ => ℕ) (fun _ => inferInstance)
      (fun (a : {k : ℕ // n ≤ k}) (ω : BaireSpace) => ω a.1)
    rw [show tailProjBaire n = (fun (b : BaireSpace) (a : {k : ℕ // n ≤ k}) => b a.1) from rfl]
    exact h
  rw [tailSigmaBaire, limsup_eq_iInf_iSup_of_nat]
  exact le_antisymm (iInf_mono fun n => le_of_eq (hterm n))
    (iInf_mono fun n => le_of_eq (hterm n).symm)

public lemma tailSigmaBaire_le_pi :
    tailSigmaBaire ≤ (inferInstance : MeasurableSpace BaireSpace) := by
  rw [tailSigmaBaire]
  refine iInf_le_of_le 0 ?_
  exact (measurable_pi_iff.mpr fun k => measurable_pi_apply k.1).comap_le

public lemma measurable_boolToBaire_tail :
    Measurable[tailSigma, tailSigmaBaire] boolToBaire := by
  rw [measurable_iff_comap_le, tailSigmaBaire, tailSigma]
  refine le_iInf fun n => ?_
  have hpost : Measurable (fun (v : {k : ℕ // n ≤ k} → Bool) =>
      fun k => (if v k then (1 : ℕ) else 0)) := by
    rw [measurable_pi_iff]
    intro k
    exact (measurable_of_countable (fun b : Bool => if b then (1 : ℕ) else 0)).comp
      (measurable_pi_apply k)
  have hcomp : (MeasurableSpace.comap (tailProjBaire n) inferInstance).comap boolToBaire ≤
      MeasurableSpace.comap (tailProjBool n) inferInstance := by
    rw [MeasurableSpace.comap_comp]
    refine MeasurableSpace.comap_le_comap_of_eq_comp
      (f := tailProjBool n)
      (g := tailProjBaire n ∘ boolToBaire)
      (h := fun (v : {k : ℕ // n ≤ k} → Bool) => fun k => (if v k then (1 : ℕ) else 0))
      hpost ?_
    funext ω k
    rfl
  exact (MeasurableSpace.comap_mono (iInf_le (fun n : ℕ =>
    MeasurableSpace.comap (tailProjBaire n) inferInstance) n)).trans hcomp

/-- **Kolmogorov's 0–1 law** on Baire space, for the existing Bernoulli measure. -/
public theorem kolmogorov_zero_one_law_baire {E : Set BaireSpace}
    (hE : IsTailEventBaire E) :
    bernoulliMeasure E = 0 ∨ bernoulliMeasure E = 1 := by
  have hEmeas : MeasurableSet E := tailSigmaBaire_le_pi E hE
  have hpre : IsTailEvent (boolToBaire ⁻¹' E) := hE.preimage measurable_boolToBaire_tail
  have h01 := kolmogorov_zero_one_law hpre
  have hmap : bernoulliMeasure E = bernoulliProductMeasure (boolToBaire ⁻¹' E) := by
    rw [bernoulliMeasure, ← map_boolToBaire_bernoulliProductMeasure,
      Measure.map_apply measurable_boolToBaire hEmeas]
  rw [hmap]
  exact h01

public lemma measurableSet_comap_tailProj_of_prefix_invariant
    {P : BaireSpace → Prop} {N : ℕ}
    (hPmeas : MeasurableSet {ω : BaireSpace | P ω})
    (hInv : ∀ ω₁ ω₂ : BaireSpace,
      (∀ k ≥ N, ω₁ k = ω₂ k) → (P ω₁ ↔ P ω₂)) :
    MeasurableSet[MeasurableSpace.comap (tailProjBaire N) inferInstance]
      {ω : BaireSpace | P ω} := by
  let extendTail : ({k : ℕ // N ≤ k} → ℕ) → BaireSpace :=
    fun v k => if h : N ≤ k then v ⟨k, h⟩ else 0
  have hmeasExt : Measurable extendTail := by
    rw [measurable_pi_iff]
    intro k
    by_cases hk : N ≤ k
    · have hcoord : (fun v : {k : ℕ // N ≤ k} → ℕ => extendTail v k) =
          fun v => v ⟨k, hk⟩ := by
        funext v; simp [extendTail, hk]
      rw [hcoord]
      exact measurable_pi_apply (⟨k, hk⟩ : {k : ℕ // N ≤ k})
    · have hcoord : (fun v : {k : ℕ // N ≤ k} → ℕ => extendTail v k) = fun _ => 0 := by
        funext v; simp [extendTail, hk]
      rw [hcoord]
      exact measurable_const
  have hpre : MeasurableSet (extendTail ⁻¹' {ω : BaireSpace | P ω}) :=
    hPmeas.preimage hmeasExt
  have hEq : {ω : BaireSpace | P ω} =
      tailProjBaire N ⁻¹' (extendTail ⁻¹' {ω : BaireSpace | P ω}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hagree : ∀ k ≥ N, extendTail (tailProjBaire N ω) k = ω k := by
      intro k hk
      simp [extendTail, tailProjBaire, hk]
    constructor
    · intro hP
      exact (hInv (extendTail (tailProjBaire N ω)) ω hagree).mpr hP
    · intro h
      exact (hInv (extendTail (tailProjBaire N ω)) ω hagree).mp h
  rw [hEq]
  exact MeasurableSpace.measurableSet_comap.mpr ⟨_, hpre, rfl⟩

public lemma isTailEventBaire_of_finite_prefix_invariant
    {P : BaireSpace → Prop}
    (hPmeas : MeasurableSet {ω : BaireSpace | P ω})
    (hInv : ∀ N : ℕ, ∀ ω₁ ω₂ : BaireSpace,
      (∀ k ≥ N, ω₁ k = ω₂ k) → (P ω₁ ↔ P ω₂)) :
    IsTailEventBaire {ω : BaireSpace | P ω} := by
  change MeasurableSet[tailSigmaBaire] {ω : BaireSpace | P ω}
  rw [tailSigmaBaire, MeasurableSpace.measurableSet_iInf]
  intro n
  exact measurableSet_comap_tailProj_of_prefix_invariant hPmeas (hInv n)

public theorem finite_threshold_zero_one_ae
    (P : BaireSpace → Prop)
    (hPmeas : MeasurableSet {ω : BaireSpace | P ω})
    (hInv : ∀ N : ℕ, ∀ ω₁ ω₂ : BaireSpace,
      (∀ k ≥ N, ω₁ k = ω₂ k) → (P ω₁ ↔ P ω₂)) :
    bernoulliMeasure {ω : BaireSpace | P ω} = 0 ∨
      bernoulliMeasure {ω : BaireSpace | P ω} = 1 := by
  exact kolmogorov_zero_one_law_baire
    (isTailEventBaire_of_finite_prefix_invariant hPmeas hInv)

end DeltaLogic.NonTrivial
