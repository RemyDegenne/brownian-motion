/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
-/
module

public import BrownianMotion.Auxiliary.Filtration
public import BrownianMotion.Auxiliary.Kernel
public import BrownianMotion.Auxiliary.StieltjesMeasure
public import BrownianMotion.StochasticIntegral.Cadlag
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Defs
public import Mathlib.Probability.Kernel.Defs

/-! # The Keneral Associated with a Process

-/

@[expose] public section

open MeasureTheory Filter Function Set Topology ProbabilityTheory
open scoped ENNReal

variable {ι Ω E : Type*} [TopologicalSpace ι] [LinearOrder ι] {a b : ι}
variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
variable {X : ι → Ω → ℝ} {Y : ι → Ω → E}

section StieltjesKernel

variable [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [CompactIccSpace ι]
  [SecondCountableTopology ι]

/-- The restriction to `(a, b]` of the Stieltjes measure of `f ω` depends measurably on `ω`. -/
lemma StieltjesFunction.measurable_measure_restrict_Ioc {f : Ω → StieltjesFunction ι}
    (hf : ∀ i, Measurable (f · i)) (a b : ι) :
    Measurable fun ω ↦ (f ω).measure.restrict (Ioc a b) := by
  have (ω : Ω) : IsFiniteMeasure ((f ω).measure.restrict (Ioc a b)) :=
    isFiniteMeasure_restrict.2 (by simp [measure_Ioc])
  refine Measurable.measure_of_isPiSystem ?_ (isPiSystem_Ioc id id) ?_ ?_
  · borelize ι
    exact borel_eq_generateFrom_Ioc ι
  · rintro t ⟨c, d, -, rfl⟩
    simp only [id_eq, Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioc, measure_Ioc]
    exact ((hf _).sub (hf _)).ennreal_ofReal
  · simp only [Measure.restrict_apply_univ, measure_Ioc]
    exact ((hf _).sub (hf _)).ennreal_ofReal

theorem StieltjesFunction.measurable_measure' {f : Ω → StieltjesFunction ι}
    (hf : ∀ i, Measurable (f · i)) :
    Measurable fun ω => (f ω).measure := by
  by_cases! Nonempty ι
  · refine Measure.measurable_measure.2 fun s hs => ?_
    obtain ⟨u, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
    obtain ⟨v, hv⟩ := exists_seq_antitone_tendsto_atTop_atBot ι
    have hc : univ = botSet ∪ ⋃ n, Ioc (v n) (u n) := by
      ext x
      by_cases! hx : IsBot x
      <;> simp_all only [IsBot, mem_univ, botSet, mem_union, mem_ofPred_eq,
        implies_true, mem_iUnion, mem_Ioc, and_true, true_or, tendsto_atTop_atTop,
        tendsto_atTop_atBot, not_forall, not_le, true_iff]
      apply Or.inr
      obtain ⟨i, hi⟩ := hu.2 x
      obtain ⟨z, hz⟩ := hx
      obtain ⟨j, hj⟩ := hv.2 z
      refine ⟨max i j, ?_, ?_⟩
      · exact (hj (max i j) (le_max_right i j)).trans_lt hz
      · exact hi (max i j) (le_max_left i j)
    have hm : Monotone fun n => s ∩ Ioc (v n) (u n) := by
      intro i j hij x hx
      simp_all only [Monotone, Antitone, mem_inter_iff, true_and]
      exact ⟨(hv.1 hij).trans_lt hx.2.1, hx.2.2.trans (hu.1 hij)⟩
    have heq (n : ℕ) (ω : Ω) : (f ω).measure (s ∩ Ioc (v n) (u n)) =
        (f ω).measure.restrict (Ioc (v n) (u n)) s :=
      (Measure.restrict_apply' measurableSet_Ioc).symm
    rw [← inter_univ s, hc, inter_union_distrib_left, inter_iUnion]
    have hd : Disjoint (s ∩ botSet) (⋃ n, s ∩ Ioc (v n) (u n)) := by
      refine disjoint_left.2 fun a ⟨_, ha⟩ ⟨_, ⟨⟨i, rfl⟩, ⟨_, hm⟩⟩⟩ => ?_
      grind [hm.1, ha (v i)]
    have hz (ω : Ω) : (f ω).measure (s ∩ botSet) = 0 :=
      measure_mono_null inter_subset_right (measure_botSet (f ω))
    simp only [measure_union' hd (hs.inter measurableSet_botSet), hz, hm.measure_iUnion, heq,
      zero_add]
    exact Measurable.iSup fun n ↦
      Measure.measurable_measure.1 (measurable_measure_restrict_Ioc hf (v n) (u n)) s hs
  · simp [Measure.eq_zero_of_isEmpty]

/-- If `X : ι → Ω → ℝ` is a right continuous and monotone process, then for each `ω : Ω`, `X · ω` is
a `StieltjesFunction` defined on `ι`. -/
def StieltjesFunction.rightContMono (hcont : ∀ ω, IsRightContinuous (X · ω))
    (hmono : ∀ ω, Monotone (X · ω)) : Ω → StieltjesFunction ι :=
  fun ω => StieltjesFunction.mk (X · ω) (hmono ω)
    (fun i => continuousWithinAt_Ioi_iff_Ici.1 (hcont ω i))

-- TODO: unused
/-- If `f : Ω → StieltjesFunction ι` satisfies for each `i`, `f · i` is measurable, then `f` defines
a kernel. -/
noncomputable def StieltjesFunction.kernel {f : Ω → StieltjesFunction ι}
    (hf : ∀ i, Measurable (f · i)) : ProbabilityTheory.Kernel Ω ι where
  toFun ω := (f ω).measure
  measurable' := measurable_measure' hf

namespace StieltjesFunction

omit [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [CompactIccSpace ι]
  [SecondCountableTopology ι] in
/-- The Stieltjes function `rightContMono hcont hmono ω` is the path `X · ω`. -/
@[simp]
lemma rightContMono_apply (hcont : ∀ ω, IsRightContinuous (X · ω)) (hmono : ∀ ω, Monotone (X · ω))
    (ω : Ω) (i : ι) : rightContMono hcont hmono ω i = X i ω := rfl

/-- The Stieltjes measure of `rightContMono hcont hmono ω` is the Stieltjes measure of the path
`X · ω`. -/
lemma measure_rightContMono (hcont : ∀ ω, IsRightContinuous (X · ω))
    (hmono : ∀ ω, Monotone (X · ω)) (ω : Ω) :
    (rightContMono hcont hmono ω).measure = stieltjesMeasureOfMono (X · ω) :=
  (stieltjesMeasureOfMono_eq (hmono ω) (hcont ω)).symm

end StieltjesFunction

/-- The Stieltjes measure of the path `X · ω` of a process with measurable values and monotone
right-continuous paths depends measurably on `ω`. -/
lemma ProbabilityTheory.measurable_stieltjesMeasureOfMono (hX : ∀ i, Measurable (X i))
    (hcont : ∀ ω, IsRightContinuous (X · ω)) (hmono : ∀ ω, Monotone (X · ω)) :
    Measurable fun ω ↦ stieltjesMeasureOfMono (X · ω) := by
  simp_rw [← StieltjesFunction.measure_rightContMono hcont hmono]
  exact StieltjesFunction.measurable_measure' hX

open scoped Classical in
/-- The kernel mapping `ω` to the Stieltjes measure `stieltjesMeasureOfMono (X · ω)` of the path
of `X`. It is meant for adapted processes `X` with monotone right-continuous paths, for which
`ω ↦ stieltjesMeasureOfMono (X · ω)` is measurable (see `kernelOfRightContAdaptedMono_apply`), and
it is the zero kernel if that map is not measurable. -/
noncomputable def StieltjesFunction.kernelOfRightContAdaptedMono [MeasurableSpace Ω]
    (X : ι → Ω → ℝ) : Kernel Ω ι :=
  if h : Measurable fun ω ↦ stieltjesMeasureOfMono (X · ω) then
    ⟨fun ω ↦ stieltjesMeasureOfMono (X · ω), h⟩
  else 0

namespace StieltjesFunction

/-- The Stieltjes kernel of an adapted process `X` with monotone right-continuous paths maps `ω` to
the Stieltjes measure of the path `X · ω`. -/
lemma kernelOfRightContAdaptedMono_apply (ha : Adapted ℱ X)
    (hcont : ∀ ω, IsRightContinuous (X · ω)) (hmono : ∀ ω, Monotone (X · ω)) (ω : Ω) :
    kernelOfRightContAdaptedMono X ω = stieltjesMeasureOfMono (X · ω) := by
  rw [kernelOfRightContAdaptedMono,
    dite_eq_left (measurable_stieltjesMeasureOfMono (fun _ ↦ ha.measurable) hcont hmono)]
  rfl

/-- The Stieltjes kernel of `X` at `ω` is at most the Stieltjes measure of the path `X · ω`, with
equality if `X` is adapted with monotone right-continuous paths. -/
lemma kernelOfRightContAdaptedMono_apply_le (X : ι → Ω → ℝ) (ω : Ω) :
    kernelOfRightContAdaptedMono X ω ≤ stieltjesMeasureOfMono (X · ω) := by
  by_cases h : Measurable fun ω ↦ stieltjesMeasureOfMono (X · ω)
  · simp only [kernelOfRightContAdaptedMono, dite_eq_left h]
    exact le_rfl
  · simp only [kernelOfRightContAdaptedMono, dite_eq_right h, zero_apply]
    exact Measure.zero_le _

/-- The Stieltjes kernels of two processes whose paths have the same Stieltjes measures are
equal. -/
lemma kernelOfRightContAdaptedMono_congr {X' : ι → Ω → ℝ}
    (h : ∀ ω, stieltjesMeasureOfMono (X · ω) = stieltjesMeasureOfMono (X' · ω)) :
    kernelOfRightContAdaptedMono X = kernelOfRightContAdaptedMono X' := by
  have h' : (fun ω ↦ stieltjesMeasureOfMono (X · ω)) = fun ω ↦ stieltjesMeasureOfMono (X' · ω) :=
    funext h
  unfold kernelOfRightContAdaptedMono
  rw [h']

section OrderBot

variable [OrderBot ι]

/-- The Stieltjes kernel of `X` gives mass zero to `{⊥}`. -/
@[simp]
lemma kernelOfRightContAdaptedMono_singleton_bot (X : ι → Ω → ℝ) (ω : Ω) :
    kernelOfRightContAdaptedMono X ω {⊥} = 0 :=
  nonpos_iff_eq_zero.1 ((Measure.le_iff'.1 (kernelOfRightContAdaptedMono_apply_le X ω) _).trans
    stieltjesMeasureOfMono_singleton_bot.le)

/-- The Stieltjes kernel of `X` is s-finite: its measures are finite on the intervals `Iic b`. -/
instance isSFiniteKernel_kernelOfRightContAdaptedMono :
    IsSFiniteKernel (kernelOfRightContAdaptedMono X) := by
  obtain ⟨u, -, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  refine Kernel.isSFiniteKernel_of_measure_lt_top _ (s := fun n ↦ Set.Iic (u n))
    (fun n ↦ measurableSet_Iic) ?_ fun ω n ↦ ?_
  · ext x
    simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
    exact (hu.eventually_ge_atTop x).exists
  · refine (Measure.le_iff'.1 (kernelOfRightContAdaptedMono_apply_le X ω) _).trans_lt ?_
    rw [← Set.Icc_bot]
    exact measure_Icc_lt_top

end OrderBot

end StieltjesFunction

end StieltjesKernel

namespace MeasureTheory.VectorMeasure

variable {ι : Type*} [MeasurableSpace ι]
variable [AddCommMonoid E] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Measurability structure on `VectorMeasure`. -/
instance : MeasurableSpace (VectorMeasure ι E) :=
  ⨆ (s : Set ι) (_ : MeasurableSet s), (borel E).comap fun μ => μ s

lemma measurable_coe {s : Set ι} (hs : MeasurableSet s) :
    Measurable fun μ : VectorMeasure ι E => μ s := by
  borelize E
  exact Measurable.of_comap_le <| le_iSup₂ (f := fun (s : Set ι) (_ : MeasurableSet s) ↦
    (borel E).comap fun μ : VectorMeasure ι E => μ s) s hs

lemma measurable_of_measurable_coe {f : Ω → VectorMeasure ι E}
    (h : ∀ (s : Set ι), MeasurableSet s → Measurable fun ω => f ω s) :
    Measurable f := by
  refine Measurable.of_le_map <| iSup₂_le fun s hs => MeasurableSpace.comap_le_iff_le_map.2 ?_
  rw [MeasurableSpace.map_comp]
  borelize E
  exact h s hs

end MeasureTheory.VectorMeasure

section StronglyMeasurableLim

variable [OrderTopology ι] [SecondCountableTopology ι]
variable [NormedAddCommGroup E] [CompleteSpace E]

lemma stronglyMeasurable_limUnder_atTop [Nonempty ι]
    (hY : ∀ i, StronglyMeasurable (Y i)) (hvar : ∀ ω, BoundedVariationOn (Y · ω) univ) :
    StronglyMeasurable fun ω => limUnder atTop (Y · ω) := by
  obtain ⟨u, hu⟩ := atTop.exists_seq_tendsto (α := ι)
  convert (StronglyMeasurable.limUnder (l := atTop) fun n => hY (u n)) using 1
  ext ω
  exact ((hvar ω).tendsto_atTop_limUnder.comp hu).limUnder_eq.symm

lemma stronglyMeasurable_limUnder_atBot [Nonempty ι]
    (hY : ∀ i, StronglyMeasurable (Y i)) (hvar : ∀ ω, BoundedVariationOn (Y · ω) univ) :
    StronglyMeasurable fun ω => limUnder atBot (Y · ω) := by
  obtain ⟨u, hu⟩ := atBot.exists_seq_tendsto (α := ι)
  convert (StronglyMeasurable.limUnder (l := atTop) fun n => hY (u n)) using 1
  ext ω
  exact ((hvar ω).tendsto_atBot_limUnder.comp hu).limUnder_eq.symm

lemma stronglyMeasurable_rightLim
    (hY : ∀ i, StronglyMeasurable (Y i)) (hvar : ∀ ω, BoundedVariationOn (Y · ω) univ)
    (x : ι) : StronglyMeasurable fun ω => (Y · ω).rightLim x := by
  rcases eq_or_neBot (𝓝[>] x) with hx | hx
  · simpa [rightLim_eq_of_eq_bot _ hx] using hY x
  obtain ⟨u, hu⟩ := (𝓝[>] x).exists_seq_tendsto
  convert (StronglyMeasurable.limUnder (l := atTop) fun n => hY (u n)) using 1
  ext ω
  exact (((hvar ω).tendsto_rightLim x).comp hu).limUnder_eq.symm

variable [MeasurableSpace ι] [BorelSpace ι] [CompactIccSpace ι]

lemma stronglyMeasurable_vectorMeasure_Ioc
    (hY : ∀ i, StronglyMeasurable (Y i)) (hvar : ∀ ω, BoundedVariationOn (Y · ω) univ)
    {a b : ι} (hab : a ≤ b) :
    StronglyMeasurable fun ω => (hvar ω).vectorMeasure (Ioc a b) := by
  simpa [fun ω => (hvar ω).vectorMeasure_Ioc hab] using
    (continuous_sub.comp_stronglyMeasurable
      ((stronglyMeasurable_rightLim hY hvar b).prodMk (stronglyMeasurable_rightLim hY hvar a)))

lemma stronglyMeasurable_vectorMeasure_univ [DenselyOrdered ι]
    (hY : ∀ i, StronglyMeasurable (Y i)) (hvar : ∀ ω, BoundedVariationOn (Y · ω) univ) :
    StronglyMeasurable fun ω => (hvar ω).vectorMeasure univ := by
  by_cases! hι : IsEmpty ι
  · simpa [eq_empty_of_isEmpty] using stronglyMeasurable_const
  · simpa [(hvar _).vectorMeasure_univ] using
      (continuous_sub.comp_stronglyMeasurable ((stronglyMeasurable_limUnder_atTop hY hvar).prodMk
        (stronglyMeasurable_limUnder_atBot hY hvar)))

end StronglyMeasurableLim

namespace BoundedVariationOn

variable [OrderTopology ι] [DenselyOrdered ι] [MeasurableSpace ι] [BorelSpace ι]
   [CompactIccSpace ι] [SecondCountableTopology ι]
variable [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

lemma measurable_vectorMeasure_of_stronglyMeasurable
    (hY : ∀ i, StronglyMeasurable (Y i)) (hvar : ∀ ω, BoundedVariationOn (Y · ω) univ) :
    Measurable fun ω => (hvar ω).vectorMeasure := by
  refine VectorMeasure.measurable_of_measurable_coe fun s hs ↦ StronglyMeasurable.measurable ?_
  induction s, hs using MeasurableSpace.induction_on_inter
      (‹BorelSpace ι›.measurable_eq.trans (borel_eq_generateFrom_Ioc ι))
      (isPiSystem_Ioc id id) with
  | empty => simpa using stronglyMeasurable_const
  | basic s hs =>
      obtain ⟨a, b, hlt, rfl⟩ := hs
      simpa using stronglyMeasurable_vectorMeasure_Ioc hY hvar hlt.le
  | compl s hs ihs =>
      simpa [fun ω => (hvar ω).vectorMeasure.of_compl hs] using
        continuous_sub.comp_stronglyMeasurable
          ((stronglyMeasurable_vectorMeasure_univ hY hvar).prodMk ihs)
  | iUnion f hfd hfm ihf =>
      refine stronglyMeasurable_of_tendsto atTop
        (fun n => (Finset.range n).stronglyMeasurable_sum fun i hi => ihf i) ?_
      simp only [tendsto_pi_nhds, Finset.sum_apply]
      exact fun ω ↦ ((hvar ω).vectorMeasure.m_iUnion' hfm hfd).tendsto_sum_nat

lemma measurable_vectorMeasure_of_measurable [SecondCountableTopology E]
    (hY : ∀ i, Measurable (Y i)) (hvar : ∀ ω, BoundedVariationOn (Y · ω) univ) :
    Measurable fun ω => (hvar ω).vectorMeasure :=
  measurable_vectorMeasure_of_stronglyMeasurable (fun i ↦ (hY i).stronglyMeasurable) hvar

lemma measurable_vectorMeasure_of_adapted [SecondCountableTopology E]
    (ha : Adapted ℱ Y) (hvar : ∀ ω, BoundedVariationOn (Y · ω) univ) :
    Measurable fun ω => (hvar ω).vectorMeasure :=
  measurable_vectorMeasure_of_measurable (fun _ ↦ ha.measurable) hvar

lemma measurable_vectorMeasure_of_stronglyAdapted
    (ha : StronglyAdapted ℱ Y) (hvar : ∀ ω, BoundedVariationOn (Y · ω) univ) :
    Measurable fun ω => (hvar ω).vectorMeasure :=
  measurable_vectorMeasure_of_stronglyMeasurable (fun _ ↦ ha.stronglyMeasurable) hvar

end BoundedVariationOn
