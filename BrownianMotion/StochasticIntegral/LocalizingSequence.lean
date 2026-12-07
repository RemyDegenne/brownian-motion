/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Kexing Ying
-/
module

public import BrownianMotion.Auxiliary.IsStoppingTime
public import BrownianMotion.Auxiliary.StoppedProcess
public import BrownianMotion.StochasticIntegral.Predictable
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Probability.Process.LocalProperty

/-! # Localizing sequences of stopping times

-/

@[expose] public section

open MeasureTheory Filter Filtration
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section LinearOrder

variable [LinearOrder ι] {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p q : (ι → Ω → E) → Prop}

end LinearOrder

section ConditionallyCompleteLinearOrderBot

/-! The lemmas of this section with a name ending in `'` are versions of the Mathlib lemmas of the
same name without the hypothesis `DenselyOrdered ι`. They use `IsStoppingTime.biInf'`. -/

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p q : (ι → Ω → E) → Prop}

lemma IsPreLocalizingSequence.isLocalizingSequence_biInf' [FirstCountableTopology ι]
    {τ : ℕ → Ω → WithTop ι} [IsRightContinuous 𝓕] (hτ : IsPreLocalizingSequence 𝓕 τ P) :
    IsLocalizingSequence 𝓕 (fun i ω ↦ ⨅ j ≥ i, τ j ω) P where
  isStoppingTime n := IsStoppingTime.biInf' (Set.to_countable {j | j ≥ n})
    (fun j _ ↦ hτ.isStoppingTime j)
  mono := ae_of_all _ <| fun ω n m hnm ↦ biInf_mono fun k hk ↦ hnm.trans hk
  tendsto_top := by
    filter_upwards [hτ.tendsto_top] with ω hω
    replace hω := hω.liminf_eq
    rw [liminf_eq_iSup_iInf_of_nat] at hω
    rw [← hω]
    refine tendsto_atTop_iSup fun n m hnm ↦ ?_
    simp [iInf_le_iff]
    grind

lemma isLocalizingSequence_of_isPreLocalizingSequence [FirstCountableTopology ι]
    {τ : ℕ → Ω → WithTop ι} (h𝓕 : IsRightContinuous 𝓕) (hτ : IsPreLocalizingSequence 𝓕 τ P) :
    IsLocalizingSequence 𝓕 (fun i ω ↦ ⨅ j ≥ i, τ j ω) P :=
  hτ.isLocalizingSequence_biInf'

/-- A process `X` satisfies a stable property `p` locally if there exists a pre-localizing
sequence `τ` for which the stopped processes of `fun i ↦ {ω | ⊥ < τ n ω}.indicator (X i)` satisfy
`p`. -/
lemma IsStable.locally_of_isPreLocalizingSequence'
    [Zero E] [FirstCountableTopology ι] {τ : ℕ → Ω → WithTop ι}
    (hp : IsStable 𝓕 p) [IsRightContinuous 𝓕] (hτ : IsPreLocalizingSequence 𝓕 τ P)
    (hpτ : ∀ n, p (stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (X i)) (τ n))) :
    Locally p 𝓕 X P := by
  refine ⟨_, hτ.isLocalizingSequence_biInf', fun n ↦ ?_⟩
  rw [stoppedProcess_indicator_comm', ← stoppedProcess_stoppedProcess_of_le_right
    (τ := fun ω ↦ τ n ω) (fun _ ↦ (iInf_le _ n).trans <| iInf_le _ le_rfl),
    ← stoppedProcess_indicator_comm']
  convert!
    hp _ (hpτ n) (fun ω ↦ ⨅ j ≥ n, τ j ω) <| hτ.isLocalizingSequence_biInf'.isStoppingTime n using 2
  ext i ω
  rw [stoppedProcess_indicator_comm', Set.indicator_indicator]
  congr with ω
  exact ⟨fun h ↦ ⟨h, lt_of_lt_of_le h <| (iInf_le _ n).trans (iInf_le _ le_rfl)⟩, fun h ↦ h.1⟩

/-- A stable property which holds locally holds along a localizing sequence which is monotone
everywhere, and not only almost surely. -/
lemma IsStable.exists_monotone_localSeq [Zero E] [FirstCountableTopology ι]
    [IsRightContinuous 𝓕] (hp : IsStable 𝓕 p) (hX : Locally p 𝓕 X P) :
    ∃ τ : ℕ → Ω → WithTop ι, IsLocalizingSequence 𝓕 τ P ∧ (∀ ω, Monotone (τ · ω)) ∧
      ∀ n, p (stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (X i)) (τ n)) := by
  obtain ⟨τ, hτ, hpτ⟩ := hX
  have hτ' := hτ.toIsPreLocalizingSequence.isLocalizingSequence_biInf'
  refine ⟨_, hτ', fun ω n m hnm ↦ biInf_mono fun k hk ↦ hnm.trans hk, fun n ↦ ?_⟩
  have h_le : (fun ω ↦ ⨅ j ≥ n, τ j ω) ≤ τ n := fun _ ↦ (iInf_le _ n).trans <| iInf_le _ le_rfl
  rw [← stoppedProcess_indicator_stoppedProcess_indicator_of_le h_le]
  exact hp _ (hpτ n) _ (hτ'.isStoppingTime n)

section

variable [SecondCountableTopology ι] [SFinite P]

/-- The diagonal extraction `IsLocalizingSequence.isPrelocalizingSequence_inf_extraction'`, for a
finite measure. -/
private lemma IsLocalizingSequence.isPrelocalizingSequence_inf_extraction_of_isFiniteMeasure
    {P : Measure Ω} [IsFiniteMeasure P] {τ : ℕ → Ω → WithTop ι} {σ : ℕ → ℕ → Ω → WithTop ι}
    (hτ : IsLocalizingSequence 𝓕 τ P) (hσ : ∀ n, IsLocalizingSequence 𝓕 (σ n) P) :
    ∃ nk : ℕ → ℕ, StrictMono nk ∧
      IsPreLocalizingSequence 𝓕 (fun i ω ↦ (τ i ω) ⊓ (σ i (nk i) ω)) P := by
  rcases topOrderOrNoTopOrder ι with hι | hι
  swap
  · have := NoTopOrder.to_noMaxOrder ι
    exact hτ.isPrelocalizingSequence_inf_extraction hσ
  -- `ι` has a greatest element: `⊤` is isolated in `WithTop ι`, and the sets `{σ n k < ⊤}`
  -- decrease to a null set as `k → ∞`
  have h_top {f : ℕ → WithTop ι} (hf : Tendsto f atTop (𝓝 ⊤)) : ∀ᶠ n in atTop, f n = ⊤ := by
    filter_upwards [(WithTop.tendsto_nhds_top_iff f).1 hf ⊤] with n hn
    by_contra h
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 h
    rw [← ha, WithTop.coe_lt_coe] at hn
    exact not_lt.2 le_top hn
  have h_small (n : ℕ) : ∀ᶠ k in atTop, P {ω | σ n k ω < ⊤} ≤ (1 / 2) ^ n := by
    have h_inf : ⨅ k, P {ω | σ n k ω < ⊤} = 0 := by
      rw [← measure_iInter_of_ae_antitone ?_ ?_ ⟨0, measure_ne_top P _⟩,
        measure_eq_zero_iff_ae_notMem]
      · filter_upwards [(hσ n).tendsto_top] with ω hω hmem
        obtain ⟨k, hk⟩ := (h_top hω).exists
        exact (Set.mem_iInter.1 hmem k).ne hk
      · filter_upwards [(hσ n).mono] with ω hω i j hij h
        exact (hω hij).trans_lt h
      · exact fun k ↦ (measurableSet_lt ((hσ n).isStoppingTime k).measurable'
          measurable_const).nullMeasurableSet
    obtain ⟨k, hk⟩ : ∃ k, P {ω | σ n k ω < ⊤} ≤ (1 / 2) ^ n := by
      by_contra! h
      have h_le : (1 / 2 : ℝ≥0∞) ^ n ≤ ⨅ k, P {ω | σ n k ω < ⊤} := le_iInf fun k ↦ (h k).le
      rw [h_inf] at h_le
      exact (by simp : ¬ (1 / 2 : ℝ≥0∞) ^ n ≤ 0) h_le
    filter_upwards [eventually_ge_atTop k] with k' hk'
    refine (measure_mono_ae ?_).trans hk
    filter_upwards [(hσ n).mono] with ω hω h
    exact (hω hk').trans_lt h
  obtain ⟨nk, hnk, hnk_small⟩ := extraction_forall_of_eventually h_small
  refine ⟨nk, hnk, fun n ↦ (hτ.isStoppingTime n).min ((hσ _).isStoppingTime _), ?_⟩
  -- by Borel-Cantelli, almost surely `σ n (nk n) = ⊤` for `n` large enough
  have h_sum : ∑' n, P {ω | σ n (nk n) ω < ⊤} ≠ ∞ :=
    (lt_of_le_of_lt (Summable.tsum_mono CompleteLattice.summable CompleteLattice.summable hnk_small)
      (tsum_geometric_lt_top.2 <| by simp)).ne
  filter_upwards [ae_eventually_notMem h_sum, hτ.tendsto_top] with ω hω hωτ
  refine hωτ.congr' (hω.mono fun n hn ↦ ?_)
  simp only [not_lt_top_iff] at hn
  simp [hn]

/-- Diagonal extraction of localizing sequences: if `τ` and each `σ n` are localizing sequences,
there is a strictly increasing `nk` such that `τ n ⊓ σ n (nk n)` is a pre-localizing sequence.
This is Mathlib's `IsLocalizingSequence.isPrelocalizingSequence_inf_extraction` without the
hypothesis `NoMaxOrder ι`: if `ι` has a greatest element, `⊤` is isolated in `WithTop ι`. The
measure is s-finite: localizing sequences only depend on its null sets, which are those of the
finite measure `P.toFinite`. -/
lemma IsLocalizingSequence.isPrelocalizingSequence_inf_extraction'
    {τ : ℕ → Ω → WithTop ι} {σ : ℕ → ℕ → Ω → WithTop ι}
    (hτ : IsLocalizingSequence 𝓕 τ P) (hσ : ∀ n, IsLocalizingSequence 𝓕 (σ n) P) :
    ∃ nk : ℕ → ℕ, StrictMono nk ∧
      IsPreLocalizingSequence 𝓕 (fun i ω ↦ (τ i ω) ⊓ (σ i (nk i) ω)) P := by
  have h_fin {ρ : ℕ → Ω → WithTop ι} (hρ : IsLocalizingSequence 𝓕 ρ P) :
      IsLocalizingSequence 𝓕 ρ P.toFinite :=
    ⟨⟨hρ.isStoppingTime, by rw [ae_toFinite]; exact hρ.tendsto_top⟩,
      by rw [ae_toFinite]; exact hρ.mono⟩
  obtain ⟨nk, hnk, h⟩ := (h_fin hτ).isPrelocalizingSequence_inf_extraction_of_isFiniteMeasure
    fun n ↦ h_fin (hσ n)
  exact ⟨nk, hnk, h.isStoppingTime, by rw [← ae_toFinite]; exact h.tendsto_top⟩

variable [Zero E]

/-- A stable property holding locally is idempotent. -/
lemma IsStable.locally_locally_iff' [IsRightContinuous 𝓕] (hp : IsStable 𝓕 p) :
    Locally (fun Y ↦ Locally p 𝓕 Y P) 𝓕 X P ↔ Locally p 𝓕 X P := by
  refine ⟨fun hL ↦ ?_, fun hL ↦ ⟨hL.localSeq, hL.isLocalizingSequence_localSeq,
    fun n ↦ .of_prop <| hL.stoppedProcess_localSeq n⟩⟩
  choose τ hτ₁ hτ₂ using hL.stoppedProcess_localSeq
  obtain ⟨nk, hnk, hpre⟩ :=
    hL.isLocalizingSequence_localSeq.isPrelocalizingSequence_inf_extraction' hτ₁
  refine hp.locally_of_isPreLocalizingSequence' hpre <| fun n ↦ ?_
  convert! hτ₂ n (nk n) using 1 with
  ext i ω
  rw [stoppedProcess_indicator_comm', stoppedProcess_indicator_comm',
    stoppedProcess_stoppedProcess, stoppedProcess_indicator_comm']
  simp only [lt_inf_iff, Set.indicator_indicator]
  congr 1
  · ext; grind
  · simp_rw [inf_comm]
    rfl

/-- If `q` is a stable property and `p` implies `q` locally, then `p` locally implies
`q` locally. -/
lemma IsStable.locally_induction' [IsRightContinuous 𝓕]
    (hq : IsStable 𝓕 q) (hpq : ∀ Y, p Y → Locally q 𝓕 Y P) (hpX : Locally p 𝓕 X P) :
    Locally q 𝓕 X P :=
  hq.locally_locally_iff'.1 <| hpX.mono hpq

/-- If `p, q, r` are stable properties and `r` and `p` implies locally `q`, then `r` locally
and `p` locally imply `q` locally. -/
lemma IsStable.locally_induction₂' {r : (ι → Ω → E) → Prop} [IsRightContinuous 𝓕]
    (hrpq : ∀ Y, r Y → p Y → Locally q 𝓕 Y P)
    (hr : IsStable 𝓕 r) (hp : IsStable 𝓕 p) (hq : IsStable 𝓕 q)
    (hrX : Locally r 𝓕 X P) (hpX : Locally p 𝓕 X P) :
    Locally q 𝓕 X P :=
  hq.locally_induction' (p := fun Y ↦ r Y ∧ p Y) (and_imp.2 <| hrpq ·) <|
    (hr.locally_and_iff hp).2 ⟨hrX, hpX⟩

end

end ConditionallyCompleteLinearOrderBot

section cadlag

section LinearOrder

variable [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p : (ι → Ω → E) → Prop}

open Classical in
/-- Given a property on paths which holds almost surely for a stochastic process, we construct a
localizing sequence by setting the stopping time to be ∞ whenever the property holds. -/
noncomputable
def LocalizingSequenceOfProp (X : ι → Ω → E) (p : (ι → E) → Prop) : ℕ → Ω → WithTop ι :=
  Function.const _ <| fun ω ↦ if p (X · ω) then ⊤ else ⊥

omit [OrderBot ι] in
lemma isStoppingTime_ae_const [𝓕.IsComplete P] (τ : Ω → WithTop ι) (c : WithTop ι)
    (hτ : τ =ᵐ[P] Function.const _ c) :
    IsStoppingTime 𝓕 τ := by
  refine IsStoppingTime.congr_ae (μ := P) ?_ hτ
  cases c with
  | top => exact fun i ↦ by simp
  | coe c => exact isStoppingTime_const 𝓕 c

variable [TopologicalSpace ι] [OrderTopology ι]

lemma isLocalizingSequence_localizingSequenceOfProp [𝓕.IsComplete P] {p : (ι → E) → Prop}
    (hpX : ∀ᵐ ω ∂P, p (X · ω)) :
    IsLocalizingSequence 𝓕 (LocalizingSequenceOfProp X p) P where
  isStoppingTime n := by
    refine isStoppingTime_ae_const (P := P) _ ⊤ ?_
    filter_upwards [hpX] with ω hω
    rw [LocalizingSequenceOfProp, Function.const_apply, Function.const_apply, ite_eq_left hω]
  mono := ae_of_all _ <| fun ω i j hij ↦ by simp [LocalizingSequenceOfProp]
  tendsto_top := by
    filter_upwards [hpX] with ω hω
    simp [LocalizingSequenceOfProp, ite_eq_left hω]

end LinearOrder

end cadlag

end ProbabilityTheory
