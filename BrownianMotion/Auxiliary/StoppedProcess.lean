module

public import Mathlib.Probability.Process.Indistinguishable
public import BrownianMotion.StochasticIntegral.Cadlag
public import Mathlib.Probability.Process.Stopping

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Nonempty ι]
  {τ : Ω → WithTop ι} {ω : Ω} {t : ι} {X Y : ι → Ω → E}

section stoppedProcess

variable [LinearOrder ι]

@[simp]
lemma stoppedProcess_of_eq_top (s : ι) (hτ : τ ω = ⊤) :
    stoppedProcess X τ s ω = X s ω := by
  simp [stoppedProcess, hτ]

@[simp]
lemma stoppedProcess_of_eq_coe (s : ι) (hτ : τ ω = t) :
    stoppedProcess X τ s ω = X (min s t) ω := by
  obtain h | h := le_total s t <;> simp [stoppedProcess, hτ, h]

lemma stoppedProcess_congr (h : X ≡ᵐ[P] Y) :
    stoppedProcess X τ ≡ᵐ[P] stoppedProcess Y τ := by
  filter_upwards [h] with ω h t
  simp [stoppedProcess, h]

lemma stoppedProcess_indicator_add [AddZeroClass E] {s : Set Ω} :
    stoppedProcess (fun i ↦ s.indicator ((X + Y) i)) τ
      = stoppedProcess (fun i ↦ s.indicator (X i)) τ
        + stoppedProcess (fun i ↦ s.indicator (Y i)) τ := by
  ext t ω
  by_cases hω : ω ∈ s <;> simp [stoppedProcess, hω]

lemma stoppedProcess_indicator_sub [AddGroup E] {s : Set Ω} :
    stoppedProcess (fun i ↦ s.indicator ((X - Y) i)) τ
      = stoppedProcess (fun i ↦ s.indicator (X i)) τ
        - stoppedProcess (fun i ↦ s.indicator (Y i)) τ := by
  ext t ω
  by_cases hω : ω ∈ s <;> simp [stoppedProcess, hω]

/-- Stopping at `τ` and then at a smaller time `σ` is the same as stopping at `σ`, for the
stopped processes used in the definition of local properties. -/
lemma stoppedProcess_indicator_stoppedProcess_indicator_of_le [OrderBot ι] [Zero E]
    {σ : Ω → WithTop ι} (h : σ ≤ τ) :
    stoppedProcess (fun i ↦ {ω | ⊥ < σ ω}.indicator
        (stoppedProcess (fun i ↦ {ω | ⊥ < τ ω}.indicator (X i)) τ i)) σ
      = stoppedProcess (fun i ↦ {ω | ⊥ < σ ω}.indicator (X i)) σ := by
  simp_rw [stoppedProcess_indicator_comm', stoppedProcess_stoppedProcess_of_le_right h]
  ext t ω
  by_cases hω : ⊥ < σ ω
  · have hω' : ⊥ < τ ω := hω.trans_le (h ω)
    simp [hω, hω']
  · simp [hω]

/-- If a trajectory of a process is monotone, then the corresponding trajectory of the stopped
process is also monotone. -/
lemma _root_.Monotone.stoppedProcess_indicator [Preorder E] [Zero E] (hX : Monotone (X · ω))
    (s : Set Ω) (τ : Ω → WithTop ι) :
    Monotone (stoppedProcess (fun i ↦ s.indicator (X i)) τ · ω) := by
  intro a b hab
  simp only [stoppedProcess_indicator_comm]
  by_cases hω : ω ∈ s
  · simp only [Set.indicator_of_mem hω, stoppedProcess]
    refine hX (WithTop.untopA_mono ?_ (min_le_min_right _ (WithTop.coe_le_coe.2 hab)))
    exact ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  · simp [hω]

section Topology

variable [TopologicalSpace ι] [OrderTopology ι] [TopologicalSpace E]

/-- If a trajectory of a process is continuous, then the corresponding trajectory of the stopped
process is also continuous. -/
lemma _root_.Continuous.stoppedProcess {ω : Ω} (hX : Continuous (X · ω)) (τ : Ω → WithTop ι) :
    Continuous (stoppedProcess X τ · ω) := by
  cases h : τ ω with
  | top => simpa [h]
  | coe t =>
    simp only [h, WithTop.coe_inj, stoppedProcess_of_eq_coe]
    fun_prop

/-- If a trajectory of a process is right-continuous,
then the corresponding trajectory of the stopped process is also right-continuous. -/
lemma _root_.IsRightContinuous.stoppedProcess (hX : IsRightContinuous (X · ω)) (τ : Ω → WithTop ι) :
    IsRightContinuous (stoppedProcess X τ · ω) := by
  cases h : τ ω with
  | top => simpa [h]
  | coe t =>
    simp only [h, WithTop.coe_inj, stoppedProcess_of_eq_coe]
    intro s
    obtain hst | hts := lt_or_ge s t
    · exact hX (min s t) |>.comp (f := (min · t)) (by fun_prop) (by grind [Set.MapsTo])
    · exact (continuous_const (y := X t ω)).continuousWithinAt.congr (by grind) (by grind)

/-- If a trajectory of a process is càdlàg, then the corresponding trajectory of the stopped
process is also càdlàg. -/
lemma _root_.IsCadlag.stoppedProcess (hX : IsCadlag (X · ω)) (τ : Ω → WithTop ι) :
    IsCadlag (stoppedProcess X τ · ω) := by
  cases h : τ ω with
  | top => simpa [h]
  | coe t =>
    refine ⟨hX.isRightContinuous.stoppedProcess τ, fun s ↦ ?_⟩
    simp only [h, WithTop.coe_inj, stoppedProcess_of_eq_coe]
    obtain hst | hts := le_or_gt s t
    · obtain ⟨l, hl⟩ := hX.tendsto_nhdsLT s
      exact ⟨l, hl.congr' (Set.EqOn.eventuallyEq_nhdsWithin fun s hs ↦ by grind)⟩
    · refine ⟨X t ω, tendsto_const_nhds.congr' ?_⟩
      rw [eventuallyEq_nhdsWithin_iff, eventually_nhds_iff]
      exact ⟨Set.Ioi t, by grind, isOpen_Ioi, by grind⟩

end Topology

end stoppedProcess

namespace stoppedValue

@[simp] lemma add [Add E] {u v : ι → Ω → E} {τ : Ω → WithTop ι} :
    stoppedValue (u + v) τ = stoppedValue u τ + stoppedValue v τ := rfl

@[simp] lemma neg [Neg E] {u : ι → Ω → E} {τ : Ω → WithTop ι} :
    stoppedValue (-u) τ = -stoppedValue u τ := rfl

@[simp] lemma sub [Sub E] {u v : ι → Ω → E} {τ : Ω → WithTop ι} :
    stoppedValue (u - v) τ = stoppedValue u τ - stoppedValue v τ := rfl

end stoppedValue

end MeasureTheory

namespace MeasureTheory

/-! ### Stopping a process and killing it where the stopping time is `⊥`

The process `stopIndicator τ X = 1_{τ > ⊥} X^τ` is the stopped process in the definition of
`ProbabilityTheory.Locally`. -/

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
  {τ : Ω → WithTop ι} {X Y : ι → Ω → E}

section Zero

variable [Zero E]

/-- The process `1_{τ > ⊥} X^τ`: the process `X` stopped at `τ` and set to `0` where `τ = ⊥`. -/
noncomputable def stopIndicator (τ : Ω → WithTop ι) (X : ι → Ω → E) : ι → Ω → E :=
  stoppedProcess (fun i ↦ {ω | ⊥ < τ ω}.indicator (X i)) τ

/-- The stopped process in the definition of `ProbabilityTheory.Locally` is `stopIndicator`. -/
lemma stoppedProcess_indicator_eq_stopIndicator (τ : Ω → WithTop ι) (X : ι → Ω → E) :
    stoppedProcess (fun i ↦ {ω | ⊥ < τ ω}.indicator (X i)) τ = stopIndicator τ X := rfl

lemma stopIndicator_apply (τ : Ω → WithTop ι) (X : ι → Ω → E) (t : ι) (ω : Ω) :
    stopIndicator τ X t ω = if ⊥ < τ ω then X (min (t : WithTop ι) (τ ω)).untopA ω else 0 := by
  simp [stopIndicator, stoppedProcess, Set.indicator_apply]

/-- The value of `1_{τ > ⊥} X^τ` at `(t, ω)` depends only on `τ ω` and on the values `X s ω` for
`s ≤ t`. -/
lemma stopIndicator_apply_congr {τ σ : Ω → WithTop ι} {X Y : ι → Ω → E} {t : ι} {ω : Ω}
    (hτσ : τ ω = σ ω) (hXY : ∀ s ≤ t, X s ω = Y s ω) :
    stopIndicator τ X t ω = stopIndicator σ Y t ω := by
  simp only [stopIndicator, stoppedProcess, Set.indicator_apply, Set.mem_ofPred_eq, hτσ]
  split_ifs
  · exact hXY _ (WithTop.untopA_le (min_le_left _ _))
  · rfl

lemma stopIndicator_apply_of_lt {τ : Ω → WithTop ι} {X : ι → Ω → E} {t : ι} {ω : Ω}
    (ht : (t : WithTop ι) < τ ω) : stopIndicator τ X t ω = X t ω := by
  rw [stopIndicator, stoppedProcess_eq_of_le ht.le,
    Set.indicator_of_mem (bot_le.trans_lt ht : ⊥ < τ ω)]

@[simp]
lemma stopIndicator_top (X : ι → Ω → E) : stopIndicator (fun _ ↦ ⊤) X = X := by
  ext t ω
  exact stopIndicator_apply_of_lt (WithTop.coe_lt_top t)

lemma stopIndicator_stopIndicator (σ τ : Ω → WithTop ι) (X : ι → Ω → E) :
    stopIndicator σ (stopIndicator τ X) = stopIndicator (σ ⊓ τ) X := by
  simp_rw [stopIndicator, ← stoppedProcess_indicator_comm', stoppedProcess_stoppedProcess,
    Set.indicator_indicator]
  congr with i ω
  simp [Set.indicator_apply]

lemma stopIndicator_bot_apply (τ : Ω → WithTop ι) (X : ι → Ω → E) (ω : Ω) :
    stopIndicator τ X ⊥ ω = if ⊥ < τ ω then X ⊥ ω else 0 := by
  rw [stopIndicator_apply]
  split_ifs
  · rw [min_eq_left (by simp)]
    rfl
  · rfl

lemma stopIndicator_bot (τ : Ω → WithTop ι) (X : ι → Ω → E) :
    stopIndicator τ X ⊥ = {ω | ⊥ < τ ω}.indicator (X ⊥) := by
  ext ω
  simp [stopIndicator_bot_apply, Set.indicator_apply]

/-- Stopping commutes with the multiplication by the indicator of a set. -/
lemma stopIndicator_indicator (G : Set Ω) :
    stopIndicator τ (fun t ↦ G.indicator (X t)) = fun t ↦ G.indicator (stopIndicator τ X t) := by
  ext t ω
  by_cases hω : ω ∈ G <;> simp [stopIndicator_apply, hω]

/-- The process constant in time equal to `X ⊥`, stopped, is constant equal to the stopped process
at `⊥`. -/
lemma stopIndicator_const_bot :
    stopIndicator τ (fun _ ↦ X ⊥) = fun _ ↦ stopIndicator τ X ⊥ := by
  ext t ω
  rw [stopIndicator_apply, stopIndicator_bot_apply]

/-- Stopping commutes with a pointwise map `g` such that `g 0 = 0`:
`1_{τ > ⊥} (g ∘ X)^τ = g ∘ (1_{τ > ⊥} X^τ)`. -/
lemma stopIndicator_comp {F : Type*} [Zero F] {g : E → F} (hg : g 0 = 0) :
    stopIndicator τ (fun t ω ↦ g (X t ω)) = fun t ω ↦ g (stopIndicator τ X t ω) := by
  ext t ω
  simp only [stopIndicator_apply]
  split_ifs <;> simp [hg]

/-- Stopping commutes with a pointwise operation `f` such that `f 0 0 = 0`:
`1_{τ > ⊥} f(X, Z)^τ = f(1_{τ > ⊥} X^τ, 1_{τ > ⊥} Z^τ)`. -/
lemma stopIndicator_comp₂ {F G : Type*} [Zero F] [Zero G] {f : E → F → G} (hf : f 0 0 = 0)
    (Z : ι → Ω → F) :
    stopIndicator τ (fun t ω ↦ f (X t ω) (Z t ω)) =
      fun t ω ↦ f (stopIndicator τ X t ω) (stopIndicator τ Z t ω) := by
  ext t ω
  simp only [stopIndicator_apply]
  split_ifs <;> simp [hf]

end Zero

lemma stopIndicator_add [AddZeroClass E] :
    stopIndicator τ (X + Y) = stopIndicator τ X + stopIndicator τ Y :=
  stoppedProcess_indicator_add

lemma stopIndicator_sub [AddGroup E] :
    stopIndicator τ (X - Y) = stopIndicator τ X - stopIndicator τ Y :=
  stoppedProcess_indicator_sub

section ENorm

variable [TopologicalSpace E] [ESeminormedAddMonoid E]

lemma enorm_stopIndicator_le_iSup (t : ι) (ω : Ω) :
    ‖stopIndicator τ X t ω‖ₑ ≤ ⨆ s, ‖X s ω‖ₑ := by
  rw [stopIndicator_apply]
  split_ifs
  · exact le_iSup (fun s ↦ ‖X s ω‖ₑ) _
  · simp

lemma enorm_stopIndicator_le_biSup {c : ι} {ω : Ω} (hτ : τ ω ≤ c) (t : ι) :
    ‖stopIndicator τ X t ω‖ₑ ≤ ⨆ s ≤ c, ‖X s ω‖ₑ := by
  rw [stopIndicator_apply]
  split_ifs
  · refine le_iSup₂ (f := fun s _ ↦ ‖X s ω‖ₑ) _ ?_
    rw [WithTop.untopA_le_iff (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _))]
    exact (min_le_right _ _).trans hτ
  · simp

end ENorm

end MeasureTheory
