/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Auxiliary.StoppedProcess
public import BrownianMotion.Choquet.Debut
public import BrownianMotion.StochasticIntegral.LocalizingLeastGE
public import BrownianMotion.StochasticIntegral.LocalMartingale

/-! # Locally integrable, class D, class DL

-/

@[expose] public section

open MeasureTheory Filter Function TopologicalSpace
open scoped ENNReal Topology


/-- Helper Lemma -/
@[simp]
lemma WithTop.untopA_coe {α : Type*} [Nonempty α] {σ : α} :
    (σ : WithTop α).untopA = σ := rfl

namespace MeasureTheory

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → E} {τ : Ω → WithTop ι} {𝓕 : Filtration ι mΩ}

lemma ProgMeasurable.stronglyMeasurable_uncurry_stoppedProcess_const
    (hX : IsStronglyProgressive 𝓕 X) (t : ι) :
    StronglyMeasurable <| uncurry (MeasureTheory.stoppedProcess X (fun _ ↦ t)) := by
  let g : ι × Ω → (Set.Iic t) × Ω := fun p ↦ (⟨min p.1 t, min_le_right p.1 t⟩, p.2)
  have hg_meas : Measurable[_, MeasurableSpace.prod inferInstance (𝓕 t)] g := by
    apply Measurable.prodMk _ (measurable_snd.mono le_rfl (𝓕.le t))
    fun_prop
  exact StronglyMeasurable.comp_measurable (hX t) hg_meas

lemma ProgMeasurable.stronglyMeasurable_uncurry_of_isCountablyGenerated_atTop
    [IsCountablyGenerated (atTop : Filter ι)] (hX : IsStronglyProgressive 𝓕 X) :
    StronglyMeasurable (uncurry X) := by
  rcases exists_seq_monotone_tendsto_atTop_atTop (α := ι) with ⟨t, -, ht_lim⟩
  refine stronglyMeasurable_of_tendsto atTop
    (fun n ↦ stronglyMeasurable_uncurry_stoppedProcess_const hX (t n)) ?_
  rw [tendsto_pi_nhds]
  intro ⟨s, ω⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [ht_lim.eventually (Filter.eventually_ge_atTop s)] with n hn
  simp only [uncurry_apply_pair, MeasureTheory.stoppedProcess]
  rw [← WithTop.coe_min, WithTop.untopA_coe, min_eq_left hn]

private lemma ProgMeasurable.stronglyMeasurable_stoppedValue_stoppedProcess
    [SecondCountableTopology ι] [PseudoMetrizableSpace ι]
    (hX_prog : IsStronglyProgressive 𝓕 X) (hτ : IsStoppingTime 𝓕 τ)
    (σ : {T | IsStoppingTime 𝓕 T ∧ ∀ ω, T ω ≠ ⊤}) :
    StronglyMeasurable (stoppedValue
      (MeasureTheory.stoppedProcess (fun i ↦ {ω | ⊥ < τ ω}.indicator (X i)) τ) σ.val) := by
  have hY_prog := ProbabilityTheory.isStable_isStronglyProgressive X hX_prog τ hτ
  have hY_sm := ProgMeasurable.stronglyMeasurable_uncurry_of_isCountablyGenerated_atTop hY_prog
  let idx_map : Ω → ι := fun ω ↦ (σ.val ω).untop (σ.property.2 ω)
  have h_idx_meas : Measurable[mΩ] idx_map := by
    have h_emb : MeasurableEmbedding (fun x : ι ↦ (x : WithTop ι)) := by
      apply Topology.IsEmbedding.measurableEmbedding WithTop.isEmbedding_coe
      rw [WithTop.range_coe]
      exact IsOpen.measurableSet isOpen_Iio
    apply (MeasurableEmbedding.measurable_comp_iff h_emb).mp
    convert IsStoppingTime.measurable' (m := mΩ) σ.property.1
    ext
    simp [idx_map]
  convert (hY_sm.comp_measurable (h_idx_meas.prodMk measurable_id))
  ext ω
  simp only [stoppedValue, uncurry, Function.comp_apply]
  congr 2
  rw [WithTop.untopA_eq_untop]

end MeasureTheory

namespace ProbabilityTheory

variable {ι Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → E}

/-- The condition that the running supremum process `(t, ω) ↦ sup_{s ≤ t} ‖X s ω‖` is strongly
measurable as a function on the product. -/
def HasStronglyMeasurableSupProcess [LinearOrder ι] [MeasurableSpace ι] (X : ι → Ω → E) : Prop :=
  (StronglyMeasurable (fun (tω : ι × Ω) ↦ ⨆ s ≤ tω.1, ‖X s tω.2‖ₑ))

lemma hasStronglyMeasurableSupProcess_const [LinearOrder ι] [MeasurableSpace ι] (c : E) :
    HasStronglyMeasurableSupProcess (fun _ _ ↦ c : ι → Ω → E) (mΩ := mΩ) := by
  have h_sup (t : ι) : ⨆ s ≤ t, ‖c‖ₑ = ‖c‖ₑ := biSup_const (s := Set.Iic t) ⟨t, le_rfl⟩
  simp only [HasStronglyMeasurableSupProcess, h_sup]
  exact stronglyMeasurable_const

/-- A stochastic process has integrable supremum if the function `(t, ω) ↦ sup_{s ≤ t} ‖X s ω‖`
is strongly measurable and if for all `t`, the random variable `ω ↦ sup_{s ≤ t} ‖X s ω‖`
is integrable. -/
def HasIntegrableSup [LinearOrder ι] [MeasurableSpace ι] (X : ι → Ω → E)
    (P : Measure Ω := by volume_tac) : Prop :=
  HasStronglyMeasurableSupProcess (mΩ:= mΩ) X ∧ ∀ t, Integrable (fun ω ↦ ⨆ s ≤ t, ‖X s ω‖ₑ) P

lemma hasIntegrableSup_const [LinearOrder ι] [MeasurableSpace ι] [IsFiniteMeasure P] (c : E) :
    HasIntegrableSup (fun _ _ ↦ c : ι → Ω → E) (mΩ := mΩ) (P := P) := by
  simp only [HasIntegrableSup, hasStronglyMeasurableSupProcess_const c, true_and]
  intro t
  have h_sup : ⨆ s ≤ t, ‖c‖ₑ = ‖c‖ₑ := biSup_const (s := Set.Iic t) ⟨t, le_rfl⟩
  simp only [h_sup]
  exact (integrable_const c).eNorm

/-- A jointly measurable, nonnegative real process with monotone paths and integrable values has
integrable supremum. -/
lemma hasIntegrableSup_of_monotone [LinearOrder ι] [MeasurableSpace ι] {X : ι → Ω → ℝ}
    (hX_meas : StronglyMeasurable (Function.uncurry X)) (hX_mono : ∀ ω, Monotone (X · ω))
    (hX_nonneg : 0 ≤ X) (hX_int : ∀ t, Integrable (X t) P) :
    HasIntegrableSup X P := by
  have h_sup (t : ι) (ω : Ω) : ⨆ s ≤ t, ‖X s ω‖ₑ = ‖X t ω‖ₑ := by
    refine le_antisymm (iSup₂_le fun s hs ↦ ?_) (le_iSup₂ (f := fun s _ ↦ ‖X s ω‖ₑ) t le_rfl)
    rw [Real.eNorm_of_nonneg (hX_nonneg s ω), Real.eNorm_of_nonneg (hX_nonneg t ω)]
    exact ENNReal.ofReal_le_ofReal (hX_mono ω hs)
  refine ⟨?_, fun t ↦ ?_⟩
  · simp only [HasStronglyMeasurableSupProcess, h_sup]
    exact hX_meas.eNorm.stronglyMeasurable
  · simp only [h_sup]
    exact (hX_int t).eNorm

/-- A stochastic process has locally integrable supremum if it satisfies locally the property that
for all `t`, the random variable `ω ↦ sup_{s ≤ t} ‖X s ω‖` is integrable. -/
def HasLocallyIntegrableSup [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [MeasurableSpace ι]
    (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω := by volume_tac) : Prop :=
  Locally (HasIntegrableSup · P) 𝓕 X P

lemma hasLocallyIntegrableSup_const [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
    [OrderTopology ι] [MeasurableSpace ι] [IsFiniteMeasure P] (c : E) (𝓕 : Filtration ι mΩ) :
    HasLocallyIntegrableSup (fun _ _ ↦ c : ι → Ω → E) 𝓕 P :=
  Locally.of_prop (hasIntegrableSup_const c)

section Defs

variable [Preorder ι] [Nonempty ι] [MeasurableSpace ι]

/-- A stochastic process $(X_t)$ is of class D (or in the Doob-Meyer class) if it is adapted
and the set $\{X_\tau \mid \tau \text{ is a finite stopping time}\}$ is uniformly integrable. -/
structure ClassD (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) : Prop where
  isStronglyProgressive : IsStronglyProgressive 𝓕 X
  uniformIntegrable : UniformIntegrable
    (fun (τ : {T : Ω → WithTop ι | IsStoppingTime 𝓕 T ∧ ∀ ω, T ω ≠ ⊤}) ↦ stoppedValue X τ.val) 1 P

lemma ClassD.add {𝓕 : Filtration ι mΩ} {X Y : ι → Ω → E}
    (hX : ClassD X 𝓕 P) (hY : ClassD Y 𝓕 P) :
    ClassD (X + Y) 𝓕 P :=
  ⟨hX.isStronglyProgressive.add hY.isStronglyProgressive,
    hX.uniformIntegrable.add le_rfl hY.uniformIntegrable⟩

lemma ClassD.neg {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} (hX : ClassD X 𝓕 P) :
    ClassD (-X) 𝓕 P :=
  ⟨hX.isStronglyProgressive.neg, hX.uniformIntegrable.neg⟩

lemma ClassD.sub {𝓕 : Filtration ι mΩ} {X Y : ι → Ω → E}
    (hX : ClassD X 𝓕 P) (hY : ClassD Y 𝓕 P) :
    ClassD (X - Y) 𝓕 P :=
  ⟨hX.isStronglyProgressive.sub hY.isStronglyProgressive,
    hX.uniformIntegrable.sub le_rfl hY.uniformIntegrable⟩

/-- A stochastic process $(X_t)$ is of class DL if it is adapted and for all $t$, the set
$\{X_\tau \mid \tau \text{ is a stopping time with } \tau \le t\}$ is uniformly integrable. -/
structure ClassDL (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) : Prop where
  isStronglyProgressive : IsStronglyProgressive 𝓕 X
  uniformIntegrable (t : ι) : UniformIntegrable
    (fun (τ : {T : Ω → WithTop ι | IsStoppingTime 𝓕 T ∧ ∀ ω, T ω ≤ t}) ↦ stoppedValue X τ.val) 1 P

/-- Class D implies Class DL. -/
lemma ClassD.classDL {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} (hX : ClassD X 𝓕 P) :
    ClassDL X 𝓕 P := by
  let f (t : ι) : {T | IsStoppingTime 𝓕 T ∧ ∀ (ω : Ω), T ω ≤ t} →
      {T | IsStoppingTime 𝓕 T ∧ ∀ (ω : Ω), T ω ≠ ⊤} :=
    fun τ => ⟨τ, τ.property.1, fun ω => ne_of_lt
      (lt_of_le_of_lt (τ.property.2 ω) (WithTop.coe_lt_top t))⟩
  exact ⟨hX.isStronglyProgressive, fun t => hX.uniformIntegrable.comp (f t)⟩

end Defs

section LinearOrder

variable [LinearOrder ι] {𝓕 : Filtration ι mΩ}

section RightContinuous

lemma _root_.Function.IsRightContinuous.norm {ι E : Type*} [TopologicalSpace ι] [PartialOrder ι]
    [SeminormedAddCommGroup E] {X : ι → E} (hX : IsRightContinuous X) :
    IsRightContinuous (fun t ↦ ‖X t‖) := by
  intro t
  have hXt := hX t
  fun_prop

variable [OrderBot ι] [MeasurableSpace ι]

lemma ClassD.uniformIntegrable' (hX : ClassD X 𝓕 P) : UniformIntegrable X 1 P := by
  let S := {T | IsStoppingTime 𝓕 T ∧ ∀ ω, T ω ≠ ⊤}
  have hstX_UI : UniformIntegrable (fun (T : S) ↦ stoppedValue X T) 1 P := hX.uniformIntegrable
  let f (t : ι) : S := ⟨fun ω ↦ t, ⟨isStoppingTime_const 𝓕 t, by simp⟩⟩
  exact hstX_UI.comp f

variable [TopologicalSpace ι] [SecondCountableTopology ι] [OrderTopology ι]

lemma classDL_iff_norm [BorelSpace ι] (hX : IsStronglyProgressive 𝓕 X) :
    ClassDL X 𝓕 P ↔ ClassDL (fun t ω ↦ ‖X t ω‖) 𝓕 P := by
  refine ⟨fun h ↦ ⟨h.isStronglyProgressive.norm, ?_⟩, fun h ↦ ⟨hX, ?_⟩⟩
  · simp_rw [stoppedValue_norm]
    intro t
    rw [← uniformIntegrable_iff_norm]
    · exact h.uniformIntegrable t
    · intro τ
      exact ((stronglyMeasurable_stoppedValue_of_le hX τ.property.1 τ.property.2).mono
        (𝓕.le' t)).aestronglyMeasurable
  · intro t
    rw [uniformIntegrable_iff_norm]
    · exact h.uniformIntegrable t
    · intro τ
      exact ((stronglyMeasurable_stoppedValue_of_le hX τ.property.1 τ.property.2).mono
        (𝓕.le' t)).aestronglyMeasurable

/-- If `{stoppedValue X T : T is a bounded stopping time}` is uniformly integrable, then `X` is
of class D. -/
lemma classD_of_uniformIntegrable_bounded_stoppingTime
    (hX : UniformIntegrable (fun T : {T | IsStoppingTime 𝓕 T ∧ ∃ t : ι, ∀ ω, T ω ≤ t}
      ↦ stoppedValue X T) 1 P) (hm : IsStronglyProgressive 𝓕 X) :
    ClassD X 𝓕 P := by
  have (T : {T | IsStoppingTime 𝓕 T ∧ ∀ ω, T ω ≠ ⊤}) :
      ∃ N : ℕ → {T | IsStoppingTime 𝓕 T ∧ ∃ t : ι, ∀ ω, T ω ≤ t},
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ stoppedValue X (N n).val ω) atTop (𝓝 (stoppedValue X T.val ω)) := by
    obtain ⟨v, hv⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
    refine ⟨fun n => ⟨(fun ω => v n) ⊓ T.val, ⟨IsStoppingTime.min ?_ T.property.1, ?_⟩⟩, ?_⟩
    · exact (isStoppingTime_const 𝓕 (v n))
    · exact ⟨v n, fun ω => by simp⟩
    · filter_upwards with ω
      simp_all only [tendsto_atTop_atTop, tendsto_atTop_nhds]
      intro U hU _
      obtain ⟨N, hN⟩ := hv.2 (T.val ω).untopA
      refine ⟨N, fun n hn => ?_⟩
      have : (T.val ω).untopA = T.val ω := by simp [WithTop.untopA_eq_untop (T.property.2 ω)]
      rw [stoppedValue, Pi.inf_apply, ← this, ← WithTop.coe_min (v n) (T.val ω).untopA,
        min_eq_right (hN n hn)]
      exact hU
  exact ⟨hm, (hX.uniformIntegrable_of_ae_tendsto _).comp
    (fun T : {T | IsStoppingTime 𝓕 T ∧ ∀ ω, T ω ≠ ⊤} => ⟨stoppedValue X T.val, this T⟩)⟩

lemma classD_iff_norm [BorelSpace ι] (hX : IsStronglyProgressive 𝓕 X) :
    ClassD X 𝓕 P ↔ ClassD (fun t ω ↦ ‖X t ω‖) 𝓕 P := by
  let V := {T | IsStoppingTime 𝓕 T ∧ ∃ t : ι, ∀ ω, T ω ≤ t}
  let S := {T | IsStoppingTime 𝓕 T ∧ ∀ ω, T ω ≠ ⊤}
  let STbounded_neq_infinite (t : V) : S := ⟨t.val, ⟨t.property.1, fun ω ↦
    let ⟨c, hc⟩ := t.property.2; ne_top_of_le_ne_top WithTop.coe_ne_top (hc ω)⟩⟩
  let Y := fun t ω ↦ ‖X t ω‖
  refine ⟨fun h ↦ classD_of_uniformIntegrable_bounded_stoppingTime ?_ hX.norm,
    fun h ↦ classD_of_uniformIntegrable_bounded_stoppingTime ?_ hX⟩
  · simp_rw [stoppedValue_norm]
    rw [← uniformIntegrable_iff_norm]
    · exact h.uniformIntegrable.comp STbounded_neq_infinite
    · intro τ
      obtain ⟨t, ht⟩ := τ.property.2
      exact ((stronglyMeasurable_stoppedValue_of_le hX τ.property.1 ht).mono
        (𝓕.le' t)).aestronglyMeasurable
  · rw [uniformIntegrable_iff_norm]
    · have h_unif := h.uniformIntegrable
      simp_rw [stoppedValue_norm] at h_unif
      exact h_unif.comp STbounded_neq_infinite
    · intro τ
      obtain ⟨t, ht⟩ := τ.property.2
      exact ((stronglyMeasurable_stoppedValue_of_le hX τ.property.1 ht).mono
        (𝓕.le' t)).aestronglyMeasurable

variable [NormedSpace ℝ E] [CompleteSpace E]

section Order

variable [PseudoMetrizableSpace ι] [BorelSpace ι] [Lattice E]
  [HasSolidNorm E] [IsOrderedAddMonoid E] [IsFiniteMeasure P] [Approximable 𝓕 P]

/-- For a nonnegative right-continuous submartingale `X` with values in a Banach lattice and a
stopping time `T` which is almost surely bounded by `t`, the norm of `X T` is at most the
conditional expectation of the norm of `X t` with respect to the σ-algebra of `T`. This is the
optional sampling theorem for the real submartingale `‖X‖`. -/
lemma _root_.MeasureTheory.Submartingale.norm_stoppedValue_ae_le_condExp
    (hX1 : Submartingale X 𝓕 P) (hX2 : ∀ ω, IsRightContinuous (X · ω)) (hX3 : 0 ≤ X)
    {T : Ω → WithTop ι} (hT : IsStoppingTime 𝓕 T) {t : ι} (hTt : ∀ᵐ ω ∂P, T ω ≤ t) :
    (fun ω ↦ ‖stoppedValue X T ω‖) ≤ᵐ[P] P[fun ω ↦ ‖X t ω‖ | hT.measurableSpace] := by
  have h := (hX1.norm_of_nonneg hX3).stoppedValue_min_ae_le_condExp 𝓕 (fun ω t ↦ (hX2 ω t).norm)
    (ae_of_all _ fun _ ↦ le_rfl) hT (isStoppingTime_const 𝓕 t)
  rw [stoppedValue_const] at h
  refine EventuallyLE.trans (EventuallyEq.le ?_) h
  filter_upwards [hTt] with ω hω
  simp [stoppedValue, inf_eq_right.2 hω]

/-- A nonnegative right-continuous submartingale is of class DL. -/
lemma _root_.MeasureTheory.Submartingale.classDL
    (hX1 : Submartingale X 𝓕 P) (hX2 : ∀ ω, IsRightContinuous (X · ω))
    (hX3 : 0 ≤ X) : ClassDL X 𝓕 P := by
  refine ⟨StronglyAdapted.isStronglyProgressive_of_rightContinuous hX1.1 hX2, fun t => ?_⟩
  -- the values of `X` at the stopping times `T ≤ t` are dominated by `P[‖X t‖ | 𝓕 T]`
  have := (hX1.2.2 t).norm.uniformIntegrable_condExp' (fun T :
    {T | IsStoppingTime 𝓕 T ∧ ∀ (ω : Ω), T ω ≤ t} => IsStoppingTime.measurableSpace_le T.property.1)
  refine uniformIntegrable_of_dominated this (fun T => ?_) (fun T => ⟨T, ?_⟩)
  · exact ((stronglyMeasurable_stoppedValue_of_le (hX1.1.isStronglyProgressive_of_rightContinuous
      hX2) T.property.1 T.property.2).mono (𝓕.le' t)).aestronglyMeasurable
  · filter_upwards [hX1.norm_stoppedValue_ae_le_condExp hX2 hX3 T.property.1
      (ae_of_all _ T.property.2)]
      with ω hω
    exact hω.trans (Real.le_norm_self _)

/-- The values at bounded stopping times of a nonnegative right-continuous submartingale which is
uniformly integrable are uniformly integrable. -/
lemma _root_.MeasureTheory.Submartingale.uniformIntegrable_bounded_stoppingTime
    (hX1 : Submartingale X 𝓕 P) (hX2 : ∀ ω, IsRightContinuous (X · ω)) (hX3 : 0 ≤ X)
    (hX4 : UniformIntegrable X 1 P) :
    UniformIntegrable (fun T : {T | IsStoppingTime 𝓕 T ∧ ∃ t : ι, ∀ ω, T ω ≤ t}
      ↦ stoppedValue X T) 1 P := by
  -- the value of `X` at a stopping time `T ≤ t` is dominated by `P[‖X t‖ | 𝓕 T]`
  have hcond := hX4.norm.condExp' (fun T : {T | IsStoppingTime 𝓕 T ∧ ∃ t : ι, ∀ ω, T ω ≤ t} =>
      IsStoppingTime.measurableSpace_le T.property.1)
  refine uniformIntegrable_of_dominated hcond (fun ⟨T, hT, ⟨t, ht⟩⟩ => ?_)
    (fun ⟨T, hT, ⟨t, ht⟩⟩ => ⟨⟨t, ⟨T, hT, ⟨t, ht⟩⟩⟩, ?_⟩)
  · exact ((stronglyMeasurable_stoppedValue_of_le
      (hX1.1.isStronglyProgressive_of_rightContinuous hX2) hT ht).mono
        (𝓕.le' t)).aestronglyMeasurable
  · filter_upwards [hX1.norm_stoppedValue_ae_le_condExp hX2 hX3 hT (ae_of_all _ ht)] with ω hω
    exact hω.trans (Real.le_norm_self _)

/-- A nonnegative right-continuous submartingale is of class D iff it is uniformly integrable. -/
lemma _root_.MeasureTheory.Submartingale.classD_iff_uniformIntegrable
    (hX1 : Submartingale X 𝓕 P) (hX2 : ∀ ω, IsRightContinuous (X · ω)) (hX3 : 0 ≤ X) :
    ClassD X 𝓕 P ↔ UniformIntegrable X 1 P := by
  refine ⟨fun hp ↦ hp.uniformIntegrable', fun hq ↦ ?_⟩
  refine classD_of_uniformIntegrable_bounded_stoppingTime ?_ ?_
  · exact hX1.uniformIntegrable_bounded_stoppingTime hX2 hX3 hq
  · exact hX1.1.isStronglyProgressive_of_rightContinuous hX2

end Order

/-- A martingale with right-continuous paths is of class DL. -/
lemma _root_.MeasureTheory.Martingale.classDL [PseudoMetrizableSpace ι] [BorelSpace ι]
    [IsFiniteMeasure P] [Approximable 𝓕 P]
    (hX1 : Martingale X 𝓕 P) (hX2 : ∀ ω, IsRightContinuous (X · ω)) :
    ClassDL X 𝓕 P := by
  rw [classDL_iff_norm (hX1.stronglyAdapted.isStronglyProgressive_of_rightContinuous hX2)]
  let Y := fun t ω ↦ ‖X t ω‖
  have hY_sub : Submartingale Y 𝓕 P := hX1.submartingale_convex_comp
    (convexOn_norm convex_univ) continuous_norm
    (fun t ↦ (hX1.integrable t).norm)
  have hY_cont : ∀ ω, IsRightContinuous (Y · ω) := fun ω t ↦ (hX2 ω t).norm
  have hY_nonneg : 0 ≤ Y := fun t ω ↦ norm_nonneg _
  exact hY_sub.classDL hY_cont hY_nonneg

/-- A martingale with right-continuous paths is of class D iff it is uniformly integrable. -/
lemma _root_.MeasureTheory.Martingale.classD_iff_uniformIntegrable
    [PseudoMetrizableSpace ι] [BorelSpace ι] [IsFiniteMeasure P] [Approximable 𝓕 P]
    (hX1 : Martingale X 𝓕 P) (hX2 : ∀ ω, IsRightContinuous (X · ω)) :
    ClassD X 𝓕 P ↔ UniformIntegrable X 1 P := by
  rw [classD_iff_norm, uniformIntegrable_iff_norm, Submartingale.classD_iff_uniformIntegrable]
  · exact hX1.submartingale_norm
  · exact fun ω ↦ (hX2 ω).norm
  · intro t ω; positivity
  · exact fun t ↦ (hX1.stronglyAdapted t).aestronglyMeasurable.mono (𝓕.le' t)
  · exact hX1.stronglyAdapted.isStronglyProgressive_of_rightContinuous hX2

end RightContinuous

section ClassDClassDL

/-- If the index type has a top element, then class DL implies class D. -/
lemma ClassDL.classD {ι : Type*} [Preorder ι] {X : ι → Ω → E} {𝓕 : Filtration ι mΩ}
    [OrderTop ι] [MeasurableSpace ι]
    (hX : ClassDL X 𝓕 P) :
    ClassD X 𝓕 P := by
  let A := {T : Ω → WithTop ι | IsStoppingTime 𝓕 T ∧ ∀ ω, T ω ≠ ⊤}
  let B := {T : Ω → WithTop ι | IsStoppingTime 𝓕 T ∧ ∀ ω, T ω ≤ (⊤ : ι)}
  let f : A → B := fun T => ⟨T, ⟨T.property.1, fun ω => ?_⟩⟩
  · have : (fun T : A ↦ stoppedValue X T.val) = (fun T ↦ stoppedValue X T.val) ∘ f := by
      ext; simp [f]
    refine ⟨hX.isStronglyProgressive, ?_⟩
    rw [this]
    exact UniformIntegrable.comp (hX.uniformIntegrable (⊤ : ι)) f
  · have := T.property.2 ω
    simp only [ne_eq, WithTop.ne_top_iff_exists] at this
    obtain ⟨a, ha⟩ := this
    exact ha ▸ WithTop.coe_le_coe.mpr (le_top (a := a))

variable [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  {τ : Ω → WithTop ι}

/-- The class of processes that are jointly measurable is stable. -/
lemma isStable_stronglyMeasurable_uncurry [SecondCountableTopology ι] :
    IsStable 𝓕 (fun (X : ι → Ω → E) ↦ StronglyMeasurable (uncurry X)) := by
  intro X hX τ hτ
  let M : ι × Ω → ι × Ω := fun p ↦ ((min ↑p.1 (τ p.2)).untopA, p.2)
  have hM : Measurable M := (WithTop.measurable_coe.comp measurable_fst).min
    (hτ.measurable'.comp measurable_snd) |>.untopA.prodMk measurable_snd
  have h_eq : uncurry (stoppedProcess (fun i ↦ {ω | ⊥ < τ ω}.indicator (X i)) τ) =
      {p | ⊥ < τ p.2}.indicator (uncurry X ∘ M) := by
    ext ⟨t, ω⟩
    simp [stoppedProcess, Set.indicator_apply, M]
  rw [h_eq]
  exact StronglyMeasurable.indicator (hX.comp_measurable hM)
    (measurableSet_lt measurable_const (hτ.measurable'.comp measurable_snd))

omit [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] in
private lemma stoppedValue_stoppedProcess_dominated_le (X : ι → Ω → E) (hτ : IsStoppingTime 𝓕 τ)
    (σ : {T | IsStoppingTime 𝓕 T ∧ ∀ ω, T ω ≠ ⊤}) :
    ∃ ρ : {T | IsStoppingTime 𝓕 T ∧ ∀ ω, T ω ≠ ⊤},
      ρ.val ≤ σ.val ∧
      ∀ᵐ ω ∂P, ‖stoppedValue (stoppedProcess (fun i ↦ {ω | ⊥ < τ ω}.indicator (X i)) τ) σ.val ω‖ ≤
        ‖stoppedValue X ρ.val ω‖ := by
  let ρ_val := σ.val ⊓ τ
  have h_ρ_stop : IsStoppingTime 𝓕 ρ_val := IsStoppingTime.min σ.property.1 hτ
  have h_ρ_finite : ∀ ω, ρ_val ω ≠ ⊤ :=
    fun ω ↦ ne_of_lt (lt_of_le_of_lt inf_le_left (lt_top_iff_ne_top.mpr (σ.property.2 ω)))
  refine ⟨⟨ρ_val, h_ρ_stop, h_ρ_finite⟩, fun ω ↦ inf_le_left, ?_⟩
  filter_upwards with ω
  simp only [stoppedValue, stoppedProcess, Set.indicator, Set.mem_ofPred_eq, ρ_val]
  split_ifs with h_bot
  · apply le_of_eq
    congr
    rw [WithTop.untopA_eq_untop, WithTop.coe_untop]
    exact σ.prop.2 ω
  · simp only [norm_zero]; exact norm_nonneg _

/-- If the filtration satisfies the usual conditions, every progressively measurable process
has a strongly measurable sup process. -/
lemma _root_.MeasureTheory.IsStronglyProgressive.hasStronglyMeasurableSupProcess {ι : Type*}
    [MeasurableSpace ι] [ConditionallyCompleteLinearOrder ι]
    [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] [PolishSpace ι] [BorelSpace ι]
    {X : ι → Ω → E} (P : Measure Ω) [IsFiniteMeasure P]
    {𝓕 : Filtration ι mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    (hX_prog : IsStronglyProgressive 𝓕 X) :
    HasStronglyMeasurableSupProcess (mΩ := mΩ) X := by
  refine Measurable.stronglyMeasurable ?_ -- todo: change the def to use measurable
  refine measurable_of_Ioi fun a ↦ ?_
  by_cases ha_top : a = ⊤
  · simp [ha_top]
  let τ a := leastGT (fun t ω ↦ ‖X t ω‖) a
  have hτ a : IsStoppingTime 𝓕 (τ a) := hX_prog.norm.isStoppingTime_leastGT P _
  have : ((fun tω : ι × Ω ↦ ⨆ s ≤ tω.1, ‖X s tω.2‖ₑ) ⁻¹' Set.Ioi a)
      = {tω | τ a.toReal tω.2 < tω.1} ∪ {tω | a < ‖X tω.1 tω.2‖ₑ} := by
    calc ((fun tω : ι × Ω ↦ ⨆ s ≤ tω.1, ‖X s tω.2‖ₑ) ⁻¹' Set.Ioi a)
    _ = {tω | ∃ s ≤ tω.1, a < ‖X s tω.2‖ₑ} := by ext ⟨t, ω⟩; simp [lt_iSup_iff]
    _ = {tω | ∃ s < tω.1, a < ‖X s tω.2‖ₑ} ∪ {tω | a < ‖X tω.1 tω.2‖ₑ} := by ext; simp; grind
    _ = {tω | τ a.toReal tω.2 < tω.1} ∪ {tω | a < ‖X tω.1 tω.2‖ₑ} := by
      ext ⟨t, ω⟩
      simp only [Set.mem_union, Set.mem_ofPred_eq, τ]
      rw [leastGT_lt_iff]
      simp_rw [← toReal_eNorm, ENNReal.toReal_lt_toReal ha_top eNorm_ne_top]
  rw [this]
  refine (measurableSet_lt ?_ (by fun_prop)).union ?_
  · exact (hτ a.toReal).measurable'.comp measurable_snd
  · refine (measurableSet_Ioi (a := a)).preimage ?_
    suffices Measurable (fun tω : ι × Ω ↦ ‖X tω.1 tω.2‖) by
      simp_rw [← ofReal_norm]
      fun_prop
    refine StronglyMeasurable.measurable ?_
    exact ProgMeasurable.stronglyMeasurable_uncurry_of_isCountablyGenerated_atTop hX_prog.norm

lemma isStable_hasStronglyMeasurableSupProcess [SecondCountableTopology ι] :
    IsStable 𝓕 (HasStronglyMeasurableSupProcess (E := E) (mΩ := mΩ) ·) := by
  intro X hX τ hτ
  unfold HasStronglyMeasurableSupProcess at hX ⊢
  let M : ι × Ω → ι × Ω := fun p ↦ ((min ↑p.1 (τ p.2)).untopA, p.2)
  have hM : Measurable M := (WithTop.measurable_coe.comp measurable_fst).min
      (hτ.measurable'.comp measurable_snd) |>.untopA.prodMk measurable_snd
  have key_eq : (fun p : ι × Ω ↦ ⨆ s ≤ p.1, ‖stoppedProcess
          (fun i ↦ {ω | ⊥ < τ ω}.indicator (X i)) τ s p.2‖ₑ) =
      {p | ⊥ < τ p.2}.indicator (fun p ↦ ⨆ s ≤ (M p).1, ‖X s (M p).2‖ₑ) := by
    ext ⟨t, ω⟩; simp only [M, stoppedProcess, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs with h
    swap; · simp
    apply le_antisymm
    · refine iSup₂_le fun s hst ↦ ?_
      apply le_iSup₂_of_le (min ↑s (τ ω)).untopA ?_
      · exact le_rfl
      · refine WithTop.untopA_mono (by simp) ?_
        gcongr
    · refine iSup₂_le fun u hu ↦ ?_
      rw [WithTop.le_untopA_iff (by simp)] at hu
      · apply le_iSup₂_of_le (α := ℝ≥0∞) u ?_
        · rw [min_eq_left]
          · exact le_rfl
          · exact le_trans hu (min_le_right _ _)
        · exact WithTop.coe_le_coe.mp (le_trans hu (min_le_left _ _))
  rw [key_eq]
  exact StronglyMeasurable.indicator (hX.comp_measurable hM)
    (measurableSet_lt measurable_const (hτ.measurable'.comp measurable_snd))

/-- The class of processes with integrable supremum is stable. -/
lemma isStable_hasIntegrableSup [SecondCountableTopology ι] :
    IsStable 𝓕 (HasIntegrableSup (E := E) · P) := by
  refine fun X hX τ hτ ↦ ⟨isStable_hasStronglyMeasurableSupProcess X hX.1 τ hτ, ?_⟩
  refine fun t ↦ ⟨(isStable_hasStronglyMeasurableSupProcess X hX.1 τ hτ).comp_measurable
      (measurable_const.prodMk measurable_id) |>.aestronglyMeasurable, ?_⟩
  have h_bound := (hX.2 t).hasFiniteIntegral
  simp_rw [hasFiniteIntegral_def, eNorm_eq_self] at h_bound ⊢
  refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) h_bound
  apply iSup₂_le
  intro s hs
  simp only [stoppedProcess, Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs with h_bot
  · refine le_iSup₂_of_le (min ↑s (τ ω)).untopA ?_ le_rfl
    · rw [WithTop.untopA_le_iff]
      · exact le_trans (min_le_left _ _) (WithTop.coe_le_coe.mpr hs)
      · exact ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  · simp

/-- The class of processes with locally integrable supremum is stable. -/
lemma isStable_hasLocallyIntegrableSup [SecondCountableTopology ι] :
    IsStable 𝓕 (HasLocallyIntegrableSup (E := E) · 𝓕 P) :=
  isStable_hasIntegrableSup.locally

/-- The Class D is stable. -/
lemma isStable_classD [PseudoMetrizableSpace ι] [SecondCountableTopology ι] :
    IsStable 𝓕 (ClassD (E := E) · 𝓕 P) := by
  refine fun X ⟨hX_prog, hUI_X⟩ τ hτ ↦ ⟨isStable_isStronglyProgressive X hX_prog τ hτ, ?_⟩
  refine uniformIntegrable_of_dominated hUI_X
    (fun _ ↦ (ProgMeasurable.stronglyMeasurable_stoppedValue_stoppedProcess hX_prog hτ
      _).aestronglyMeasurable) fun σ ↦ ?_
  rcases stoppedValue_stoppedProcess_dominated_le X hτ σ with ⟨rho, _, h_dom⟩
  exact ⟨rho, h_dom⟩

/-- The Class DL is stable. -/
lemma isStable_classDL [SecondCountableTopology ι] [PseudoMetrizableSpace ι] :
    IsStable 𝓕 (ClassDL (E := E) · 𝓕 P) := by
  refine fun X ⟨hX_prog, hUI_X⟩ τ hτ ↦ ⟨isStable_isStronglyProgressive X hX_prog τ hτ, fun t ↦ ?_⟩
  let embed : {T | IsStoppingTime 𝓕 T ∧ ∀ ω, T ω ≤ t} →
              {T | IsStoppingTime 𝓕 T ∧ ∀ ω, T ω ≠ ⊤} :=
    fun σ ↦ ⟨σ.val, σ.property.1, fun ω ↦ ne_top_of_le_ne_top WithTop.coe_ne_top (σ.property.2 ω)⟩
  refine uniformIntegrable_of_dominated (hUI_X t) (fun σ ↦ ?_) (fun σ ↦ ?_)
  · exact (ProgMeasurable.stronglyMeasurable_stoppedValue_stoppedProcess hX_prog hτ
      (embed σ)).aestronglyMeasurable
  · rcases stoppedValue_stoppedProcess_dominated_le X hτ (embed σ) with ⟨rho, h_le_sigma, h_dom⟩
    let rho_bounded : {T | IsStoppingTime 𝓕 T ∧ ∀ ω, T ω ≤ ↑t} :=
      ⟨rho.val, rho.property.1, fun ω ↦ le_trans (h_le_sigma ω) (σ.property.2 ω)⟩
    exact ⟨rho_bounded, h_dom⟩

omit [OrderBot ι] in
lemma _root_.MeasureTheory.Integrable.classDL [Nonempty ι] [SecondCountableTopology ι]
    (hX1 : IsStronglyProgressive 𝓕 X) (hX2 : ∀ t, Integrable (fun ω ↦ ⨆ s ≤ t, ‖X s ω‖ₑ) P) :
    ClassDL X 𝓕 P := by
  refine ⟨hX1, fun t ↦ ?_⟩
  let supX_t : Ω → ℝ≥0∞ := fun ω ↦ ⨆ s ≤ t, ‖X s ω‖ₑ
  have hY : MemLp supX_t 1 P := memLp_one_iff_integrable.mpr (hX2 t)
  -- measurability of each stopped value
  have mX (τ : {T | IsStoppingTime 𝓕 T ∧ ∀ ω, T ω ≤ t}) :
      AEStronglyMeasurable (stoppedValue X τ.val) P :=
    ((stronglyMeasurable_stoppedValue_of_le hX1 τ.property.1 τ.property.2).mono
      (𝓕.le' t)).aestronglyMeasurable
  -- pointwise domination by the supremum process
  have hDom (τ : {T | IsStoppingTime 𝓕 T ∧ ∀ ω, T ω ≤ t}) (ω : Ω) :
      ‖stoppedValue X τ.val ω‖ₑ ≤ supX_t ω :=
    calc ‖stoppedValue X τ.val ω‖ₑ
    _ = ‖X (τ.val ω).untopA ω‖ₑ := by simp[stoppedValue]
    _ ≤ supX_t ω := by
      refine le_iSup_of_le (τ.val ω).untopA (le_iSup_of_le ?_ le_rfl)
      exact (WithTop.untopA_le_iff (ne_of_lt (lt_of_le_of_lt (τ.property.2 ω) (by simp)))).mpr
        (τ.property.2 ω)
  -- apply domination lemma with p = 1
  exact uniformIntegrable_of_dominated_enorm_singleton hY mX (fun τ ↦ ae_of_all _ (hDom τ))

omit [OrderBot ι] in
lemma HasIntegrableSup.classDL [Nonempty ι] [SecondCountableTopology ι]
    (hX1 : IsStronglyProgressive 𝓕 X) (hX2 : HasIntegrableSup X P) :
    ClassDL X 𝓕 P :=
  Integrable.classDL hX1 (fun t ↦ hX2.2 t)

lemma HasLocallyIntegrableSup.locally_classDL [SecondCountableTopology ι] [PseudoMetrizableSpace ι]
    (hX1 : Locally (IsStronglyProgressive 𝓕 ·) 𝓕 X P) (hX2 : HasLocallyIntegrableSup X 𝓕 P) :
    Locally (ClassDL · 𝓕 P) 𝓕 X P := by
  have h_and : Locally (fun X ↦ IsStronglyProgressive 𝓕 X ∧ HasIntegrableSup X P) 𝓕 X P := by
    rw [IsStable.locally_and_iff]
    · exact ⟨hX1, hX2⟩
    · exact isStable_isStronglyProgressive
    · exact isStable_hasIntegrableSup
  exact h_and.mono fun X ⟨hX_prog, hX_int⟩ ↦ hX_int.classDL hX_prog

/-- A process of class DL is locally of class D. -/
lemma ClassDL.locally_classD [SecondCountableTopology ι] [PseudoMetrizableSpace ι]
    (hX : ClassDL X 𝓕 P) :
    Locally (ClassD · 𝓕 P) 𝓕 X P := by
  rcases topOrderOrNoTopOrder ι with ha | hb
  · exact .of_prop hX.classD
  obtain ⟨v, hv1, hv2⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  refine ⟨fun n ω => v n, ⟨⟨fun n => ?_, ?_⟩, ?_⟩, fun n => ⟨?_, ?_⟩⟩
  · simp [isStoppingTime_const]
  · filter_upwards with ω
    simp only [tendsto_atTop_atTop] at hv2
    refine tendsto_atTop_isLUB (fun _ _ h => mod_cast hv1 h) ⟨top_mem_upperBounds _, fun x hx => ?_⟩
    simp only [top_le_iff, WithTop.eq_top_iff_forall_gt]
    simp only [mem_upperBounds, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff] at hx
    intro a
    obtain ⟨c, hc⟩ := (NoTopOrder.to_noMaxOrder ι).exists_gt a
    obtain ⟨n, hn⟩ := hv2 c
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (lt_of_lt_of_le hc (hn n le_rfl))) (hx n)
  · filter_upwards with ω
    exact fun _ _ h => WithTop.coe_le_coe.mpr (hv1 h)
  · refine IsStronglyProgressive.stoppedProcess (fun t => ?_) (by simp [isStoppingTime_const])
    by_cases hb : ⊥ < (v n : WithTop ι)
    · simp [hb, hX.isStronglyProgressive t]
    · simp [hb, stronglyMeasurable_const]
  · let A := {T : Ω → WithTop ι | IsStoppingTime 𝓕 T ∧ ∀ ω, T ω ≠ ⊤}
    let Y := fun T : A ↦ stoppedValue (stoppedProcess X (fun _ ↦ v n)) T
    refine uniformIntegrable_of_dominated (Y := Y) ?_ (fun T => ?_) (fun T => ?_)
    · let B := {T : Ω → WithTop ι | IsStoppingTime 𝓕 T ∧ ∀ ω, T ω ≤ v n}
      let f : A → B := fun T => ⟨T.val ⊓ (fun ω => ↑(v n)), ⟨T.property.1.min_const (v n), by simp⟩⟩
      have : Y = (fun T : B ↦ stoppedValue X T) ∘ f := by
        ext T
        exact stoppedValue_stoppedProcess_apply (T.property.2 _)
      rw [this]
      exact UniformIntegrable.comp (hX.uniformIntegrable (v n)) f
    · by_cases hb : ⊥ < (v n : WithTop ι)
      · simp only [hb, Set.ofPred_true, Set.indicator_univ, ne_eq, Set.mem_ofPred_eq]
        refine AEStronglyMeasurable.congr ?_ (stoppedValue_stoppedProcess_ae_eq ?_).symm
        · refine (StronglyMeasurable.mono ?_ (𝓕.le' (v n))).aestronglyMeasurable
          refine stronglyMeasurable_stoppedValue_of_le hX.isStronglyProgressive
              ((T.property.1).min_const _) (fun ω => ?_)
          grind
        · exact ae_of_all P T.property.2
      · unfold stoppedValue
        simp only [hb, Set.ofPred_false, Set.indicator_empty, ne_eq, Set.mem_ofPred_eq,
          stoppedProcess_const]
        fun_prop
    · by_cases hb : ⊥ < (v n : WithTop ι)
      · simpa [hb, Y] using ⟨T.val, T.property, ae_of_all P fun ω => rfl.le⟩
      · simpa [hb, Y, stoppedValue] using ⟨T.val, T.property⟩

lemma locally_classD_of_locally_classDL {ι : Type*} [ConditionallyCompleteLinearOrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
    [MeasurableSpace ι] [BorelSpace ι] [PseudoMetrizableSpace ι]
    {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} [IsFiniteMeasure P]
    (hX : Locally (ClassDL · 𝓕 P) 𝓕 X P) [𝓕.IsRightContinuous] :
    Locally (ClassD · 𝓕 P) 𝓕 X P :=
  isStable_classD.locally_induction' (fun _ ↦ ClassDL.locally_classD) hX

end ClassDClassDL

variable {ι β : Type*}

lemma sup_stoppedProcess_leastGE_le
    {ι : Type*} [ConditionallyCompleteLinearOrderBot ι] {X : ι → Ω → E}
    (t : ι) (K : ℝ) (hK : 0 ≤ K) (ω : Ω) :
    ⨆ s ≤ t, ‖stoppedProcess X (leastGE (fun t ω ↦ ‖X t ω‖) K) s ω‖ ≤
      K + Set.indicator {ω | leastGE (fun t ω ↦ ‖X t ω‖) K ω ≤ t}
        (fun ω ↦ ‖stoppedValue X (leastGE (fun t ω ↦ ‖X t ω‖) K) ω‖) ω := by
  let τ := leastGE (fun t ω ↦ ‖X t ω‖) K
  have bound1 (i : ι) (hi : i < τ ω) : ‖X i ω‖ ≤ K := by
    by_contra! h
    have := Exists.intro i (p := fun j => ⊥ ≤ j ∧ ‖X j ω‖ ∈ Set.Ici K) ⟨by simp, by grind⟩
    simp_all only [leastGE, Function.hittingAfter_def, bot_le, Set.mem_Ici, true_and, ↓reduceIte,
      WithTop.coe_lt_coe, τ]
    have := csInf_le (OrderBot.bddBelow {j | K ≤ ‖X j ω‖}) h.le
    grind
  by_cases ht : ¬ τ ω ≤ t
  · calc
    _ ≤ K := by
      refine ciSup_le fun i => ?_
      by_cases hN : Nonempty (i ≤ t)
      · have hi : i < τ ω := lt_of_le_of_lt (WithTop.coe_le_coe.mpr hN.some) (not_le.mp ht)
        simp_all [stoppedProcess, τ, min_eq_left hi.le]
      · simp_all
    _ ≤ K + Set.indicator {ω | τ ω ≤ t} (fun ω ↦ ‖stoppedValue X τ ω‖) ω := by simp [ht]
  · simp only [not_le, not_lt] at ht
    have : τ ω ≠ ⊤ := by simpa [← WithTop.lt_top_iff_ne_top] using lt_of_le_of_lt ht (by simp)
    have bound2 (i : ι) : ⨆ (_ : i ≤ (τ ω).untopA), ‖X i ω‖ ≤ K + ‖X (τ ω).untopA ω‖ := by
      by_cases hNi : Nonempty (i ≤ (τ ω).untopA)
      · refine ciSup_le fun q => ?_
        rcases lt_or_eq_of_le q with ha | hb
        · linarith [bound1 i ((WithTop.lt_untopA_iff this).mp ha), norm_nonneg (X (τ ω).untopA ω)]
        · simp [hb, hK]
      · simp only [nonempty_prop, not_le] at hNi
        simp only [isEmpty_Prop, not_le, hNi, Real.iSup_of_isEmpty]
        positivity
    calc
    _ ≤ ⨆ s ≤ (τ ω).untopA, ‖X s ω‖ := by
      refine ciSup_le fun i => ?_
      by_cases hN : Nonempty (i ≤ t)
      · by_cases hi : i ≤ τ ω
        · simp_all only [nonempty_prop, stoppedProcess, inf_of_le_left, WithTop.untopD_coe,
            ciSup_unique, τ]
          have : i ≤ (τ ω).untopA := (WithTop.le_untopA_iff this).mpr hi
          have : ‖X i ω‖ ≤ ⨆ (_ : i ≤ (τ ω).untopA), ‖X i ω‖ := by
            refine le_ciSup (f := fun h : i ≤ (τ ω).untopA => ‖X i ω‖) ?_ this
            exact ⟨‖X i ω‖, fun _ _ => by grind⟩
          refine le_trans this (le_ciSup (f := fun i => ⨆ (_ : i ≤ (τ ω).untopA), ‖X i ω‖) ?_ i)
          exact ⟨K + ‖X (τ ω).untopA ω‖, fun y ⟨x, hx⟩ => hx ▸ bound2 x⟩
        · simp_all only [nonempty_prop, not_le, stoppedProcess, τ]
          simp_all only [min_eq_right hi.le, ciSup_unique]
          refine le_trans (le_ciSup (f := fun h : (τ ω).untopA ≤ (τ ω).untopA =>
            ‖X (τ ω).untopA ω‖) ?_ le_rfl) (le_ciSup (f := fun i =>
            ⨆ (_ : i ≤ (τ ω).untopA), ‖X i ω‖) ?_ (τ ω).untopA)
          · exact ⟨‖X (τ ω).untopA ω‖, fun y ⟨x, hx⟩ => by simp [hx]⟩
          · exact ⟨K + ‖X (τ ω).untopA ω‖, fun y ⟨x, hx⟩ => hx ▸ bound2 x⟩
      · simp_all only [nonempty_prop, Real.iSup_of_isEmpty]
        exact Real.iSup_nonneg fun i => Real.iSup_nonneg fun h => norm_nonneg _
    _ ≤ K + ‖X (τ ω).untopA ω‖ := ciSup_le fun i => bound2 i
    _ = K + Set.indicator {ω | τ ω ≤ t} (fun ω ↦ ‖stoppedValue X τ ω‖) ω := by
      simp [stoppedValue, ht]

/-- A càdlàg strongly progressive process whose values at bounded stopping times are integrable has
locally integrable supremum. -/
lemma hasLocallyIntegrableSup_of_integrable_stoppedValue {ι : Type*} [Nonempty ι]
    [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [PolishSpace ι] [MeasurableSpace ι] [BorelSpace ι]
    {𝓕 : Filtration ι mΩ} {X : ι → Ω → E}
    (hX1 : ∀ ω, IsCadlag (X · ω)) (hX2 : IsStronglyProgressive 𝓕 X)
    (hX3 : ∀ (σ : Ω → WithTop ι) (t : ι), IsStoppingTime 𝓕 σ → (∀ ω, σ ω ≤ t) →
      Integrable (stoppedValue X σ) P) [𝓕.IsComplete P] [𝓕.IsRightContinuous] [IsFiniteMeasure P] :
    HasLocallyIntegrableSup X 𝓕 P := by
  let Y : ι → Ω → ℝ := fun t ω ↦ ‖X t ω‖
  have hY1 : StronglyAdapted 𝓕 Y := hX2.stronglyAdapted.norm
  have hY2 : ∀ (ω : Ω), IsCadlag (Y · ω) := by
    refine fun ω ↦ ⟨?_, fun i ↦ ?_⟩
    · exact (hX1 ω).isRightContinuous.continuous_comp continuous_norm
    · obtain ⟨l, hl⟩ := (hX1 ω).tendsto_nhdsLT i
      exact ⟨‖l‖, (continuous_norm.tendsto l).comp hl⟩
  let τ : ℕ → Ω → WithTop ι := fun n ↦ leastGE Y n
  have hτ : IsLocalizingSequence 𝓕 τ P := isLocalizingSequence_leastGE 𝓕 hY1 hY2
  refine ⟨τ, hτ, fun n ↦ ?_⟩
  have hX4 := fun (t : ι) (ω : Ω) ↦ sup_stoppedProcess_leastGE_le (X := X) t n (by simp) ω
  have hX6 :=  hX2.hasStronglyMeasurableSupProcess P
  let Xs : ι → Ω → E := (stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (X i)) (τ n))
  have hX1s : ∀ ω,  IsCadlag fun t ↦ Xs t ω := isStable_isCadlag X (hX1) (τ n) (hτ.isStoppingTime n)
  let rhs := fun (t : ι) (ω : Ω) ↦
    ↑n + {ω | leastGE (fun t ω ↦ ‖X t ω‖) (n : ℝ) ω ≤ ↑t}.indicator
    (fun ω ↦ ‖stoppedValue X (leastGE (fun t ω ↦ ‖X t ω‖) (n : ℝ)) ω‖) ω
  constructor
  · refine IsStronglyProgressive.hasStronglyMeasurableSupProcess (𝓕 := 𝓕) P ?_
    exact isStable_isStronglyProgressive (ι := ι) (E := E) X hX2 (τ n) (hτ.isStoppingTime n)
  · intro t
    let dom := fun ω ↦ ↑n + ‖stoppedValue X (τ n ⊓ fun _ ↦ t) ω‖
    let σ : Ω → WithTop ι := (τ n) ⊓ (fun _ ↦ t : Ω → WithTop ι)
    have hσ : IsStoppingTime 𝓕 σ := (hτ.isStoppingTime n).min (isStoppingTime_const 𝓕 t)
    have hσ_le : σ ≤ (fun _ ↦ t : Ω → WithTop ι) := inf_le_right
    refine Integrable.mono_eNorm (g := dom) ?_ ?_ ?_
    · change Integrable ((fun ω : Ω ↦ (n : ℝ)) + (fun ω ↦ ‖stoppedValue X (τ n ⊓ fun x ↦ ↑t) ω‖)) P
      exact (integrable_const (n : ℝ)).add (hX3 σ t hσ hσ_le).norm
    · apply StronglyMeasurable.aestronglyMeasurable
      have h_stopped := isStable_hasStronglyMeasurableSupProcess X hX6 (τ n) (hτ.isStoppingTime n)
      exact h_stopped.comp_measurable (measurable_const.prodMk measurable_id)
    · filter_upwards with ω
      have h_LE (ω : Ω): 0 ≤ dom ω :=
        add_nonneg (Nat.cast_nonneg' n) (norm_nonneg (stoppedValue X (τ n ⊓ fun x ↦ ↑t) ω))
      have h_bdd_subtype : BddAbove (Set.range fun (u : {x // x ≤ t}) ↦
            ‖stoppedProcess X (τ n) u ω‖) := by
        let S := Set.Icc ⊥ t
        have hS_compact : IsCompact S := isCompact_Icc
        have h_subset : (Set.range fun (u : {x // x ≤ t}) ↦ ‖stoppedProcess X (τ n) u ω‖) ⊆
                        (fun x ↦ ‖X x ω‖) '' S := by
          rintro _ ⟨u, rfl⟩
          simp only [stoppedProcess, Set.mem_image]
          refine ⟨((τ n ⊓ fun _ ↦ ↑u) ω).untopA, ⟨bot_le, ?_ ⟩, by rw [min_comm, Pi.inf_apply]⟩
          · apply le_trans _ u.property
            rw [WithTop.untopA_eq_untop, WithTop.untop_le_iff]
            · exact inf_le_right
            · exact ne_top_of_le_ne_top (WithTop.coe_ne_top) inf_le_right
        apply BddAbove.mono h_subset
        have h_metric_bdd := isBounded_image_of_isCadlag_of_isCompact (hX1 ω) hS_compact
        obtain ⟨C, hC⟩ : ∃ C, ∀ x ∈ (X · ω) '' S, ‖x‖ ≤ C := by
          rw [Metric.isBounded_iff_subset_ball (0 : E)] at h_metric_bdd
          rcases h_metric_bdd with ⟨C, h_subset_ball⟩
          refine ⟨C, fun x hx ↦ ?_⟩
          specialize h_subset_ball hx
          rw [Metric.mem_ball, dist_zero_right] at h_subset_ball
          exact le_of_lt h_subset_ball
        use C
        rintro y ⟨x, hx, rfl⟩
        exact hC _ (Set.mem_image_of_mem _ hx)
      have h_val_le_rhs (s : ι) (hs : s ≤ t) : ‖stoppedProcess X (τ n) s ω‖ ≤ rhs t ω := by
        apply le_trans ?_ (hX4 t ω)
        have h_bdd_nested :
            BddAbove (Set.range fun s ↦ ⨆ (_ : s ≤ t), ‖stoppedProcess X (τ n) s ω‖) := by
          obtain ⟨M, hM⟩ := h_bdd_subtype
          refine ⟨max M 0, fun y hy ↦ ?_⟩
          obtain ⟨s', rfl⟩ := hy
          by_cases hs' : s' ≤ t
          · calc ⨆ (_ : s' ≤ t), ‖stoppedProcess X (τ n) s' ω‖
                = ‖stoppedProcess X (τ n) s' ω‖ := ciSup_pos hs'
              _ ≤ M := hM ⟨⟨s', hs'⟩, rfl⟩
              _ ≤ max M 0 := le_max_left M 0
          · show (fun s ↦ ⨆ (_ : s ≤ t), ‖stoppedProcess X (τ n) s ω‖) s' ≤ max M 0
            have : IsEmpty (s' ≤ t) := ⟨fun h => hs' h⟩
            simp only [Real.iSup_of_isEmpty, le_sup_right]
        refine le_ciSup_of_le h_bdd_nested s ?_
        refine le_ciSup_of_le ?_ hs le_rfl
        use ‖stoppedProcess X (τ n) s ω‖
        rintro _ ⟨_, rfl⟩
        exact le_rfl
      have h_rhs_le_dom : rhs t ω ≤ dom ω := by
        simp only [rhs, dom, add_le_add_iff_left]
        rw [Set.indicator]
        split_ifs with h
        · simp only [Set.mem_ofPred_eq] at h
          simp only [stoppedValue, Pi.inf_apply]
          rw [min_eq_left h]
        · simp only [norm_nonneg]
      calc
        ⨆ s, ⨆ (_ : s ≤ t), ‖stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (X i)) (τ n) s ω‖ₑ
      _ ≤ ⨆ s, ⨆ (_ : s ≤ t), ‖stoppedProcess X (τ n) s ω‖ₑ := by
        gcongr with s hs
        simp only [stoppedProcess, Set.indicator, Set.mem_ofPred_eq]
        split_ifs <;> simp
      _ ≤ ENNReal.ofReal (rhs t ω) := by
        rw [iSup_subtype']
        simp only [iSup_le_iff, Subtype.forall]
        intro s hs
        rw [← eNorm_norm, Real.eNorm_of_nonneg]
        · exact ENNReal.ofReal_le_ofReal <| h_val_le_rhs s hs
        · exact norm_nonneg (stoppedProcess X (τ n) s ω)
      _ ≤ ENNReal.ofReal (dom ω) := ENNReal.ofReal_le_ofReal h_rhs_le_dom
      _ ≤ ‖dom ω‖ₑ := by rw [← Real.eNorm_of_nonneg <| h_LE ω]

/-- A càdlàg process of class DL has locally integrable supremum. -/
lemma ClassDL.hasLocallyIntegrableSup {ι : Type*} [Nonempty ι]
    [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [PolishSpace ι] [MeasurableSpace ι] [BorelSpace ι]
    {𝓕 : Filtration ι mΩ} {X : ι → Ω → E}
    (hX1 : ∀ ω, IsCadlag (X · ω)) (hX2 : ClassDL X 𝓕 P) [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    [IsFiniteMeasure P] :
    HasLocallyIntegrableSup X 𝓕 P :=
  hasLocallyIntegrableSup_of_integrable_stoppedValue hX1 hX2.isStronglyProgressive fun σ t hσ hσt ↦
    memLp_one_iff_integrable.mp ((hX2.uniformIntegrable t).memLp one_ne_zero ⟨σ, hσ, hσt⟩)

end LinearOrder

section ConditionallyCompleteLinearOrderBot

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [PolishSpace ι] [BorelSpace ι]
  [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}

lemma hasLocallyIntegrableSup_of_locally_classDL [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    (hX1 : Locally (fun X ↦ ∀ ω, IsCadlag (X · ω)) 𝓕 X P) (hX2 : Locally (ClassDL · 𝓕 P) 𝓕 X P) :
    HasLocallyIntegrableSup X 𝓕 P :=
  IsStable.locally_induction₂' (fun _ hCad hDL ↦ ClassDL.hasLocallyIntegrableSup hCad hDL)
    isStable_isCadlag isStable_classDL isStable_hasIntegrableSup hX1 hX2

lemma locally_classDL_iff_hasLocallyIntegrableSup [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    (hX_prog : Locally (IsStronglyProgressive 𝓕 ·) 𝓕 X P)
    (hX1 : Locally (fun X ↦ ∀ ω, IsCadlag (X · ω)) 𝓕 X P) :
    Locally (ClassDL · 𝓕 P) 𝓕 X P ↔ HasLocallyIntegrableSup X 𝓕 P :=
  ⟨hasLocallyIntegrableSup_of_locally_classDL hX1, fun h_sup ↦ h_sup.locally_classDL hX_prog⟩

lemma locally_classD_iff_locally_classDL [𝓕.IsRightContinuous] :
    Locally (ClassD · 𝓕 P) 𝓕 X P ↔ Locally (ClassDL · 𝓕 P) 𝓕 X P :=
  ⟨fun hD ↦ hD.mono fun _ hXD ↦ hXD.classDL, fun hDL ↦ locally_classD_of_locally_classDL hDL⟩

lemma locally_classD_iff_hasLocallyIntegrableSup [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    (hX_prog : Locally (IsStronglyProgressive 𝓕 ·) 𝓕 X P)
    (hX1 : Locally (fun X ↦ ∀ ω, IsCadlag (X · ω)) 𝓕 X P) :
    Locally (ClassD · 𝓕 P) 𝓕 X P ↔ HasLocallyIntegrableSup X 𝓕 P := by
  rw [locally_classD_iff_locally_classDL,
      locally_classDL_iff_hasLocallyIntegrableSup hX_prog hX1]

/-- A right-continuous, nonnegative submartingale is locally of class D. -/
lemma _root_.MeasureTheory.Submartingale.locally_classD
    [NormedSpace ℝ E] [CompleteSpace E] [Lattice E] [HasSolidNorm E]
    [IsOrderedAddMonoid E] [Approximable 𝓕 P] (h𝓕 : 𝓕.IsRightContinuous)
    (hX : Submartingale X 𝓕 P)
    (hC : ∀ ω, IsRightContinuous (X · ω)) (hX_nonneg : 0 ≤ X) :
    Locally (ClassD · 𝓕 P) 𝓕 X P := by
  rw [locally_classD_iff_locally_classDL]
  exact .of_prop (hX.classDL hC hX_nonneg)

/-- A nonnegative local submartingale is locally of class D. -/
theorem IsLocalSubmartingale.locally_classD [NormedSpace ℝ E] [CompleteSpace E] [Lattice E]
    [HasSolidNorm E] [IsOrderedAddMonoid E] [Approximable 𝓕 P]
    (h𝓕 : 𝓕.IsRightContinuous) (hX : IsLocalSubmartingale X 𝓕 P) (hX_nonneg : 0 ≤ X) :
    Locally (ClassD · 𝓕 P) 𝓕 X P := by
  refine isStable_classD.locally_induction' ?_ ?_
    (p := fun X : ι → Ω → E ↦ Submartingale X 𝓕 P ∧ (∀ ω, IsCadlag (X · ω)) ∧ 0 ≤ X)
  · intro X ⟨hX, hXC, hX_nonneg⟩
    exact hX.locally_classD h𝓕 (fun ω ↦ (hXC ω).isRightContinuous) hX_nonneg
  · -- the processes stopped along a localizing sequence of `X` are nonnegative, like `X`
    obtain ⟨τ, hτ, hτX⟩ := hX
    refine ⟨τ, hτ, fun n ↦ ⟨(hτX n).1, (hτX n).2, fun i ω ↦ ?_⟩⟩
    -- todo: stoppedProcess_nonneg
    simp only [stoppedProcess, Pi.zero_apply, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs with h
    · exact hX_nonneg _ _
    · rfl

section Real

variable {X : ι → Ω → ℝ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] [Approximable 𝓕 P]

/-- A càdlàg real submartingale has locally integrable supremum. -/
lemma _root_.MeasureTheory.Submartingale.hasLocallyIntegrableSup
    (hX : Submartingale X 𝓕 P) (hC : ∀ ω, IsCadlag (X · ω)) : HasLocallyIntegrableSup X 𝓕 P :=
  hasLocallyIntegrableSup_of_integrable_stoppedValue hC
    (hX.stronglyAdapted.isStronglyProgressive_of_rightContinuous fun ω ↦ (hC ω).isRightContinuous)
    fun _ _ hσ hσt ↦ hX.integrable_stoppedValue_of_approximable
      (fun ω ↦ (hC ω).isRightContinuous) hσ hσt

/-- A real local submartingale has locally integrable supremum. -/
theorem IsLocalSubmartingale.hasLocallyIntegrableSup (hX : IsLocalSubmartingale X 𝓕 P) :
    HasLocallyIntegrableSup X 𝓕 P :=
  isStable_hasIntegrableSup.locally_induction' (fun _ ⟨hY, hC⟩ ↦ hY.hasLocallyIntegrableSup hC) hX

/-- A real local submartingale is locally of class D. -/
theorem IsLocalSubmartingale.locally_classD_real (hX : IsLocalSubmartingale X 𝓕 P) :
    Locally (ClassD · 𝓕 P) 𝓕 X P :=
  (locally_classD_iff_hasLocallyIntegrableSup hX.locally_isStronglyProgressive
    (hX.mono fun _ h ↦ h.2)).mpr hX.hasLocallyIntegrableSup

end Real

end ConditionallyCompleteLinearOrderBot

section IntegrableSup

/-! ### Processes with integrable supremum, and uniformly integrable martingales -/

section Preorder

variable [Preorder ι] {𝓕 : Filtration ι mΩ}

/-- A process whose supremum has a finite integral is integrable at each time. -/
lemma integrable_of_lintegral_iSup_lt_top {A : ι → Ω → E}
    (hA : StronglyAdapted 𝓕 A)
    (h : ∫⁻ ω, ⨆ t, ‖A t ω‖ₑ ∂P < ∞) (t : ι) : Integrable (A t) P :=
  ⟨((hA t).mono (𝓕.le t)).aestronglyMeasurable,
    (lintegral_mono fun ω ↦ le_iSup (fun t ↦ ‖A t ω‖ₑ) t).trans_lt h⟩

end Preorder

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [PolishSpace ι] {𝓕 : Filtration ι mΩ}

/-- In a Doob-Meyer decomposition `X = M + A` of a submartingale of class D, `E[sup_t |A_t|]` is
finite. -/
lemma lintegral_iSup_lt_top_of_classD [IsFiniteMeasure P] {X M A : ι → Ω → ℝ} (hD : ClassD X 𝓕 P)
    (hXMA : X = M + A) (hM : Martingale M 𝓕 P) (hAm : ∀ ω, Monotone (A · ω)) (hA0 : A ⊥ = 0) :
    ∫⁻ ω, ⨆ t, ‖A t ω‖ₑ ∂P < ∞ := by
  have hX_int (t : ι) : Integrable (X t) P :=
    memLp_one_iff_integrable.1 (hD.uniformIntegrable'.memLp one_ne_zero t)
  have hA : StronglyAdapted 𝓕 A := by
    rw [show A = X - M by rw [hXMA]; abel]
    exact hD.isStronglyProgressive.stronglyAdapted.sub hM.stronglyAdapted
  obtain ⟨T, hT_mono, hT⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  have hA_nonneg (t : ι) (ω : Ω) : 0 ≤ A t ω := by
    simpa [hA0] using hAm ω (bot_le : ⊥ ≤ t)
  have h_enorm_le {s t : ι} (hst : s ≤ t) (ω : Ω) : ‖A s ω‖ₑ ≤ ‖A t ω‖ₑ := by
    rw [Real.eNorm_of_nonneg (hA_nonneg s ω), Real.eNorm_of_nonneg (hA_nonneg t ω)]
    exact ENNReal.ofReal_le_ofReal (hAm ω hst)
  have h_sup (ω : Ω) : ⨆ t, ‖A t ω‖ₑ = ⨆ n, ‖A (T n) ω‖ₑ := by
    refine le_antisymm (iSup_le fun t ↦ ?_) (iSup_le fun n ↦ le_iSup (fun t ↦ ‖A t ω‖ₑ) _)
    obtain ⟨n, hn⟩ := (hT.eventually_ge_atTop t).exists
    exact le_iSup_of_le n (h_enorm_le hn ω)
  -- `E[A_t] = E[X_t] - E[X_⊥]`
  have h_int (t : ι) : ∫⁻ ω, ‖A t ω‖ₑ ∂P ≤ ∫⁻ ω, ‖X t ω‖ₑ ∂P + ∫⁻ ω, ‖X ⊥ ω‖ₑ ∂P := by
    have hA_eq : A t = X t - M t := by rw [hXMA]; simp
    have hA_int : Integrable (A t) P := hA_eq ▸ (hX_int t).sub (hM.integrable t)
    have hM_bot : M ⊥ = X ⊥ := by rw [hXMA, Pi.add_apply, hA0, add_zero]
    have h_eq : ∫ ω, A t ω ∂P = ∫ ω, X t ω ∂P - ∫ ω, X ⊥ ω ∂P := by
      have h_mart := hM.setIntegral_eq (bot_le : ⊥ ≤ t) MeasurableSet.univ
      simp only [Measure.restrict_univ] at h_mart
      rw [hA_eq, integral_sub' (hX_int t) (hM.integrable t), ← h_mart, hM_bot]
    calc ∫⁻ ω, ‖A t ω‖ₑ ∂P = ENNReal.ofReal (∫ ω, A t ω ∂P) := by
          rw [ofReal_integral_eq_lintegral_ofReal hA_int (ae_of_all _ (hA_nonneg t))]
          exact lintegral_congr fun ω ↦ Real.eNorm_of_nonneg (hA_nonneg t ω)
      _ ≤ ENNReal.ofReal (‖∫ ω, X t ω ∂P‖ + ‖∫ ω, X ⊥ ω ∂P‖) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [h_eq, Real.norm_eq_abs, Real.norm_eq_abs]
          linarith [le_abs_self (∫ ω, X t ω ∂P), neg_abs_le (∫ ω, X ⊥ ω ∂P)]
      _ = ‖∫ ω, X t ω ∂P‖ₑ + ‖∫ ω, X ⊥ ω ∂P‖ₑ := by
          rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm]
      _ ≤ _ := add_le_add (eNorm_integral_le_lintegral_eNorm _)
          (eNorm_integral_le_lintegral_eNorm _)
  -- a uniform bound on `E[|X_t|]`, from the uniform integrability of `X`
  obtain ⟨C, hC⟩ := hD.uniformIntegrable'.exists_eLpNorm_le
  have hC' (t : ι) : ∫⁻ ω, ‖X t ω‖ₑ ∂P ≤ C := by
    rw [← eLpNorm_one_eq_lintegral_eNorm (hX_int t).aestronglyMeasurable]
    exact hC t
  simp_rw [h_sup]
  rw [lintegral_iSup (fun n ↦ ((hA (T n)).mono (𝓕.le _)).measurable.eNorm)
    fun n m hnm ω ↦ h_enorm_le (hT_mono hnm) ω]
  refine (iSup_le fun n ↦ (h_int (T n)).trans (add_le_add (hC' _) (hC' _))).trans_lt ?_
  exact ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, ENNReal.coe_lt_top⟩

variable [BorelSpace ι] [𝓕.IsRightContinuous]

/-- Under the usual conditions, the supremum of the norm of an adapted right-continuous process is
measurable. -/
lemma measurable_iSup_enorm (P : Measure Ω) [IsFiniteMeasure P] [𝓕.IsComplete P]
    {X : ι → Ω → E} (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsRightContinuous (X · ω)) : Measurable fun ω ↦ ⨆ t, ‖X t ω‖ₑ := by
  obtain ⟨T, -, hT⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  have h_eq : (fun ω ↦ ⨆ t, ‖X t ω‖ₑ) = fun ω ↦ ⨆ n, ⨆ s ≤ T n, ‖X s ω‖ₑ := by
    ext ω
    refine le_antisymm (iSup_le fun t ↦ ?_)
      (iSup_le fun n ↦ iSup₂_le fun s _ ↦ le_iSup (fun t ↦ ‖X t ω‖ₑ) s)
    obtain ⟨n, hn⟩ := (hT.eventually_ge_atTop t).exists
    exact le_iSup_of_le n (le_iSup₂_of_le t hn le_rfl)
  have h_sup := ((hX.isStronglyProgressive_of_rightContinuous hXc).hasStronglyMeasurableSupProcess
    P).measurable
  rw [h_eq]
  exact Measurable.iSup fun n ↦ h_sup.comp (measurable_const.prodMk measurable_id)

/-- Under the usual conditions, an adapted right-continuous process whose supremum has a finite
integral has integrable supremum. -/
lemma hasIntegrableSup_of_lintegral_iSup_lt_top (P : Measure Ω) [IsFiniteMeasure P]
    [𝓕.IsComplete P] {X : ι → Ω → E} (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsRightContinuous (X · ω)) (h : ∫⁻ ω, ⨆ t, ‖X t ω‖ₑ ∂P < ∞) :
    HasIntegrableSup X P := by
  have h_sup := (hX.isStronglyProgressive_of_rightContinuous hXc).hasStronglyMeasurableSupProcess P
  refine ⟨h_sup, fun t ↦ ⟨(h_sup.comp_measurable
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩⟩
  simp only [HasFiniteIntegral, eNorm_eq_self]
  exact (lintegral_mono fun ω ↦ iSup₂_le fun s _ ↦ le_iSup (fun s ↦ ‖X s ω‖ₑ) s).trans_lt h

variable [IsFiniteMeasure P] [𝓕.IsComplete P]

/-- An adapted right-continuous process whose supremum has a finite integral is of class D. -/
lemma classD_of_lintegral_iSup_lt_top {A : ι → Ω → E}
    (hA : StronglyAdapted 𝓕 A)
    (hAc : ∀ ω, IsRightContinuous (A · ω)) (h : ∫⁻ ω, ⨆ t, ‖A t ω‖ₑ ∂P < ∞) :
    ClassD A 𝓕 P := by
  have hY : MemLp (fun ω ↦ ⨆ t, ‖A t ω‖ₑ) 1 P :=
    memLp_one_iff_integrable.2 ⟨(measurable_iSup_enorm P hA hAc).aestronglyMeasurable,
      by simpa [HasFiniteIntegral, eNorm_eq_self] using h⟩
  have hprog := hA.isStronglyProgressive_of_rightContinuous hAc
  refine classD_of_uniformIntegrable_bounded_stoppingTime
    (uniformIntegrable_of_dominated_enorm_singleton hY (fun τ ↦ ?_)
      fun τ ↦ ae_of_all _ fun ω ↦ le_iSup (fun t ↦ ‖A t ω‖ₑ) _) hprog
  obtain ⟨t, ht⟩ := τ.property.2
  exact ((stronglyMeasurable_stoppedValue_of_le hprog τ.property.1 ht).mono
    (𝓕.le t)).aestronglyMeasurable

/-- A process with locally integrable supremum minus its initial value has locally integrable
supremum. -/
lemma HasLocallyIntegrableSup.sub_bot {A : ι → Ω → E} (hAi : HasLocallyIntegrableSup A 𝓕 P)
    (hA : StronglyAdapted 𝓕 A) (hAc : ∀ ω, IsRightContinuous (A · ω)) :
    HasLocallyIntegrableSup (A - fun _ ↦ A ⊥) 𝓕 P := by
  obtain ⟨τ, hτ, h⟩ := hAi
  refine ⟨τ, hτ, fun n ↦ ?_⟩
  simp only [stoppedProcess_indicator_eq_stopIndicator]
  rw [stopIndicator_sub, stopIndicator_const_bot]
  set Y := stopIndicator (τ n) A with hY_def
  have hY : StronglyAdapted 𝓕 Y := stronglyAdapted_stopIndicator hA hAc (hτ.isStoppingTime n)
  have hYc : ∀ ω, IsRightContinuous (Y · ω) := isStable_rightContinuous A hAc (τ n)
    (hτ.isStoppingTime n)
  have hY0 : StronglyAdapted 𝓕 fun (_ : ι) ↦ Y ⊥ := fun t ↦ (hY ⊥).mono (𝓕.mono bot_le)
  have h_sup := ((hY.sub hY0).isStronglyProgressive_of_rightContinuous
    fun ω a ↦ (hYc ω a).sub continuousWithinAt_const).hasStronglyMeasurableSupProcess P
  refine ⟨h_sup, fun t ↦ ⟨(h_sup.comp_measurable
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩⟩
  have h_fin : ∫⁻ ω, ⨆ s ≤ t, ‖Y s ω‖ₑ ∂P < ∞ := by
    have h_fin' := ((h n).2 t).2
    simp only [HasFiniteIntegral, eNorm_eq_self] at h_fin'
    exact h_fin'
  have h_le (ω : Ω) : ⨆ s ≤ t, ‖Y s ω - Y ⊥ ω‖ₑ ≤ 2 * ⨆ s ≤ t, ‖Y s ω‖ₑ := by
    refine iSup₂_le fun s hs ↦ ?_
    rw [two_mul]
    exact eNorm_sub_le.trans (add_le_add (le_iSup₂ (f := fun s _ ↦ ‖Y s ω‖ₑ) s hs)
      (le_iSup₂ (f := fun s _ ↦ ‖Y s ω‖ₑ) ⊥ bot_le))
  simp only [HasFiniteIntegral, eNorm_eq_self, Pi.sub_apply]
  calc ∫⁻ ω, ⨆ s ≤ t, ‖Y s ω - Y ⊥ ω‖ₑ ∂P ≤ ∫⁻ ω, 2 * ⨆ s ≤ t, ‖Y s ω‖ₑ ∂P := lintegral_mono h_le
    _ = 2 * ∫⁻ ω, ⨆ s ≤ t, ‖Y s ω‖ₑ ∂P := lintegral_const_mul' _ _ (by simp)
    _ < ∞ := ENNReal.mul_lt_top (by simp) h_fin

/-- An adapted right-continuous process is locally increasing with integrable supremum if and only
if it is increasing with locally integrable supremum. -/
lemma locally_monotone_lintegral_iff {A : ι → Ω → ℝ} (hA : StronglyAdapted 𝓕 A)
    (hAc : ∀ ω, IsRightContinuous (A · ω)) :
    Locally (fun A ↦ (∀ᵐ ω ∂P, Monotone (A · ω)) ∧ ∫⁻ ω, ⨆ t, ‖A t ω‖ₑ ∂P < ∞) 𝓕 A P ↔
      (∀ᵐ ω ∂P, Monotone (A · ω)) ∧ HasLocallyIntegrableSup A 𝓕 P := by
  constructor
  · rintro ⟨τ, hτ, h⟩
    refine ⟨?_, τ, hτ, fun n ↦ hasIntegrableSup_of_lintegral_iSup_lt_top P
      (stronglyAdapted_stopIndicator hA hAc (hτ.isStoppingTime n))
      (isStable_rightContinuous A hAc (τ n) (hτ.isStoppingTime n)) (h n).2⟩
    filter_upwards [ae_all_iff.2 fun n ↦ (h n).1, hτ.tendsto_top] with ω h1 h2 s t hst
    obtain ⟨n, hn⟩ := (h2.eventually (lt_mem_nhds (WithTop.coe_lt_top t))).exists
    have h1n : stopIndicator (τ n) A s ω ≤ stopIndicator (τ n) A t ω := h1 n hst
    rwa [stopIndicator_apply_of_lt ((WithTop.coe_le_coe.2 hst).trans_lt hn),
      stopIndicator_apply_of_lt hn] at h1n
  · rintro ⟨h_mono, τ, hτ, h⟩
    rcases topOrderOrNoTopOrder ι with hι | hι
    · -- `ι` has a greatest element: the supremum up to `⊤` is the supremum over all times
      refine ⟨τ, hτ, fun n ↦ ⟨?_, ?_⟩⟩
      · filter_upwards [h_mono] with ω hω using hω.stoppedProcess_indicator _ _
      · have h_int := ((h n).2 ⊤).2
        simp only [HasFiniteIntegral, eNorm_eq_self] at h_int
        refine (lintegral_mono fun ω ↦ iSup_le fun t ↦ ?_).trans_lt h_int
        exact le_iSup₂_of_le t le_top le_rfl
    have := NoTopOrder.to_noMaxOrder ι
    -- we also stop at deterministic times `T n` tending to infinity
    obtain ⟨T, hT_mono, hT⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
    have hT_loc : IsLocalizingSequence 𝓕 (fun n (_ : Ω) ↦ (T n : WithTop ι)) P :=
      ⟨⟨fun n ↦ isStoppingTime_const 𝓕 (T n),
        ae_of_all _ fun _ ↦ WithTop.tendsto_coe_atTop.comp hT⟩,
        ae_of_all _ fun _ _ _ hnm ↦ WithTop.coe_le_coe.2 (hT_mono hnm)⟩
    refine ⟨_, hτ.min hT_loc, fun n ↦ ⟨?_, ?_⟩⟩
    · filter_upwards [h_mono] with ω hω using hω.stoppedProcess_indicator _ _
    · -- the stopped process of `Locally`, at the time `min (τ n) (T n)`, is `stopIndicator`
      change ∫⁻ ω, ⨆ t, ‖stopIndicator (fun ω ↦ min (τ n ω) (T n)) A t ω‖ₑ ∂P < ∞
      have h_eq : stopIndicator (fun ω ↦ min (τ n ω) (T n)) A =
          stopIndicator (fun ω ↦ min (τ n ω) (T n)) (stopIndicator (τ n) A) := by
        rw [stopIndicator_stopIndicator, inf_eq_left.2 fun ω ↦ min_le_left _ _]
      have h_int := ((h n).2 (T n)).2
      simp only [HasFiniteIntegral, eNorm_eq_self] at h_int
      refine (lintegral_mono fun ω ↦ iSup_le fun t ↦ ?_).trans_lt h_int
      rw [h_eq]
      exact enorm_stopIndicator_le_biSup (min_le_right _ _) t

variable [Approximable 𝓕 P]

/-- A local martingale is locally a uniformly integrable martingale. The proof uses that a local
submartingale is locally of class D (`IsLocalSubmartingale.locally_classD_real`). -/
lemma IsLocalMartingale.locally_martingale_uniformIntegrable {M : ι → Ω → ℝ}
    (hM : IsLocalMartingale M 𝓕 P) :
    Locally (fun M ↦ Martingale M 𝓕 P ∧ UniformIntegrable M 1 P) 𝓕 M P := by
  have hsub : IsLocalSubmartingale M 𝓕 P := hM.mono fun _ h ↦ ⟨h.1.submartingale, h.2⟩
  have hD : Locally (ClassD · 𝓕 P) 𝓕 M P := hsub.locally_classD_real
  exact ((isStable_martingale.locally_and_iff isStable_classD).2 ⟨hM, hD⟩).mono
    fun _ h ↦ ⟨h.1.1, h.2.uniformIntegrable'⟩

/-- A càdlàg process is locally a uniformly integrable martingale if and only if it is a local
martingale. -/
lemma locally_martingale_uniformIntegrable_iff {M : ι → Ω → ℝ} (hMc : ∀ ω, IsCadlag (M · ω)) :
    Locally (fun M ↦ Martingale M 𝓕 P ∧ UniformIntegrable M 1 P) 𝓕 M P ↔
      IsLocalMartingale M 𝓕 P :=
  ⟨fun ⟨τ, hτ, h⟩ ↦ ⟨τ, hτ, fun n ↦ ⟨(h n).1, isStable_isCadlag M hMc (τ n)
    (hτ.isStoppingTime n)⟩⟩, IsLocalMartingale.locally_martingale_uniformIntegrable⟩

end IntegrableSup

end ProbabilityTheory

/-! ### Integrable supremum of sums and scalar multiples -/

namespace ProbabilityTheory.HasIntegrableSup

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} [ConditionallyCompleteLinearOrderBot ι]
  [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  {𝓕 : Filtration ι mΩ} {P : Measure Ω} {E : Type*} [NormedAddCommGroup E] {X Y : ι → Ω → E}
  [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]

/-- The sum of two adapted right-continuous processes with integrable supremum has integrable
supremum. -/
protected lemma add (hX : HasIntegrableSup X P) (hY : HasIntegrableSup Y P)
    (hXY : StronglyAdapted 𝓕 (X + Y)) (hXYc : ∀ ω, IsRightContinuous ((X + Y) · ω)) :
    HasIntegrableSup (X + Y) P := by
  have h_sup :=
    (hXY.isStronglyProgressive_of_rightContinuous hXYc).hasStronglyMeasurableSupProcess P
  refine ⟨h_sup, fun t ↦ ⟨(h_sup.comp_measurable
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩⟩
  have hXf := (hX.2 t).hasFiniteIntegral
  have hYf := (hY.2 t).hasFiniteIntegral
  simp only [HasFiniteIntegral, eNorm_eq_self] at hXf hYf ⊢
  calc ∫⁻ ω, ⨆ s ≤ t, ‖(X + Y) s ω‖ₑ ∂P
      ≤ ∫⁻ ω, (⨆ s ≤ t, ‖X s ω‖ₑ) + ⨆ s ≤ t, ‖Y s ω‖ₑ ∂P :=
        lintegral_mono fun ω ↦ iSup₂_le fun s hs ↦ (eNorm_add_le _ _).trans
          (add_le_add (le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ‖X s ω‖ₑ) s hs)
            (le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ‖Y s ω‖ₑ) s hs))
    _ = (∫⁻ ω, ⨆ s ≤ t, ‖X s ω‖ₑ ∂P) + ∫⁻ ω, ⨆ s ≤ t, ‖Y s ω‖ₑ ∂P :=
        lintegral_add_left' (hX.2 t).1.aemeasurable _
    _ < ∞ := ENNReal.add_lt_top.2 ⟨hXf, hYf⟩

/-- A scalar multiple of an adapted right-continuous process with integrable supremum has
integrable supremum. -/
protected lemma const_smul [NormedSpace ℝ E] (c : ℝ) (hX : HasIntegrableSup X P)
    (hXa : StronglyAdapted 𝓕 (c • X)) (hXc : ∀ ω, IsRightContinuous ((c • X) · ω)) :
    HasIntegrableSup (c • X) P := by
  have h_sup :=
    (hXa.isStronglyProgressive_of_rightContinuous hXc).hasStronglyMeasurableSupProcess P
  refine ⟨h_sup, fun t ↦ ⟨(h_sup.comp_measurable
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩⟩
  have hXf := (hX.2 t).hasFiniteIntegral
  simp only [HasFiniteIntegral, eNorm_eq_self] at hXf ⊢
  calc ∫⁻ ω, ⨆ s ≤ t, ‖(c • X) s ω‖ₑ ∂P ≤ ∫⁻ ω, ‖c‖ₑ * ⨆ s ≤ t, ‖X s ω‖ₑ ∂P :=
        lintegral_mono fun ω ↦ iSup₂_le fun s hs ↦ by
          rw [Pi.smul_apply, Pi.smul_apply, eNorm_smul]
          gcongr
          exact le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ‖X s ω‖ₑ) s hs
    _ = ‖c‖ₑ * ∫⁻ ω, ⨆ s ≤ t, ‖X s ω‖ₑ ∂P := lintegral_const_mul' _ _ eNorm_ne_top
    _ < ∞ := ENNReal.mul_lt_top eNorm_lt_top hXf

end ProbabilityTheory.HasIntegrableSup
