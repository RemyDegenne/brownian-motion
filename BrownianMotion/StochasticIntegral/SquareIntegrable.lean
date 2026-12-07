/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Auxiliary.AEEq
public import BrownianMotion.Auxiliary.MeanInequalities
public import BrownianMotion.Auxiliary.MeasureTheory
public import BrownianMotion.StochasticIntegral.ClassD
public import BrownianMotion.StochasticIntegral.DoobLp
public import BrownianMotion.StochasticIntegral.Quasimartingale.CadlagModificationBanach

/-! # Square integrable martingales

-/

@[expose] public section

open MeasureTheory Filter Function TopologicalSpace AEEqProcess
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ProbabilityTheory

variable {ι Ω E : Type*} [NormedAddCommGroup E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section LinearOrder

variable [LinearOrder ι] [TopologicalSpace ι]
  {X Y Z : ι → Ω → E} {𝓕 : Filtration ι mΩ} {τ : Ω → WithTop ι}

section IsSquareIntegrable

/-! ### Predicates `IsSquareIntegrable` and `IsAESquareIntegrable` -/

variable [NormedSpace ℝ E]

/-- A square integrable martingale is a martingale with cadlag paths and uniformly bounded
second moments. -/
structure IsSquareIntegrable (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) : Prop where
  martingale : Martingale X 𝓕 P
  cadlag : ∀ ω, IsCadlag (X · ω)
  bounded : ⨆ i, eLpNorm (X i) 2 P < ∞

lemma IsSquareIntegrable.isRightContinuous (hX : IsSquareIntegrable X 𝓕 P) (ω : Ω) :
    IsRightContinuous (X · ω) := (hX.cadlag ω).isRightContinuous

lemma IsSquareIntegrable.const [IsFiniteMeasure P] {c : E} :
    IsSquareIntegrable (fun _ _ ↦ c) 𝓕 P where
  martingale := martingale_const 𝓕 P c
  cadlag ω := IsCadlag.const
  bounded := by
    obtain _ | _ := isEmpty_or_nonempty ι
    · simp
    obtain rfl | hP := eq_or_ne P 0
    · simp
    rw [iSup_const, eLpNorm_const c (by simp) hP]
    finiteness

lemma IsSquareIntegrable.uniformIntegrable [IsFiniteMeasure P] (hX : IsSquareIntegrable X 𝓕 P) :
    UniformIntegrable X 1 P :=
  uniformIntegrable_of_eLpNorm_le 2 1 (by simp) le_rfl (⨆ t, eLpNorm (X t) 2 P) hX.bounded.ne
    (le_iSup _)

/-- An a.e.-square integrable martingale is a process that is indistinguishable from a
square integrable martingale, see `IsSquareIntegrable`. -/
def IsAESquareIntegrable (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) : Prop :=
  ∃ Y : ι → Ω → E, IsSquareIntegrable Y 𝓕 P ∧ X ≡ᵐ[P] Y

lemma IsSquareIntegrable.stronglyMeasurable_stoppedValue'
    [OrderTopology ι] [OrderBot ι] [SecondCountableTopology ι]
    (hX : IsSquareIntegrable X 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    StronglyMeasurable[hτ.measurableSpace] (𝓕.stoppedValue' X τ P) := by
  borelize ι
  exact 𝓕.stronglyMeasurable_stoppedValue'
    (hX.martingale.stronglyAdapted.isStronglyProgressive_of_rightContinuous
      (fun ω ↦ (hX.cadlag ω).isRightContinuous)) (fun ω ↦ (hX.cadlag ω).isRightContinuous) hτ

lemma IsAESquareIntegrable.aestronglyMeasurable_stoppedValue'
    [OrderTopology ι] [OrderBot ι] [SecondCountableTopology ι]
    (hX : IsAESquareIntegrable X 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    AEStronglyMeasurable[hτ.measurableSpace] (𝓕.stoppedValue' X τ P) P :=
  ⟨𝓕.stoppedValue' hX.choose τ P, hX.choose_spec.1.stronglyMeasurable_stoppedValue' hτ,
    𝓕.stoppedValue'_congr hX.choose_spec.2⟩

lemma IsAESquareIntegrable.uniformIntegrable [IsFiniteMeasure P] (hX : IsAESquareIntegrable X 𝓕 P) :
    UniformIntegrable X 1 P :=
  hX.choose_spec.1.uniformIntegrable.ae_eq (fun t ↦ (hX.choose_spec.2.ae_eq_eval t).symm)

lemma IsAESquareIntegrable.aestronglyAdapted (hX : IsAESquareIntegrable X 𝓕 P) :
    AEStronglyAdapted X 𝓕 P :=
  hX.choose_spec.1.martingale.stronglyAdapted.aestronglyAdapted.congr hX.choose_spec.2.symm

lemma IsSquareIntegrable.isAESquareIntegrable (hX : IsSquareIntegrable X 𝓕 P) :
    IsAESquareIntegrable X 𝓕 P := ⟨X, hX, by rfl⟩

lemma IsAESquareIntegrable.const [IsFiniteMeasure P] {c : E} :
    IsAESquareIntegrable (fun _ _ ↦ c) 𝓕 P :=
  IsSquareIntegrable.const.isAESquareIntegrable

lemma IsAESquareIntegrable.congr {X Y : ι → Ω → E} (hX : IsAESquareIntegrable X 𝓕 P)
    (hXY : X ≡ᵐ[P] Y) : IsAESquareIntegrable Y 𝓕 P := by
  obtain ⟨Z, hZ1, hZ2⟩ := hX
  exact ⟨Z, hZ1, hXY.symm.trans hZ2⟩

lemma isAESquareIntegrable_congr {X Y : ι → Ω → E} (hXY : X ≡ᵐ[P] Y) :
    IsAESquareIntegrable X 𝓕 P ↔ IsAESquareIntegrable Y 𝓕 P where
  mp h := h.congr hXY
  mpr h := h.congr hXY.symm

lemma IsSquareIntegrable.memLp_two (hX : IsSquareIntegrable X 𝓕 P) (i : ι) :
    MemLp (X i) 2 P := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  grw [le_iSup (fun t ↦ eLpNorm (X t) 2 P)]
  exact hX.bounded

omit [TopologicalSpace ι] [NormedSpace ℝ E] in
@[simp, nontriviality]
lemma stronglyAdapted_of_subsingleton_dom [Subsingleton Ω] (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) :
    StronglyAdapted 𝓕 X := by
  intro i
  exact .of_subsingleton_dom

omit [TopologicalSpace ι] [NormedSpace ℝ E] in
@[simp, nontriviality]
lemma stronglyAdapted_of_subsingleton_cod [Subsingleton E] (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) :
    StronglyAdapted 𝓕 X := by
  intro i
  exact .of_subsingleton_cod

omit [TopologicalSpace ι] in
@[simp]
lemma martingale_of_isEmpty [IsEmpty Ω] (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    Martingale X 𝓕 P := by
  refine ⟨?_, ?_⟩
  · exact stronglyAdapted_of_subsingleton_dom _ _
  · intro i j hij
    have : P = 0 := Subsingleton.elim _ _
    simp [this, Filter.EventuallyEq, Filter.eventually_bot]

@[simp]
lemma isSquareIntegrable_of_isEmpty [IsEmpty Ω]
    (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    IsSquareIntegrable X 𝓕 P := by
  refine ⟨?_, ?_, ?_⟩
  · exact martingale_of_isEmpty _ _ _
  · intro ω
    exfalso
    exact isEmptyElim ω
  · simp

lemma isSquareIntegrable_of_le_const (h_mart : Martingale X 𝓕 P) (h_cadlag : ∀ ω, IsCadlag (X · ω))
    {C : ℝ≥0} (h_bound : ∀ i, eLpNorm (X i) 2 P ≤ C) :
    IsSquareIntegrable X 𝓕 P := by
  refine ⟨h_mart, h_cadlag, ?_⟩
  rw [iSup_lt_iff]
  exact ⟨C, by simp, h_bound⟩

lemma IsSquareIntegrable.integrable_sq (hX : IsSquareIntegrable X 𝓕 P) (i : ι) :
    Integrable (fun ω ↦ ‖X i ω‖ ^ 2) P := by
  constructor
  · have hX_meas := (hX.martingale.stronglyAdapted i).mono (𝓕.le i)
    fun_prop
  · have hX_bound : eLpNorm (X i) 2 P < ∞ := by
      calc eLpNorm (X i) 2 P
      _ ≤ ⨆ j, eLpNorm (X j) 2 P := le_iSup (fun j ↦ eLpNorm (X j) 2 P) i
      _ < ∞ := hX.bounded
    have hX_meas : AEStronglyMeasurable (X i) P :=
      ((hX.martingale.stronglyAdapted i).mono (𝓕.le i)).aestronglyMeasurable
    simpa [HasFiniteIntegral, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero
      ENNReal.ofNat_ne_top hX_meas] using hX_bound

@[to_fun]
lemma IsSquareIntegrable.add [CompleteSpace E] (hX : IsSquareIntegrable X 𝓕 P)
    (hY : IsSquareIntegrable Y 𝓕 P) :
    IsSquareIntegrable (X + Y) 𝓕 P := by
  refine ⟨hX.martingale.add hY.martingale, fun ω ↦ (hX.cadlag ω).add (hY.cadlag ω), ?_⟩
  have hX_bound : ⨆ i, eLpNorm (X i) 2 P < ∞ := hX.bounded
  have hY_bound : ⨆ i, eLpNorm (Y i) 2 P < ∞ := hY.bounded
  calc ⨆ i, eLpNorm (fun ω ↦ X i ω + Y i ω) 2 P
      ≤ ⨆ i, (eLpNorm (X i) 2 P + eLpNorm (Y i) 2 P) := by
        refine iSup_mono fun i ↦ ?_
        exact eLpNorm_add_le (by simp)
    _ ≤ (⨆ i, eLpNorm (X i) 2 P) + ⨆ i, eLpNorm (Y i) 2 P := by
        refine iSup_le fun i => ?_
        gcongr
        · exact le_iSup (fun i => eLpNorm (X i) 2 P) i
        · exact le_iSup (fun i => eLpNorm (Y i) 2 P) i
    _ < ∞ := ENNReal.add_lt_top.mpr ⟨hX_bound, hY_bound⟩

@[to_fun]
lemma IsAESquareIntegrable.add [CompleteSpace E] (hX : IsAESquareIntegrable X 𝓕 P)
    (hY : IsAESquareIntegrable Y 𝓕 P) :
    IsAESquareIntegrable (X + Y) 𝓕 P := by
  obtain ⟨Z, hZ1, hZ2⟩ := hX
  obtain ⟨T, hT1, hT2⟩ := hY
  exact ⟨Z + T, hZ1.add hT1, hZ2.add hT2⟩

@[to_fun]
lemma IsSquareIntegrable.smul [CompleteSpace E] (hX : IsSquareIntegrable X 𝓕 P) (r : ℝ) :
    IsSquareIntegrable (r • X) 𝓕 P where
  martingale := hX.martingale.smul r
  cadlag ω := hX.cadlag ω |>.const_smul r
  bounded := by
    change (⨆ i, eLpNorm (r • X i) 2 P) < ∞
    simp only [eLpNorm_const_smul, ← ENNReal.mul_iSup]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hX.bounded

@[to_fun]
lemma IsAESquareIntegrable.smul [CompleteSpace E] (hX : IsAESquareIntegrable X 𝓕 P) (r : ℝ) :
    IsAESquareIntegrable (r • X) 𝓕 P := by
  obtain ⟨Y, hY1, hY2⟩ := hX
  exact ⟨r • Y, hY1.smul r, hY2.const_smul⟩

@[to_fun]
lemma IsSquareIntegrable.neg [CompleteSpace E] (hX : IsSquareIntegrable X 𝓕 P) :
    IsSquareIntegrable (-X) 𝓕 P := by
  simpa using hX.smul (-1)

@[to_fun]
lemma IsAESquareIntegrable.neg [CompleteSpace E] (hX : IsAESquareIntegrable X 𝓕 P) :
    IsAESquareIntegrable (-X) 𝓕 P := by
  simpa using hX.smul (-1)

@[to_fun]
lemma IsSquareIntegrable.sub [CompleteSpace E] (hX : IsSquareIntegrable X 𝓕 P)
    (hY : IsSquareIntegrable Y 𝓕 P) :
    IsSquareIntegrable (X - Y) 𝓕 P := by
  simpa [sub_eq_add_neg] using (hX.add hY.neg)

@[to_fun]
lemma IsAESquareIntegrable.sub [CompleteSpace E] (hX : IsAESquareIntegrable X 𝓕 P)
    (hY : IsAESquareIntegrable Y 𝓕 P) :
    IsAESquareIntegrable (X - Y) 𝓕 P := by
  simpa [sub_eq_add_neg] using (hX.add hY.neg)

open scoped Classical in
/-- If `hX : IsAESquareIntegrable X 𝓕 P` and `∀ᵐ ω ∂P, Continuous (X · ω)`, then
`hX.toContinuous X` is continuous everywhere, satisfies `IsSquareIntegrable` and
is indistinguishable from `X`. -/
noncomputable def IsAESquareIntegrable.toContinuous
    (X : ι → Ω → E) (hX : IsAESquareIntegrable X 𝓕 P) (t : ι) (ω : Ω) : E :=
  if Continuous (hX.choose · ω) then hX.choose t ω else 0

lemma IsAESquareIntegrable.continuous_toContinuous (hX : IsAESquareIntegrable X 𝓕 P) (ω : Ω) :
    Continuous (hX.toContinuous X · ω) := by
  simp_rw [toContinuous]
  split_ifs with h
  · exact h
  · exact continuous_const

lemma IsAESquareIntegrable.indist_toContinuous (hX1 : ∀ᵐ ω ∂P, Continuous (X · ω))
    (hX2 : IsAESquareIntegrable X 𝓕 P) :
    X ≡ᵐ[P] hX2.toContinuous X := by
  filter_upwards [hX1, hX2.choose_spec.2] with ω h1 h2
  simp_rw [h2] at h1
  simp [toContinuous, h1, h2]

lemma IsSquareIntegrable.submartingale_sq_norm [SigmaFiniteFiltration P 𝓕] [CompleteSpace E]
    (hX : IsSquareIntegrable X 𝓕 P) :
    Submartingale (fun i ω ↦ ‖X i ω‖ ^ 2) 𝓕 P := by
  refine hX.martingale.submartingale_convex_comp (φ := fun x ↦ ‖x‖ ^ 2) ?_ (by fun_prop) fun i ↦ ?_
  · exact ConvexOn.pow convexOn_univ_norm (fun _ _ ↦ by positivity) 2
  · exact MemLp.integrable_norm_pow ((memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2
      (lt_of_le_of_lt (le_iSup (fun i ↦ eLpNorm (X i) 2 P) i) hX.bounded)) (by linarith)

lemma IsSquareIntegrable.eLpNorm_mono [SigmaFiniteFiltration P 𝓕] [CompleteSpace E]
    (hX : IsSquareIntegrable X 𝓕 P) {i j : ι} (hij : i ≤ j) :
    eLpNorm (X i) 2 P ≤ eLpNorm (X j) 2 P := by
  have : ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ ∫ ω, ‖X j ω‖ ^ 2 ∂P := by
    simpa using hX.submartingale_sq_norm.setIntegral_le hij MeasurableSet.univ
  calc
  _ = (∫⁻ ω, ‖X i ω‖ₑ ^ ((2 : ℝ≥0∞).toReal) ∂P) ^ (1 / (2 : ℝ≥0∞).toReal) :=
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp)
      (hX.memLp_two i).aestronglyMeasurable
  _ = (ENNReal.ofReal (∫ ω, ‖X i ω‖ ^ 2 ∂P)) ^ (1 / (2 : ℝ≥0∞).toReal) := by
    congr
    simpa using (ofReal_integral_norm_eq_lintegral_eNorm (hX.integrable_sq i)).symm
  _ ≤ (ENNReal.ofReal (∫ ω, ‖X j ω‖ ^ 2 ∂P)) ^ (1 / (2 : ℝ≥0∞).toReal) := by gcongr
  _ = (∫⁻ ω, ‖X j ω‖ₑ ^ ((2 : ℝ≥0∞).toReal) ∂P) ^ (1 / (2 : ℝ≥0∞).toReal) := by
    congr
    simpa using (ofReal_integral_norm_eq_lintegral_eNorm (hX.integrable_sq j))
  _ = eLpNorm (X j) 2 P :=
    (eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp)
      (hX.memLp_two j).aestronglyMeasurable).symm

variable [SecondCountableTopology ι] [OrderTopology ι] [IsFiniteMeasure P]
  [CompleteSpace E] [HasRadonNikodymProp E]

lemma IsSquareIntegrable.ae_tendsto_limitProcess (hX : IsSquareIntegrable X 𝓕 P) :
    ∀ᵐ ω ∂P, Tendsto (X · ω) atTop (𝓝 (𝓕.limitProcess X P ω)) :=
  hX.martingale.ae_tendsto_limitProcess hX.uniformIntegrable hX.isRightContinuous

lemma IsAESquareIntegrable.ae_tendsto_limitProcess (hX : IsAESquareIntegrable X 𝓕 P) :
    ∀ᵐ ω ∂P, Tendsto (X · ω) atTop (𝓝 (𝓕.limitProcess X P ω)) := by
  filter_upwards [hX.choose_spec.2, hX.choose_spec.1.ae_tendsto_limitProcess,
    𝓕.limitProcess_congr hX.choose_spec.2] with ω h1 h2 h3
  rw [h3]
  exact h2.congr (fun t ↦ (h1 t).symm)

@[to_fun limitProcess_fun_add]
lemma IsSquareIntegrable.limitProcess_add [Nonempty ι]
    (hX : IsSquareIntegrable X 𝓕 P) (hY : IsSquareIntegrable Y 𝓕 P) :
    𝓕.limitProcess (X + Y) P =ᵐ[P] 𝓕.limitProcess X P + 𝓕.limitProcess Y P :=
  hX.martingale.limitProcess_add hX.uniformIntegrable hX.isRightContinuous
    hY.martingale hY.uniformIntegrable hY.isRightContinuous

@[to_fun limitProcess_fun_sub]
lemma IsSquareIntegrable.limitProcess_sub [Nonempty ι]
    (hX : IsSquareIntegrable X 𝓕 P) (hY : IsSquareIntegrable Y 𝓕 P) :
    𝓕.limitProcess (X - Y) P =ᵐ[P] 𝓕.limitProcess X P - 𝓕.limitProcess Y P :=
  hX.martingale.limitProcess_sub hX.uniformIntegrable hX.isRightContinuous
    hY.martingale hY.uniformIntegrable hY.isRightContinuous

@[to_fun limitProcess_fun_add]
lemma IsAESquareIntegrable.limitProcess_add [Nonempty ι]
    (hX : IsAESquareIntegrable X 𝓕 P) (hY : IsAESquareIntegrable Y 𝓕 P) :
    𝓕.limitProcess (X + Y) P =ᵐ[P] 𝓕.limitProcess X P + 𝓕.limitProcess Y P := by
  grw [hX.choose_spec.2, hY.choose_spec.2, hX.choose_spec.1.limitProcess_add hY.choose_spec.1]

@[to_fun limitProcess_fun_sub]
lemma IsAESquareIntegrable.limitProcess_sub [Nonempty ι]
    (hX : IsAESquareIntegrable X 𝓕 P) (hY : IsAESquareIntegrable Y 𝓕 P) :
    𝓕.limitProcess (X - Y) P =ᵐ[P] 𝓕.limitProcess X P - 𝓕.limitProcess Y P := by
  grw [hX.choose_spec.2, hY.choose_spec.2, hX.choose_spec.1.limitProcess_sub hY.choose_spec.1]

lemma IsSquareIntegrable.condExp_limitProcess_ae_eq
    (hX : IsSquareIntegrable X 𝓕 P) (t : ι) :
    P[𝓕.limitProcess X P | 𝓕 t] =ᵐ[P] X t :=
  hX.martingale.condExp_limitProcess_ae_eq hX.uniformIntegrable hX.isRightContinuous t

lemma IsSquareIntegrable.condExp_limitProcess_ae_eq' [OrderBot ι] [Approximable 𝓕 P]
    (hX : IsSquareIntegrable X 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    P[𝓕.limitProcess X P | hτ.measurableSpace] =ᵐ[P] 𝓕.stoppedValue' X τ P :=
  hX.martingale.condExp_limitProcess_ae_eq' hX.uniformIntegrable hX.isRightContinuous hτ

attribute [gcongr] condExp_congr_ae

lemma IsAESquareIntegrable.condExp_limitProcess_ae_eq
    (hX : IsAESquareIntegrable X 𝓕 P) (t : ι) :
    P[𝓕.limitProcess X P | 𝓕 t] =ᵐ[P] X t := by
  grw [𝓕.limitProcess_congr hX.choose_spec.2, hX.choose_spec.1.condExp_limitProcess_ae_eq,
    hX.choose_spec.2.ae_eq_eval]

lemma IsAESquareIntegrable.condExp_limitProcess_ae_eq' [OrderBot ι] [Approximable 𝓕 P]
    (hX : IsAESquareIntegrable X 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    P[𝓕.limitProcess X P | hτ.measurableSpace] =ᵐ[P] 𝓕.stoppedValue' X τ P := by
  grw [𝓕.limitProcess_congr hX.choose_spec.2, hX.choose_spec.1.condExp_limitProcess_ae_eq',
    hX.choose_spec.2]

lemma isSquareIntegrable_of_limitProcess
    (hX1 : Martingale X 𝓕 P) (hX2 : UniformIntegrable X 1 P) (hX3 : ∀ ω, IsCadlag (X · ω))
    (hX4 : MemLp (𝓕.limitProcess X P) 2 P) :
    IsSquareIntegrable X 𝓕 P where
  martingale := hX1
  cadlag := hX3
  bounded := by
    grw [iSup_eLpNorm_le_eLpNorm_limitProcess hX1 hX2 (fun ω ↦ (hX3 ω).isRightContinuous) (by simp)]
    exact hX4.eLpNorm_lt_top

lemma IsSquareIntegrable.iSup_eLpNorm_eq_eLpNorm_limitProcess [Nonempty ι]
    (hX : IsSquareIntegrable X 𝓕 P) :
    ⨆ i, eLpNorm (X i) 2 P = eLpNorm (𝓕.limitProcess X P) 2 P := by
  refine le_antisymm (iSup_eLpNorm_le_eLpNorm_limitProcess hX.martingale hX.uniformIntegrable
    hX.isRightContinuous (by simp)) ?_
  -- the other inequality is Fatou's lemma along a sequence of times which tends to infinity
  obtain ⟨t, -, ht⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  have h_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X (t n) ω) atTop (𝓝 (𝓕.limitProcess X P ω)) := by
    filter_upwards [hX.ae_tendsto_limitProcess] with ω hω using hω.comp ht
  calc eLpNorm (𝓕.limitProcess X P) 2 P
    _ ≤ liminf (fun n ↦ eLpNorm (X (t n)) 2 P) atTop :=
      Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n ↦ (hX.martingale.integrable (t n)).1) _
        Filtration.stronglyMeasurable_limit_process'.aestronglyMeasurable h_tendsto
    _ ≤ ⨆ n, eLpNorm (X (t n)) 2 P := le_trans liminf_le_limsup limsup_le_iSup
    _ ≤ ⨆ i, eLpNorm (X i) 2 P := iSup_comp_le (fun i ↦ eLpNorm (X i) 2 P) t

lemma IsSquareIntegrable.iSup_lintegral_pow_two_eq [Nonempty ι] (hX : IsSquareIntegrable X 𝓕 P) :
    ⨆ t, ∫⁻ ω, ‖X t ω‖ₑ ^ 2 ∂P = ∫⁻ ω, ‖𝓕.limitProcess X P ω‖ₑ ^ 2 ∂P := by
  apply ENNReal.rpow_left_injective (x := 1 / 2) (by simp)
  simp only
  rw [ENNReal.rpow_iSup _ (by simp)]
  convert hX.iSup_eLpNorm_eq_eLpNorm_limitProcess with t
  · rw [eLpNorm_eq_eLpNorm' (by simp) (by simp) (hX.memLp_two t).aestronglyMeasurable, eLpNorm']
    simp
  · rw [eLpNorm_eq_eLpNorm' (by simp) (by simp)
      𝓕.stronglyMeasurable_limit_process'.aestronglyMeasurable, eLpNorm']
    simp

lemma IsAESquareIntegrable.iSup_eLpNorm_eq_eLpNorm_limitProcess [Nonempty ι]
    (hX : IsAESquareIntegrable X 𝓕 P) :
    ⨆ i, eLpNorm (X i) 2 P = eLpNorm (𝓕.limitProcess X P) 2 P := by
  rw [eLpNorm_congr_ae (𝓕.limitProcess_congr hX.choose_spec.2),
    ← hX.choose_spec.1.iSup_eLpNorm_eq_eLpNorm_limitProcess]
  congr with i
  rw [eLpNorm_congr_ae (hX.choose_spec.2.ae_eq_eval i)]

lemma IsSquareIntegrable.memLp_limitProcess (hX : IsSquareIntegrable X 𝓕 P) :
    MemLp (𝓕.limitProcess X P) 2 P := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- if there is no time, the limit process is constant
    obtain ⟨c, hc⟩ := 𝓕.exists_limitProcess_eq_const X P
    rw [hc]
    exact memLp_const c
  · rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, ← hX.iSup_eLpNorm_eq_eLpNorm_limitProcess]
    exact hX.bounded

lemma IsAESquareIntegrable.memLp_limitProcess (hX : IsAESquareIntegrable X 𝓕 P) :
    MemLp (𝓕.limitProcess X P) 2 P := by
  rw [memLp_congr_ae (𝓕.limitProcess_congr hX.choose_spec.2)]
  exact hX.choose_spec.1.memLp_limitProcess

lemma IsSquareIntegrable.integral_iSup_norm_rpow_rpow_inv_le_limitProcess
    (hX : IsSquareIntegrable X 𝓕 P) :
    (∫⁻ ω, (⨆ t, ‖X t ω‖ₑ) ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ 2 * eLpNorm (𝓕.limitProcess X P) 2 P := by
  simp_rw [← ENNReal.rpow_ofNat (n := 2)]
  grw [integral_iSup_norm_rpow_le hX.martingale hX.isRightContinuous,
    ENNReal.mul_rpow_of_nonneg, ENNReal.rpow_iSup,
    ← iSup_eLpNorm_le_eLpNorm_limitProcess hX.martingale hX.uniformIntegrable
      hX.isRightContinuous (p := 2) (by simp)]
  · gcongr
    · rw [one_div, ENNReal.rpow_inv_le_iff (by simp)]
      norm_num
    · rw [eLpNorm_eq_eLpNorm' (by simp) (by simp) (hX.memLp_two _).aestronglyMeasurable, eLpNorm']
      rfl
  all_goals simp

lemma IsAESquareIntegrable.integral_iSup_norm_rpow_rpow_inv_le_limitProcess
    (hX : IsAESquareIntegrable X 𝓕 P) :
    (∫⁻ ω, (⨆ t, ‖X t ω‖ₑ) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤ 2 * eLpNorm (𝓕.limitProcess X P) 2 P := by
  grw [eLpNorm_congr_ae (𝓕.limitProcess_congr hX.choose_spec.2),
    ← hX.choose_spec.1.integral_iSup_norm_rpow_rpow_inv_le_limitProcess]
  gcongr 1
  apply lintegral_mono_ae
  filter_upwards [hX.choose_spec.2] with ω h
  simp [h]

/-- A square integrable martingale converges to its limit process in `L²`. -/
lemma IsSquareIntegrable.tendsto_eLpNorm_two_limitProcess (hX : IsSquareIntegrable X 𝓕 P) :
    Tendsto (fun i ↦ eLpNorm (X i - 𝓕.limitProcess X P) 2 P) atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Filter.filter_eq_bot_of_isEmpty (atTop : Filter ι)]
  -- `‖X i - X ∞‖ₑ ^ 2` tends to `0` almost surely and is dominated by `(2 * ⨆ t, ‖X t‖ₑ) ^ 2`,
  -- which is integrable by Doob's inequality
  have h_le : ∀ᵐ ω ∂P, ‖𝓕.limitProcess X P ω‖ₑ ≤ ⨆ t, ‖X t ω‖ₑ := by
    filter_upwards [hX.ae_tendsto_limitProcess] with ω hω
    exact le_of_tendsto' ((continuous_eNorm.tendsto _).comp hω)
      fun t ↦ le_iSup (fun t ↦ ‖X t ω‖ₑ) t
  have h_fin : ∫⁻ ω, (2 * ⨆ t, ‖X t ω‖ₑ) ^ 2 ∂P ≠ ∞ := by
    simp_rw [mul_pow]
    rw [lintegral_const_mul' _ _ (by simp)]
    refine ENNReal.mul_ne_top (by simp) fun h_top ↦ ?_
    have h := hX.integral_iSup_norm_rpow_rpow_inv_le_limitProcess
    rw [h_top, ENNReal.top_rpow_of_pos (by norm_num)] at h
    exact (ENNReal.mul_lt_top (by simp) hX.memLp_limitProcess.eLpNorm_lt_top).not_ge h
  have h_lim : Tendsto (fun i ↦ ∫⁻ ω, ‖X i ω - 𝓕.limitProcess X P ω‖ₑ ^ 2 ∂P) atTop (𝓝 0) := by
    have h := tendsto_lintegral_filter_of_dominated_convergence (μ := P) (l := atTop)
      (F := fun i ω ↦ ‖X i ω - 𝓕.limitProcess X P ω‖ₑ ^ 2) (f := fun _ ↦ 0)
      (fun ω ↦ (2 * ⨆ t, ‖X t ω‖ₑ) ^ 2)
      (.of_forall fun i ↦ ((hX.martingale.stronglyMeasurable' (t := i)).sub
        Filtration.stronglyMeasurable_limit_process').eNorm.pow_const 2)
      (.of_forall fun i ↦ h_le.mono fun ω hω ↦ ?_) h_fin ?_
    · simpa using h
    · gcongr
      rw [two_mul]
      exact eNorm_sub_le.trans (add_le_add (le_iSup (fun t ↦ ‖X t ω‖ₑ) i) hω)
    · filter_upwards [hX.ae_tendsto_limitProcess] with ω hω
      have h0 : Tendsto (fun i ↦ X i ω - 𝓕.limitProcess X P ω) atTop (𝓝 0) := by
        simpa using hω.sub_const (𝓕.limitProcess X P ω)
      simpa using ENNReal.Tendsto.pow (n := 2) ((continuous_eNorm.tendsto _).comp h0)
  have h_eq (i : ι) : eLpNorm (X i - 𝓕.limitProcess X P) 2 P
      = (∫⁻ ω, ‖X i ω - 𝓕.limitProcess X P ω‖ₑ ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
    simp [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hX.martingale.stronglyMeasurable'.sub
        Filtration.stronglyMeasurable_limit_process').aestronglyMeasurable]
  simp_rw [h_eq]
  have h := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0).comp h_lim
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h

variable [OrderBot ι]

lemma IsSquareIntegrable.limitProcess_stoppedProcess
    (hX : IsSquareIntegrable X 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    𝓕.limitProcess (stoppedProcess X τ) P =ᵐ[P] 𝓕.stoppedValue' X τ P :=
  𝓕.limitProcess_stoppedProcess hX.martingale hX.uniformIntegrable hX.isRightContinuous hτ

lemma IsAESquareIntegrable.limitProcess_stoppedProcess
    (hX : IsAESquareIntegrable X 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    𝓕.limitProcess (stoppedProcess X τ) P =ᵐ[P] 𝓕.stoppedValue' X τ P := by
  grw [𝓕.limitProcess_congr (stoppedProcess_congr hX.choose_spec.2),
    hX.choose_spec.1.limitProcess_stoppedProcess hτ, 𝓕.stoppedValue'_congr hX.choose_spec.2]

protected lemma IsSquareIntegrable.stoppedProcess
    [Approximable 𝓕 P] (hX : IsSquareIntegrable X 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    IsSquareIntegrable (stoppedProcess X τ) 𝓕 P := by
  borelize ι E
  apply isSquareIntegrable_of_limitProcess
  · exact hX.martingale.stoppedProcess (fun _ ↦ (hX.cadlag _).isRightContinuous) hτ
  · have : ClassD X 𝓕 P := hX.martingale.classD_iff_uniformIntegrable hX.isRightContinuous |>.2
        hX.uniformIntegrable
    simp_rw [stoppedProcess_eq_stoppedValue]
    exact this.uniformIntegrable.comp (fun t : ι ↦ ⟨fun ω ↦ min t (τ ω),
      (isStoppingTime_const 𝓕 t).min hτ, by simp⟩)
  · exact fun ω ↦ (hX.cadlag ω).stoppedProcess τ
  · rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
      eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simp) (by simp)
      𝓕.stronglyMeasurable_limit_process'.aestronglyMeasurable]
    calc
    ∫⁻ ω, ‖𝓕.limitProcess (MeasureTheory.stoppedProcess X τ) P ω‖ₑ ^ (ENNReal.toReal 2) ∂P
      = ∫⁻ ω, ‖𝓕.stoppedValue' X τ P ω‖ₑ ^ (ENNReal.toReal 2) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hX.limitProcess_stoppedProcess hτ] with ω h
      simp [h]
    _ ≤ ∫⁻ ω, (⨆ t, ‖X t ω‖ₑ) ^ (ENNReal.toReal 2) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hX.isAESquareIntegrable.ae_tendsto_limitProcess] with ω h1
      gcongr
      cases h : τ ω with
      | top =>
        simp only [h, Filtration.stoppedValue'_of_eq_top]
        grw [← ((continuous_eNorm.tendsto (𝓕.limitProcess X P ω)).comp h1).limsup_eq,
          limsup_le_iSup]
        simp
      | coe t =>
        simpa [h] using le_iSup (fun s ↦ ‖X s ω‖ₑ) t
    _ ≤ 4 * ∫⁻ ω, ‖𝓕.limitProcess X P ω‖ₑ ^ (ENNReal.toReal 2) ∂P := by
      grw [integral_iSup_norm_rpow_le hX.martingale hX.isRightContinuous (by simp)]
      simp [hX.iSup_lintegral_pow_two_eq]
      norm_num
    _ < ∞ := by
      apply ENNReal.mul_lt_top (by simp)
      rw [← eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simp) (by simp)
        𝓕.stronglyMeasurable_limit_process'.aestronglyMeasurable]
      exact hX.memLp_limitProcess.eLpNorm_lt_top

protected lemma IsAESquareIntegrable.stoppedProcess
    [Approximable 𝓕 P] (hX : IsAESquareIntegrable X 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    IsAESquareIntegrable (stoppedProcess X τ) 𝓕 P := by
  exact ⟨stoppedProcess hX.choose τ, hX.choose_spec.1.stoppedProcess hτ, by
    filter_upwards [hX.choose_spec.2] with ω h t
    simp [stoppedProcess, h]⟩

lemma IsAESquareIntegrable.memLp_two_stoppedValue'
    [Approximable 𝓕 P] (hX : IsAESquareIntegrable X 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    MemLp (𝓕.stoppedValue' X τ P) 2 P := by
  borelize E
  rw [← memLp_congr_ae (hX.limitProcess_stoppedProcess hτ)]
  exact (hX.stoppedProcess hτ).memLp_limitProcess

end IsSquareIntegrable

section SquareIntegrable

/-! ### The Hilbert space of square integrable martingales -/

/-- A process is a purely discontinuous square integrable martingale if it is square integrable
and orthogonal to every continuous square integrable martingale in the Hilbert space of
square integrable martingales. -/
def IsPurelyDiscontinuous [InnerProductSpace ℝ E]
  (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) : Prop :=
  IsAESquareIntegrable X 𝓕 P ∧
  ∀ Y, IsAESquareIntegrable Y 𝓕 P → (∀ᵐ ω ∂P, Continuous (Y · ω)) →
    P[fun ω ↦ ⟪𝓕.limitProcess X P ω, 𝓕.limitProcess Y P ω⟫] = 0

lemma IsPurelyDiscontinuous.congr [InnerProductSpace ℝ E]
    (hX : IsPurelyDiscontinuous X 𝓕 P) (h : X ≡ᵐ[P] Y) :
    IsPurelyDiscontinuous Y 𝓕 P := by
  refine ⟨hX.1.congr h, fun Z hZ1 hZ2 ↦ ?_⟩
  rw [← hX.2 Z hZ1 hZ2]
  apply integral_congr_ae
  filter_upwards [𝓕.limitProcess_congr h] with ω h
  rw [h]

variable [CompleteSpace E] [IsFiniteMeasure P]

section NormedSpace

variable [NormedSpace ℝ E]

variable (E P 𝓕) in
/-- The type of square integrable martingales, as a submodule of equivalence classes of
indistinguishable processes. -/
def squareIntegrableSubmodule : Submodule ℝ (Ω →ₚ[P, 𝓕] E) where
  carrier := {X | IsAESquareIntegrable X 𝓕 P}
  add_mem' {X Y} hX hY := (hX.add hY).congr (coeFn_add X Y).symm
  zero_mem' := IsAESquareIntegrable.const.congr coeFn_zero.symm
  smul_mem' c {X} hX := (hX.smul c).congr (coeFn_smul c X).symm

variable (E P 𝓕) in
/-- The type of square integrable martingales up to indistinguishability. -/
def SquareIntegrable : Type _ := squareIntegrableSubmodule E P 𝓕

instance : AddCommGroup (SquareIntegrable E P 𝓕) :=
  AddSubgroupClass.toAddCommGroup (squareIntegrableSubmodule E P 𝓕)

instance : Module ℝ (SquareIntegrable E P 𝓕) :=
  Submodule.module (squareIntegrableSubmodule E P 𝓕)

private
lemma SquareIntegrable.val_add (X Y : SquareIntegrable E P 𝓕) : (X + Y).val = X.val + Y.val :=
  Submodule.coe_add X Y

private
lemma SquareIntegrable.val_sub (X Y : SquareIntegrable E P 𝓕) : (X - Y).val = X.val - Y.val :=
  Submodule.coe_sub _ X Y

private
lemma SquareIntegrable.val_smul (X : SquareIntegrable E P 𝓕) (c : ℝ) : (c • X).val = c • X.val :=
  Submodule.coe_smul c X

private
lemma SquareIntegrable.val_neg (X : SquareIntegrable E P 𝓕) : (-X).val = -X.val :=
  Submodule.coe_neg _ X

private
lemma SquareIntegrable.val_zero : (0 : SquareIntegrable E P 𝓕).val = 0 :=
  Submodule.coe_zero

private
lemma SquareIntegrable.val_inj (X Y : SquareIntegrable E P 𝓕) : X = Y ↔ X.val = Y.val :=
  Subtype.ext_iff

/-- The equivalence class of a process that is indistinguishable from a square integrable
martingale. -/
noncomputable def SquareIntegrable.mk (X : ι → Ω → E) (hX : IsAESquareIntegrable X 𝓕 P) :
    SquareIntegrable E P 𝓕 :=
  ⟨.mk X hX.aestronglyAdapted, hX.congr (coeFn_mk X _).symm⟩

open scoped Classical in
/-- Given an equivalence class of square integrable martingales, this is a version that satisfies
`IsSquareIntegrable`. Don't use this directly, use the coercion system instead. -/
@[coe]
noncomputable def SquareIntegrable.out (X : SquareIntegrable E P 𝓕) : ι → Ω → E :=
  if h : ∃ Y, (∀ ω, Continuous (Y · ω)) ∧ IsSquareIntegrable Y 𝓕 P ∧ X.val ≡ᵐ[P] Y
    then h.choose
    else X.property.choose

noncomputable instance : CoeFun (SquareIntegrable E P 𝓕) (fun _ ↦ ι → Ω → E) where
  coe := SquareIntegrable.out

lemma SquareIntegrable.isSquareIntegrable_coe (X : SquareIntegrable E P 𝓕) :
    IsSquareIntegrable X 𝓕 P := by
  rw [out]
  split_ifs with h
  · exact h.choose_spec.2.1
  · exact X.property.choose_spec.1

lemma SquareIntegrable.isAESquareIntegrable_coe (X : SquareIntegrable E P 𝓕) :
    IsAESquareIntegrable X 𝓕 P := X.isSquareIntegrable_coe.isAESquareIntegrable

lemma SquareIntegrable.val_indist_coe (X : SquareIntegrable E P 𝓕) :
    X.val ≡ᵐ[P] ↑X := by
  rw [out]
  split_ifs with h
  · exact h.choose_spec.2.2
  · exact X.property.choose_spec.2

@[ext]
lemma SquareIntegrable.ext {X Y : SquareIntegrable E P 𝓕} (h : ↑X ≡ᵐ[P] ↑Y) :
    X = Y := by
  unfold SquareIntegrable
  ext
  grw [val_indist_coe, val_indist_coe, h]

lemma SquareIntegrable.coe_add (X Y : SquareIntegrable E P 𝓕) :
    ↑(X + Y) ≡ᵐ[P] ↑X + ↑Y := by
  grw [← val_indist_coe, val_add, coeFn_add, ← val_indist_coe, ← val_indist_coe]

lemma SquareIntegrable.coe_sub (X Y : SquareIntegrable E P 𝓕) :
    ↑(X - Y) ≡ᵐ[P] ↑X - ↑Y := by
  grw [← val_indist_coe, val_sub, coeFn_sub, val_indist_coe, val_indist_coe]

lemma SquareIntegrable.coe_smul (X : SquareIntegrable E P 𝓕) (c : ℝ) :
    ↑(c • X) ≡ᵐ[P] c • ↑X := by
  grw [← val_indist_coe, val_smul, coeFn_smul, val_indist_coe]

lemma SquareIntegrable.coe_neg (X : SquareIntegrable E P 𝓕) :
    ↑(-X) ≡ᵐ[P] -↑X := by
  grw [← val_indist_coe, val_neg, coeFn_neg, val_indist_coe]

private lemma SquareIntegrable.val_mk (X : ι → Ω → E) (hX : IsAESquareIntegrable X 𝓕 P)
    (h : AEStronglyAdapted X 𝓕 P) :
    (mk X hX).val = .mk X h := rfl

lemma SquareIntegrable.mk_indist (hX : IsAESquareIntegrable X 𝓕 P) :
    mk X hX ≡ᵐ[P] X := by
  grw [← val_indist_coe, val_mk X hX hX.aestronglyAdapted, coeFn_mk]

lemma SquareIntegrable.mk_eq_mk {hX : IsAESquareIntegrable X 𝓕 P}
    {hY : IsAESquareIntegrable Y 𝓕 P} :
    mk X hX = mk Y hY ↔ X ≡ᵐ[P] Y where
  mp h := by
    rw [SquareIntegrable.val_inj, mk, mk] at h
    rwa [AEEqProcess.mk_eq_mk] at h
  mpr h := by
    ext
    grw [mk_indist, mk_indist, h]

lemma SquareIntegrable.mk_add {hX : IsAESquareIntegrable X 𝓕 P}
    {hY : IsAESquareIntegrable Y 𝓕 P} :
    mk (X + Y) (hX.add hY) = mk X hX + mk Y hY := by
  ext
  grw [mk_indist, coe_add, mk_indist, mk_indist]

lemma SquareIntegrable.mk_sub {hX : IsAESquareIntegrable X 𝓕 P}
    {hY : IsAESquareIntegrable Y 𝓕 P} :
    mk (X - Y) (hX.sub hY) = mk X hX - mk Y hY := by
  ext
  grw [mk_indist, coe_sub, mk_indist, mk_indist]

variable (E P 𝓕) in
lemma SquareIntegrable.coe_const (c : E) :
    (mk (fun _ _ ↦ c) .const : SquareIntegrable E P 𝓕) ≡ᵐ[P] (fun _ _ ↦ c) :=
  mk_indist _

variable (E P 𝓕) in
lemma SquareIntegrable.coe_zero :
    (0 : SquareIntegrable E P 𝓕) ≡ᵐ[P] 0 := by
  grw [← val_indist_coe, val_zero, coeFn_zero]

variable [Nonempty ι]

open TopologicalSpace in
/-- Two modifications that are right-continuous are indistinguishable. -/
lemma indistinguishable_of_modification' {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X Y : T → Ω → E} [TopologicalSpace E] [T2Space E] [LinearOrder T] [TopologicalSpace T]
    [OrderTopology T] [SecondCountableTopology T]
    (hX : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hY : ∀ᵐ ω ∂P, IsRightContinuous (Y · ω))
    (h : ∀ t, X t =ᵐ[P] Y t) :
    X ≡ᵐ[P] Y := by
  -- `X` and `Y` coincide almost surely on a countable dense set `S` and at the points which are
  -- isolated on the right
  obtain ⟨S, hS_count, hS_dense⟩ := exists_countable_dense T
  have h_ae : ∀ᵐ ω ∂P, ∀ t ∈ S ∪ {t | 𝓝[>] t = ⊥}, X t ω = Y t ω :=
    (ae_ball_iff (hS_count.union countable_setOfPred_isolated_right)).2 fun t _ ↦ h t
  filter_upwards [hX, hY, h_ae] with ω hXω hYω hω t
  by_cases ht : 𝓝[>] t = ⊥
  · exact hω t (Or.inr ht)
  -- the other points are limits from the right of points of `S`
  have ht_mem : t ∈ closure (Set.Ioi t ∩ S) :=
    closure_minimal (hS_dense.open_subset_closure_inter isOpen_Ioi) isClosed_closure
      (mem_closure_iff_nhdsWithin_neBot.2 ⟨ht⟩)
  have : (𝓝[Set.Ioi t ∩ S] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 ht_mem
  exact tendsto_nhds_unique_of_eventuallyEq ((hXω t).mono Set.inter_subset_left)
    ((hYω t).mono Set.inter_subset_left)
    (eventually_nhdsWithin_of_forall fun s hs ↦ hω s (Or.inl hs.2))

variable [SecondCountableTopology ι] [OrderTopology ι] [HasRadonNikodymProp E]

variable (E P 𝓕) in
/-- The injection of square integrable martingales into the `L^2` space given by `X ↦ X ∞`.
This is a `LinearIsometryEquiv` onto the subspace of functions that are strongly measurable
with respect to `⨆ t, 𝓕 t`, see `SquareIntegrable.toL2Isom`. -/
noncomputable def SquareIntegrable.toL2 : SquareIntegrable E P 𝓕 →ₗ[ℝ] Lp E 2 P where
  toFun X := (isSquareIntegrable_coe X).memLp_limitProcess.toLp
  map_add' X Y := by
    rw [MemLp.toLp_congr _ _ (𝓕.limitProcess_congr (coe_add X Y)),
      MemLp.toLp_congr _ _ (IsAESquareIntegrable.limitProcess_add _ _), MemLp.toLp_add]
    · exact (isSquareIntegrable_coe X).memLp_limitProcess.add
        (isSquareIntegrable_coe Y).memLp_limitProcess
    · exact X.isAESquareIntegrable_coe
    · exact Y.isAESquareIntegrable_coe
    · exact (X.isSquareIntegrable_coe.add Y.isSquareIntegrable_coe).memLp_limitProcess
  map_smul' c X := by
    rw [MemLp.toLp_congr _ _ (𝓕.limitProcess_congr (coe_smul X c)),
      MemLp.toLp_congr _ _ (𝓕.limitProcess_smul _ _), MemLp.toLp_const_smul]
    · simp
    · exact (isSquareIntegrable_coe X).memLp_limitProcess
    · exact (isSquareIntegrable_coe X).memLp_limitProcess.const_smul c
    · exact ((isSquareIntegrable_coe X).smul c).memLp_limitProcess

lemma SquareIntegrable.toL2_def (X : SquareIntegrable E P 𝓕) :
    toL2 E P 𝓕 X = (isSquareIntegrable_coe X).memLp_limitProcess.toLp := rfl

lemma SquareIntegrable.toL2_ae_eq (X : SquareIntegrable E P 𝓕) :
    toL2 E P 𝓕 X =ᵐ[P] 𝓕.limitProcess X P := by
  rw [toL2_def]
  exact MemLp.coeFn_toLp _

lemma SquareIntegrable.injective_toL2 : Injective (toL2 E P 𝓕) := by
  rw [injective_iff_map_eq_zero]
  intro X hX
  rw [toL2_def, ← MemLp.toLp_zero, MemLp.toLp_eq_toLp_iff] at hX
  swap; · simp
  ext
  refine .trans ?_ (coe_zero _ _ _).symm
  refine indistinguishable_of_modification' ?_ ?_ fun t ↦ ?_
  · exact ae_of_all _ fun _ ↦ (isSquareIntegrable_coe _).cadlag _
      |>.isRightContinuous
  · exact ae_of_all _ fun _ ↦ IsRightContinuous.const
  grw [show (0 : ι → Ω → E) t = 0 from rfl, ← lpNorm_eq_zero _ two_ne_zero, ← toReal_eLpNorm,
    ENNReal.toReal_eq_zero_iff]
  · left
    suffices eLpNorm (X t) 2 P ≤ 0 by simp_all
    grw [le_iSup fun s ↦ eLpNorm (X s) 2 P,
      (isSquareIntegrable_coe _).iSup_eLpNorm_eq_eLpNorm_limitProcess, nonpos_iff_eq_zero,
      ← ofReal_lpNorm, ENNReal.ofReal_eq_zero, lpNorm_congr hX, lpNorm_zero]
    exact (isSquareIntegrable_coe _).memLp_limitProcess
  · exact (isSquareIntegrable_coe X).memLp_two t

noncomputable instance :
    NormedAddCommGroup (SquareIntegrable E P 𝓕) :=
  NormedAddCommGroup.induced _ _ (SquareIntegrable.toL2 E P 𝓕) SquareIntegrable.injective_toL2

lemma SquareIntegrable.norm_def {X : SquareIntegrable E P 𝓕} :
    ‖X‖ = lpNorm (𝓕.limitProcess X P) 2 P := by
  change ‖toL2 E P 𝓕 X‖ = _
  rw [toL2_def, Lp.norm_toLp, lpNorm]

lemma SquareIntegrable.enorm_def {X : SquareIntegrable E P 𝓕} :
    ‖X‖ₑ = eLpNorm (𝓕.limitProcess X P) 2 P := by
  rw [← ofReal_norm, norm_def, ofReal_lpNorm]
  exact (isSquareIntegrable_coe X).memLp_limitProcess

end NormedSpace

section InnerProductSpace

variable [InnerProductSpace ℝ E] [Nonempty ι] [SecondCountableTopology ι] [OrderTopology ι]

noncomputable instance :
    InnerProductSpace ℝ (SquareIntegrable E P 𝓕) :=
  InnerProductSpace.induced (SquareIntegrable.toL2 E P 𝓕)

lemma SquareIntegrable.inner_def {X Y : SquareIntegrable E P 𝓕} :
    ⟪X, Y⟫ = P[fun ω ↦ ⟪𝓕.limitProcess X P ω, 𝓕.limitProcess Y P ω⟫] := by
  rw [inner_induced_eq, toL2_def, toL2_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(isSquareIntegrable_coe X).memLp_limitProcess.coeFn_toLp,
    (isSquareIntegrable_coe Y).memLp_limitProcess.coeFn_toLp] with ω h1 h2
  simp_all

lemma IsAESquareIntegrable.inner_limitProcess_eq (hX : IsAESquareIntegrable X 𝓕 P)
    (hY : IsAESquareIntegrable Y 𝓕 P) :
    P[fun ω ↦ ⟪𝓕.limitProcess X P ω, 𝓕.limitProcess Y P ω⟫] =
      ⟪SquareIntegrable.mk X hX, .mk Y hY⟫ := by
  rw [SquareIntegrable.inner_def]
  apply integral_congr_ae
  filter_upwards [𝓕.limitProcess_congr (SquareIntegrable.mk_indist hX),
    𝓕.limitProcess_congr (SquareIntegrable.mk_indist hY)] with ω h1 h2
  simp_all

variable [OrderBot ι] [𝓕.IsRightContinuous]
  [𝓕.IsComplete P]

variable (𝓕) in
omit [Nonempty ι] in
lemma isSquareIntegrable_cadlagModif_condExp {X : Ω → E} (hX : MemLp X 2 P) :
    IsSquareIntegrable (cadlagModif (fun t ↦ P[X | 𝓕 t])) 𝓕 P where
  martingale := (martingale_condExp X 𝓕 P).martingale_cadlagModif
  cadlag := isCadlag_cadlagModif
  bounded := by
    refine (iSup_le fun i ↦ ?_).trans_lt hX.eLpNorm_lt_top
    grw [eLpNorm_congr_ae ((martingale_condExp X 𝓕 P).cadlagModif_ae_eq i),
      eLpNorm_condExp_le_eLpNorm _ (by simp)]

/-- The `LinearIsometryEquiv` between square integrable martingales and
the type of `L^2` random variables that are strongly measurable with respect to `⨆ t, 𝓕 t`,
given by `X ↦ X ∞`. -/
noncomputable def SquareIntegrable.toL2Isom :
    SquareIntegrable E P 𝓕 ≃ₗᵢ[ℝ] lpMeas E ℝ (⨆ t, 𝓕 t) 2 P where
  toFun X := ⟨toL2 E P 𝓕 X, by
    rw [mem_lpMeas_iff_aestronglyMeasurable, aestronglyMeasurable_congr (toL2_ae_eq X)]
    exact 𝓕.stronglyMeasurable_limitProcess.aestronglyMeasurable
  ⟩
  invFun X := mk (cadlagModif (fun t ↦ P[X.val | 𝓕 t]))
    (isSquareIntegrable_cadlagModif_condExp 𝓕 (Lp.memLp X.val)).isAESquareIntegrable
  map_add' := by simp
  map_smul' := by simp
  left_inv X := by
    ext
    refine indistinguishable_of_modification' ?_ ?_ (fun t ↦ ?_)
    · exact ae_of_all _ (isSquareIntegrable_coe _).isRightContinuous
    · exact ae_of_all _ (isSquareIntegrable_coe _).isRightContinuous
    simp only
    grw [(mk_indist ?_).ae_eq_eval, (martingale_condExp _ 𝓕 P).cadlagModif_ae_eq,
      toL2_def, MemLp.coeFn_toLp,
      X.isSquareIntegrable_coe.condExp_limitProcess_ae_eq]
    exact isSquareIntegrable_cadlagModif_condExp 𝓕 (Lp.memLp _) |>.isAESquareIntegrable
  right_inv X := by
    ext
    simp only
    grw [toL2_def, MemLp.coeFn_toLp, 𝓕.limitProcess_congr (mk_indist _)]
    -- the càdlàg modification is a right-continuous martingale which is closed by `X`, hence it
    -- converges almost surely to `X`
    have hY := isSquareIntegrable_cadlagModif_condExp 𝓕 (Lp.memLp X.val)
    have h_tendsto := hY.martingale.ae_tendsto_of_ae_eq_condExp hY.isRightContinuous X.property
      ((Lp.memLp X.val).integrable (by simp)) (martingale_condExp X.val 𝓕 P).cadlagModif_ae_eq
    filter_upwards [h_tendsto, hY.ae_tendsto_limitProcess] with ω h1 h2
    exact tendsto_nhds_unique h2 h1
  norm_map' X := rfl

instance instCompleteSpaceSquareIntegrable : CompleteSpace (SquareIntegrable E P 𝓕) :=
  haveI : Fact (⨆ t, 𝓕 t ≤ mΩ) := ⟨iSup_le 𝓕.le⟩
  SquareIntegrable.toL2Isom.toIsometryEquiv.completeSpace

end InnerProductSpace

end SquareIntegrable

section LocallySquareIntegrable

variable [NormedSpace ℝ E]

/-- A stochastic process is locally square-integrable if it satisfies the square-integrable
martingale property locally. -/
def IsLocallySquareIntegrable [OrderBot ι] [OrderTopology ι]
    (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω := by volume_tac) : Prop :=
  Locally (fun Y ↦ IsSquareIntegrable Y 𝓕 P) 𝓕 X P

lemma IsSquareIntegrable.isLocallySquareIntegrable [OrderBot ι] [OrderTopology ι]
    (hX : IsSquareIntegrable X 𝓕 P) :
    IsLocallySquareIntegrable X 𝓕 P :=
  Locally.of_prop hX

/-- A locally square-integrable martingale has locally submartingale squared norm. -/
lemma IsLocallySquareIntegrable.isLocalSubmartingale_sq_norm [SigmaFiniteFiltration P 𝓕]
    [OrderBot ι] [OrderTopology ι] [CompleteSpace E]
    (hX : IsLocallySquareIntegrable X 𝓕 P) :
    IsLocalSubmartingale (fun t ω ↦ ‖X t ω‖ ^ 2) 𝓕 P := by
  have h_stopped_sq_norm {τ : Ω → WithTop ι} :
      stoppedProcess (fun t ↦ {ω | ⊥ < τ ω}.indicator (fun ω ↦ ‖X t ω‖ ^ 2)) τ =
        fun t ω ↦ ‖stoppedProcess (fun t ↦ {ω | ⊥ < τ ω}.indicator (X t)) τ t ω‖ ^ 2 := by
    ext t ω
    by_cases hτ : ⊥ < τ ω <;> simp [stoppedProcess, hτ]
  unfold IsLocalSubmartingale
  change Locally (fun Y : ι → Ω → ℝ ↦ Submartingale Y 𝓕 P ∧
      ∀ ω, IsCadlag (Y · ω)) 𝓕 (fun t ω ↦ ‖X t ω‖ ^ 2) P
  refine ⟨hX.localSeq, hX.isLocalizingSequence_localSeq, fun n ↦ ?_⟩
  have hXn := hX.stoppedProcess_localSeq n
  constructor
  · simpa [h_stopped_sq_norm] using hXn.submartingale_sq_norm
  · intro ω
    simpa [h_stopped_sq_norm] using IsCadlag.norm_sq (hXn.cadlag ω)

/-- Square integrable martingales are a stable class. -/
lemma isStable_isSquareIntegrable [OrderBot ι] [OrderTopology ι] [SecondCountableTopology ι]
    [TopologicalSpace.PseudoMetrizableSpace ι] [CompleteSpace E] [IsFiniteMeasure P]
    [Approximable 𝓕 P] :
    IsStable 𝓕 fun X : ι → Ω → E ↦ IsSquareIntegrable X 𝓕 P := by
  intro X hX τ hτ
  obtain ⟨h_mart, h_cadlag⟩ := isStable_martingale X ⟨hX.martingale, hX.cadlag⟩ τ hτ
  refine ⟨h_mart, h_cadlag, lt_of_le_of_lt (iSup_le fun i ↦ ?_) hX.bounded⟩
  -- by optional sampling, the stopped process at time `i` is a conditional expectation of the
  -- value at time `i` of the martingale `Z = 𝟙_{⊥ < τ} X`
  let Z : ι → Ω → E := fun i ↦ {ω | ⊥ < τ ω}.indicator (X i)
  have hZ : Martingale Z 𝓕 P := hX.martingale.indicator (hτ.measurableSet_gt ⊥)
  have hZ_RC (ω : Ω) : IsRightContinuous (Z · ω) :=
    rightContinuous_indicator (fun ω ↦ (hX.cadlag ω).isRightContinuous) _ ω
  have hσ : IsStoppingTime 𝓕 (fun ω ↦ min (i : WithTop ι) (τ ω)) :=
    (isStoppingTime_const 𝓕 i).min hτ
  calc eLpNorm (stoppedProcess Z τ i) 2 P
    _ = eLpNorm (P[Z i | hσ.measurableSpace]) 2 P := by
      rw [stoppedProcess_eq_stoppedValue]
      exact eLpNorm_congr_ae
        (hZ.stoppedValue_ae_eq_condExp_of_le_const' hZ_RC hσ fun ω ↦ min_le_left _ _)
    _ ≤ eLpNorm (Z i) 2 P := eLpNorm_condExp_le_eLpNorm _ (by simp)
    _ ≤ eLpNorm (X i) 2 P :=
      eLpNorm_indicator_le _ (MeasurableSet.nullMeasurableSet (𝓕.le ⊥ _ (hτ.measurableSet_gt ⊥)))
    _ ≤ ⨆ i, eLpNorm (X i) 2 P := le_iSup (fun i ↦ eLpNorm (X i) 2 P) i

end LocallySquareIntegrable

end LinearOrder

section ConditionallyCompleteLinearOrderBot

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [NormedSpace ℝ E]
  {X : ι → Ω → E} {𝓕 : Filtration ι mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous] [IsFiniteMeasure P]
  [Approximable 𝓕 P]

@[simp]
lemma isLocallySquareIntegrable_of_isEmpty [IsEmpty Ω]
    (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    IsLocallySquareIntegrable X 𝓕 P := by
  refine IsSquareIntegrable.isLocallySquareIntegrable ?_
  exact isSquareIntegrable_of_isEmpty _ _ _

lemma _root_.MeasureTheory.Martingale.isLocallySquareIntegrable_of_jump_le
    [PolishSpace ι] [CompleteSpace E]
    (hX : Martingale X 𝓕 P) (h_cadlag : ∀ ω, IsCadlag (X · ω))
    {C : ℝ} (h_jump : ∀ t ω, ‖Δ (X · ω) t‖ ≤ C) :
    IsLocallySquareIntegrable X 𝓕 P := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · exact isLocallySquareIntegrable_of_isEmpty _ _ _
  let τ : ℕ → Ω → WithTop ι := fun n ↦ leastGE (fun i ω ↦ ‖X i ω‖) n
  refine ⟨τ, isLocalizingSequence_leastGE 𝓕 hX.stronglyAdapted.norm (fun ω ↦ (h_cadlag ω).norm),
    fun n ↦ ?_⟩
  let Y := (stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (X i)) (τ n))
  have hX_lt {t : ι} {ω : Ω} (ht : t < τ n ω) : ‖X t ω‖ < n := by
    unfold τ leastGE at ht -- todo: missing lemma about lt_leastGE?
    have := Function.notMem_of_lt_hittingAfter (by simp) ht
    grind
  have hY_le t ω : ‖Y t ω‖ ≤ (n : ℝ) + ‖Δ (X · ω) (τ n ω).untopA‖ :=
    stoppedAtNorm_le_add_jump h_cadlag t ω (by simp)
  borelize ι E
  have h_stop : IsStoppingTime 𝓕 (τ n) := by
    refine IsStronglyProgressive.isStoppingTime_leastGE P (IsStronglyProgressive.norm ?_) (n : ℝ)
      (𝓕 := 𝓕)
    exact StronglyAdapted.isStronglyProgressive_of_rightContinuous hX.stronglyAdapted
      fun ω ↦ (h_cadlag ω).isRightContinuous
  have hY : Martingale Y 𝓕 P :=
    hX.stoppedProcess_indicator (fun ω ↦ (h_cadlag ω).isRightContinuous) h_stop
  refine isSquareIntegrable_of_le_const (C := NNReal.mk (P.real .univ ^ (2 : ℝ)⁻¹ * (n +  C)) ?_)
    hY ?_ fun i ↦ ?_
  · exact isStable_isCadlag (𝓕 := 𝓕) X h_cadlag (τ n) h_stop
  · suffices 0 ≤ C by positivity
    let ω₀ := hΩ.some
    specialize h_jump ⊥ ω₀
    exact (norm_nonneg _).trans h_jump
  · rw [ENNReal.coe_nnreal_eq, NNReal.coe_mk, ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      Measure.real_def, ENNReal.ofReal_toReal (by simp)]
    refine eLpNorm_le_of_ae_bound ((hY.stronglyMeasurable i).mono (𝓕.le i)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    grw [hY_le _ ω]
    gcongr
    exact h_jump _ _

lemma _root_.MeasureTheory.Martingale.isLocallySquareIntegrable_of_continuous
    [PolishSpace ι] [CompleteSpace E] [DenselyOrdered ι]
    (hX : Martingale X 𝓕 P) (h_cont : ∀ ω, Continuous (X · ω)) :
    IsLocallySquareIntegrable X 𝓕 P := by
  refine hX.isLocallySquareIntegrable_of_jump_le (fun ω ↦ (h_cont ω).isCadlag) (fun t ω ↦ ?_)
    (C := 0)
  by_cases hτ_bot : t = ⊥
  · simp [hτ_bot]
  rw [(h_cont ω).continuousAt.jump_eq_zero]
  · simp
  · suffices (𝓝[<] t).NeBot from this.ne
    refine nhdsLT_neBot_of_exists_lt ?_
    exact ⟨⊥, by grind⟩

omit [NormedSpace ℝ E] [𝓕.IsRightContinuous] in
lemma isStable_jump_le {C : ℝ} (hC : 0 ≤ C) :
    IsStable 𝓕 fun X : ι → Ω → E ↦ ∀ t ω, ‖Δ (X · ω) t‖ ≤ C := by
  suffices IsStable 𝓕 fun X ↦ ∀ ω i, ‖Δ (X · ω) i‖ ≤ C by
    convert this
    exact ⟨fun h i ω ↦ h ω i, fun h ω i ↦ h i ω⟩
  refine isStable_pathwise (fun (X : ι → E) i ↦ ‖Δ X i‖ ≤ C) (𝓕 := 𝓕) (fun i ↦ ?_) ?_ ?_
  · simp [hC]
  · intro X i hX j hij
    cases lt_or_eq_of_le hij with
    | inl hij =>
      suffices Δ (fun x ↦ X (min x i)) j = 0 by simp [this, hC]
      unfold jump
      split_ifs with h
      · simp only [hij.le, inf_of_le_right]
        rw [min_eq_right]
        · simp
        · by_contra! h_lt
          have h_covBy := h.choose_spec.2 h_lt
          grind
      · have ht_ne_bot : 𝓝[<] j ≠ ⊥ := by
          rw [ne_eq, nhdsLT_eq_bot_iff]
          simp only [isBot_iff_eq_bot, h, or_false]
          intro ht_bot
          simp [ht_bot] at hij
        simp only [hij.le, inf_of_le_right]
        rw [leftLim_congr' (g := fun _ ↦ X i)]
        · have : (𝓝[<] j).NeBot := ⟨ht_ne_bot⟩
          simp [leftLim_eq_of_tendsto (y := X i) tendsto_const_nhds]
        · exact ht_ne_bot
        · rw [eventuallyEq_nhdsWithin_iff]
          filter_upwards [eventually_gt_nhds hij] with s hsτ hst
          rw [min_eq_right]
          exact hsτ.le
        · rw [min_eq_right hij.le]
    | inr h =>
      convert hX j using 2
      rw [jump_congr]
      grind
  · intro X Y i ⟨k, hik, hk⟩
    rw [jump_congr]
    intro s hsi
    exact hk s (hsi.trans_lt hik)

omit [NormedSpace ℝ E] [𝓕.IsRightContinuous] [IsFiniteMeasure P] [Approximable 𝓕 P] in
lemma locally_jump_le_iff {C : ℝ} (hC : 0 ≤ C) {X : ι → Ω → E} :
    Locally (fun X ↦ ∀ t ω, ‖Δ (X · ω) t‖ ≤ C) 𝓕 X P ↔ ∀ᵐ ω ∂P, ∀ t, ‖Δ (X · ω) t‖ ≤ C := by
  have h := locally_iff_ae (fun (X : ι → E) t ↦ ‖Δ X t‖ ≤ C) ?_ ?_ (𝓕 := 𝓕) (P := P) (X := X)
  rotate_left
  · simp [hC]
  · intro X Y i ⟨k, hik, hk⟩
    rw [jump_congr]
    intro s hsi
    exact hk s (hsi.trans_lt hik)
  rw [← h]
  congr!
  exact ⟨fun h ω t ↦ h t ω, fun h t ω ↦ h ω t⟩

lemma IsLocalMartingale.isLocallySquareIntegrable_of_jump_le
    [PolishSpace ι] [CompleteSpace E]
    (hX : IsLocalMartingale X 𝓕 P) {C : ℝ} (hC : 0 ≤ C)
    (h_jump : ∀ᵐ ω ∂P, ∀ t, ‖Δ (X · ω) t‖ ≤ C) :
    IsLocallySquareIntegrable X 𝓕 P := by
  borelize ι E
  rw [← locally_jump_le_iff (𝓕 := 𝓕) hC] at h_jump
  refine IsStable.locally_induction₂'
    (r := fun X : ι → Ω → E ↦ Martingale X 𝓕 P ∧ ∀ ω, IsCadlag (X · ω))
    (p := fun X : ι → Ω → E ↦ ∀ t ω, ‖Δ (X · ω) t‖ ≤ C) ?_ isStable_martingale
    (isStable_jump_le hC) isStable_isSquareIntegrable hX h_jump
  intro X hX hX_jump
  exact hX.1.isLocallySquareIntegrable_of_jump_le hX.2 hX_jump

lemma IsLocalMartingale.isLocallySquareIntegrable_of_continuous [DenselyOrdered ι]
    [PolishSpace ι] [CompleteSpace E]
    (hX : IsLocalMartingale X 𝓕 P) (h_cont : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    IsLocallySquareIntegrable X 𝓕 P := by
  borelize ι E
  rw [← locally_continuous_iff (𝓕 := 𝓕)] at h_cont
  refine IsStable.locally_induction₂'
    (r := fun X : ι → Ω → E ↦ Martingale X 𝓕 P ∧ ∀ ω, IsCadlag (X · ω))
    (p := fun X : ι → Ω → E ↦ ∀ ω, Continuous (X · ω)) ?_ isStable_martingale
    isStable_continuous isStable_isSquareIntegrable hX h_cont
  intro X hX hX_cont
  exact hX.1.isLocallySquareIntegrable_of_continuous hX_cont

end ConditionallyCompleteLinearOrderBot

end ProbabilityTheory

/-! ### The square of a real square-integrable martingale -/

namespace ProbabilityTheory.IsSquareIntegrable

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {M : ι → Ω → ℝ}

section LinearOrder

variable [LinearOrder ι] [TopologicalSpace ι] {𝓕 : Filtration ι mΩ}

/-- The square of a square-integrable martingale is integrable. -/
lemma integrable_pow_two (hM : IsSquareIntegrable M 𝓕 P) (t : ι) :
    Integrable (fun ω ↦ M t ω ^ 2) P := by
  simpa only [Real.norm_eq_abs, sq_abs] using hM.integrable_sq t

/-- The square of a square-integrable martingale is a submartingale. -/
lemma submartingale_pow_two [IsFiniteMeasure P] (hM : IsSquareIntegrable M 𝓕 P) :
    Submartingale (M ^ 2) 𝓕 P := by
  have h := hM.submartingale_sq_norm
  simp only [Real.norm_eq_abs, sq_abs] at h
  exact h

end LinearOrder

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {𝓕 : Filtration ι mΩ} [IsFiniteMeasure P]
  [𝓕.IsComplete P] [𝓕.IsRightContinuous]

/-- The square of a square-integrable martingale is of class D: `sup_t M_t²` is integrable by
Doob's `L²` inequality. -/
lemma classD_pow_two (hM : IsSquareIntegrable M 𝓕 P) : ClassD (M ^ 2) 𝓕 P := by
  refine classD_of_lintegral_iSup_lt_top
    (fun t ↦ (continuous_pow 2).comp_stronglyMeasurable (hM.martingale.stronglyAdapted t))
    (fun ω ↦ ((hM.cadlag ω).continuous_comp (continuous_pow 2)).isRightContinuous) ?_
  -- Doob's `L²` inequality: `(∫ (sup_t |M_t|)²)^{1/2} ≤ 2 ‖M_∞‖₂ < ∞`
  have h_fin : ∫⁻ ω, (⨆ t, ‖M t ω‖ₑ) ^ 2 ∂P < ∞ := by
    have h := hM.integral_iSup_norm_rpow_rpow_inv_le_limitProcess.trans_lt
      (ENNReal.mul_lt_top (by simp) hM.memLp_limitProcess.eLpNorm_lt_top)
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 h
  refine lt_of_le_of_lt (lintegral_mono fun ω ↦ iSup_le fun t ↦ ?_) h_fin
  rw [Pi.pow_apply, Pi.pow_apply, eNorm_pow]
  exact pow_le_pow_left₀ zero_le (le_iSup (fun t ↦ ‖M t ω‖ₑ) t) 2

end ProbabilityTheory.IsSquareIntegrable
