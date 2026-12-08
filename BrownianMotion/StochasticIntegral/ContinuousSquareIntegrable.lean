/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/
module

public import BrownianMotion.StochasticIntegral.ElementaryIntegralJump
public import BrownianMotion.StochasticIntegral.SquareIntegrable

/-!
# Continuous square integrable martingales

A square integrable martingale is *continuous* if its paths have no jumps: `Δ (X · ω) t = 0` for
all `t` and `ω`, with the order convention of `Function.jump`. For càdlàg paths on a densely
ordered index this is continuity of the paths; on `ℕ` it means that the martingale is constant,
which is the right notion there (every path on `ℕ` is continuous for the discrete topology).

## Main definitions

* `continuousSquareIntegrable`: the closed subspace `ℳ²_c` of square integrable martingales
  without jumps.
* `IsPurelyDiscontinuous`: square integrable martingales orthogonal to `ℳ²_c`.
* `continuousPart`, `discontinuousPart`: the decomposition `X = Xᶜ + Xᵈ`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Filter Function TopologicalSpace MeasureTheory.AEEqProcess
open scoped Topology ENNReal RealInnerProductSpace

variable {ι Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [ConditionallyCompleteLinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] {X Y Z : ι → Ω → E}
  {𝓕 : Filtration ι mΩ} {τ : Ω → WithTop ι} [CompleteSpace E] [IsFiniteMeasure P]

section ToContinuous

omit [CompleteSpace E] [IsFiniteMeasure P]

variable [NormedSpace ℝ E]

open scoped Classical in
/-- If `hX : IsAESquareIntegrable X 𝓕 P` and the paths of `X` almost surely have no jumps, then
`hX.toContinuous X` has no jumps for every `ω`, satisfies `IsSquareIntegrable` and is
indistinguishable from `X`. "Continuous" processes are processes without jumps (`Δ = 0`): this is
continuity for càdlàg paths on a densely ordered index, and the right notion on `ℕ`. -/
noncomputable def IsAESquareIntegrable.toContinuous
    (X : ι → Ω → E) (hX : IsAESquareIntegrable X 𝓕 P) (t : ι) (ω : Ω) : E :=
  if ∀ s, Δ (hX.choose · ω) s = 0 then hX.choose t ω else 0

lemma IsAESquareIntegrable.jump_toContinuous_eq_zero
    (hX : IsAESquareIntegrable X 𝓕 P) (ω : Ω) (t : ι) :
    Δ (hX.toContinuous X · ω) t = 0 := by
  by_cases h : ∀ s, Δ (hX.choose · ω) s = 0
  · simp [toContinuous, h]
  · simp [toContinuous, h]

omit [OrderTopology ι] in
lemma IsAESquareIntegrable.isCadlag_toContinuous (hX : IsAESquareIntegrable X 𝓕 P) (ω : Ω) :
    IsCadlag (hX.toContinuous X · ω) := by
  by_cases h : ∀ s, Δ (hX.choose · ω) s = 0
  · simpa [toContinuous, h] using hX.choose_spec.1.cadlag ω
  · simp [toContinuous, h]

omit [OrderTopology ι] in
lemma IsAESquareIntegrable.indist_toContinuous (hX1 : ∀ᵐ ω ∂P, ∀ t, Δ (X · ω) t = 0)
    (hX2 : IsAESquareIntegrable X 𝓕 P) :
    X ≡ᵐ[P] hX2.toContinuous X := by
  filter_upwards [hX1, hX2.choose_spec.2] with ω h1 h2
  simp_rw [h2] at h1
  simp [toContinuous, h1, h2]

end ToContinuous

section PurelyDiscontinuous

omit [CompleteSpace E] [IsFiniteMeasure P]

/-- A process is a purely discontinuous square integrable martingale if it is square integrable
and orthogonal to every continuous square integrable martingale in the Hilbert space of
square integrable martingales. Continuous martingales are those without jumps (`Δ = 0`), which
for càdlàg paths on a densely ordered index means continuous paths. -/
def IsPurelyDiscontinuous [InnerProductSpace ℝ E]
  (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) : Prop :=
  IsAESquareIntegrable X 𝓕 P ∧
  ∀ Y, IsAESquareIntegrable Y 𝓕 P → (∀ᵐ ω ∂P, ∀ t, Δ (Y · ω) t = 0) →
    P[fun ω ↦ ⟪𝓕.limitProcess X P ω, 𝓕.limitProcess Y P ω⟫] = 0

omit [OrderTopology ι] in
lemma IsPurelyDiscontinuous.congr [InnerProductSpace ℝ E]
    (hX : IsPurelyDiscontinuous X 𝓕 P) (h : X ≡ᵐ[P] Y) :
    IsPurelyDiscontinuous Y 𝓕 P := by
  refine ⟨hX.1.congr h, fun Z hZ1 hZ2 ↦ ?_⟩
  rw [← hX.2 Z hZ1 hZ2]
  apply integral_congr_ae
  filter_upwards [𝓕.limitProcess_congr h] with ω h
  rw [h]

end PurelyDiscontinuous

omit [CompleteSpace E] in
/-- Stopping a path without jumps gives a path without jumps.
TODO: move to `BrownianMotion/StochasticIntegral/Jump.lean`. -/
lemma jump_stoppedProcess_eq_zero [Nonempty ι] {ω : Ω} (h : ∀ t, Δ (X · ω) t = 0)
    (τ : Ω → WithTop ι) (t : ι) :
    Δ (stoppedProcess X τ · ω) t = 0 := by
  cases hτ : τ ω with
  | top =>
    rw [show (stoppedProcess X τ · ω) = (X · ω) from funext fun s ↦ by simp [stoppedProcess, hτ]]
    exact h t
  | coe a =>
    rw [show (stoppedProcess X τ · ω) = fun s ↦ X (min a s) ω from funext fun s ↦ by
        simp only [stoppedProcess, hτ, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe,
          min_comm],
      jump_comp_min (f := fun s ↦ X s ω) a]
    split_ifs <;> simp [h t]

/-! ### Continuous square integrable martingales -/

section NormedSpace

variable [NormedSpace ℝ E]

variable (E P 𝓕) in
/-- The set of continuous square integrable martingales, as a submodule of the type of
square-integrable martingales, see `SquareIntegrable`. -/
def continuousSquareIntegrable : Submodule ℝ (SquareIntegrable E P 𝓕) where
  carrier :=
    {X | ∃ Y : ι → Ω → E, (∀ ω t, Δ (Y · ω) t = 0) ∧ IsSquareIntegrable Y 𝓕 P ∧ X ≡ᵐ[P] Y}
  add_mem' := by
    rintro X Y ⟨X', hX1, hX2, hX3⟩ ⟨Y', hY1, hY2, hY3⟩
    refine ⟨X' + Y', fun ω t ↦ ?_, hX2.add hY2, ?_⟩
    · rw [show (fun s ↦ (X' + Y') s ω) = (X' · ω) + (Y' · ω) from rfl,
        jump_add ((hX2.cadlag ω).tendsto_nhdsLT t) ((hY2.cadlag ω).tendsto_nhdsLT t), hX1, hY1,
        add_zero]
    · grw [← hX3, ← hY3, SquareIntegrable.coe_add]
  zero_mem' := ⟨0, fun _ _ ↦ jump_zero', .const, SquareIntegrable.coe_zero E P 𝓕⟩
  smul_mem' := by
    rintro c X ⟨X', hX1, hX2, hX3⟩
    refine ⟨c • X', fun ω t ↦ ?_, hX2.smul c, ?_⟩
    · rw [show (fun s ↦ (c • X') s ω) = fun s ↦ (c • ContinuousLinearMap.id ℝ E) (X' s ω) from rfl,
        ContinuousLinearMap.jump_comp _ ((hX2.cadlag ω).tendsto_nhdsLT t), hX1, map_zero]
    · grw [SquareIntegrable.coe_smul X c, hX3]

/-- The paths of an element of `ℳ²_c` almost surely have no jumps. -/
lemma ae_jump_coe_eq_zero {X : SquareIntegrable E P 𝓕}
    (hX : X ∈ continuousSquareIntegrable E P 𝓕) :
    ∀ᵐ ω ∂P, ∀ t, Δ (X · ω) t = 0 := by
  obtain ⟨Y, hY1, -, hY3⟩ := hX
  filter_upwards [hY3] with ω h t
  rw [show (X · ω) = (Y · ω) from funext h]
  exact hY1 ω t

omit [IsFiniteMeasure P] [OrderTopology ι] in
lemma IsAESquareIntegrable.isSquareIntegrable_toContinuous [h𝓕 : 𝓕.IsComplete P]
    (hX1 : ∀ᵐ ω ∂P, ∀ t, Δ (X · ω) t = 0) (hX2 : IsAESquareIntegrable X 𝓕 P) :
    IsSquareIntegrable (hX2.toContinuous X) 𝓕 P := by
  have obv : ∀ᵐ ω ∂P, ∀ t, Δ (hX2.choose · ω) t = 0 := by
    filter_upwards [hX2.choose_spec.2, hX1] with ω h h'
    simpa [← h]
  refine ⟨hX2.choose_spec.1.martingale.congr (fun t ↦ ?_) (fun t ↦ ?_),
    fun ω ↦ hX2.isCadlag_toContinuous ω, ?_⟩
  · obtain ⟨f, hf⟩ := hX2.choose_spec.1.martingale.stronglyAdapted t
    let s := {ω | ∀ t, Δ (hX2.choose · ω) t = 0}
    have hs : MeasurableSet[𝓕 t] s := (h𝓕.measurableSet_of_null obv t).of_compl
    refine ⟨fun n ↦ @SimpleFunc.piecewise Ω E (𝓕 t) s hs (f n) (@SimpleFunc.const Ω E (𝓕 t) 0),
      fun ω ↦ ?_⟩
    by_cases hω : ∀ t, Δ (hX2.choose · ω) t = 0
    · simpa [s, hω, toContinuous] using hf ω
    · simp [s, hω, toContinuous]
  · filter_upwards [obv] with ω h
    simp [toContinuous, h]
  · have h_eq : ⨆ i, eLpNorm (hX2.toContinuous X i) 2 P = ⨆ i, eLpNorm (hX2.choose i) 2 P := by
      congr with i
      rw [← eLpNorm_congr_ae ((hX2.indist_toContinuous hX1).ae_eq_eval i),
        eLpNorm_congr_ae (hX2.choose_spec.2.ae_eq_eval i)]
    rw [h_eq]
    exact hX2.choose_spec.1.bounded

/-- A square integrable martingale whose paths almost surely have no jumps belongs to `ℳ²_c`. -/
lemma mem_continuousSquareIntegrable [𝓕.IsComplete P] {X : SquareIntegrable E P 𝓕}
    (hX : ∀ᵐ ω ∂P, ∀ t, Δ (X · ω) t = 0) : X ∈ continuousSquareIntegrable E P 𝓕 :=
  ⟨X.isAESquareIntegrable_coe.toContinuous X,
    X.isAESquareIntegrable_coe.jump_toContinuous_eq_zero,
    X.isAESquareIntegrable_coe.isSquareIntegrable_toContinuous hX,
    X.isAESquareIntegrable_coe.indist_toContinuous hX⟩

/-- A square integrable martingale whose paths almost surely have no jumps belongs to `ℳ²_c`. -/
lemma IsAESquareIntegrable.mk_mem_continuousSquareIntegrable [𝓕.IsComplete P]
    (hX1 : IsAESquareIntegrable X 𝓕 P) (hX2 : ∀ᵐ ω ∂P, ∀ t, Δ (X · ω) t = 0) :
    .mk X hX1 ∈ continuousSquareIntegrable E P 𝓕 := by
  apply mem_continuousSquareIntegrable
  filter_upwards [hX2, SquareIntegrable.mk_indist hX1] with ω h1 h2 t
  rw [show (SquareIntegrable.mk X hX1 · ω) = (X · ω) from funext fun s ↦ h2 s]
  exact h1 t

variable [SecondCountableTopology ι] [HasRadonNikodymProp E]

/-- If `M` is a sequence of square integrable martingales that converges to `N` in
`SquareIntegrable E P 𝓕`, then there exists `φ : ℕ → ℕ` increasing such that almost surely,
`M n` converges to `N` uniformly. This is needed to show that the space of continuous
square integrable martingales is closed. -/
lemma exists_subsequence_ae_tendsto_uniformly {M : ℕ → ι → Ω → E} {N : ι → Ω → E}
    (hM : ∀ n, IsAESquareIntegrable (M n) 𝓕 P) (hN : IsAESquareIntegrable N 𝓕 P)
    (h : Tendsto (fun n ↦ eLpNorm (𝓕.limitProcess (M n) P - 𝓕.limitProcess N P) 2 P) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ᵐ ω ∂P, TendstoUniformly (fun n t ↦ M (φ n) t ω) (N · ω) atTop) := by
  obtain hι | _ := isEmpty_or_nonempty ι
  · refine ⟨id, strictMono_id, ae_of_all _ fun _ ↦ ?_⟩
    rw [← tendstoUniformlyOn_univ, Set.univ_eq_empty_iff.2 hι]
    exact tendstoUniformlyOn_empty
  -- We can find a subsequence such that `‖(M (φ n))∞ - N∞‖ₑ ≤ (1 / 2) ^ n`
  have h1 n : ∃ k, ∀ l ≥ k,
      eLpNorm (𝓕.limitProcess (M l) P - 𝓕.limitProcess N P) 2 P ≤ (1 / 2) ^ n := by
    rw [ENNReal.tendsto_atTop_zero] at h
    exact h _ (ENNReal.pow_pos (ENNReal.div_pos (by simp) (by simp)) n)
  obtain ⟨φ, mφ, hφ⟩ := extraction_forall_of_eventually' h1
  have aem_iSup n : AEMeasurable (fun ω ↦ ⨆ t, ‖M (φ n) t ω - N t ω‖ₑ) P := by
    refine ⟨fun ω ↦ ⨆ t, ‖(hM (φ n)).choose t ω - hN.choose t ω‖ₑ, ?_, ?_⟩
    · suffices Measurable (⨆ t, fun ω ↦ ‖(hM (φ n)).choose t ω - hN.choose t ω‖ₑ) by
        convert this with ω
        simp
      refine measurable_iSup_of_rightContinuous (fun ω ↦ ?_) (fun ω ↦ ?_)
      · exact (((hM (φ n)).choose_spec.1.sub hN.choose_spec.1).isRightContinuous ω).continuous_comp
          continuous_eNorm
      · exact (continuous_eNorm.comp_stronglyMeasurable ((hM (φ n)).choose_spec.1.sub
          hN.choose_spec.1).martingale.stronglyMeasurable').measurable
    · filter_upwards [(hM (φ n)).choose_spec.2, hN.choose_spec.2] with ω h1 h2
      simp_rw [h1, h2]
  use φ, mφ
  /- This implies that the series `∑' n, ‖(M (φ n))∞ - N∞‖ₑ` converges, which by Doob's inequality
  implies that `∑' n, ⨆ t, ‖M (φ n) t ω - N t ω‖ₑ converges. -/
  have : ∫⁻ ω, ∑' n, ⨆ t, ‖M (φ n) t ω - N t ω‖ₑ ∂P < ∞ :=
    calc
    _ = ∑' n, ∫⁻ ω, ⨆ t, ‖M (φ n) t ω - N t ω‖ₑ ∂P := lintegral_tsum aem_iSup
    _ ≤ (P Set.univ) ^ (1 / 2 : ℝ) *
        ∑' n, (∫⁻ ω, (⨆ t, ‖M (φ n) t ω - N t ω‖ₑ) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.tsum_mul_left]
      gcongr
      grw [← ENNReal.rpow_rpow_inv (y := 2) (x := ∫⁻ ω, ⨆ t, ‖M (φ n) t ω - N t ω‖ₑ ∂P) (by simp),
        rpow_lintegral_le (aem_iSup n) (by simp), ENNReal.mul_rpow_of_nonneg, one_div]
      · norm_num
      · simp
    _ ≤ (P Set.univ) ^ (1 / 2 : ℝ) * (2 * ∑' n, eLpNorm (𝓕.limitProcess (M (φ n)) P -
        𝓕.limitProcess N P) 2 P) := by
      rw [← ENNReal.tsum_mul_left (a := 2)]
      gcongr
      grw [((hM (φ n)).fun_sub hN).integral_iSup_norm_rpow_rpow_inv_le_limitProcess,
        eLpNorm_congr_ae ((hM (φ n)).limitProcess_fun_sub hN)]
      rfl
    _ ≤ (P Set.univ) ^ (1 / 2 : ℝ) * (2 * ∑' n, (1 / 2 : ℝ≥0∞) ^ n) := by grw [hφ]
    _ < ∞ := by
      refine ENNReal.mul_lt_top ?_ (ENNReal.mul_lt_top (by simp) ?_)
      · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (by simp)
      rw [ENNReal.tsum_geometric]
      simp
  filter_upwards [ae_lt_top' (.tsum aem_iSup) this.ne] with ω h
  -- In particular `⨆ t, ‖M (φ n) t ω - N t ω‖ₑ` tends to `0`, so we have uniform convergence.
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := ENNReal.tendsto_atTop_zero.1 (ENNReal.tendsto_atTop_zero_of_tsum_ne_top h.ne)
    (.ofReal (ε / 2)) (by simpa)
  refine eventually_atTop.2 ⟨n, fun k hk t ↦ ?_⟩
  rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by simp)]
  · grw [dist_comm, dist_eq_norm, ofReal_norm, le_iSup (fun s ↦ ‖M (φ k) s ω - N s ω‖ₑ), hn k hk,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg]
    · simpa
    · positivity

/-- The submodule of continuous square integrable martingales is closed in the Hilbert space
of square integrable martingales. -/
instance [𝓕.IsComplete P] [Nonempty ι] :
    IsClosed (continuousSquareIntegrable E P 𝓕 : Set (SquareIntegrable E P 𝓕)) := by
  refine IsSeqClosed.isClosed fun M N hM1 hM2 ↦ ?_
  have :
      Tendsto (fun n ↦ eLpNorm (𝓕.limitProcess (M n) P - 𝓕.limitProcess N P) 2 P) atTop (𝓝 0) := by
    simp_rw [tendsto_iff_eNorm_sub_tendsto_zero, SquareIntegrable.enorm_def] at hM2
    refine hM2.congr fun n ↦ ?_
    rw [eLpNorm_congr_ae <| 𝓕.limitProcess_congr (SquareIntegrable.coe_sub (M n) N),
      eLpNorm_congr_ae (IsAESquareIntegrable.limitProcess_sub ?_ ?_)]
    all_goals exact SquareIntegrable.isAESquareIntegrable_coe _
  obtain ⟨φ, mφ, hφ⟩ := exists_subsequence_ae_tendsto_uniformly
      (fun n ↦ (M n).isAESquareIntegrable_coe) N.isAESquareIntegrable_coe this
  apply mem_continuousSquareIntegrable
  filter_upwards [hφ, ae_all_iff.2 fun n ↦ ae_jump_coe_eq_zero (hM1 (φ n))] with ω h h_jump t
  exact jump_eq_zero_of_tendstoUniformly h
    (fun n ↦ ((M (φ n)).isSquareIntegrable_coe.cadlag ω).tendsto_nhdsLT t) fun n ↦ h_jump n t

end NormedSpace

section InnerProductSpace

variable [InnerProductSpace ℝ E] [OrderBot ι] [SecondCountableTopology ι]
  [𝓕.IsRightContinuous]

open scoped Classical in
/-- The continuous martingale part of a square-integrable martingale `X`. This is defined as the
projection of `X` onto the closed subspace of continuous square-integrable martingales. -/
noncomputable def continuousPart (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous] : ι → Ω → E :=
  if hX : IsAESquareIntegrable X 𝓕 P
    then (continuousSquareIntegrable E P 𝓕).starProjection (SquareIntegrable.mk X hX)
    else 0

section IsComplete

variable [𝓕.IsComplete P]

lemma continuousPart_congr (hXY : X ≡ᵐ[P] Y) :
    continuousPart X 𝓕 P = continuousPart Y 𝓕 P := by
  by_cases hX : IsAESquareIntegrable X 𝓕 P
  · simp only [continuousPart, hX, ↓reduceDIte, hX.congr hXY]
    ext t ω
    congr 2
    rwa [SquareIntegrable.mk_eq_mk]
  simp [continuousPart, hX, (isAESquareIntegrable_congr hXY).not.1 hX]

/-- The paths of the continuous part almost surely have no jumps. -/
lemma ae_jump_continuousPart_eq_zero (X : ι → Ω → E) :
    ∀ᵐ ω ∂P, ∀ t, Δ (continuousPart X 𝓕 P · ω) t = 0 := by
  rw [continuousPart]
  split_ifs
  · exact ae_jump_coe_eq_zero ((continuousSquareIntegrable E P 𝓕).starProjection_apply_mem _)
  · exact ae_of_all _ fun _ _ ↦ jump_zero

lemma isSquareIntegrable_continuousPart :
    IsSquareIntegrable (continuousPart X 𝓕 P) 𝓕 P := by
  rw [continuousPart]
  split_ifs
  · exact SquareIntegrable.isSquareIntegrable_coe _
  · exact .const

lemma IsAESquareIntegrable.mk_continuousPart (hX : IsAESquareIntegrable X 𝓕 P) :
    .mk (continuousPart X 𝓕 P) isSquareIntegrable_continuousPart.isAESquareIntegrable =
      (continuousSquareIntegrable E P 𝓕).starProjection (.mk X hX) := by
  ext
  grw [SquareIntegrable.mk_indist, continuousPart, dite_eq_left hX]

/-- The purely discontinuous martingale part of a square integrable martingale. Purely discontinuous
martingales are the orthogonal submodule of continuous square integrable martingales
in the Hilbert space of square integrable martingales. -/
noncomputable def discontinuousPart (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous] : ι → Ω → E :=
  X - continuousPart X 𝓕 P

lemma discontinuousPart_def (X : ι → Ω → E) :
    discontinuousPart X 𝓕 P = X - continuousPart X 𝓕 P := rfl

lemma continuousPart_add_discontinuousPart :
    continuousPart X 𝓕 P + discontinuousPart X 𝓕 P = X := by
  simp [discontinuousPart]

lemma IsAESquareIntegrable.discontinuousPart (hX : IsAESquareIntegrable X 𝓕 P) :
    IsAESquareIntegrable (discontinuousPart X 𝓕 P) 𝓕 P :=
  hX.sub isSquareIntegrable_continuousPart.isAESquareIntegrable

end IsComplete

variable (E P 𝓕) in
/-- The submodule of purely discontinuous square integrable martingales. Purely discontinuous
martingales are the orthogonal submodule of continuous square integrable martingales
in the Hilbert space of square integrable martingales. -/
noncomputable def discontinuousSquareIntegrable : Submodule ℝ (SquareIntegrable E P 𝓕) :=
  (continuousSquareIntegrable E P 𝓕).orthogonal

omit [𝓕.IsRightContinuous] in
/-- A purely discontinuous square integrable martingale is in the submodule of purely discontinuous
square integrable martingales. This statements links the predicate `IsPurelyDiscontinuous`
with the submodule `discontinuousSquareIntegrable`. -/
lemma mem_discontinuousSquareIntegrable {Y : SquareIntegrable E P 𝓕}
    (hY : IsPurelyDiscontinuous Y 𝓕 P) : Y ∈ discontinuousSquareIntegrable E P 𝓕 := by
  rw [discontinuousSquareIntegrable, Submodule.mem_orthogonal']
  intro X hX
  rw [SquareIntegrable.inner_def, hY.2]
  · exact X.isAESquareIntegrable_coe
  · exact ae_jump_coe_eq_zero hX

omit [𝓕.IsRightContinuous] in
/-- A purely discontinuous square integrable martingale is in the submodule of purely discontinuous
square integrable martingales. This statements links the predicate `IsPurelyDiscontinuous`
with the submodule `discontinuousSquareIntegrable`. -/
lemma IsPurelyDiscontinuous.mk_mem_discontinuousSquareIntegrable
    (hY : IsPurelyDiscontinuous Y 𝓕 P) :
    .mk Y hY.1 ∈ discontinuousSquareIntegrable E P 𝓕 := by
  apply mem_discontinuousSquareIntegrable
  exact hY.congr (SquareIntegrable.mk_indist hY.1).symm

variable [𝓕.IsComplete P]

/-- The discontinuous part of square integrable martingale is purely discontinuous. -/
lemma isPurelyDiscontinuous_discontinuousPart (hX : IsAESquareIntegrable X 𝓕 P) :
    IsPurelyDiscontinuous (discontinuousPart X 𝓕 P) 𝓕 P := by
  constructor
  · exact hX.sub isSquareIntegrable_continuousPart.isAESquareIntegrable
  intro Y hY1 hY2
  rw! [hX.discontinuousPart.inner_limitProcess_eq hY1, discontinuousPart, SquareIntegrable.mk_sub,
    hX.mk_continuousPart, Submodule.starProjection_inner_eq_zero]
  · rfl
  · apply mem_continuousSquareIntegrable
    filter_upwards [hY2, SquareIntegrable.mk_indist hY1] with ω h1 h2
    simp_rw [h2]
    exact h1

/-- Uniqueness of the decomposition of a square integrable martingale into a continuous part and
a discontinuous part: If a square integrable martingale `Z` is indistinguishable from `X + Y`
where `X` is continuous and `Y` is discontinuous, then `X` is indistinguishable from the
continuous part of `Z`. -/
lemma indist_continuousPart (hX1 : IsAESquareIntegrable X 𝓕 P)
    (hX2 : ∀ᵐ ω ∂P, ∀ t, Δ (X · ω) t = 0) (hY : IsPurelyDiscontinuous Y 𝓕 P)
    (hZ1 : IsAESquareIntegrable Z 𝓕 P) (hZ2 : Z ≡ᵐ[P] X + Y) :
    X ≡ᵐ[P] continuousPart Z 𝓕 P := by
  rw [← SquareIntegrable.mk_eq_mk (hX := hZ1) (hY := hX1.add hY.1),
    SquareIntegrable.mk_add (hX := hX1) (hY := hY.1)] at hZ2
  have := Submodule.eq_starProjection_of_mem_orthogonal' (hX1.mk_mem_continuousSquareIntegrable hX2)
    hY.mk_mem_discontinuousSquareIntegrable hZ2
  rw [continuousPart, dite_eq_left hZ1, this]
  exact SquareIntegrable.mk_indist hX1 |>.symm

/-- Uniqueness of the decomposition of a square integrable martingale into a continuous part and
a discontinuous part: If a square integrable martingale `Z` is indistinguishable from `X + Y`
where `X` is continuous and `Y` is discontinuous, then `Y` is indistinguishable from the
discontinuous part of `Z`. -/
lemma indist_discontinuousPart {X Y Z : ι → Ω → E} (hX1 : IsAESquareIntegrable X 𝓕 P)
    (hX2 : ∀ᵐ ω ∂P, ∀ t, Δ (X · ω) t = 0) (hY2 : IsPurelyDiscontinuous Y 𝓕 P)
    (hZ1 : IsAESquareIntegrable Z 𝓕 P) (hZ2 : Z ≡ᵐ[P] X + Y) :
    Y ≡ᵐ[P] discontinuousPart Z 𝓕 P := by
  grw [discontinuousPart, ← indist_continuousPart hX1 hX2 hY2 hZ1 hZ2, hZ2]
  simp

omit [𝓕.IsComplete P] [𝓕.IsRightContinuous] in
/-- The stopped process of a purely discontinuous square integrable martingale is again
a purely discontinuous square integrable martingale. -/
nonrec
lemma IsPurelyDiscontinuous.stoppedProcess [Approximable 𝓕 P]
    (hX : IsPurelyDiscontinuous X 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    IsPurelyDiscontinuous (stoppedProcess X τ) 𝓕 P := by
  borelize ι
  refine ⟨hX.1.stoppedProcess hτ, fun Y hY1 hY2 ↦ ?_⟩
  rw [← hX.2 (stoppedProcess Y τ), ← integral_condExp hτ.measurableSpace_le,
    ← integral_condExp hτ.measurableSpace_le (f := fun _ ↦ ⟪_, _⟫)]
  · apply integral_congr_ae
    grw [condExp_inner_of_aestronglyMeasurable_left,
      condExp_inner_of_aestronglyMeasurable_right]
    · filter_upwards [hX.1.limitProcess_stoppedProcess hτ, hX.1.condExp_limitProcess_ae_eq' hτ,
        hY1.limitProcess_stoppedProcess hτ, hY1.condExp_limitProcess_ae_eq' hτ] with ω h1 h2 h3 h4
      rw [h1, h2, h3, h4]
    · exact (hY1.aestronglyMeasurable_stoppedValue' hτ).congr
        (hY1.limitProcess_stoppedProcess hτ).symm
    · exact integrable_inner hX.1.memLp_limitProcess (hY1.stoppedProcess hτ).memLp_limitProcess
    · exact hX.1.memLp_limitProcess.integrable (by simp)
    · exact (hX.1.aestronglyMeasurable_stoppedValue' hτ).congr
        (hX.1.limitProcess_stoppedProcess hτ).symm
    · exact integrable_inner (hX.1.stoppedProcess hτ).memLp_limitProcess hY1.memLp_limitProcess
    · exact hY1.memLp_limitProcess.integrable (by simp)
  · exact hY1.stoppedProcess hτ
  · filter_upwards [hY2] with ω h t using jump_stoppedProcess_eq_zero h τ t

/-- The continuous part of the stopped process is the stopped process of the continuous part. -/
lemma continuousPart_stoppedProcess [Approximable 𝓕 P]
    {X : ι → Ω → E} (hX : IsAESquareIntegrable X 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    continuousPart (stoppedProcess X τ) 𝓕 P ≡ᵐ[P] stoppedProcess (continuousPart X 𝓕 P) τ := by
  have : stoppedProcess X τ =
      stoppedProcess (continuousPart X 𝓕 P) τ + stoppedProcess (discontinuousPart X 𝓕 P) τ := by
    rw [← stoppedProcess_add, continuousPart_add_discontinuousPart]
  borelize E
  symm
  apply indist_continuousPart
    (isSquareIntegrable_continuousPart.isAESquareIntegrable.stoppedProcess hτ)
    (by filter_upwards [ae_jump_continuousPart_eq_zero (𝓕 := 𝓕) (P := P) X] with ω h t
        using jump_stoppedProcess_eq_zero h τ t)
    ((isPurelyDiscontinuous_discontinuousPart hX).stoppedProcess hτ)
    (hX.stoppedProcess hτ) (by rw [this])

attribute [to_fun] stoppedProcess_sub

/-- The discontinuous part of the stopped process is
the stopped process of the discontinuous part. -/
lemma discontinuousPart_stoppedProcess [Approximable 𝓕 P]
    {X : ι → Ω → E} (hX : IsAESquareIntegrable X 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    discontinuousPart (stoppedProcess X τ) 𝓕 P ≡ᵐ[P]
      stoppedProcess (discontinuousPart X 𝓕 P) τ := by
  have : stoppedProcess X τ =
      stoppedProcess (continuousPart X 𝓕 P) τ + stoppedProcess (discontinuousPart X 𝓕 P) τ := by
    rw [← stoppedProcess_add, continuousPart_add_discontinuousPart]
  borelize E
  symm
  apply indist_discontinuousPart
    (isSquareIntegrable_continuousPart.isAESquareIntegrable.stoppedProcess hτ)
    (by filter_upwards [ae_jump_continuousPart_eq_zero (𝓕 := 𝓕) (P := P) X] with ω h t
        using jump_stoppedProcess_eq_zero h τ t)
    ((isPurelyDiscontinuous_discontinuousPart hX).stoppedProcess hτ)
    (hX.stoppedProcess hτ) (by rw [this])

end InnerProductSpace

end ProbabilityTheory
