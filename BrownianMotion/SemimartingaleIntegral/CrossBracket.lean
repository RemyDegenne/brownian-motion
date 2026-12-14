/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.SemimartingaleIntegral.Bracket
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The cross covariation of two Hilbert-valued semimartingales

For semimartingales `X` and `Y` with values in Hilbert spaces `F` and `F'`, the cross covariation
`[[X, Y]]` is a process with values in the continuous dual of the Banach space of continuous
bilinear forms on `F × F'`. It pairs a bilinear form `β` with the limit in probability of the sums
`∑_d β (ΔX_d, ΔY_d)`. We define it as the trace-class tensor quadratic variation of the pair
`Z = (X, Y)`, with values in the Hilbert product `WithLp 2 (F × F')`, paired with the bilinear
forms `(z, z') ↦ β (fst z) (snd z')`. For `Y = X`, it pairs `β` with `[[X]]`.

For continuous bilinear maps `B : E →L[ℝ] F →L[ℝ] G` and `B' : E' →L[ℝ] F' →L[ℝ] G` with values in
a Hilbert space `G` and locally bounded predictable processes `V` and `V'`, the covariation of the
integrals `∫ B (V, dX)` and `∫ B' (V', dY)` is

`[∫ B (V, dX), ∫ B' (V', dY)]_t = ∫_{(⊥, t]} ⟨β(V_s, V'_s), d[[X, Y]]_s⟩`,

where `β(v, v')` is the continuous bilinear form `(x, y) ↦ ⟪B v x, B' v' y⟫` on `F × F'`.

## Main definitions

* `ProbabilityTheory.BilinFormSpace₂ F F'`: the Banach space of continuous bilinear forms on
  `F × F'`, a type synonym for `F →L[ℝ] F' →L[ℝ] ℝ`.
* `ProbabilityTheory.crossBilinFormL F F'`: the continuous linear map sending a bilinear form `β`
  on `F × F'` to the bilinear form `(z, z') ↦ β (fst z) (snd z')` on `WithLp 2 (F × F')`.
* `ProbabilityTheory.semimartTraceCovariation X Y 𝓕 P`: the cross covariation `[[X, Y]]`.

## Main statements

* `ProbabilityTheory.IsSemimartingale.tendstoInMeasure_sum_apply_semimartTraceCovariation`: the
  sums `∑_d U_{d⁻} (ΔX_d, ΔY_d)` converge in probability to `∫ U₋ d[[X, Y]]`, for an adapted
  process `U` with càdlàg paths.
* `ProbabilityTheory.IsSemimartingale.tendstoInMeasure_sum_semimartTraceCovariation`: the sums
  `∑_d β (ΔX_d, ΔY_d)` converge in probability to `⟨β, [[X, Y]]_t⟩`.
* `ProbabilityTheory.IsSemimartingale.ae_semimartTraceCovariation_self_apply`:
  `⟨β, [[X, X]]⟩ = ⟨β, [[X]]⟩`, up to indistinguishability.
* `ProbabilityTheory.IsSemimartingale.ae_locallyBoundedVariationOn_semimartTraceCovariation`: the
  paths of `[[X, Y]]` are right-continuous with locally bounded variation.
* `ProbabilityTheory.IsSemimartingale.ae_semimartTraceCovariation_innerSL`:
  `⟨⟪·, ·⟫, [[X, Y]]⟩ = [X, Y]`, up to indistinguishability.
* `ProbabilityTheory.IsSemimartingale.ae_semimartCovariation_semimartIntegral_cross`,
  `ProbabilityTheory.IsSemimartingale.semimartCovariation_semimartIntegral_cross_indistinguishable`:
  the covariation of integrals against two semimartingales, at a fixed time and up to
  indistinguishability.
* `IsSemimartingale.ae_semimartCovariation_semimartIntegral_semimartIntegral_of_bddAbove`:
  for locally bounded predictable real processes `V` and `W`, `[V ● X, W ● Y] = ∫ V W d[X, Y]`.
* `ProbabilityTheory.IsSemimartingale.semimartCovariation_semimartIntegral_left_indistinguishable`:
  `[V ● X, Y] = ∫ V d[X, Y]` for a locally bounded predictable real process `V` and any
  semimartingale `Y` (Protter, II.29).

## Implementation notes

The pair `Z = (X, Y)` is a semimartingale with values in `WithLp 2 (F × F')`
(`ProbabilityTheory.IsSemimartingale.toLp_prodMk`). Since `X = fst ∘ Z`, the integral `∫ B (V, dX)`
is the integral `∫ B̃ (V, dZ)` with `B̃ v z = B v (fst z)`, and similarly for `Y`. The covariation
of two integrals against the same integrator
(`ProbabilityTheory.IsSemimartingale.semimartCovariation_semimartIntegral_indistinguishable`)
gives the integral against `[[Z]]` of the forms `(z, z') ↦ ⟪B v (fst z), B' v' (snd z')⟫`, which
are the images by `crossBilinFormL` of the forms `β(v, v')`. An integral against
`[[X, Y]] = [[Z]] ∘ crossBilinFormL` is an integral against `[[Z]]`
(`stieltjesIntegral_apply_comp_right`).

For real integrands and scalar multiplications `B = B'`, the bilinear form `β(v, w)` is
`v w ⟪·, ·⟫`, and an integral of `φ ⟪·, ·⟫` against `[[X, Y]]` is an integral of `φ` against
`⟨⟪·, ·⟫, [[X, Y]]⟩ = [X, Y]` (`stieltjesIntegral_apply_smul_const`). The formula
`[V ● X, Y] = ∫ V d[X, Y]` is the case `W = 1`, since `1 ● Y = Y - Y_⊥` has the same covariations
as `Y`.

As for `ProbabilityTheory.BilinFormSpace`, the space `F →L[ℝ] F' →L[ℝ] ℝ` is wrapped in the type
synonym `BilinFormSpace₂ F F'`, since instance search does not find the normed structure of
`(F →L[ℝ] F' →L[ℝ] ℝ) →L[ℝ] ℝ`.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, 26.11, 26.12.
* P. E. Protter, *Stochastic Integration and Differential Equations*, 2nd ed., Springer, 2005,
  Chapter II, §6.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Bilinear forms on a product of two spaces -/

section BilinFormSpace₂

variable (F F' : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F']

/-- The Banach space of continuous bilinear forms on `F × F'`. It is a type synonym for
`F →L[ℝ] F' →L[ℝ] ℝ`, so that instance search finds the normed structure of its continuous dual,
which it does not for `(F →L[ℝ] F' →L[ℝ] ℝ) →L[ℝ] ℝ` (see `BilinFormSpace` for the case
`F = F'`). -/
def BilinFormSpace₂ : Type _ := F →L[ℝ] F' →L[ℝ] ℝ

/-- The operator norm on the continuous bilinear forms. -/
noncomputable instance : NormedAddCommGroup (BilinFormSpace₂ F F') :=
  inferInstanceAs (NormedAddCommGroup (F →L[ℝ] F' →L[ℝ] ℝ))

/-- The real normed space of continuous bilinear forms. -/
noncomputable instance : NormedSpace ℝ (BilinFormSpace₂ F F') :=
  inferInstanceAs (NormedSpace ℝ (F →L[ℝ] F' →L[ℝ] ℝ))

/-- The space of continuous bilinear forms is complete. -/
instance : CompleteSpace (BilinFormSpace₂ F F') :=
  inferInstanceAs (CompleteSpace (F →L[ℝ] F' →L[ℝ] ℝ))

/-- A continuous bilinear form on `F × F'` as an element of `BilinFormSpace₂ F F'`. -/
noncomputable def BilinFormSpace₂.of : (F →L[ℝ] F' →L[ℝ] ℝ) ≃ₗᵢ[ℝ] BilinFormSpace₂ F F' :=
  LinearIsometryEquiv.refl ℝ _

end BilinFormSpace₂

section CrossBilinForm

variable (F F' : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup F']
  [InnerProductSpace ℝ F']

/-- The continuous linear map sending a continuous bilinear form `β` on `F × F'` to the bilinear
form `(z, z') ↦ β (fst z) (snd z')` on the Hilbert product `WithLp 2 (F × F')`. The tensor
quadratic variation of the pair `(X, Y)` paired with these forms is the cross covariation of `X`
and `Y` (`semimartTraceCovariation`). -/
noncomputable def crossBilinFormL :
    BilinFormSpace₂ F F' →L[ℝ] BilinFormSpace (WithLp 2 (F × F')) :=
  LinearMap.mkContinuous
    { toFun β := BilinFormSpace.of _ (((BilinFormSpace₂.of F F').symm β).bilinearComp
        (WithLp.fstL 2 ℝ F F') (WithLp.sndL 2 ℝ F F'))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1 fun β ↦ by
      change ‖BilinFormSpace.of _ (((BilinFormSpace₂.of F F').symm β).bilinearComp
        (WithLp.fstL 2 ℝ F F') (WithLp.sndL 2 ℝ F F'))‖ ≤ 1 * ‖β‖
      rw [LinearIsometryEquiv.norm_map, one_mul, ← (BilinFormSpace₂.of F F').symm.norm_map β]
      refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun z z' ↦ ?_
      calc ‖(BilinFormSpace₂.of F F').symm β z.fst z'.snd‖
          ≤ ‖(BilinFormSpace₂.of F F').symm β‖ * ‖z.fst‖ * ‖z'.snd‖ :=
            ((BilinFormSpace₂.of F F').symm β).le_opNorm₂ _ _
        _ ≤ ‖(BilinFormSpace₂.of F F').symm β‖ * ‖z‖ * ‖z'‖ := by
            gcongr
            exacts [WithLp.norm_fst_le _ z, WithLp.norm_snd_le _ z']

variable {F F'}

/-- The bilinear form `crossBilinFormL F F' β` is `(z, z') ↦ β (fst z) (snd z')`. -/
@[simp]
lemma crossBilinFormL_apply (β : BilinFormSpace₂ F F') (z z' : WithLp 2 (F × F')) :
    (BilinFormSpace.of _).symm (crossBilinFormL F F' β) z z'
      = (BilinFormSpace₂.of F F').symm β z.fst z'.snd :=
  rfl

end CrossBilinForm

/-! ### The pair of two semimartingales -/

section Pair

variable {ι Ω F F' : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [TopologicalSpace.PseudoMetrizableSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [Approximable 𝓕 P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [CompleteSpace F'] {X : ι → Ω → F} {Y : ι → Ω → F'}

/-- The pair of two semimartingales is a semimartingale with values in the `L^p` product. -/
lemma IsSemimartingale.toLp_prodMk (p : ℝ≥0∞) [Fact (1 ≤ p)] (hX : IsSemimartingale X 𝓕 P)
    (hY : IsSemimartingale Y 𝓕 P) :
    IsSemimartingale (fun t ω ↦ WithLp.toLp p (X t ω, Y t ω)) 𝓕 P := by
  set e := (WithLp.prodContinuousLinearEquiv p ℝ F F').symm.toContinuousLinearMap
  have h := (hX.continuousLinearMap_comp (e.comp (ContinuousLinearMap.inl ℝ F F'))).add
    (hY.continuousLinearMap_comp (e.comp (ContinuousLinearMap.inr ℝ F F')))
  convert h using 1
  ext t ω
  simp [e, ← WithLp.toLp_add]

end Pair

/-! ### The cross covariation -/

section CrossCovariation

variable {ι Ω F F' : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {𝓕 : Filtration ι mΩ} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] {X : ι → Ω → F} {Y : ι → Ω → F'}

/-- **The cross covariation** `[[X, Y]]` of processes `X` and `Y` with values in Hilbert spaces
`F` and `F'`: a process with values in the continuous linear forms on the continuous bilinear forms
on `F × F'`. It is the trace-class tensor quadratic variation of the pair `(X, Y)`, with values in
the Hilbert product `WithLp 2 (F × F')`, paired with the bilinear forms
`(z, z') ↦ β (fst z) (snd z')` (`crossBilinFormL`). For semimartingales, `[[X, Y]]` pairs a
bilinear form `β` with the limit in probability of the sums `∑_d β (ΔX_d, ΔY_d)`
(`IsSemimartingale.tendstoInMeasure_sum_semimartTraceCovariation`). -/
noncomputable def semimartTraceCovariation (X : ι → Ω → F) (Y : ι → Ω → F')
    (𝓕 : Filtration ι mΩ) (P : Measure Ω) : ι → Ω → BilinFormSpace₂ F F' →L[ℝ] ℝ :=
  fun t ω ↦ (semimartTraceQuadVariation (fun s ω ↦ WithLp.toLp 2 (X s ω, Y s ω)) 𝓕 P t ω).comp
    (crossBilinFormL F F')

/-- The cross covariation is the tensor quadratic variation of the pair `(X, Y)`, paired with the
bilinear forms `crossBilinFormL F F' β`. -/
lemma semimartTraceCovariation_apply (t : ι) (ω : Ω) (β : BilinFormSpace₂ F F') :
    semimartTraceCovariation X Y 𝓕 P t ω β
      = semimartTraceQuadVariation (fun s ω ↦ WithLp.toLp 2 (X s ω, Y s ω)) 𝓕 P t ω
        (crossBilinFormL F F' β) :=
  rfl

/-- The cross covariation vanishes at `⊥`. -/
@[simp]
lemma semimartTraceCovariation_bot : semimartTraceCovariation X Y 𝓕 P ⊥ = 0 := by
  ext ω : 1
  simp [semimartTraceCovariation]

variable [CompleteSpace F] [CompleteSpace F'] [IsFiniteMeasure P] [𝓕.IsRightContinuous]
  [𝓕.IsComplete P]

/-- **Regularity of the cross covariation**: almost surely, the path of `[[X, Y]]` is
right-continuous and has locally bounded variation. -/
theorem IsSemimartingale.ae_locallyBoundedVariationOn_semimartTraceCovariation
    (hX : IsSemimartingale X 𝓕 P) (hY : IsSemimartingale Y 𝓕 P) :
    ∀ᵐ ω ∂P, IsRightContinuous (semimartTraceCovariation X Y 𝓕 P · ω) ∧
      LocallyBoundedVariationOn (semimartTraceCovariation X Y 𝓕 P · ω) univ := by
  filter_upwards [(hX.toLp_prodMk 2 hY).ae_locallyBoundedVariationOn_semimartTraceQuadVariation]
    with ω ⟨hrc, hbv⟩
  set M := (ContinuousLinearMap.compL ℝ (BilinFormSpace₂ F F')
    (BilinFormSpace (WithLp 2 (F × F'))) ℝ).flip (crossBilinFormL F F')
  exact ⟨fun s ↦ M.continuous.continuousAt.comp_continuousWithinAt (hrc s),
    M.lipschitzWith.comp_locallyBoundedVariationOn hbv⟩

/-- **Riemann sums against the cross covariation**: for semimartingales `X` and `Y` with values in
Hilbert spaces `F` and `F'` and an adapted process `U` with càdlàg paths and values in the
continuous bilinear forms on `F × F'`, the sums `∑_{d} U_{d⁻} (ΔX_d, ΔY_d)` along the partitions
`partitionIic n t` converge in probability to the Lebesgue–Stieltjes integral
`∫_{(⊥, t]} U₋ d[[X, Y]]`. -/
theorem IsSemimartingale.tendstoInMeasure_sum_apply_semimartTraceCovariation
    (hX : IsSemimartingale X 𝓕 P) (hY : IsSemimartingale Y 𝓕 P)
    {U : ι → Ω → BilinFormSpace₂ F F'} (hU : StronglyAdapted 𝓕 U)
    (hU_cadlag : ∀ ω, IsCadlag (U · ω)) (t : ι) :
    TendstoInMeasure P (fun n ω ↦ ∑ d ∈ partitionIic n t,
        (BilinFormSpace₂.of F F').symm (U (leftStep (partitionIic n t) d) ω)
          (X d ω - X (leftStep (partitionIic n t) d) ω)
          (Y d ω - Y (leftStep (partitionIic n t) d) ω))
      atTop (fun ω ↦ stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ)
        (fun s ↦ U s ω - Δ (U · ω) s) (semimartTraceCovariation X Y 𝓕 P · ω) t) := by
  have hZ := hX.toLp_prodMk 2 hY
  have hU' : StronglyAdapted 𝓕 fun s ω ↦ crossBilinFormL F F' (U s ω) := fun s ↦
    (crossBilinFormL F F').continuous.comp_stronglyMeasurable (hU s)
  have hU'_cadlag (ω : Ω) : IsCadlag fun s ↦ crossBilinFormL F F' (U s ω) :=
    (hU_cadlag ω).continuous_comp (crossBilinFormL F F').continuous
  refine ((hZ.tendstoInMeasure_sum_apply_semimartTraceQuadVariation hU' hU'_cadlag t).congr_left
    fun n ↦ ae_of_all _ fun ω ↦ ?_).congr_right ?_
  · refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [crossBilinFormL_apply, ← WithLp.toLp_sub, WithLp.toLp_fst, WithLp.toLp_snd,
      Prod.mk_sub_mk]
  filter_upwards [hZ.ae_locallyBoundedVariationOn_semimartTraceQuadVariation,
    hX.ae_locallyBoundedVariationOn_semimartTraceCovariation hY] with ω ⟨hrc, hbv⟩ ⟨hrc', hbv'⟩
  refine tendsto_nhds_unique (tendsto_sum_sub_leftStep_partitionIic_stieltjesIntegral
    (ContinuousLinearMap.apply ℝ ℝ) hbv hrc (hU'_cadlag ω) t) ?_
  refine (tendsto_sum_sub_leftStep_partitionIic_stieltjesIntegral
    (ContinuousLinearMap.apply ℝ ℝ) hbv' hrc' (hU_cadlag ω) t).congr fun n ↦ ?_
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [ContinuousLinearMap.apply_apply, _root_.sub_apply, semimartTraceCovariation_apply]

/-- **Riemann sums against the cross covariation**, for a fixed bilinear form `β`: the sums
`∑_{d} β (ΔX_d, ΔY_d)` along the partitions `partitionIic n t` converge in probability to
`⟨β, [[X, Y]]_t⟩`. -/
theorem IsSemimartingale.tendstoInMeasure_sum_semimartTraceCovariation
    (hX : IsSemimartingale X 𝓕 P) (hY : IsSemimartingale Y 𝓕 P) (β : F →L[ℝ] F' →L[ℝ] ℝ)
    (t : ι) :
    TendstoInMeasure P (fun n ω ↦ ∑ d ∈ partitionIic n t,
        β (X d ω - X (leftStep (partitionIic n t) d) ω)
          (Y d ω - Y (leftStep (partitionIic n t) d) ω))
      atTop (fun ω ↦ semimartTraceCovariation X Y 𝓕 P t ω (BilinFormSpace₂.of F F' β)) := by
  refine (hX.tendstoInMeasure_sum_apply_semimartTraceCovariation hY
    (stronglyAdapted_const 𝓕 (BilinFormSpace₂.of F F' β)) (fun _ ↦ IsCadlag.const)
    t).congr_right ?_
  filter_upwards [hX.ae_locallyBoundedVariationOn_semimartTraceCovariation hY]
    with ω ⟨hrc, hbv⟩
  simp only [jump_const, sub_zero]
  rw [stieltjesIntegral_const hbv hrc]
  simp

/-- **Consistency of the cross covariation with the tensor quadratic variation**: for a fixed
bilinear form `β` on `F`, almost surely `⟨β, [[X, X]]_t⟩ = ⟨β, [[X]]_t⟩` for all `t`. Both sides
are limits in probability of the sums `∑_d β (ΔX_d, ΔX_d)` and have right-continuous paths. -/
theorem IsSemimartingale.ae_semimartTraceCovariation_self_apply
    (hX : IsSemimartingale X 𝓕 P) (β : F →L[ℝ] F →L[ℝ] ℝ) :
    ∀ᵐ ω ∂P, ∀ t, semimartTraceCovariation X X 𝓕 P t ω (BilinFormSpace₂.of F F β)
      = semimartTraceQuadVariation X 𝓕 P t ω (BilinFormSpace.of F β) := by
  have h : (fun t ω ↦ semimartTraceCovariation X X 𝓕 P t ω (BilinFormSpace₂.of F F β))
      ≡ᵐ[P] fun t ω ↦ semimartTraceQuadVariation X 𝓕 P t ω (BilinFormSpace.of F β) := by
    refine indistinguishable_of_modification' ?_ ?_ fun t ↦ tendstoInMeasure_ae_unique
      (hX.tendstoInMeasure_sum_semimartTraceCovariation hX β t)
      (hX.tendstoInMeasure_sum_semimartTraceQuadVariation β t)
    · filter_upwards [hX.ae_locallyBoundedVariationOn_semimartTraceCovariation hX]
        with ω ⟨hrc, _⟩
      exact fun s ↦ (ContinuousLinearMap.apply ℝ ℝ
        (BilinFormSpace₂.of F F β)).continuous.continuousAt.comp_continuousWithinAt (hrc s)
    · filter_upwards [hX.ae_locallyBoundedVariationOn_semimartTraceQuadVariation]
        with ω ⟨hrc, _⟩
      exact fun s ↦ (ContinuousLinearMap.apply ℝ ℝ
        (BilinFormSpace.of F β)).continuous.continuousAt.comp_continuousWithinAt (hrc s)
  exact h

end CrossCovariation

section CovariationInner

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {X Y : ι → Ω → F}

/-- **The cross covariation paired with the inner product is the covariation**: almost surely,
`⟨⟪·, ·⟫, [[X, Y]]_t⟩ = [X, Y]_t` for all `t`. Both sides are limits in probability of the sums
`∑_d ⟪ΔX_d, ΔY_d⟫` and have right-continuous paths. -/
theorem IsSemimartingale.ae_semimartTraceCovariation_innerSL (hX : IsSemimartingale X 𝓕 P)
    (hY : IsSemimartingale Y 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, semimartTraceCovariation X Y 𝓕 P t ω (BilinFormSpace₂.of F F (innerSL ℝ))
      = semimartCovariation X Y 𝓕 P t ω := by
  have h : (fun t ω ↦ semimartTraceCovariation X Y 𝓕 P t ω (BilinFormSpace₂.of F F (innerSL ℝ)))
      ≡ᵐ[P] semimartCovariation X Y 𝓕 P := by
    refine indistinguishable_of_modification' ?_ ?_ fun t ↦ tendstoInMeasure_ae_unique
      (hX.tendstoInMeasure_sum_semimartTraceCovariation hY (innerSL ℝ) t)
      ((hX.tendstoInMeasure_sum_inner hY t).congr_left fun n ↦ ae_of_all _ fun ω ↦ by
        rfl)
    · filter_upwards [hX.ae_locallyBoundedVariationOn_semimartTraceCovariation hY]
        with ω ⟨hrc, _⟩
      exact fun s ↦ (ContinuousLinearMap.apply ℝ ℝ (BilinFormSpace₂.of F F
        (innerSL ℝ))).continuous.continuousAt.comp_continuousWithinAt (hrc s)
    · filter_upwards [hX.ae_locallyBoundedVariationOn_semimartCovariation hY] with ω h using h.1
  exact h

end CovariationInner

/-! ### The covariation of integrals against two semimartingales -/

section Bracket

variable {ι Ω E E' F F' G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [CompleteSpace F']
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  {B : E →L[ℝ] F →L[ℝ] G} {B' : E' →L[ℝ] F' →L[ℝ] G} {X : ι → Ω → F} {Y : ι → Ω → F'}

omit [CompleteSpace F] [CompleteSpace F'] [CompleteSpace G] in
/-- The bilinear form `(x, y) ↦ ⟪B v x, B' v' y⟫` on `F × F'` depends continuously on
`(v, v')`. -/
lemma continuous_bilinFormSpace₂_of_bilinearComp :
    Continuous fun p : E × E' ↦
      BilinFormSpace₂.of F F' ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B p.1) (B' p.2)) := by
  have h : (fun p : E × E' ↦ (innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B p.1) (B' p.2))
      = fun p ↦ ((ContinuousLinearMap.compL ℝ F' G ℝ).flip (B' p.2)).comp
        ((ContinuousLinearMap.compL ℝ F G (G →L[ℝ] ℝ) (innerSL ℝ)) (B p.1)) := by
    ext p x y
    rfl
  refine (BilinFormSpace₂.of F F').continuous.comp ?_
  rw [h]
  exact (((ContinuousLinearMap.compL ℝ F' G ℝ).flip).continuous.comp
    (B'.continuous.comp continuous_snd)).clm_comp
    ((ContinuousLinearMap.compL ℝ F G (G →L[ℝ] ℝ) (innerSL ℝ)).continuous.comp
      (B.continuous.comp continuous_fst))

omit [CompleteSpace F] [CompleteSpace F'] [CompleteSpace G] in
/-- A bound on the norm of the bilinear form `(x, y) ↦ ⟪B v x, B' v' y⟫` on `F × F'`. -/
lemma norm_bilinFormSpace₂_of_bilinearComp_le {v : E} {v' : E'} {c c' : ℝ} (hv : ‖v‖ ≤ c)
    (hv' : ‖v'‖ ≤ c') :
    ‖BilinFormSpace₂.of F F' ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B v) (B' v'))‖
      ≤ ‖B‖ * c * (‖B'‖ * c') := by
  rw [LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by
    have := (norm_nonneg v).trans hv
    have := (norm_nonneg v').trans hv'
    positivity) fun x y ↦ ?_
  calc ‖inner ℝ (B v x) (B' v' y)‖ ≤ ‖B v x‖ * ‖B' v' y‖ := by
        rw [Real.norm_eq_abs]
        exact abs_real_inner_le_norm _ _
    _ ≤ (‖B v‖ * ‖x‖) * (‖B' v'‖ * ‖y‖) := by
        gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖B‖ * c * ‖x‖) * (‖B'‖ * c' * ‖y‖) := by
        have hc : 0 ≤ c := (norm_nonneg v).trans hv
        exact mul_le_mul (mul_le_mul_of_nonneg_right ((B.le_opNorm v).trans
          (mul_le_mul_of_nonneg_left hv (norm_nonneg _))) (norm_nonneg x))
          (mul_le_mul_of_nonneg_right ((B'.le_opNorm v').trans
            (mul_le_mul_of_nonneg_left hv' (norm_nonneg _))) (norm_nonneg y))
          (by positivity) (mul_nonneg (mul_nonneg (norm_nonneg B) hc) (norm_nonneg x))
    _ = ‖B‖ * c * (‖B'‖ * c') * ‖x‖ * ‖y‖ := by ring

omit [PolishSpace ι] [CompleteSpace F] [CompleteSpace F'] [CompleteSpace G] in
/-- For strongly measurable functions `v` and `v'` that are bounded on `Iic t`, the bilinear forms
`β(v, v') = ((x, y) ↦ ⟪B v x, B' v' y⟫)` on `F × F'` are integrable against the Stieltjes measure
on `Iic t` of a right-continuous function with locally bounded variation. -/
lemma integrable_stieltjesMeasureIic_bilinFormSpace₂_of_bilinearComp [SecondCountableTopology ι]
    {H : Type*} [NormedAddCommGroup H] [CompleteSpace H] {A : ι → H}
    (hA : LocallyBoundedVariationOn A univ) (hA_rc : IsRightContinuous A) {v : ι → E}
    {v' : ι → E'} (hv : StronglyMeasurable v) (hv' : StronglyMeasurable v') {t : ι}
    (hv_bdd : BddAbove ((fun s ↦ ‖v s‖) '' Iic t))
    (hv'_bdd : BddAbove ((fun s ↦ ‖v' s‖) '' Iic t)) :
    (stieltjesMeasureIic A t).Integrable fun s ↦ BilinFormSpace₂.of F F'
      ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B (v s)) (B' (v' s))) := by
  obtain ⟨K, hK⟩ := hv_bdd
  obtain ⟨K', hK'⟩ := hv'_bdd
  obtain ⟨Φ, hΦ_def⟩ : ∃ Φ : E × E' → BilinFormSpace₂ F F', Φ = fun p ↦ BilinFormSpace₂.of F F'
      ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B p.1) (B' p.2)) := ⟨_, rfl⟩
  have hΦ : Continuous Φ := by
    rw [hΦ_def]
    exact continuous_bilinFormSpace₂_of_bilinearComp
  have hΦ_le (s : ι) (hs : s ∈ Ioc ⊥ t) : ‖Φ (v s, v' s)‖ ≤ ‖B‖ * K * (‖B'‖ * K') := by
    rw [hΦ_def]
    exact norm_bilinFormSpace₂_of_bilinearComp_le (hK ⟨s, hs.2, rfl⟩) (hK' ⟨s, hs.2, rfl⟩)
  have h := integrable_stieltjesMeasureIic_of_norm_le hA hA_rc
    (hΦ.comp_stronglyMeasurable (hv.prodMk hv')) hΦ_le
  subst hΦ_def
  exact h

/-- **The covariation of integrals against two semimartingales**: for semimartingales `X` and `Y`
with values in Hilbert spaces `F` and `F'` and predictable processes `V` and `V'` whose paths are
bounded on the intervals `Iic t`, `[V ● X, V' ● Y]_t = ∫_{(⊥, t]} ⟨β(V, V'), d[[X, Y]]⟩` almost
surely, where `β(v, v')` is the bilinear form `(x, y) ↦ ⟪B v x, B' v' y⟫` on `F × F'` and
`[[X, Y]]` is the cross covariation of `X` and `Y`. -/
theorem IsSemimartingale.ae_semimartCovariation_semimartIntegral_cross
    (hX : IsSemimartingale X 𝓕 P) (hY : IsSemimartingale Y 𝓕 P) {V : ι → Ω → E}
    (hV : IsStronglyPredictable 𝓕 V) (hV_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t))
    {V' : ι → Ω → E'} (hV' : IsStronglyPredictable 𝓕 V')
    (hV'_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V' s ω‖) '' Iic t)) (t : ι) :
    ∀ᵐ ω ∂P, semimartCovariation (V ●[B; 𝓕, P] X) (V' ●[B'; 𝓕, P] Y) 𝓕 P t ω
      = stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ) (fun s ↦ BilinFormSpace₂.of F F'
          ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B (V s ω)) (B' (V' s ω))))
          (semimartTraceCovariation X Y 𝓕 P · ω) t := by
  set Z : ι → Ω → WithLp 2 (F × F') := fun t ω ↦ WithLp.toLp 2 (X t ω, Y t ω)
  have hZ : IsSemimartingale Z 𝓕 P := hX.toLp_prodMk 2 hY
  set B₁ : E →L[ℝ] WithLp 2 (F × F') →L[ℝ] G := (B.flip.comp (WithLp.fstL 2 ℝ F F')).flip
  set B₂ : E' →L[ℝ] WithLp 2 (F × F') →L[ℝ] G := (B'.flip.comp (WithLp.sndL 2 ℝ F F')).flip
  -- the integrals against `X` and `Y` are integrals against the pair `Z = (X, Y)`
  have h₁ : ∀ᵐ ω ∂P, ∀ t, (V ●[B; 𝓕, P] X) t ω = (V ●[B₁; 𝓕, P] Z) t ω :=
    hZ.ae_semimartIntegral_continuousLinearMap_comp (WithLp.fstL 2 ℝ F F')
  have h₂ : ∀ᵐ ω ∂P, ∀ t, (V' ●[B'; 𝓕, P] Y) t ω = (V' ●[B₂; 𝓕, P] Z) t ω :=
    hZ.ae_semimartIntegral_continuousLinearMap_comp (WithLp.sndL 2 ℝ F F')
  have e₁ : semimartCovariation (V ●[B; 𝓕, P] X) (V' ●[B'; 𝓕, P] Y) 𝓕 P t
      =ᵐ[P] semimartCovariation (V ●[B₁; 𝓕, P] Z) (V' ●[B'; 𝓕, P] Y) 𝓕 P t :=
    isSemimartingale_semimartIntegral.semimartCovariation_ae_eq_of_ae_eq
      isSemimartingale_semimartIntegral isSemimartingale_semimartIntegral h₁ t
  have e₂ : semimartCovariation (V' ●[B'; 𝓕, P] Y) (V ●[B₁; 𝓕, P] Z) 𝓕 P t
      =ᵐ[P] semimartCovariation (V' ●[B₂; 𝓕, P] Z) (V ●[B₁; 𝓕, P] Z) 𝓕 P t :=
    isSemimartingale_semimartIntegral.semimartCovariation_ae_eq_of_ae_eq
      isSemimartingale_semimartIntegral isSemimartingale_semimartIntegral h₂ t
  filter_upwards [e₁, e₂, hZ.ae_semimartCovariation_semimartIntegral (B := B₁) (B' := B₂) hV
    hV_bdd hV' hV'_bdd t, hZ.ae_locallyBoundedVariationOn_semimartTraceQuadVariation]
    with ω e₁ e₂ e₃ ⟨hrc, hbv⟩
  rw [e₁, semimartCovariation_comm, e₂, semimartCovariation_comm, e₃]
  -- the integral against `[[Z]]` of `β̃(V, V')` is the integral against `[[X, Y]]` of `β(V, V')`
  refine Eq.trans ?_ (stieltjesIntegral_apply_comp_right (crossBilinFormL F F') hbv hrc
    (integrable_stieltjesMeasureIic_bilinFormSpace₂_of_bilinearComp hbv hrc
      (hV.stronglyMeasurable_apply_right ω) (hV'.stronglyMeasurable_apply_right ω) (hV_bdd ω t)
      (hV'_bdd ω t))).symm
  congr 1

/-- **The covariation of integrals against two semimartingales**, up to indistinguishability: for
locally bounded predictable processes `V` and `V'`, `[V ● X, V' ● Y] = ∫ ⟨β(V, V'), d[[X, Y]]⟩`,
where `β(v, v')` is the bilinear form `(x, y) ↦ ⟪B v x, B' v' y⟫` on `F × F'` and `[[X, Y]]` is
the cross covariation of `X` and `Y`. -/
theorem IsSemimartingale.semimartCovariation_semimartIntegral_cross_indistinguishable
    (hX : IsSemimartingale X 𝓕 P) (hY : IsSemimartingale Y 𝓕 P) {V : ι → Ω → E}
    (hV : IsStronglyPredictable 𝓕 V) (hV_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t))
    {V' : ι → Ω → E'} (hV' : IsStronglyPredictable 𝓕 V')
    (hV'_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V' s ω‖) '' Iic t)) :
    semimartCovariation (V ●[B; 𝓕, P] X) (V' ●[B'; 𝓕, P] Y) 𝓕 P ≡ᵐ[P] fun t ω ↦
      stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ) (fun s ↦ BilinFormSpace₂.of F F'
          ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).bilinearComp (B (V s ω)) (B' (V' s ω))))
          (semimartTraceCovariation X Y 𝓕 P · ω) t := by
  refine indistinguishable_of_modification' ?_ ?_ fun t ↦
    hX.ae_semimartCovariation_semimartIntegral_cross hY hV hV_bdd hV' hV'_bdd t
  · filter_upwards [(isSemimartingale_semimartIntegral (B := B) (V := V) (X := X) (𝓕 := 𝓕)
      (P := P)).ae_locallyBoundedVariationOn_semimartCovariation
      (isSemimartingale_semimartIntegral (B := B') (V := V') (X := Y) (𝓕 := 𝓕) (P := P))]
      with ω h using h.1
  · filter_upwards [hX.ae_locallyBoundedVariationOn_semimartTraceCovariation hY]
      with ω ⟨hrc, hbv⟩
    exact isRightContinuous_stieltjesIntegral hbv hrc fun t ↦
      integrable_stieltjesMeasureIic_bilinFormSpace₂_of_bilinearComp hbv hrc
        (hV.stronglyMeasurable_apply_right ω) (hV'.stronglyMeasurable_apply_right ω)
        (hV_bdd ω t) (hV'_bdd ω t)

end Bracket

/-! ### The covariation of integrals of real processes -/

section BracketReal

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X Y : ι → Ω → F}

/-- **The covariation of the integrals of two locally bounded real processes**: for locally
bounded predictable real processes `V` and `W`, almost surely
`[V ● X, W ● Y]_t = ∫_{(⊥, t]} V W d[X, Y]` for all `t`. It is the case of scalar multiplications
of `IsSemimartingale.semimartCovariation_semimartIntegral_cross_indistinguishable`: the bilinear
form `(x, y) ↦ ⟪v x, w y⟫` is `v w ⟪·, ·⟫`, and `⟨⟪·, ·⟫, [[X, Y]]⟩ = [X, Y]`. -/
theorem IsSemimartingale.ae_semimartCovariation_semimartIntegral_semimartIntegral_of_bddAbove
    (hX : IsSemimartingale X 𝓕 P) (hY : IsSemimartingale Y 𝓕 P) {V W : ι → Ω → ℝ}
    (hV : IsStronglyPredictable 𝓕 V) (hV_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t))
    (hW : IsStronglyPredictable 𝓕 W) (hW_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖W s ω‖) '' Iic t)) :
    ∀ᵐ ω ∂P, ∀ t, semimartCovariation (V ●[𝓕, P] X) (W ●[𝓕, P] Y) 𝓕 P t ω
      = stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ↦ V s ω * W s ω)
          (semimartCovariation X Y 𝓕 P · ω) t := by
  obtain ⟨β, hβ⟩ : ∃ β : BilinFormSpace₂ F F, β = BilinFormSpace₂.of F F (innerSL ℝ) := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ_def⟩ : ∃ Φ : ℝ × ℝ → BilinFormSpace₂ F F, Φ = fun p ↦ BilinFormSpace₂.of F F
      ((innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ).bilinearComp (ContinuousLinearMap.lsmul ℝ ℝ p.1)
        (ContinuousLinearMap.lsmul ℝ ℝ p.2)) := ⟨_, rfl⟩
  have hΦ (a b : ℝ) : Φ (a, b) = (a * b) • β := by
    rw [hΦ_def, hβ]
    dsimp only
    rw [← LinearIsometryEquiv.map_smul]
    congr 1
    ext x y
    simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.lsmul_apply,
      innerSL_apply_apply, real_inner_smul_left, real_inner_smul_right,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    change _ = _ * inner ℝ x y
    ring
  have h := hX.semimartCovariation_semimartIntegral_cross_indistinguishable
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (B' := ContinuousLinearMap.lsmul ℝ ℝ) hY hV hV_bdd hW
    hW_bdd
  have h' : semimartCovariation (V ●[𝓕, P] X) (W ●[𝓕, P] Y) 𝓕 P ≡ᵐ[P] fun t ω ↦
      stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ) (fun s ↦ Φ (V s ω, W s ω))
        (semimartTraceCovariation X Y 𝓕 P · ω) t := by
    subst hΦ_def
    exact h
  filter_upwards [h', hX.ae_semimartTraceCovariation_innerSL hY,
    hX.ae_locallyBoundedVariationOn_semimartTraceCovariation hY] with ω h₁ h₂ ⟨hrc, hbv⟩ t
  obtain ⟨K, hK⟩ := hV_bdd ω t
  obtain ⟨K', hK'⟩ := hW_bdd ω t
  rw [h₁ t]
  simp only [hΦ]
  rw [stieltjesIntegral_apply_smul_const hbv hrc (φ := fun s ↦ V s ω * W s ω)
    ((hV.stronglyMeasurable_apply_right ω).mul (hW.stronglyMeasurable_apply_right ω))
    (K := K * K') (fun s hs ↦ ?_) β]
  · congr 1
    ext s
    rw [hβ, h₂ s]
  · rw [norm_mul]
    exact mul_le_mul (hK ⟨s, hs.2, rfl⟩) (hK' ⟨s, hs.2, rfl⟩) (norm_nonneg _)
      ((norm_nonneg _).trans (hK ⟨s, hs.2, rfl⟩))

/-- **The covariation of an integral with a semimartingale** (Protter, II.29): for a locally
bounded predictable real process `V`, `[V ● X, Y] = ∫ V d[X, Y]` up to indistinguishability. It is
the case `W = 1` of
`IsSemimartingale.ae_semimartCovariation_semimartIntegral_semimartIntegral_of_bddAbove`, since
`1 ● Y = Y - Y_⊥` has the same covariations as `Y`. -/
theorem IsSemimartingale.semimartCovariation_semimartIntegral_left_indistinguishable
    (hX : IsSemimartingale X 𝓕 P) (hY : IsSemimartingale Y 𝓕 P) {V : ι → Ω → ℝ}
    (hV : IsStronglyPredictable 𝓕 V) (hV_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) :
    semimartCovariation (V ●[𝓕, P] X) Y 𝓕 P ≡ᵐ[P] fun t ω ↦
      stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (V · ω)
        (semimartCovariation X Y 𝓕 P · ω) t := by
  have hI : IsSemimartingale (V ●[𝓕, P] X) 𝓕 P := isSemimartingale_semimartIntegral
  have hY₁ : IsSemimartingale ((fun _ _ ↦ (1 : ℝ)) ●[𝓕, P] Y) 𝓕 P :=
    isSemimartingale_semimartIntegral
  have h := hX.ae_semimartCovariation_semimartIntegral_semimartIntegral_of_bddAbove hY hV hV_bdd
    (isStronglyPredictable_const 𝓕 (1 : ℝ)) fun ω t ↦ ⟨1, by simp [upperBounds]⟩
  simp only [mul_one] at h
  refine .trans (indistinguishable_of_modification' ?_ ?_ fun t ↦ ?_) h
  · filter_upwards [hI.ae_locallyBoundedVariationOn_semimartCovariation hY] with ω h using h.1
  · filter_upwards [hI.ae_locallyBoundedVariationOn_semimartCovariation hY₁] with ω h using h.1
  rw [semimartCovariation_comm, semimartCovariation_comm (X := V ●[𝓕, P] X)]
  refine (hY.semimartCovariation_ae_eq_of_ae_sub_bot_eq hY₁ hI ?_ t).symm
  filter_upwards [hY.ae_semimartIntegral_lsmul_one] with ω h t
  rw [h, h, sub_self, sub_zero]

end BracketReal

end ProbabilityTheory
