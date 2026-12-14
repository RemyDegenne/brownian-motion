/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.SemimartingaleIntegral.ContinuousPartIntegral
public import BrownianMotion.SemimartingaleIntegral.Decomposition

/-!
# The continuous martingale part of the integral of a vector integrand

For a semimartingale `X` with values in a Hilbert space `F`, a continuous bilinear map
`B : E →L[ℝ] F →L[ℝ] G` into a Hilbert space `G` and `V ∈ L(X)`, `V ∈ L(Xᶜ)` and the continuous
martingale part of `∫ B (V, dX)` is `∫ B (V, dXᶜ)`.

## Main statements

* `ProbabilityTheory.IsSquareIntegrable.isPurelyDiscontinuous_of_stochIntegral`: the integral of a
  bounded predictable process against a purely discontinuous square-integrable martingale is
  purely discontinuous.
* `ProbabilityTheory.IsSemimartingale.semimartContinuousPart_semimartIntegral_eq_zero`: the integral
  of a bounded predictable process against a semimartingale without continuous martingale part has
  no continuous martingale part.
* `ProbabilityTheory.IsSemimartingale.semimartContinuousPart_semimartIntegral_of_norm_le`: for a
  bounded predictable `U`, `(∫ B (U, dX))ᶜ = ∫ B (U, dXᶜ)`.
* `ProbabilityTheory.IsSemimartIntegrable.semimartContinuousPart_semimartIntegral_bilin`: for
  `V ∈ L(X)`, `V ∈ L(Xᶜ)` and `(∫ B (V, dX))ᶜ = ∫ B (V, dXᶜ)`.

## Implementation notes

The bracket formula `[∫ V dX] = ∫ V² d[X]` used for real integrands
(`ProbabilityTheory.IsSemimartIntegrable.semimartContinuousPart_semimartIntegral`) has no simple
analogue for vector integrands. The proof goes through the purely discontinuous martingales
instead.

* A purely discontinuous square-integrable martingale `K` is a limit, in the Hilbert space of
  square-integrable martingales, of square-integrable martingales `Cₙ` of finite variation. For a
  predictable `U` bounded by `C`, the integrals `∫ B (U, dCₙ)` are square-integrable martingales of
  finite variation, hence purely discontinuous, and they converge to `∫ B (U, dK)` since the
  isometric integral has norm at most `‖B‖ C`. The purely discontinuous martingales form a closed
  subspace, so `∫ B (U, dK)` is purely discontinuous.
* By localization, for a locally square-integrable martingale `N` without continuous part, the
  integral `∫ B (U, dN)` has no continuous part. With a decomposition `Z = Z_⊥ + N + A`, the same
  holds for every semimartingale `Z` without continuous part, since `∫ B (U, dA)` has finite
  variation.
* For `X = Z + Xᶜ`, `∫ B (U, dXᶜ)` is a locally square-integrable martingale without jumps, hence
  its own continuous part, and `∫ B (U, dZ)` has no continuous part.
* For a general `V ∈ L(X)`, the normalization `U = (1 + ‖V‖)⁻¹ V` is bounded and
  `∫ B (V, dX) = ∫ (1 + ‖V‖) d(∫ B (U, dX))`. The real case applies to the real integrand
  `1 + ‖V‖`, and associativity transfers the result back to `V`.

## References

* J. Jacod, A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, I.4.52.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 23.7 and 26.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {U V : ι → Ω → E}

/-! ### Purely discontinuous martingales and continuous martingale parts -/

section PurelyDiscontinuous

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] in
/-- A process indistinguishable from a square-integrable martingale is purely discontinuous if and
only if its class lies in the subspace of purely discontinuous square-integrable martingales. -/
lemma IsAESquareIntegrable.isPurelyDiscontinuous_iff_mk_mem {R : ι → Ω → G}
    (hR : IsAESquareIntegrable R 𝓕 P) :
    IsPurelyDiscontinuous R 𝓕 P ↔
      SquareIntegrable.mk R hR ∈ discontinuousSquareIntegrable G P 𝓕 := by
  refine ⟨fun h ↦ h.mk_mem_discontinuousSquareIntegrable, fun h ↦ ⟨hR, fun Y hY hY_jump ↦ ?_⟩⟩
  rw [hR.inner_limitProcess_eq hY]
  exact (Submodule.mem_orthogonal' _ _).1 h _ (hY.mk_mem_continuousSquareIntegrable hY_jump)

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- A continuous martingale part indistinguishable from an adapted process `Y'` with càdlàg paths
can be replaced by `Y'`. -/
lemma IsLocalContinuousPart.congr_right {M Y Y' : ι → Ω → F}
    (hY : IsLocalContinuousPart M Y 𝓕 P) (hY' : StronglyAdapted 𝓕 Y')
    (hY'_cadlag : ∀ ω, IsCadlag (Y' · ω)) (h : Y ≡ᵐ[P] Y') :
    IsLocalContinuousPart M Y' 𝓕 P :=
  ⟨hY', hY'_cadlag, fun τ hτ hK ↦
    (Indistinguishable.stopIndicator h τ).symm.trans (hY.stopIndicator_eq τ hτ hK)⟩

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- If `0` is a continuous martingale part of `M`, the square-integrable martingales
`1_{τ > ⊥} (M - M_⊥)^τ` are purely discontinuous. -/
lemma IsLocalContinuousPart.isPurelyDiscontinuous_stopIndicator {M : ι → Ω → F}
    (hM : IsLocalContinuousPart M 0 𝓕 P) {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ)
    (hK : IsSquareIntegrable (MeasureTheory.stopIndicator τ (M - fun _ ↦ M ⊥)) 𝓕 P) :
    IsPurelyDiscontinuous (MeasureTheory.stopIndicator τ (M - fun _ ↦ M ⊥)) 𝓕 P := by
  have h₁ := hM.stopIndicator_eq τ hτ hK
  have h₂ := continuousPart_ae_eq_stopIndicator hK.isAESquareIntegrable
    (stopIndicator_sub_bot_bot τ M) hτ (by rw [stopIndicator_stopIndicator, inf_idem])
  refine (isPurelyDiscontinuous_discontinuousPart hK.isAESquareIntegrable).congr ?_
  filter_upwards [h₁, h₂] with ω e₁ e₂ t
  have h0 : continuousPart (MeasureTheory.stopIndicator τ (M - fun _ ↦ M ⊥)) 𝓕 P t ω = 0 := by
    rw [e₂ t, ← e₁ t]
    simp [stopIndicator_apply]
  rw [discontinuousPart_def, Pi.sub_apply, Pi.sub_apply, h0, sub_zero]

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- A purely discontinuous square-integrable martingale has no continuous part. -/
lemma IsPurelyDiscontinuous.continuousPart_eq_zero {K : ι → Ω → F}
    (hK : IsPurelyDiscontinuous K 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, continuousPart K 𝓕 P t ω = 0 := by
  have h0 : IsAESquareIntegrable (0 : ι → Ω → F) 𝓕 P := by
    simpa using hK.1.sub hK.1
  have h := indist_continuousPart h0 (ae_of_all _ fun ω t ↦ by simp) hK hK.1
    (ae_of_all _ fun ω t ↦ by simp)
  filter_upwards [h] with ω hω t
  exact (hω t).symm

end PurelyDiscontinuous

/-! ### Integrals against purely discontinuous square-integrable martingales -/

section SquareIntegrable

/-- **The isometric bound for bounded integrands**: the stochastic integral of a predictable
process bounded by `C` against a square-integrable martingale `M` is indistinguishable from a
square-integrable martingale of norm at most `‖B‖ C ‖M‖`. -/
lemma IsSquareIntegrable.exists_stochIntegral_norm_le {M : ι → Ω → F}
    (hM : IsSquareIntegrable M 𝓕 P) (hU : IsStronglyPredictable 𝓕 U) {C : ℝ} (hC : 0 ≤ C)
    (hUC : ∀ t ω, ‖U t ω‖ ≤ C) :
    ∃ L : SquareIntegrable G P 𝓕, (∀ᵐ ω ∂P, ∀ t, stochIntegral B U M 𝓕 P t ω = L t ω) ∧
      ‖L‖ ≤ ‖B‖ * C * ‖SquareIntegrable.mk M hM.isAESquareIntegrable‖ := by
  have := hM.isFiniteMeasure_predQuadVariationMeasure
  have hU_mem : MemLp (uncurry U) 2 (predQuadVariationMeasure M P 𝓕) :=
    MemLp.of_bound (hU.mono 𝓕.predictable_le_prod).aestronglyMeasurable C
      (ae_of_all _ fun p ↦ hUC p.1 p.2)
  refine ⟨stochasticIntegralL2 B hM (hU.toL2Predictable hU_mem),
    hM.ae_stochIntegral_eq_stochasticIntegralL2 hU hUC hU_mem, ?_⟩
  -- the norm of `U` in `L²` of the Doléans measure of `⟨M⟩`
  have hU_sq : ‖hU.toL2Predictable hU_mem‖ₑ ^ 2
      ≤ (ENNReal.ofReal C * ‖SquareIntegrable.mk M hM.isAESquareIntegrable‖ₑ) ^ 2 := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae (hU.coeFn_toL2Predictable hU_mem),
      eLpNorm_trim 𝓕.predictable_le_prod hU,
      eLpNorm_two_sq (hU.mono 𝓕.predictable_le_prod).aestronglyMeasurable, mul_pow,
      SquareIntegrable.enorm_mk hM]
    calc ∫⁻ p, ‖uncurry U p‖ₑ ^ 2 ∂(predQuadVariationMeasure M P 𝓕)
        ≤ ∫⁻ _, ENNReal.ofReal C ^ 2 ∂(predQuadVariationMeasure M P 𝓕) := by
          refine lintegral_mono fun p ↦ ?_
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hUC p.1 p.2)
      _ = ENNReal.ofReal C ^ 2 * predQuadVariationMeasure M P 𝓕 univ := lintegral_const _
      _ ≤ ENNReal.ofReal C ^ 2 * (⨆ t, eLpNorm (M t) 2 P) ^ 2 := by
          gcongr
          refine hM.predQuadVariationMeasure_univ_le.trans (iSup_le fun t ↦ ?_)
          rw [← eLpNorm_two_sq ((hM.martingale.stronglyAdapted t).mono
            (𝓕.le t)).aestronglyMeasurable]
          exact pow_le_pow_left' (le_iSup (fun t ↦ eLpNorm (M t) 2 P) t) 2
  have hU_le := (ENNReal.pow_le_pow_left_iff two_ne_zero).1 hU_sq
  have hU_norm : ‖hU.toL2Predictable hU_mem‖
      ≤ C * ‖SquareIntegrable.mk M hM.isAESquareIntegrable‖ := by
    rw [← toReal_eNorm, ← toReal_eNorm (SquareIntegrable.mk M hM.isAESquareIntegrable),
      ← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top) hU_le
  calc ‖stochasticIntegralL2 B hM (hU.toL2Predictable hU_mem)‖
      ≤ ‖stochasticIntegralL2 B hM‖ * ‖hU.toL2Predictable hU_mem‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖B‖ * (C * ‖SquareIntegrable.mk M hM.isAESquareIntegrable‖) := by
        gcongr
        exact norm_stochasticIntegralL2_le hM
    _ = ‖B‖ * C * ‖SquareIntegrable.mk M hM.isAESquareIntegrable‖ := by ring

/-- For a square-integrable martingale `M` of finite variation and a bounded predictable process
`U`, a square-integrable version `L` of `∫ B (U, dM)` is purely discontinuous: it is
indistinguishable from the pathwise Stieltjes integral, a square-integrable martingale of finite
variation vanishing at `⊥`. -/
lemma IsSquareIntegrable.mem_discontinuousSquareIntegrable_of_hasFiniteVariation
    {M : ι → Ω → F} (hM : IsSquareIntegrable M 𝓕 P) (hM_fv : HasFiniteVariation M)
    (hU : IsStronglyPredictable 𝓕 U) {C : ℝ} (hUC : ∀ t ω, ‖U t ω‖ ≤ C)
    {L : SquareIntegrable G P 𝓕} (hL : ∀ᵐ ω ∂P, ∀ t, stochIntegral B U M 𝓕 P t ω = L t ω) :
    L ∈ discontinuousSquareIntegrable G P 𝓕 := by
  have hM_ad : StronglyAdapted 𝓕 M := hM.martingale.stronglyAdapted
  have hMs : IsSemimartingale M 𝓕 P := hM.martingale.isSemimartingale hM.cadlag
  have hbdd : ∀ ω t, BddAbove ((fun s ↦ ‖U s ω‖) '' Iic t) :=
    fun ω t ↦ ⟨C, by rintro _ ⟨s, -, rfl⟩; exact hUC s ω⟩
  have hUM : StieltjesIntegrable U M :=
    hU.isStronglyProgressive.stieltjesIntegrable hM_fv fun ω t ↦ ⟨C, fun s _ ↦ hUC s ω⟩
  set S := stieltjesIntegralProcess B U M with hS_def
  have hS_ad : StronglyAdapted 𝓕 S :=
    stronglyAdapted_stieltjesIntegralProcess_of_isStronglyPredictable hM_ad hM_fv hU hUM
  have hS_fv : HasFiniteVariation S := hasFiniteVariation_stieltjesIntegralProcess hM_fv hUM
  -- `L` is indistinguishable from the Stieltjes integral `S`
  have hLS : (L : ι → Ω → G) ≡ᵐ[P] S := by
    filter_upwards [hL, hMs.semimartIntegral_eq_stochIntegral_of_bddAbove (B := B) hU hbdd,
      (hM_fv.isSemimartIntegrable (B := B) (P := P) hM_ad hU hUM).2] with ω e₁ e₂ e₃ t
    rw [← e₁ t, ← e₂ t, e₃ t]
  have hS : IsSquareIntegrable S 𝓕 P :=
    L.isSquareIntegrable_coe.congr hS_ad (fun ω ↦ isCadlag_stieltjesIntegralProcess hM_fv hUM ω)
      hLS
  have hS_pd := hS.isPurelyDiscontinuous_of_hasFiniteVariation hS_fv
    (ae_of_all _ fun ω ↦ by rw [hS_def, stieltjesIntegralProcess_bot]; rfl)
  have hL_eq : L = SquareIntegrable.mk S hS.isAESquareIntegrable := by
    ext
    exact hLS.trans (SquareIntegrable.mk_indist hS.isAESquareIntegrable).symm
  rw [hL_eq]
  exact hS_pd.mk_mem_discontinuousSquareIntegrable

/-- **The integral against a purely discontinuous martingale is purely discontinuous**: for a
purely discontinuous square-integrable martingale `K` and a bounded predictable process `U`, every
square-integrable version of `∫ B (U, dK)` is purely discontinuous.

`K` is a limit of square-integrable martingales `Cₙ` of finite variation, the integrals
`∫ B (U, dCₙ)` are purely discontinuous and converge to `∫ B (U, dK)` in the space of
square-integrable martingales, in which the purely discontinuous martingales form a closed
subspace. -/
theorem IsSquareIntegrable.isPurelyDiscontinuous_of_stochIntegral {K : ι → Ω → F}
    (hK : IsSquareIntegrable K 𝓕 P) (hK_pd : IsPurelyDiscontinuous K 𝓕 P)
    (hU : IsStronglyPredictable 𝓕 U) {C : ℝ} (hUC : ∀ t ω, ‖U t ω‖ ≤ C) {R : ι → Ω → G}
    (hR : IsAESquareIntegrable R 𝓕 P)
    (hRK : ∀ᵐ ω ∂P, ∀ t, R t ω = stochIntegral B U K 𝓕 P t ω) :
    IsPurelyDiscontinuous R 𝓕 P := by
  obtain ⟨C', hC', hUC'⟩ : ∃ C', 0 ≤ C' ∧ ∀ t ω, ‖U t ω‖ ≤ C' :=
    ⟨max C 0, le_max_right _ _, fun t ω ↦ (hUC t ω).trans (le_max_left _ _)⟩
  have hKs : IsSemimartingale K 𝓕 P := hK.martingale.isSemimartingale hK.cadlag
  obtain ⟨L, hL, -⟩ := hK.exists_stochIntegral_norm_le (B := B) hU hC' hUC'
  -- approximation of `K` by square-integrable martingales of finite variation
  have h_approx (n : ℕ) := hK_pd.exists_hasFiniteVariation_norm_sub_lt
    (Nat.one_div_pos_of_nat (n := n))
  choose D hD hD_fv hD_lt using h_approx
  have hL_n (n : ℕ) := (hD n).exists_stochIntegral_norm_le (B := B) hU hC' hUC'
  choose L' hL' hL'_le using hL_n
  have hL_mem (n : ℕ) : L' n ∈ discontinuousSquareIntegrable G P 𝓕 :=
    (hD n).mem_discontinuousSquareIntegrable_of_hasFiniteVariation (hD_fv n) hU hUC' (hL' n)
  -- the integrals against `K - Dₙ`
  have hL_diff (n : ℕ) := (hK.sub (hD n)).exists_stochIntegral_norm_le (B := B) hU hC' hUC'
  choose L'' hL'' hL''_le using hL_diff
  have h_sub (n : ℕ) : L - L' n = L'' n := by
    have hDs : IsSemimartingale (D n) 𝓕 P := (hD n).martingale.isSemimartingale (hD n).cadlag
    ext
    filter_upwards [SquareIntegrable.coe_sub L (L' n), hL, hL' n, hL'' n,
      hKs.ae_stochIntegral_sub_right (B := B) hDs hU hUC'] with ω e₀ e₁ e₂ e₃ e₄ t
    rw [e₀ t, Pi.sub_apply, Pi.sub_apply, ← e₁ t, ← e₂ t, ← e₃ t, ← e₄ t]
    rfl
  have h_norm (n : ℕ) : ‖L - L' n‖ ≤ ‖B‖ * C' * (1 / (n + 1)) := by
    rw [h_sub n]
    refine (hL''_le n).trans ?_
    gcongr
    rw [SquareIntegrable.mk_sub (hX := hK.isAESquareIntegrable)
      (hY := (hD n).isAESquareIntegrable)]
    exact (hD_lt n).le
  -- the limit is purely discontinuous
  have h_tendsto : Tendsto L' atTop (𝓝 L) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ ↦ ‖B‖ * C' * (1 / ((n : ℝ) + 1)))
      (fun n ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · rw [norm_sub_rev]
      exact h_norm n
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (‖B‖ * C')
  have hL_pd : L ∈ discontinuousSquareIntegrable G P 𝓕 :=
    (Submodule.isClosed_orthogonal _).mem_of_tendsto h_tendsto (Eventually.of_forall hL_mem)
  have hR_eq : SquareIntegrable.mk R hR = L := by
    ext
    filter_upwards [SquareIntegrable.mk_indist hR, hRK, hL] with ω e₁ e₂ e₃ t
    rw [e₁ t, e₂ t, e₃ t]
  exact hR.isPurelyDiscontinuous_iff_mk_mem.2 (hR_eq ▸ hL_pd)

end SquareIntegrable

/-! ### Locally square-integrable martingales and semimartingales without continuous part -/

section Local

/-- **The integral against a martingale without continuous part has no continuous part**: let `N`
be an adapted locally square-integrable martingale with càdlàg paths such that `0` is a continuous
martingale part of `N`, and let `U` be a bounded predictable process. Then `0` is a continuous
martingale part of every adapted locally square-integrable version `N'` of `∫ B (U, dN)` with
`N'_⊥ = 0`. Along a common localizing sequence of `N - N_⊥` and `N'`, the stopped processes of
`N'` are integrals against the stopped processes of `N - N_⊥`, which are purely discontinuous. -/
theorem IsLocallySquareIntegrable.isLocalContinuousPart_zero_of_stochIntegral
    {N : ι → Ω → F} (hN : IsLocallySquareIntegrable N 𝓕 P) (hN_ad : StronglyAdapted 𝓕 N)
    (hN_cadlag : ∀ ω, IsCadlag (N · ω)) (hN0 : IsLocalContinuousPart N 0 𝓕 P)
    (hU : IsStronglyPredictable 𝓕 U) {C : ℝ} (hUC : ∀ t ω, ‖U t ω‖ ≤ C) {N' : ι → Ω → G}
    (hN' : IsLocallySquareIntegrable N' 𝓕 P) (hN'_ad : StronglyAdapted 𝓕 N')
    (hN'_bot : N' ⊥ = 0) (hN'_eq : ∀ᵐ ω ∂P, ∀ t, N' t ω = stochIntegral B U N 𝓕 P t ω) :
    IsLocalContinuousPart N' 0 𝓕 P := by
  have hNs : IsSemimartingale N 𝓕 P :=
    IsLocalMartingale.isSemimartingale (hN.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) hN_ad
      hN_cadlag
  have hN₀s : IsSemimartingale (fun _ ↦ N ⊥ : ι → Ω → F) 𝓕 P :=
    (hasFiniteVariation_const_fun (N ⊥)).isSemimartingale fun _ ↦ (hN_ad ⊥).mono (𝓕.mono bot_le)
  have hNN₀s : IsSemimartingale (N - fun _ ↦ N ⊥) 𝓕 P := hNs.sub hN₀s
  have hbdd : ∀ ω t, BddAbove ((fun s ↦ ‖U s ω‖) '' Iic t) :=
    fun ω t ↦ ⟨C, by rintro _ ⟨s, -, rfl⟩; exact hUC s ω⟩
  have hY := hN'.isLocalContinuousPart_localContinuousPart hN'_ad
  refine hY.congr_right (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ IsCadlag.const) ?_
  obtain ⟨τ₁, hτ₁, h₁⟩ := hN.sub_bot hN_ad
  obtain ⟨τ₂, hτ₂, h₂⟩ := hN'.sub_bot hN'_ad
  simp only [stoppedProcess_indicator_eq_stopIndicator] at h₁ h₂
  have hτ := hτ₁.min hτ₂
  refine indistinguishable_of_stopIndicator hτ.tendsto_top fun n ↦ ?_
  set ρ : Ω → WithTop ι := min τ₁ τ₂ n with hρ_def
  have hρ : IsStoppingTime 𝓕 ρ := hτ.isStoppingTime n
  have hρ₁ : ρ ⊓ τ₁ n = ρ := funext fun ω ↦ inf_eq_left.2 (min_le_left _ _)
  have hρ₂ : ρ ⊓ τ₂ n = ρ := funext fun ω ↦ inf_eq_left.2 (min_le_right _ _)
  -- the stopped processes are square integrable
  have hK : IsSquareIntegrable (stopIndicator ρ (N - fun _ ↦ N ⊥)) 𝓕 P := by
    have := isStable_isSquareIntegrable _ (h₁ n) ρ hρ
    rwa [stoppedProcess_indicator_eq_stopIndicator, stopIndicator_stopIndicator, hρ₁] at this
  have hK' : IsSquareIntegrable (stopIndicator ρ (N' - fun _ ↦ N' ⊥)) 𝓕 P := by
    have := isStable_isSquareIntegrable _ (h₂ n) ρ hρ
    rwa [stoppedProcess_indicator_eq_stopIndicator, stopIndicator_stopIndicator, hρ₂] at this
  -- `1_{ρ > ⊥} (N' - N'_⊥)^ρ` is the integral against `1_{ρ > ⊥} (N - N_⊥)^ρ`
  have hK'_eq : ∀ᵐ ω ∂P, ∀ t, stopIndicator ρ (N' - fun _ ↦ N' ⊥) t ω
      = stochIntegral B U (stopIndicator ρ (N - fun _ ↦ N ⊥)) 𝓕 P t ω := by
    filter_upwards [hNN₀s.stochIntegral_stopIndicator
        (hNN₀s.isStochIntegrable_of_bddAbove (B := B) hU hbdd) hρ,
      hNs.ae_stochIntegral_sub_right (B := B) hN₀s hU hUC, hN'_eq] with ω e₁ e₂ e₃ t
    rw [e₁ t, stopIndicator_apply, stopIndicator_apply]
    split_ifs
    · simp only [Pi.sub_apply, hN'_bot, Pi.zero_apply, sub_zero]
      rw [e₃]
      have e₂' := e₂ (min (t : WithTop ι) (ρ ω)).untopA
      rw [stochIntegral_const_right, Pi.zero_apply, Pi.zero_apply, sub_zero] at e₂'
      exact e₂'.symm
    · rfl
  have hK'_pd := hK.isPurelyDiscontinuous_of_stochIntegral
    (hN0.isPurelyDiscontinuous_stopIndicator hρ hK) hU hUC hK'.isAESquareIntegrable hK'_eq
  filter_upwards [hY.stopIndicator_eq ρ hρ hK', hK'_pd.continuousPart_eq_zero] with ω e₁ e₂ t
  rw [e₁ t, stopIndicator_apply, stopIndicator_apply]
  split_ifs
  · simp only [e₂, Pi.zero_apply]
  · rfl

/-- **The integral against a semimartingale without continuous part has no continuous part**: for a
semimartingale `Z` with `Zᶜ = 0` and a bounded predictable process `U`, `(∫ B (U, dZ))ᶜ = 0`. For a
decomposition `Z = Z_⊥ + N + A`, `0` is a continuous martingale part of `N`, hence of a version of
`∫ B (U, dN)`, and `∫ B (U, dA)` has finite variation. -/
theorem IsSemimartingale.semimartContinuousPart_semimartIntegral_eq_zero {Z : ι → Ω → F}
    (hZ : IsSemimartingale Z 𝓕 P) (hZc : ∀ᵐ ω ∂P, ∀ t, semimartContinuousPart Z 𝓕 P t ω = 0)
    (hU : IsStronglyPredictable 𝓕 U) {C : ℝ} (hUC : ∀ t ω, ‖U t ω‖ ≤ C) :
    ∀ᵐ ω ∂P, ∀ t, semimartContinuousPart (U ●[B; 𝓕, P] Z) 𝓕 P t ω = 0 := by
  obtain ⟨N, A, hN, hN_ad, hN_cadlag, hA, hA_fv, hZNA⟩ := hZ.exists_decomposition
  have hN0 : IsLocalContinuousPart N 0 𝓕 P :=
    (IsSemimartingale.isLocalContinuousPart_semimartContinuousPart hN hN_ad hN_cadlag hA hA_fv
      hZNA).congr_right (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ IsCadlag.const) hZc
  obtain ⟨N', hN', hN'_ad, hN'_cadlag, hN'_bot, hN'_eq⟩ :=
    hN.exists_isLocallySquareIntegrable_stochIntegral (B := B) hN_ad hN_cadlag hU hUC
  have hN'0 := hN.isLocalContinuousPart_zero_of_stochIntegral hN_ad hN_cadlag hN0 hU hUC hN'
    hN'_ad hN'_bot hN'_eq
  have hbdd : ∀ ω t, BddAbove ((fun s ↦ ‖U s ω‖) '' Iic t) :=
    fun ω t ↦ ⟨C, by rintro _ ⟨s, -, rfl⟩; exact hUC s ω⟩
  have hUA : StieltjesIntegrable U A :=
    hU.isStronglyProgressive.stieltjesIntegrable hA_fv fun ω t ↦ ⟨C, fun s _ ↦ hUC s ω⟩
  have h_eq := hZ.semimartIntegral_eq_stochIntegral_of_bddAbove (B := B) hU hbdd
  obtain ⟨Y, hY_def⟩ : ∃ Y, Y = (U ●[B; 𝓕, P] Z) := ⟨_, rfl⟩
  have hY_bot : Y ⊥ = 0 := by rw [hY_def, semimartIntegral_bot]
  rw [← hY_def] at h_eq ⊢
  have hdec : ∀ᵐ ω ∂P, ∀ t, Y t ω = Y ⊥ ω + N' t ω + stieltjesIntegralProcess B U A t ω := by
    filter_upwards [h_eq, ae_stochIntegral_eq_add_stieltjesIntegralProcess (B := B)
      hZ.stronglyAdapted hZ.isRightContinuous hN hN_ad hN_cadlag hA hA_fv hZNA hU hUC, hN'_eq]
      with ω e₁ e₂ e₃ t
    rw [hY_bot, Pi.zero_apply, zero_add, e₁ t, e₂ t, e₃ t]
  have h := IsSemimartingale.isLocalContinuousPart_semimartContinuousPart hN' hN'_ad hN'_cadlag
    (stronglyAdapted_stieltjesIntegralProcess_of_isStronglyPredictable hA hA_fv hU hUA)
    (hasFiniteVariation_stieltjesIntegralProcess hA_fv hUA) hdec
  exact h.indistinguishable hN'0 hN' hN'_ad

end Local

/-! ### The continuous martingale part of the integral -/

/-- **The continuous martingale part of the integral of a bounded integrand**: for a bounded
predictable process `U`, `(∫ B (U, dX))ᶜ = ∫ B (U, dXᶜ)` up to indistinguishability. The integral
`∫ B (U, dXᶜ)` is a locally square-integrable martingale without jumps, hence its own continuous
part, and `∫ B (U, d(X - Xᶜ))` has no continuous part. -/
theorem IsSemimartingale.semimartContinuousPart_semimartIntegral_of_norm_le
    (hX : IsSemimartingale X 𝓕 P) (hU : IsStronglyPredictable 𝓕 U) {C : ℝ}
    (hUC : ∀ t ω, ‖U t ω‖ ≤ C) :
    ∀ᵐ ω ∂P, ∀ t, semimartContinuousPart (U ●[B; 𝓕, P] X) 𝓕 P t ω
      = (U ●[B; 𝓕, P] semimartContinuousPart X 𝓕 P) t ω := by
  obtain ⟨hc, hc_ad, hc_cadlag, hc_jump, hc_bot⟩ :=
    hX.isLocallySquareIntegrable_semimartContinuousPart
  have hcc := hc.semimartContinuousPart_of_jump_eq_zero hc_ad hc_cadlag hc_jump
    (by filter_upwards [hc_bot] with ω hω using hω)
  -- an opaque name for `Xᶜ`
  obtain ⟨Xc, hXc_def⟩ : ∃ Xc, Xc = semimartContinuousPart X 𝓕 P := ⟨_, rfl⟩
  rw [← hXc_def] at hc hc_ad hc_cadlag hc_jump hc_bot hcc ⊢
  have hXcs : IsSemimartingale Xc 𝓕 P :=
    IsLocalMartingale.isSemimartingale (hc.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) hc_ad hc_cadlag
  have hbdd : ∀ ω t, BddAbove ((fun s ↦ ‖U s ω‖) '' Iic t) :=
    fun ω t ↦ ⟨C, by rintro _ ⟨s, -, rfl⟩; exact hUC s ω⟩
  -- `∫ B (U, dXᶜ)` is a locally square-integrable martingale without jumps
  have hUc := hXcs.isSemimartIntegrable_of_bddAbove (B := B) hU hbdd
  have hW_jump₀ := hUc.ae_jump_semimartIntegral hXcs
  have hW_loc := hc.isLocallySquareIntegrable_semimartIntegral (B := B) hc_ad hc_cadlag hU hUC
  have hWs : IsSemimartingale (U ●[B; 𝓕, P] Xc) 𝓕 P := isSemimartingale_semimartIntegral
  obtain ⟨W, hW_def⟩ : ∃ W, W = (U ●[B; 𝓕, P] Xc) := ⟨_, rfl⟩
  have hW_bot : W ⊥ = 0 := by rw [hW_def, semimartIntegral_bot]
  rw [← hW_def] at hW_jump₀ hW_loc hWs ⊢
  have hW_jump : ∀ᵐ ω ∂P, ∀ t, Δ (W · ω) t = 0 := by
    filter_upwards [hW_jump₀, hc_jump] with ω h₁ h₂ t
    rw [h₁ t, h₂ t, map_zero]
  have hWc := hW_loc.semimartContinuousPart_of_jump_eq_zero hWs.stronglyAdapted hWs.isCadlag
    hW_jump (ae_of_all _ fun ω ↦ by rw [hW_bot, Pi.zero_apply])
  -- `Z = X - Xᶜ` has no continuous part
  have hZs : IsSemimartingale (X + (-1 : ℝ) • Xc) 𝓕 P := hX.add (hXcs.const_smul (-1))
  obtain ⟨Z, hZ_def⟩ : ∃ Z, Z = X + (-1 : ℝ) • Xc := ⟨_, rfl⟩
  rw [← hZ_def] at hZs
  have hXZ : X = Z + Xc := by
    ext t ω
    simp [hZ_def]
  have hZc : ∀ᵐ ω ∂P, ∀ t, semimartContinuousPart Z 𝓕 P t ω = 0 := by
    have h_add := hZs.semimartContinuousPart_add hXcs
    rw [← hXZ, ← hXc_def] at h_add
    filter_upwards [h_add, hcc] with ω h₁ h₂ t
    have := h₁ t
    rw [Pi.add_apply, Pi.add_apply, h₂ t] at this
    linear_combination (norm := abel_nf) -this
  -- `R = ∫ B (U, dZ)` has no continuous part
  have hRc := hZs.semimartContinuousPart_semimartIntegral_eq_zero (B := B) hZc hU hUC
  have hUZ := hZs.isSemimartIntegrable_of_bddAbove (B := B) hU hbdd
  have hRs : IsSemimartingale (U ●[B; 𝓕, P] Z) 𝓕 P := isSemimartingale_semimartIntegral
  obtain ⟨-, h_add⟩ := hUZ.add_right hZs hXcs hUc
  rw [← hXZ, ← hW_def] at h_add
  obtain ⟨R, hR_def⟩ : ∃ R, R = (U ●[B; 𝓕, P] Z) := ⟨_, rfl⟩
  rw [← hR_def] at hRc hRs h_add
  -- `∫ B (U, dX) = R + ∫ B (U, dXᶜ)`
  have hUXs : IsSemimartingale (U ●[B; 𝓕, P] X) 𝓕 P := isSemimartingale_semimartIntegral
  have hUX : ∀ᵐ ω ∂P, ∀ t, (U ●[B; 𝓕, P] X) t ω = (R + W) t ω := by
    filter_upwards [h_add] with ω e t
    rw [e t, Pi.add_apply, Pi.add_apply]
  filter_upwards [hUXs.semimartContinuousPart_congr hUX, hRs.semimartContinuousPart_add hWs, hWc,
    hRc] with ω e₁ e₂ e₃ e₄ t
  rw [e₁ t, e₂ t, Pi.add_apply, Pi.add_apply, e₃ t, e₄ t, zero_add]

/-- **The continuous martingale part of a stochastic integral, vector integrands** (Jacod–Shiryaev,
I.4.52): for `V ∈ L(X)`, `V ∈ L(Xᶜ)` and `(∫ B (V, dX))ᶜ = ∫ B (V, dXᶜ)` up to
indistinguishability.

For the bounded normalization `U = (1 + ‖V‖)⁻¹ V`, `(∫ B (U, dX))ᶜ = ∫ B (U, dXᶜ)`
(`IsSemimartingale.semimartContinuousPart_semimartIntegral_of_norm_le`). The real case
`IsSemimartIntegrable.semimartContinuousPart_semimartIntegral`, for the integrand `1 + ‖V‖`
against `∫ B (U, dX)`, and associativity conclude. -/
theorem IsSemimartIntegrable.semimartContinuousPart_semimartIntegral_bilin
    (hX : IsSemimartingale X 𝓕 P) (hV : IsSemimartIntegrable B V X 𝓕 P) :
    IsSemimartIntegrable B V (semimartContinuousPart X 𝓕 P) 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, semimartContinuousPart (V ●[B; 𝓕, P] X) 𝓕 P t ω
        = (V ●[B; 𝓕, P] semimartContinuousPart X 𝓕 P) t ω := by
  have hV_pred := hV.isStronglyPredictable
  obtain ⟨hc, hc_ad, hc_cadlag, -, -⟩ := hX.isLocallySquareIntegrable_semimartContinuousPart
  -- the normalized integral `Z₀ = ∫ B (U, dX)` and its continuous part
  have hZ₀c := hX.semimartContinuousPart_semimartIntegral_of_norm_le (B := B) hV_pred.normalize
    (C := 1) fun _ _ ↦ norm_inv_one_add_norm_smul_le _
  have hK := hV.isSemimartIntegrable_one_add_norm hX
  have hZ₀s : IsSemimartingale
      ((fun t ω ↦ (1 + ‖V t ω‖)⁻¹ • V t ω) ●[B; 𝓕, P] X) 𝓕 P :=
    isSemimartingale_semimartIntegral
  have hVX := hV.ae_semimartIntegral_eq_normalize hX
  obtain ⟨Xc, hXc_def⟩ : ∃ Xc, Xc = semimartContinuousPart X 𝓕 P := ⟨_, rfl⟩
  rw [← hXc_def] at hc hc_ad hc_cadlag hZ₀c ⊢
  have hXcs : IsSemimartingale Xc 𝓕 P :=
    IsLocalMartingale.isSemimartingale (hc.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) hc_ad hc_cadlag
  have hU_Xc := hXcs.isSemimartIntegrable_normalize (B := B) hV_pred
  have hW : IsSemimartingale ((fun t ω ↦ (1 + ‖V t ω‖)⁻¹ • V t ω) ●[B; 𝓕, P] Xc) 𝓕 P :=
    isSemimartingale_semimartIntegral
  obtain ⟨Z₀, hZ₀_def⟩ :
      ∃ Z₀, Z₀ = ((fun t ω ↦ (1 + ‖V t ω‖)⁻¹ • V t ω) ●[B; 𝓕, P] X) := ⟨_, rfl⟩
  rw [← hZ₀_def] at hZ₀c hK hZ₀s hVX
  -- the real case for `1 + ‖V‖` against `Z₀`
  obtain ⟨hKc, hKc_eq⟩ := hK.semimartContinuousPart_semimartIntegral hZ₀s
  have hZ₀cs : IsSemimartingale (semimartContinuousPart Z₀ 𝓕 P) 𝓕 P := by
    obtain ⟨h₁, h₂, h₃, -, -⟩ := hZ₀s.isLocallySquareIntegrable_semimartContinuousPart
    exact IsLocalMartingale.isSemimartingale (h₁.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) h₂ h₃
  -- transfer to `∫ B (U, dXᶜ)`
  obtain ⟨hK', hK'_eq⟩ := hKc.congr_right hZ₀cs hW
    (by filter_upwards [hZ₀c] with ω hω t using by rw [hω t, hω ⊥])
  -- associativity against `Xᶜ`
  obtain ⟨hVc, hVc_eq⟩ := hU_Xc.smul_of_isSemimartIntegrable hXcs hK'
  simp only [one_add_norm_smul_inv_one_add_norm_smul] at hVc hVc_eq
  refine ⟨hVc, ?_⟩
  have hVXs : IsSemimartingale (V ●[B; 𝓕, P] X) 𝓕 P := isSemimartingale_semimartIntegral
  filter_upwards [hVXs.semimartContinuousPart_congr hVX, hKc_eq, hK'_eq, hVc_eq]
    with ω e₁ e₂ e₃ e₄ t
  rw [e₁ t, e₂ t, ← e₃ t, e₄ t]

end ProbabilityTheory
