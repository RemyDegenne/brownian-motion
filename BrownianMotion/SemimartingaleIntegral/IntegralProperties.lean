/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.SemimartingaleIntegral.Integral

/-!
# Properties of the stochastic integral against a semimartingale

We prove the properties of the integral `∫ B (V, dX)` of a process `V ∈ L(X)`
(`ProbabilityTheory.semimartIntegral`, notation `V ●[B; 𝓕, P] X`): agreement with the Stieltjes
integral and with the integral against locally square-integrable martingales, jumps, stopping of
the integrand and of the integrator, linearity in the integrator, continuous linear maps of the
values and of the integrator, associativity and dominated convergence for scalar multipliers.

## Main statements

* `ProbabilityTheory.HasFiniteVariation.isSemimartIntegrable`,
  `ProbabilityTheory.IsLocallySquareIntegrable.isSemimartIntegrable`: agreement with the pathwise
  Stieltjes integral and with the integral against locally square-integrable martingales.
* `ProbabilityTheory.IsSemimartIntegrable.ae_jump_semimartIntegral`: the jumps of the integral are
  `Δ (∫ B (V, dX))_t = B (V_t, ΔX_t)`.
* `ProbabilityTheory.IsSemimartIntegrable.ite_le`: stopping the integrand,
  `(∫ B (V, dX))^τ = ∫ B (1_{[[⊥, τ]]} V, dX)`.
* `ProbabilityTheory.IsSemimartIntegrable.stoppedProcess`: stopping the integrator,
  `∫ B (V, dX^τ) = (∫ B (V, dX))^τ`.
* `ProbabilityTheory.IsSemimartIntegrable.congr_right`: the integral depends only on the increments
  of the integrator, up to indistinguishability.
* `ProbabilityTheory.IsSemimartIntegrable.congr_of_bot_lt`: the value of the integrand at `⊥` plays
  no role.
* `ProbabilityTheory.IsSemimartIntegrable.ae_stoppedProcess_congr_left`,
  `ProbabilityTheory.IsSemimartIntegrable.ae_stoppedProcess_congr_right`: locality: the integral up
  to a stopping time `τ` depends only on the integrand and the integrator up to `τ`.
* `ProbabilityTheory.IsSemimartingale.isSemimartIntegrable_of_ite_le`: `L(X)` is local, with
  `ProbabilityTheory.TendstoEmery.of_stoppedProcess`: the convergence in the Émery topology is
  local.
* `ProbabilityTheory.IsSemimartIntegrable.add_right`,
  `ProbabilityTheory.IsSemimartIntegrable.smul_right`: linearity in the integrator.
* `ProbabilityTheory.IsSemimartIntegrable.compL_comp`: `∫ (M ∘ B) (V, dX) = M (∫ B (V, dX))` for a
  continuous linear map `M` of the values.
* `ProbabilityTheory.IsSemimartingale.isSemimartIntegrable_continuousLinearMap_comp_iff`,
  `ProbabilityTheory.IsSemimartingale.ae_semimartIntegral_continuousLinearMap_comp`: for a
  continuous linear map `L` of the integrator, the integrable processes with respect to `L ∘ X` for
  `B` are the integrable processes with respect to `X` for `(v, x) ↦ B (v, L x)`, with the same
  integrals. For a real integrand, `∫ V d(L ∘ X) = L (∫ V dX)`
  (`ProbabilityTheory.IsSemimartIntegrable.continuousLinearMap_comp`).
* `ProbabilityTheory.IsSemimartingale.ae_stochIntegral_compL_comp_of_norm_le`,
  `ProbabilityTheory.IsSemimartingale.ae_stochIntegral_continuousLinearMap_comp_right_of_norm_le`,
  `ProbabilityTheory.IsSemimartingale.ae_stochIntegral_continuousLinearMap_comp_of_norm_le`: the
  same identities for bounded integrands, by the associativity of the decomposition integral.
* `ProbabilityTheory.TendstoEmery.continuousLinearMap_comp`,
  `ProbabilityTheory.CauchyEmery.continuousLinearMap_comp`,
  `ProbabilityTheory.TendstoEmery.stoppedProcess`: continuous linear maps and stopping preserve the
  convergence in the Émery topology.
* `ProbabilityTheory.IsSemimartIntegrable.isSemimartIntegrable_semimartIntegral_iff_bilin`:
  **associativity**: for `V ∈ L(X)` and a predictable process `W`, `W ∈ L(∫ B (V, dX))` for `B₁` if
  and only if `B₃ (W, V) ∈ L(X)` for `B₄`, where `B₁ w (B v x) = B₄ (B₃ w v) x`, and then
  `∫ B₁ (W, d(∫ B (V, dX))) = ∫ B₄ (B₃ (W, V), dX)`.
* `ProbabilityTheory.IsSemimartIntegrable.isSemimartIntegrable_semimartIntegral_iff`,
  `ProbabilityTheory.IsSemimartIntegrable.isSemimartIntegrable_semimartIntegral`,
  `ProbabilityTheory.IsSemimartIntegrable.smul_of_isSemimartIntegrable`: the case of a real
  multiplier `K`: `K ∈ L(∫ B (V, dX))` if and only if `K V ∈ L(X)`, and then
  `∫ K d(∫ B (V, dX)) = ∫ B (K V, dX)`.
* `ProbabilityTheory.IsSemimartIntegrable.tendstoEmery_semimartIntegral_smul`: dominated
  convergence for scalar multipliers.

## Implementation notes

Each property is first known for bounded integrands, for which the integral is the integral with
respect to control processes, and passes to `L(X)` through the convergence in the Émery topology
of the integrals of the truncations `V 1_{‖V‖ ≤ n}`: the operations involved (stopping, sums,
continuous linear maps) are continuous in the Émery topology. For a general integrand `V`, the
dominated convergence theorem does not hold with a domination by `‖V‖` alone, since `L(X)` depends
on `B` and not only on `‖V‖`; it holds for scalar multiples `K n V` with `|K n|` bounded.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {ι Ω E F F' G G' : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [CompleteSpace F']
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup G'] [InnerProductSpace ℝ G'] [CompleteSpace G']
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  {B : E →L[ℝ] F →L[ℝ] G} {X X₁ X₂ : ι → Ω → F} {V : ι → Ω → E}

/-! ### Comparison with the Stieltjes integral and the integral against martingales -/

section Comparison

/-- **The integral against a process of finite variation is the Stieltjes integral**: for an
adapted process `A` with finite variation and a predictable process `V` integrable against `dA`
along every path, `V ∈ L(A)` and `∫ B (V, dA)` is the pathwise Stieltjes integral, up to
indistinguishability. -/
theorem HasFiniteVariation.isSemimartIntegrable {A : ι → Ω → F} (hA_ad : StronglyAdapted 𝓕 A)
    (hA : HasFiniteVariation A) (hV : IsStronglyPredictable 𝓕 V) (hVA : StieltjesIntegrable V A) :
    IsSemimartIntegrable B V A 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, (V ●[B; 𝓕, P] A) t ω = stieltjesIntegralProcess B V A t ω := by
  have h := (hA.isSemimartingale (P := P) hA_ad).isSemimartIntegrable_of_isDecompositionIntegrable
    (B := B) (hA.isDecompositionIntegrable hA_ad hV hVA)
  refine ⟨h.1, ?_⟩
  filter_upwards [h.2, hA.decompositionIntegral_ae_eq_stieltjesIntegralProcess (B := B) (P := P)
    hA_ad hV hVA] with ω h₁ h₂ t
  rw [h₁ t, h₂ t]

/-- **The integral against a locally square-integrable martingale**: for an adapted locally
square-integrable martingale `M` with càdlàg paths and a predictable process `V` with almost surely
`∫ ‖V‖² d(⟨M⟩ + Σ ‖ΔM‖²) < ∞` on every interval `(⊥, t]`, `V ∈ L(M)` and `∫ B (V, dM)` is the
integral with respect to the control process of `M`, up to indistinguishability. -/
theorem IsLocallySquareIntegrable.isSemimartIntegrable {M : ι → Ω → F}
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hV : IsStronglyPredictable 𝓕 V)
    (hVM : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation M P 𝓕 s ω + jumpSqSumReal M s ω)) ≠ ∞) :
    IsSemimartIntegrable B V M 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, (V ●[B; 𝓕, P] M) t ω = stochIntegral B V M 𝓕 P t ω := by
  have hMs : IsSemimartingale M 𝓕 P :=
    IsLocalMartingale.isSemimartingale (hM.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) hM_ad
      hM_cadlag
  have h := hMs.isSemimartIntegrable_of_isDecompositionIntegrable (B := B)
    (hM.isDecompositionIntegrable hM_ad hM_cadlag hV hVM)
  refine ⟨h.1, ?_⟩
  filter_upwards [h.2, hM.decompositionIntegral_ae_eq_stochIntegral (B := B) hM_ad hM_cadlag hV
    hVM] with ω h₁ h₂ t
  rw [h₁ t, h₂ t]

end Comparison

/-! ### Jumps -/

/-- **Jumps of the integral**: for `V ∈ L(X)`, almost surely, for all `t`,
`Δ (∫ B (V, dX))_t = B (V_t, ΔX_t)`. A subsequence of the integrals of the truncations of `V`
converges almost surely to the integral, uniformly on every interval `Iic t`, and so do their
jumps. -/
theorem IsSemimartIntegrable.ae_jump_semimartIntegral (hX : IsSemimartingale X 𝓕 P)
    (hV : IsSemimartIntegrable B V X 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, Δ ((V ●[B; 𝓕, P] X) · ω) t = B (V t ω) (Δ (X · ω) t) := by
  have hV_pred := hV.isStronglyPredictable
  have hJ := isSemimartingale_semimartIntegral (B := B) (V := V) (X := X) (𝓕 := 𝓕) (P := P)
  obtain ⟨Y, hY, hY_eq⟩ := hX.exists_isSemimartingale_stochIntegral_ite (B := B) hV_pred
  obtain ⟨φ, hφ, h_unif⟩ :=
    ((hV.tendstoEmery hY hY_eq).tendstoUcp hY hJ).exists_subseq_ae_tendstoUniformlyOn
  have h_jump (n : ℕ) : ∀ᵐ ω ∂P, ∀ t,
      Δ (Y n · ω) t = B (if ‖V t ω‖ ≤ n then V t ω else 0) (Δ (X · ω) t) := by
    filter_upwards [hY_eq n, hX.ae_jump_stochIntegral (B := B)
      (hX.isStochIntegrable_of_bddAbove (hV_pred.ite_norm_le n)
        fun ω t ↦ ⟨n, fun _ ⟨s, _, hs⟩ ↦ hs ▸ norm_ite_norm_le_le n.cast_nonneg⟩)]
      with ω h₁ h₂ t
    rw [show (Y n · ω) = (stochIntegral B (fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) X 𝓕 P · ω)
      from funext h₁, h₂ t]
  filter_upwards [h_unif, ae_all_iff.2 h_jump] with ω h_unif h_jump t
  refine tendsto_nhds_unique (tendsto_jump_of_tendstoUniformlyOn (h_unif t)
    (Eventually.of_forall fun k ↦ ((hY (φ k)).isCadlag ω).tendsto_nhdsLT t)
    ((hJ.isCadlag ω).tendsto_nhdsLT t)) ?_
  simp_rw [h_jump]
  obtain ⟨N, hN⟩ := exists_nat_ge ‖V t ω‖
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop N] with k hk
  rw [ite_eq_left (hN.trans (Nat.cast_le.2 hk))]

/-! ### Stopping -/

section Stopping

variable {τ : Ω → WithTop ι}

/-- **Stopping the integrand**: for `V ∈ L(X)` and a stopping time `τ`, `1_{[[⊥, τ]]} V ∈ L(X)`
and `(∫ B (V, dX))^τ = ∫ B (1_{[[⊥, τ]]} V, dX)`, up to indistinguishability. This is the
associativity `∫ B (K V, dX) = ∫ K d(∫ B (V, dX))` for `K = 1_{[[⊥, τ]]}`. -/
theorem IsSemimartIntegrable.ite_le (hX : IsSemimartingale X 𝓕 P)
    (hV : IsSemimartIntegrable B V X 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    IsSemimartIntegrable B (fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then V t ω else 0) X 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, MeasureTheory.stoppedProcess (V ●[B; 𝓕, P] X) τ t ω
        = ((fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then V t ω else 0) ●[B; 𝓕, P] X) t ω := by
  have hJ := isSemimartingale_semimartIntegral (B := B) (V := V) (X := X) (𝓕 := 𝓕) (P := P)
  have hK : IsStronglyPredictable 𝓕
      (fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then (1 : ℝ) else 0) :=
    (isStronglyPredictable_const 𝓕 (1 : ℝ)).ite_le hτ
  have hKV : (fun (t : ι) ω ↦ (if (t : WithTop ι) ≤ τ ω then (1 : ℝ) else 0) • V t ω)
      = fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then V t ω else 0 := by
    ext t ω
    split_ifs <;> simp
  obtain ⟨h_int, h_eq⟩ := hV.smul_left hX hK (C := 1) fun t ω ↦ by split_ifs <;> simp
  rw [hKV] at h_int h_eq
  refine ⟨h_int, ?_⟩
  -- `∫ 1_{[[⊥, τ]]} dJ = J^τ`
  have h_stop : ∀ᵐ ω ∂P, ∀ t, MeasureTheory.stoppedProcess
      (stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (fun _ _ ↦ (1 : ℝ)) (V ●[B; 𝓕, P] X) 𝓕 P)
        τ t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
          (fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then (1 : ℝ) else 0) (V ●[B; 𝓕, P] X) 𝓕 P t ω :=
    hJ.ae_stoppedProcess_stochIntegral (hJ.isStochIntegrable_of_bddAbove
      (isStronglyPredictable_const 𝓕 (1 : ℝ)) fun ω t ↦ ⟨1, by rintro _ ⟨s, _, rfl⟩; simp⟩) hτ
  filter_upwards [h_eq, hJ.ae_stochIntegral_lsmul_one, h_stop] with ω e₁ e₂ e₃ t
  rw [e₁ t, ← e₃ t]
  simp only [MeasureTheory.stoppedProcess, e₂, semimartIntegral_bot, Pi.zero_apply, sub_zero]

/-- **Stopping preserves the convergence in the Émery topology**: if `Y n → Z` in the Émery
topology, then `(Y n)^τ → Z^τ` for a stopping time `τ`. The integral of `K` against a stopped
semimartingale is the integral of `1_{[[⊥, τ]]} K`. -/
lemma TendstoEmery.stoppedProcess {Y : ℕ → ι → Ω → G} {Z : ι → Ω → G}
    (h : TendstoEmery 𝓕 P Y Z) (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hZ : IsSemimartingale Z 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    TendstoEmery 𝓕 P (fun n ↦ MeasureTheory.stoppedProcess (Y n) τ)
      (MeasureTheory.stoppedProcess Z τ) := by
  have h_bot (W : ι → Ω → G) : MeasureTheory.stoppedProcess W τ ⊥ = W ⊥ := by
    ext ω
    rw [MeasureTheory.stoppedProcess, min_eq_left (by simp), WithTop.untopA_coe]
  refine ⟨by simpa only [h_bot] using h.1, fun T ε hε ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.2 T ε hε)
    (fun _ ↦ zero_le) fun n ↦ iSup₂_le fun K hK ↦ iSup_le fun hK_le ↦ ?_
  have hD : IsSemimartingale (fun t ω ↦ Y n t ω - Z t ω) 𝓕 P := (hY n).sub hZ
  have hK_int := hD.isStochIntegrable_of_bddAbove (B := ContinuousLinearMap.lsmul ℝ ℝ) hK
    fun ω t ↦ ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ (Real.norm_eq_abs _).trans_le (hK_le s ω)⟩
  have h₁ := (hD.ae_stochIntegral_stoppedProcess hK_int hτ).2
  have h₂ := hD.ae_stoppedProcess_stochIntegral hK_int hτ
  refine le_trans ?_ (le_iSup₂_of_le (fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then K t ω else 0)
    (hK.ite_le hτ) (le_iSup_of_le (fun t ω ↦ ?_) le_rfl))
  · refine measure_mono_ae ?_
    filter_upwards [h₁, h₂] with ω e₁ e₂ hmem
    have hmem' : ε ≤ ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
        (MeasureTheory.stoppedProcess (fun t ω ↦ Y n t ω - Z t ω) τ) 𝓕 P t ω‖ₑ := hmem
    exact (by simpa only [e₁, e₂] using hmem' : ε ≤ _)
  · dsimp only
    split_ifs
    · exact hK_le t ω
    · simp

/-- **Stopping the integrator**: for `V ∈ L(X)` and a stopping time `τ`, `V ∈ L(X^τ)` and
`∫ B (V, dX^τ) = (∫ B (V, dX))^τ`, up to indistinguishability. -/
theorem IsSemimartIntegrable.stoppedProcess (hX : IsSemimartingale X 𝓕 P)
    (hV : IsSemimartIntegrable B V X 𝓕 P) (hτ : IsStoppingTime 𝓕 τ) :
    IsSemimartIntegrable B V (MeasureTheory.stoppedProcess X τ) 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, (V ●[B; 𝓕, P] MeasureTheory.stoppedProcess X τ) t ω
        = MeasureTheory.stoppedProcess (V ●[B; 𝓕, P] X) τ t ω := by
  have hV_pred := hV.isStronglyPredictable
  have hJ := isSemimartingale_semimartIntegral (B := B) (V := V) (X := X) (𝓕 := 𝓕) (P := P)
  obtain ⟨Y, hY, hY_eq⟩ := hX.exists_isSemimartingale_stochIntegral_ite (B := B) hV_pred
  have h := (hV.tendstoEmery hY hY_eq).stoppedProcess hY hJ hτ
  have hY' (n : ℕ) : IsSemimartingale (MeasureTheory.stoppedProcess (Y n) τ) 𝓕 P :=
    (hY n).stoppedProcess hτ
  have hY'_eq (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, MeasureTheory.stoppedProcess (Y n) τ t ω
      = stochIntegral B (fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0)
        (MeasureTheory.stoppedProcess X τ) 𝓕 P t ω := by
    filter_upwards [hY_eq n, (hX.ae_stochIntegral_stoppedProcess (B := B)
      (hX.isStochIntegrable_of_bddAbove (hV_pred.ite_norm_le n)
        fun ω t ↦ ⟨n, fun _ ⟨s, _, hs⟩ ↦ hs ▸ norm_ite_norm_le_le n.cast_nonneg⟩) hτ).2]
      with ω h₁ h₂ t
    rw [h₂ t]
    simp only [MeasureTheory.stoppedProcess, h₁]
  have hJ' := hJ.stoppedProcess hτ
  have hint := IsSemimartIntegrable.of_tendstoEmery hV_pred hY' hY'_eq hJ' h
  exact ⟨hint, by
    filter_upwards [hint.ae_eq_of_tendstoEmery hY' hY'_eq hJ' h] with ω hω t using (hω t).symm⟩

end Stopping

/-! ### Indistinguishable integrators -/

/-- **The integral depends only on the increments of the integrator**: if `X' - X'_⊥` and
`X - X_⊥` are indistinguishable, `L(X') = L(X)` and the integrals are indistinguishable. -/
theorem IsSemimartIntegrable.congr_right {X' : ι → Ω → F}
    (hX : IsSemimartingale X 𝓕 P) (hX' : IsSemimartingale X' 𝓕 P)
    (hV : IsSemimartIntegrable B V X 𝓕 P) (h : ∀ᵐ ω ∂P, ∀ t, X' t ω - X' ⊥ ω = X t ω - X ⊥ ω) :
    IsSemimartIntegrable B V X' 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, (V ●[B; 𝓕, P] X') t ω = (V ●[B; 𝓕, P] X) t ω := by
  obtain ⟨Y, hY, hY_eq⟩ := hX.exists_isSemimartingale_stochIntegral_ite (B := B)
    hV.isStronglyPredictable
  obtain ⟨A, hA⟩ := hX.exists_isControlProcess B
  have hY_eq' (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, Y n t ω
      = stochIntegral B (fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) X' 𝓕 P t ω := by
    have hbdd (ω : Ω) (t : ι) :
        BddAbove ((fun s ↦ ‖if ‖V s ω‖ ≤ n then V s ω else 0‖) '' Iic t) :=
      ⟨n, fun _ ⟨s, _, hs⟩ ↦ hs ▸ norm_ite_norm_le_le n.cast_nonneg⟩
    have hint : IsStochIntegrable B (fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) X 𝓕 P :=
      ⟨A, hA, IsControlIntegrable.of_bddAbove (hV.isStronglyPredictable.ite_norm_le n) hbdd⟩
    filter_upwards [hY_eq n, stochIntegral_congr hX.isRightContinuous hX.stronglyMeasurable
      hX'.isRightContinuous hX'.stronglyMeasurable hint h] with ω h₁ h₂ t
    rw [h₁ t, h₂ t]
  have hT := hV.tendstoEmery hY hY_eq
  have hint := IsSemimartIntegrable.of_tendstoEmery hV.isStronglyPredictable hY hY_eq'
    isSemimartingale_semimartIntegral hT
  exact ⟨hint, by
    filter_upwards [hint.ae_eq_of_tendstoEmery hY hY_eq' isSemimartingale_semimartIntegral hT]
      with ω hω t using (hω t).symm⟩

/-! ### Locality -/

section Locality

variable {X' : ι → Ω → F} {V' : ι → Ω → E} {τ : Ω → WithTop ι}

/-- **The value of the integrand at `⊥` plays no role**: a predictable process `V'` equal to
`V ∈ L(X)` after `⊥` is in `L(X)`, with the same integral. -/
theorem IsSemimartIntegrable.congr_of_bot_lt (hX : IsSemimartingale X 𝓕 P)
    (hV : IsSemimartIntegrable B V X 𝓕 P) (hV' : IsStronglyPredictable 𝓕 V')
    (hVV' : ∀ t, ⊥ < t → ∀ ω, V' t ω = V t ω) :
    IsSemimartIntegrable B V' X 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, (V' ●[B; 𝓕, P] X) t ω = (V ●[B; 𝓕, P] X) t ω := by
  obtain ⟨Y, hY, hY_eq⟩ := hX.exists_isSemimartingale_stochIntegral_ite (B := B)
    hV.isStronglyPredictable
  have hY_eq' (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, Y n t ω
      = stochIntegral B (fun t ω ↦ if ‖V' t ω‖ ≤ n then V' t ω else 0) X 𝓕 P t ω := by
    have hint := hX.isStochIntegrable_of_bddAbove (B := B)
      (hV.isStronglyPredictable.ite_norm_le n)
      fun ω t ↦ ⟨n, fun _ ⟨s, _, hs⟩ ↦ hs ▸ norm_ite_norm_le_le n.cast_nonneg⟩
    filter_upwards [hY_eq n, (stochIntegral_congr_of_bot_lt hX.isRightContinuous
      hX.stronglyMeasurable hint (hV'.ite_norm_le n) fun t ht ω ↦ by
        simp only [hVV' t ht ω]).2] with ω h₁ h₂ t
    rw [h₁ t, h₂ t]
  have hT := hV.tendstoEmery hY hY_eq
  have hint := IsSemimartIntegrable.of_tendstoEmery hV' hY hY_eq'
    isSemimartingale_semimartIntegral hT
  exact ⟨hint, by
    filter_upwards [hint.ae_eq_of_tendstoEmery hY hY_eq' isSemimartingale_semimartIntegral hT]
      with ω hω t using (hω t).symm⟩

/-- **Locality in the integrand**: the integrals of `V, V' ∈ L(X)` agree up to a stopping time `τ`
if `V` and `V'` agree on `[[⊥, τ]]`. -/
theorem IsSemimartIntegrable.ae_stoppedProcess_congr_left (hX : IsSemimartingale X 𝓕 P)
    (hV : IsSemimartIntegrable B V X 𝓕 P) (hV' : IsSemimartIntegrable B V' X 𝓕 P)
    (hτ : IsStoppingTime 𝓕 τ) (h : ∀ (t : ι) ω, (t : WithTop ι) ≤ τ ω → V t ω = V' t ω) :
    ∀ᵐ ω ∂P, ∀ t, MeasureTheory.stoppedProcess (V ●[B; 𝓕, P] X) τ t ω
      = MeasureTheory.stoppedProcess (V' ●[B; 𝓕, P] X) τ t ω := by
  have h_eq : (fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then V t ω else 0)
      = fun (t : ι) ω ↦ if (t : WithTop ι) ≤ τ ω then V' t ω else 0 := by
    ext t ω
    split_ifs with ht
    · exact h t ω ht
    · rfl
  filter_upwards [(hV.ite_le hX hτ).2, (hV'.ite_le hX hτ).2] with ω h₁ h₂ t
  rw [h₁ t, h₂ t, h_eq]

/-- **Locality in the integrator**: the integrals of `V ∈ L(X) ∩ L(X')` against `X` and `X'` agree
up to a stopping time `τ` if `X^τ` and `X'^τ` are indistinguishable. -/
theorem IsSemimartIntegrable.ae_stoppedProcess_congr_right (hX : IsSemimartingale X 𝓕 P)
    (hX' : IsSemimartingale X' 𝓕 P) (hV : IsSemimartIntegrable B V X 𝓕 P)
    (hV' : IsSemimartIntegrable B V X' 𝓕 P) (hτ : IsStoppingTime 𝓕 τ)
    (h : ∀ᵐ ω ∂P, ∀ t, MeasureTheory.stoppedProcess X τ t ω
      = MeasureTheory.stoppedProcess X' τ t ω) :
    ∀ᵐ ω ∂P, ∀ t, MeasureTheory.stoppedProcess (V ●[B; 𝓕, P] X) τ t ω
      = MeasureTheory.stoppedProcess (V ●[B; 𝓕, P] X') τ t ω := by
  obtain ⟨hVτ, h₁⟩ := hV.stoppedProcess hX hτ
  obtain ⟨-, h₂⟩ := hV'.stoppedProcess hX' hτ
  obtain ⟨-, h₃⟩ := hVτ.congr_right (hX.stoppedProcess hτ) (hX'.stoppedProcess hτ) (by
    filter_upwards [h] with ω hω t
    rw [hω t, hω ⊥])
  filter_upwards [h₁, h₂, h₃] with ω e₁ e₂ e₃ t
  rw [← e₁ t, ← e₂ t, e₃ t]

omit [CompleteSpace F] in
/-- **The convergence in the Émery topology is local**: if `(Y n)^{τ k} → Z^{τ k}` in the Émery
topology for every `k`, along a localizing sequence `τ`, then `Y n → Z`. Up to time `T`, the
integrals against `Y n - Z` and against its stopped processes agree on `{T < τ k}`, and
`P(τ k ≤ T) → 0`. -/
lemma TendstoEmery.of_stoppedProcess {Y : ℕ → ι → Ω → G} {Z : ι → Ω → G}
    (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P) (hZ : IsSemimartingale Z 𝓕 P)
    {σ : ℕ → Ω → WithTop ι} (hσ : IsLocalizingSequence 𝓕 σ P)
    (h : ∀ k, TendstoEmery 𝓕 P (fun n ↦ MeasureTheory.stoppedProcess (Y n) (σ k))
      (MeasureTheory.stoppedProcess Z (σ k))) :
    TendstoEmery 𝓕 P Y Z := by
  have h_bot (W : ι → Ω → G) (k : ℕ) : MeasureTheory.stoppedProcess W (σ k) ⊥ = W ⊥ := by
    ext ω
    rw [MeasureTheory.stoppedProcess, min_eq_left (by simp), WithTop.untopA_coe]
  refine ⟨by simpa only [h_bot] using (h 0).1, fun T ε hε ↦ ?_⟩
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  -- `P(σ k ≤ T) ≤ δ / 2`
  obtain ⟨k, hk⟩ := (ENNReal.tendsto_atTop_zero.1 (hσ.tendsto_measure_le T)) (δ / 2) hδ2
  filter_upwards [ENNReal.tendsto_nhds_zero.1 ((h k).2 T ε hε) (δ / 2) hδ2] with n hn
  refine (iSup₂_le fun K hK ↦ iSup_le fun hK_le ↦ ?_).trans
    ((add_le_add hn (hk k le_rfl)).trans (ENNReal.add_halves δ).le)
  have hD : IsSemimartingale (fun t ω ↦ Y n t ω - Z t ω) 𝓕 P := (hY n).sub hZ
  have hK_int := hD.isStochIntegrable_of_bddAbove (B := ContinuousLinearMap.lsmul ℝ ℝ) hK
    fun ω t ↦ ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ (Real.norm_eq_abs _).trans_le (hK_le s ω)⟩
  have h₁ := (hD.ae_stochIntegral_stoppedProcess hK_int (hσ.isStoppingTime k)).2
  -- up to time `T`, the two integrals agree on `{T < σ k}`
  refine (measure_mono_ae ?_).trans ((measure_union_le _ {ω | σ k ω ≤ T}).trans
    (add_le_add (le_iSup₂_of_le K hK (le_iSup_of_le hK_le le_rfl)) le_rfl))
  filter_upwards [h₁] with ω hω hmem
  by_cases hσω : σ k ω ≤ T
  · exact Or.inr hσω
  refine Or.inl (le_trans hmem (iSup₂_mono fun t ht ↦ le_of_eq ?_))
  have hω' := hω t
  rw [MeasureTheory.stoppedProcess, min_eq_left ((WithTop.coe_le_coe.2 ht).trans
    (not_le.1 hσω).le), WithTop.untopA_coe] at hω'
  rw [← hω']
  rfl

/-- **`L(X)` is local**: a predictable process `V` such that `1_{[[⊥, σ k]]} V ∈ L(X)` for a
localizing sequence `σ` is in `L(X)`. The integrals of the processes `1_{[[⊥, σ k]]} V` glue into a
semimartingale `Z`, and the integrals of the truncations of `V`, stopped at `σ k`, converge to
`Z^{σ k}` in the Émery topology (`TendstoEmery.of_stoppedProcess`). -/
theorem IsSemimartingale.isSemimartIntegrable_of_ite_le (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) {σ : ℕ → Ω → WithTop ι} (hσ : IsLocalizingSequence 𝓕 σ P)
    (h : ∀ k, IsSemimartIntegrable B
      (fun (t : ι) ω ↦ if (t : WithTop ι) ≤ σ k ω then V t ω else 0) X 𝓕 P) :
    IsSemimartIntegrable B V X 𝓕 P := by
  set W : ℕ → ι → Ω → E := fun k (t : ι) ω ↦ if (t : WithTop ι) ≤ σ k ω then V t ω else 0
    with hW_def
  set Xk : ℕ → ι → Ω → G := fun k ↦ W k ●[B; 𝓕, P] X with hXk_def
  have hXk (k : ℕ) : IsSemimartingale (Xk k) 𝓕 P := isSemimartingale_semimartIntegral
  -- `(Xk m)^{σ k} = Xk k` for `k ≤ m`
  have h_stop (k m : ℕ) (hkm : k ≤ m) :
      ∀ᵐ ω ∂P, ∀ t, MeasureTheory.stoppedProcess (Xk m) (σ k) t ω = Xk k t ω := by
    obtain ⟨hint, hs⟩ := (h m).ite_le hX (hσ.isStoppingTime k)
    obtain ⟨-, hc⟩ := hint.congr hX (h k).isStronglyPredictable (by
      filter_upwards [hσ.mono] with ω hω t
      by_cases h₁ : (t : WithTop ι) ≤ σ k ω
      · simp [h₁, h₁.trans (hω hkm)]
      · simp [h₁])
    filter_upwards [hs, hc] with ω h₁ h₂ t
    rw [h₁ t, ← h₂ t]
  -- compatibility of the integrals `Xk k`
  have h_cons (k m : ℕ) (hkm : k ≤ m) :
      ∀ᵐ ω ∂P, ∀ t, MeasureTheory.stopIndicator (σ k) (Xk m) t ω = Xk k t ω := by
    filter_upwards [h_stop k m hkm, h_stop k k le_rfl] with ω h₁ h₂ t
    rw [stopIndicator_apply]
    split_ifs with hσω
    · exact h₁ t
    · rw [← h₂ t, MeasureTheory.stoppedProcess, not_lt.1 hσω |>.antisymm bot_le, min_eq_right
        (by simp), ← WithTop.coe_bot, WithTop.untopA_coe]
      simp only [hXk_def, semimartIntegral_bot, Pi.zero_apply]
  -- the glued process `Z`
  obtain ⟨Z, hZ_ad, hZ_cadlag, hZ⟩ := exists_stopIndicator_eq_of_compatible hσ.tendsto_top
    (fun k ↦ (hXk k).stronglyAdapted) (fun k ↦ (hXk k).isCadlag) h_cons
  have hZs : IsSemimartingale Z 𝓕 P := by
    refine isSemimartingale_of_locally hZ_ad hZ_cadlag ⟨σ, hσ, fun k ↦ ?_⟩
    simp only [stoppedProcess_indicator_eq_stopIndicator]
    exact (hXk k).of_indistinguishable (stronglyAdapted_stopIndicator hZ_ad
      (fun ω ↦ (hZ_cadlag ω).isRightContinuous) (hσ.isStoppingTime k))
      (isCadlag_stopIndicator hZ_cadlag (hσ.isStoppingTime k)) (hZ k)
  have hZ_bot : ∀ᵐ ω ∂P, Z ⊥ ω = 0 := by
    filter_upwards [hσ.tendsto_top, ae_all_iff.2 hZ] with ω hω hZω
    obtain ⟨k, hk⟩ := (hω.eventually (lt_mem_nhds (WithTop.coe_lt_top (⊥ : ι)))).exists
    have := hZω k ⊥
    rw [stopIndicator_apply_of_lt hk] at this
    simpa only [hXk_def, semimartIntegral_bot, Pi.zero_apply] using this
  have hZ_stop (k : ℕ) : ∀ᵐ ω ∂P, ∀ t, Xk k t ω = MeasureTheory.stoppedProcess Z (σ k) t ω := by
    filter_upwards [hZ k, hZ_bot] with ω h₁ h₂ t
    rw [← h₁ t, stopIndicator_apply]
    split_ifs with hσω
    · rfl
    · rw [MeasureTheory.stoppedProcess, not_lt.1 hσω |>.antisymm bot_le, min_eq_right (by simp),
        ← WithTop.coe_bot, WithTop.untopA_coe, h₂]
  -- the integrals of the truncations, stopped at `σ k`, converge to `Z^{σ k}`
  obtain ⟨Y, hY, hY_eq⟩ := hX.exists_isSemimartingale_stochIntegral_ite (B := B) hV
  refine IsSemimartIntegrable.of_tendstoEmery hV hY hY_eq hZs
    (TendstoEmery.of_stoppedProcess hY hZs hσ fun k ↦ ?_)
  have hYk (n : ℕ) := (hY n).stoppedProcess (hσ.isStoppingTime k)
  have hYk_eq (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, MeasureTheory.stoppedProcess (Y n) (σ k) t ω
      = stochIntegral B (fun t ω ↦ if ‖W k t ω‖ ≤ n then W k t ω else 0) X 𝓕 P t ω := by
    have htr : (fun t ω ↦ if ‖W k t ω‖ ≤ n then W k t ω else 0)
        = fun (t : ι) ω ↦ if (t : WithTop ι) ≤ σ k ω
          then (if ‖V t ω‖ ≤ n then V t ω else 0) else 0 := by
      ext t ω
      simp only [hW_def]
      split_ifs <;> simp_all
    have hint := hX.isStochIntegrable_of_bddAbove (B := B) (hV.ite_norm_le n)
      fun ω t ↦ ⟨n, fun _ ⟨s, _, hs⟩ ↦ hs ▸ norm_ite_norm_le_le n.cast_nonneg⟩
    filter_upwards [hY_eq n, hX.ae_stoppedProcess_stochIntegral hint (hσ.isStoppingTime k)]
      with ω h₁ h₂ t
    rw [htr, ← h₂ t]
    simp only [MeasureTheory.stoppedProcess, h₁]
  exact ((h k).tendstoEmery hYk hYk_eq).congr_ae hYk (hZs.stoppedProcess (hσ.isStoppingTime k))
    (fun n ↦ ae_of_all _ fun ω t ↦ rfl) (hZ_stop k)

end Locality

/-! ### Linearity in the integrator -/

/-- **Linearity in the integrator**: a process `V ∈ L(X₁) ∩ L(X₂)` is in `L(X₁ + X₂)`, and
`∫ B (V, d(X₁ + X₂)) = ∫ B (V, dX₁) + ∫ B (V, dX₂)`, up to indistinguishability. -/
theorem IsSemimartIntegrable.add_right (hX₁ : IsSemimartingale X₁ 𝓕 P)
    (hX₂ : IsSemimartingale X₂ 𝓕 P) (hV₁ : IsSemimartIntegrable B V X₁ 𝓕 P)
    (hV₂ : IsSemimartIntegrable B V X₂ 𝓕 P) :
    IsSemimartIntegrable B V (X₁ + X₂) 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, (V ●[B; 𝓕, P] (X₁ + X₂)) t ω
        = (V ●[B; 𝓕, P] X₁) t ω + (V ●[B; 𝓕, P] X₂) t ω := by
  have hV_pred := hV₁.isStronglyPredictable
  have hJ₁ := isSemimartingale_semimartIntegral (B := B) (V := V) (X := X₁) (𝓕 := 𝓕) (P := P)
  have hJ₂ := isSemimartingale_semimartIntegral (B := B) (V := V) (X := X₂) (𝓕 := 𝓕) (P := P)
  obtain ⟨Y₁, hY₁, hY₁_eq⟩ := hX₁.exists_isSemimartingale_stochIntegral_ite (B := B) hV_pred
  obtain ⟨Y₂, hY₂, hY₂_eq⟩ := hX₂.exists_isSemimartingale_stochIntegral_ite (B := B) hV_pred
  have h := (hV₁.tendstoEmery hY₁ hY₁_eq).add (hV₂.tendstoEmery hY₂ hY₂_eq) hY₁ hY₂ hJ₁ hJ₂
  have hY (n : ℕ) : IsSemimartingale (Y₁ n + Y₂ n) 𝓕 P := (hY₁ n).add (hY₂ n)
  have hY_eq (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, (Y₁ n + Y₂ n) t ω
      = stochIntegral B (fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) (X₁ + X₂) 𝓕 P t ω := by
    filter_upwards [hY₁_eq n, hY₂_eq n, hX₁.stochIntegral_add_right (B := B) hX₂
      (hV_pred.ite_norm_le n) fun ω t ↦ ⟨n, fun _ ⟨s, _, hs⟩ ↦ hs ▸ norm_ite_norm_le_le
        n.cast_nonneg⟩] with ω h₁ h₂ h₃ t
    simp only [Pi.add_apply]
    rw [h₁ t, h₂ t, h₃ t]
  have hint := IsSemimartIntegrable.of_tendstoEmery hV_pred hY hY_eq (hJ₁.add hJ₂) h
  exact ⟨hint, by
    filter_upwards [hint.ae_eq_of_tendstoEmery hY hY_eq (hJ₁.add hJ₂) h] with ω hω t
    using (hω t).symm⟩

/-! ### Continuous linear maps of the values and of the integrator, for bounded integrands -/

section ContinuousLinearMapBounded

/-- **The integral commutes with continuous linear maps of the values**, for a bounded predictable
integrand `W`: `∫ (M ∘ B) (W, dX) = M (∫ B (W, dX))`, up to indistinguishability.

For `Y = ∫ B (W, dX)`, `B_M (r, y) = r M y` and `U = 1_{(⊥, ∞)}`, `M ∘ Y = ∫ B_M (U, dY)`, which
is `∫ (M ∘ B) (U W, dX)` by the associativity of the integral. -/
theorem IsSemimartingale.ae_stochIntegral_compL_comp_of_norm_le (hX : IsSemimartingale X 𝓕 P)
    (M : G →L[ℝ] G') {W : ι → Ω → E} (hW : IsStronglyPredictable 𝓕 W) {C : ℝ}
    (hW_le : ∀ t ω, ‖W t ω‖ ≤ C) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral ((ContinuousLinearMap.compL ℝ F G G' M).comp B) W X 𝓕 P t ω
      = M (stochIntegral B W X 𝓕 P t ω) := by
  set B_M : ℝ →L[ℝ] G →L[ℝ] G' := ContinuousLinearMap.toSpanSingleton ℝ M
  have hB_M (r : ℝ) (y : G) : B_M r y = r • M y := rfl
  set U : ι → Ω → ℝ := fun s _ ↦ if (s : WithTop ι) ≤ ⊥ then 0 else 1 with hU_def
  have hU : IsStronglyPredictable 𝓕 U :=
    StronglyMeasurable.ite (isStoppingTime_const' 𝓕 ⊥).measurableSet_predictable_setOf_le
      stronglyMeasurable_const stronglyMeasurable_const
  have hU_le (t : ι) (ω : Ω) : ‖U t ω‖ ≤ 1 := by
    simp only [hU_def]
    split_ifs <;> simp
  have hU_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖U s ω‖) '' Iic t) :=
    ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hU_le s ω⟩
  have hW_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖W s ω‖) '' Iic t) :=
    ⟨C, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hW_le s ω⟩
  have hWX : IsDecompositionIntegrable W X 𝓕 P :=
    hX.isDecompositionIntegrable_of_bddAbove hW hW_bdd
  obtain ⟨Y, hY, hY_eq⟩ := hX.exists_isSemimartingale_decompositionIntegral (B := B) hWX
  -- `∫ B_M (U, dY) = ∫ (M ∘ B) (U W, dX)`
  have h₁ := hX.ae_decompositionIntegral_decompositionIntegral_of_norm_le (B := B) (B₁ := B_M)
    (B₃ := ContinuousLinearMap.lsmul ℝ ℝ) (B₄ := (ContinuousLinearMap.compL ℝ F G G' M).comp B)
    (fun x y z ↦ by simp [hB_M]) hWX hY hY_eq hU hU_le
  -- `∫ B_M (U, dY) = M ∘ Y`
  have h₂ : ∀ᵐ ω ∂P, ∀ t, (U ●ᵈ[B_M; 𝓕, P] Y) t ω = M (Y t ω) := by
    filter_upwards [hY.ae_stochIntegral_const (B := B_M) (1 : ℝ),
      hY.decompositionIntegral_eq_stochIntegral_of_bddAbove (B := B_M) hU hU_bdd, hY_eq]
      with ω e₁ e₂ e₃ t
    rw [e₂ t, e₁ t, e₃ ⊥, decompositionIntegral_bot, hB_M, one_smul, Pi.zero_apply, sub_zero]
  -- `U W = W` on `(⊥, ∞)`
  set UW : ι → Ω → E := fun t ω ↦ ContinuousLinearMap.lsmul ℝ ℝ (U t ω) (W t ω) with hUW_def
  have hUW : IsStronglyPredictable 𝓕 UW :=
    (ContinuousLinearMap.lsmul ℝ ℝ).continuous₂.comp_stronglyMeasurable (hU.prodMk hW)
  have hUW_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖UW s ω‖) '' Iic t) :=
    ⟨C, fun _ ⟨s, _, hs⟩ ↦ hs ▸ by
      simp only [hUW_def, ContinuousLinearMap.lsmul_apply, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hU_le s ω)).trans (hW_le s ω)⟩
  have h₃ := stochIntegral_congr_of_bot_lt hX.isRightContinuous hX.stronglyMeasurable
    (hX.isStochIntegrable_of_bddAbove (B := (ContinuousLinearMap.compL ℝ F G G' M).comp B) hUW
      hUW_bdd) hW fun t ht ω ↦ by
      simp [hUW_def, hU_def, ht.ne']
  filter_upwards [h₁, h₂, h₃.2, hY_eq,
    hX.decompositionIntegral_eq_stochIntegral_of_bddAbove (B := B) hW hW_bdd,
    hX.decompositionIntegral_eq_stochIntegral_of_bddAbove
      (B := (ContinuousLinearMap.compL ℝ F G G' M).comp B) hUW hUW_bdd]
    with ω e₁ e₂ e₃ e₄ e₅ e₆ t
  rw [e₃ t, ← e₆ t, ← e₁ t, e₂ t, e₄ t, e₅ t]

/-- **The integral against the image of the integrator by a continuous linear map**, for a
bounded predictable integrand `W`: `∫ B (W, d(L ∘ X)) = ∫ B_L (W, dX)` with
`B_L (w, x) = B (w, L x)`, up to indistinguishability.

For `B_L' (r, x) = r L x` and `U = 1_{(⊥, ∞)}`, `L ∘ X - L X_⊥ = ∫ B_L' (U, dX)`, and the
associativity of the integral gives `∫ B (W, d(L ∘ X)) = ∫ B_L (U W, dX)`. -/
theorem IsSemimartingale.ae_stochIntegral_continuousLinearMap_comp_right_of_norm_le
    (hX : IsSemimartingale X 𝓕 P) (L : F →L[ℝ] F') {B : E →L[ℝ] F' →L[ℝ] G} {W : ι → Ω → E}
    (hW : IsStronglyPredictable 𝓕 W) {C : ℝ} (hW_le : ∀ t ω, ‖W t ω‖ ≤ C) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B W (fun t ω ↦ L (X t ω)) 𝓕 P t ω
      = stochIntegral (B.flip.comp L).flip W X 𝓕 P t ω := by
  set B_L : ℝ →L[ℝ] F →L[ℝ] F' := ContinuousLinearMap.toSpanSingleton ℝ L
  have hB_L (r : ℝ) (x : F) : B_L r x = r • L x := rfl
  set U : ι → Ω → ℝ := fun s _ ↦ if (s : WithTop ι) ≤ ⊥ then 0 else 1 with hU_def
  have hU : IsStronglyPredictable 𝓕 U :=
    StronglyMeasurable.ite (isStoppingTime_const' 𝓕 ⊥).measurableSet_predictable_setOf_le
      stronglyMeasurable_const stronglyMeasurable_const
  have hU_le (t : ι) (ω : Ω) : ‖U t ω‖ ≤ 1 := by
    simp only [hU_def]
    split_ifs <;> simp
  have hU_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖U s ω‖) '' Iic t) :=
    ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hU_le s ω⟩
  have hW_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖W s ω‖) '' Iic t) :=
    ⟨C, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hW_le s ω⟩
  -- `Y₁ = L ∘ X - L X_⊥ = ∫ B_L' (U, dX)`
  set c : Ω → F' := fun ω ↦ L (X ⊥ ω)
  set Y₁ : ι → Ω → F' := fun t ω ↦ L (X t ω) - c ω with hY₁_def
  have hc : StronglyMeasurable[𝓕 ⊥] c :=
    L.continuous.comp_stronglyMeasurable (hX.stronglyAdapted ⊥)
  have hc_semi : IsSemimartingale (fun (_ : ι) ↦ c) 𝓕 P :=
    (hasFiniteVariation_const_fun c).isSemimartingale fun t ↦ hc.mono (𝓕.mono bot_le)
  have hY₁ : IsSemimartingale Y₁ 𝓕 P := (hX.continuousLinearMap_comp L).sub hc_semi
  have hY₁_eq : ∀ᵐ ω ∂P, ∀ t, Y₁ t ω = (U ●ᵈ[B_L; 𝓕, P] X) t ω := by
    filter_upwards [hX.ae_stochIntegral_const (B := B_L) (1 : ℝ),
      hX.decompositionIntegral_eq_stochIntegral_of_bddAbove (B := B_L) hU hU_bdd] with ω e₁ e₂ t
    rw [e₂ t, e₁ t, hB_L, one_smul, map_sub]
  have h_eq : (fun t ω ↦ L (X t ω)) = Y₁ + fun _ ↦ c := by
    ext t ω
    simp [hY₁_def]
  -- `∫ B (W, d(L ∘ X)) = ∫ B (W, dY₁) = ∫ B_L (W U, dX)`
  have h₀ := hY₁.ae_decompositionIntegral_add_const (B := B)
    (hY₁.isDecompositionIntegrable_of_bddAbove hW hW_bdd) hc
  have h₁ := hX.ae_decompositionIntegral_decompositionIntegral_of_norm_le (B := B_L) (B₁ := B)
    (B₃ := (ContinuousLinearMap.lsmul ℝ ℝ).flip) (B₄ := (B.flip.comp L).flip)
    (fun x y z ↦ by simp [hB_L]) (hX.isDecompositionIntegrable_of_bddAbove hU hU_bdd) hY₁ hY₁_eq
    hW hW_le
  -- `W U = W` on `(⊥, ∞)`
  set WU : ι → Ω → E := fun t ω ↦ (ContinuousLinearMap.lsmul ℝ ℝ).flip (W t ω) (U t ω)
    with hWU_def
  have hWU : IsStronglyPredictable 𝓕 WU :=
    (ContinuousLinearMap.lsmul ℝ ℝ).flip.continuous₂.comp_stronglyMeasurable (hW.prodMk hU)
  have hWU_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖WU s ω‖) '' Iic t) :=
    ⟨C, fun _ ⟨s, _, hs⟩ ↦ hs ▸ by
      simp only [hWU_def, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply,
        norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hU_le s ω)).trans (hW_le s ω)⟩
  have h₃ := stochIntegral_congr_of_bot_lt hX.isRightContinuous hX.stronglyMeasurable
    (hX.isStochIntegrable_of_bddAbove (B := (B.flip.comp L).flip) hWU hWU_bdd) hW
    fun t ht ω ↦ by
      simp [hWU_def, hU_def, ht.ne']
  rw [h_eq]
  filter_upwards [h₀, h₁, h₃.2, (hY₁.add hc_semi).decompositionIntegral_eq_stochIntegral_of_bddAbove
      (B := B) hW hW_bdd,
    hX.decompositionIntegral_eq_stochIntegral_of_bddAbove (B := (B.flip.comp L).flip) hWU hWU_bdd]
    with ω e₀ e₁ e₃ e₄ e₅ t
  rw [← e₄ t, e₀ t, e₁ t, e₅ t, e₃ t]

end ContinuousLinearMapBounded

/-! ### Continuous linear maps of the integrator, for bounded real integrands -/

section ContinuousLinearMapReal

/-- **The integral commutes with continuous linear maps of the integrator**, for a bounded
predictable real process `K` and the integral with respect to control processes:
`∫ K d(L ∘ Z) = L (∫ K dZ)`, up to indistinguishability. Both sides are the integral of `K`
against `Z` for the bilinear map `(r, z) ↦ r L z`. -/
theorem IsSemimartingale.ae_stochIntegral_continuousLinearMap_comp_of_norm_le
    {Z : ι → Ω → F} (hZ : IsSemimartingale Z 𝓕 P) (L : F →L[ℝ] F') {K : ι → Ω → ℝ}
    (hK : IsStronglyPredictable 𝓕 K) {C : ℝ} (hK_le : ∀ t ω, ‖K t ω‖ ≤ C) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (fun t ω ↦ L (Z t ω)) 𝓕 P t ω
      = L (stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K Z 𝓕 P t ω) := by
  have hB : ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F' →L[ℝ] F').flip.comp L).flip
      = (ContinuousLinearMap.compL ℝ F F F' L).comp (ContinuousLinearMap.lsmul ℝ ℝ) := by
    ext r
    simp
  filter_upwards [hZ.ae_stochIntegral_continuousLinearMap_comp_right_of_norm_le L
      (B := ContinuousLinearMap.lsmul ℝ ℝ) hK hK_le,
    hZ.ae_stochIntegral_compL_comp_of_norm_le (B := ContinuousLinearMap.lsmul ℝ ℝ) L hK hK_le]
    with ω h₁ h₂ t
  rw [h₁ t, hB, h₂ t]

/-- **The integral commutes with continuous linear maps of the integrator**, for a bounded
predictable real process `K` and the decomposition integral: `∫ K d(L ∘ Z) = L (∫ K dZ)`, up to
indistinguishability. -/
theorem IsSemimartingale.ae_decompositionIntegral_continuousLinearMap_comp_of_norm_le
    {Z : ι → Ω → F} (hZ : IsSemimartingale Z 𝓕 P) (L : F →L[ℝ] F') {K : ι → Ω → ℝ}
    (hK : IsStronglyPredictable 𝓕 K) {C : ℝ} (hK_le : ∀ t ω, ‖K t ω‖ ≤ C) :
    ∀ᵐ ω ∂P, ∀ t, (K ●ᵈ[𝓕, P] (fun t ω ↦ L (Z t ω))) t ω = L ((K ●ᵈ[𝓕, P] Z) t ω) := by
  have hK_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖K s ω‖) '' Iic t) :=
    ⟨C, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hK_le s ω⟩
  filter_upwards [hZ.ae_stochIntegral_continuousLinearMap_comp_of_norm_le L hK hK_le,
    hZ.decompositionIntegral_eq_stochIntegral_of_bddAbove (B := ContinuousLinearMap.lsmul ℝ ℝ) hK
      hK_bdd,
    (hZ.continuousLinearMap_comp L).decompositionIntegral_eq_stochIntegral_of_bddAbove
      (B := ContinuousLinearMap.lsmul ℝ ℝ) hK hK_bdd] with ω h₁ h₂ h₃ t
  rw [h₃ t, h₁ t, h₂ t]

/-- **The image of a Cauchy sequence in the Émery topology by a continuous linear map** is a
Cauchy sequence in the Émery topology, for semimartingales: the integrals against the image are
the images of the integrals
(`IsSemimartingale.ae_stochIntegral_continuousLinearMap_comp_of_norm_le`). -/
lemma CauchyEmery.continuousLinearMap_comp {Y : ℕ → ι → Ω → F} (h : CauchyEmery 𝓕 P Y)
    (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P) (L : F →L[ℝ] F') :
    CauchyEmery 𝓕 P (fun n t ω ↦ L (Y n t ω)) := by
  have hc : ‖L‖ₑ + 1 ≠ ∞ := by finiteness
  refine ⟨fun ε hε ↦ ?_, fun T ε hε ↦ ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h.1 _ (ENNReal.div_pos hε.ne' hc)) (fun _ ↦ zero_le) fun p ↦ measure_mono fun ω hω ↦ ?_
    refine ENNReal.div_le_of_le_mul' ((show ε ≤ _ from hω).trans ?_)
    rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, ← map_sub]
    exact (L.le_opENorm _).trans (mul_le_mul_left le_self_add _)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h.2 T _ (ENNReal.div_pos hε.ne' hc)) (fun _ ↦ zero_le) fun p ↦ ?_
    refine iSup_mono fun K ↦ iSup_mono fun hK ↦ iSup_mono fun hK1 ↦ ?_
    have hK_le (t : ι) (ω : Ω) : ‖K t ω‖ ≤ 1 := (Real.norm_eq_abs _).trans_le (hK1 t ω)
    refine measure_le_iSup_enorm_le_of_ae_eq_comp L ?_ T ε
    have h_eq : (fun t ω ↦ L (Y p.1 t ω) - L (Y p.2 t ω))
        = fun t ω ↦ L (Y p.1 t ω - Y p.2 t ω) := by
      ext t ω
      exact (map_sub L _ _).symm
    rw [h_eq]
    exact ((hY p.1).sub (hY p.2)).ae_stochIntegral_continuousLinearMap_comp_of_norm_le
      (Z := fun t ω ↦ Y p.1 t ω - Y p.2 t ω) L hK hK_le

end ContinuousLinearMapReal

/-! ### Continuous linear maps of the values and of the integrator -/

section ContinuousLinearMap

/-- **The image of a convergent sequence in the Émery topology by a continuous linear map**
converges in the Émery topology, for semimartingales: the integrals against the images are the
images of the integrals
(`IsSemimartingale.ae_stochIntegral_continuousLinearMap_comp_of_norm_le`). -/
lemma TendstoEmery.continuousLinearMap_comp {Y : ℕ → ι → Ω → G} {Z : ι → Ω → G}
    (h : TendstoEmery 𝓕 P Y Z) (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hZ : IsSemimartingale Z 𝓕 P) (M : G →L[ℝ] G') :
    TendstoEmery 𝓕 P (fun n t ω ↦ M (Y n t ω)) (fun t ω ↦ M (Z t ω)) := by
  have hc : ‖M‖ₑ + 1 ≠ ∞ := by finiteness
  refine ⟨fun ε hε ↦ ?_, fun T ε hε ↦ ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h.1 _ (ENNReal.div_pos hε.ne' hc)) (fun _ ↦ zero_le) fun n ↦ measure_mono fun ω hω ↦ ?_
    refine ENNReal.div_le_of_le_mul' ((show ε ≤ _ from hω).trans ?_)
    rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, ← map_sub]
    exact (M.le_opENorm _).trans (mul_le_mul_left le_self_add _)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h.2 T _ (ENNReal.div_pos hε.ne' hc)) (fun _ ↦ zero_le) fun n ↦ ?_
    refine iSup_mono fun K ↦ iSup_mono fun hK ↦ iSup_mono fun hK1 ↦ ?_
    have hK_le (t : ι) (ω : Ω) : ‖K t ω‖ ≤ 1 := (Real.norm_eq_abs _).trans_le (hK1 t ω)
    refine measure_le_iSup_enorm_le_of_ae_eq_comp M ?_ T ε
    have h_eq : (fun t ω ↦ M (Y n t ω) - M (Z t ω)) = fun t ω ↦ M (Y n t ω - Z t ω) := by
      ext t ω
      exact (map_sub M _ _).symm
    rw [h_eq]
    exact ((hY n).sub hZ).ae_stochIntegral_continuousLinearMap_comp_of_norm_le
      (Z := fun t ω ↦ Y n t ω - Z t ω) M hK hK_le

/-- **The integral commutes with continuous linear maps of the values**: for `V ∈ L(X)` and a
continuous linear map `M`, `V` is integrable with respect to `X` for `M ∘ B` and
`∫ (M ∘ B) (V, dX) = M (∫ B (V, dX))`, up to indistinguishability. -/
theorem IsSemimartIntegrable.compL_comp (hX : IsSemimartingale X 𝓕 P)
    (hV : IsSemimartIntegrable B V X 𝓕 P) (M : G →L[ℝ] G') :
    IsSemimartIntegrable ((ContinuousLinearMap.compL ℝ F G G' M).comp B) V X 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, (V ●[(ContinuousLinearMap.compL ℝ F G G' M).comp B; 𝓕, P] X) t ω
        = M ((V ●[B; 𝓕, P] X) t ω) := by
  have hV_pred := hV.isStronglyPredictable
  have hJ := isSemimartingale_semimartIntegral (B := B) (V := V) (X := X) (𝓕 := 𝓕) (P := P)
  obtain ⟨Y, hY, hY_eq⟩ := hX.exists_isSemimartingale_stochIntegral_ite (B := B) hV_pred
  have h := (hV.tendstoEmery hY hY_eq).continuousLinearMap_comp hY hJ M
  have hMY (n : ℕ) : IsSemimartingale (fun t ω ↦ M (Y n t ω)) 𝓕 P :=
    (hY n).continuousLinearMap_comp M
  have hMY_eq (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, M (Y n t ω)
      = stochIntegral ((ContinuousLinearMap.compL ℝ F G G' M).comp B)
        (fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) X 𝓕 P t ω := by
    filter_upwards [hY_eq n, hX.ae_stochIntegral_compL_comp_of_norm_le M (hV_pred.ite_norm_le n)
      (C := n) fun _ _ ↦ norm_ite_norm_le_le n.cast_nonneg] with ω h₁ h₂ t
    rw [h₁ t, h₂ t]
  have hMJ := hJ.continuousLinearMap_comp M
  have hint := IsSemimartIntegrable.of_tendstoEmery hV_pred hMY hMY_eq hMJ h
  exact ⟨hint, by
    filter_upwards [hint.ae_eq_of_tendstoEmery hMY hMY_eq hMJ h] with ω hω t using (hω t).symm⟩

/-- The integrals of the truncations of `V` against `L ∘ X` for `B` are the integrals against `X`
for `B_L (v, x) = B (v, L x)`. -/
lemma IsSemimartingale.ae_stochIntegral_ite_continuousLinearMap_comp
    (hX : IsSemimartingale X 𝓕 P) (L : F →L[ℝ] F') {B : E →L[ℝ] F' →L[ℝ] G}
    (hV : IsStronglyPredictable 𝓕 V) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B (fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0)
      (fun t ω ↦ L (X t ω)) 𝓕 P t ω
      = stochIntegral (B.flip.comp L).flip (fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) X 𝓕 P
        t ω :=
  hX.ae_stochIntegral_continuousLinearMap_comp_right_of_norm_le L (hV.ite_norm_le n)
    fun _ _ ↦ norm_ite_norm_le_le n.cast_nonneg

/-- **Integrability against the image of the integrator by a continuous linear map**: for a
continuous linear map `L`, `V` is integrable with respect to `L ∘ X` for `B` if and only if it is
integrable with respect to `X` for `B_L (v, x) = B (v, L x)`. -/
theorem IsSemimartingale.isSemimartIntegrable_continuousLinearMap_comp_iff
    (hX : IsSemimartingale X 𝓕 P) (L : F →L[ℝ] F') {B : E →L[ℝ] F' →L[ℝ] G} :
    IsSemimartIntegrable B V (fun t ω ↦ L (X t ω)) 𝓕 P ↔
      IsSemimartIntegrable (B.flip.comp L).flip V X 𝓕 P := by
  constructor
  · rintro ⟨hV, Z, hZ, Y, hY, hY_eq, h⟩
    refine ⟨hV, Z, hZ, Y, hY, fun n ↦ ?_, h⟩
    filter_upwards [hY_eq n, hX.ae_stochIntegral_ite_continuousLinearMap_comp L (B := B) hV n]
      with ω h₁ h₂ t
    rw [h₁ t, h₂ t]
  · rintro ⟨hV, Z, hZ, Y, hY, hY_eq, h⟩
    refine ⟨hV, Z, hZ, Y, hY, fun n ↦ ?_, h⟩
    filter_upwards [hY_eq n, hX.ae_stochIntegral_ite_continuousLinearMap_comp L (B := B) hV n]
      with ω h₁ h₂ t
    rw [h₁ t, h₂ t]

/-- **The integral against the image of the integrator by a continuous linear map**:
`∫ B (V, d(L ∘ X)) = ∫ B_L (V, dX)` with `B_L (v, x) = B (v, L x)`, up to indistinguishability. Both
sides vanish when `V` is not integrable. -/
theorem IsSemimartingale.ae_semimartIntegral_continuousLinearMap_comp
    (hX : IsSemimartingale X 𝓕 P) (L : F →L[ℝ] F') {B : E →L[ℝ] F' →L[ℝ] G} :
    ∀ᵐ ω ∂P, ∀ t, (V ●[B; 𝓕, P] (fun t ω ↦ L (X t ω))) t ω
      = (V ●[(B.flip.comp L).flip; 𝓕, P] X) t ω := by
  by_cases hV : IsSemimartIntegrable (B.flip.comp L).flip V X 𝓕 P
  · have hV' := (hX.isSemimartIntegrable_continuousLinearMap_comp_iff L).2 hV
    obtain ⟨Y, hY, hY_eq⟩ := hX.exists_isSemimartingale_stochIntegral_ite
      (B := (B.flip.comp L).flip) hV.isStronglyPredictable
    have hY_eq' (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, Y n t ω = stochIntegral B
        (fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) (fun t ω ↦ L (X t ω)) 𝓕 P t ω := by
      filter_upwards [hY_eq n, hX.ae_stochIntegral_ite_continuousLinearMap_comp L (B := B)
        hV.isStronglyPredictable n] with ω h₁ h₂ t
      rw [h₁ t, h₂ t]
    filter_upwards [hV'.ae_eq_of_tendstoEmery hY hY_eq' isSemimartingale_semimartIntegral
      (hV.tendstoEmery hY hY_eq)] with ω hω t using (hω t).symm
  · have hV' : ¬ IsSemimartIntegrable B V (fun t ω ↦ L (X t ω)) 𝓕 P :=
      fun h ↦ hV ((hX.isSemimartIntegrable_continuousLinearMap_comp_iff L).1 h)
    refine ae_of_all _ fun ω t ↦ ?_
    unfold semimartIntegral
    rw [dite_eq_right hV, dite_eq_right hV']

/-- **The integral of a real process against the image of the integrator by a continuous linear
map**: for a real process `V ∈ L(X)` and a continuous linear map `L`, `V ∈ L(L ∘ X)` and
`∫ V d(L ∘ X) = L (∫ V dX)`, up to indistinguishability. -/
theorem IsSemimartIntegrable.continuousLinearMap_comp {V : ι → Ω → ℝ}
    (hX : IsSemimartingale X 𝓕 P)
    (hV : IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P) (L : F →L[ℝ] F') :
    IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) V (fun t ω ↦ L (X t ω)) 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, (V ●[𝓕, P] (fun t ω ↦ L (X t ω))) t ω = L ((V ●[𝓕, P] X) t ω) := by
  have hB : ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F' →L[ℝ] F').flip.comp L).flip
      = (ContinuousLinearMap.compL ℝ F F F' L).comp (ContinuousLinearMap.lsmul ℝ ℝ) := by
    ext r
    simp
  obtain ⟨h₁, h₂⟩ := hV.compL_comp hX L
  rw [← hB] at h₁ h₂
  refine ⟨(hX.isSemimartIntegrable_continuousLinearMap_comp_iff L).2 h₁, ?_⟩
  filter_upwards [hX.ae_semimartIntegral_continuousLinearMap_comp (V := V)
    (B := ContinuousLinearMap.lsmul ℝ ℝ) L, h₂] with ω e₁ e₂ t
  rw [e₁ t, e₂ t]

/-- **Homogeneity in the integrator**: for `V ∈ L(X)` and `c : ℝ`, `V ∈ L(c X)` and
`∫ B (V, d(c X)) = c ∫ B (V, dX)`, up to indistinguishability. -/
theorem IsSemimartIntegrable.smul_right (hX : IsSemimartingale X 𝓕 P)
    (hV : IsSemimartIntegrable B V X 𝓕 P) (c : ℝ) :
    IsSemimartIntegrable B V (c • X) 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, (V ●[B; 𝓕, P] (c • X)) t ω = c • (V ●[B; 𝓕, P] X) t ω := by
  have h_fun : c • X = fun t ω ↦ (c • ContinuousLinearMap.id ℝ F) (X t ω) := by
    ext t ω
    simp
  have hB : (B.flip.comp (c • ContinuousLinearMap.id ℝ F)).flip
      = (ContinuousLinearMap.compL ℝ F G G (c • ContinuousLinearMap.id ℝ G)).comp B := by
    ext v x
    simp
  obtain ⟨h₁, h₂⟩ := hV.compL_comp hX (c • ContinuousLinearMap.id ℝ G)
  rw [← hB] at h₁ h₂
  rw [h_fun]
  refine ⟨(hX.isSemimartIntegrable_continuousLinearMap_comp_iff _).2 h₁, ?_⟩
  filter_upwards [hX.ae_semimartIntegral_continuousLinearMap_comp (V := V) (B := B)
    (c • ContinuousLinearMap.id ℝ F), h₂] with ω e₁ e₂ t
  rw [e₁ t, e₂ t]
  simp

end ContinuousLinearMap

/-! ### Associativity -/

section Associativity

variable {E' J I : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup J]
  [NormedSpace ℝ J] [NormedAddCommGroup I] [InnerProductSpace ℝ I] [CompleteSpace I]
  {B₁ : E' →L[ℝ] G →L[ℝ] I} {B₃ : E' →L[ℝ] E →L[ℝ] J} {B₄ : J →L[ℝ] F →L[ℝ] I}
  {W : ι → Ω → E'}

/-- **Associativity for bounded truncations**: for `V ∈ L(X)`, `W` predictable and
`K = 1_{‖W‖ ≤ m, ‖V‖ ≤ m}`, `∫ B₁ (K W, d(∫ B (V, dX))) = ∫ B₄ (K B₃ (W, V), dX)`, where
`B₁ w (B v x) = B₄ (B₃ w v) x`. -/
lemma IsSemimartIntegrable.ae_stochIntegral_indicator_bilin (hX : IsSemimartingale X 𝓕 P)
    (hV : IsSemimartIntegrable B V X 𝓕 P) (hB : ∀ x y z, B₁ x (B y z) = B₄ (B₃ x y) z)
    (hW : IsStronglyPredictable 𝓕 W) (m : ℕ) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B₁
        (fun t ω ↦ (if ‖W t ω‖ ≤ m ∧ ‖V t ω‖ ≤ m then (1 : ℝ) else 0) • W t ω)
        (V ●[B; 𝓕, P] X) 𝓕 P t ω
      = stochIntegral B₄ (fun t ω ↦ (if ‖W t ω‖ ≤ m ∧ ‖V t ω‖ ≤ m then (1 : ℝ) else 0) •
          B₃ (W t ω) (V t ω)) X 𝓕 P t ω := by
  have hV_pred := hV.isStronglyPredictable
  have hZ := isSemimartingale_semimartIntegral (B := B) (V := V) (X := X) (𝓕 := 𝓕) (P := P)
  set K : ι → Ω → ℝ := fun t ω ↦ if ‖W t ω‖ ≤ m ∧ ‖V t ω‖ ≤ m then 1 else 0 with hK_def
  have hK : IsStronglyPredictable 𝓕 K :=
    StronglyMeasurable.ite ((measurableSet_le (StronglyMeasurable.norm hW).measurable
      measurable_const).inter (measurableSet_le (StronglyMeasurable.norm hV_pred).measurable
      measurable_const)) stronglyMeasurable_const stronglyMeasurable_const
  have hK_le (t : ι) (ω : Ω) : |K t ω| ≤ 1 := by
    simp only [hK_def]
    split_ifs <;> simp
  have hKW_le (t : ι) (ω : Ω) : ‖K t ω • W t ω‖ ≤ m := by
    simp only [hK_def]
    split_ifs with h
    · simpa using h.1
    · simp
  have hKV_le (t : ι) (ω : Ω) : ‖K t ω • V t ω‖ ≤ m := by
    simp only [hK_def]
    split_ifs with h
    · simpa using h.2
    · simp
  have hK_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖K s ω‖) '' Iic t) :=
    ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ (Real.norm_eq_abs _).trans_le (hK_le s ω)⟩
  have hKW_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖K s ω • W s ω‖) '' Iic t) :=
    ⟨m, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hKW_le s ω⟩
  have hKV_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖K s ω • V s ω‖) '' Iic t) :=
    ⟨m, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hKV_le s ω⟩
  -- the semimartingale `S = ∫ B (K V, dX) = ∫ K d(∫ B (V, dX))`
  set S := (fun t ω ↦ K t ω • V t ω) ●[B; 𝓕, P] X with hS_def
  have hS : IsSemimartingale S 𝓕 P := isSemimartingale_semimartIntegral
  have hS₁ := (hV.smul_left hX hK hK_le).2
  have hS₂ := hX.semimartIntegral_eq_stochIntegral_of_bddAbove (B := B) (hK.smul hV_pred)
    hKV_bdd
  -- `∫ B₁ (K W, dS) = ∫ B₁ (K K W, d(∫ B (V, dX)))`
  have hB' : ∀ (x : E') (y : ℝ) (z : G), B₁ x (ContinuousLinearMap.lsmul ℝ ℝ y z)
      = B₁ ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E' →L[ℝ] E').flip x y) z := by
    intro x y z
    simp [map_smul]
  have a₁ := hZ.ae_stochIntegral_stochIntegral hB' hK hK_bdd hS.isRightContinuous
    hS.stronglyMeasurable hS₁ (hK.smul hW) hKW_bdd
  -- `∫ B₁ (K W, dS) = ∫ B₄ (B₃ (K W, K V), dX)`
  have a₂ := hX.ae_stochIntegral_stochIntegral hB (hK.smul hV_pred) hKV_bdd
    hS.isRightContinuous hS.stronglyMeasurable hS₂ (hK.smul hW) hKW_bdd
  have e₁ : (fun s ω ↦ (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E' →L[ℝ] E').flip
      (K s ω • W s ω) (K s ω)) = fun s ω ↦ K s ω • W s ω := by
    ext s ω
    simp only [hK_def, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]
    split_ifs <;> simp
  have e₂ : (fun s ω ↦ B₃ (K s ω • W s ω) (K s ω • V s ω))
      = fun s ω ↦ K s ω • B₃ (W s ω) (V s ω) := by
    ext s ω
    simp only [hK_def]
    split_ifs <;> simp
  rw [e₁] at a₁
  rw [e₂] at a₂
  filter_upwards [a₁, a₂] with ω h₁ h₂ t
  rw [← h₁ t, h₂ t]

/-- **Associativity of the integral for bilinear maps**: for `V ∈ L(X)` for `B` and a predictable
process `W`, `W ∈ L(∫ B (V, dX))` for `B₁` if and only if `B₃ (W, V) ∈ L(X)` for `B₄`, where
`B₁ w (B v x) = B₄ (B₃ w v) x`; the integrals `∫ B₁ (W, d(∫ B (V, dX)))` and `∫ B₄ (B₃ (W, V), dX)`
then agree. For `K = 1_{‖W‖ ≤ m, ‖V‖ ≤ m}`, the integrals of the bounded processes `K W` and
`K B₃ (W, V)` agree, and converge in the Émery topology. -/
theorem IsSemimartIntegrable.isSemimartIntegrable_semimartIntegral_iff_bilin
    (hX : IsSemimartingale X 𝓕 P) (hV : IsSemimartIntegrable B V X 𝓕 P)
    (hB : ∀ x y z, B₁ x (B y z) = B₄ (B₃ x y) z) (hW : IsStronglyPredictable 𝓕 W) :
    (IsSemimartIntegrable B₁ W (V ●[B; 𝓕, P] X) 𝓕 P ↔
      IsSemimartIntegrable B₄ (fun t ω ↦ B₃ (W t ω) (V t ω)) X 𝓕 P) ∧
    (IsSemimartIntegrable B₁ W (V ●[B; 𝓕, P] X) 𝓕 P →
      ∀ᵐ ω ∂P, ∀ t, (W ●[B₁; 𝓕, P] (V ●[B; 𝓕, P] X)) t ω
        = ((fun t ω ↦ B₃ (W t ω) (V t ω)) ●[B₄; 𝓕, P] X) t ω) := by
  have hV_pred := hV.isStronglyPredictable
  have hZ := isSemimartingale_semimartIntegral (B := B) (V := V) (X := X) (𝓕 := 𝓕) (P := P)
  set U : ι → Ω → J := fun t ω ↦ B₃ (W t ω) (V t ω) with hU_def
  have hU : IsStronglyPredictable 𝓕 U := B₃.continuous₂.comp_stronglyMeasurable (hW.prodMk hV_pred)
  -- the indicators `K m = 1_{‖W‖ ≤ m, ‖V‖ ≤ m}`
  set K : ℕ → ι → Ω → ℝ := fun m t ω ↦ if ‖W t ω‖ ≤ m ∧ ‖V t ω‖ ≤ m then 1 else 0
    with hK_def
  have hK (m : ℕ) : IsStronglyPredictable 𝓕 (K m) :=
    StronglyMeasurable.ite ((measurableSet_le (StronglyMeasurable.norm hW).measurable
      measurable_const).inter (measurableSet_le (StronglyMeasurable.norm hV_pred).measurable
      measurable_const)) stronglyMeasurable_const stronglyMeasurable_const
  have hK_le (m : ℕ) (t : ι) (ω : Ω) : |K m t ω| ≤ 1 := by
    simp only [hK_def]
    split_ifs <;> simp
  have hK_lim (t : ι) (ω : Ω) : Tendsto (fun m ↦ K m t ω) atTop (𝓝 1) := by
    obtain ⟨N, hN⟩ := exists_nat_ge (max ‖W t ω‖ ‖V t ω‖)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    have h := hN.trans (Nat.cast_le.2 hm)
    simp [hK_def, (le_max_left _ _).trans h, (le_max_right _ _).trans h]
  have hKW_le (m : ℕ) (t : ι) (ω : Ω) : ‖K m t ω • W t ω‖ ≤ m := by
    simp only [hK_def]
    split_ifs with h
    · simpa using h.1
    · simp
  have hKU_le (m : ℕ) (t : ι) (ω : Ω) : ‖K m t ω • U t ω‖ ≤ ‖B₃‖ * m * m := by
    simp only [hK_def, hU_def]
    split_ifs with h
    · rw [one_smul]
      have hB₃ : 0 ≤ ‖B₃‖ := by positivity
      exact (B₃.le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left h.1 hB₃)
        h.2 (norm_nonneg _) (by positivity))
    · simp only [zero_smul, norm_zero]
      positivity
  have h_step (m : ℕ) := hV.ae_stochIntegral_indicator_bilin hX hB hW m
  -- semimartingale versions of the integrals of the truncations
  choose Y hY hY_eq using fun m : ℕ ↦ hZ.exists_isSemimartingale_stochIntegral (B := B₁)
    ((hK m).smul hW) (hKW_le m)
  have hY_eq' (m : ℕ) : ∀ᵐ ω ∂P, ∀ t, Y m t ω
      = stochIntegral B₄ (fun t ω ↦ K m t ω • U t ω) X 𝓕 P t ω := by
    filter_upwards [hY_eq m, h_step m] with ω h₁ h₂ t
    rw [h₁ t, h₂ t]
  have h_dir₁ (hWZ : IsSemimartIntegrable B₁ W (V ●[B; 𝓕, P] X) 𝓕 P) :
      IsSemimartIntegrable B₄ U X 𝓕 P ∧ ∀ᵐ ω ∂P, ∀ t, (U ●[B₄; 𝓕, P] X) t ω
        = (W ●[B₁; 𝓕, P] (V ●[B; 𝓕, P] X)) t ω :=
    hX.isSemimartIntegrable_of_tendstoEmery_smul hU hK hK_le hK_lim hKU_le hY hY_eq'
      isSemimartingale_semimartIntegral (hWZ.tendstoEmery_smul hZ hK hK_le hK_lim hKW_le hY hY_eq)
  refine ⟨⟨fun hWZ ↦ (h_dir₁ hWZ).1, fun hUX ↦ ?_⟩, fun hWZ ↦ ?_⟩
  · exact (hZ.isSemimartIntegrable_of_tendstoEmery_smul hW hK hK_le hK_lim hKW_le hY hY_eq
      isSemimartingale_semimartIntegral
      (hUX.tendstoEmery_smul hX hK hK_le hK_lim hKU_le hY hY_eq')).1
  · filter_upwards [(h_dir₁ hWZ).2] with ω hω t using (hω t).symm

omit [CompleteSpace F] [CompleteSpace G] in
/-- The scalar multiplication factors the real multipliers: `K • B (v, x) = B (K • v, x)`. -/
private lemma lsmul_bilin_eq (x : ℝ) (y : E) (z : F) :
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G) x (B y z)
      = B ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) x y) z := by
  simp [map_smul]

/-- **Associativity, integrability of the outer integrand**: for `V ∈ L(X)` and a predictable real
process `K` with `K V ∈ L(X)`, `K ∈ L(∫ B (V, dX))` and `∫ K d(∫ B (V, dX)) = ∫ B (K V, dX)`, up
to indistinguishability. The case of real multipliers of
`IsSemimartIntegrable.isSemimartIntegrable_semimartIntegral_iff_bilin`. -/
theorem IsSemimartIntegrable.isSemimartIntegrable_semimartIntegral (hX : IsSemimartingale X 𝓕 P)
    (hV : IsSemimartIntegrable B V X 𝓕 P) {K : ι → Ω → ℝ} (hK : IsStronglyPredictable 𝓕 K)
    (hKV : IsSemimartIntegrable B (fun t ω ↦ K t ω • V t ω) X 𝓕 P) :
    IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) K (V ●[B; 𝓕, P] X) 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, (K ●[𝓕, P] (V ●[B; 𝓕, P] X)) t ω
        = ((fun t ω ↦ K t ω • V t ω) ●[B; 𝓕, P] X) t ω := by
  have h := hV.isSemimartIntegrable_semimartIntegral_iff_bilin hX lsmul_bilin_eq hK
  simp only [ContinuousLinearMap.lsmul_apply] at h
  have hint := h.1.2 hKV
  exact ⟨hint, h.2 hint⟩

/-- **Associativity, integrability of the product**: for `V ∈ L(X)` and `K ∈ L(∫ B (V, dX))`,
`K V ∈ L(X)` and `∫ B (K V, dX) = ∫ K d(∫ B (V, dX))`, up to indistinguishability. The case of
real multipliers of `IsSemimartIntegrable.isSemimartIntegrable_semimartIntegral_iff_bilin`. -/
theorem IsSemimartIntegrable.smul_of_isSemimartIntegrable (hX : IsSemimartingale X 𝓕 P)
    (hV : IsSemimartIntegrable B V X 𝓕 P) {K : ι → Ω → ℝ}
    (hK : IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) K (V ●[B; 𝓕, P] X) 𝓕 P) :
    IsSemimartIntegrable B (fun t ω ↦ K t ω • V t ω) X 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, ((fun t ω ↦ K t ω • V t ω) ●[B; 𝓕, P] X) t ω
        = (K ●[𝓕, P] (V ●[B; 𝓕, P] X)) t ω := by
  have h := hV.isSemimartIntegrable_semimartIntegral_iff_bilin hX lsmul_bilin_eq
    hK.isStronglyPredictable
  simp only [ContinuousLinearMap.lsmul_apply] at h
  exact ⟨h.1.1 hK, by filter_upwards [h.2 hK] with ω hω t using (hω t).symm⟩

/-- **Associativity of the integral**: for `V ∈ L(X)` and a predictable real process `K`,
`K ∈ L(∫ B (V, dX))` if and only if `K V ∈ L(X)`, and then
`∫ K d(∫ B (V, dX)) = ∫ B (K V, dX)` (`IsSemimartIntegrable.isSemimartIntegrable_semimartIntegral`,
`IsSemimartIntegrable.smul_of_isSemimartIntegrable`). -/
theorem IsSemimartIntegrable.isSemimartIntegrable_semimartIntegral_iff
    (hX : IsSemimartingale X 𝓕 P) (hV : IsSemimartIntegrable B V X 𝓕 P) {K : ι → Ω → ℝ}
    (hK : IsStronglyPredictable 𝓕 K) :
    IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) K (V ●[B; 𝓕, P] X) 𝓕 P ↔
      IsSemimartIntegrable B (fun t ω ↦ K t ω • V t ω) X 𝓕 P :=
  ⟨fun h ↦ (hV.smul_of_isSemimartIntegrable hX h).1,
    fun h ↦ (hV.isSemimartIntegrable_semimartIntegral hX hK h).1⟩

/-- **Dominated convergence for scalar multipliers**: for `V ∈ L(X)` and predictable real processes
`K n → K₀` with `|K n| ≤ C`, the integrals `∫ B (K n V, dX)` converge to `∫ B (K₀ V, dX)` in the
Émery topology. They are the integrals `∫ K n d(∫ B (V, dX))`. -/
theorem IsSemimartIntegrable.tendstoEmery_semimartIntegral_smul (hX : IsSemimartingale X 𝓕 P)
    (hV : IsSemimartIntegrable B V X 𝓕 P) {K : ℕ → ι → Ω → ℝ} {K₀ : ι → Ω → ℝ}
    (hK : ∀ n, IsStronglyPredictable 𝓕 (K n)) (hK₀ : IsStronglyPredictable 𝓕 K₀) {C : ℝ}
    (hK_le : ∀ n t ω, |K n t ω| ≤ C)
    (hK_lim : ∀ t ω, Tendsto (fun n ↦ K n t ω) atTop (𝓝 (K₀ t ω))) :
    TendstoEmery 𝓕 P (fun n ↦ (fun t ω ↦ K n t ω • V t ω) ●[B; 𝓕, P] X)
      ((fun t ω ↦ K₀ t ω • V t ω) ●[B; 𝓕, P] X) := by
  have hJ := isSemimartingale_semimartIntegral (B := B) (V := V) (X := X) (𝓕 := 𝓕) (P := P)
  have hK₀_le (t : ι) (ω : Ω) : |K₀ t ω| ≤ C :=
    le_of_tendsto' ((hK_lim t ω).abs) fun n ↦ hK_le n t ω
  exact hJ.tendstoEmery_stochIntegral_lsmul hK hK₀ hK_le hK_lim
    (fun n ↦ isSemimartingale_semimartIntegral) (fun n ↦ (hV.smul_left hX (hK n) (hK_le n)).2)
    isSemimartingale_semimartIntegral (hV.smul_left hX hK₀ hK₀_le).2

end Associativity

end ProbabilityTheory
