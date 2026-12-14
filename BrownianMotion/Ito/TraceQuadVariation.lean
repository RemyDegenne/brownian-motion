/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Ito.Covariation
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The tensor quadratic variation as a trace-class object

For a semimartingale `X` with values in a Hilbert space `F`, the tensor quadratic variation `[[X]]`
is trace class: it pairs with every continuous bilinear form `B` on `F`, the pairing being
`⟨B, [[X]]_t⟩ = lim ∑_{d} B (ΔX_d, ΔX_d)`. We construct it as a process with values in the
continuous dual of the Banach space of continuous bilinear forms on `F`, whose paths have locally
bounded variation, `‖[[X]]_t - [[X]]_s‖ ≤ [X]_t - [X]_s`, and we prove that the sums
`∑_{d} Y_{d⁻} (ΔX_d, ΔX_d)` converge in probability to `∫ Y₋ d[[X]]` for every adapted càdlàg
process `Y` of bilinear forms. This is the second-order term of Itô's formula for an arbitrary
function of class `C²` on `F` (see `BrownianMotion.Ito.FormulaTrace`).

The construction approximates `X` by its orthogonal projections `P_N X` on an increasing sequence of
finite-dimensional subspaces `V_N` of `F` whose distances to all the values and left values of `X`
tend to `0`. In an orthonormal basis `(e_i)` of `V_N`, the approximation is
`L^N_t = ∑_{i,j} [⟪e_i, X⟫, ⟪e_j, X⟫]_t ev_{e_i, e_j}`, which pairs a bilinear form `B` with the
limit of the sums `∑_{d} B (P_N ΔX_d, P_N ΔX_d)`. The defect `[X - P_N X]_t` tends to `0`
almost surely, and the increments of `L^M - L^N` are bounded by
`2 √(Δ[X] Δ[X - P_N X]) + Δ[X - P_N X]`, so that `L^N` converges almost surely, in variation on the
intervals `Iic t`.

## Main definitions

* `BilinFormSpace₂ F F'`: the Banach space of continuous bilinear forms on `F × F'`, a type
  synonym for `F →L[ℝ] F' →L[ℝ] ℝ`, and its diagonal case `BilinFormSpace F = BilinFormSpace₂ F F`.
* `semimartTensorQuadVariationOn V X 𝓕 P`: the compression `L^V` of the tensor quadratic variation
  to a finite-dimensional subspace `V`.
* `approxSubspaces X`: an increasing sequence of finite-dimensional subspaces approximating the
  values and left values of `X`.
* `semimartTraceQuadVariation X 𝓕 P`: the trace-class tensor quadratic variation `[[X]]`, limit of
  the compressions `L^N` to `approxSubspaces X N`.

## Main statements

* `IsSemimartingale.ae_tendsto_semimartTraceQuadVariation`: almost surely, `L^N → [[X]]` in
  variation, and `‖[[X]]_t - [[X]]_s‖ ≤ [X]_t - [X]_s`.
* `IsSemimartingale.ae_locallyBoundedVariationOn_semimartTraceQuadVariation`: the paths of `[[X]]`
  are right-continuous with locally bounded variation.
* `IsSemimartingale.tendstoInMeasure_sum_apply_semimartTraceQuadVariation`: the sums
  `∑_{d} Y_{d⁻} (ΔX_d, ΔX_d)` converge in probability to `∫ Y₋ d[[X]]` (Métivier, 26.12).
* `IsSemimartingale.tendstoInMeasure_sum_semimartTraceQuadVariation`: for a fixed bilinear form
  `β`, the sums `∑_{d} β (ΔX_d, ΔX_d)` converge in probability to `⟨β, [[X]]_t⟩`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 26.11, 26.12.
-/

@[expose] public section

open MeasureTheory Filter Finset Function
open scoped ENNReal Topology RealInnerProductSpace

namespace ProbabilityTheory

section BilinFormSpace

variable (F F' : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F']

/-- The Banach space of continuous bilinear forms on `F × F'`. It is a type synonym for
`F →L[ℝ] F' →L[ℝ] ℝ`, so that instance search finds the normed structure of its continuous dual,
which it does not for `(F →L[ℝ] F' →L[ℝ] ℝ) →L[ℝ] ℝ`. -/
def BilinFormSpace₂ : Type _ := F →L[ℝ] F' →L[ℝ] ℝ

noncomputable instance : NormedAddCommGroup (BilinFormSpace₂ F F') :=
  inferInstanceAs (NormedAddCommGroup (F →L[ℝ] F' →L[ℝ] ℝ))

noncomputable instance : NormedSpace ℝ (BilinFormSpace₂ F F') :=
  inferInstanceAs (NormedSpace ℝ (F →L[ℝ] F' →L[ℝ] ℝ))

instance : CompleteSpace (BilinFormSpace₂ F F') :=
  inferInstanceAs (CompleteSpace (F →L[ℝ] F' →L[ℝ] ℝ))

/-- A continuous bilinear form on `F × F'` as an element of `BilinFormSpace₂ F F'`. -/
noncomputable def BilinFormSpace₂.of : (F →L[ℝ] F' →L[ℝ] ℝ) ≃ₗᵢ[ℝ] BilinFormSpace₂ F F' :=
  LinearIsometryEquiv.refl ℝ _

/-- The Banach space of continuous bilinear forms on `F`, the case `F' = F` of
`BilinFormSpace₂ F F'`. -/
abbrev BilinFormSpace : Type _ := BilinFormSpace₂ F F

/-- A continuous bilinear form on `F` as an element of `BilinFormSpace F`. -/
noncomputable abbrev BilinFormSpace.of : (F →L[ℝ] F →L[ℝ] ℝ) ≃ₗᵢ[ℝ] BilinFormSpace F :=
  BilinFormSpace₂.of F F

variable {F}

/-- The evaluation of a continuous bilinear form at a pair of vectors. -/
noncomputable def BilinFormSpace.evalL (u v : F) : BilinFormSpace F →L[ℝ] ℝ :=
  ((ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (F →L[ℝ] ℝ) u)).comp
    (BilinFormSpace.of F).symm.toLinearIsometry.toContinuousLinearMap

lemma BilinFormSpace.evalL_apply (u v : F) (B : BilinFormSpace F) :
    BilinFormSpace.evalL u v B = (BilinFormSpace.of F).symm B u v :=
  rfl

@[simp]
lemma BilinFormSpace.evalL_of (u v : F) (B : F →L[ℝ] F →L[ℝ] ℝ) :
    BilinFormSpace.evalL u v (BilinFormSpace.of F B) = B u v :=
  rfl

-- TODO: unused
lemma BilinFormSpace.norm_evalL_apply_le (u v : F) (B : BilinFormSpace F) :
    ‖BilinFormSpace.evalL u v B‖ ≤ ‖B‖ * ‖u‖ * ‖v‖ :=
  ((BilinFormSpace.of F).symm B).le_opNorm₂ u v

end BilinFormSpace

section Projection

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma norm_starProjection_sub_starProjection_le {V W : Submodule ℝ F}
    [V.HasOrthogonalProjection] [W.HasOrthogonalProjection] (hVW : V ≤ W) (x : F) :
    ‖W.starProjection x - V.starProjection x‖ ≤ ‖x - V.starProjection x‖ := by
  have h : W.starProjection (V.starProjection x) = V.starProjection x :=
    Submodule.starProjection_eq_self_iff.2 (hVW (V.starProjection_apply_mem x))
  calc ‖W.starProjection x - V.starProjection x‖ = ‖W.starProjection (x - V.starProjection x)‖ := by
        rw [map_sub, h]
    _ ≤ ‖x - V.starProjection x‖ := W.norm_starProjection_apply_le _

lemma norm_sub_starProjection_antitone {V W : Submodule ℝ F}
    [V.HasOrthogonalProjection] [W.HasOrthogonalProjection] (hVW : V ≤ W) (x : F) :
    ‖x - W.starProjection x‖ ≤ ‖x - V.starProjection x‖ := by
  rw [← dist_eq_norm, ← dist_eq_norm, W.dist_starProjection_eq_infDist,
    V.dist_starProjection_eq_infDist]
  exact Metric.infDist_le_infDist_of_subset hVW ⟨0, V.zero_mem⟩

/-- **Finite-dimensional approximations of a separable set**: for a separable set `S` in an inner
product space, there is an increasing sequence of finite-dimensional subspaces `V_N` such that the
orthogonal projections on `V_N` converge to the identity on the closure of `S`. -/
lemma exists_finiteDimensional_tendsto_starProjection {S : Set F}
    (hS : TopologicalSpace.IsSeparable S) :
    ∃ V : ℕ → Submodule ℝ F, Monotone V ∧ (∀ N, FiniteDimensional ℝ (V N)) ∧
      ∀ y ∈ closure S, Tendsto (fun N ↦ Metric.infDist y (V N)) atTop (𝓝 0) := by
  classical
  obtain ⟨c, hc, hSc⟩ := hS
  rcases c.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ ↦ ⊥, monotone_const, fun _ ↦ inferInstance, fun y hy ↦ ?_⟩
    rw [closure_empty, Set.subset_empty_iff] at hSc
    simp [hSc] at hy
  obtain ⟨x, rfl⟩ := hc.exists_eq_range hne
  set V : ℕ → Submodule ℝ F := fun N ↦ Submodule.span ℝ (x '' Set.Iio N)
  have hV_fin (N : ℕ) : FiniteDimensional ℝ (V N) :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_Iio N).image x)
  refine ⟨V, fun N M hNM ↦ Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hNM)),
    hV_fin, fun y hy ↦ ?_⟩
  have hy' : y ∈ closure (Set.range x) := by
    have := closure_mono hSc hy
    rwa [closure_closure] at this
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.1 hy' ε hε
  refine ⟨k + 1, fun N hN ↦ ?_⟩
  have hxk : x k ∈ V N := Submodule.subset_span ⟨k, by simp only [Set.mem_Iio]; omega, rfl⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact (Metric.infDist_le_dist_of_mem hxk).trans_lt hk

end Projection

section PathwiseLimit

variable {ι E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [SeminormedAddCommGroup E]

omit [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] in
/-- `2 √(a b) ≤ ε a + ε⁻¹ b` for nonnegative `a`, `b` and positive `ε`. -/
lemma two_mul_sqrt_mul_le {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 < ε) :
    2 * √(a * b) ≤ ε * a + ε⁻¹ * b := by
  have e : ε⁻¹ * (ε * √a - √b) ^ 2
      = ε * (ε * ε⁻¹) * √a ^ 2 + ε⁻¹ * √b ^ 2 - 2 * (ε * ε⁻¹) * (√a * √b) := by ring
  rw [mul_inv_cancel₀ hε.ne', Real.sq_sqrt ha, Real.sq_sqrt hb] at e
  rw [Real.sqrt_mul ha]
  have : 0 ≤ ε⁻¹ * (ε * √a - √b) ^ 2 := by positivity
  linarith

omit [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] in
/-- For `H ≥ 0` and `κ N → 0`, the bound `ε H + (1 + ε⁻¹) κ N` is eventually small for a suitable
`ε > 0`. -/
lemma exists_eventually_mul_add_mul_lt {H : ℝ} (hH : 0 ≤ H) {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ᶠ N in atTop, ε * H + (1 + ε⁻¹) * κ N < δ := by
  set ε := δ / (2 * (H + 1))
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, ?_⟩
  have hεH : ε * H < δ / 2 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  have h_lim := hκ.const_mul (1 + ε⁻¹)
  rw [mul_zero] at h_lim
  filter_upwards [h_lim.eventually (gt_mem_nhds (half_pos hδ))] with N hN
  linarith

variable {ℓ : ℕ → ι → E} {h : ι → ℝ} {k : ℕ → ι → ℝ}

/-- **Extension of a Cauchy estimate from the dense set**: if the increments of `ℓ M - ℓ N` are
bounded on the dense set by `2 √(Δh Δk_N) + Δk_N`, then for every `ε > 0` and all `s ≤ t` they are
bounded by the increments of the monotone function `ε h + (1 + ε⁻¹) k_N`. -/
lemma norm_sub_sub_le_of_forall_mem_denseSet
    (hℓ : ∀ N t, ContinuousWithinAt (ℓ N) (Set.Ioi t) t) (hh : IsRightContinuous h)
    (hk : ∀ N, IsRightContinuous (k N)) (hh_mono : Monotone h) (hk_mono : ∀ N, Monotone (k N))
    (hc : ∀ N M, N ≤ M → ∀ s ∈ denseSet ι, ∀ t ∈ denseSet ι, s ≤ t →
      ‖(ℓ M t - ℓ N t) - (ℓ M s - ℓ N s)‖
        ≤ 2 * √((h t - h s) * (k N t - k N s)) + (k N t - k N s))
    {ε : ℝ} (hε : 0 < ε) {N M : ℕ} (hNM : N ≤ M) {s t : ι} (hst : s ≤ t) :
    ‖(ℓ M t - ℓ N t) - (ℓ M s - ℓ N s)‖
      ≤ (ε * h t + (1 + ε⁻¹) * k N t) - (ε * h s + (1 + ε⁻¹) * k N s) := by
  refine norm_sub_le_of_forall_mem_denseSet (g := fun u ↦ ℓ M u - ℓ N u)
    (h := fun u ↦ ε * h u + (1 + ε⁻¹) * k N u) (fun t ↦ (hℓ M t).sub (hℓ N t))
    (fun t ↦ (continuousWithinAt_const.mul (hh t)).add (continuousWithinAt_const.mul (hk N t)))
    (fun s hs t ht hst ↦ ?_) hst
  refine (hc N M hNM s hs t ht hst).trans ?_
  have := two_mul_sqrt_mul_le (sub_nonneg.2 (hh_mono hst)) (sub_nonneg.2 (hk_mono N hst)) hε
  linarith

/-- **Convergence of a Cauchy family of paths**: under the Cauchy estimate of
`norm_sub_sub_le_of_forall_mem_denseSet`, if `ℓ N ⊥ = 0`, `k N ≥ 0` and `k N T → 0` at the points of
the dense set, then `ℓ N t` is a Cauchy sequence for every `t`. -/
lemma cauchySeq_of_norm_sub_sub_le
    (hℓ : ∀ N t, ContinuousWithinAt (ℓ N) (Set.Ioi t) t) (hh : IsRightContinuous h)
    (hk : ∀ N, IsRightContinuous (k N)) (hh_mono : Monotone h) (hk_mono : ∀ N, Monotone (k N))
    (hc : ∀ N M, N ≤ M → ∀ s ∈ denseSet ι, ∀ t ∈ denseSet ι, s ≤ t →
      ‖(ℓ M t - ℓ N t) - (ℓ M s - ℓ N s)‖
        ≤ 2 * √((h t - h s) * (k N t - k N s)) + (k N t - k N s))
    (hℓ0 : ∀ N, ℓ N ⊥ = 0) (hk0 : ∀ N, 0 ≤ k N ⊥)
    (hk_lim : ∀ T ∈ denseSet ι, Tendsto (fun N ↦ k N T) atTop (𝓝 0)) (t : ι) :
    CauchySeq (fun N ↦ ℓ N t) := by
  obtain ⟨T, hT, htT, -⟩ := exists_mem_denseSet_coe_Ico (WithTop.coe_lt_top t)
  rw [WithTop.coe_le_coe] at htT
  rw [Metric.cauchySeq_iff']
  intro δ hδ
  obtain ⟨ε, hε, hN⟩ := exists_eventually_mul_add_mul_lt (sub_nonneg.2 (hh_mono (bot_le (a := T))))
    (hk_lim T hT) hδ
  obtain ⟨N, hN⟩ := eventually_atTop.1 hN
  refine ⟨N, fun M hM ↦ ?_⟩
  have h1 := norm_sub_sub_le_of_forall_mem_denseSet hℓ hh hk hh_mono hk_mono hc hε hM
    (bot_le (a := t))
  simp only [hℓ0, sub_self, sub_zero] at h1
  have hkt : k N t - k N ⊥ ≤ k N T := by linarith [hk_mono N htT, hk0 N]
  have hht : h t - h ⊥ ≤ h T - h ⊥ := by linarith [hh_mono htT]
  have := hN N le_rfl
  rw [dist_eq_norm]
  calc ‖ℓ M t - ℓ N t‖ ≤ ε * (h t - h ⊥) + (1 + ε⁻¹) * (k N t - k N ⊥) := by linarith
    _ ≤ ε * (h T - h ⊥) + (1 + ε⁻¹) * k N T := by gcongr
    _ < δ := this

omit [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] in
/-- The increment bound `‖Δℓ N‖ ≤ Δh` passes to the pointwise limit. -/
lemma norm_sub_le_of_tendsto {L : ι → E} (hlim : ∀ t, Tendsto (fun N ↦ ℓ N t) atTop (𝓝 (L t)))
    (h1 : ∀ N s t, s ≤ t → ‖ℓ N t - ℓ N s‖ ≤ h t - h s) {s t : ι} (hst : s ≤ t) :
    ‖L t - L s‖ ≤ h t - h s :=
  le_of_tendsto (((hlim t).sub (hlim s)).norm) (Eventually.of_forall fun N ↦ h1 N s t hst)

/-- **Convergence in variation**: under the Cauchy estimate of
`norm_sub_sub_le_of_forall_mem_denseSet`, the variation of `L - ℓ N` on `Iic t` tends to `0`, where
`L` is the pointwise limit of `ℓ N`. -/
lemma tendsto_eVariationOn_sub_of_norm_sub_sub_le {L : ι → E}
    (hlim : ∀ t, Tendsto (fun N ↦ ℓ N t) atTop (𝓝 (L t)))
    (hℓ : ∀ N t, ContinuousWithinAt (ℓ N) (Set.Ioi t) t) (hh : IsRightContinuous h)
    (hk : ∀ N, IsRightContinuous (k N)) (hh_mono : Monotone h) (hk_mono : ∀ N, Monotone (k N))
    (hc : ∀ N M, N ≤ M → ∀ s ∈ denseSet ι, ∀ t ∈ denseSet ι, s ≤ t →
      ‖(ℓ M t - ℓ N t) - (ℓ M s - ℓ N s)‖
        ≤ 2 * √((h t - h s) * (k N t - k N s)) + (k N t - k N s))
    (hk0 : ∀ N, 0 ≤ k N ⊥) (hk_lim : ∀ T ∈ denseSet ι, Tendsto (fun N ↦ k N T) atTop (𝓝 0))
    (t : ι) :
    Tendsto (fun N ↦ eVariationOn (fun u ↦ L u - ℓ N u) (Set.Iic t)) atTop (𝓝 0) := by
  obtain ⟨T, hT, htT, -⟩ := exists_mem_denseSet_coe_Ico (WithTop.coe_lt_top t)
  rw [WithTop.coe_le_coe] at htT
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  rcases eq_or_ne δ ⊤ with rfl | hδ_top
  · exact Eventually.of_forall fun _ ↦ le_top
  obtain ⟨ε, hε, hN⟩ := exists_eventually_mul_add_mul_lt (sub_nonneg.2 (hh_mono (bot_le (a := T))))
    (hk_lim T hT) (ENNReal.toReal_pos hδ.ne' hδ_top)
  filter_upwards [hN] with N hN
  -- the increments of `L - ℓ N`
  have h_inc (s u : ι) (hsu : s ≤ u) : ‖(L u - ℓ N u) - (L s - ℓ N s)‖
      ≤ (ε * h u + (1 + ε⁻¹) * k N u) - (ε * h s + (1 + ε⁻¹) * k N s) :=
    le_of_tendsto ((((hlim u).sub tendsto_const_nhds).sub ((hlim s).sub tendsto_const_nhds)).norm)
      (eventually_atTop.2 ⟨N, fun M hM ↦
        norm_sub_sub_le_of_forall_mem_denseSet hℓ hh hk hh_mono hk_mono hc hε hM hsu⟩)
  have hmono : Monotone fun u ↦ ε * h u + (1 + ε⁻¹) * k N u := fun a b hab ↦
    add_le_add (mul_le_mul_of_nonneg_left (hh_mono hab) hε.le)
      (mul_le_mul_of_nonneg_left (hk_mono N hab) (by positivity))
  rw [← Set.Icc_bot]
  refine (eVariationOn_Icc_le_of_norm_sub_le hmono h_inc ⊥ t).trans ?_
  rw [← ENNReal.ofReal_toReal hδ_top]
  refine ENNReal.ofReal_le_ofReal ?_
  have hkt : k N t - k N ⊥ ≤ k N T := by linarith [hk_mono N htT, hk0 N]
  have hht : h t - h ⊥ ≤ h T - h ⊥ := by linarith [hh_mono htT]
  calc (ε * h t + (1 + ε⁻¹) * k N t) - (ε * h ⊥ + (1 + ε⁻¹) * k N ⊥)
      = ε * (h t - h ⊥) + (1 + ε⁻¹) * (k N t - k N ⊥) := by ring
    _ ≤ ε * (h T - h ⊥) + (1 + ε⁻¹) * k N T := by gcongr
    _ ≤ δ.toReal := hN.le

end PathwiseLimit

section Approximation

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {𝓕 : Filtration ι mΩ} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {X : ι → Ω → F}

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- **Finite-dimensional approximations of a semimartingale**: there is an increasing sequence of
finite-dimensional subspaces `V_N` of `F` whose distances to all the values and all the left values
of `X` tend to `0`. -/
lemma IsSemimartingale.exists_finiteDimensional_approx (hX : IsSemimartingale X 𝓕 P) :
    ∃ V : ℕ → Submodule ℝ F, Monotone V ∧ (∀ N, FiniteDimensional ℝ (V N)) ∧
      (∀ t ω, Tendsto (fun N ↦ Metric.infDist (X t ω) (V N)) atTop (𝓝 0)) ∧
      ∀ t ω, Tendsto (fun N ↦ Metric.infDist (leftLimProcess X t ω) (V N)) atTop (𝓝 0) := by
  set S := ⋃ d : denseSet ι, Set.range (X d)
  have hS : TopologicalSpace.IsSeparable S := by
    have := (denseSet_countable ι).to_subtype
    exact TopologicalSpace.IsSeparable.iUnion fun d ↦ (hX.stronglyMeasurable d).isSeparable_range
  have hX_mem (t : ι) (ω : Ω) : X t ω ∈ closure S := by
    refine closure_mono ?_ (mem_closure_image_denseSet (hX.isRightContinuous ω) t)
    rintro _ ⟨d, hd, rfl⟩
    exact Set.mem_iUnion.2 ⟨⟨d, hd⟩, ω, rfl⟩
  obtain ⟨V, hV_mono, hV_fin, hV⟩ := exists_finiteDimensional_tendsto_starProjection hS
  refine ⟨V, hV_mono, hV_fin, fun t ω ↦ hV _ (hX_mem t ω), fun t ω ↦ hV _ ?_⟩
  have h := (hX.isCadlag ω).sub_jump_mem_closure_image (le_refl t)
  refine closure_minimal ?_ isClosed_closure h
  rintro _ ⟨s, -, rfl⟩
  exact hX_mem s ω

end Approximation

section Defect

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {X : ι → Ω → F} {V W : Submodule ℝ F} [V.HasOrthogonalProjection] [W.HasOrthogonalProjection]

/-- The quadratic variation of a semimartingale is the limit in probability of the sums of the
squared increments along the partitions `partitionIic n t`. -/
lemma IsSemimartingale.tendstoInMeasure_sum_sq (hX : IsSemimartingale X 𝓕 P) (t : ι) :
    TendstoInMeasure P (fun n ω ↦ ∑ d ∈ partitionIic n t,
        ‖X d ω - X (leftStep (partitionIic n t) d) ω‖ ^ 2) atTop
      (semimartQuadVariation X 𝓕 P t) := by
  rw [← semimartCovariation_self]
  simpa only [real_inner_self_eq_norm_sq] using hX.tendstoInMeasure_sum_inner hX t

/-- The defect quadratic variation `[X - P_W X]` is smaller than `[X - P_V X]` for `V ≤ W`. -/
lemma IsSemimartingale.ae_semimartQuadVariation_orthogonal_le (hX : IsSemimartingale X 𝓕 P)
    (hVW : V ≤ W) (t : ι) :
    ∀ᵐ ω ∂P, semimartQuadVariation (fun t ω ↦ Wᗮ.starProjection (X t ω)) 𝓕 P t ω
      ≤ semimartQuadVariation (fun t ω ↦ Vᗮ.starProjection (X t ω)) 𝓕 P t ω := by
  have hXV := hX.continuousLinearMap_comp Vᗮ.starProjection
  have hXW := hX.continuousLinearMap_comp Wᗮ.starProjection
  refine (hXW.tendstoInMeasure_sum_sq t).ae_le_of_eventually_le (hXV.tendstoInMeasure_sum_sq t)
    (fun n ↦ hX.aestronglyMeasurable_sum_partitionIic
      (fun p ↦ ‖Wᗮ.starProjection p.2 - Wᗮ.starProjection p.1‖ ^ 2) (by fun_prop) n t)
    (fun n ↦ hX.aestronglyMeasurable_sum_partitionIic
      (fun p ↦ ‖Vᗮ.starProjection p.2 - Vᗮ.starProjection p.1‖ ^ 2) (by fun_prop) n t)
    (Eventually.of_forall fun n ↦ ae_of_all _ fun ω ↦ Finset.sum_le_sum fun d _ ↦ ?_)
  rw [← map_sub, ← map_sub, Submodule.starProjection_orthogonal',
    Submodule.starProjection_orthogonal']
  simp only [_root_.sub_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  gcongr
  exact norm_sub_starProjection_antitone hVW _

omit [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] [CompleteSpace F] in
lemma norm_orthogonal_starProjection_eq_infDist (y : F) :
    ‖Vᗮ.starProjection y‖ = Metric.infDist y V := by
  rw [Submodule.starProjection_orthogonal', ← V.dist_starProjection_eq_infDist, dist_eq_norm]
  rfl

/-- **The defect quadratic variations tend to `0`**: if the distances of the values and of the left
values of `X` to subspaces `V_N` tend to `0`, then `[X - P_{V_N} X]_t → 0` in probability. -/
lemma IsSemimartingale.tendstoInMeasure_semimartQuadVariation_orthogonal
    (hX : IsSemimartingale X 𝓕 P) {V : ℕ → Submodule ℝ F} [∀ N, (V N).HasOrthogonalProjection]
    (hV : ∀ t ω, Tendsto (fun N ↦ Metric.infDist (X t ω) (V N)) atTop (𝓝 0))
    (hV' : ∀ t ω, Tendsto (fun N ↦ Metric.infDist (leftLimProcess X t ω) (V N)) atTop (𝓝 0))
    (t : ι) :
    TendstoInMeasure P (fun N ↦ semimartQuadVariation
      (fun t ω ↦ (V N)ᗮ.starProjection (X t ω)) 𝓕 P t) atTop 0 := by
  set Q : ℕ → F →L[ℝ] F := fun N ↦ (V N)ᗮ.starProjection
  set XN : ℕ → ι → Ω → F := fun N t ω ↦ Q N (X t ω)
  have hXN (N : ℕ) : IsSemimartingale (XN N) 𝓕 P := hX.continuousLinearMap_comp (Q N)
  set I : ℕ → Ω → ℝ := fun N ↦ stochIntegral (innerSL ℝ) (leftLimProcess (XN N)) (XN N) 𝓕 P t
  set J : ℕ → Ω → ℝ := fun N ↦ stochIntegral (innerSL ℝ) (leftLimProcess (XN N)) X 𝓕 P t
  -- `∫ ⟪(Q X)₋, d(Q X)⟫ = ∫ ⟪(Q X)₋, dX⟫`, by comparison of the Riemann sums
  have hIJ (N : ℕ) : I N =ᵐ[P] J N := by
    have h1 := (hXN N).tendstoInMeasure_sum_partitionIic (hXN N).stronglyAdapted
      (hXN N).isCadlag (innerSL ℝ) t
    have h2 := hX.tendstoInMeasure_sum_partitionIic (hXN N).stronglyAdapted
      (hXN N).isCadlag (innerSL ℝ) t
    refine tendstoInMeasure_ae_unique h1 (h2.congr_left fun n ↦ ae_of_all _ fun ω ↦ ?_)
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    set a := X (leftStep (partitionIic n t) d) ω
    set b := X d ω
    change ⟪Q N a, b - a⟫ = ⟪Q N a, Q N b - Q N a⟫
    simp only [Q, ← map_sub]
    rw [← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 ((V N)ᗮ.starProjection_apply_mem _)]
  -- `∫ ⟪(Q X)₋, dX⟫ → 0` by dominated convergence
  obtain ⟨Φ, hΦ, hΦ_bdd, -, hΦ_le⟩ :=
    exists_isStronglyPredictable_norm_comp_leftStep_le hX.stronglyAdapted hX.isCadlag
  have hXl (N : ℕ) (s : ι) (ω : Ω) : leftLimProcess (XN N) s ω = Q N (leftLimProcess X s ω) :=
    leftLimProcess_comp_apply (Q N).continuous ((hX.isCadlag ω).tendsto_nhdsLT s)
  have hJ : TendstoInMeasure P J atTop 0 := by
    have h := (hX.tendstoUcp_stochIntegral (B := innerSL ℝ) (V := 0) (Φ := Φ)
      (fun N ↦ (hXN N).stronglyAdapted.isStronglyPredictable_leftLimProcess_of_isCadlag
        (hXN N).isCadlag) hΦ hΦ_bdd (fun N s ω ↦ ?_) fun s ω ↦ ?_).tendstoInMeasure t
    · refine h.congr_right ?_
      have hpred0 : IsStronglyPredictable 𝓕 (0 : ι → Ω → F) := isStronglyPredictable_const 𝓕 0
      filter_upwards [hX.stochIntegral_smul (B := innerSL ℝ) hpred0
        (fun ω t ↦ ⟨0, by rintro _ ⟨s, -, rfl⟩; simp⟩) 0] with ω hω
      have := hω t
      simp only [zero_smul] at this
      exact this
    · rw [hXl]
      exact (Submodule.norm_starProjection_apply_le _ _).trans (hΦ_le s ω)
    · simp_rw [hXl]
      rw [Pi.zero_apply, Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [Q, norm_orthogonal_starProjection_eq_infDist]
      exact hV' s ω
  -- conclusion
  have hpt (u : ι) : TendstoInMeasure P (fun N ω ↦ ‖XN N u ω‖ ^ 2) atTop 0 := by
    refine tendstoInMeasure_of_tendsto_ae (fun N ↦ ((((Q N).continuous.comp_stronglyMeasurable
      (hX.stronglyMeasurable u)).norm).pow 2).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    have h := (hV u ω).pow 2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
    simp only [XN, Q, Pi.zero_apply, norm_orthogonal_starProjection_eq_infDist]
    exact h
  have hJm (N : ℕ) : AEStronglyMeasurable (J N) P :=
    (stronglyMeasurable_stochIntegral hX.stronglyMeasurable t).aestronglyMeasurable
  have hm (u : ι) (N : ℕ) : AEStronglyMeasurable (fun ω ↦ ‖XN N u ω‖ ^ 2) P :=
    ((((Q N).continuous.comp_stronglyMeasurable (hX.stronglyMeasurable u)).norm).pow 2)
      |>.aestronglyMeasurable
  have h2J := hJ.comp₂ hJ hJm hJm (h := fun a _ ↦ 2 * a) (by fun_prop)
  have h := ((hpt t).sub' (hpt ⊥) (hm t) (hm ⊥)).sub' h2J (fun N ↦ (hm t N).sub (hm ⊥ N))
    fun N ↦ (hJm N).const_mul 2
  refine (h.congr_left fun N ↦ ?_).congr_right (ae_of_all _ fun ω ↦ by simp)
  filter_upwards [hIJ N] with ω hω
  simp only [semimartQuadVariation, XN, I, J] at hω ⊢
  rw [hω]

/-- **Almost sure decay of the defect**: for an increasing sequence of subspaces `V_N` approximating
the values and left values of `X`, almost surely `[X - P_{V_N} X]_T → 0` for all `T` in the dense
set. -/
lemma IsSemimartingale.ae_tendsto_semimartQuadVariation_orthogonal
    (hX : IsSemimartingale X 𝓕 P) {V : ℕ → Submodule ℝ F} [∀ N, (V N).HasOrthogonalProjection]
    (hV_mono : Monotone V)
    (hV : ∀ t ω, Tendsto (fun N ↦ Metric.infDist (X t ω) (V N)) atTop (𝓝 0))
    (hV' : ∀ t ω, Tendsto (fun N ↦ Metric.infDist (leftLimProcess X t ω) (V N)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ T ∈ denseSet ι, Tendsto (fun N ↦ semimartQuadVariation
      (fun t ω ↦ (V N)ᗮ.starProjection (X t ω)) 𝓕 P T ω) atTop (𝓝 0) := by
  refine (ae_ball_iff (denseSet_countable ι)).2 fun T _ ↦ ?_
  set k : ℕ → Ω → ℝ := fun N ↦ semimartQuadVariation
    (fun t ω ↦ (V N)ᗮ.starProjection (X t ω)) 𝓕 P T
  obtain ⟨ns, hns, h_sub⟩ :=
    (hX.tendstoInMeasure_semimartQuadVariation_orthogonal hV hV' T).exists_seq_tendsto_ae
  have h_anti : ∀ᵐ ω ∂P, ∀ N, k (N + 1) ω ≤ k N ω :=
    ae_all_iff.2 fun N ↦ hX.ae_semimartQuadVariation_orthogonal_le (hV_mono N.le_succ) T
  have h_nonneg : ∀ᵐ ω ∂P, ∀ N, 0 ≤ k N ω := ae_all_iff.2 fun N ↦
    ((hX.continuousLinearMap_comp (V N)ᗮ.starProjection).ae_semimartQuadVariation_nonneg).mono
      fun _ h ↦ h T
  filter_upwards [h_sub, h_anti, h_nonneg] with ω h_sub h_anti h_nonneg
  have h_anti' : Antitone (k · ω) := antitone_nat_of_succ_le h_anti
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.1 h_sub) ε hε
  refine ⟨ns m, fun N hN ↦ ?_⟩
  have h1 := hm m le_rfl
  rw [Real.dist_eq, Pi.zero_apply, sub_zero, abs_of_nonneg (h_nonneg _)] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h_nonneg N)]
  exact (h_anti' hN).trans_lt h1

end Defect

section FiniteRank

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {𝓕 : Filtration ι mΩ} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {X : ι → Ω → F} (V : Submodule ℝ F) [FiniteDimensional ℝ V]

/-- The tensor quadratic variation of `X` compressed to a finite-dimensional subspace `V`, as a
continuous linear form on the continuous bilinear forms on `F`:
`B ↦ ∑_{i,j} B (e_i, e_j) [⟪e_i, X⟫, ⟪e_j, X⟫]` for the standard orthonormal basis `(e_i)` of `V`.
It pairs `B` with the limit of the sums `∑_{d} B (P_V ΔX_d, P_V ΔX_d)`. -/
noncomputable def semimartTensorQuadVariationOn (X : ι → Ω → F) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω) : ι → Ω → BilinFormSpace F →L[ℝ] ℝ :=
  fun t ω ↦ ∑ i, ∑ j,
    semimartCovariation (fun s ω ↦ ⟪(stdOrthonormalBasis ℝ V i : F), X s ω⟫)
      (fun s ω ↦ ⟪(stdOrthonormalBasis ℝ V j : F), X s ω⟫) 𝓕 P t ω •
    BilinFormSpace.evalL (stdOrthonormalBasis ℝ V i : F) (stdOrthonormalBasis ℝ V j : F)

@[simp]
lemma semimartTensorQuadVariationOn_bot : semimartTensorQuadVariationOn V X 𝓕 P ⊥ = 0 := by
  ext ω : 1
  simp [semimartTensorQuadVariationOn, semimartCovariation_bot]

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] in
/-- The coordinates in an orthonormal basis of `V` compute a bilinear form on the projections on
`V`. -/
lemma sum_sum_evalL_mul_inner (B : BilinFormSpace F) (u v : F) :
    ∑ i, ∑ j, BilinFormSpace.evalL (stdOrthonormalBasis ℝ V i : F)
        (stdOrthonormalBasis ℝ V j : F) B
      * (⟪(stdOrthonormalBasis ℝ V i : F), u⟫ * ⟪(stdOrthonormalBasis ℝ V j : F), v⟫)
      = (BilinFormSpace.of F).symm B (V.starProjection u) (V.starProjection v) := by
  set e := stdOrthonormalBasis ℝ V
  rw [(stdOrthonormalBasis ℝ V).starProjection_eq_sum_rankOne]
  simp only [_root_.sum_apply, InnerProductSpace.rankOne_apply, map_sum, map_smul, smul_eq_mul,
    Finset.mul_sum, BilinFormSpace.evalL_apply, _root_.smul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] in
/-- Evaluation of a finite-rank partition sum at a bilinear form. -/
lemma sum_smul_evalL_apply {κ : Type*} (D : Finset κ) (z : κ → F) (B : BilinFormSpace F) :
    (∑ i, ∑ j, (∑ d ∈ D, ⟪(stdOrthonormalBasis ℝ V i : F), z d⟫
        * ⟪(stdOrthonormalBasis ℝ V j : F), z d⟫) •
        BilinFormSpace.evalL (stdOrthonormalBasis ℝ V i : F) (stdOrthonormalBasis ℝ V j : F)) B
      = ∑ d ∈ D, (BilinFormSpace.of F).symm B (V.starProjection (z d))
          (V.starProjection (z d)) := by
  rw [show ∑ d ∈ D, (BilinFormSpace.of F).symm B (V.starProjection (z d)) (V.starProjection (z d))
      = ∑ d ∈ D, ∑ i, ∑ j, BilinFormSpace.evalL (stdOrthonormalBasis ℝ V i : F)
        (stdOrthonormalBasis ℝ V j : F) B * (⟪(stdOrthonormalBasis ℝ V i : F), z d⟫
          * ⟪(stdOrthonormalBasis ℝ V j : F), z d⟫) from
    Finset.sum_congr rfl fun d _ ↦ (sum_sum_evalL_mul_inner V B (z d) (z d)).symm]
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]; enter [2, i]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun d _ ↦ ?_
  ring

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [FiniteDimensional ℝ V] in
/-- **Comparison of two compressions of bilinear forms**: for `V ≤ W` and bilinear forms `B d` of
norm at most `C`, the sums of `B d (P_W z_d, P_W z_d) - B d (P_V z_d, P_V z_d)` are at most
`C (2 √(∑ ‖z_d‖²) √(∑ ‖z_d - P_V z_d‖²) + ∑ ‖z_d - P_V z_d‖²)`. -/
lemma abs_sum_sub_apply_starProjection_le [V.HasOrthogonalProjection] {W : Submodule ℝ F}
    [W.HasOrthogonalProjection] (hVW : V ≤ W) {κ : Type*} (D : Finset κ)
    (B : κ → F →L[ℝ] F →L[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C) (hB : ∀ d ∈ D, ‖B d‖ ≤ C) (z : κ → F) :
    |∑ d ∈ D, (B d (W.starProjection (z d)) (W.starProjection (z d))
        - B d (V.starProjection (z d)) (V.starProjection (z d)))|
      ≤ C * (2 * (√(∑ d ∈ D, ‖z d‖ ^ 2) * √(∑ d ∈ D, ‖Vᗮ.starProjection (z d)‖ ^ 2))
        + ∑ d ∈ D, ‖Vᗮ.starProjection (z d)‖ ^ 2) := by
  have h_term (B : F →L[ℝ] F →L[ℝ] ℝ) (x : F) : |B (W.starProjection x) (W.starProjection x)
      - B (V.starProjection x) (V.starProjection x)|
      ≤ ‖B‖ * (2 * (‖x‖ * ‖Vᗮ.starProjection x‖) + ‖Vᗮ.starProjection x‖ ^ 2) := by
    set a := V.starProjection x
    set r := W.starProjection x - a
    have ha : ‖a‖ ≤ ‖x‖ := V.norm_starProjection_apply_le x
    have hr : ‖r‖ ≤ ‖Vᗮ.starProjection x‖ := by
      rw [norm_orthogonal_starProjection_eq_infDist, ← V.dist_starProjection_eq_infDist,
        dist_eq_norm]
      exact norm_starProjection_sub_starProjection_le hVW x
    have hW : W.starProjection x = a + r := by simp [r]
    have key : B (a + r) (a + r) - B a a = B a r + B r a + B r r := by
      simp only [map_add, _root_.add_apply]
      ring
    rw [hW, key]
    have h1 := B.le_opNorm₂ a r
    have h2 := B.le_opNorm₂ r a
    have h3 := B.le_opNorm₂ r r
    have hB := norm_nonneg B
    calc |B a r + B r a + B r r| ≤ ‖B a r‖ + ‖B r a‖ + ‖B r r‖ := by
          simp only [Real.norm_eq_abs]
          exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ ‖B‖ * ‖a‖ * ‖r‖ + ‖B‖ * ‖r‖ * ‖a‖ + ‖B‖ * ‖r‖ * ‖r‖ := by gcongr
      _ ≤ ‖B‖ * ‖x‖ * ‖Vᗮ.starProjection x‖ + ‖B‖ * ‖Vᗮ.starProjection x‖ * ‖x‖
          + ‖B‖ * ‖Vᗮ.starProjection x‖ * ‖Vᗮ.starProjection x‖ := by gcongr
      _ = ‖B‖ * (2 * (‖x‖ * ‖Vᗮ.starProjection x‖) + ‖Vᗮ.starProjection x‖ ^ 2) := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun d hd ↦
    (h_term (B d) (z d)).trans (mul_le_mul_of_nonneg_right (hB d hd) (by positivity))).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  gcongr
  exact Real.sum_mul_le_sqrt_mul_sqrt D (fun d ↦ ‖z d‖) (fun d ↦ ‖Vᗮ.starProjection (z d)‖)

end FiniteRank

section FiniteRankConvergence

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {X : ι → Ω → F} (V : Submodule ℝ F) [FiniteDimensional ℝ V]

/-- The partition sums `∑_{i,j} (∑_d ⟪e_i, ΔX_d⟫ ⟪e_j, ΔX_d⟫) ev_{e_i, e_j}` converge in
probability to the compressed tensor quadratic variation `semimartTensorQuadVariationOn V X`. -/
lemma IsSemimartingale.tendstoInMeasure_sum_semimartTensorQuadVariationOn
    (hX : IsSemimartingale X 𝓕 P) (t : ι) :
    TendstoInMeasure P (fun n ω ↦ ∑ i, ∑ j, (∑ d ∈ partitionIic n t,
        ⟪(stdOrthonormalBasis ℝ V i : F), X d ω - X (leftStep (partitionIic n t) d) ω⟫
          * ⟪(stdOrthonormalBasis ℝ V j : F), X d ω - X (leftStep (partitionIic n t) d) ω⟫) •
        BilinFormSpace.evalL (stdOrthonormalBasis ℝ V i : F) (stdOrthonormalBasis ℝ V j : F))
      atTop (semimartTensorQuadVariationOn V X 𝓕 P t) := by
  set e := stdOrthonormalBasis ℝ V
  have hXc (i : Fin (Module.finrank ℝ V)) :
      IsSemimartingale (fun s ω ↦ ⟪(e i : F), X s ω⟫) 𝓕 P :=
    hX.continuousLinearMap_comp (innerSL ℝ (e i : F))
  have hcm (i j : Fin (Module.finrank ℝ V)) (n : ℕ) := hX.aestronglyMeasurable_sum_partitionIic
    (fun p ↦ ⟪(e i : F), p.2 - p.1⟫ * ⟪(e j : F), p.2 - p.1⟫) (by fun_prop) n t
  have hc (i j : Fin (Module.finrank ℝ V)) : TendstoInMeasure P (fun n ω ↦
      ∑ d ∈ partitionIic n t, ⟪(e i : F), X d ω - X (leftStep (partitionIic n t) d) ω⟫
        * ⟪(e j : F), X d ω - X (leftStep (partitionIic n t) d) ω⟫) atTop
      (semimartCovariation (fun s ω ↦ ⟪(e i : F), X s ω⟫) (fun s ω ↦ ⟪(e j : F), X s ω⟫)
        𝓕 P t) := by
    refine ((hXc i).tendstoInMeasure_sum_inner (hXc j) t).congr_left
      fun n ↦ ae_of_all _ fun ω ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [inner_sub_right, RCLike.inner_apply, conj_trivial]
    ring
  have hterm (i j : Fin (Module.finrank ℝ V)) := (hc i j).comp₂ (hc i j) (hcm i j) (hcm i j)
    (h := fun a _ ↦ a • BilinFormSpace.evalL (e i : F) (e j : F)) (by fun_prop)
  refine tendstoInMeasure_finsetSum _ (fun i _ ↦ tendstoInMeasure_finsetSum _
    (fun j _ ↦ hterm i j) fun j _ n ↦ (hcm i j n).smul_const _) fun i _ n ↦
    Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ (hcm i j n).smul_const _

/-- **Increments of the compressed tensor quadratic variations** (the Cauchy estimate): for `V ≤ W`
finite-dimensional and `s ≤ t` with `s` in the dense set, almost surely
`‖Δ_{s,t} (L^W - L^V)‖ ≤ 2 √(Δ_{s,t} [X] Δ_{s,t} [X - P_V X]) + Δ_{s,t} [X - P_V X]`. -/
lemma IsSemimartingale.ae_norm_sub_sub_semimartTensorQuadVariationOn_le
    (hX : IsSemimartingale X 𝓕 P) {W : Submodule ℝ F} [FiniteDimensional ℝ W] (hVW : V ≤ W)
    {s t : ι} (hs : s ∈ denseSet ι) (hst : s ≤ t) :
    ∀ᵐ ω ∂P, ‖(semimartTensorQuadVariationOn W X 𝓕 P t ω
          - semimartTensorQuadVariationOn V X 𝓕 P t ω)
        - (semimartTensorQuadVariationOn W X 𝓕 P s ω - semimartTensorQuadVariationOn V X 𝓕 P s ω)‖
      ≤ 2 * √((semimartQuadVariation X 𝓕 P t ω - semimartQuadVariation X 𝓕 P s ω)
          * (semimartQuadVariation (fun t ω ↦ Vᗮ.starProjection (X t ω)) 𝓕 P t ω
            - semimartQuadVariation (fun t ω ↦ Vᗮ.starProjection (X t ω)) 𝓕 P s ω))
        + (semimartQuadVariation (fun t ω ↦ Vᗮ.starProjection (X t ω)) 𝓕 P t ω
          - semimartQuadVariation (fun t ω ↦ Vᗮ.starProjection (X t ω)) 𝓕 P s ω) := by
  classical
  -- the partition sums
  set σ : (U : Submodule ℝ F) → [FiniteDimensional ℝ U] → ℕ → ι → Ω → BilinFormSpace F →L[ℝ] ℝ :=
    fun U _ n u ω ↦ ∑ i, ∑ j, (∑ d ∈ partitionIic n u,
      ⟪(stdOrthonormalBasis ℝ U i : F), X d ω - X (leftStep (partitionIic n u) d) ω⟫
        * ⟪(stdOrthonormalBasis ℝ U j : F), X d ω - X (leftStep (partitionIic n u) d) ω⟫) •
      BilinFormSpace.evalL (stdOrthonormalBasis ℝ U i : F) (stdOrthonormalBasis ℝ U j : F)
  have hσ (U : Submodule ℝ F) [FiniteDimensional ℝ U] (u : ι) :
      TendstoInMeasure P (σ U · u) atTop (semimartTensorQuadVariationOn U X 𝓕 P u) :=
    hX.tendstoInMeasure_sum_semimartTensorQuadVariationOn U u
  have hσm (U : Submodule ℝ F) [FiniteDimensional ℝ U] (n : ℕ) (u : ι) :
      AEStronglyMeasurable (σ U n u) P :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ Finset.aestronglyMeasurable_fun_sum _
      fun j _ ↦ (hX.aestronglyMeasurable_sum_partitionIic
        (fun p ↦ ⟪(stdOrthonormalBasis ℝ U i : F), p.2 - p.1⟫
          * ⟪(stdOrthonormalBasis ℝ U j : F), p.2 - p.1⟫) (by fun_prop) n u).smul_const _
  set Q : F →L[ℝ] F := Vᗮ.starProjection
  have hXQ : IsSemimartingale (fun t ω ↦ Q (X t ω)) 𝓕 P := hX.continuousLinearMap_comp Q
  have hS (u : ι) := hX.tendstoInMeasure_sum_sq u
  have hSQ (u : ι) := hXQ.tendstoInMeasure_sum_sq u
  have hSm (n : ℕ) (u : ι) := hX.aestronglyMeasurable_sum_partitionIic
    (fun p ↦ ‖p.2 - p.1‖ ^ 2) (by fun_prop) n u
  have hSQm (n : ℕ) (u : ι) := hX.aestronglyMeasurable_sum_partitionIic
    (fun p ↦ ‖Q p.2 - Q p.1‖ ^ 2) (by fun_prop) n u
  -- the two sides converge
  have hdiff (u : ι) := (hσ W u).sub' (hσ V u) (hσm W · u) (hσm V · u)
  have hdiffm (n : ℕ) (u : ι) := (hσm W n u).sub (hσm V n u)
  have hlhs := ((hdiff t).sub' (hdiff s) (hdiffm · t) (hdiffm · s)).comp₂
    ((hdiff t).sub' (hdiff s) (hdiffm · t) (hdiffm · s)) (fun n ↦ (hdiffm n t).sub (hdiffm n s))
    (fun n ↦ (hdiffm n t).sub (hdiffm n s)) (h := fun a _ ↦ ‖a‖) (by fun_prop)
  have hrhs := ((hS t).sub' (hS s) (hSm · t) (hSm · s)).comp₂
    ((hSQ t).sub' (hSQ s) (hSQm · t) (hSQm · s)) (fun n ↦ (hSm n t).sub (hSm n s))
    (fun n ↦ (hSQm n t).sub (hSQm n s)) (h := fun a b ↦ 2 * √(a * b) + b) (by fun_prop)
  refine hlhs.ae_le_of_eventually_le hrhs
    (fun n ↦ (((hdiffm n t).sub (hdiffm n s)).norm))
    (fun n ↦ ((Real.continuous_sqrt.comp_aestronglyMeasurable
      (((hSm n t).sub (hSm n s)).mul ((hSQm n t).sub (hSQm n s)))).const_mul 2).add
      ((hSQm n t).sub (hSQm n s))) ?_
  filter_upwards [eventually_mem_denseFinset hs] with n hn
  refine ae_of_all _ fun ω ↦ ?_
  -- the sums over the cells above `s`
  set D := (partitionIic n t).filter (fun d ↦ ¬ d ≤ s)
  set z : ι → F := fun d ↦ X d ω - X (leftStep (partitionIic n t) d) ω
  have hS_eq : ∑ d ∈ partitionIic n t, ‖X d ω - X (leftStep (partitionIic n t) d) ω‖ ^ 2
      - ∑ d ∈ partitionIic n s, ‖X d ω - X (leftStep (partitionIic n s) d) ω‖ ^ 2
      = ∑ d ∈ D, ‖z d‖ ^ 2 :=
    sum_partitionIic_sub_sum_partitionIic (fun a d ↦ ‖X d ω - X a ω‖ ^ 2) hn hst
  have hSQ_eq : ∑ d ∈ partitionIic n t, ‖Q (X d ω) - Q (X (leftStep (partitionIic n t) d) ω)‖ ^ 2
      - ∑ d ∈ partitionIic n s, ‖Q (X d ω) - Q (X (leftStep (partitionIic n s) d) ω)‖ ^ 2
      = ∑ d ∈ D, ‖Q (z d)‖ ^ 2 := by
    rw [sum_partitionIic_sub_sum_partitionIic (fun a d ↦ ‖Q (X d ω) - Q (X a ω)‖ ^ 2) hn hst]
    simp only [z, map_sub]
    rfl
  rw [hS_eq, hSQ_eq]
  have hC : 0 ≤ 2 * √((∑ d ∈ D, ‖z d‖ ^ 2) * ∑ d ∈ D, ‖Q (z d)‖ ^ 2)
      + ∑ d ∈ D, ‖Q (z d)‖ ^ 2 := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun B ↦ ?_
  have hφ : ((σ W n t ω - σ V n t ω) - (σ W n s ω - σ V n s ω)) B
      = ∑ d ∈ D, ((BilinFormSpace.of F).symm B (W.starProjection (z d)) (W.starProjection (z d))
        - (BilinFormSpace.of F).symm B (V.starProjection (z d)) (V.starProjection (z d))) := by
    simp only [σ, _root_.sub_apply, sum_smul_evalL_apply]
    rw [← sum_partitionIic_sub_sum_partitionIic (fun a d ↦
      (BilinFormSpace.of F).symm B (W.starProjection (X d ω - X a ω))
        (W.starProjection (X d ω - X a ω))
      - (BilinFormSpace.of F).symm B (V.starProjection (X d ω - X a ω))
        (V.starProjection (X d ω - X a ω))) hn hst]
    simp only [Finset.sum_sub_distrib]
  rw [hφ, Real.norm_eq_abs]
  refine (abs_sum_sub_apply_starProjection_le V hVW D (fun _ ↦ (BilinFormSpace.of F).symm B)
    (norm_nonneg ((BilinFormSpace.of F).symm B)) (fun _ _ ↦ le_rfl) z).trans_eq ?_
  rw [LinearIsometryEquiv.norm_map, Real.sqrt_mul (by positivity)]
  ring

/-- **Increments of the compressed tensor quadratic variation**: for `s ≤ t` with `s` in the dense
set, almost surely `‖L^V_t - L^V_s‖ ≤ [X]_t - [X]_s`. -/
lemma IsSemimartingale.ae_norm_sub_semimartTensorQuadVariationOn_le_of_mem_denseSet
    (hX : IsSemimartingale X 𝓕 P) {s t : ι} (hs : s ∈ denseSet ι) (hst : s ≤ t) :
    ∀ᵐ ω ∂P, ‖semimartTensorQuadVariationOn V X 𝓕 P t ω
        - semimartTensorQuadVariationOn V X 𝓕 P s ω‖
      ≤ semimartQuadVariation X 𝓕 P t ω - semimartQuadVariation X 𝓕 P s ω := by
  classical
  set σ : ℕ → ι → Ω → BilinFormSpace F →L[ℝ] ℝ := fun n u ω ↦ ∑ i, ∑ j, (∑ d ∈ partitionIic n u,
      ⟪(stdOrthonormalBasis ℝ V i : F), X d ω - X (leftStep (partitionIic n u) d) ω⟫
        * ⟪(stdOrthonormalBasis ℝ V j : F), X d ω - X (leftStep (partitionIic n u) d) ω⟫) •
      BilinFormSpace.evalL (stdOrthonormalBasis ℝ V i : F) (stdOrthonormalBasis ℝ V j : F)
  have hσ (u : ι) : TendstoInMeasure P (σ · u) atTop (semimartTensorQuadVariationOn V X 𝓕 P u) :=
    hX.tendstoInMeasure_sum_semimartTensorQuadVariationOn V u
  have hσm (n : ℕ) (u : ι) : AEStronglyMeasurable (σ n u) P :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ Finset.aestronglyMeasurable_fun_sum _
      fun j _ ↦ (hX.aestronglyMeasurable_sum_partitionIic
        (fun p ↦ ⟪(stdOrthonormalBasis ℝ V i : F), p.2 - p.1⟫
          * ⟪(stdOrthonormalBasis ℝ V j : F), p.2 - p.1⟫) (by fun_prop) n u).smul_const _
  have hS (u : ι) := hX.tendstoInMeasure_sum_sq u
  have hSm (n : ℕ) (u : ι) := hX.aestronglyMeasurable_sum_partitionIic
    (fun p ↦ ‖p.2 - p.1‖ ^ 2) (by fun_prop) n u
  have hdiff := (hσ t).sub' (hσ s) (hσm · t) (hσm · s)
  have hlhs := hdiff.comp₂ hdiff (fun n ↦ (hσm n t).sub (hσm n s))
    (fun n ↦ (hσm n t).sub (hσm n s)) (h := fun a _ ↦ ‖a‖) (by fun_prop)
  refine hlhs.ae_le_of_eventually_le ((hS t).sub' (hS s) (hSm · t) (hSm · s))
    (fun n ↦ ((hσm n t).sub (hσm n s)).norm) (fun n ↦ (hSm n t).sub (hSm n s)) ?_
  filter_upwards [eventually_mem_denseFinset hs] with n hn
  refine ae_of_all _ fun ω ↦ ?_
  set D := (partitionIic n t).filter (fun d ↦ ¬ d ≤ s)
  set z : ι → F := fun d ↦ X d ω - X (leftStep (partitionIic n t) d) ω
  have hS_eq : ∑ d ∈ partitionIic n t, ‖X d ω - X (leftStep (partitionIic n t) d) ω‖ ^ 2
      - ∑ d ∈ partitionIic n s, ‖X d ω - X (leftStep (partitionIic n s) d) ω‖ ^ 2
      = ∑ d ∈ D, ‖z d‖ ^ 2 :=
    sum_partitionIic_sub_sum_partitionIic (fun a d ↦ ‖X d ω - X a ω‖ ^ 2) hn hst
  rw [hS_eq]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun B ↦ ?_
  have hφ : (σ n t ω - σ n s ω) B = ∑ d ∈ D, (BilinFormSpace.of F).symm B
      (V.starProjection (z d)) (V.starProjection (z d)) := by
    simp only [σ, _root_.sub_apply, sum_smul_evalL_apply]
    exact sum_partitionIic_sub_sum_partitionIic (fun a d ↦ (BilinFormSpace.of F).symm B
      (V.starProjection (X d ω - X a ω)) (V.starProjection (X d ω - X a ω))) hn hst
  rw [hφ, Real.norm_eq_abs, mul_comm, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  have h1 := ((BilinFormSpace.of F).symm B).le_opNorm₂ (V.starProjection (z d))
    (V.starProjection (z d))
  have hP := V.norm_starProjection_apply_le (z d)
  rw [LinearIsometryEquiv.norm_map] at h1
  calc |(BilinFormSpace.of F).symm B (V.starProjection (z d)) (V.starProjection (z d))|
      ≤ ‖B‖ * ‖V.starProjection (z d)‖ * ‖V.starProjection (z d)‖ := by
        rw [← Real.norm_eq_abs]
        exact h1
    _ ≤ ‖B‖ * ‖z d‖ * ‖z d‖ := by gcongr
    _ = ‖B‖ * ‖z d‖ ^ 2 := by ring

/-- **Regularity of the compressed tensor quadratic variation**: almost surely, the path of `L^V`
is right-continuous, has locally bounded variation, and `‖L^V_t - L^V_s‖ ≤ [X]_t - [X]_s` for all
`s ≤ t`. -/
lemma IsSemimartingale.ae_locallyBoundedVariationOn_semimartTensorQuadVariationOn
    (hX : IsSemimartingale X 𝓕 P) :
    ∀ᵐ ω ∂P, IsRightContinuous (semimartTensorQuadVariationOn V X 𝓕 P · ω) ∧
      LocallyBoundedVariationOn (semimartTensorQuadVariationOn V X 𝓕 P · ω) Set.univ ∧
      ∀ s t, s ≤ t → ‖semimartTensorQuadVariationOn V X 𝓕 P t ω
          - semimartTensorQuadVariationOn V X 𝓕 P s ω‖
        ≤ semimartQuadVariation X 𝓕 P t ω - semimartQuadVariation X 𝓕 P s ω := by
  set e := stdOrthonormalBasis ℝ V
  have hXc (i : Fin (Module.finrank ℝ V)) :
      IsSemimartingale (fun s ω ↦ ⟪(e i : F), X s ω⟫) 𝓕 P :=
    hX.continuousLinearMap_comp (innerSL ℝ (e i : F))
  have h_rc : ∀ᵐ ω ∂P, ∀ i j, IsRightContinuous (semimartCovariation
      (fun s ω ↦ ⟪(e i : F), X s ω⟫) (fun s ω ↦ ⟪(e j : F), X s ω⟫) 𝓕 P · ω) :=
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      ((hXc i).ae_locallyBoundedVariationOn_semimartCovariation (hXc j)).mono fun _ h ↦ h.1
  have h_dense : ∀ᵐ ω ∂P, ∀ s ∈ denseSet ι, ∀ t ∈ denseSet ι, s ≤ t →
      ‖semimartTensorQuadVariationOn V X 𝓕 P t ω - semimartTensorQuadVariationOn V X 𝓕 P s ω‖
        ≤ semimartQuadVariation X 𝓕 P t ω - semimartQuadVariation X 𝓕 P s ω := by
    refine (ae_ball_iff (denseSet_countable ι)).2 fun s hs ↦
      (ae_ball_iff (denseSet_countable ι)).2 fun t _ ↦ ?_
    by_cases hst : s ≤ t
    · filter_upwards [hX.ae_norm_sub_semimartTensorQuadVariationOn_le_of_mem_denseSet V hs hst]
        with ω h _ using h
    · exact ae_of_all _ fun ω h ↦ absurd h hst
  filter_upwards [h_rc, h_dense, hX.ae_isCadlag_semimartQuadVariation,
    hX.ae_monotone_semimartQuadVariation] with ω hrc hd hc hm
  have hL_rc : IsRightContinuous (semimartTensorQuadVariationOn V X 𝓕 P · ω) := fun u ↦
    tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ (hrc i j u).smul_const _
  have h_all (s t : ι) (hst : s ≤ t) := norm_sub_le_of_forall_mem_denseSet hL_rc
    hc.isRightContinuous hd hst
  exact ⟨hL_rc, locallyBoundedVariationOn_of_norm_sub_le hm h_all, h_all⟩

/-- **Stieltjes integrals against the compressed tensor quadratic variation in coordinates**: for a
càdlàg process `Y` with values in the bilinear forms, almost surely
`∫_{(⊥, t]} Y₋ dL^V = ∑_{i,j} ∫_{(⊥, t]} Y₋ (e_i, e_j) d[⟪e_i, X⟫, ⟪e_j, X⟫]`. -/
lemma IsSemimartingale.ae_stieltjesIntegral_semimartTensorQuadVariationOn_eq_sum
    (hX : IsSemimartingale X 𝓕 P) {Y : ι → Ω → BilinFormSpace F}
    (hY_cadlag : ∀ ω, IsCadlag (Y · ω)) (t : ι) :
    ∀ᵐ ω ∂P, stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ) (fun s ↦ Y s ω - Δ (Y · ω) s)
        (semimartTensorQuadVariationOn V X 𝓕 P · ω) t
      = ∑ i, ∑ j, stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
        (fun s ↦ BilinFormSpace.evalL (stdOrthonormalBasis ℝ V i : F)
            (stdOrthonormalBasis ℝ V j : F) (Y s ω)
          - Δ (fun s ↦ BilinFormSpace.evalL (stdOrthonormalBasis ℝ V i : F)
            (stdOrthonormalBasis ℝ V j : F) (Y s ω)) s)
        (semimartCovariation (fun s ω ↦ ⟪(stdOrthonormalBasis ℝ V i : F), X s ω⟫)
          (fun s ω ↦ ⟪(stdOrthonormalBasis ℝ V j : F), X s ω⟫) 𝓕 P · ω) t := by
  classical
  set e := stdOrthonormalBasis ℝ V
  set c : Fin (Module.finrank ℝ V) → Fin (Module.finrank ℝ V) → ι → Ω → ℝ := fun i j ↦
    semimartCovariation (fun s ω ↦ ⟪(e i : F), X s ω⟫) (fun s ω ↦ ⟪(e j : F), X s ω⟫) 𝓕 P
  have hXc (i : Fin (Module.finrank ℝ V)) :
      IsSemimartingale (fun s ω ↦ ⟪(e i : F), X s ω⟫) 𝓕 P :=
    hX.continuousLinearMap_comp (innerSL ℝ (e i : F))
  have h_cov : ∀ᵐ ω ∂P, ∀ i j, IsRightContinuous (c i j · ω) ∧
      LocallyBoundedVariationOn (c i j · ω) Set.univ :=
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      (hXc i).ae_locallyBoundedVariationOn_semimartCovariation (hXc j)
  filter_upwards [hX.ae_locallyBoundedVariationOn_semimartTensorQuadVariationOn V, h_cov]
    with ω ⟨hrc, hbv, _⟩ h_cov
  have h_lhs := tendsto_sum_sub_leftStep_partitionIic_stieltjesIntegral
    (ContinuousLinearMap.apply ℝ ℝ) hbv hrc (hY_cadlag ω) t
  have h_rhs := tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦
    tendsto_sum_sub_leftStep_partitionIic_stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
      (h_cov i j).2 (h_cov i j).1
      ((hY_cadlag ω).continuous_comp (BilinFormSpace.evalL (e i : F) (e j : F)).continuous) t
  refine tendsto_nhds_unique h_lhs (h_rhs.congr fun n ↦ ?_)
  have h_term (a d : ι) : (ContinuousLinearMap.apply ℝ ℝ) (Y a ω)
      (semimartTensorQuadVariationOn V X 𝓕 P d ω - semimartTensorQuadVariationOn V X 𝓕 P a ω)
      = ∑ i, ∑ j, (ContinuousLinearMap.mul ℝ ℝ) (BilinFormSpace.evalL (e i : F) (e j : F) (Y a ω))
        (c i j d ω - c i j a ω) := by
    simp only [semimartTensorQuadVariationOn, ContinuousLinearMap.apply_apply, _root_.sub_apply,
      _root_.sum_apply, _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.mul_apply', c,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [h_term]
  conv_rhs => rw [Finset.sum_comm]; enter [2, i]; rw [Finset.sum_comm]
  rfl

/-- **Riemann sums against the compressed tensor quadratic variation**: for an adapted process `Y`
with càdlàg paths and values in the continuous bilinear forms on `F`, the sums
`∑_{d} Y_{d⁻} (P_V ΔX_d, P_V ΔX_d)` along the partitions `partitionIic n t` converge in probability
to the Lebesgue–Stieltjes integral `∫_{(⊥, t]} Y₋ dL^V`. -/
theorem IsSemimartingale.tendstoInMeasure_sum_apply_starProjection (hX : IsSemimartingale X 𝓕 P)
    {Y : ι → Ω → BilinFormSpace F} (hY : StronglyAdapted 𝓕 Y) (hY_cadlag : ∀ ω, IsCadlag (Y · ω))
    (t : ι) :
    TendstoInMeasure P (fun n ω ↦ ∑ d ∈ partitionIic n t,
        (BilinFormSpace.of F).symm (Y (leftStep (partitionIic n t) d) ω)
          (V.starProjection (X d ω - X (leftStep (partitionIic n t) d) ω))
          (V.starProjection (X d ω - X (leftStep (partitionIic n t) d) ω)))
      atTop (fun ω ↦ stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ)
        (fun s ↦ Y s ω - Δ (Y · ω) s) (semimartTensorQuadVariationOn V X 𝓕 P · ω) t) := by
  classical
  set e := stdOrthonormalBasis ℝ V
  have hY_sm (s : ι) : StronglyMeasurable (Y s) := (hY s).mono (𝓕.le s)
  have hXc (i : Fin (Module.finrank ℝ V)) :
      IsSemimartingale (fun s ω ↦ ⟪(e i : F), X s ω⟫) 𝓕 P :=
    hX.continuousLinearMap_comp (innerSL ℝ (e i : F))
  have hm (i j : Fin (Module.finrank ℝ V)) (n : ℕ) :
      AEStronglyMeasurable (fun ω ↦ ∑ d ∈ partitionIic n t,
        BilinFormSpace.evalL (e i : F) (e j : F) (Y (leftStep (partitionIic n t) d) ω)
          * ⟪⟪(e i : F), X d ω⟫ - ⟪(e i : F), X (leftStep (partitionIic n t) d) ω⟫,
            ⟪(e j : F), X d ω⟫ - ⟪(e j : F), X (leftStep (partitionIic n t) d) ω⟫⟫) P :=
    (Finset.stronglyMeasurable_fun_sum _ fun d _ ↦
      (((BilinFormSpace.evalL (e i : F) (e j : F)).continuous.comp_stronglyMeasurable
        (hY_sm _)).mul ((((hXc i).stronglyMeasurable d).sub
          ((hXc i).stronglyMeasurable _)).inner
        (((hXc j).stronglyMeasurable d).sub
          ((hXc j).stronglyMeasurable _))))).aestronglyMeasurable
  have h := tendstoInMeasure_finsetSum Finset.univ (fun i _ ↦
    tendstoInMeasure_finsetSum Finset.univ (fun j _ ↦
    (hXc i).tendstoInMeasure_sum_mul_inner (hXc j)
      (W := fun s ω ↦ BilinFormSpace.evalL (e i : F) (e j : F) (Y s ω))
      (fun s ↦ (BilinFormSpace.evalL (e i : F) (e j : F)).continuous.comp_stronglyMeasurable
        (hY s))
      (fun ω ↦ (hY_cadlag ω).continuous_comp
        (BilinFormSpace.evalL (e i : F) (e j : F)).continuous) t) fun j _ n ↦ hm i j n)
    fun i _ n ↦ Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ hm i j n
  refine (h.congr_left fun n ↦ ae_of_all _ fun ω ↦ ?_).congr_right
    ((hX.ae_stieltjesIntegral_semimartTensorQuadVariationOn_eq_sum V hY_cadlag t).mono
      fun _ h ↦ h.symm)
  simp_rw [← sum_sum_evalL_mul_inner V]
  conv_rhs => rw [Finset.sum_comm]; enter [2, i]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [inner_sub_right, RCLike.inner_apply, conj_trivial]
  ring

end FiniteRankConvergence

section TraceQuadVariation

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {𝓕 : Filtration ι mΩ} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {X : ι → Ω → F}

open Classical in
/-- An increasing sequence of finite-dimensional subspaces of `F` whose distances to all the values
and all the left values of `X` tend to `0`, if there is one (for instance if `X` is a
semimartingale, see `IsSemimartingale.approxSubspaces_spec`), and `⊥` otherwise. -/
noncomputable def approxSubspaces (X : ι → Ω → F) (N : ℕ) : Submodule ℝ F :=
  if h : ∃ V : ℕ → Submodule ℝ F, Monotone V ∧ (∀ N, FiniteDimensional ℝ (V N)) ∧
      (∀ t ω, Tendsto (fun N ↦ Metric.infDist (X t ω) (V N)) atTop (𝓝 0)) ∧
      ∀ t ω, Tendsto (fun N ↦ Metric.infDist (leftLimProcess X t ω) (V N)) atTop (𝓝 0)
    then h.choose N else ⊥

instance (X : ι → Ω → F) (N : ℕ) : FiniteDimensional ℝ (approxSubspaces X N) := by
  by_cases h : ∃ V : ℕ → Submodule ℝ F, Monotone V ∧ (∀ N, FiniteDimensional ℝ (V N)) ∧
      (∀ t ω, Tendsto (fun N ↦ Metric.infDist (X t ω) (V N)) atTop (𝓝 0)) ∧
      ∀ t ω, Tendsto (fun N ↦ Metric.infDist (leftLimProcess X t ω) (V N)) atTop (𝓝 0)
  · rw [approxSubspaces, dite_eq_left h]
    exact h.choose_spec.2.1 N
  · rw [approxSubspaces, dite_eq_right h]
    infer_instance

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- For a semimartingale, `approxSubspaces X` is increasing and approximates all the values and
left values of `X`. -/
lemma IsSemimartingale.approxSubspaces_spec (hX : IsSemimartingale X 𝓕 P) :
    Monotone (approxSubspaces X) ∧
      (∀ t ω, Tendsto (fun N ↦ Metric.infDist (X t ω) (approxSubspaces X N)) atTop (𝓝 0)) ∧
      ∀ t ω, Tendsto (fun N ↦ Metric.infDist (leftLimProcess X t ω) (approxSubspaces X N))
        atTop (𝓝 0) := by
  have h := hX.exists_finiteDimensional_approx
  have h_eq : approxSubspaces X = h.choose := funext fun N ↦ dite_eq_left h
  rw [h_eq]
  exact ⟨h.choose_spec.1, h.choose_spec.2.2.1, h.choose_spec.2.2.2⟩

/-- **The trace-class tensor quadratic variation** `[[X]]` of a process `X` with values in a
Hilbert space `F`: a process with values in the continuous linear forms on the continuous bilinear
forms on `F`, defined as the pointwise limit of the compressions
`semimartTensorQuadVariationOn (approxSubspaces X N) X` of the tensor quadratic variation to
finite-dimensional subspaces. For a semimartingale, these converge almost surely, in variation on
compact intervals (see `IsSemimartingale.ae_tendsto_semimartTraceQuadVariation`), and `[[X]]`
pairs a bilinear form `B` with the limit in probability of the sums `∑_d B (ΔX_d, ΔX_d)`. -/
noncomputable def semimartTraceQuadVariation (X : ι → Ω → F) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω) : ι → Ω → BilinFormSpace F →L[ℝ] ℝ :=
  fun t ω ↦ limUnder atTop fun N ↦
    semimartTensorQuadVariationOn (approxSubspaces X N) X 𝓕 P t ω

@[simp]
lemma semimartTraceQuadVariation_bot : semimartTraceQuadVariation X 𝓕 P ⊥ = 0 := by
  ext ω : 1
  simp only [semimartTraceQuadVariation, semimartTensorQuadVariationOn_bot, Pi.zero_apply]
  exact tendsto_const_nhds.limUnder_eq

variable [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] [CompleteSpace F]

/-- **Construction of the trace-class tensor quadratic variation**: almost surely, the compressions
`L^N` of the tensor quadratic variation to the subspaces `approxSubspaces X N` converge to `[[X]]`
at every time and in variation on every interval `Iic t`, and
`‖[[X]]_t - [[X]]_s‖ ≤ [X]_t - [X]_s` for all `s ≤ t`. -/
theorem IsSemimartingale.ae_tendsto_semimartTraceQuadVariation (hX : IsSemimartingale X 𝓕 P) :
    ∀ᵐ ω ∂P, (∀ t, Tendsto (fun N ↦ semimartTensorQuadVariationOn (approxSubspaces X N) X 𝓕 P t ω)
        atTop (𝓝 (semimartTraceQuadVariation X 𝓕 P t ω))) ∧
      (∀ s t, s ≤ t → ‖semimartTraceQuadVariation X 𝓕 P t ω
          - semimartTraceQuadVariation X 𝓕 P s ω‖
        ≤ semimartQuadVariation X 𝓕 P t ω - semimartQuadVariation X 𝓕 P s ω) ∧
      ∀ t, Tendsto (fun N ↦ eVariationOn (fun u ↦ semimartTraceQuadVariation X 𝓕 P u ω
        - semimartTensorQuadVariationOn (approxSubspaces X N) X 𝓕 P u ω) (Set.Iic t))
        atTop (𝓝 0) := by
  obtain ⟨hV_mono, hV, hV'⟩ := hX.approxSubspaces_spec
  set V := approxSubspaces X
  set k : ℕ → ι → Ω → ℝ := fun N ↦ semimartQuadVariation
    (fun t ω ↦ (V N)ᗮ.starProjection (X t ω)) 𝓕 P
  have h_reg := ae_all_iff.2 fun N ↦
    hX.ae_locallyBoundedVariationOn_semimartTensorQuadVariationOn (V N)
  have h_cauchy : ∀ᵐ ω ∂P, ∀ N M, N ≤ M → ∀ s ∈ denseSet ι, ∀ t ∈ denseSet ι, s ≤ t →
      ‖(semimartTensorQuadVariationOn (V M) X 𝓕 P t ω
          - semimartTensorQuadVariationOn (V N) X 𝓕 P t ω)
        - (semimartTensorQuadVariationOn (V M) X 𝓕 P s ω
          - semimartTensorQuadVariationOn (V N) X 𝓕 P s ω)‖
      ≤ 2 * √((semimartQuadVariation X 𝓕 P t ω - semimartQuadVariation X 𝓕 P s ω)
          * (k N t ω - k N s ω)) + (k N t ω - k N s ω) := by
    refine ae_all_iff.2 fun N ↦ ae_all_iff.2 fun M ↦ ?_
    by_cases hNM : N ≤ M
    swap
    · exact ae_of_all _ fun ω h ↦ absurd h hNM
    simp only [hNM, true_implies]
    refine (ae_ball_iff (denseSet_countable ι)).2 fun s hs ↦
      (ae_ball_iff (denseSet_countable ι)).2 fun t _ ↦ ?_
    by_cases hst : s ≤ t
    · filter_upwards [hX.ae_norm_sub_sub_semimartTensorQuadVariationOn_le (V N) (W := V M)
        (hV_mono hNM) hs hst] with ω h _ using h
    · exact ae_of_all _ fun ω h ↦ absurd h hst
  have h_k : ∀ᵐ ω ∂P, ∀ N, IsCadlag (k N · ω) ∧ Monotone (k N · ω) := ae_all_iff.2 fun N ↦ by
    have hXN := hX.continuousLinearMap_comp (V N)ᗮ.starProjection
    filter_upwards [hXN.ae_isCadlag_semimartQuadVariation, hXN.ae_monotone_semimartQuadVariation]
      with ω h1 h2 using ⟨h1, h2⟩
  filter_upwards [h_reg, h_cauchy, h_k, hX.ae_isCadlag_semimartQuadVariation,
    hX.ae_monotone_semimartQuadVariation,
    hX.ae_tendsto_semimartQuadVariation_orthogonal hV_mono hV hV']
    with ω h_reg h_cauchy h_k hc hm h_lim
  have hℓ (N : ℕ) : ∀ t, ContinuousWithinAt (semimartTensorQuadVariationOn (V N) X 𝓕 P · ω)
      (Set.Ioi t) t := (h_reg N).1
  have hk_rc (N : ℕ) : IsRightContinuous (k N · ω) := (h_k N).1.isRightContinuous
  have hk0 (N : ℕ) : 0 ≤ k N ⊥ ω := by simp [k, semimartQuadVariation_bot]
  have hℓ0 (N : ℕ) : semimartTensorQuadVariationOn (V N) X 𝓕 P ⊥ ω = 0 := by simp
  have hlim (t : ι) : Tendsto (fun N ↦ semimartTensorQuadVariationOn (V N) X 𝓕 P t ω) atTop
      (𝓝 (semimartTraceQuadVariation X 𝓕 P t ω)) :=
    (cauchySeq_of_norm_sub_sub_le (ℓ := fun N u ↦ semimartTensorQuadVariationOn (V N) X 𝓕 P u ω)
      (h := (semimartQuadVariation X 𝓕 P · ω)) (k := fun N u ↦ k N u ω) hℓ hc.isRightContinuous
      hk_rc hm (fun N ↦ (h_k N).2) h_cauchy hℓ0 hk0 h_lim t).tendsto_limUnder
  exact ⟨hlim, fun s t hst ↦ norm_sub_le_of_tendsto hlim (fun N ↦ (h_reg N).2.2) hst,
    fun t ↦ tendsto_eVariationOn_sub_of_norm_sub_sub_le hlim hℓ hc.isRightContinuous hk_rc hm
      (fun N ↦ (h_k N).2) h_cauchy hk0 h_lim t⟩

/-- **Regularity of the trace-class tensor quadratic variation**: almost surely, the path of `[[X]]`
is right-continuous and has locally bounded variation. -/
theorem IsSemimartingale.ae_locallyBoundedVariationOn_semimartTraceQuadVariation
    (hX : IsSemimartingale X 𝓕 P) :
    ∀ᵐ ω ∂P, IsRightContinuous (semimartTraceQuadVariation X 𝓕 P · ω) ∧
      LocallyBoundedVariationOn (semimartTraceQuadVariation X 𝓕 P · ω) Set.univ := by
  filter_upwards [hX.ae_tendsto_semimartTraceQuadVariation, hX.ae_isCadlag_semimartQuadVariation,
    hX.ae_monotone_semimartQuadVariation] with ω ⟨_, h, _⟩ hc hm
  exact ⟨isRightContinuous_of_norm_sub_le hc.isRightContinuous h,
    locallyBoundedVariationOn_of_norm_sub_le hm h⟩

/-- **Riemann sums against the trace-class tensor quadratic variation** (Métivier, 26.12): for a
semimartingale `X` with values in a Hilbert space `F` and an adapted process `Y` with càdlàg paths
and values in the continuous bilinear forms on `F`, the sums `∑_{d} Y_{d⁻} (ΔX_d, ΔX_d)` along the
partitions `partitionIic n t` converge in probability to the Lebesgue–Stieltjes integral
`∫_{(⊥, t]} Y₋ d[[X]]`. -/
theorem IsSemimartingale.tendstoInMeasure_sum_apply_semimartTraceQuadVariation
    (hX : IsSemimartingale X 𝓕 P) {Y : ι → Ω → BilinFormSpace F} (hY : StronglyAdapted 𝓕 Y)
    (hY_cadlag : ∀ ω, IsCadlag (Y · ω)) (t : ι) :
    TendstoInMeasure P (fun n ω ↦ ∑ d ∈ partitionIic n t,
        (BilinFormSpace.of F).symm (Y (leftStep (partitionIic n t) d) ω)
          (X d ω - X (leftStep (partitionIic n t) d) ω)
          (X d ω - X (leftStep (partitionIic n t) d) ω))
      atTop (fun ω ↦ stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ)
        (fun s ↦ Y s ω - Δ (Y · ω) s) (semimartTraceQuadVariation X 𝓕 P · ω) t) := by
  classical
  obtain ⟨hV_mono, hV, hV'⟩ := hX.approxSubspaces_spec
  set V := approxSubspaces X
  have hY_sm (s : ι) : StronglyMeasurable (Y s) := (hY s).mono (𝓕.le s)
  have hX_sm (s : ι) : StronglyMeasurable (X s) := hX.stronglyMeasurable s
  -- a measurable bound of `Y` on `[⊥, t]`
  obtain ⟨C, hC_meas, hC⟩ := exists_measurable_bound_of_isCadlag hY_sm hY_cadlag t
  have hCm : AEStronglyMeasurable C P := hC_meas.aestronglyMeasurable
  have hconst {φ : Ω → ℝ} (hφ : AEStronglyMeasurable φ P) :
      TendstoInMeasure P (fun _ : ℕ ↦ φ) atTop φ :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ hφ) (ae_of_all _ fun _ ↦ tendsto_const_nhds)
  have hsqrt {φ : Ω → ℝ} (hφ : AEStronglyMeasurable φ P) :
      AEStronglyMeasurable (fun ω ↦ √(φ ω)) P :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hφ
  -- the defect sums and their limits
  set Q : ℕ → F →L[ℝ] F := fun N ↦ (V N)ᗮ.starProjection
  have hXQ (N : ℕ) : IsSemimartingale (fun s ω ↦ Q N (X s ω)) 𝓕 P :=
    hX.continuousLinearMap_comp (Q N)
  set A : ℕ → Ω → ℝ := fun n ω ↦ ∑ d ∈ partitionIic n t,
    ‖X d ω - X (leftStep (partitionIic n t) d) ω‖ ^ 2
  set S : ℕ → ℕ → Ω → ℝ := fun N n ω ↦ ∑ d ∈ partitionIic n t,
    ‖Q N (X d ω) - Q N (X (leftStep (partitionIic n t) d) ω)‖ ^ 2
  set k : ℕ → Ω → ℝ := fun N ↦ semimartQuadVariation (fun s ω ↦ Q N (X s ω)) 𝓕 P t
  have hA : TendstoInMeasure P A atTop (semimartQuadVariation X 𝓕 P t) :=
    hX.tendstoInMeasure_sum_sq t
  have hS (N : ℕ) : TendstoInMeasure P (S N) atTop (k N) := (hXQ N).tendstoInMeasure_sum_sq t
  have hAm (n : ℕ) : AEStronglyMeasurable (A n) P :=
    hX.aestronglyMeasurable_sum_partitionIic (fun p ↦ ‖p.2 - p.1‖ ^ 2) (by fun_prop) n t
  have hSm (N n : ℕ) : AEStronglyMeasurable (S N n) P :=
    (hXQ N).aestronglyMeasurable_sum_partitionIic (fun p ↦ ‖p.2 - p.1‖ ^ 2) (by fun_prop) n t
  have hkm (N : ℕ) : AEStronglyMeasurable (k N) P :=
    (((hXQ N).stronglyAdapted_semimartQuadVariation t).mono (𝓕.le t)).aestronglyMeasurable
  have hQVm : AEStronglyMeasurable (semimartQuadVariation X 𝓕 P t) P :=
    ((hX.stronglyAdapted_semimartQuadVariation t).mono (𝓕.le t)).aestronglyMeasurable
  -- the error bound
  have he (N : ℕ) : TendstoInMeasure P
      (fun n ω ↦ C ω * (2 * (√(A n ω) * √(S N n ω)) + S N n ω)) atTop
      (fun ω ↦ C ω * (2 * (√(semimartQuadVariation X 𝓕 P t ω) * √(k N ω)) + k N ω)) :=
    (hconst hCm).comp₂ (hA.comp₂ (hS N) hAm (hSm N) (h := fun a b ↦ 2 * (√a * √b) + b)
      (by fun_prop)) (fun _ ↦ hCm)
      (fun n ↦ (((hsqrt (hAm n)).mul (hsqrt (hSm N n))).const_mul 2).add (hSm N n))
      (h := fun c z ↦ c * z) (by fun_prop)
  have he' : TendstoInMeasure P
      (fun N ω ↦ C ω * (2 * (√(semimartQuadVariation X 𝓕 P t ω) * √(k N ω)) + k N ω)) atTop 0 :=
    ((hconst hCm).comp₂ ((hconst hQVm).comp₂
      (hX.tendstoInMeasure_semimartQuadVariation_orthogonal hV hV' t) (fun _ ↦ hQVm) hkm
      (h := fun a b ↦ 2 * (√a * √b) + b) (by fun_prop)) (fun _ ↦ hCm)
      (fun N ↦ (((hsqrt hQVm).mul (hsqrt (hkm N))).const_mul 2).add (hkm N))
      (h := fun c z ↦ c * z) (by fun_prop)).congr_right (ae_of_all _ fun ω ↦ by simp)
  set f' : ℕ → ℕ → Ω → ℝ := fun N n ω ↦ ∑ d ∈ partitionIic n t,
    (BilinFormSpace.of F).symm (Y (leftStep (partitionIic n t) d) ω)
      ((V N).starProjection (X d ω - X (leftStep (partitionIic n t) d) ω))
      ((V N).starProjection (X d ω - X (leftStep (partitionIic n t) d) ω))
  -- the finite-rank sums converge to the integrals against the compressions
  have hf' (N : ℕ) := hX.tendstoInMeasure_sum_apply_starProjection (V N) hY hY_cadlag t
  have hf'm (N n : ℕ) : AEStronglyMeasurable (f' N n) P := by
    have hcont : Continuous fun p : BilinFormSpace F × F ↦
        (BilinFormSpace.of F).symm p.1 ((V N).starProjection p.2) ((V N).starProjection p.2) :=
      ((((BilinFormSpace.of F).symm.continuous.comp continuous_fst).clm_apply
        ((V N).starProjection.continuous.comp continuous_snd)).clm_apply
        ((V N).starProjection.continuous.comp continuous_snd))
    exact (Finset.stronglyMeasurable_fun_sum _ fun d _ ↦ hcont.comp_stronglyMeasurable
      ((hY_sm _).prodMk ((hX_sm d).sub (hX_sm _)))).aestronglyMeasurable
  -- the integrals against the compressions converge to the integral against `[[X]]`
  have hg' : TendstoInMeasure P (fun N ω ↦ stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ)
      (fun s ↦ Y s ω - Δ (Y · ω) s) (semimartTensorQuadVariationOn (V N) X 𝓕 P · ω) t) atTop
      (fun ω ↦ stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ)
        (fun s ↦ Y s ω - Δ (Y · ω) s) (semimartTraceQuadVariation X 𝓕 P · ω) t) := by
    refine tendstoInMeasure_of_tendsto_ae (fun N ↦ (hf' N).aestronglyMeasurable (hf'm N)) ?_
    filter_upwards [ae_all_iff.2 fun N ↦
        hX.ae_locallyBoundedVariationOn_semimartTensorQuadVariationOn (V N),
      hX.ae_tendsto_semimartTraceQuadVariation,
      hX.ae_locallyBoundedVariationOn_semimartTraceQuadVariation] with ω h_reg h_lim h_regL
    exact tendsto_stieltjesIntegral_of_tendsto_eVariationOn (ContinuousLinearMap.apply ℝ ℝ)
      (fun N ↦ (h_reg N).2.1) (fun N ↦ (h_reg N).1) h_regL.2 h_regL.1 (hY_cadlag ω)
      (h_lim.2.2 t)
  -- the error of the finite-rank approximation
  have hle (N n : ℕ) : ∀ᵐ ω ∂P, ‖∑ d ∈ partitionIic n t,
      (BilinFormSpace.of F).symm (Y (leftStep (partitionIic n t) d) ω)
        (X d ω - X (leftStep (partitionIic n t) d) ω)
        (X d ω - X (leftStep (partitionIic n t) d) ω) - f' N n ω‖
      ≤ C ω * (2 * (√(A n ω) * √(S N n ω)) + S N n ω) := by
    refine ae_of_all _ fun ω ↦ ?_
    have hC0 : 0 ≤ C ω := (norm_nonneg _).trans (hC ω ⊥ bot_le)
    have h := abs_sum_sub_apply_starProjection_le (V N) (W := ⊤) le_top (partitionIic n t)
      (fun d ↦ (BilinFormSpace.of F).symm (Y (leftStep (partitionIic n t) d) ω)) hC0
      (fun d _ ↦ by
        rw [LinearIsometryEquiv.norm_map]
        exact hC ω _ (le_of_mem_partitionIic (leftStep_mem (bot_mem_partitionIic n t) d)))
      (fun d ↦ X d ω - X (leftStep (partitionIic n t) d) ω)
    simp only [Submodule.starProjection_top, ContinuousLinearMap.id_apply] at h
    rw [Real.norm_eq_abs, ← Finset.sum_sub_distrib]
    refine h.trans_eq ?_
    simp only [A, S, Q, map_sub]
  exact tendstoInMeasure_of_approx (f' := f')
    (e := fun N n ω ↦ C ω * (2 * (√(A n ω) * √(S N n ω)) + S N n ω))
    (e' := fun N ω ↦ C ω * (2 * (√(semimartQuadVariation X 𝓕 P t ω) * √(k N ω)) + k N ω))
    hf' hg' hle he he'


/-- **Riemann sums against the trace-class tensor quadratic variation**, for a fixed bilinear form
`β`: the sums `∑_{d} β (ΔX_d, ΔX_d)` along the partitions `partitionIic n t` converge in
probability to `⟨β, [[X]]_t⟩`. -/
theorem IsSemimartingale.tendstoInMeasure_sum_semimartTraceQuadVariation
    (hX : IsSemimartingale X 𝓕 P) (β : F →L[ℝ] F →L[ℝ] ℝ) (t : ι) :
    TendstoInMeasure P (fun n ω ↦ ∑ d ∈ partitionIic n t,
        β (X d ω - X (leftStep (partitionIic n t) d) ω)
          (X d ω - X (leftStep (partitionIic n t) d) ω))
      atTop (fun ω ↦ semimartTraceQuadVariation X 𝓕 P t ω (BilinFormSpace.of F β)) := by
  refine (hX.tendstoInMeasure_sum_apply_semimartTraceQuadVariation
    (stronglyAdapted_const 𝓕 (BilinFormSpace.of F β)) (fun _ ↦ IsCadlag.const) t).congr_right ?_
  filter_upwards [hX.ae_locallyBoundedVariationOn_semimartTraceQuadVariation] with ω ⟨hrc, hbv⟩
  simp only [jump_const, sub_zero]
  rw [stieltjesIntegral_const hbv hrc]
  simp

end TraceQuadVariation

end ProbabilityTheory
