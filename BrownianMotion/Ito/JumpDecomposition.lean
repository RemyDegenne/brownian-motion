/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Ito.QuadVariationMartingale
public import BrownianMotion.MartingaleStructure.PredictableJumpPart

/-!
# Compensated jumps at totally inaccessible times

Let `M` be a square-integrable martingale with values in a Hilbert space and `T` a totally
inaccessible time. The *compensated jump* of `M` at `T` is a purely discontinuous
square-integrable martingale `C` whose jumps are the jump `ΔM_T` of `M` at `T`, and `0` elsewhere:
it is `ΔM_T 1_{[[T, ∞[[}` minus its compensator, which is continuous. We obtain it
as the orthogonal projection of `M`, in the Hilbert space of square-integrable martingales, onto
the closure of the martingales of finite variation vanishing at `⊥` and jumping only on the graph
of `T`: a martingale orthogonal to them does not jump at `T`
(`IsSquareIntegrable.jumpAt_ae_eq_zero_of_isTotallyInaccessibleTime`).

## Main statements

* `ProbabilityTheory.IsSquareIntegrable.integral_inner_eq_zero_of_isPurelyDiscontinuous`: purely
  discontinuous square-integrable martingales which never jump at the same time are orthogonal.
* `ProbabilityTheory.IsSquareIntegrable.exists_compensatedJump`: the compensated jump of `M` at a
  totally inaccessible time.
* `ProbabilityTheory.IsSquareIntegrable.exists_hasSum_discontinuousPart`: the purely discontinuous
  part of `M` is the sum of its single jumps at predictable times and of its compensated jumps at
  totally inaccessible times, whose graphs cover the jumps of `M`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §19-20.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter VII.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ProbabilityTheory

variable {ι Ω F : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {M X Y : ι → Ω → F}

/-! ### Orthogonality of purely discontinuous martingales -/

section Orthogonality

/-- For a purely discontinuous square-integrable martingale `K`, `E‖K_t‖² = E ∑_{s ≤ t} ‖ΔK_s‖²`. -/
lemma IsSquareIntegrable.integral_sq_norm_eq_integral_jumpSqSum {K : ι → Ω → F}
    (hK : IsSquareIntegrable K 𝓕 P) (hK_pd : IsPurelyDiscontinuous K 𝓕 P) (t : ι) :
    Integrable (fun ω ↦ (jumpSqSum K t ω).toReal) P ∧
      ∫ ω, ‖K t ω‖ ^ 2 ∂P = ∫ ω, (jumpSqSum K t ω).toReal ∂P := by
  obtain ⟨h_int, h_eq⟩ := hK.integral_semimartQuadVariation t
  have h_ae := (hK.ae_semimartQuadVariation_eq_jumpSqSum_of_isPurelyDiscontinuous hK_pd).mono
    fun ω hω ↦ hω t
  have h_bot : ∫ ω, ‖K ⊥ ω‖ ^ 2 ∂P = 0 := integral_eq_zero_of_ae (by
    filter_upwards [hK_pd.ae_bot_eq_zero] with ω hω
    simp [hω])
  rw [h_bot, sub_zero] at h_eq
  exact ⟨h_int.congr h_ae, h_eq.symm.trans (integral_congr_ae h_ae)⟩

/-- **Purely discontinuous martingales without common jumps are orthogonal**: for purely
discontinuous square-integrable martingales `X` and `Y` which never jump at the same time,
`E⟪X_t, Y_t⟫ = 0` for every `t`. By polarization, from `E‖K_t‖² = E ∑_{s ≤ t} ‖ΔK_s‖²` for the
purely discontinuous martingales `K = X`, `Y` and `X + Y`. -/
theorem IsSquareIntegrable.integral_inner_eq_zero_of_isPurelyDiscontinuous
    (hX : IsSquareIntegrable X 𝓕 P) (hX_pd : IsPurelyDiscontinuous X 𝓕 P)
    (hY : IsSquareIntegrable Y 𝓕 P) (hY_pd : IsPurelyDiscontinuous Y 𝓕 P)
    (h_disj : ∀ᵐ ω ∂P, ∀ t, Δ (X · ω) t = 0 ∨ Δ (Y · ω) t = 0) (t : ι) :
    ∫ ω, ⟪X t ω, Y t ω⟫ ∂P = 0 := by
  obtain ⟨hjXY, eXY⟩ := (hX.add hY).integral_sq_norm_eq_integral_jumpSqSum (hX_pd.add hY_pd) t
  obtain ⟨hjX, eX⟩ := hX.integral_sq_norm_eq_integral_jumpSqSum hX_pd t
  obtain ⟨hjY, eY⟩ := hY.integral_sq_norm_eq_integral_jumpSqSum hY_pd t
  -- the squared jumps of `X + Y` are those of `X` plus those of `Y`
  have h_jump : ∀ᵐ ω ∂P, (jumpSqSum (X + Y) t ω).toReal
      = (jumpSqSum X t ω).toReal + (jumpSqSum Y t ω).toReal := by
    filter_upwards [h_disj, hX.ae_jumpSqSum_lt_top, hY.ae_jumpSqSum_lt_top] with ω hω hXf hYf
    rw [← ENNReal.toReal_add (hXf t).ne (hYf t).ne, jumpSqSum, jumpSqSum, jumpSqSum,
      ← tsum_add]
    congr 1
    refine tsum_congr fun s ↦ ?_
    rw [show ((X + Y) · ω) = (X · ω) + (Y · ω) from rfl,
      jump_add ((hX.cadlag ω).tendsto_nhdsLT s) ((hY.cadlag ω).tendsto_nhdsLT s)]
    rcases hω s with h | h <;> simp [h]
  -- polarization
  have hX2 := hX.integrable_sq t
  have hY2 := hY.integrable_sq t
  have hXY := integrable_inner hX hY t
  have h_sq : ∫ ω, ‖(X + Y) t ω‖ ^ 2 ∂P
      = ∫ ω, ‖X t ω‖ ^ 2 ∂P + 2 * ∫ ω, ⟪X t ω, Y t ω⟫ ∂P + ∫ ω, ‖Y t ω‖ ^ 2 ∂P := by
    simp_rw [Pi.add_apply, norm_add_sq_real]
    rw [integral_add (f := fun ω ↦ ‖X t ω‖ ^ 2 + 2 * ⟪X t ω, Y t ω⟫) (hX2.add (hXY.const_mul 2))
      hY2, integral_add (f := fun ω ↦ ‖X t ω‖ ^ 2) (g := fun ω ↦ 2 * ⟪X t ω, Y t ω⟫) hX2
      (hXY.const_mul 2), integral_const_mul]
  rw [eXY, integral_congr_ae h_jump, integral_add hjX hjY, ← eX, ← eY] at h_sq
  linarith

end Orthogonality

/-! ### The compensated jump at a totally inaccessible time -/

section CompensatedJump

/-- **The compensated jump at a totally inaccessible time**: for a square-integrable
martingale `M` with values in a Hilbert space and a totally inaccessible time `T`, there is a
purely discontinuous square-integrable martingale `C` whose jumps are the jump of `M` at `T` and
`0` elsewhere, with `E⟪M_∞, C_∞⟫ = E‖C_∞‖²`.

`C` is the orthogonal projection of `M` onto the closure of the square-integrable martingales of
finite variation vanishing at `⊥` and jumping only on the graph of `T`: the limits of such
martingales jump only on the graph of `T` and are purely discontinuous, and `M - C`, orthogonal to
them, does not jump at `T`. -/
theorem IsSquareIntegrable.exists_compensatedJump (hM : IsSquareIntegrable M 𝓕 P)
    {T : Ω → WithTop ι} (hT : IsTotallyInaccessibleTime 𝓕 T P) :
    ∃ C : ι → Ω → F, IsSquareIntegrable C 𝓕 P ∧ IsPurelyDiscontinuous C 𝓕 P ∧
      (∀ᵐ ω ∂P, ∀ t, Δ (C · ω) t = if T ω = t then Δ (M · ω) t else 0) ∧
      ∫ ω, ⟪𝓕.limitProcess M P ω, 𝓕.limitProcess C P ω⟫ ∂P
        = ∫ ω, ‖𝓕.limitProcess C P ω‖ ^ 2 ∂P := by
  classical
  -- the martingales of finite variation vanishing at `⊥` and jumping only on the graph of `T`
  let S : Submodule ℝ (SquareIntegrable F P 𝓕) :=
    { carrier := {X | ∃ C : ι → Ω → F, IsSquareIntegrable C 𝓕 P ∧ HasFiniteVariation C ∧
        (∀ᵐ ω ∂P, C ⊥ ω = 0) ∧ (∀ᵐ ω ∂P, ∀ t, Δ (C · ω) t ≠ 0 → T ω = t) ∧ X ≡ᵐ[P] C}
      add_mem' := by
        rintro X Y ⟨X', hX1, hX2, hX3, hX4, hX5⟩ ⟨Y', hY1, hY2, hY3, hY4, hY5⟩
        refine ⟨X' + Y', hX1.add hY1, hX2.add hY2, ?_, ?_, ?_⟩
        · filter_upwards [hX3, hY3] with ω h1 h2
          simp [h1, h2]
        · filter_upwards [hX4, hY4] with ω h1 h2 t ht
          rw [show ((X' + Y') · ω) = (X' · ω) + (Y' · ω) from rfl,
            jump_add ((hX1.cadlag ω).tendsto_nhdsLT t) ((hY1.cadlag ω).tendsto_nhdsLT t)] at ht
          by_contra hT
          have e1 : Δ (X' · ω) t = 0 := not_not.1 fun h ↦ hT (h1 t h)
          have e2 : Δ (Y' · ω) t = 0 := not_not.1 fun h ↦ hT (h2 t h)
          exact ht (by rw [e1, e2, add_zero])
        · grw [SquareIntegrable.coe_add, hX5, hY5]
      zero_mem' := ⟨0, .const, hasFiniteVariation_const 0, ae_of_all _ fun _ ↦ rfl,
        ae_of_all _ fun _ t h ↦ absurd jump_zero' h, SquareIntegrable.coe_zero F P 𝓕⟩
      smul_mem' := by
        rintro c X ⟨X', hX1, hX2, hX3, hX4, hX5⟩
        refine ⟨c • X', hX1.smul c, hX2.smul c, ?_, ?_, ?_⟩
        · filter_upwards [hX3] with ω h
          simp [h]
        · filter_upwards [hX4] with ω h t ht
          rw [show ((c • X') · ω) = fun s ↦ (c • ContinuousLinearMap.id ℝ F) (X' s ω) from rfl,
            ContinuousLinearMap.jump_comp _ ((hX1.cadlag ω).tendsto_nhdsLT t)] at ht
          by_contra hT
          have e : Δ (X' · ω) t = 0 := not_not.1 fun h' ↦ hT (h t h')
          exact ht (by rw [e, map_zero])
        · grw [SquareIntegrable.coe_smul X c, hX5] }
  set W := S.topologicalClosure with hW_def
  have : CompleteSpace W := S.isClosed_topologicalClosure.completeSpace_coe
  set Mh := SquareIntegrable.mk M hM.isAESquareIntegrable with hMh_def
  have hMh : (Mh : ι → Ω → F) ≡ᵐ[P] M := SquareIntegrable.mk_indist _
  set Ch := W.starProjection Mh with hCh_def
  have hCh_mem : Ch ∈ W := W.starProjection_apply_mem Mh
  have hC := Ch.isSquareIntegrable_coe
  -- the elements of `W` jump only on the graph of `T`
  have hCh_jump : ∀ᵐ ω ∂P, ∀ t : ι, T ω ≠ t → Δ (Ch · ω) t = 0 := by
    obtain ⟨X, hX_mem, hX_lim⟩ := mem_closure_iff_seq_limit.1
      (show Ch ∈ closure (S : Set (SquareIntegrable F P 𝓕)) from hCh_mem)
    have h_lim : Tendsto (fun n ↦ eLpNorm (𝓕.limitProcess (X n) P - 𝓕.limitProcess Ch P) 2 P)
        atTop (𝓝 0) := by
      simp_rw [tendsto_iff_eNorm_sub_tendsto_zero, SquareIntegrable.enorm_def] at hX_lim
      refine hX_lim.congr fun n ↦ ?_
      rw [eLpNorm_congr_ae <| 𝓕.limitProcess_congr (SquareIntegrable.coe_sub (X n) Ch),
        eLpNorm_congr_ae (IsAESquareIntegrable.limitProcess_sub ?_ ?_)]
      all_goals exact SquareIntegrable.isAESquareIntegrable_coe _
    obtain ⟨φ, -, hφ⟩ := exists_subsequence_ae_tendsto_uniformly
      (fun n ↦ (X n).isAESquareIntegrable_coe) Ch.isAESquareIntegrable_coe h_lim
    have hX_jump (n : ℕ) : ∀ᵐ ω ∂P, ∀ t : ι, T ω ≠ t → Δ (X n · ω) t = 0 := by
      obtain ⟨C, -, -, -, hC_jump, hXC⟩ := hX_mem n
      filter_upwards [hC_jump, hXC] with ω h1 h2 t ht
      rw [show (X n · ω) = (C · ω) from funext h2]
      exact not_not.1 fun h ↦ ht (h1 t h)
    filter_upwards [hφ, ae_all_iff.2 fun n ↦ hX_jump (φ n)] with ω h h_jump t ht
    exact jump_eq_zero_of_tendstoUniformly h
      (fun n ↦ ((X (φ n)).isSquareIntegrable_coe.cadlag ω).tendsto_nhdsLT t) fun n ↦ h_jump n t ht
  -- the elements of `W` are purely discontinuous
  have hW_le : W ≤ discontinuousSquareIntegrable F P 𝓕 := by
    refine Submodule.topologicalClosure_minimal _ (fun X hX ↦ ?_)
      (Submodule.isClosed_orthogonal _)
    obtain ⟨C, hC, hC_fv, hC_bot, -, hXC⟩ := hX
    have h_pd := hC.isPurelyDiscontinuous_of_hasFiniteVariation hC_fv hC_bot
    exact mem_discontinuousSquareIntegrable (h_pd.congr hXC.symm)
  have hC_pd : IsPurelyDiscontinuous (Ch : ι → Ω → F) 𝓕 P := by
    refine ⟨Ch.isAESquareIntegrable_coe, fun Z hZ hZ_jump ↦ ?_⟩
    have h := (Submodule.mem_orthogonal' _ _).1 (hW_le hCh_mem) _
      (hZ.mk_mem_continuousSquareIntegrable hZ_jump)
    rw [SquareIntegrable.inner_def] at h
    rw [← h]
    exact integral_congr_ae (by
      filter_upwards [𝓕.limitProcess_congr (SquareIntegrable.mk_indist hZ)] with ω hω
      rw [hω])
  -- `M - C` does not jump at `T`
  have h_orth (w : SquareIntegrable F P 𝓕) (hw : w ∈ W) : ⟪Mh - Ch, w⟫ = 0 :=
    W.starProjection_inner_eq_zero Mh w hw
  have hR := (Mh - Ch).isSquareIntegrable_coe
  have hR_T : jumpAt (Mh - Ch : SquareIntegrable F P 𝓕) T =ᵐ[P] 0 := by
    refine hR.jumpAt_ae_eq_zero_of_isTotallyInaccessibleTime hT fun C hC hC_fv hC_jump hC_bot t ↦
      ?_
    refine hR.integral_inner_eq_zero_of_forall_hasFiniteVariation
      (J := {p : ι × Ω | T p.2 = p.1}) (fun C' hC' hC'_fv hC'_jump hC'_bot ↦ ?_) hC hC_fv hC_jump
      hC_bot t
    have h_mem : SquareIntegrable.mk C' hC'.isAESquareIntegrable ∈ W :=
      S.le_topologicalClosure ⟨C', hC', hC'_fv, hC'_bot, hC'_jump,
        SquareIntegrable.mk_indist hC'.isAESquareIntegrable⟩
    have h := h_orth _ h_mem
    rw [SquareIntegrable.inner_def] at h
    rw [← h]
    exact integral_congr_ae (by
      filter_upwards [𝓕.limitProcess_congr (SquareIntegrable.mk_indist hC'.isAESquareIntegrable)]
        with ω hω
      rw [hω])
  -- the jumps of `C`
  refine ⟨Ch, hC, hC_pd, ?_, ?_⟩
  · filter_upwards [hCh_jump, hR_T, SquareIntegrable.coe_sub Mh Ch, hMh] with ω h1 h2 h3 h4 t
    split_ifs with ht
    · have h0 := h2
      rw [jumpAt_of_eq_coe ht, Pi.zero_apply, show ((Mh - Ch : SquareIntegrable F P 𝓕) · ω)
        = (M · ω) - (Ch · ω) from funext fun s ↦ by rw [h3 s]; simp only [Pi.sub_apply, h4 s],
        jump_sub ((hM.cadlag ω).tendsto_nhdsLT t) ((hC.cadlag ω).tendsto_nhdsLT t),
        sub_eq_zero] at h0
      exact h0.symm
    · exact h1 t ht
  · -- `⟪M, C⟫ = ‖C‖²`
    have h := h_orth Ch hCh_mem
    rw [inner_sub_left, sub_eq_zero, real_inner_self_eq_norm_sq, SquareIntegrable.inner_def,
      ← real_inner_self_eq_norm_sq, SquareIntegrable.inner_def] at h
    calc ∫ ω, ⟪𝓕.limitProcess M P ω, 𝓕.limitProcess Ch P ω⟫ ∂P
        = ∫ ω, ⟪𝓕.limitProcess Mh P ω, 𝓕.limitProcess Ch P ω⟫ ∂P :=
          integral_congr_ae (by filter_upwards [𝓕.limitProcess_congr hMh] with ω hω; rw [hω])
      _ = ∫ ω, ⟪𝓕.limitProcess Ch P ω, 𝓕.limitProcess Ch P ω⟫ ∂P := h
      _ = ∫ ω, ‖𝓕.limitProcess Ch P ω‖ ^ 2 ∂P :=
          integral_congr_ae (ae_of_all _ fun ω ↦ real_inner_self_eq_norm_sq _)

end CompensatedJump

/-! ### The decomposition of the purely discontinuous part -/

section Decomposition

variable [Approximable 𝓕 P]

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  [Approximable 𝓕 P] in
/-- A limit of a series of purely discontinuous square-integrable martingales is purely
discontinuous. -/
lemma tsum_mem_discontinuousSquareIntegrable {v : ℕ → SquareIntegrable F P 𝓕}
    (hv : ∀ n, v n ∈ discontinuousSquareIntegrable F P 𝓕) {w : SquareIntegrable F P 𝓕}
    (h : HasSum v w) :
    w ∈ discontinuousSquareIntegrable F P 𝓕 :=
  (Submodule.isClosed_orthogonal _).mem_of_tendsto h.tendsto_sum_nat
    (Eventually.of_forall fun _ ↦ Submodule.sum_mem _ fun n _ ↦ hv n)

/-- **Decomposition of the purely discontinuous part of a square-integrable martingale**: let `M`
be a square-integrable martingale with values in a Hilbert space. There are predictable times
`S n` and totally inaccessible times `T n` whose graphs cover the jumps of `M` and such that the
purely discontinuous part of `M` is the sum, converging in the Hilbert space of square-integrable
martingales, of the single jumps `ΔM_{S n} 1_{[[S n, ∞[[}` and of the compensated jumps `C n` of `M`
at the times `T n`: purely discontinuous square-integrable martingales jumping by `ΔM` on the graph
of `T n` and nowhere else (`IsSquareIntegrable.exists_compensatedJump`).

The difference between the purely discontinuous part and the sum is purely discontinuous and has
no jumps, hence vanishes. -/
theorem IsSquareIntegrable.exists_hasSum_discontinuousPart (hM : IsSquareIntegrable M 𝓕 P) :
    ∃ (S T : ℕ → Ω → WithTop ι) (J C : ℕ → SquareIntegrable F P 𝓕),
      (∀ n, IsPredictableTime 𝓕 (S n)) ∧ (∀ n, IsTotallyInaccessibleTime 𝓕 (T n) P) ∧
      (∀ n, (J n : ι → Ω → F) ≡ᵐ[P] singleJump (S n) (jumpAt M (S n))) ∧
      (∀ n, IsPurelyDiscontinuous (C n) 𝓕 P ∧
        ∀ᵐ ω ∂P, ∀ t, Δ (C n · ω) t = if T n ω = t then Δ (M · ω) t else 0) ∧
      HasSum (fun n ↦ J n + C n)
        (SquareIntegrable.mk (discontinuousPart M 𝓕 P)
          hM.isAESquareIntegrable.discontinuousPart) := by
  classical
  have hMa := hM.isAESquareIntegrable
  obtain ⟨S, T, hS, hT, hS_disj, hT_disj, hST, -, h_cover⟩ :=
    exists_isPredictableTime_isTotallyInaccessibleTime_jumpSet P hM.martingale.stronglyAdapted
      hM.cadlag
  set Mh := SquareIntegrable.mk M hMa with hMh_def
  have hMh : (Mh : ι → Ω → F) ≡ᵐ[P] M := SquareIntegrable.mk_indist _
  -- the single jumps at the predictable times
  have hξ (n : ℕ) := hM.isCenteredJump_jumpAt (hS n)
  set J : ℕ → SquareIntegrable F P 𝓕 := fun n ↦ (hξ n).toSquareIntegrable with hJ_def
  have hJ_sum : Summable J := hM.summable_toSquareIntegrable_jumpAt hS hS_disj
  -- the compensated jumps at the totally inaccessible times
  choose C hC hC_pd hC_jump hC_inner using fun n ↦ hM.exists_compensatedJump (hT n)
  set Ch : ℕ → SquareIntegrable F P 𝓕 :=
    fun n ↦ SquareIntegrable.mk (C n) (hC n).isAESquareIntegrable with hCh_def
  have hCh (n : ℕ) : (Ch n : ι → Ω → F) ≡ᵐ[P] C n := SquareIntegrable.mk_indist _
  have hC_jump' (n : ℕ) : ∀ᵐ ω ∂P, ∀ t : ι, T n ω ≠ t → Δ (C n · ω) t = 0 := by
    filter_upwards [hC_jump n] with ω hω t ht
    rw [hω t, ite_eq_right ht]
  have h_orth : Pairwise fun n m ↦ ⟪Ch n, Ch m⟫ = 0 := by
    intro n m hnm
    rw [SquareIntegrable.inner_def]
    have h_eq : ∫ ω, ⟪𝓕.limitProcess (Ch n) P ω, 𝓕.limitProcess (Ch m) P ω⟫ ∂P
        = ∫ ω, ⟪𝓕.limitProcess (C n) P ω, 𝓕.limitProcess (C m) P ω⟫ ∂P :=
      integral_congr_ae (by
        filter_upwards [𝓕.limitProcess_congr (hCh n), 𝓕.limitProcess_congr (hCh m)]
          with ω h1 h2
        rw [h1, h2])
    rw [h_eq]
    refine tendsto_nhds_unique ((hC n).tendsto_integral_inner (hC m)) ?_
    refine tendsto_const_nhds.congr fun t ↦ ?_
    refine ((hC n).integral_inner_eq_zero_of_isPurelyDiscontinuous (hC_pd n) (hC m) (hC_pd m)
      ?_ t).symm
    filter_upwards [hC_jump' n, hC_jump' m] with ω h1 h2 s
    by_cases hn : T n ω = s
    · exact .inr (h2 s fun hm ↦ WithTop.coe_ne_top
        (hn.symm.trans (eq_top_of_disjoint_stochGraph (hT_disj hnm) (hn.trans hm.symm))))
    · exact .inl (h1 s hn)
  have hCh_inner (n : ℕ) : ⟪Mh, Ch n⟫ = ‖Ch n‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, SquareIntegrable.inner_def, SquareIntegrable.inner_def]
    calc ∫ ω, ⟪𝓕.limitProcess Mh P ω, 𝓕.limitProcess (Ch n) P ω⟫ ∂P
        = ∫ ω, ⟪𝓕.limitProcess M P ω, 𝓕.limitProcess (C n) P ω⟫ ∂P :=
          integral_congr_ae (by
            filter_upwards [𝓕.limitProcess_congr hMh, 𝓕.limitProcess_congr (hCh n)]
              with ω h1 h2
            rw [h1, h2])
      _ = ∫ ω, ‖𝓕.limitProcess (C n) P ω‖ ^ 2 ∂P := hC_inner n
      _ = ∫ ω, ⟪𝓕.limitProcess (Ch n) P ω, 𝓕.limitProcess (Ch n) P ω⟫ ∂P :=
          integral_congr_ae (by
            filter_upwards [𝓕.limitProcess_congr (hCh n)] with ω h1
            rw [h1, real_inner_self_eq_norm_sq])
  have hCh_sum : Summable Ch := summable_of_pairwise_inner_eq_zero h_orth
    (summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
      fun k ↦ sum_norm_sq_le_of_inner_eq_norm_sq h_orth hCh_inner (Finset.range k))
  -- the jumps of the two series
  have hw₁ := ae_jump_tsum_toSquareIntegrable hξ hS_disj hJ_sum
  have hw₂ := ae_jump_of_hasSum hC hT_disj hC_jump' hCh_sum.hasSum
  set w₁ := ∑' n, J n
  set w₂ := ∑' n, Ch n
  -- the purely discontinuous part
  set Md := discontinuousPart M 𝓕 P
  set Mdh := SquareIntegrable.mk Md hMa.discontinuousPart
  have hMdh : (Mdh : ι → Ω → F) ≡ᵐ[P] Md := SquareIntegrable.mk_indist _
  have hMd_pd := isPurelyDiscontinuous_discontinuousPart hMa
  have hMc := isSquareIntegrable_continuousPart (X := M) (𝓕 := 𝓕) (P := P)
  -- `R = Mᵈ - w₁ - w₂` is purely discontinuous
  set R := Mdh - w₁ - w₂ with hR_def
  have hR_disc : R ∈ discontinuousSquareIntegrable F P 𝓕 := by
    refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
    · exact mem_discontinuousSquareIntegrable (hMd_pd.congr hMdh.symm)
    · refine tsum_mem_discontinuousSquareIntegrable (fun n ↦ ?_) hJ_sum.hasSum
      refine mem_discontinuousSquareIntegrable (IsPurelyDiscontinuous.congr ?_
        (hξ n).coe_toSquareIntegrable.symm)
      refine (hξ n).isSquareIntegrable.isPurelyDiscontinuous_of_hasFiniteVariation
        (hasFiniteVariation_singleJump _ _) ?_
      filter_upwards [(hξ n).ae_eq_zero_of_eq_bot] with ω hω
      by_cases h_bot : S n ω = ⊥
      · rw [singleJump_of_le (by rw [h_bot]; exact bot_le), hω h_bot]
      · exact singleJump_of_lt (by rw [WithTop.coe_bot]; exact bot_lt_iff_ne_bot.2 h_bot)
    · exact tsum_mem_discontinuousSquareIntegrable
        (fun n ↦ mem_discontinuousSquareIntegrable ((hC_pd n).congr (hCh n).symm))
        hCh_sum.hasSum
  -- `R` has no jumps
  have hR_jump : ∀ᵐ ω ∂P, ∀ t, Δ (R · ω) t = 0 := by
    have hR_eq : (R : ι → Ω → F) ≡ᵐ[P] fun t ω ↦ Md t ω - w₁ t ω - w₂ t ω := by
      filter_upwards [SquareIntegrable.coe_sub (Mdh - w₁) w₂, SquareIntegrable.coe_sub Mdh w₁,
        hMdh] with ω h1 h2 h3 t
      rw [h1 t]
      simp only [Pi.sub_apply]
      rw [h2 t]
      simp only [Pi.sub_apply]
      rw [h3 t]
    filter_upwards [hR_eq, hw₁, hw₂, ae_all_iff.2 hC_jump,
      ae_jump_continuousPart_eq_zero (𝓕 := 𝓕) (P := P) M] with ω hRω h₁ h₂ hCj hcj t
    have hMd_path : (Md · ω) = (M · ω) - (continuousPart M 𝓕 P · ω) := rfl
    have hMd_cadlag : IsCadlag (Md · ω) := (hM.cadlag ω).sub (hMc.cadlag ω)
    rw [show (R · ω) = (Md · ω) - (w₁ · ω) - (w₂ · ω) from funext hRω,
      jump_sub ((hMd_cadlag.sub (w₁.isSquareIntegrable_coe.cadlag ω)).tendsto_nhdsLT t)
        ((w₂.isSquareIntegrable_coe.cadlag ω).tendsto_nhdsLT t),
      jump_sub (hMd_cadlag.tendsto_nhdsLT t)
        ((w₁.isSquareIntegrable_coe.cadlag ω).tendsto_nhdsLT t),
      hMd_path, jump_sub ((hM.cadlag ω).tendsto_nhdsLT t) ((hMc.cadlag ω).tendsto_nhdsLT t),
      hcj t, sub_zero]
    by_cases hSt : ∃ n, S n ω = t
    · obtain ⟨n, hn⟩ := hSt
      have hTt (m : ℕ) : T m ω ≠ t := fun hm ↦ WithTop.coe_ne_top
        (hn.symm.trans (eq_top_of_disjoint_stochGraph (hST n m) (hn.trans hm.symm)))
      rw [h₁.1 n t hn, jumpAt_of_eq_coe hn, h₂.2 t hTt, sub_self, sub_zero]
    push Not at hSt
    rw [h₁.2 t hSt, sub_zero]
    by_cases hTt : ∃ n, T n ω = t
    · obtain ⟨n, hn⟩ := hTt
      rw [h₂.1 n t hn, hCj n t, ite_eq_left hn, sub_self]
    push Not at hTt
    rw [h₂.2 t hTt, sub_zero]
    by_contra h_ne
    rcases h_cover (show (t, ω) ∈ {p : ι × Ω | Δ (M · p.2) p.1 ≠ 0} from h_ne) with h | h
    · obtain ⟨n, hn⟩ := mem_iUnion.1 h
      exact hSt n (mem_stochGraph.1 hn).symm
    · obtain ⟨n, hn⟩ := mem_iUnion.1 h
      exact hTt n (mem_stochGraph.1 hn).symm
  have hR_cont : R ∈ continuousSquareIntegrable F P 𝓕 := mem_continuousSquareIntegrable hR_jump
  have hR_zero : R = 0 := inner_self_eq_zero.1 ((Submodule.mem_orthogonal' _ _).1 hR_disc R hR_cont)
  refine ⟨S, T, J, Ch, hS, hT, fun n ↦ (hξ n).coe_toSquareIntegrable, fun n ↦ ⟨(hC_pd n).congr
    (hCh n).symm, ?_⟩, ?_⟩
  · filter_upwards [hC_jump n, hCh n] with ω h1 h2 t
    rw [show (Ch n · ω) = (C n · ω) from funext h2, h1 t]
  · have h := hJ_sum.hasSum.add hCh_sum.hasSum
    rwa [show w₁ + w₂ = Mdh by rw [eq_comm, ← sub_eq_zero, ← sub_sub]; exact hR_zero] at h

end Decomposition

end ProbabilityTheory
