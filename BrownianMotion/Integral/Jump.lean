/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Integral.Induction
public import BrownianMotion.SquareIntegrable.IsometricIntegral
public import BrownianMotion.StochasticIntegral.ElementaryIntegralJump

/-! # Jumps of the stochastic integral

Let `X` be a process with càdlàg paths and `A` a control process of `X`. We prove that the
stochastic integral of an `X`-integrable process `V` has càdlàg paths and that its jumps are
`Δ (∫ B (V, dX))_t = B (V_t, Δ X_t)`, up to indistinguishability (Métivier, 24.3 (1°) and 26).
In particular the stochastic integral against a process without jumps has no jumps.

The jump convention is that of `Function.jump`: at a time `t` which covers some `s`, the jump is the
increment from `s` to `t`, so that the statements apply to discrete time as well.

## Main statements

* `ProbabilityTheory.ae_isCadlag_stochIntegral`: the stochastic integral against a càdlàg process
  has càdlàg paths, almost surely.
* `ProbabilityTheory.ae_jump_stochIntegral`: `Δ (∫ B (V, dX))_t = B (V_t, Δ X_t)` for all `t`,
  almost surely.
* `ProbabilityTheory.ae_jump_stochIntegral_eq_zero`: the stochastic integral against a process
  without jumps has no jumps.

## Implementation notes

The identity for the jumps holds for simple processes (`SimpleProcess.jump_integral`). It is
extended to all integrable processes by the monotone class principle
`ProbabilityTheory.IsControlIntegrable.induction`: the dominated convergence theorem gives a
subsequence of integrals converging uniformly on every interval `Iic T`, and the jumps at `t` of
uniformly convergent functions on `Iic t` converge (`tendsto_jump_of_tendstoUniformlyOn`).

We do not use the section theorem: the identity is proved for all `t` at once.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 24.3 and §26.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped ENNReal NNReal Topology

section JumpLimit

/-! ### Jumps of uniform limits -/

variable {T E : Type*} [ConditionallyCompleteLinearOrder T] [TopologicalSpace T] [OrderTopology T]
  [NormedAddCommGroup E] {f g : T → E} {t : T}

omit [OrderTopology T] in
-- TODO: move to `Mathlib/Topology/UniformSpace/UniformConvergence.lean`
/-- A uniform limit, on a neighborhood of `t` from the left, of functions which have a left limit
at `t` has a left limit at `t`. -/
lemma exists_tendsto_nhdsLT_of_tendstoUniformlyOn [CompleteSpace E] {κ : Type*} {p : Filter κ}
    [p.NeBot] {F : κ → T → E} {s : Set T} (hF : TendstoUniformlyOn F f p s)
    (hs : s ∈ 𝓝[<] t) (hF_lim : ∀ n, ∃ l, Tendsto (F n) (𝓝[<] t) (𝓝 l)) :
    ∃ l, Tendsto f (𝓝[<] t) (𝓝 l) := by
  rcases eq_or_neBot (𝓝[<] t) with h_bot | h_ne
  · exact ⟨f t, by rw [h_bot]; exact tendsto_bot⟩
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 hF (ε / 4) (by positivity)).exists
  obtain ⟨l, hl⟩ := hF_lim n
  refine ⟨f '' (s ∩ {x | dist (F n x) l < ε / 4}),
    image_mem_map (inter_mem hs (Metric.tendsto_nhds.1 hl (ε / 4) (by positivity))), ?_⟩
  rintro _ ⟨x, ⟨hxs, hx⟩, rfl⟩ _ ⟨y, ⟨hys, hy⟩, rfl⟩
  have h1 := hn x hxs
  have h2 : dist (F n x) l < ε / 4 := hx
  have h3 : dist (F n y) l < ε / 4 := hy
  have h4 := hn y hys
  rw [dist_comm] at h3 h4
  calc dist (f x) (f y) ≤ dist (f x) (F n x) + dist (F n x) l + dist l (f y) :=
        dist_triangle4 _ _ _ _
    _ ≤ dist (f x) (F n x) + dist (F n x) l + (dist l (F n y) + dist (F n y) (f y)) := by
        gcongr
        exact dist_triangle _ _ _
    _ < ε := by linarith

end JumpLimit

namespace ProbabilityTheory

open scoped SimpleProcess

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {A : ι → Ω → ℝ} {V : ι → Ω → E}

/-- The stochastic integral against a process with càdlàg paths has càdlàg paths, almost
surely. -/
theorem ae_isCadlag_stochIntegral [IsFiniteMeasure P] (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    (hX : ∀ t, StronglyMeasurable (X t)) (hV : IsStochIntegrable B V X 𝓕 P) :
    ∀ᵐ ω ∂P, IsCadlag (stochIntegral B V X 𝓕 P · ω) := by
  have hX_rc : ∀ ω, IsRightContinuous (X · ω) := fun ω ↦ (hX_cadlag ω).isRightContinuous
  obtain ⟨A, W, h⟩ := hV.exists_isApproxSeq
  have hA := h.isControlProcess
  filter_upwards [h.ae_tendstoUniformlyOn hX_rc hX, h.ae_tendsto hX_rc hX,
    h.ae_tendsto_stochIntegral hX_rc hX,
    ae_isRightContinuous_stochIntegral hX_rc hX ⟨A, hA, h.toIsControlIntegrable⟩]
    with ω h_unif h_lim h_lim' h_rc
  refine ⟨h_rc, fun t ↦ ?_⟩
  have h_eq : (stochIntegral B V X 𝓕 P · ω) =
      fun t ↦ (W 0 ●[B] X) t ω + ∑' j, ((W (j + 1) - W j) ●[B] X) t ω :=
    funext fun t ↦ tendsto_nhds_unique (h_lim' t) (h_lim t)
  rw [h_eq]
  obtain ⟨k, hk⟩ := exists_lt_controlTime hA.monotone hA.isRightContinuous h.lintegral_ne_top ω t
  refine exists_tendsto_nhdsLT_of_tendstoUniformlyOn (h_unif k) ?_
    fun n ↦ (W n).exists_tendsto_nhdsLT_integral ((hX_cadlag ω).tendsto_nhdsLT t)
  exact mem_of_superset self_mem_nhdsWithin fun s hs ↦ (WithTop.coe_lt_coe.2 hs).trans hk

/-- **Jumps of the stochastic integral** (Métivier, 24.3 (1°)): for a process `X` with càdlàg
paths and an `X`-integrable process `V`, almost surely, for all `t`,
`Δ (∫ B (V, dX))_t = B (V_t, Δ X_t)`. -/
theorem ae_jump_stochIntegral [IsFiniteMeasure P] (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    (hX : ∀ t, StronglyMeasurable (X t)) (hV : IsStochIntegrable B V X 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, Δ (stochIntegral B V X 𝓕 P · ω) t = B (V t ω) (Δ (X · ω) t) := by
  have hX_rc : ∀ ω, IsRightContinuous (X · ω) := fun ω ↦ (hX_cadlag ω).isRightContinuous
  obtain ⟨A, hA, hV⟩ := hV
  refine IsControlIntegrable.induction
    (p := fun V ↦ ∀ᵐ ω ∂P, ∀ t, Δ (stochIntegral B V X 𝓕 P · ω) t = B (V t ω) (Δ (X · ω) t))
    (fun W ↦ ?_) (fun V₁ V₂ h₁ h₂ hp₁ hp₂ ↦ ?_) (fun V' V Φ hV' hΦ h_le h_lim hp ↦ ?_) hV
  · filter_upwards [stochIntegral_simpleProcess hX_rc hX hA W] with ω hω t
    rw [show (stochIntegral B ⇑W X 𝓕 P · ω) = fun s ↦ (W ●[B] X) s ω from funext hω]
    exact W.jump_integral ((hX_cadlag ω).tendsto_nhdsLT t)
  · filter_upwards [stochIntegral_add hX_rc hX hA h₁ h₂, hp₁, hp₂,
      ae_isCadlag_stochIntegral hX_cadlag hX ⟨A, hA, h₁⟩,
      ae_isCadlag_stochIntegral hX_cadlag hX ⟨A, hA, h₂⟩] with ω hω h1 h2 hc1 hc2 t
    rw [show (stochIntegral B (V₁ + V₂) X 𝓕 P · ω) =
        (stochIntegral B V₁ X 𝓕 P · ω) + (stochIntegral B V₂ X 𝓕 P · ω) from funext hω,
      jump_add (hc1.tendsto_nhdsLT t) (hc2.tendsto_nhdsLT t), h1, h2]
    simp only [Pi.add_apply, map_add]
    rfl
  · obtain ⟨hV_int, hV'_int, φ, hφ, h_unif⟩ :=
      exists_subseq_tendstoUniformlyOn_stochIntegral hX_rc hX hA hV' hΦ h_le h_lim
    filter_upwards [h_unif, ae_all_iff.2 fun n ↦ hp (φ n),
      ae_all_iff.2 fun n ↦ ae_isCadlag_stochIntegral hX_cadlag hX ⟨A, hA, hV'_int (φ n)⟩,
      ae_isCadlag_stochIntegral hX_cadlag hX ⟨A, hA, hV_int⟩] with ω hu hpn hcn hc t
    have h1 := tendsto_jump_of_tendstoUniformlyOn (hu t)
      (Eventually.of_forall fun n ↦ (hcn n).tendsto_nhdsLT t) (hc.tendsto_nhdsLT t)
    have h2 : Tendsto (fun n ↦ B (V' (φ n) t ω) (Δ (X · ω) t)) atTop
        (𝓝 (B (V t ω) (Δ (X · ω) t))) :=
      ((B.flip (Δ (X · ω) t)).continuous.tendsto _).comp ((h_lim t ω).comp hφ.tendsto_atTop)
    simp_rw [hpn] at h1
    exact tendsto_nhds_unique h1 h2

/-- The stochastic integral against a càdlàg process without jumps has no jumps, almost surely. -/
theorem ae_jump_stochIntegral_eq_zero [IsFiniteMeasure P] (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    (hX : ∀ t, StronglyMeasurable (X t)) (hX_jump : ∀ ω t, Δ (X · ω) t = 0)
    (hV : IsStochIntegrable B V X 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, Δ (stochIntegral B V X 𝓕 P · ω) t = 0 := by
  filter_upwards [ae_jump_stochIntegral hX_cadlag hX hV] with ω hω t
  rw [hω, hX_jump, map_zero]

end ProbabilityTheory

section Examples

open ProbabilityTheory

variable {Ω E F G : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {B : E →L[ℝ] F →L[ℝ] G}

example {𝓕 : Filtration ℕ mΩ} {X : ℕ → Ω → F} {V : ℕ → Ω → E}
    (hX : ∀ t, StronglyMeasurable (X t)) (hV : IsStochIntegrable B V X 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ n, stochIntegral B V X 𝓕 P n ω - stochIntegral B V X 𝓕 P (n - 1) ω =
      B (V n ω) (X n ω - X (n - 1) ω) := by
  filter_upwards [ae_jump_stochIntegral (fun _ ↦ continuous_of_discreteTopology.isCadlag) hX hV]
    with ω hω n
  simpa using hω n

example {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → F} {V : ℝ≥0 → Ω → E}
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hV : IsStochIntegrable B V X 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, Δ (stochIntegral B V X 𝓕 P · ω) t = B (V t ω) (Δ (X · ω) t) :=
  ae_jump_stochIntegral hX_cadlag hX hV

end Examples
