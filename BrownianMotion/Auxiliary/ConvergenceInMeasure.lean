/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Convergence in probability -/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

lemma TendstoInMeasure.add {ι E : Type*} [NormedAddCommGroup E]
    {f g : ι → Ω → E} {l₁ l₂ : Ω → E} {u : Filter ι}
    (hf : TendstoInMeasure μ f u l₁) (hg : TendstoInMeasure μ g u l₂) :
    TendstoInMeasure μ (fun n ω ↦ f n ω + g n ω) u (fun ω ↦ l₁ ω + l₂ ω) := by
  unfold TendstoInMeasure at hf hg ⊢
  intro ε hε
  have hε' : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  specialize hf (ε / 2) hε'
  specialize hg (ε / 2) hε'
  simp only
  have h_subset1 i : {x | ε ≤ edist (f i x + g i x) (l₁ x + l₂ x)}
      ⊆ {x | ε ≤ edist (f i x) (l₁ x) + edist (g i x) (l₂ x)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact hx.trans (edist_add_add_le _ _ _ _)
  have h_subset2 i : {x | ε ≤ edist (f i x + g i x) (l₁ x + l₂ x)}
      ⊆ {x | ε / 2 ≤ edist (f i x) (l₁ x)} ∪ {x | ε / 2 ≤ edist (g i x) (l₂ x)} := by
    refine (h_subset1 i).trans fun x ↦ ?_
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    contrapose!
    intro ⟨h1, h2⟩
    conv_rhs => rw [← ENNReal.add_halves ε]
    gcongr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun i ↦ μ {x | ε / 2 ≤ edist (f i x) (l₁ x)} + μ {x | ε / 2 ≤ edist (g i x) (l₂ x)})
    ?_ (by positivity) ?_
  · rw [← add_zero (0 : ℝ≥0∞)]
    exact hf.add hg
  · intro i
    simp only
    grw [measure_mono (h_subset2 i)]
    exact measure_union_le _ _

/-- A sequence converges in measure to `g` if and only if the differences converge to `0` in
measure. -/
lemma tendstoInMeasure_iff_tendstoInMeasure_sub {ι E : Type*} [SeminormedAddCommGroup E]
    {u : Filter ι} {f : ι → Ω → E} {g : Ω → E} :
    TendstoInMeasure μ f u g ↔ TendstoInMeasure μ (fun n ω ↦ f n ω - g ω) u 0 := by
  simp only [tendstoInMeasure_iff_eNorm, Pi.zero_apply, sub_zero]

/-- A sequence dominated in absolute value by a sequence converging to `0` in measure converges to
`0` in measure. -/
lemma tendstoInMeasure_zero_of_abs_le {ι : Type*} {u : Filter ι} {f e : ι → Ω → ℝ}
    (he : TendstoInMeasure μ e u 0) (hle : ∀ n, ∀ᵐ ω ∂μ, |f n ω| ≤ e n ω) :
    TendstoInMeasure μ f u 0 := by
  rw [tendstoInMeasure_iff_eNorm] at he ⊢
  intro ε hε hε_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (he ε hε hε_top)
    (fun _ ↦ zero_le) fun n ↦ measure_mono_ae ?_
  filter_upwards [hle n] with ω hle hω
  simp only [Pi.zero_apply, sub_zero] at hω ⊢
  refine hω.trans (eNorm_le_iff_norm_le.2 ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact hle.trans (le_abs_self _)

open Filter Topology in
/-- **Convergence from a Lenglart-type bound**: if `x n ≤ c η + μ(η ≤ C n)` for every `η`, with
`c < ∞`, and `C n → 0` almost everywhere, then `x n → 0`. -/
lemma tendsto_of_forall_le_mul_add_measure [IsFiniteMeasure μ] {x : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hc : c ≠ ∞) {C : ℕ → Ω → ℝ≥0∞} (hx : ∀ n η, x n ≤ c * η + μ {ω | η ≤ C n ω})
    (hC_meas : ∀ n, Measurable (C n)) (hC : ∀ᵐ ω ∂μ, Tendsto (C · ω) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  -- a level `η > 0` with `c η < δ / 2`
  have h_cont : Tendsto (fun η : ℝ≥0∞ ↦ c * η) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun η : ℝ≥0∞ ↦ c * η) (𝓝 0) (𝓝 (c * 0)) :=
      ENNReal.Tendsto.const_mul tendsto_id (Or.inr hc)
    simpa using this.mono_left nhdsWithin_le_nhds
  obtain ⟨η, hη_lt, hη_pos⟩ :=
    ((h_cont.eventually (gt_mem_nhds hδ2)).and self_mem_nhdsWithin).exists
  -- `μ(η ≤ C n) → 0`
  set E : ℕ → Set Ω := fun n ↦ ⋃ m ≥ n, {ω | η ≤ C m ω} with hE_def
  have hE_anti : Antitone E := fun n n' hnn' ω hω ↦ by
    simp only [hE_def, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hω ⊢
    obtain ⟨m, hm, h⟩ := hω
    exact ⟨m, hnn'.trans hm, h⟩
  have hE_meas (n : ℕ) : MeasurableSet (E n) :=
    MeasurableSet.biUnion (Set.to_countable _) fun m _ ↦
      measurableSet_le measurable_const (hC_meas m)
  have hE_null : μ (⋂ n, E n) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hC)
    simp only [hE_def, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hω
    intro h
    obtain ⟨n, hn⟩ :=
      (h.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hη_pos.ne'))).exists_forall_of_atTop
    obtain ⟨m, hm, hmη⟩ := hω n
    exact absurd hmη (not_le.2 (hn m hm))
  have hE_lim : Tendsto (fun n ↦ μ (E n)) atTop (𝓝 0) := by
    rw [← hE_null]
    exact tendsto_measure_iInter_atTop (fun n ↦ (hE_meas n).nullMeasurableSet) hE_anti
      ⟨0, measure_ne_top μ _⟩
  filter_upwards [hE_lim.eventually (ge_mem_nhds hδ2)] with n hn
  calc x n ≤ c * η + μ {ω | η ≤ C n ω} := hx n η
    _ ≤ δ / 2 + δ / 2 := by
        gcongr
        refine (measure_mono fun ω hω ↦ ?_).trans hn
        simp only [hE_def, Set.mem_iUnion, exists_prop]
        exact ⟨n, le_rfl, hω⟩
    _ = δ := ENNReal.add_halves δ

open Filter in
/-- Passing to the limit in measure in an upper bound which does not depend on `n`. -/
lemma TendstoInMeasure.ae_le_of_forall_ae_le {f : ℕ → Ω → ℝ} {g h : Ω → ℝ}
    (hf : TendstoInMeasure μ f atTop g) (hle : ∀ n, ∀ᵐ ω ∂μ, f n ω ≤ h ω) :
    ∀ᵐ ω ∂μ, g ω ≤ h ω := by
  obtain ⟨ns, -, hns⟩ := hf.exists_seq_tendsto_ae
  filter_upwards [hns, ae_all_iff.2 hle] with ω h₁ h₂
  exact le_of_tendsto' h₁ fun k ↦ h₂ (ns k)

end MeasureTheory
