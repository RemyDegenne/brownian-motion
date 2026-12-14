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

open Filter Topology in
/-- If `f i ≤ g i` almost everywhere for all `i`, `f` tends to `f'` in measure and `g` tends to
`g'` in measure, then `f' ≤ g'` almost everywhere. -/
lemma TendstoInMeasure.ae_le {ι E : Type*} [PseudoEMetricSpace E] [Preorder E]
    [OrderClosedTopology E] {u : Filter ι} [u.NeBot] [u.IsCountablyGenerated] {f g : ι → Ω → E}
    {f' g' : Ω → E} (hf : TendstoInMeasure μ f u f') (hg : TendstoInMeasure μ g u g')
    (hfg : ∀ i, f i ≤ᵐ[μ] g i) :
    f' ≤ᵐ[μ] g' := by
  obtain ⟨ns, hns, hf_ae⟩ := hf.exists_seq_tendsto_ae'
  obtain ⟨φ, hφ, hg_ae⟩ := (hg.comp hns).exists_seq_tendsto_ae
  filter_upwards [hf_ae, hg_ae, ae_all_iff.2 fun n ↦ hfg (ns (φ n))] with x hfx hgx hle
  exact le_of_tendsto_of_tendsto' (hfx.comp hφ.tendsto_atTop) hgx hle

open Filter Topology in
/-- Countably many sequences converging in measure admit a common subsequence along which all of
them converge almost everywhere. -/
lemma exists_strictMono_forall_ae_tendsto_of_tendstoInMeasure {κ E : Type*} [Countable κ]
    [PseudoEMetricSpace E] {f : κ → ℕ → Ω → E} {g : κ → Ω → E}
    (h : ∀ k, TendstoInMeasure μ (f k) atTop (g k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂μ, ∀ k, Tendsto (fun n ↦ f k (φ n) ω) atTop (𝓝 (g k ω)) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact ⟨id, strictMono_id, ae_of_all _ fun ω k ↦ isEmptyElim k⟩
  obtain ⟨e, he⟩ := exists_surjective_nat κ
  -- Choose `φ` such that `μ {2⁻ⁿ ≤ edist (f (e k) (φ n)) (g (e k))} ≤ 2⁻ⁿ` for all `k ≤ n`.
  obtain ⟨φ, hφ, hφ_le⟩ : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, ∀ k ∈ Finset.range (n + 1),
      μ {ω | (2 : ℝ≥0∞)⁻¹ ^ n ≤ edist (f (e k) (φ n) ω) (g (e k) ω)} ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    refine extraction_forall_of_eventually (P := fun n m ↦ ∀ k ∈ Finset.range (n + 1),
      μ {ω | (2 : ℝ≥0∞)⁻¹ ^ n ≤ edist (f (e k) m ω) (g (e k) ω)} ≤ (2 : ℝ≥0∞)⁻¹ ^ n) fun n ↦ ?_
    rw [eventually_all_finset]
    intro k _
    have hk := h (e k) ((2 : ℝ≥0∞)⁻¹ ^ n) (ENNReal.pow_pos (by simp) _)
    exact hk.eventually_le_const (ENNReal.pow_pos (by simp) _)
  refine ⟨φ, hφ, ?_⟩
  rw [ae_all_iff]
  intro k
  obtain ⟨j, rfl⟩ := he k
  -- Borel-Cantelli for the sets shifted by `j`
  let s : ℕ → Set Ω := fun n ↦ {ω | (2 : ℝ≥0∞)⁻¹ ^ n ≤ edist (f (e j) (φ n) ω) (g (e j) ω)}
  have hs_le n : μ (s (n + j)) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    refine (hφ_le (n + j) j (by simp)).trans ?_
    rw [pow_add]
    exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le (by simp))
  have h_sum : ∑' n, μ (s (n + j)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hs_le)
    simpa only [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv] using ENNReal.ofNat_ne_top
  filter_upwards [ae_eventually_notMem h_sum] with ω hω
  rw [tendsto_iff_edist_tendsto_0]
  have h_pow : Tendsto (fun n : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_pow
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp hω
  filter_upwards [eventually_ge_atTop (N + j)] with n hn
  have hn' := hN (n - j) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hn'
  simpa [s] using le_of_not_ge hn'

end MeasureTheory
