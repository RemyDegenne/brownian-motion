/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.BichtelerDellacherie.Theorem
public import BrownianMotion.SemimartingaleIntegral.ChangeOfFiltration
public import BrownianMotion.SemimartingaleIntegral.MeminHilbert

/-!
# Completeness of the space of semimartingales in the Émery topology and Mémin's criterion

A sequence of semimartingales which is Cauchy in the Émery topology (`CauchyEmery`) converges in
the Émery topology to a semimartingale, for real or finite-dimensional values (Émery, Mémin). As a
consequence, a predictable process belongs to `L(X)` if and only if the integrals of its truncations
form a Cauchy sequence in the Émery topology (Mémin's criterion): `L(X)` is the largest class of
predictable processes to which the integral extends with dominated convergence in the Émery
topology.

## Main statements

* `ProbabilityTheory.CauchyEmery.exists_tendstoEmery`: completeness of the real semimartingales in
  the Émery topology, and `ProbabilityTheory.CauchyEmery.exists_tendstoEmery_of_finiteDimensional`
  for values in a finite-dimensional inner product space.
* `ProbabilityTheory.CauchyEmery.exists_tendstoEmery_of_dual`: for values in a separable Hilbert
  space, under the additional Cauchy condition for the integrands with values in the dual.
* `ProbabilityTheory.isGoodIntegrator_of_tendstoUcp`: the limit uniformly on compacts in
  probability of a Cauchy sequence for the integrals against a bilinear map `B` is a good
  integrator for `B`.
* `ProbabilityTheory.CauchyEmery.tendstoEmery_of_tendstoUcp`: in any Hilbert space, a Cauchy
  sequence in the Émery topology which converges uniformly on compacts in probability to a
  semimartingale converges to it in the Émery topology.
* `ProbabilityTheory.CauchyEmery.isSemimartingale_of_tendstoUcp`: for real processes, the limit
  uniformly on compacts in probability of a Cauchy sequence in the Émery topology is a
  semimartingale.
* `ProbabilityTheory.exists_tendstoUcp_of_cauchy`: completeness for the convergence uniformly on
  compacts in probability, for processes with càdlàg paths; and
  `ProbabilityTheory.isCadlag_of_tendstoUniformlyOn_Iic`: a limit of càdlàg functions, uniformly on
  every `Iic T`, is càdlàg.
* `ProbabilityTheory.SimpleProcess.tendstoUcp_integral`: the elementary integral is continuous for
  the convergence uniformly on compacts in probability of the integrators.
* `ProbabilityTheory.isSemimartIntegrable_iff_cauchyEmery`: **Mémin's criterion
  for vector integrands**: for `G` finite-dimensional, `V ∈ L(X)` if and only if the integrals of
  the truncations `V 1_{‖V‖ ≤ n}` form a Cauchy sequence in the Émery topology.
* `ProbabilityTheory.IsSemimartingale.isDecompositionIntegrable_iff_cauchyEmery`: Mémin's criterion
  for real integrands and real semimartingales, stated for the processes integrable for a
  decomposition, and `ProbabilityTheory.IsSemimartingale.isDecompositionIntegrable_of_cauchyEmery`
  for the hard direction.
* `ProbabilityTheory.isSemimartIntegrable_iff_cauchyEmery_of_finiteDimensional`:
  Mémin's criterion for real integrands and finite-dimensional semimartingales, and its version for
  `IsDecompositionIntegrable`,
  `IsSemimartingale.isDecompositionIntegrable_iff_cauchyEmery_of_finiteDimensional`.

## Implementation notes

The Cauchy sequence converges uniformly on compacts in probability to an adapted process `Z` with
càdlàg paths: the almost sure limit along a subsequence which is almost surely uniformly Cauchy on
compacts (`exists_subseq_ae_uniformCauchySeqOn`), and `0` on the null set where this fails. The
convergence of the whole sequence uses the continuity from below of the measure, which holds for
sets which are not measurable.

For real processes, `Z` is a good integrator: the elementary integrals of `Z - Y N` are limits of
those of `Y m - Y N`, small uniformly in the simple integrands bounded by `1` by the Cauchy
property.
By the Bichteler–Dellacherie theorem, `Z` is a semimartingale.

The convergence in the Émery topology is first proved for a fixed bounded predictable integrand
`K`: `∫ K dY n → ∫ K dZ` uniformly on compacts in probability. This holds for simple processes, is
stable under sums, and passes to bounded pointwise limits by dominated convergence, the Cauchy
property making the error uniform along the sequence; the monotone class principle
`IsControlIntegrable.induction_of_norm_le` concludes. The uniformity in `K` comes from the Cauchy
property again.

Mémin's criterion follows: if the integrals of the truncations form a Cauchy sequence, they
converge to a semimartingale, so that `V ∈ L(X)` by definition of `L(X)`
(`IsSemimartIntegrable.of_tendstoEmery`). For real integrands, `L(X)` is the class of the processes
integrable for a decomposition of `X`
(`IsSemimartingale.isSemimartIntegrable_iff_isDecompositionIntegrable`), which gives the criterion
for `IsDecompositionIntegrable`. Mémin's original proof estimates instead the integrals of the
truncations against the parts of a decomposition of `X`, with its large jumps removed; those
estimates are used for his closedness theorem (`BrownianMotion.SemimartingaleIntegral.Closedness`).

In infinite dimension completeness and Mémin's criterion fail for the Émery topology tested with
real integrands: for the trivial filtration, a real deterministic `X` with jumps `1 / n²` at times
`tₙ`, `B (v, x) = x v` and `V tₙ = n eₙ` for an orthonormal sequence `eₙ`, the integrals of the
truncations `∑_{k ≤ n} k⁻¹ eₖ 1_{t ≥ tₖ}` form a Cauchy sequence, but their limit has infinite
variation and is not a semimartingale. The Cauchy condition for the integrands with values in the
dual makes the limit a good integrator for the dual integrands, which characterizes the
semimartingales in a separable Hilbert space.

## References

* M. Émery, *Une topologie sur l'espace des semimartingales*, Séminaire de Probabilités XIII, 1979.
* J. Mémin, *Espaces de semi martingales et changement de probabilité*, Z. Wahrsch. Verw. Gebiete
  52, 1980.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Uniform limits of càdlàg functions -/

section Cadlag

variable {ι G : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [NormedAddCommGroup G]

/-- A limit of càdlàg functions, uniformly on every `Iic T`, is càdlàg. -/
lemma isCadlag_of_tendstoUniformlyOn_Iic [CompleteSpace G] {f : ℕ → ι → G} {g : ι → G}
    (hf : ∀ k, IsCadlag (f k)) (h : ∀ T, TendstoUniformlyOn f g atTop (Iic T)) :
    IsCadlag g where
  isRightContinuous x := by
    have h_nhds : ∃ T, Iic T ∈ 𝓝[≥] x := by
      by_cases hx : ∃ T, x < T
      · obtain ⟨T, hT⟩ := hx
        exact ⟨T, mem_nhdsWithin_of_mem_nhds
          (mem_of_superset (Iio_mem_nhds hT) Iio_subset_Iic_self)⟩
      · push Not at hx
        refine ⟨x, mem_of_superset univ_mem fun y _ ↦ hx y⟩
    obtain ⟨T, hT⟩ := h_nhds
    refine continuousWithinAt_Ioi_iff_Ici.2
      (continuousWithinAt_of_locally_uniform_approx_of_continuousWithinAt self_mem_Ici
        fun u hu ↦ ?_)
    obtain ⟨k, hk⟩ := (h T u hu).exists
    exact ⟨Iic T, hT, f k, continuousWithinAt_Ioi_iff_Ici.1 ((hf k).isRightContinuous x), hk⟩
  tendsto_nhdsLT x := by
    rcases (𝓝[<] x).eq_or_neBot with hbot | hne
    · exact ⟨0, by rw [hbot]; exact tendsto_bot⟩
    set L : ℕ → G := fun k ↦ ((hf k).tendsto_nhdsLT x).choose with hL_def
    have hL (k : ℕ) : Tendsto (f k) (𝓝[<] x) (𝓝 (L k)) := ((hf k).tendsto_nhdsLT x).choose_spec
    have hIic : Iic x ∈ 𝓝[<] x := mem_of_superset self_mem_nhdsWithin Iio_subset_Iic_self
    have hU : TendstoUniformlyOnFilter f g atTop (𝓝[<] x) :=
      (tendstoUniformlyOn_iff_tendstoUniformlyOnFilter.1 (h x)).mono_right
        (le_principal_iff.2 hIic)
    -- the left limits of the `f k` form a Cauchy sequence
    have hL_cauchy : CauchySeq L := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (Metric.tendstoUniformlyOn_iff.1 (h x) (ε / 3) (by positivity))
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h_le : ∀ᶠ y in 𝓝[<] x, dist (f m y) (f n y) ≤ 2 * (ε / 3) := by
        filter_upwards [hIic] with y hy
        have h₁ := hN m hm y hy
        have h₂ := hN n hn y hy
        rw [dist_comm] at h₁
        linarith [dist_triangle (f m y) (g y) (f n y)]
      have := le_of_tendsto ((hL m).dist (hL n)) h_le
      linarith
    obtain ⟨ℓ, hℓ⟩ := cauchySeq_tendsto_of_complete hL_cauchy
    exact ⟨ℓ, hU.tendsto_of_eventually_tendsto (Eventually.of_forall hL) hℓ⟩

end Cadlag

/-! ### Completeness for the convergence uniformly on compacts in probability -/

section Ucp

variable {ι Ω G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup G] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}

omit [MeasurableSpace ι] [BorelSpace ι] in
/-- **Completeness for the convergence uniformly on compacts in probability**: a sequence of
processes with càdlàg paths which is Cauchy for the convergence uniformly on compacts in
probability converges uniformly on compacts in probability to a process with càdlàg paths. The
limit is adapted if the processes are. -/
theorem exists_tendstoUcp_of_cauchy [CompleteSpace G] [SecondCountableTopology G]
    [𝓕.IsComplete P]
    {Y : ℕ → ι → Ω → G} (hY_cadlag : ∀ n ω, IsCadlag (Y n · ω))
    (hY_ad : ∀ n, StronglyAdapted 𝓕 (Y n))
    (h : ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε → Tendsto (fun p : ℕ × ℕ ↦
      P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T), ‖Y p.1 t ω - Y p.2 t ω‖ₑ}) atTop (𝓝 0)) :
    ∃ Z : ι → Ω → G, StronglyAdapted 𝓕 Z ∧ (∀ ω, IsCadlag (Z · ω)) ∧ TendstoUcp P Y Z := by
  classical
  obtain ⟨φ, hφ, h_ae⟩ := exists_subseq_ae_uniformCauchySeqOn (P := P) h
  set good : Ω → Prop := fun ω ↦ ∀ T, UniformCauchySeqOn (fun k t ↦ Y (φ k) t ω) atTop (Iic T)
  set Z : ι → Ω → G := fun t ω ↦
    if good ω then limUnder atTop (fun k ↦ Y (φ k) t ω) else 0 with hZ_def
  -- along the subsequence, `Z` is the uniform limit on every `Iic T`
  have hZ_lim (ω : Ω) (hω : good ω) (T : ι) :
      TendstoUniformlyOn (fun k t ↦ Y (φ k) t ω) (Z · ω) atTop (Iic T) := by
    refine (hω T).tendstoUniformlyOn_of_tendsto fun t ht ↦ ?_
    simp only [hZ_def, hω, ↓reduceIte]
    exact tendsto_nhds_limUnder
      (cauchySeq_tendsto_of_complete ((hω t).cauchySeq (Set.mem_Iic.2 le_rfl)))
  have hZ_cadlag (ω : Ω) : IsCadlag (Z · ω) := by
    by_cases hω : good ω
    · exact isCadlag_of_tendstoUniformlyOn_Iic (fun k ↦ hY_cadlag (φ k) ω) (hZ_lim ω hω)
    · simp only [hZ_def, hω, ↓reduceIte]
      exact IsCadlag.const
  -- the whole sequence converges
  have h_ucp : TendstoUcp P Y Z := by
    intro T ε hε
    -- it is enough to consider a finite `ε`
    wlog hε_top : ε ≠ ∞ generalizing ε
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (this 1 one_pos ENNReal.one_ne_top) (fun _ ↦ zero_le) fun n ↦ measure_mono fun ω hω ↦ ?_
      rw [not_ne_iff.1 hε_top] at hω
      exact (le_top : (1 : ℝ≥0∞) ≤ ⊤).trans (show (⊤ : ℝ≥0∞) ≤ _ from hω)
    have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
    have hε2_top : ε / 2 ≠ ∞ := ENNReal.div_ne_top hε_top two_ne_zero
    set A : ℕ → ℕ → Set Ω := fun n k ↦
      {ω | ε / 2 ≤ ⨆ (t : ι) (_ : t ≤ T), ‖Y n t ω - Y (φ k) t ω‖ₑ} with hA_def
    -- the event for `n` is contained in `liminf_k A n k`, up to a null set
    have h_sub (n : ℕ) : {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T), ‖Y n t ω - Z t ω‖ₑ}
        ⊆ {ω | ¬ good ω} ∪ ⋃ N, ⋂ k ≥ N, A n k := by
      intro ω hω
      by_cases hgood : good ω
      · refine Or.inr (mem_iUnion.2 ?_)
        have h_unif := Metric.tendstoUniformlyOn_iff.1 (hZ_lim ω hgood T) (ε / 2).toReal
          (ENNReal.toReal_pos hε2.ne' hε2_top)
        obtain ⟨N, hN⟩ := eventually_atTop.1 h_unif
        refine ⟨N, mem_iInter₂.2 fun k hk ↦ ?_⟩
        have h_close : ⨆ (t : ι) (_ : t ≤ T), ‖Y (φ k) t ω - Z t ω‖ₑ ≤ ε / 2 := by
          refine iSup₂_le fun t ht ↦ ?_
          have := (hN k hk t ht).le
          rw [dist_comm, dist_eq_norm] at this
          rw [← ofReal_norm, ← ENNReal.ofReal_toReal hε2_top]
          exact ENNReal.ofReal_le_ofReal this
        have h_tri : ⨆ (t : ι) (_ : t ≤ T), ‖Y n t ω - Z t ω‖ₑ
            ≤ (⨆ (t : ι) (_ : t ≤ T), ‖Y n t ω - Y (φ k) t ω‖ₑ)
              + ⨆ (t : ι) (_ : t ≤ T), ‖Y (φ k) t ω - Z t ω‖ₑ := by
          refine iSup₂_le fun t ht ↦ ?_
          calc ‖Y n t ω - Z t ω‖ₑ
              ≤ ‖Y n t ω - Y (φ k) t ω‖ₑ + ‖Y (φ k) t ω - Z t ω‖ₑ := by
                rw [← sub_add_sub_cancel (Y n t ω) (Y (φ k) t ω) (Z t ω)]
                exact eNorm_add_le _ _
            _ ≤ _ := add_le_add (le_iSup₂_of_le t ht le_rfl) (le_iSup₂_of_le t ht le_rfl)
        have h1 : ε / 2 + ε / 2 ≤ (⨆ (t : ι) (_ : t ≤ T), ‖Y n t ω - Y (φ k) t ω‖ₑ) + ε / 2 := by
          rw [ENNReal.add_halves]
          exact (show ε ≤ _ from hω).trans (h_tri.trans (add_le_add le_rfl h_close))
        exact (ENNReal.add_le_add_iff_right hε2_top).1 h1
      · exact Or.inl hgood
    have h_null : P {ω | ¬ good ω} = 0 := by
      rw [← ae_iff] at *
      exact h_ae
    -- the measure of `liminf_k A n k` is small for large `n`
    have h_lim := h T (ε / 2) hε2
    rw [ENNReal.tendsto_atTop_zero] at h_lim ⊢
    intro δ hδ
    obtain ⟨p₀, hp₀⟩ := h_lim δ hδ
    refine ⟨p₀.1 ⊔ p₀.2, fun n hn ↦ ?_⟩
    have hA_le (k : ℕ) (hk : p₀.1 ⊔ p₀.2 ≤ k) : P (A n k) ≤ δ := by
      refine hp₀ (n, φ k) ⟨?_, ?_⟩
      · exact le_sup_left.trans hn
      · exact le_sup_right.trans (hk.trans (hφ.id_le k))
    calc P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T), ‖Y n t ω - Z t ω‖ₑ}
        ≤ P ({ω | ¬ good ω} ∪ ⋃ N, ⋂ k ≥ N, A n k) := measure_mono (h_sub n)
      _ ≤ P {ω | ¬ good ω} + P (⋃ N, ⋂ k ≥ N, A n k) := measure_union_le _ _
      _ = ⨆ N, P (⋂ k ≥ N, A n k) := by
          rw [h_null, zero_add]
          refine Monotone.measure_iUnion fun N N' hNN' ω hω ↦ ?_
          exact mem_iInter₂.2 fun k hk ↦ mem_iInter₂.1 hω k (hNN'.trans hk)
      _ ≤ δ := by
          refine iSup_le fun N ↦ ?_
          set k := max N (p₀.1 ⊔ p₀.2)
          exact (measure_mono (iInter₂_subset k (le_max_left _ _))).trans
            (hA_le k (le_max_right _ _))
  exact ⟨Z, h_ucp.stronglyAdapted hY_ad, hZ_cadlag, h_ucp⟩

end Ucp

/-! ### Elementary integrals and the convergence uniformly on compacts in probability -/

section Simple

variable {ι Ω E F H : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {𝓕 : Filtration ι mΩ}

omit [TopologicalSpace ι] [OrderTopology ι] in
/-- The elementary integral of a simple process up to time `T` is bounded by a multiple of the
supremum of the integrator up to time `T`. -/
lemma SimpleProcess.exists_iSup_eNorm_integral_le (B : E →L[ℝ] F →L[ℝ] H)
    (W : SimpleProcess E 𝓕) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ (X : ι → Ω → F) (T : ι) (ω : Ω),
      ⨆ (t : ι) (_ : t ≤ T), ‖SimpleProcess.integral B W X t ω‖ₑ
        ≤ c * ⨆ (t : ι) (_ : t ≤ T), ‖X t ω‖ₑ := by
  obtain ⟨C, hC⟩ := W.bounded_value
  refine ⟨W.value.support.card * (‖B‖ₑ * ENNReal.ofReal C * 2), by finiteness,
    fun X T ω ↦ iSup₂_le fun t ht ↦ ?_⟩
  set S := ⨆ (t : ι) (_ : t ≤ T), ‖X t ω‖ₑ
  have hS (s : ι) (hs : s ≤ T) : ‖X s ω‖ₑ ≤ S := le_iSup₂_of_le s hs le_rfl
  rw [integral_apply_eq_sum]
  calc ‖∑ p ∈ W.value.support, B (W.value p ω) (X (min p.2 t) ω - X (min p.1 t) ω)‖ₑ
      ≤ ∑ p ∈ W.value.support, ‖B (W.value p ω) (X (min p.2 t) ω - X (min p.1 t) ω)‖ₑ :=
        eNorm_sum_le _ _
    _ ≤ ∑ _p ∈ W.value.support, ‖B‖ₑ * ENNReal.ofReal C * (S + S) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        calc ‖B (W.value p ω) (X (min p.2 t) ω - X (min p.1 t) ω)‖ₑ
            ≤ ‖B‖ₑ * ‖W.value p ω‖ₑ * ‖X (min p.2 t) ω - X (min p.1 t) ω‖ₑ :=
              B.le_opENorm₂ _ _
          _ ≤ ‖B‖ₑ * ENNReal.ofReal C * (S + S) := by
              gcongr
              · rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (hC p hp ω)
              · exact eNorm_sub_le.trans (add_le_add (hS _ ((min_le_right _ _).trans ht))
                  (hS _ ((min_le_right _ _).trans ht)))
    _ = W.value.support.card * (‖B‖ₑ * ENNReal.ofReal C * 2) * S := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

omit [TopologicalSpace ι] [OrderTopology ι] in
/-- The elementary integral of a simple process is continuous for the convergence uniformly on
compacts in probability of the integrators. -/
lemma SimpleProcess.tendstoUcp_integral (B : E →L[ℝ] F →L[ℝ] H) (W : SimpleProcess E 𝓕)
    {Y : ℕ → ι → Ω → F} {Z : ι → Ω → F} (h : TendstoUcp P Y Z) :
    TendstoUcp P (fun n ↦ SimpleProcess.integral B W (Y n)) (SimpleProcess.integral B W Z) := by
  obtain ⟨c, hc, hc_le⟩ := W.exists_iSup_eNorm_integral_le B
  intro T ε hε
  have hc1 : c + 1 ≠ 0 := by simp
  have hc1_top : c + 1 ≠ ∞ := by finiteness
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h T (ε / (c + 1)) (ENNReal.div_pos hε.ne' hc1_top)) (fun _ ↦ zero_le) fun n ↦
      measure_mono fun ω hω ↦ ?_
  have h_eq : (fun t ↦ SimpleProcess.integral B W (Y n) t ω - SimpleProcess.integral B W Z t ω)
      = fun t ↦ SimpleProcess.integral B W (Y n - Z) t ω := by
    ext t
    rw [integral_sub_right]
    rfl
  have h1 : ε ≤ (c + 1) * ⨆ (t : ι) (_ : t ≤ T), ‖Y n t ω - Z t ω‖ₑ := by
    refine (show ε ≤ _ from hω).trans ?_
    simp only [congrFun h_eq]
    exact (hc_le (Y n - Z) T ω).trans (mul_le_mul' le_self_add le_rfl)
  exact ENNReal.div_le_of_le_mul' h1

end Simple

/-! ### Two lemmas on the convergence uniformly on compacts in probability -/

section UcpLemmas

variable {ι Ω G : Type*} [Preorder ι] [NormedAddCommGroup G] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω}

/-- If `X = A + A'` up to indistinguishability, then
`P(ε ≤ sup_{t ≤ T} ‖X_t‖) ≤ P(ε / 2 ≤ sup_{t ≤ T} ‖A_t‖) + P(ε / 2 ≤ sup_{t ≤ T} ‖A'_t‖)`. -/
lemma measure_le_iSup_eNorm_le_add {X A A' : ι → Ω → G}
    (h : ∀ᵐ ω ∂P, ∀ t, X t ω = A t ω + A' t ω) (T : ι) (ε : ℝ≥0∞) :
    P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T), ‖X t ω‖ₑ}
      ≤ P {ω | ε / 2 ≤ ⨆ (t : ι) (_ : t ≤ T), ‖A t ω‖ₑ}
        + P {ω | ε / 2 ≤ ⨆ (t : ι) (_ : t ≤ T), ‖A' t ω‖ₑ} := by
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [h] with ω hω hmem
  by_contra h_not
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at h_not
  have h_le : ⨆ (t : ι) (_ : t ≤ T), ‖X t ω‖ₑ
      ≤ (⨆ (t : ι) (_ : t ≤ T), ‖A t ω‖ₑ) + ⨆ (t : ι) (_ : t ≤ T), ‖A' t ω‖ₑ :=
    iSup₂_le fun t ht ↦ by
      rw [hω t]
      exact (eNorm_add_le _ _).trans
        (add_le_add (le_iSup₂_of_le t ht le_rfl) (le_iSup₂_of_le t ht le_rfl))
  have h_lt := ENNReal.add_lt_add h_not.1 h_not.2
  rw [ENNReal.add_halves] at h_lt
  exact absurd ((show ε ≤ _ from hmem).trans h_le) (not_le.2 h_lt)

/-- The sum of two sequences converging uniformly on compacts in probability converges uniformly
on compacts in probability. -/
lemma TendstoUcp.add {Y Y' : ℕ → ι → Ω → G} {Z Z' : ι → Ω → G} (h : TendstoUcp P Y Z)
    (h' : TendstoUcp P Y' Z') : TendstoUcp P (fun n ↦ Y n + Y' n) (Z + Z') := by
  intro T ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (h T (ε / 2) hε2).add (h' T (ε / 2) hε2)) (fun _ ↦ zero_le) fun n ↦
      measure_le_iSup_eNorm_le_add (A := fun t ω ↦ Y n t ω - Z t ω)
        (A' := fun t ω ↦ Y' n t ω - Z' t ω) (ae_of_all _ fun ω t ↦ ?_) T ε
  simp only [Pi.add_apply]
  abel

end UcpLemmas

/-! ### From the convergence uniformly on compacts in probability to the Émery topology -/

section Emery

variable {ι Ω G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P] {Y : ℕ → ι → Ω → G} {Z : ι → Ω → G}

/-- Along a Cauchy sequence of semimartingales in the Émery topology which converges uniformly on
compacts in probability to a semimartingale `Z`, the integrals of a bounded predictable process
converge uniformly on compacts in probability to its integral against `Z`. This holds for simple
processes, and passes to bounded pointwise limits by dominated convergence, the Cauchy property
making it uniform along the sequence (monotone class principle). -/
lemma CauchyEmery.tendstoUcp_stochIntegral (h : CauchyEmery 𝓕 P Y)
    (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P) (hZ : IsSemimartingale Z 𝓕 P)
    (h_ucp : TendstoUcp P Y Z) {K : ι → Ω → ℝ} (hK : IsStronglyPredictable 𝓕 K) {C : ℝ}
    (hK_le : ∀ t ω, ‖K t ω‖ ≤ C) :
    TendstoUcp P (fun n ↦ stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (Y n) 𝓕 P)
      (stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K Z 𝓕 P) := by
  have hbdd {V : ι → Ω → ℝ} {c : ℝ} (hV : ∀ t ω, ‖V t ω‖ ≤ c) (ω : Ω) (t : ι) :
      BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t) := ⟨c, by rintro _ ⟨s, -, rfl⟩; exact hV s ω⟩
  refine IsControlIntegrable.induction_of_norm_le (𝓕 := 𝓕)
    (p := fun K ↦ TendstoUcp P (fun n ↦ stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (Y n) 𝓕 P)
      (stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K Z 𝓕 P))
    (fun W ↦ ?_) (fun K₁ K₂ h₁ h₂ hb₁ hb₂ hp₁ hp₂ ↦ ?_) (fun K' K C hK' hC h_lim hp ↦ ?_) hK hK_le
  · -- simple processes
    refine ((W.tendstoUcp_integral (ContinuousLinearMap.lsmul ℝ ℝ) h_ucp).congr
      fun n ↦ ?_).congr_right ?_
    · filter_upwards [(hY n).stochIntegral_simpleProcess
        (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)) W] with ω hω t
      exact (hω t).symm
    · filter_upwards [hZ.stochIntegral_simpleProcess
        (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)) W] with ω hω t
      exact (hω t).symm
  · -- sums
    obtain ⟨C₁, hC₁⟩ := hb₁
    obtain ⟨C₂, hC₂⟩ := hb₂
    refine ((hp₁.add hp₂).congr fun n ↦ ?_).congr_right ?_
    · filter_upwards [(hY n).stochIntegral_add
        (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)) h₁ (hbdd hC₁) h₂ (hbdd hC₂)]
        with ω hω t
      exact (hω t).symm
    · filter_upwards [hZ.stochIntegral_add
        (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)) h₁ (hbdd hC₁) h₂ (hbdd hC₂)]
        with ω hω t
      exact (hω t).symm
  -- bounded pointwise limits
  set I : (ι → Ω → ℝ) → (ι → Ω → G) → ι → Ω → G :=
    fun V X ↦ stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P with hI_def
  have hK_pred : IsStronglyPredictable 𝓕 K :=
    stronglyMeasurable_of_tendsto atTop hK' (tendsto_pi_nhds.2 fun p ↦ h_lim p.1 p.2)
  have hK_le' (t : ι) (ω : Ω) : ‖K t ω‖ ≤ C :=
    le_of_tendsto (h_lim t ω).norm (Eventually.of_forall fun n ↦ hC n t ω)
  set c : ℝ := 2 * (|C| + 1) with hc_def
  have hc_pos : 0 < c := by positivity
  have hD_le (j : ℕ) (t : ι) (ω : Ω) : ‖K t ω - K' j t ω‖ ≤ c := by
    calc ‖K t ω - K' j t ω‖ ≤ ‖K t ω‖ + ‖K' j t ω‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add (hK_le' t ω) (hC j t ω)
      _ ≤ c := by rw [hc_def]; linarith [le_abs_self C, abs_nonneg C]
  have hD_pred (j : ℕ) : IsStronglyPredictable 𝓕 (K - K' j) := hK_pred.sub (hK' j)
  have hD1_pred (j : ℕ) : IsStronglyPredictable 𝓕 (c⁻¹ • (K - K' j)) :=
    (hD_pred j).const_smul c⁻¹
  have hD1_le (j : ℕ) (t : ι) (ω : Ω) : |(c⁻¹ • (K - K' j)) t ω| ≤ 1 := by
    rw [← Real.norm_eq_abs, Pi.smul_apply, Pi.smul_apply, Pi.sub_apply, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_pos hc_pos, inv_mul_le_iff₀ hc_pos, mul_one]
    exact hD_le j t ω
  -- dominated convergence for a fixed integrator
  have h_dom {X : ι → Ω → G} (hX : IsSemimartingale X 𝓕 P) :
      TendstoUcp P (fun j ↦ I (K' j) X) (I K X) :=
    hX.tendstoUcp_stochIntegral (V' := K') hK' (Φ := fun _ _ ↦ |C| + 1)
      (show IsStronglyPredictable 𝓕 (fun _ _ ↦ |C| + 1) from stronglyMeasurable_const)
      (hbdd (c := |C| + 1) fun t ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < |C| + 1)])
      (fun j t ω ↦ (hC j t ω).trans (by linarith [le_abs_self C])) h_lim
  -- the decomposition of `∫ K dY n - ∫ K dZ`
  have h_dec (n M j : ℕ) : ∀ᵐ ω ∂P, ∀ t, I K (Y n) t ω - I K Z t ω
      = c • I (c⁻¹ • (K - K' j)) (fun t ω ↦ Y n t ω - Y M t ω) t ω
        + ((I K (Y M) t ω - I (K' j) (Y M) t ω)
          + ((I (K' j) (Y n) t ω - I (K' j) Z t ω) + (I (K' j) Z t ω - I K Z t ω))) := by
    have hsmul (X : ι → Ω → G) (hX : IsSemimartingale X 𝓕 P) : ∀ᵐ ω ∂P, ∀ t,
        I (K - K' j) X t ω = c • I (c⁻¹ • (K - K' j)) X t ω := by
      have h := hX.stochIntegral_smul (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G))
        (hD1_pred j) (hbdd (c := c⁻¹ * c) fun t ω ↦ ?_) c
      · rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul] at h
        exact h
      · rw [Real.norm_eq_abs]
        exact (hD1_le j t ω).trans (by rw [inv_mul_cancel₀ hc_pos.ne'])
    have hlin (X : ι → Ω → G) (hX : IsSemimartingale X 𝓕 P) : ∀ᵐ ω ∂P, ∀ t,
        I K X t ω = I (K' j) X t ω + I (K - K' j) X t ω := by
      have h := hX.stochIntegral_add (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G))
        (hK' j) (hbdd (hC j)) (hD_pred j) (hbdd (hD_le j))
      rw [add_sub_cancel] at h
      exact h
    filter_upwards [hsmul (fun t ω ↦ Y n t ω - Y M t ω) ((hY n).sub (hY M)),
      (hY n).ae_stochIntegral_sub_right (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G))
        (hY M) (hD_pred j) (hD_le j),
      hlin _ (hY n), hlin _ (hY M)] with ω e₁ e₂ e₃ e₄ t
    simp only [hI_def] at e₁ e₃ e₄ ⊢
    rw [← e₁ t, e₂ t, e₃ t, e₄ t]
    abel
  intro T ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hε4 : 0 < ε / 2 / 2 := ENNReal.half_pos hε2.ne'
  have hε8 : 0 < ε / 2 / 2 / 2 := ENNReal.half_pos hε4.ne'
  have hδ4 : 0 < δ / 4 := ENNReal.div_pos hδ.ne' (by norm_num)
  have hc_e : ‖c‖ₑ ≠ 0 := by simp [hc_pos.ne']
  -- the Cauchy property, uniformly in the integrand
  obtain ⟨p₀, hp₀⟩ := (ENNReal.tendsto_atTop_zero.1
    (h.2 T (ε / 2 / ‖c‖ₑ) (ENNReal.div_pos hε2.ne' (by simp)))) (δ / 4) hδ4
  set M := p₀.1 ⊔ p₀.2
  -- an index `j` for the dominated convergence
  obtain ⟨j, hj₁, hj₂⟩ := (((h_dom (hY M) T (ε / 2 / 2) hε4).eventually (Iic_mem_nhds hδ4)).and
    ((h_dom hZ T (ε / 2 / 2 / 2) hε8).eventually (Iic_mem_nhds hδ4))).exists
  obtain ⟨N₂, hN₂⟩ := (ENNReal.tendsto_atTop_zero.1 (hp j T (ε / 2 / 2 / 2) hε8)) (δ / 4) hδ4
  refine ⟨M ⊔ N₂, fun n hn ↦ ?_⟩
  have hnM : M ≤ n := le_sup_left.trans hn
  -- the term from the Cauchy property
  have h₁ : P {ω | ε / 2 ≤ ⨆ (t : ι) (_ : t ≤ T),
      ‖c • I (c⁻¹ • (K - K' j)) (fun t ω ↦ Y n t ω - Y M t ω) t ω‖ₑ} ≤ δ / 4 := by
    have hle : P {ω | ε / 2 / ‖c‖ₑ ≤ ⨆ (t : ι) (_ : t ≤ T),
        ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (c⁻¹ • (K - K' j))
          (fun t ω ↦ Y (n, M).1 t ω - Y (n, M).2 t ω) 𝓕 P t ω‖ₑ} ≤ δ / 4 := by
      refine le_trans ?_ (hp₀ (n, M) ⟨le_sup_left.trans hnM, le_sup_right⟩)
      refine le_iSup₂_of_le (c⁻¹ • (K - K' j)) (hD1_pred j) ?_
      exact le_iSup (fun _ ↦ _) (hD1_le j)
    refine (measure_mono fun ω hω ↦ ?_).trans hle
    have h_le : ⨆ (t : ι) (_ : t ≤ T),
        ‖c • I (c⁻¹ • (K - K' j)) (fun t ω ↦ Y n t ω - Y M t ω) t ω‖ₑ
          ≤ ‖c‖ₑ * ⨆ (t : ι) (_ : t ≤ T),
            ‖I (c⁻¹ • (K - K' j)) (fun t ω ↦ Y n t ω - Y M t ω) t ω‖ₑ :=
      iSup₂_le fun t ht ↦ by
        rw [eNorm_smul]
        exact mul_le_mul' le_rfl (le_iSup₂_of_le t ht le_rfl)
    exact ENNReal.div_le_of_le_mul' ((show ε / 2 ≤ _ from hω).trans h_le)
  have h₂ : P {ω | ε / 2 / 2 ≤ ⨆ (t : ι) (_ : t ≤ T),
      ‖I K (Y M) t ω - I (K' j) (Y M) t ω‖ₑ} ≤ δ / 4 := by
    simpa only [eNorm_sub_rev] using hj₁
  have h₃ := hN₂ n (le_sup_right.trans hn)
  calc P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T), ‖I K (Y n) t ω - I K Z t ω‖ₑ}
      ≤ P {ω | ε / 2 ≤ ⨆ (t : ι) (_ : t ≤ T),
          ‖c • I (c⁻¹ • (K - K' j)) (fun t ω ↦ Y n t ω - Y M t ω) t ω‖ₑ}
        + P {ω | ε / 2 ≤ ⨆ (t : ι) (_ : t ≤ T), ‖(I K (Y M) t ω - I (K' j) (Y M) t ω)
          + ((I (K' j) (Y n) t ω - I (K' j) Z t ω) + (I (K' j) Z t ω - I K Z t ω))‖ₑ} :=
        measure_le_iSup_eNorm_le_add (X := fun t ω ↦ I K (Y n) t ω - I K Z t ω)
          (A := fun t ω ↦ c • I (c⁻¹ • (K - K' j)) (fun t ω ↦ Y n t ω - Y M t ω) t ω)
          (A' := fun t ω ↦ (I K (Y M) t ω - I (K' j) (Y M) t ω)
            + ((I (K' j) (Y n) t ω - I (K' j) Z t ω) + (I (K' j) Z t ω - I K Z t ω)))
          (h_dec n M j) T ε
    _ ≤ δ / 4 + (δ / 4 + (δ / 4 + δ / 4)) := by
        refine add_le_add h₁ ((measure_le_iSup_eNorm_le_add
          (A := fun t ω ↦ I K (Y M) t ω - I (K' j) (Y M) t ω)
          (A' := fun t ω ↦ (I (K' j) (Y n) t ω - I (K' j) Z t ω) + (I (K' j) Z t ω - I K Z t ω))
          (ae_of_all _ fun ω t ↦ rfl) T (ε / 2)).trans (add_le_add h₂ ?_))
        exact (measure_le_iSup_eNorm_le_add
          (A := fun t ω ↦ I (K' j) (Y n) t ω - I (K' j) Z t ω)
          (A' := fun t ω ↦ I (K' j) Z t ω - I K Z t ω)
          (ae_of_all _ fun ω t ↦ rfl) T (ε / 2 / 2)).trans (add_le_add h₃ hj₂)
    _ = δ := by
        have h4 : δ / 4 + (δ / 4 + (δ / 4 + δ / 4)) = 4 * (δ / 4) := by ring
        rw [h4, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]


/-- **From the convergence uniformly on compacts in probability to the Émery topology**: a Cauchy
sequence of semimartingales in the Émery topology which converges uniformly on compacts in
probability to a semimartingale `Z` converges to `Z` in the Émery topology. -/
theorem CauchyEmery.tendstoEmery_of_tendstoUcp (h : CauchyEmery 𝓕 P Y)
    (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P) (hZ : IsSemimartingale Z 𝓕 P)
    (h_ucp : TendstoUcp P Y Z) : TendstoEmery 𝓕 P Y Z := by
  refine ⟨h_ucp.tendstoInMeasure ⊥, fun T ε hε ↦ ?_⟩
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨p₀, hp₀⟩ := (ENNReal.tendsto_atTop_zero.1 (h.2 T (ε / 2) hε2)) δ hδ
  set N := p₀.1 ⊔ p₀.2
  refine ⟨N, fun n hn ↦ iSup₂_le fun K hK ↦ iSup_le fun hK1 ↦ ?_⟩
  have hK_le (t : ι) (ω : Ω) : ‖K t ω‖ ≤ 1 := (Real.norm_eq_abs _).trans_le (hK1 t ω)
  have h_conv := h.tendstoUcp_stochIntegral hY hZ h_ucp hK hK_le T (ε / 2) hε2
  have h_lim : Tendsto (fun M ↦ δ + P {ω | ε / 2 ≤ ⨆ (t : ι) (_ : t ≤ T),
      ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (Y M) 𝓕 P t ω
        - stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K Z 𝓕 P t ω‖ₑ}) atTop (𝓝 δ) := by
    simpa using tendsto_const_nhds.add h_conv
  refine ge_of_tendsto h_lim ?_
  filter_upwards [eventually_ge_atTop N] with M hM
  have h_id : ∀ᵐ ω ∂P, ∀ t,
      stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (fun t ω ↦ Y n t ω - Z t ω) 𝓕 P t ω
        = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (fun t ω ↦ Y n t ω - Y M t ω) 𝓕 P t ω
          + (stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (Y M) 𝓕 P t ω
            - stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K Z 𝓕 P t ω) := by
    filter_upwards [(hY n).ae_stochIntegral_sub_right
        (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)) hZ hK hK_le,
      (hY n).ae_stochIntegral_sub_right
        (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)) (hY M) hK hK_le]
      with ω e₁ e₂ t
    rw [e₁ t, e₂ t]
    abel
  refine (measure_le_iSup_eNorm_le_add h_id T ε).trans (add_le_add ?_ le_rfl)
  refine le_trans ?_ (hp₀ (n, M) ⟨le_sup_left.trans hn, le_sup_right.trans hM⟩)
  refine le_iSup₂_of_le K hK ?_
  exact le_iSup (fun _ ↦ _) hK1

/-- Along a Cauchy sequence of semimartingales in the Émery topology, the processes themselves form
a Cauchy sequence for the convergence uniformly on compacts in probability. -/
lemma CauchyEmery.tendsto_measure_iSup_sub_self (h : CauchyEmery 𝓕 P Y)
    (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P) (T : ι) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun p : ℕ × ℕ ↦ P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T), ‖Y p.1 t ω - Y p.2 t ω‖ₑ})
      atTop (𝓝 0) := by
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (h.tendsto_measure_iSup_sub hY T hε2).add (h.1 (ε / 2) hε2))
    (fun _ ↦ zero_le) fun p ↦ ?_
  refine (measure_le_iSup_eNorm_le_add
    (A := fun t ω ↦ (Y p.1 t ω - Y p.1 ⊥ ω) - (Y p.2 t ω - Y p.2 ⊥ ω))
    (A' := fun _ ω ↦ Y p.1 ⊥ ω - Y p.2 ⊥ ω) (ae_of_all _ fun ω t ↦ by abel) T ε).trans
    (add_le_add le_rfl (measure_mono fun ω hω ↦ ?_))
  have h_const : ⨆ (t : ι) (_ : t ≤ T), ‖Y p.1 ⊥ ω - Y p.2 ⊥ ω‖ₑ = ‖Y p.1 ⊥ ω - Y p.2 ⊥ ω‖ₑ :=
    le_antisymm (iSup₂_le fun _ _ ↦ le_rfl) (le_iSup₂_of_le ⊥ bot_le le_rfl)
  change ε / 2 ≤ edist (Y p.1 ⊥ ω) (Y p.2 ⊥ ω)
  rw [eDist_eq_eNorm_sub, ← h_const]
  exact hω

/-- **The limit of a Cauchy sequence is a good integrator**: let `Y n` be semimartingales forming a
Cauchy sequence for the integrals `∫ B (K, d(Y n - Y m))` of the predictable processes `K` bounded
by `1`, uniformly in `K`, and converging uniformly on compacts in probability to `Z`. Then `Z` is a
good integrator for `B`: its elementary integrals are bounded in probability, uniformly in the
simple integrands bounded by `1`, since those of `Z - Y N` are limits of those of `Y m - Y N`. -/
theorem isGoodIntegrator_of_tendstoUcp {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (B : E →L[ℝ] G →L[ℝ] H)
    (h : ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε → Tendsto (fun p : ℕ × ℕ ↦
      ⨆ (K : ι → Ω → E) (_ : IsStronglyPredictable 𝓕 K) (_ : ∀ t ω, ‖K t ω‖ ≤ 1),
        P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T),
          ‖stochIntegral B K (fun t ω ↦ Y p.1 t ω - Y p.2 t ω) 𝓕 P t ω‖ₑ}) atTop (𝓝 0))
    (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P) (h_ucp : TendstoUcp P Y Z) :
    IsGoodIntegrator B Z 𝓕 P := by
  intro t ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨p₀, hp₀⟩ := (ENNReal.tendsto_atTop_zero.1 (h t (1 / 2) (by norm_num))) (ε / 2) hε2
  set N := p₀.1 ⊔ p₀.2
  obtain ⟨C, hC⟩ := (hY N).isGoodIntegrator B t (ε / 2) hε2
  refine ⟨C + 1, fun V hV ↦ ?_⟩
  -- the elementary integrals against `Y m - Y N` converge to the one against `Z - Y N`
  have h_ucp' : TendstoUcp P (fun m ↦ Y m - Y N) (Z - Y N) := fun T δ hδ ↦ by
    simpa only [Pi.sub_apply, sub_sub_sub_cancel_right] using h_ucp T δ hδ
  have h_conv := V.tendstoUcp_integral B h_ucp' t (1 / 2) (by norm_num)
  -- for `m ≥ N`, the integral against `Y m - Y N` is small
  have h_small (m : ℕ) (hm : N ≤ m) :
      P {ω | (1 / 2 : ℝ) ≤ ‖SimpleProcess.integral B V (Y m - Y N) t ω‖} ≤ ε / 2 := by
    have hle := hp₀ (m, N) ⟨le_sup_left.trans hm, le_sup_right⟩
    have hset : P {ω | (1 / 2 : ℝ) ≤ ‖SimpleProcess.integral B V (Y m - Y N) t ω‖}
        ≤ P {ω | (1 / 2 : ℝ≥0∞) ≤ ⨆ (s : ι) (_ : s ≤ t),
          ‖stochIntegral B V (fun t ω ↦ Y (m, N).1 t ω - Y (m, N).2 t ω) 𝓕 P s ω‖ₑ} := by
      refine measure_mono_ae ?_
      filter_upwards [((hY m).sub (hY N)).stochIntegral_simpleProcess (B := B) V]
        with ω hω hmem
      refine le_iSup₂_of_le (f := fun (s : ι) (_ : s ≤ t) ↦
        ‖stochIntegral B V (fun t ω ↦ Y (m, N).1 t ω - Y (m, N).2 t ω) 𝓕 P s ω‖ₑ) t le_rfl ?_
      have h_eq : stochIntegral B V (fun t ω ↦ Y (m, N).1 t ω - Y (m, N).2 t ω) 𝓕 P t ω
          = SimpleProcess.integral B V (Y m - Y N) t ω := by
        rw [show (fun t ω ↦ Y (m, N).1 t ω - Y (m, N).2 t ω) = Y m - Y N from rfl, hω t]
      simp only
      rw [h_eq, ← ofReal_norm, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_div_of_pos (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (show (1 / 2 : ℝ) ≤ _ from hmem)
    refine hset.trans (le_trans ?_ hle)
    refine le_iSup₂_of_le (V : ι → Ω → E) V.isStronglyPredictable ?_
    exact le_iSup (fun _ ↦ _) hV
  -- the integral against `Z - Y N` is small
  have h_ZN : P {ω | (1 : ℝ) ≤ ‖SimpleProcess.integral B V (Z - Y N) t ω‖} ≤ ε / 2 := by
    have h_lim : Tendsto (fun m ↦ ε / 2 + P {ω | (1 / 2 : ℝ≥0∞) ≤ ⨆ (s : ι) (_ : s ≤ t),
        ‖SimpleProcess.integral B V (Y m - Y N) s ω
          - SimpleProcess.integral B V (Z - Y N) s ω‖ₑ}) atTop (𝓝 (ε / 2)) := by
      simpa using tendsto_const_nhds.add h_conv
    refine ge_of_tendsto h_lim ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    refine (measure_mono fun ω hω ↦ ?_).trans
      ((measure_union_le _ _).trans (add_le_add (h_small m hm) le_rfl))
    by_contra h_not
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at h_not hω
    have h₂ : ‖SimpleProcess.integral B V (Y m - Y N) t ω
        - SimpleProcess.integral B V (Z - Y N) t ω‖ < 1 / 2 := by
      have := (le_iSup₂_of_le (f := fun (s : ι) (_ : s ≤ t) ↦
          ‖SimpleProcess.integral B V (Y m - Y N) s ω - SimpleProcess.integral B V (Z - Y N) s ω‖ₑ)
          t le_rfl le_rfl).trans_lt h_not.2
      rw [← ofReal_norm, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_div_of_pos (by norm_num)] at this
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 this
    have := norm_sub_norm_le (SimpleProcess.integral B V (Z - Y N) t ω)
      (SimpleProcess.integral B V (Y m - Y N) t ω)
    rw [norm_sub_rev] at this
    linarith [h_not.1]
  -- conclusion
  refine (measure_mono fun ω hω ↦ ?_).trans ((measure_union_le _ _).trans
    ((add_le_add (hC V hV) h_ZN).trans (ENNReal.add_halves ε).le))
  by_contra h_not
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at h_not hω
  have h_eq : SimpleProcess.integral B V Z t ω = SimpleProcess.integral B V (Y N) t ω
      + SimpleProcess.integral B V (Z - Y N) t ω := by
    rw [SimpleProcess.integral_sub_right]
    simp
  have := norm_add_le (SimpleProcess.integral B V (Y N) t ω)
    (SimpleProcess.integral B V (Z - Y N) t ω)
  rw [← h_eq] at this
  linarith [h_not.1, h_not.2]

end Emery

/-! ### Completeness for real semimartingales -/

section Real

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P] {Y : ℕ → ι → Ω → ℝ} {Z : ι → Ω → ℝ}

/-- The limit uniformly on compacts in probability of a Cauchy sequence of real semimartingales in
the Émery topology is a semimartingale, if it is adapted with càdlàg paths: it is a good integrator
(`isGoodIntegrator_of_tendstoUcp`), hence a semimartingale (Bichteler–Dellacherie). -/
theorem CauchyEmery.isSemimartingale_of_tendstoUcp (h : CauchyEmery 𝓕 P Y)
    (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P) (hZ_ad : StronglyAdapted 𝓕 Z)
    (hZ_cadlag : ∀ ω, IsCadlag (Z · ω)) (h_ucp : TendstoUcp P Y Z) :
    IsSemimartingale Z 𝓕 P := by
  have h_mul : ContinuousLinearMap.mul ℝ ℝ = ContinuousLinearMap.lsmul ℝ ℝ := by
    ext
    simp
  rw [isSemimartingale_iff_isGoodIntegrator hZ_ad hZ_cadlag, h_mul]
  exact isGoodIntegrator_of_tendstoUcp _ (fun T ε hε ↦ by
    simpa only [Real.norm_eq_abs] using h.2 T ε hε) hY h_ucp

/-- **Completeness of the real semimartingales in the Émery topology** (Émery, Mémin): a Cauchy
sequence of real semimartingales in the Émery topology converges in the Émery topology to a
semimartingale. -/
theorem CauchyEmery.exists_tendstoEmery (h : CauchyEmery 𝓕 P Y)
    (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P) :
    ∃ Z : ι → Ω → ℝ, IsSemimartingale Z 𝓕 P ∧ TendstoEmery 𝓕 P Y Z := by
  obtain ⟨Z, hZ_ad, hZ_cadlag, h_ucp⟩ := exists_tendstoUcp_of_cauchy (P := P)
    (fun n ω ↦ (hY n).isCadlag ω) (fun n ↦ (hY n).stronglyAdapted)
    fun T ε hε ↦ h.tendsto_measure_iSup_sub_self hY T hε
  have hZ := h.isSemimartingale_of_tendstoUcp hY hZ_ad hZ_cadlag h_ucp
  exact ⟨Z, hZ, h.tendstoEmery_of_tendstoUcp hY hZ h_ucp⟩

end Real

/-! ### Completeness for finite-dimensional semimartingales -/

section FiniteDimensional

variable {ι Ω G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- A process with values in a finite-dimensional inner product space is a semimartingale if its
coordinates in an orthonormal basis are. -/
lemma isSemimartingale_of_forall_inner [FiniteDimensional ℝ G] {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ G) {Z : ι → Ω → G}
    (h : ∀ i, IsSemimartingale (fun t ω ↦ inner ℝ (b i) (Z t ω)) 𝓕 P) :
    IsSemimartingale Z 𝓕 P :=
  isSemimartingale_of_forall_basis_repr b.toBasis fun i ↦ by
    simpa only [b.coe_toBasis_repr_apply, b.repr_apply_apply] using h i

/-- **Completeness of the finite-dimensional semimartingales in the Émery topology**: a Cauchy
sequence of semimartingales with values in a finite-dimensional inner product space converges in
the Émery topology to a semimartingale. The coordinates of the limit uniformly on compacts in
probability are semimartingales, by the real case. -/
theorem CauchyEmery.exists_tendstoEmery_of_finiteDimensional [FiniteDimensional ℝ G]
    {Y : ℕ → ι → Ω → G} (h : CauchyEmery 𝓕 P Y) (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P) :
    ∃ Z : ι → Ω → G, IsSemimartingale Z 𝓕 P ∧ TendstoEmery 𝓕 P Y Z := by
  obtain ⟨Z, hZ_ad, hZ_cadlag, h_ucp⟩ := exists_tendstoUcp_of_cauchy (P := P)
    (fun n ω ↦ (hY n).isCadlag ω) (fun n ↦ (hY n).stronglyAdapted)
    fun T ε hε ↦ h.tendsto_measure_iSup_sub_self hY T hε
  set b := stdOrthonormalBasis ℝ G
  have hZ : IsSemimartingale Z 𝓕 P := isSemimartingale_of_forall_inner b fun i ↦ by
    set L : G →L[ℝ] ℝ := innerSL ℝ (b i)
    exact (h.continuousLinearMap_comp hY L).isSemimartingale_of_tendstoUcp
      (fun n ↦ (hY n).continuousLinearMap_comp L)
      (fun t ↦ L.continuous.comp_stronglyMeasurable (hZ_ad t))
      (fun ω ↦ (hZ_cadlag ω).continuous_comp L.continuous) (h_ucp.continuousLinearMap_comp L)
  exact ⟨Z, hZ, h.tendstoEmery_of_tendstoUcp hY hZ h_ucp⟩

end FiniteDimensional

/-! ### Completeness for semimartingales in a separable Hilbert space -/

section Hilbert

variable {ι Ω G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [TopologicalSpace.SeparableSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P] {Y : ℕ → ι → Ω → G}

/-- **Completeness in a separable Hilbert space, with dual integrands**: let `Y n` be
semimartingales with values in a separable Hilbert space, forming a Cauchy sequence in the Émery
topology and also for the integrals `∫ ⟪K, d(Y n - Y m)⟫` of the predictable processes `K` with
values in the unit ball of the dual, uniformly in `K`. Then `Y n` converges in the Émery topology
to a semimartingale. The limit uniformly on compacts in probability is a good integrator for the
dual integrands (`isGoodIntegrator_of_tendstoUcp`), hence a semimartingale by the
Bichteler–Dellacherie theorem in Hilbert spaces. The condition on the dual integrands cannot be
dropped (see the module docstring). -/
theorem CauchyEmery.exists_tendstoEmery_of_dual (h : CauchyEmery 𝓕 P Y)
    (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (h_dual : ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε → Tendsto (fun p : ℕ × ℕ ↦
      ⨆ (K : ι → Ω → (G →L[ℝ] ℝ)) (_ : IsStronglyPredictable 𝓕 K) (_ : ∀ t ω, ‖K t ω‖ ≤ 1),
        P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.id ℝ (G →L[ℝ] ℝ))
          K (fun t ω ↦ Y p.1 t ω - Y p.2 t ω) 𝓕 P t ω‖ₑ}) atTop (𝓝 0)) :
    ∃ Z : ι → Ω → G, IsSemimartingale Z 𝓕 P ∧ TendstoEmery 𝓕 P Y Z := by
  obtain ⟨Z, hZ_ad, hZ_cadlag, h_ucp⟩ := exists_tendstoUcp_of_cauchy (P := P)
    (fun n ω ↦ (hY n).isCadlag ω) (fun n ↦ (hY n).stronglyAdapted)
    fun T ε hε ↦ h.tendsto_measure_iSup_sub_self hY T hε
  have hZ : IsSemimartingale Z 𝓕 P := (isSemimartingale_iff_isGoodIntegrator_eval hZ_ad
    hZ_cadlag).2 (isGoodIntegrator_of_tendstoUcp _ h_dual hY h_ucp)
  exact ⟨Z, hZ, h.tendstoEmery_of_tendstoUcp hY hZ h_ucp⟩

end Hilbert

/-! ### Mémin's criterion -/

section Memin

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

section Vector

variable {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {V : ι → Ω → E}

omit [CompleteSpace F] in
/-- **Mémin's criterion for vector integrands**: for a predictable process `V` and an integral with
values in a finite-dimensional space, `V ∈ L(X)` if and only if (versions of) the integrals of the
truncations `V 1_{‖V‖ ≤ n}` form a Cauchy sequence in the Émery topology. A Cauchy sequence
converges to a semimartingale by completeness
(`ProbabilityTheory.CauchyEmery.exists_tendstoEmery_of_finiteDimensional`). The integrator `X`
need not be assumed to be a semimartingale. -/
theorem isSemimartIntegrable_iff_cauchyEmery [FiniteDimensional ℝ G]
    (hV : IsStronglyPredictable 𝓕 V)
    {Y : ℕ → ι → Ω → G} (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY_eq : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ t, Y n t ω
      = stochIntegral B (fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) X 𝓕 P t ω) :
    IsSemimartIntegrable B V X 𝓕 P ↔ CauchyEmery 𝓕 P Y := by
  refine ⟨fun h ↦ (h.tendstoEmery hY hY_eq).cauchyEmery hY isSemimartingale_semimartIntegral,
    fun h ↦ ?_⟩
  obtain ⟨Z, hZ, hYZ⟩ := h.exists_tendstoEmery_of_finiteDimensional hY
  exact .of_tendstoEmery hV hY hY_eq hZ hYZ

end Vector

section FiniteDimensional

variable {X : ι → Ω → F} {V : ι → Ω → ℝ}

/-- **Mémin's criterion in finite dimension**: for a process `X` with values in a
finite-dimensional real inner product space and a predictable real process `V`, `V` is integrable
with respect to `X` if and only if (versions `Y n` of) the integrals of the truncations
`V 1_{|V| ≤ n}` form a Cauchy sequence in the Émery topology. -/
theorem isSemimartIntegrable_iff_cauchyEmery_of_finiteDimensional
    [FiniteDimensional ℝ F] (hV : IsStronglyPredictable 𝓕 V)
    {Y : ℕ → ι → Ω → F} (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t, Y n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun t ω ↦ if |V t ω| ≤ n then V t ω else 0) X 𝓕 P t ω) :
    IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P ↔ CauchyEmery 𝓕 P Y :=
  isSemimartIntegrable_iff_cauchyEmery hV hY fun n ↦ by
    simpa only [Real.norm_eq_abs] using hY_eq n

/-- **Maximality of the class of integrands in finite dimension** (Mémin): for a semimartingale `X`
with values in a finite-dimensional real inner product space and a predictable real process `V`, `V`
is integrable for a decomposition of `X` if and only if (versions `Y n` of) the integrals of the
truncations `V 1_{|V| ≤ n}` form a Cauchy sequence in the Émery topology. They then converge to
`∫ V dX` in the Émery topology (`IsSemimartingale.tendstoEmery_decompositionIntegral`). The
statement is false for infinite-dimensional `F`. -/
theorem IsSemimartingale.isDecompositionIntegrable_iff_cauchyEmery_of_finiteDimensional
    [FiniteDimensional ℝ F] (hX : IsSemimartingale X 𝓕 P) (hV : IsStronglyPredictable 𝓕 V)
    {Y : ℕ → ι → Ω → F} (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t, Y n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun t ω ↦ if |V t ω| ≤ n then V t ω else 0) X 𝓕 P t ω) :
    IsDecompositionIntegrable V X 𝓕 P ↔ CauchyEmery 𝓕 P Y := by
  rw [← hX.isSemimartIntegrable_iff_isDecompositionIntegrable]
  exact isSemimartIntegrable_iff_cauchyEmery_of_finiteDimensional hV hY hY_eq

end FiniteDimensional

section Real

variable {X V : ι → Ω → ℝ}

/-- **Maximality of the class of integrands** (Mémin): for a real semimartingale `X` and a
predictable real process `V`, `V` is integrable with respect to `X` if and only if (versions `Y n`
of) the integrals of the truncations `V 1_{|V| ≤ n}` form a Cauchy sequence in the Émery topology.
They then converge to `∫ V dX` in the Émery topology
(`IsSemimartingale.tendstoEmery_decompositionIntegral`). -/
theorem IsSemimartingale.isDecompositionIntegrable_iff_cauchyEmery (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) {Y : ℕ → ι → Ω → ℝ} (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t, Y n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun t ω ↦ if |V t ω| ≤ n then V t ω else 0) X 𝓕 P t ω) :
    IsDecompositionIntegrable V X 𝓕 P ↔ CauchyEmery 𝓕 P Y :=
  hX.isDecompositionIntegrable_iff_cauchyEmery_of_finiteDimensional hV hY hY_eq

/-- **Maximality of the class of integrands** (Mémin), the hard direction: for a real
semimartingale `X` and a predictable real process `V`, if (versions `Y n` of) the integrals of the
truncations `V 1_{|V| ≤ n}` form a Cauchy sequence in the Émery topology, then `V` is integrable
with respect to `X`. -/
theorem IsSemimartingale.isDecompositionIntegrable_of_cauchyEmery (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) {Y : ℕ → ι → Ω → ℝ} (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t, Y n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun t ω ↦ if |V t ω| ≤ n then V t ω else 0) X 𝓕 P t ω)
    (h : CauchyEmery 𝓕 P Y) :
    IsDecompositionIntegrable V X 𝓕 P :=
  (hX.isDecompositionIntegrable_iff_cauchyEmery hV hY hY_eq).2 h

end Real

end Memin

end ProbabilityTheory
