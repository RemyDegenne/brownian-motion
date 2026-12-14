/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Auxiliary.LinearAlgebra
public import BrownianMotion.Auxiliary.Real
public import BrownianMotion.Compensator.PredictableDensity
public import BrownianMotion.MartingaleStructure.Decomposition
public import BrownianMotion.MartingaleStructure.LocalQuadVariation
public import BrownianMotion.Semimartingale.Canonical
public import BrownianMotion.SemimartingaleIntegral.Domination
public import BrownianMotion.SemimartingaleIntegral.Emery

/-! # Maximality of the class of integrands of a real semimartingale

Let `X` be a real semimartingale and `V` a real predictable process. If the integrals of the
truncations `V 1_{|V| ≤ n}` against `X` form a Cauchy sequence in the Émery topology, then `V` is
integrable for a decomposition of `X` (`IsDecompositionIntegrable`; Mémin, Jacod). Together with the
dominated convergence theorem in the Émery topology
(`ProbabilityTheory.IsSemimartingale.tendstoEmery_decompositionIntegral`), the decomposition class
is the largest class of predictable processes to which the integral extends with dominated
convergence in the Émery topology. It is therefore the class `L(X)` of the stochastic integral
`semimartIntegral`, in finite dimension
(`IsSemimartingale.isSemimartIntegrable_iff_isDecompositionIntegrable`).

The statement is specific to real integrands and integrators: for an infinite-dimensional `X` and
real integrands the integrals of the truncations can converge while `V` is not integrable in the
sense of `IsDecompositionIntegrable`, whose finite variation part requires the variation, and not
only the semivariation, of `∫ V dA` to be finite.

## Main statements

* `ProbabilityTheory.IsSemimartingale.isDecompositionIntegrable_iff_cauchyEmery`: `V` is integrable
  with respect to `X` if and only if the integrals of its truncations form a Cauchy sequence in the
  Émery topology.
* `ProbabilityTheory.IsSemimartingale.isDecompositionIntegrable_of_cauchyEmery`: the hard direction.
* `ProbabilityTheory.CauchyEmery.exists_measure_le_iSup_stochIntegral_le`: along a Cauchy
  sequence in the Émery topology, the integrals `∫ K dY n`, for predictable `|K| ≤ 1`, are bounded
  in probability uniformly in `K` and `n`.
* `ProbabilityTheory.CauchyEmery.ae_finite_setOf_one_lt_abs_mul_jump`: the jumps of `V ΔX` larger
  than `1` are finitely many on compacts.
* `ProbabilityTheory.CauchyEmery.ae_setLIntegral_variationProcess_ne_top` and
  `ProbabilityTheory.CauchyEmery.ae_setLIntegral_sq_ne_top`: `V` is integrable against the finite
  variation part, and square integrable against the martingale part, of the canonical decomposition
  of `X` with its large jumps removed.

## Implementation notes

The proof follows Mémin. A subsequence of the integrals is almost surely uniformly Cauchy on
compacts, so the jumps of `X` and `V ΔX` larger than `1` are finitely many on compacts; they form a
process `J` with finite variation against which `V` is integrable
(`IsSemimartingale.exists_jump_le_one`, the real case of
`MeasureTheory.StronglyAdapted.exists_jump_le_one` for a bilinear map). The semimartingale `X - J`
has bounded jumps, hence a canonical decomposition `X - J = (X - J)_⊥ + M + A` with `A`
predictable, `|ΔA| ≤ 1` (`IsSemimartingale.exists_isLocallySquareIntegrable_of_jump_le_one`, in
any Hilbert space) and `|V ΔA| ≤ 1` (`IsSemimartingale.exists_decomposition_of_jump_le_one`).
For a predictable sign `K₀` with `∫ K₀ dA = |A|`
(`IsStronglyPredictable.exists_stieltjesIntegralProcess_eq_variationProcess`), the integral of
`± K₀` against `∫ V 1_{|V| ≤ n} dX` is a local martingale plus
`∫ |V| 1_{|V| ≤ n} d|A|` plus a term bounded by `∫ |V| d|J|`, and the domination lemmas of
`BrownianMotion.SemimartingaleIntegral.Domination` bound `∫ |V| 1_{|V| ≤ n} d|A|` in probability
uniformly in `n`. The same lemmas, applied to `W = ∫ V 1_{|V| ≤ n} dM` and using
`⟨W⟩ = ∫ |V|² 1_{|V| ≤ n} d⟨M⟩`, bound `∫ |V|² 1_{|V| ≤ n} d(⟨M⟩ + ∑ |ΔM|²)`.

## References

* J. Mémin, *Espaces de semi martingales et changement de probabilité*, Z. Wahrsch. Verw. Gebiete
  52, 1980.
* J. Jacod, *Calcul stochastique et problèmes de martingales*, Lecture Notes in Math. 714.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {ι Ω G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

section Boundedness

/-- **Boundedness of the integrals against a semimartingale**: for every `T` and `δ > 0` there is
`a < ∞` such that `P(sup_{t ≤ T} ‖(∫ K dZ)_t‖ ≥ a) ≤ δ` for every predictable real process `K`
with `|K| ≤ 1`. This follows from the inequality of Lenglart type
`ProbabilityTheory.measure_le_iSup_stochIntegral_le` for a control process of `Z`. -/
lemma IsSemimartingale.exists_measure_le_iSup_stochIntegral_le {Z : ι → Ω → G}
    (hZ : IsSemimartingale Z 𝓕 P) (T : ι) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ a : ℝ≥0∞, a ≠ ∞ ∧ ∀ K : ι → Ω → ℝ, IsStronglyPredictable 𝓕 K → (∀ t ω, |K t ω| ≤ 1) →
      P {ω | a ≤ ⨆ (t : ι) (_ : t ≤ T),
        ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K Z 𝓕 P t ω‖ₑ} ≤ δ := by
  obtain ⟨C, hC⟩ := hZ.exists_isControlProcess (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  -- the control at time `T` is finite, so `P(n ≤ C_T²) → 0`
  set f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (C T ω) ^ 2
  have hf_meas : Measurable f :=
    (((hC.adapted T).mono (𝓕.le T) le_rfl).ennreal_ofReal).pow_const 2
  have h_lim : Tendsto (fun n : ℕ ↦ P {ω | (n : ℝ≥0∞) ≤ f ω}) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := P) (s := fun n : ℕ ↦ {ω | (n : ℝ≥0∞) ≤ f ω})
      (fun n ↦ (measurableSet_le measurable_const hf_meas).nullMeasurableSet)
      (fun n m hnm ω (hω : (m : ℝ≥0∞) ≤ f ω) ↦ (Nat.cast_le.2 hnm).trans hω)
      ⟨0, measure_ne_top _ _⟩
    have h_empty : (⋂ n : ℕ, {ω | (n : ℝ≥0∞) ≤ f ω}) = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hω ↦ ?_
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.pow_ne_top ENNReal.ofReal_ne_top :
        f ω ≠ ∞)
      exact absurd (mem_iInter.1 hω n) (not_le.2 hn)
    rw [h_empty, measure_empty] at h
    exact h
  obtain ⟨n₀, hn₀⟩ := (ENNReal.tendsto_atTop_zero.1 h_lim) (δ / 2) hδ2
  -- the first term of the inequality of Lenglart type
  obtain ⟨m₀, hm₀⟩ := (ENNReal.tendsto_atTop_zero.1 (ENNReal.tendsto_div_natCast_sq_nhds_zero
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n₀) (measure_ne_top P univ)))) (δ / 2) hδ2
  refine ⟨(max m₀ 1 : ℕ), ENNReal.natCast_ne_top _, fun K hK hK1 ↦ ?_⟩
  have hK_le (t : ι) (ω : Ω) : ‖K t ω‖ ≤ 1 := (Real.norm_eq_abs _).trans_le (hK1 t ω)
  have h_pos : ((max m₀ 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  refine (ProbabilityTheory.measure_le_iSup_stochIntegral_le hZ.isRightContinuous
    hZ.stronglyMeasurable hC (IsControlIntegrable.of_bound hK hK_le) T h_pos
    (ENNReal.natCast_ne_top _) n₀).trans ?_
  calc (n₀ : ℝ≥0∞) * P univ / ((max m₀ 1 : ℕ) : ℝ≥0∞) ^ 2
        + P {ω | (n₀ : ℝ≥0∞) ≤ ENNReal.ofReal (C T ω) *
          ∫⁻ s in Ioc ⊥ T, ‖K s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (C · ω))}
      ≤ δ / 2 + δ / 2 := by
        refine add_le_add (hm₀ _ (le_max_left _ _)) ?_
        · refine (measure_mono fun ω hω ↦ ?_).trans (hn₀ n₀ le_rfl)
          refine (show (n₀ : ℝ≥0∞) ≤ _ from hω).trans ?_
          change _ ≤ ENNReal.ofReal (C T ω) ^ 2
          rw [sq]
          gcongr
          calc ∫⁻ s in Ioc ⊥ T, ‖K s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (C · ω))
              ≤ ∫⁻ s in Ioc ⊥ T, 1 ∂(stieltjesMeasureOfMono (C · ω)) := by
                refine lintegral_mono fun s ↦ ?_
                rw [← one_pow (M := ℝ≥0∞) 2]
                refine pow_le_pow_left₀ zero_le ?_ 2
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_one.2 (hK_le s ω)
            _ ≤ ENNReal.ofReal (C T ω) := by
                rw [setLIntegral_const, one_mul,
                  stieltjesMeasureOfMono_Ioc (hC.monotone ω) (hC.isRightContinuous ω)]
                exact ENNReal.ofReal_le_ofReal (sub_le_self _ (hC.nonneg ⊥ ω))
    _ = δ := ENNReal.add_halves δ

/-- **Boundedness along a Cauchy sequence in the Émery topology**: if the semimartingales `Y n`
form a Cauchy sequence in the Émery topology, then for every `T` and `δ > 0` there is `a < ∞` such
that `P(sup_{t ≤ T} ‖(∫ K dY n)_t‖ ≥ a) ≤ δ` for every `n` and every predictable real process `K`
with `|K| ≤ 1`. -/
lemma CauchyEmery.exists_measure_le_iSup_stochIntegral_le {Y : ℕ → ι → Ω → G}
    (h : CauchyEmery 𝓕 P Y) (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P) (T : ι) {δ : ℝ≥0∞}
    (hδ : 0 < δ) :
    ∃ a : ℝ≥0∞, a ≠ ∞ ∧ ∀ n, ∀ K : ι → Ω → ℝ, IsStronglyPredictable 𝓕 K →
      (∀ t ω, |K t ω| ≤ 1) → P {ω | a ≤ ⨆ (t : ι) (_ : t ≤ T),
        ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (Y n) 𝓕 P t ω‖ₑ} ≤ δ := by
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  -- a rank after which the integrals against the differences are small
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h.2 T 1 one_pos).eventually (ge_mem_nhds hδ2))
  set N₀ := max N.1 N.2
  -- bounds for each process
  choose a ha_top ha using fun n ↦ (hY n).exists_measure_le_iSup_stochIntegral_le T hδ2
  set A := (Finset.range (N₀ + 1)).sup a
  have hA_top : A ≠ ∞ :=
    ((Finset.sup_lt_iff (bot_lt_top : (⊥ : ℝ≥0∞) < ⊤)).2
      fun n _ ↦ (ha_top n).lt_top).ne
  refine ⟨A + 1, ENNReal.add_ne_top.2 ⟨hA_top, ENNReal.one_ne_top⟩, fun n K hK hK1 ↦ ?_⟩
  have hK_le (t : ι) (ω : Ω) : ‖K t ω‖ ≤ 1 := (Real.norm_eq_abs _).trans_le (hK1 t ω)
  have hK_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖K s ω‖) '' Iic t) :=
    ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hK_le s ω⟩
  have ha_le {m : ℕ} (hm : m ≤ N₀) : a m ≤ A := Finset.le_sup (Finset.mem_range.2 (by omega))
  by_cases hn : n ≤ N₀
  · refine (measure_mono ?_).trans ((ha n K hK hK1).trans ENNReal.half_le_self)
    intro ω hω
    exact ((ha_le hn).trans le_self_add).trans hω
  rw [not_le] at hn
  -- the integral against `Y n` is the sum of the integrals against `Y n - Y N₀` and `Y N₀`
  have h_diff : P {ω | 1 ≤ ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral
      (ContinuousLinearMap.lsmul ℝ ℝ) K (fun t ω ↦ Y n t ω - Y N₀ t ω) 𝓕 P t ω‖ₑ} ≤ δ / 2 := by
    have := hN (n, N₀) ⟨(le_max_left _ _).trans hn.le, le_max_right _ _⟩
    simp only at this
    refine le_trans ?_ this
    apply le_iSup₂_of_le K hK
    apply le_iSup_of_le hK1
    exact le_rfl
  have hD : IsSemimartingale (fun t ω ↦ Y n t ω - Y N₀ t ω) 𝓕 P := (hY n).sub (hY N₀)
  have h_add := hD.stochIntegral_add_right (B := ContinuousLinearMap.lsmul ℝ ℝ) (hY N₀) hK hK_bdd
  have h_eq : (fun t ω ↦ Y n t ω - Y N₀ t ω) + Y N₀ = Y n := by
    ext t ω
    simp
  rw [h_eq] at h_add
  have h_sub : ∀ᵐ ω ∂P, ω ∈ {ω | A + 1 ≤ ⨆ (t : ι) (_ : t ≤ T),
      ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (Y n) 𝓕 P t ω‖ₑ} →
      ω ∈ {ω | 1 ≤ ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
          (fun t ω ↦ Y n t ω - Y N₀ t ω) 𝓕 P t ω‖ₑ}
        ∪ {ω | a N₀ ≤ ⨆ (t : ι) (_ : t ≤ T),
          ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (Y N₀) 𝓕 P t ω‖ₑ} := by
    filter_upwards [h_add] with ω hω hmem
    by_contra h_not
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at h_not hmem
    refine absurd hmem (not_le.2 ?_)
    calc ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (Y n) 𝓕 P t ω‖ₑ
        ≤ (⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
            (fun t ω ↦ Y n t ω - Y N₀ t ω) 𝓕 P t ω‖ₑ)
          + ⨆ (t : ι) (_ : t ≤ T),
            ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (Y N₀) 𝓕 P t ω‖ₑ := by
          refine iSup₂_le fun t ht ↦ ?_
          rw [hω t]
          exact (eNorm_add_le _ _).trans (add_le_add (le_iSup₂ (f := fun t (_ : t ≤ T) ↦
            ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
              (fun t ω ↦ Y n t ω - Y N₀ t ω) 𝓕 P t ω‖ₑ) t ht)
            (le_iSup₂ (f := fun t (_ : t ≤ T) ↦
              ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (Y N₀) 𝓕 P t ω‖ₑ) t ht))
      _ < 1 + a N₀ := ENNReal.add_lt_add h_not.1 h_not.2
      _ ≤ A + 1 := by
          rw [add_comm]
          exact add_le_add_left (ha_le (le_refl _)) _
  calc P {ω | A + 1 ≤ ⨆ (t : ι) (_ : t ≤ T),
        ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (Y n) 𝓕 P t ω‖ₑ}
      ≤ δ / 2 + δ / 2 := (measure_mono_ae h_sub).trans ((measure_union_le _ _).trans
        (add_le_add h_diff (ha N₀ K hK hK1)))
    _ = δ := ENNReal.add_halves δ

/-- Along a Cauchy sequence of semimartingales in the Émery topology, the increments
`Y n - Y n ⊥` form a Cauchy sequence for the convergence uniformly on compacts in probability. -/
lemma CauchyEmery.tendsto_measure_iSup_sub {Y : ℕ → ι → Ω → G} (h : CauchyEmery 𝓕 P Y)
    (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P) (T : ι) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun p : ℕ × ℕ ↦ P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T),
      ‖(Y p.1 t ω - Y p.1 ⊥ ω) - (Y p.2 t ω - Y p.2 ⊥ ω)‖ₑ}) atTop (𝓝 0) := by
  set K₁ : ι → Ω → ℝ := fun s _ ↦ if (s : WithTop ι) ≤ ⊥ then 0 else 1 with hK₁_def
  have h_eq : uncurry K₁ = (({⊥} : Set ι) ×ˢ (univ : Set Ω))ᶜ.indicator 1 := by
    ext ⟨s, ω⟩
    by_cases hs : s = ⊥ <;> simp [hK₁_def, hs]
  have hK₁ : IsStronglyPredictable 𝓕 K₁ := by
    rw [IsStronglyPredictable, h_eq]
    exact stronglyMeasurable_one.indicator
      (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).compl
  have hK₁1 (t : ι) (ω : Ω) : |K₁ t ω| ≤ 1 := by
    simp only [hK₁_def]
    split_ifs <;> simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.2 T ε hε)
    (fun _ ↦ zero_le) fun p ↦ ?_
  refine (measure_mono_ae ?_).trans (le_iSup₂_of_le K₁ hK₁ (le_iSup_of_le hK₁1 le_rfl))
  filter_upwards [((hY p.1).sub (hY p.2)).ae_stochIntegral_const
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)) (1 : ℝ)] with ω hω hmem
  refine (show ε ≤ _ from hmem).trans (le_of_eq (iSup_congr fun t ↦ iSup_congr fun _ ↦ ?_))
  have hω' : stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K₁
      (fun t ω ↦ Y p.1 t ω - Y p.2 t ω) 𝓕 P t ω
      = ContinuousLinearMap.lsmul ℝ ℝ (1 : ℝ) ((Y p.1 - Y p.2) t ω - (Y p.1 - Y p.2) ⊥ ω) :=
    hω t
  rw [hω']
  simp only [Pi.sub_apply, ContinuousLinearMap.lsmul_apply, one_smul]
  congr 1
  abel

omit [MeasurableSpace ι] [BorelSpace ι] [InnerProductSpace ℝ G] [CompleteSpace G]
  [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- A sequence of processes which is Cauchy for the convergence uniformly on compacts in
probability has a subsequence which is almost surely uniformly Cauchy on every `Iic T`. -/
lemma exists_subseq_ae_uniformCauchySeqOn {Z : ℕ → ι → Ω → G}
    (h : ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε → Tendsto (fun p : ℕ × ℕ ↦
      P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T), ‖Z p.1 t ω - Z p.2 t ω‖ₑ}) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P, ∀ T, UniformCauchySeqOn (fun k t ↦ Z (φ k) t ω) atTop (Iic T) := by
  have : Nonempty ι := ⟨⊥⟩
  obtain ⟨u, hu_mono, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  set e : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((1 / 2) ^ k) with he_def
  have he_pos (k : ℕ) : 0 < e k := ENNReal.ofReal_pos.2 (by positivity)
  -- ranks after which the processes are close on `Iic (u k)` with high probability
  have hN (k : ℕ) : ∃ N : ℕ, ∀ n m, N ≤ n → N ≤ m →
      P {ω | e k ≤ ⨆ (t : ι) (_ : t ≤ u k), ‖Z n t ω - Z m t ω‖ₑ} ≤ e k := by
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((h (u k) (e k) (he_pos k)).eventually (ge_mem_nhds (he_pos k)))
    exact ⟨max N.1 N.2, fun n m hn hm ↦
      hN (n, m) ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hm⟩⟩
  choose N hN using hN
  set φ : ℕ → ℕ := fun k ↦ Nat.rec (N 0) (fun k φk ↦ max (N (k + 1)) (φk + 1)) k
  have hφ_succ (k : ℕ) : φ (k + 1) = max (N (k + 1)) (φ k + 1) := rfl
  have hφ_ge (k : ℕ) : N k ≤ φ k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_left _ _
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
    rw [hφ_succ]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  -- Borel-Cantelli
  set E : ℕ → Set Ω :=
    fun k ↦ {ω | e k ≤ ⨆ (t : ι) (_ : t ≤ u k), ‖Z (φ (k + 1)) t ω - Z (φ k) t ω‖ₑ}
  have hE (k : ℕ) : P (E k) ≤ e k :=
    hN k _ _ ((hφ_ge k).trans (hφ_mono.monotone (Nat.le_succ k))) (hφ_ge k)
  have h_sum : ∑' k, P (E k) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hE)
    rw [he_def, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  refine ⟨φ, hφ_mono, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_limsup_atTop_eq_zero h_sum)]
    with ω hω T
  rw [mem_limsup_iff_frequently_mem, not_frequently] at hω
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hω.and (hu.eventually_ge_atTop T))
  -- the increments are small after `k₀`
  have h_step (k : ℕ) (hk : k₀ ≤ k) (t : ι) (ht : t ≤ T) :
      dist (Z (φ k) t ω) (Z (φ (k + 1)) t ω) < (1 / 2) ^ k := by
    obtain ⟨hk_E, hk_T⟩ := hk₀ k hk
    have h_lt : ‖Z (φ (k + 1)) t ω - Z (φ k) t ω‖ₑ < e k :=
      lt_of_le_of_lt (le_iSup₂ (f := fun t (_ : t ≤ u k) ↦
        ‖Z (φ (k + 1)) t ω - Z (φ k) t ω‖ₑ) t (ht.trans hk_T)) (not_le.1 hk_E)
    rw [dist_comm, ← edist_lt_ofReal, eDist_eq_eNorm_sub]
    exact h_lt
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  have h_bound {m n : ℕ} (hmn : m ≤ n) (hm : max k₀ n₀ ≤ m) (t : ι) (ht : t ≤ T) :
      dist (Z (φ m) t ω) (Z (φ n) t ω) < ε := by
    calc dist (Z (φ m) t ω) (Z (φ n) t ω)
        ≤ ∑ i ∈ Finset.Ico m n, dist (Z (φ i) t ω) (Z (φ (i + 1)) t ω) :=
          dist_le_Ico_sum_dist (fun k ↦ Z (φ k) t ω) hmn
      _ ≤ ∑ i ∈ Finset.Ico m n, (1 / 2 : ℝ) ^ i := Finset.sum_le_sum fun i hi ↦
          (h_step i ((le_max_left _ _).trans (hm.trans (Finset.mem_Ico.1 hi).1)) t ht).le
      _ ≤ 2 * (1 / 2) ^ m := sum_Ico_geometric_two_le m n
      _ ≤ 2 * (1 / 2) ^ n₀ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num)
          (by norm_num) ((le_max_right _ _).trans hm)) (by norm_num)
      _ < ε := by linarith
  refine ⟨max k₀ n₀, fun m hm n hn t ht ↦ ?_⟩
  rcases le_total m n with hmn | hnm
  · exact h_bound hmn hm t ht
  · rw [dist_comm]
    exact h_bound hnm hn t ht

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] in
/-- Along a sequence of càdlàg functions which is uniformly Cauchy on `Iic T`, with jumps
`Δ g k = 1_{|v| ≤ c k} v Δx` for `c k → ∞`, the jumps `v Δx` of absolute value larger than `1`
are finitely many before `T`. -/
lemma finite_setOf_one_lt_abs_mul_jump {g : ℕ → ι → ℝ} (hg : ∀ k, IsCadlag (g k))
    {v x : ι → ℝ} {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hg_jump : ∀ k s, Δ (g k) s = (if |v s| ≤ c k then v s else 0) * Δ x s) {T : ι}
    (hg_cauchy : UniformCauchySeqOn g atTop (Iic T)) :
    ({s | 1 < |v s * Δ x s|} ∩ Iic T).Finite := by
  obtain ⟨k₀, hk₀⟩ := Metric.uniformCauchySeqOn_iff.1 hg_cauchy (1 / 4) (by norm_num)
  refine ((hg k₀).finite_setOf_le_norm_jump_inter_Iic one_pos T).subset
    fun s ⟨hs, hsT⟩ ↦ ⟨?_, hsT⟩
  have hs' : 1 < |v s * Δ x s| := hs
  -- the truncation level `c k₀` is above `|v s|`
  have hv : |v s| ≤ c k₀ := by
    by_contra hv
    rw [not_le] at hv
    obtain ⟨k, hk_c, hk⟩ := ((hc.eventually_ge_atTop |v s|).and (eventually_ge_atTop k₀)).exists
    have h_jump : Δ (g k - g k₀) s = v s * Δ x s := by
      rw [jump_sub ((hg k).tendsto_nhdsLT s) ((hg k₀).tendsto_nhdsLT s), hg_jump, hg_jump]
      simp [hk_c, not_le.2 hv]
    have h_le : ‖Δ (g k - g k₀) s‖ ≤ 2 * (1 / 4) := norm_jump_le fun r hr ↦ by
      rw [Pi.sub_apply, ← dist_eq_norm]
      exact (hk₀ k hk k₀ le_rfl r (hr.trans hsT)).le
    rw [h_jump, Real.norm_eq_abs] at h_le
    linarith
  change 1 ≤ ‖Δ (g k₀) s‖
  rw [hg_jump, Real.norm_eq_abs]
  simp only [hv, ite_true]
  exact hs'.le

end Boundedness

/-! ### Removing the large jumps -/

section JumpRemoval

/-- **Removing the large jumps**: let `X` be an adapted process with càdlàg paths and `V` a
predictable process such that almost surely the jumps `B (V, ΔX)` of norm larger than `1` are
finitely many on compacts. There is an adapted process `J` with finite variation and càdlàg paths,
vanishing at `⊥`, against which `V` is integrable along every path, such that almost surely the
jumps of `X - J` and `B (V, Δ(X - J))` have norm at most `1`. -/
lemma _root_.MeasureTheory.StronglyAdapted.exists_jump_le_one {E F H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup H] [NormedSpace ℝ H] (B : E →L[ℝ] F →L[ℝ] H)
    {X : ι → Ω → F} (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    {V : ι → Ω → E} (hV : IsStronglyPredictable 𝓕 V)
    (h_fin : ∀ᵐ ω ∂P, ∀ T, ({s | 1 < ‖B (V s ω) (Δ (X · ω) s)‖} ∩ Iic T).Finite) :
    ∃ J : ι → Ω → F, StronglyAdapted 𝓕 J ∧ HasFiniteVariation J ∧ (∀ ω, IsCadlag (J · ω)) ∧
      J ⊥ = 0 ∧ StieltjesIntegrable V J ∧ ∀ᵐ ω ∂P, ∀ s,
        ‖Δ (X · ω) s - Δ (J · ω) s‖ ≤ 1 ∧ ‖B (V s ω) (Δ (X · ω) s - Δ (J · ω) s)‖ ≤ 1 := by
  classical
  obtain ⟨N₀, hN₀_sub, -, hN₀⟩ := exists_measurable_superset_of_null (ae_iff.1 h_fin)
  have hN₀_bot : MeasurableSet[𝓕 ⊥] N₀ := Filtration.IsComplete.measurableSet_of_null hN₀ ⊥
  have h_good (ω : Ω) (hω : ω ∉ N₀) (T : ι) :
      ({s | 1 < ‖B (V s ω) (Δ (X · ω) s)‖} ∩ Iic T).Finite :=
    not_not.1 (fun h ↦ hω (hN₀_sub h)) T
  -- the progressive process whose values larger than `1` mark the large jumps
  set W : ι → Ω → ℝ := fun t ω ↦ if ω ∈ N₀ then 0 else
    max ‖Δ (X · ω) t‖ ‖B (V t ω) (Δ (X · ω) t)‖ with hW_def
  have hΔ := hX.isStronglyProgressive_jump hX_cadlag
  have hVp := hV.isStronglyProgressive
  have hW : IsStronglyProgressive 𝓕 W := fun i ↦ by
    have hN : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 i)]
        {p : Iic i × Ω | p.2 ∈ N₀} := measurable_snd (𝓕.mono bot_le _ hN₀_bot)
    exact (Measurable.ite hN measurable_const ((hΔ i).norm.measurable.max
      (B.continuous₂.comp_stronglyMeasurable
        ((hVp i).prodMk (hΔ i))).norm.measurable)).stronglyMeasurable
  set J₀ : Set (ι × Ω) := {p | 1 < W p.1 p.2}
  have hJ₀ : ProgMeasurableSet J₀ 𝓕 := measurableSet_Ioi.progMeasurableSet_preimage hW
  have hJ₀_fin (ω : Ω) (b : ι) : ({s | (s, ω) ∈ J₀} ∩ Iic b).Finite := by
    by_cases hω : ω ∈ N₀
    · refine (finite_empty).subset fun s ⟨hs, _⟩ ↦ ?_
      have hs' : 1 < W s ω := hs
      simp only [hW_def, hω, ite_true] at hs'
      norm_num at hs'
    refine (((hX_cadlag ω).finite_setOf_le_norm_jump_inter_Iic one_pos b).union
      (h_good ω hω b)).subset fun s ⟨hs, hsb⟩ ↦ ?_
    have hs' : 1 < W s ω := hs
    simp only [hW_def, hω, ite_false] at hs'
    rcases lt_max_iff.1 hs' with h | h
    · exact Or.inl ⟨h.le, hsb⟩
    · exact Or.inr ⟨h, hsb⟩
  obtain ⟨J, hJ_ad, hJ_fv, hJ_cadlag, hJ_bot, hJ_jump, T, ξ, hT, hJ_eq⟩ :=
    exists_jump_eq_ite_mem (P := P) hX hX_cadlag hJ₀ hJ₀_fin
  have hV_path (ω : Ω) : StronglyMeasurable (V · ω) :=
    (hV.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right
  refine ⟨J, hJ_ad, hJ_fv, hJ_cadlag, hJ_bot, fun ω t ↦ ?_, ?_⟩
  · rw [hJ_eq]
    exact integrable_stieltjesMeasureIic_sumSingleJump hT ω t (hV_path ω)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN₀] with ω hω s
  rw [hJ_jump ω s]
  split_ifs with hs
  · simp
  · have hs' : ¬ 1 < W s ω := hs
    simp only [hW_def, hω, ite_false] at hs'
    rw [not_lt, max_le_iff] at hs'
    simpa using hs'

/-- **Canonical decomposition with bounded jumps**: a semimartingale `X` with almost surely
`‖ΔX‖ ≤ 1` has a canonical decomposition `X = X_⊥ + M + A` with `A` predictable with
`‖ΔA‖ ≤ 1` almost surely, and `M` a locally square-integrable martingale with càdlàg paths, whose
jumps are bounded by `2`. -/
lemma IsSemimartingale.exists_isLocallySquareIntegrable_of_jump_le_one {X : ι → Ω → G}
    (hX : IsSemimartingale X 𝓕 P) (h_jump : ∀ᵐ ω ∂P, ∀ s, ‖Δ (X · ω) s‖ ≤ 1) :
    ∃ M A : ι → Ω → G, IsSemimartingaleDecomposition X M A 𝓕 P ∧ IsStronglyPredictable 𝓕 A ∧
      HasLocallyIntegrableVariation A 𝓕 P ∧ IsLocallySquareIntegrable M 𝓕 P ∧
      StronglyAdapted 𝓕 M ∧ (∀ ω, IsCadlag (M · ω)) ∧ ∀ᵐ ω ∂P, ∀ s, ‖Δ (A · ω) s‖ ≤ 1 := by
  have hspec : IsSpecialSemimartingale X 𝓕 P := hX.isSpecialSemimartingale_of_jump_le (C := 1)
    (by filter_upwards [h_jump] with ω hω s using hω s)
  obtain ⟨M, A, hd, hA_pred, hA_liv⟩ := hspec.exists_isStronglyPredictable
  have hA_fv := hd.hasFiniteVariation
  have hM_eq : M = fun t ω ↦ X t ω - X ⊥ ω - A t ω := hd.localMartingale_eq
  set X' : ι → Ω → G := fun t ω ↦ X t ω - X ⊥ ω with hX'_def
  have hX'_ad : StronglyAdapted 𝓕 X' :=
    hX.stronglyAdapted.sub fun t ↦ (hX.stronglyAdapted ⊥).mono (𝓕.mono bot_le)
  have hX'_cadlag (ω : Ω) : IsCadlag (X' · ω) := (hX.isCadlag ω).sub IsCadlag.const
  have hX'_jump (ω : Ω) (s : ι) : Δ (X' · ω) s = Δ (X · ω) s := by
    rw [show (X' · ω) = (X · ω) - fun _ ↦ X ⊥ ω from rfl,
      jump_sub ((hX.isCadlag ω).tendsto_nhdsLT s) ⟨_, tendsto_const_nhds⟩, jump_const, sub_zero]
  have hX'MA : X' - A = M := by
    ext t ω
    simp [hX'_def, hM_eq]
  have hM_ad : StronglyAdapted 𝓕 M := hX'MA ▸ hX'_ad.sub hd.stronglyAdapted
  have hM_cadlag (ω : Ω) : IsCadlag (M · ω) :=
    hX'MA ▸ (hX'_cadlag ω).sub (hA_fv.isCadlag ω)
  have hM_jump_eq (ω : Ω) (s : ι) : Δ (M · ω) s = Δ (X · ω) s - Δ (A · ω) s := by
    rw [← hX'MA, show ((X' - A) · ω) = (X' · ω) - (A · ω) from rfl,
      jump_sub ((hX'_cadlag ω).tendsto_nhdsLT s) ((hA_fv.isCadlag ω).tendsto_nhdsLT s), hX'_jump]
  -- the jumps of `A`
  have hA_jump := IsLocalMartingale.ae_norm_jump_le (X := X') (C := A)
    (by rw [hX'MA]; exact hd.isLocalMartingale) hX'_ad hX'_cadlag hA_pred hA_fv hA_liv
    (K := 1) (by
      filter_upwards [h_jump] with ω hω t
      rw [hX'_jump]
      exact hω t)
  -- `M` is locally square integrable
  have hM_loc : IsLocallySquareIntegrable M 𝓕 P := by
    refine hd.isLocalMartingale.isLocallySquareIntegrable_of_jump_le zero_le_two ?_
    filter_upwards [h_jump, hA_jump] with ω h1 h2 t
    rw [hM_jump_eq]
    calc ‖Δ (X · ω) t - Δ (A · ω) t‖ ≤ ‖Δ (X · ω) t‖ + ‖Δ (A · ω) t‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (h1 t) (h2 t)
      _ = 2 := by norm_num
  exact ⟨M, A, hd, hA_pred, hA_liv, hM_loc, hM_ad, hM_cadlag, hA_jump⟩

end JumpRemoval

/-! ### Maximality for real semimartingales -/

section Real

variable {X V : ι → Ω → ℝ}

/-- **Finitely many large jumps**: if the integrals `Y n` of the truncations `V 1_{|V| ≤ n}` against
a real semimartingale `X` form a Cauchy sequence in the Émery topology, then almost surely the jumps
`V ΔX` of absolute value larger than `1` are finitely many on every `Iic T`. A subsequence of the
`Y n` is almost surely uniformly Cauchy on compacts, and its jumps are `V 1_{|V| ≤ n} ΔX`. -/
lemma CauchyEmery.ae_finite_setOf_one_lt_abs_mul_jump (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) {Y : ℕ → ι → Ω → ℝ} (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t, Y n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun t ω ↦ if |V t ω| ≤ n then V t ω else 0) X 𝓕 P t ω)
    (h : CauchyEmery 𝓕 P Y) :
    ∀ᵐ ω ∂P, ∀ T, ({s | 1 < |V s ω * Δ (X · ω) s|} ∩ Iic T).Finite := by
  set Z : ℕ → ι → Ω → ℝ := fun n t ω ↦ Y n t ω - Y n ⊥ ω
  obtain ⟨φ, hφ, h_ae⟩ := exists_subseq_ae_uniformCauchySeqOn (P := P) (Z := Z)
    (h.tendsto_measure_iSup_sub hY)
  -- the jumps of the integrals of the truncations
  have h_jump (n : ℕ) : ∀ᵐ ω ∂P, ∀ s,
      Δ (Y n · ω) s = (if |V s ω| ≤ n then V s ω else 0) * Δ (X · ω) s := by
    have hVI : IsStochIntegrable (ContinuousLinearMap.lsmul ℝ ℝ)
        (fun t ω ↦ if |V t ω| ≤ n then V t ω else 0) X 𝓕 P :=
      hX.isStochIntegrable_of_bddAbove (hV.ite_abs_le n) fun ω t ↦ ⟨n, fun _ ⟨s, _, hs⟩ ↦ by
        rw [← hs]
        change ‖if |V s ω| ≤ n then V s ω else 0‖ ≤ n
        rw [Real.norm_eq_abs]
        split_ifs with h
        · exact h
        · simp⟩
    filter_upwards [hY_eq n, hX.ae_jump_stochIntegral hVI] with ω h1 h2 s
    have h_path : (Y n · ω) = (stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
        (fun t ω ↦ if |V t ω| ≤ n then V t ω else 0) X 𝓕 P · ω) := funext h1
    rw [h_path, h2 s, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  filter_upwards [h_ae, ae_all_iff.2 h_jump] with ω h1 h2 T
  refine finite_setOf_one_lt_abs_mul_jump (g := fun k t ↦ Z (φ k) t ω)
    (fun k ↦ ((hY (φ k)).isCadlag ω).sub IsCadlag.const) (c := fun k ↦ (φ k : ℝ))
    (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop) (fun k s ↦ ?_) (h1 T)
  have h_eq : (fun t ↦ Z (φ k) t ω) = (Y (φ k) · ω) - fun _ ↦ Y (φ k) ⊥ ω := rfl
  rw [h_eq, jump_sub (((hY (φ k)).isCadlag ω).tendsto_nhdsLT s) ⟨_, tendsto_const_nhds⟩,
    jump_const, sub_zero, h2 (φ k) s]

/-- **Removing the large jumps**: if almost surely the jumps `V ΔX` of absolute value larger than
`1` are finitely many on compacts, there is an adapted process `J` with finite variation and càdlàg
paths, vanishing at `⊥`, against which `V` is integrable along every path, such that almost surely
the jumps of `X - J` and of `V (X - J)` are bounded by `1`. -/
lemma IsSemimartingale.exists_jump_le_one (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V)
    (h_fin : ∀ᵐ ω ∂P, ∀ T, ({s | 1 < |V s ω * Δ (X · ω) s|} ∩ Iic T).Finite) :
    ∃ J : ι → Ω → ℝ, StronglyAdapted 𝓕 J ∧ HasFiniteVariation J ∧ (∀ ω, IsCadlag (J · ω)) ∧
      J ⊥ = 0 ∧ StieltjesIntegrable V J ∧ ∀ᵐ ω ∂P, ∀ s,
        |Δ (X · ω) s - Δ (J · ω) s| ≤ 1 ∧ |V s ω * (Δ (X · ω) s - Δ (J · ω) s)| ≤ 1 := by
  obtain ⟨J, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hX.stronglyAdapted.exists_jump_le_one (P := P)
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) hX.isCadlag hV (by
      simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, Real.norm_eq_abs] using h_fin)
  refine ⟨J, h₁, h₂, h₃, h₄, h₅, ?_⟩
  filter_upwards [h₆] with ω hω s
  simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, Real.norm_eq_abs] using hω s

/-- **Jumps of the predictable part against a bounded integrand**: let `X = X_⊥ + M + A` with `M`
a locally square-integrable martingale with càdlàg paths and `A` predictable. For a bounded
predictable `V'` with almost surely `|V' ΔX| ≤ 1`, almost surely `|V' ΔA| ≤ 1`: `V' ΔA` is the jump
of the predictable part `∫ V' dA` of `∫ V' dM + ∫ V' dA`, whose jumps `V' ΔX` are bounded by `1`. -/
lemma IsSemimartingaleDecomposition.ae_abs_mul_jump_le_one {M A : ι → Ω → ℝ}
    (hd : IsSemimartingaleDecomposition X M A 𝓕 P) (hA_pred : IsStronglyPredictable 𝓕 A)
    (hM_loc : IsLocallySquareIntegrable M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) {V' : ι → Ω → ℝ} (hV' : IsStronglyPredictable 𝓕 V')
    {c : ℝ} (hV'_le : ∀ t ω, |V' t ω| ≤ c)
    (h_jump : ∀ᵐ ω ∂P, ∀ s, |V' s ω * Δ (X · ω) s| ≤ 1) :
    ∀ᵐ ω ∂P, ∀ t, |V' t ω * Δ (A · ω) t| ≤ 1 := by
  have hA_fv := hd.hasFiniteVariation
  have hV'_le' (t : ι) (ω : Ω) : ‖V' t ω‖ ≤ c := (Real.norm_eq_abs _).trans_le (hV'_le t ω)
  have hMs : IsSemimartingale M 𝓕 P :=
    IsLocalMartingale.isSemimartingale hd.isLocalMartingale hM_ad hM_cadlag
  -- the integral `Y = ∫ V' dM` and the predictable process `C = ∫ V' dA`
  obtain ⟨Y, hY_loc, hY_ad, hY_cadlag, -, hY_eq⟩ :=
    hM_loc.exists_isLocallySquareIntegrable_stochIntegral
      (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) hM_ad hM_cadlag hV' hV'_le'
  have hV'A : StieltjesIntegrable V' A := hV'.isStronglyProgressive.stieltjesIntegrable hA_fv
    fun ω t ↦ ⟨c, fun s _ ↦ hV'_le' s ω⟩
  set C := stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ) V' A with hC_def
  have hC_pred : IsStronglyPredictable 𝓕 C :=
    hA_fv.isStronglyPredictable_stieltjesIntegralProcess hA_pred hV' hV'A
  have hC_fv : HasFiniteVariation C := hasFiniteVariation_stieltjesIntegralProcess hA_fv hV'A
  have hC_cadlag (ω : Ω) : IsCadlag (C · ω) := isCadlag_stieltjesIntegralProcess hA_fv hV'A ω
  have hYC : (Y + C) - C = Y := by
    ext t ω
    simp
  have hV'I : IsStochIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) V' M 𝓕 P :=
    hMs.isStochIntegrable_of_bddAbove hV' fun ω t ↦ ⟨c, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hV'_le' s ω⟩
  -- the jumps of `Y + C` are `V' ΔX`
  have h_jZ : ∀ᵐ ω ∂P, ∀ t, ‖Δ ((Y + C) · ω) t‖ ≤ 1 := by
    filter_upwards [hY_eq, hMs.ae_jump_stochIntegral hV'I, h_jump] with ω h1 h2 h3 t
    have hY_path : (Y · ω) = (stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) V' M 𝓕 P · ω) :=
      funext h1
    rw [show ((Y + C) · ω) = (Y · ω) + (C · ω) from rfl,
      jump_add ((hY_cadlag ω).tendsto_nhdsLT t) ((hC_cadlag ω).tendsto_nhdsLT t), hY_path,
      h2 t, hC_def, jump_stieltjesIntegralProcess hA_fv hV'A ω t]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← mul_add, ← hd.jump_eq_add hM_cadlag ω t, Real.norm_eq_abs]
    exact h3 t
  -- the predictable part `C` of `Y + C` has jumps bounded by `1`
  have h := IsLocalMartingale.ae_norm_jump_le (X := Y + C) (C := C)
    (by rw [hYC]; exact hY_loc.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩)
    (hY_ad.add hC_pred.stronglyAdapted) (fun ω ↦ (hY_cadlag ω).add (hC_cadlag ω)) hC_pred hC_fv
    (ProbabilityTheory.IsStronglyPredictable.hasLocallyIntegrableVariation hC_pred hC_fv) h_jZ
  filter_upwards [h] with ω hω t
  have := hω t
  rwa [hC_def, jump_stieltjesIntegralProcess hA_fv hV'A ω t, ContinuousLinearMap.lsmul_apply,
    smul_eq_mul, Real.norm_eq_abs] at this

/-- **Canonical decomposition with bounded jumps**: for a real semimartingale `X` with almost surely
`|ΔX| ≤ 1` and `|V ΔX| ≤ 1`, the canonical decomposition `X = X_⊥ + M + A` has a locally
square-integrable martingale part `M` with càdlàg paths and a predictable finite variation part `A`
with almost surely `|ΔA| ≤ 1` and `|V ΔA| ≤ 1`. The bound on `V ΔA` comes from the jumps of the
predictable parts `∫ V 1_{|V| ≤ n} dA` of the integrals `∫ V 1_{|V| ≤ n} dX`. -/
lemma IsSemimartingale.exists_decomposition_of_jump_le_one (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V)
    (h_jump : ∀ᵐ ω ∂P, ∀ s, |Δ (X · ω) s| ≤ 1 ∧ |V s ω * Δ (X · ω) s| ≤ 1) :
    ∃ M A : ι → Ω → ℝ, IsSemimartingaleDecomposition X M A 𝓕 P ∧ IsStronglyPredictable 𝓕 A ∧
      HasLocallyIntegrableVariation A 𝓕 P ∧ IsLocallySquareIntegrable M 𝓕 P ∧
      StronglyAdapted 𝓕 M ∧ (∀ ω, IsCadlag (M · ω)) ∧
      ∀ᵐ ω ∂P, ∀ s, |Δ (A · ω) s| ≤ 1 ∧ |V s ω * Δ (A · ω) s| ≤ 1 := by
  obtain ⟨M, A, hd, hA_pred, hA_liv, hM_loc, hM_ad, hM_cadlag, hA_jump⟩ :=
    hX.exists_isLocallySquareIntegrable_of_jump_le_one (by
      filter_upwards [h_jump] with ω hω s
      rw [Real.norm_eq_abs]
      exact (hω s).1)
  -- `|V ΔA| ≤ 1`, from the jumps of the predictable parts of the integrals of the truncations
  have hVA_n (n : ℕ) : ∀ᵐ ω ∂P, ∀ t,
      |(if |V t ω| ≤ n then V t ω else 0) * Δ (A · ω) t| ≤ 1 := by
    refine hd.ae_abs_mul_jump_le_one hA_pred hM_loc hM_ad hM_cadlag (hV.ite_abs_le n) (c := n)
      (fun t ω ↦ ?_) ?_
    · split_ifs with h
      · exact h
      · simp
    · filter_upwards [h_jump] with ω hω s
      split_ifs
      · exact (hω s).2
      · simp
  refine ⟨M, A, hd, hA_pred, hA_liv, hM_loc, hM_ad, hM_cadlag, ?_⟩
  filter_upwards [hA_jump, ae_all_iff.2 hVA_n] with ω h1 h2 s
  refine ⟨(Real.norm_eq_abs _).symm.trans_le (h1 s), ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge |V s ω|
  have := h2 n s
  simp only [hn, ite_true] at this
  exact this

/-- The integral of `K` against `Z = ∫ V' dX` splits along a decomposition
`X - J = (X - J)_⊥ + M + A`, for an adapted process `J` with finite variation: it is
`L + ∫ W dA + ∫ W dJ` for `W = K V'` and a process `L` indistinguishable from `∫ W dM`. -/
lemma IsSemimartingale.ae_stochIntegral_eq_add_add (hX : IsSemimartingale X 𝓕 P) {J M A : ι → Ω → ℝ}
    (hJ_ad : StronglyAdapted 𝓕 J) (hJ_fv : HasFiniteVariation J)
    (hd : IsSemimartingaleDecomposition (fun t ω ↦ X t ω - J t ω) M A 𝓕 P)
    (hM_ad : StronglyAdapted 𝓕 M) (hM_cadlag : ∀ ω, IsCadlag (M · ω)) {K V' W : ι → Ω → ℝ}
    (hK : IsStronglyPredictable 𝓕 K) (hK_le : ∀ t ω, |K t ω| ≤ 1)
    (hV' : IsStronglyPredictable 𝓕 V') {c : ℝ} (hV'_le : ∀ t ω, |V' t ω| ≤ c)
    (hW_eq : ∀ t ω, K t ω * V' t ω = W t ω) {Z : ι → Ω → ℝ}
    (hZ_rc : ∀ ω, IsRightContinuous (Z · ω)) (hZ_meas : ∀ t, StronglyMeasurable (Z t))
    (hZ_eq : ∀ᵐ ω ∂P, ∀ t,
      Z t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) V' X 𝓕 P t ω)
    {L : ι → Ω → ℝ}
    (hL_eq : ∀ᵐ ω ∂P, ∀ t, L t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) W M 𝓕 P t ω) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K Z 𝓕 P t ω
      = L t ω + stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ) W A t ω
        + stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ) W J t ω := by
  set B₀ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ with hB₀
  have hW : IsStronglyPredictable 𝓕 W := by
    have : W = fun t ω ↦ K t ω * V' t ω := funext fun t ↦ funext fun ω ↦ (hW_eq t ω).symm
    rw [this]
    exact hK.mul hV'
  have hW_le (t : ι) (ω : Ω) : ‖W t ω‖ ≤ c := by
    rw [← hW_eq, Real.norm_eq_abs, abs_mul]
    calc |K t ω| * |V' t ω| ≤ 1 * c :=
          mul_le_mul (hK_le t ω) (hV'_le t ω) (abs_nonneg _) zero_le_one
      _ = c := one_mul c
  have h_bdd {U : ι → Ω → ℝ} {c' : ℝ} (hU : ∀ t ω, ‖U t ω‖ ≤ c') (ω : Ω) (t : ι) :
      BddAbove ((fun s ↦ ‖U s ω‖) '' Iic t) := ⟨c', fun _ ⟨s, _, hs⟩ ↦ hs ▸ hU s ω⟩
  have hK_le' (t : ι) (ω : Ω) : ‖K t ω‖ ≤ 1 := (Real.norm_eq_abs _).trans_le (hK_le t ω)
  have hV'_le' (t : ι) (ω : Ω) : ‖V' t ω‖ ≤ c := (Real.norm_eq_abs _).trans_le (hV'_le t ω)
  have hJs : IsSemimartingale J 𝓕 P := hJ_fv.isSemimartingale hJ_ad
  have hX's : IsSemimartingale (fun t ω ↦ X t ω - J t ω) 𝓕 P := hX.sub hJs
  have hA_fv := hd.hasFiniteVariation
  have hAs : IsSemimartingale A 𝓕 P := hA_fv.isSemimartingale hd.stronglyAdapted
  have hMs : IsSemimartingale M 𝓕 P :=
    IsLocalMartingale.isSemimartingale hd.isLocalMartingale hM_ad hM_cadlag
  -- associativity
  have h_assoc := hX.ae_stochIntegral_stochIntegral (B := B₀) (B₁ := B₀) (B₃ := B₀) (B₄ := B₀)
    (fun x y z ↦ by simp [hB₀, mul_assoc]) hV' (h_bdd hV'_le') hZ_rc hZ_meas hZ_eq hK
    (h_bdd hK_le')
  have h_W : (fun s ω ↦ B₀ (K s ω) (V' s ω)) = W := by
    ext s ω
    simp [hB₀, hW_eq]
  rw [h_W] at h_assoc
  -- additivity in the integrator, `X = (X - J) + J` and `X - J = M + A` up to a constant
  have h_X : (fun t ω ↦ X t ω - J t ω) + J = X := by
    ext t ω
    simp
  have h_add₁ := hX's.stochIntegral_add_right (B := B₀) hJs hW (h_bdd hW_le)
  rw [h_X] at h_add₁
  have h_congr := stochIntegral_congr (B := B₀) (V := W) (X := M + A)
    (Y := fun t ω ↦ X t ω - J t ω) (hMs.add hAs).isRightContinuous (hMs.add hAs).stronglyMeasurable
    hX's.isRightContinuous hX's.stronglyMeasurable
    ((hMs.add hAs).isStochIntegrable_of_bddAbove hW (h_bdd hW_le))
    (ae_of_all _ fun ω t ↦ by
      simp only [Pi.add_apply]
      rw [hd.eq_add t ω, hd.eq_add ⊥ ω, hd.localMartingale_bot, hd.finiteVariation_bot]
      simp only [Pi.zero_apply, add_zero]
      ring)
  have h_add₂ := hMs.stochIntegral_add_right (B := B₀) hAs hW (h_bdd hW_le)
  -- the Stieltjes integrals against `A` and `J`
  have h_FV {D : ι → Ω → ℝ} (hD_ad : StronglyAdapted 𝓕 D) (hD : HasFiniteVariation D) :=
    hD.stochIntegral_ae_eq_stieltjesIntegralProcess (B := B₀) (P := P) hD_ad hW
      (IsControlIntegrable.of_bound (A := variationProcess D ⊥) hW hW_le).lintegral_ne_top
  filter_upwards [h_assoc, h_add₁, h_congr, h_add₂, h_FV hd.stronglyAdapted hA_fv,
    h_FV hJ_ad hJ_fv, hL_eq] with ω h1 h2 h3 h4 h5 h6 h7 t
  rw [h1 t, h2 t, h3 t, h4 t, h5 t, h6 t, h7 t]

omit [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- If `∫ K₀ dA = |A|` along almost every path, then `∫ K₀ |V'| dA = ∫ |V'| d|A|`, for a bounded
predictable process `V'`. -/
lemma HasFiniteVariation.ae_stieltjesIntegralProcess_mul_abs_eq
    {A K₀ V' : ι → Ω → ℝ} (hA_fv : HasFiniteVariation A) (hK₀ : IsStronglyPredictable 𝓕 K₀)
    (hK₀_le : ∀ t ω, |K₀ t ω| ≤ 1)
    (hK₀A : ∀ᵐ ω ∂P, ∀ t, stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ) K₀ A t ω
      = variationProcess A ⊥ t ω)
    (hV' : IsStronglyPredictable 𝓕 V') {c : ℝ} (hV'_le : ∀ t ω, |V' t ω| ≤ c) :
    ∀ᵐ ω ∂P, ∀ t, stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ)
        (fun t ω ↦ K₀ t ω * |V' t ω|) A t ω
      = stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ) (fun t ω ↦ |V' t ω|)
        (variationProcess A ⊥) t ω := by
  set B₀ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ with hB₀
  filter_upwards [hK₀A] with ω hω t
  have hf := hA_fv.locallyBoundedVariationOn ω
  have hf_rc := hA_fv.isRightContinuous ω
  have hK₀_int (s : ι) : (stieltjesMeasureIic (A · ω) s).Integrable (K₀ · ω) :=
    (integrable_const (1 : ℝ)).mono'
      (hK₀.isStronglyProgressive.aestronglyMeasurable_stieltjesMeasureIic hA_fv ω s)
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hK₀_le x ω))
  have hV'_meas :
      AEStronglyMeasurable (fun s ↦ |V' s ω|) (stieltjesMeasureIic (A · ω) t).variation :=
    (hV'.isStronglyProgressive.aestronglyMeasurable_stieltjesMeasureIic hA_fv ω t).norm
  have h_path : (variationProcess A ⊥ · ω) = stieltjesIntegral B₀ (K₀ · ω) (A · ω) := by
    funext s
    rw [← hω s, stieltjesIntegralProcess_apply]
  rw [stieltjesIntegralProcess_apply, stieltjesIntegralProcess_apply, h_path,
    stieltjesIntegral_assoc (B₁ := B₀) (B₂ := B₀) (B₃ := B₀) (B₄ := B₀)
      (fun x y z ↦ by simp [hB₀, mul_assoc]) hf hf_rc hK₀_int hV'_meas
      ((integrable_const (max c 0)).mono' (hV'_meas.norm.mul
        (hK₀.isStronglyProgressive.aestronglyMeasurable_stieltjesMeasureIic hA_fv ω t).norm)
        (ae_of_all _ fun x ↦ ?_))]
  · congr 1
    funext s
    simp [hB₀, mul_comm]
  · rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]
    calc |V' x ω| * |K₀ x ω| ≤ max c 0 * 1 :=
          mul_le_mul ((hV'_le x ω).trans (le_max_left _ _)) (hK₀_le x ω) (abs_nonneg _)
            (le_max_right _ _)
      _ = max c 0 := mul_one _

/-- **Domination of `∫ |V'| d|A|`** (Mémin), for a bounded predictable `V'` with `Z = ∫ V' dX`,
along a decomposition `X - J = (X - J)_⊥ + M + A` with `A` predictable and `|V' Δ(X - J)| ≤ 1`, `K₀`
being a predictable sign with `∫ K₀ dA = |A|`. For `K = ± K₀` with the sign of `V'`,
`∫ K dZ = L + ∫ |V'| d|A| + ∫ K V' dJ` with `L` a local martingale, so that the domination lemma
bounds `P(∫_{(⊥, T]} |V'| d|A| ≥ b)` by the probability that `∫ K dZ` is large on `[⊥, T]`. -/
private lemma exists_measure_le_stieltjesIntegralProcess_abs (hX : IsSemimartingale X 𝓕 P)
    {J M A : ι → Ω → ℝ} (hJ_ad : StronglyAdapted 𝓕 J) (hJ_fv : HasFiniteVariation J)
    (hd : IsSemimartingaleDecomposition (fun t ω ↦ X t ω - J t ω) M A 𝓕 P)
    (hM_loc : IsLocallySquareIntegrable M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hA_pred : IsStronglyPredictable 𝓕 A)
    {K₀ : ι → Ω → ℝ} (hK₀ : IsStronglyPredictable 𝓕 K₀) (hK₀_le : ∀ t ω, |K₀ t ω| ≤ 1)
    (hK₀A : ∀ᵐ ω ∂P, ∀ t, stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ) K₀ A t ω
      = variationProcess A ⊥ t ω)
    {V' : ι → Ω → ℝ} (hV' : IsStronglyPredictable 𝓕 V') {c : ℝ} (hV'_le : ∀ t ω, |V' t ω| ≤ c)
    (h_jump : ∀ᵐ ω ∂P, ∀ s, |V' s ω * (Δ (X · ω) s - Δ (J · ω) s)| ≤ 1)
    {Z : ι → Ω → ℝ} (hZ : IsSemimartingale Z 𝓕 P)
    (hZ_eq : ∀ᵐ ω ∂P, ∀ t, Z t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) V' X 𝓕 P t ω)
    (T : ι) {a : ℝ} (ha : 0 ≤ a) {b : ℝ≥0∞} (hb : b ≠ 0) :
    ∃ K : ι → Ω → ℝ, IsStronglyPredictable 𝓕 K ∧ (∀ t ω, |K t ω| ≤ 1) ∧
      P {ω | b ≤ ENNReal.ofReal (stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ)
        (fun t ω ↦ |V' t ω|) (variationProcess A ⊥) T ω)}
      ≤ P {ω | ENNReal.ofReal a ≤ (⨆ (t : ι) (_ : t ≤ T),
          ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K Z 𝓕 P t ω‖ₑ)
          + ∫⁻ s in Ioc ⊥ T, ‖V' s ω‖ₑ ∂(stieltjesMeasureOfMono (variationProcess J ⊥ · ω))}
        + ENNReal.ofReal (a + 1) * P univ / b := by
  -- the integrand `K = ± K₀` and `W = K V' = K₀ |V'|`
  set K : ι → Ω → ℝ := fun t ω ↦ if 0 ≤ V' t ω then K₀ t ω else -K₀ t ω with hK_def
  set W : ι → Ω → ℝ := fun t ω ↦ K₀ t ω * |V' t ω| with hW_def
  have hK : IsStronglyPredictable 𝓕 K :=
    (Measurable.ite (measurableSet_le measurable_const hV'.measurable) hK₀.measurable
      hK₀.measurable.neg).stronglyMeasurable
  have hK_le (t : ι) (ω : Ω) : |K t ω| ≤ 1 := by
    simp only [hK_def]
    split_ifs
    · exact hK₀_le t ω
    · rw [abs_neg]
      exact hK₀_le t ω
  have hKV (t : ι) (ω : Ω) : K t ω * V' t ω = W t ω := by
    simp only [hK_def, hW_def]
    split_ifs with h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]
      ring
  have hW : IsStronglyPredictable 𝓕 W := by
    have h : W = fun t ω ↦ K t ω * V' t ω := funext fun t ↦ funext fun ω ↦ (hKV t ω).symm
    rw [h]
    exact hK.mul hV'
  have hW_abs (t : ι) (ω : Ω) : |W t ω| ≤ |V' t ω| := by
    rw [hW_def, abs_mul, abs_abs]
    calc |K₀ t ω| * |V' t ω| ≤ 1 * |V' t ω| :=
          mul_le_mul_of_nonneg_right (hK₀_le t ω) (abs_nonneg _)
      _ = |V' t ω| := one_mul _
  have hW_le (t : ι) (ω : Ω) : ‖W t ω‖ ≤ c :=
    (Real.norm_eq_abs _).trans_le ((hW_abs t ω).trans (hV'_le t ω))
  refine ⟨K, hK, hK_le, ?_⟩
  -- the local martingale part `L = ∫ W dM`
  have hA_fv := hd.hasFiniteVariation
  have hMs : IsSemimartingale M 𝓕 P :=
    IsLocalMartingale.isSemimartingale hd.isLocalMartingale hM_ad hM_cadlag
  obtain ⟨L, hL_loc, hL_ad, hL_cadlag, hL_bot, hL_eq⟩ :=
    hM_loc.exists_isLocallySquareIntegrable_stochIntegral
      (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) hM_ad hM_cadlag hW hW_le
  have hL : IsLocalMartingale L 𝓕 P := hL_loc.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩
  have h_split := hX.ae_stochIntegral_eq_add_add hJ_ad hJ_fv hd hM_ad hM_cadlag hK hK_le hV'
    hV'_le hKV hZ.isRightContinuous hZ.stronglyMeasurable hZ_eq hL_eq
  -- the increasing part `C = ∫ |V'| d|A|`
  set R := variationProcess A ⊥ with hR_def
  have hR_fv : HasFiniteVariation R := hA_fv.hasFiniteVariation_variationProcess
  have hR_pred : IsStronglyPredictable 𝓕 R := hA_fv.isStronglyPredictable_variationProcess hA_pred
  have hR_mono : ∀ ω, Monotone (R · ω) := hA_fv.monotone_variationProcess
  have hVabs : IsStronglyPredictable 𝓕 (fun t ω ↦ |V' t ω|) :=
    (continuous_abs.measurable.comp hV'.measurable).stronglyMeasurable
  have hVabsR : StieltjesIntegrable (fun t ω ↦ |V' t ω|) R :=
    hVabs.isStronglyProgressive.stieltjesIntegrable hR_fv fun ω t ↦ ⟨c, fun s _ ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      exact hV'_le s ω⟩
  set C := stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ) (fun t ω ↦ |V' t ω|) R
    with hC_def
  have hC_pred : IsStronglyPredictable 𝓕 C :=
    hR_fv.isStronglyPredictable_stieltjesIntegralProcess hR_pred hVabs hVabsR
  have hC_fv : HasFiniteVariation C := hasFiniteVariation_stieltjesIntegralProcess hR_fv hVabsR
  have hC_cadlag (ω : Ω) : IsCadlag (C · ω) := isCadlag_stieltjesIntegralProcess hR_fv hVabsR ω
  have hC_nonneg (t : ι) (ω : Ω) : 0 ≤ C t ω := by
    have h := stieltjesIntegralProcess_lsmul_flip_nonneg (fun ω ↦ hR_fv.isRightContinuous ω)
      hR_mono (h := fun t ω ↦ |V' t ω|) (fun t ω ↦ abs_nonneg _) t ω
    rwa [ContinuousLinearMap.lsmul_flip_self] at h
  have hCWA : ∀ᵐ ω ∂P, ∀ t,
      stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ) W A t ω = C t ω :=
    hA_fv.ae_stieltjesIntegralProcess_mul_abs_eq hK₀ hK₀_le hK₀A hV' hV'_le
  -- the jumps of `U = L + C` are `W Δ(X - J)`
  have hWA : StieltjesIntegrable W A :=
    hW.isStronglyProgressive.stieltjesIntegrable hA_fv fun ω t ↦ ⟨c, fun s _ ↦ hW_le s ω⟩
  have hWM : IsStochIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) W M 𝓕 P :=
    hMs.isStochIntegrable_of_bddAbove hW fun ω t ↦ ⟨c, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hW_le s ω⟩
  have h_dec_jump (ω : Ω) (t : ι) :
      Δ (X · ω) t - Δ (J · ω) t = Δ (M · ω) t + Δ (A · ω) t := by
    rw [← jump_sub ((hX.isCadlag ω).tendsto_nhdsLT t) ((hJ_fv.isCadlag ω).tendsto_nhdsLT t)]
    exact hd.jump_eq_add hM_cadlag ω t
  have h_jumpU : ∀ᵐ ω ∂P, ∀ t, |Δ (fun t ↦ L t ω + C t ω) t| ≤ 1 := by
    filter_upwards [hL_eq, hMs.ae_jump_stochIntegral hWM, hCWA, h_jump] with ω h1 h2 h3 h4 t
    have hL_path : (L · ω) = (stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) W M 𝓕 P · ω) :=
      funext h1
    have hC_path : (C · ω) = (stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ) W A · ω) :=
      funext fun s ↦ (h3 s).symm
    rw [show (fun t ↦ L t ω + C t ω) = (L · ω) + (C · ω) from rfl,
      jump_add ((hL_cadlag ω).tendsto_nhdsLT t) ((hC_cadlag ω).tendsto_nhdsLT t), hL_path,
      hC_path, h2 t, jump_stieltjesIntegralProcess hA_fv hWA ω t]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← mul_add, ← h_dec_jump ω t, abs_mul]
    calc |W t ω| * |Δ (X · ω) t - Δ (J · ω) t|
        ≤ |V' t ω| * |Δ (X · ω) t - Δ (J · ω) t| :=
          mul_le_mul_of_nonneg_right (hW_abs t ω) (abs_nonneg _)
      _ ≤ 1 := by
          rw [← abs_mul]
          exact h4 t
  -- the domination lemma
  have h_dom := measure_le_add_div_of_jump_le (U := fun t ω ↦ L t ω + C t ω) hL
    (ae_of_all _ fun ω ↦ congrFun hL_bot ω) (hL_ad.add hC_pred.stronglyAdapted)
    (fun ω ↦ (hL_cadlag ω).add (hC_cadlag ω))
    (ae_of_all _ fun ω ↦ by simp [hC_def, congrFun hL_bot ω]) hC_pred.stronglyAdapted
    (fun ω ↦ hC_fv.isRightContinuous ω) hC_nonneg (ae_of_all _ fun ω t ↦ rfl) zero_le_one h_jumpU
    ha T hb
  refine h_dom.trans (add_le_add (measure_mono_ae ?_) le_rfl)
  filter_upwards [h_split, hCWA] with ω h1 h2 hω
  refine (show ENNReal.ofReal a ≤ ⨆ (t : ι) (_ : t ≤ T), ‖L t ω + C t ω‖ₑ from hω).trans
    (iSup₂_le fun t ht ↦ ?_)
  have hLC : L t ω + C t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K Z 𝓕 P t ω
      - stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ) W J t ω := by
    rw [h1 t, h2 t]
    ring
  rw [hLC]
  refine eNorm_sub_le.trans (add_le_add ?_ ?_)
  · exact le_iSup₂ (f := fun (t : ι) (_ : t ≤ T) ↦
      ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K Z 𝓕 P t ω‖ₑ) t ht
  · exact enorm_stieltjesIntegralProcess_lsmul_le_setLIntegral hJ_fv hW_abs ht ω

/-- **Integrability against the predictable finite variation part** (Mémin), for a fixed `T`: if the
integrals `Y n` of the truncations `V 1_{|V| ≤ n}` form a Cauchy sequence in the Émery topology,
then `∫_{(⊥, T]} |V| d|A| < ∞` almost surely, along a decomposition `X - J = (X - J)_⊥ + M + A` with
`A` predictable and `|V Δ(X - J)| ≤ 1`, for `J` with finite variation and `V` integrable against
`J`. The integrals `∫_{(⊥, T]} |V| 1_{|V| ≤ n} d|A|` are bounded in probability uniformly in `n` by
`exists_measure_le_stieltjesIntegralProcess_abs`. -/
lemma CauchyEmery.measure_setLIntegral_variationProcess_eq_top (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) {Y : ℕ → ι → Ω → ℝ} (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t, Y n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun t ω ↦ if |V t ω| ≤ n then V t ω else 0) X 𝓕 P t ω)
    (h : CauchyEmery 𝓕 P Y) {J M A : ι → Ω → ℝ} (hJ_ad : StronglyAdapted 𝓕 J)
    (hJ_fv : HasFiniteVariation J) (hVJ : StieltjesIntegrable V J)
    (hd : IsSemimartingaleDecomposition (fun t ω ↦ X t ω - J t ω) M A 𝓕 P)
    (hM_loc : IsLocallySquareIntegrable M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hA_pred : IsStronglyPredictable 𝓕 A)
    (h_jump : ∀ᵐ ω ∂P, ∀ s, |V s ω * (Δ (X · ω) s - Δ (J · ω) s)| ≤ 1) (T : ι) :
    P {ω | ∫⁻ s in Ioc ⊥ T, ‖V s ω‖ₑ
      ∂(stieltjesMeasureOfMono (variationProcess A ⊥ · ω)) = ∞} = 0 := by
  have hA_fv := hd.hasFiniteVariation
  -- the sign of `dA`
  obtain ⟨K₀, hK₀, hK₀_le, hK₀A⟩ :=
    ProbabilityTheory.IsStronglyPredictable.exists_stieltjesIntegralProcess_eq_variationProcess
      (P := P) hA_pred hA_fv fun ω ↦ congrFun hd.finiteVariation_bot ω
  rw [ContinuousLinearMap.lsmul_flip_self] at hK₀A
  -- the truncations
  set Vn : ℕ → ι → Ω → ℝ := fun n t ω ↦ if |V t ω| ≤ n then V t ω else 0 with hVn_def
  have hVn (n : ℕ) : IsStronglyPredictable 𝓕 (Vn n) := hV.ite_abs_le n
  have hVn_le (n : ℕ) (t : ι) (ω : Ω) : |Vn n t ω| ≤ n := by
    simp only [hVn_def]
    split_ifs with h
    · exact h
    · simp
  have hVn_abs (n : ℕ) (t : ι) (ω : Ω) : |Vn n t ω| ≤ |V t ω| := by
    simp only [hVn_def]
    split_ifs <;> simp
  have hVn_mono (t : ι) (ω : Ω) : Monotone fun n ↦ |Vn n t ω| := fun n m hnm ↦ by
    simp only [hVn_def]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans (Nat.cast_le.2 hnm)) h2
    · simp
    · exact le_rfl
  have hVn_jump (n : ℕ) : ∀ᵐ ω ∂P, ∀ s, |Vn n s ω * (Δ (X · ω) s - Δ (J · ω) s)| ≤ 1 := by
    filter_upwards [h_jump] with ω hω s
    simp only [hVn_def]
    split_ifs
    · exact hω s
    · simp
  have hVn_path (n : ℕ) (ω : Ω) : Measurable fun t ↦ |Vn n t ω| :=
    continuous_abs.measurable.comp
      (((hVn n).mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right).measurable
  -- `ofReal (∫_{(⊥, T]} |Vn n| d|A|)` increases to `∫_{(⊥, T]} |V| d|A|`
  set R := variationProcess A ⊥ with hR_def
  have hR_fv : HasFiniteVariation R := hA_fv.hasFiniteVariation_variationProcess
  have hR_mono : ∀ ω, Monotone (R · ω) := hA_fv.monotone_variationProcess
  set C : ℕ → Ω → ℝ := fun n ω ↦ stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ)
    (fun t ω ↦ |Vn n t ω|) R T ω with hC_def
  have hC_eq (n : ℕ) (ω : Ω) : ENNReal.ofReal (C n ω)
      = ∫⁻ s in Ioc ⊥ T, ENNReal.ofReal |Vn n s ω| ∂(stieltjesMeasureOfMono (R · ω)) := by
    have h := ofReal_stieltjesIntegralProcess_eq_setLIntegral hR_fv.isRightContinuous hR_mono
      (h := fun t ω ↦ |Vn n t ω|) (fun ω ↦ hVn_path n ω) (fun t ω ↦ abs_nonneg _) (hVn_le n) T ω
    rwa [ContinuousLinearMap.lsmul_flip_self] at h
  have h_sup (ω : Ω) : ∫⁻ s in Ioc ⊥ T, ‖V s ω‖ₑ ∂(stieltjesMeasureOfMono (R · ω))
      = ⨆ n, ENNReal.ofReal (C n ω) := by
    simp_rw [hC_eq]
    rw [← lintegral_iSup (fun n ↦ (hVn_path n ω).ennreal_ofReal)
      (fun n m hnm s ↦ ENNReal.ofReal_le_ofReal (hVn_mono s ω hnm))]
    refine lintegral_congr fun s ↦ le_antisymm ?_ (iSup_le fun n ↦ ?_)
    · obtain ⟨n, hn⟩ := exists_nat_ge |V s ω|
      refine le_iSup_of_le n ?_
      simp [hVn_def, hn, Real.eNorm_eq_ofReal_abs]
    · rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hVn_abs n s ω)
  -- the bound on `∫_{(⊥, T]} |V| d|J|`
  set D : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ s in Ioc ⊥ T, ‖V s ω‖ₑ
    ∂(stieltjesMeasureOfMono (variationProcess J ⊥ · ω)) with hD_def
  have hD_meas : Measurable D := measurable_setLIntegral_Ioc_bot
    (hJ_fv.stronglyAdapted_variationProcess hJ_ad).adapted
    hJ_fv.hasFiniteVariation_variationProcess.isRightContinuous hJ_fv.monotone_variationProcess
    (f := fun p ↦ ‖V p.1 p.2‖ₑ) (hV.mono 𝓕.predictable_le_prod).measurable.eNorm T
  have hD_top (ω : Ω) : D ω ≠ ∞ := by
    have h := (hVJ ω T).2
    rw [HasFiniteIntegral, hJ_fv.variation_stieltjesMeasureIic_eq ω T] at h
    exact ((lintegral_mono_set Ioc_subset_Iic_self).trans_lt h).ne
  -- the integrals of the truncations are bounded in probability uniformly in `n`
  refine measure_eq_top_eq_zero_of_forall_measure_le (G := fun n ω ↦ ENNReal.ofReal (C n ω))
    (fun ω n m hnm ↦ ?_) h_sup fun δ hδ ↦ ?_
  · change ENNReal.ofReal (C n ω) ≤ ENNReal.ofReal (C m ω)
    rw [hC_eq, hC_eq]
    exact lintegral_mono fun s ↦ ENNReal.ofReal_le_ofReal (hVn_mono s ω hnm)
  obtain ⟨a₁, ha₁, h₁⟩ := h.exists_measure_le_iSup_stochIntegral_le hY T (ENNReal.half_pos hδ.ne')
  obtain ⟨a₂, ha₂, h₂⟩ := exists_measure_le_le_of_ae_ne_top (P := P) hD_meas.aemeasurable
    (ae_of_all _ hD_top) (ENNReal.half_pos hδ.ne')
  set a : ℝ := (a₁ + a₂).toReal
  have ha : ENNReal.ofReal a = a₁ + a₂ := ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨ha₁, ha₂⟩)
  refine ⟨ENNReal.ofReal (a + 1) * P univ,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P univ), fun b hb n ↦ ?_⟩
  obtain ⟨K, hK, hK_le, hK_bound⟩ := exists_measure_le_stieltjesIntegralProcess_abs hX hJ_ad
    hJ_fv hd hM_loc hM_ad hM_cadlag hA_pred hK₀ hK₀_le hK₀A (hVn n) (hVn_le n) (hVn_jump n)
    (hY n) (hY_eq n) T (a := a) ENNReal.toReal_nonneg hb
  refine hK_bound.trans (add_le_add ((measure_mono fun ω hω ↦ ?_).trans
    ((measure_union_le _ _).trans ((add_le_add (h₁ n K hK hK_le) h₂).trans_eq
      (ENNReal.add_halves δ)))) le_rfl)
  have hD' : ∫⁻ s in Ioc ⊥ T, ‖Vn n s ω‖ₑ ∂(stieltjesMeasureOfMono (variationProcess J ⊥ · ω))
      ≤ D ω := lintegral_mono fun s ↦ by
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hVn_abs n s ω)
  have hω' : ENNReal.ofReal a ≤ (⨆ (t : ι) (_ : t ≤ T),
      ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (Y n) 𝓕 P t ω‖ₑ)
      + ∫⁻ s in Ioc ⊥ T, ‖Vn n s ω‖ₑ ∂(stieltjesMeasureOfMono (variationProcess J ⊥ · ω)) :=
    hω
  rw [ha] at hω'
  by_contra hcon
  rw [mem_union, not_or] at hcon
  exact absurd (hω'.trans (add_le_add le_rfl hD'))
    (not_le.2 (ENNReal.add_lt_add (not_le.1 hcon.1) (not_le.1 hcon.2)))

/-- **Integrability against the predictable finite variation part** (Mémin): if the integrals `Y n`
of the truncations `V 1_{|V| ≤ n}` form a Cauchy sequence in the Émery topology, then almost surely
`∫_{(⊥, T]} |V| d|A| < ∞` for every `T`, along a decomposition `X - J = (X - J)_⊥ + M + A` with `A`
predictable and `|V Δ(X - J)| ≤ 1`, for `J` with finite variation and `V` integrable against `J`. -/
lemma CauchyEmery.ae_setLIntegral_variationProcess_ne_top (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) {Y : ℕ → ι → Ω → ℝ} (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t, Y n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun t ω ↦ if |V t ω| ≤ n then V t ω else 0) X 𝓕 P t ω)
    (h : CauchyEmery 𝓕 P Y) {J M A : ι → Ω → ℝ} (hJ_ad : StronglyAdapted 𝓕 J)
    (hJ_fv : HasFiniteVariation J) (hVJ : StieltjesIntegrable V J)
    (hd : IsSemimartingaleDecomposition (fun t ω ↦ X t ω - J t ω) M A 𝓕 P)
    (hM_loc : IsLocallySquareIntegrable M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hA_pred : IsStronglyPredictable 𝓕 A)
    (h_jump : ∀ᵐ ω ∂P, ∀ s, |V s ω * (Δ (X · ω) s - Δ (J · ω) s)| ≤ 1) :
    ∀ᵐ ω ∂P, ∀ T, ∫⁻ s in Ioc ⊥ T, ‖V s ω‖ₑ
      ∂(stieltjesMeasureOfMono (variationProcess A ⊥ · ω)) ≠ ∞ := by
  have : Nonempty ι := ⟨⊥⟩
  obtain ⟨u, -, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  have h_all : ∀ᵐ ω ∂P, ∀ k, ∫⁻ s in Ioc ⊥ (u k), ‖V s ω‖ₑ
      ∂(stieltjesMeasureOfMono (variationProcess A ⊥ · ω)) ≠ ∞ :=
    ae_all_iff.2 fun k ↦ measure_eq_zero_iff_ae_notMem.1
      (h.measure_setLIntegral_variationProcess_eq_top hX hV hY hY_eq hJ_ad hJ_fv hVJ hd hM_loc
        hM_ad hM_cadlag hA_pred h_jump (u k))
  filter_upwards [h_all] with ω hω T
  obtain ⟨k, hk⟩ := (hu.eventually_ge_atTop T).exists
  exact ne_top_of_le_ne_top (hω k) (lintegral_mono_set (Ioc_subset_Ioc_right hk))

/-- **Domination of `∫ |V'|² d(⟨M⟩ + ∑ |ΔM|²)`** (Mémin), for a bounded predictable `V'` with
`Z = ∫ V' dX`, along a decomposition `X - J = (X - J)_⊥ + M + A` with `M` locally square integrable,
`|V' Δ(X - J)| ≤ 1` and `|V' ΔA| ≤ 1`. The locally square-integrable martingale `W = ∫ V' dM` has
jumps bounded by `2`, `⟨W⟩ + ∑ |ΔW|² = ∫ |V'|² d(⟨M⟩ + ∑ |ΔM|²)`, and
`W = ∫ 1 dZ - ∫ V' dA - ∫ V' dJ`, so that `measure_le_add_div_of_isLocallySquareIntegrable` applies.
-/
private lemma measure_le_setLIntegral_sq (hX : IsSemimartingale X 𝓕 P)
    {J M A : ι → Ω → ℝ} (hJ_ad : StronglyAdapted 𝓕 J) (hJ_fv : HasFiniteVariation J)
    (hd : IsSemimartingaleDecomposition (fun t ω ↦ X t ω - J t ω) M A 𝓕 P)
    (hM_loc : IsLocallySquareIntegrable M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω))
    {V' : ι → Ω → ℝ} (hV' : IsStronglyPredictable 𝓕 V') {c : ℝ} (hV'_le : ∀ t ω, |V' t ω| ≤ c)
    (h_jump : ∀ᵐ ω ∂P, ∀ s,
      |V' s ω * (Δ (X · ω) s - Δ (J · ω) s)| ≤ 1 ∧ |V' s ω * Δ (A · ω) s| ≤ 1)
    {Z : ι → Ω → ℝ} (hZ : IsSemimartingale Z 𝓕 P)
    (hZ_eq : ∀ᵐ ω ∂P, ∀ t, Z t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) V' X 𝓕 P t ω)
    (T : ι) {a : ℝ} (ha : 0 ≤ a) {b : ℝ≥0∞} (hb : b ≠ 0) :
    P {ω | b ≤ ∫⁻ s in Ioc ⊥ T, ‖V' s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
        (fun s ↦ predQuadVariation M P 𝓕 s ω + jumpSqSumReal M s ω))}
      ≤ P {ω | ENNReal.ofReal a ≤ (⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral
          (ContinuousLinearMap.lsmul ℝ ℝ) (fun _ _ ↦ (1 : ℝ)) Z 𝓕 P t ω‖ₑ)
          + ∫⁻ s in Ioc ⊥ T, ‖V' s ω‖ₑ ∂(stieltjesMeasureOfMono (variationProcess A ⊥ · ω))
          + ∫⁻ s in Ioc ⊥ T, ‖V' s ω‖ₑ ∂(stieltjesMeasureOfMono (variationProcess J ⊥ · ω))}
        + 2 * ENNReal.ofReal ((a + 2) ^ 2) * P univ / b := by
  have hV'_le' (t : ι) (ω : Ω) : ‖V' t ω‖ ≤ c := (Real.norm_eq_abs _).trans_le (hV'_le t ω)
  have hMs : IsSemimartingale M 𝓕 P :=
    IsLocalMartingale.isSemimartingale hd.isLocalMartingale hM_ad hM_cadlag
  have hV'M : IsStochIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) V' M 𝓕 P :=
    hMs.isStochIntegrable_of_bddAbove hV' fun ω t ↦ ⟨c, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hV'_le' s ω⟩
  -- the locally square-integrable martingale `W = ∫ V' dM`
  obtain ⟨W, hW_loc, hW_ad, hW_cadlag, hW_bot, hW_eq⟩ :=
    hM_loc.exists_isLocallySquareIntegrable_stochIntegral
      (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) hM_ad hM_cadlag hV' hV'_le'
  have hW_jump : ∀ᵐ ω ∂P, ∀ t, Δ (W · ω) t = V' t ω * Δ (M · ω) t := by
    filter_upwards [hW_eq, hMs.ae_jump_stochIntegral hV'M] with ω h1 h2 t
    rw [show (W · ω) = (stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) V' M 𝓕 P · ω) from
      funext h1, h2 t, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hW_jump_le : ∀ᵐ ω ∂P, ∀ t, |Δ (W · ω) t| ≤ 2 := by
    filter_upwards [hW_jump, h_jump] with ω h1 h2 t
    have h_dec : Δ (M · ω) t = (Δ (X · ω) t - Δ (J · ω) t) - Δ (A · ω) t := by
      rw [← jump_sub ((hX.isCadlag ω).tendsto_nhdsLT t) ((hJ_fv.isCadlag ω).tendsto_nhdsLT t)]
      rw [show ((X · ω) - (J · ω)) = (fun s ↦ X s ω - J s ω) from rfl,
        hd.jump_eq_add hM_cadlag ω t]
      ring
    rw [h1 t, h_dec, mul_sub]
    calc |V' t ω * (Δ (X · ω) t - Δ (J · ω) t) - V' t ω * Δ (A · ω) t|
        ≤ |V' t ω * (Δ (X · ω) t - Δ (J · ω) t)| + |V' t ω * Δ (A · ω) t| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (h2 t).1 (h2 t).2
      _ = 2 := by norm_num
  have h_dom := measure_le_add_div_of_isLocallySquareIntegrable hW_loc hW_ad hW_cadlag
    (ae_of_all _ fun ω ↦ congrFun hW_bot ω) zero_le_two hW_jump_le ha T hb
  -- `⟨W⟩ + ∑ |ΔW|² = ∫ |V'|² d(⟨M⟩ + ∑ |ΔM|²)`
  have h_qv := hM_loc.ae_stieltjesIntegralProcess_eq_predQuadVariation
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ))
    (fun v x ↦ by simp [norm_mul]) hM_ad hM_cadlag hV' hV'_le' hW_loc hW_cadlag hW_eq
  obtain ⟨-, -, hK_eq, -, -⟩ :=
    isStronglyPredictable_stieltjesIntegralProcess_sq_norm (P := P) M hV' hV'_le'
  have h_left : ∀ᵐ ω ∂P, ∫⁻ s in Ioc ⊥ T, ‖V' s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
        (fun s ↦ predQuadVariation M P 𝓕 s ω + jumpSqSumReal M s ω))
      = ENNReal.ofReal (predQuadVariation W P 𝓕 T ω + jumpSqSumReal W T ω) := by
    filter_upwards [h_qv, hW_jump, hM_loc.ae_jumpSqSum_ne_top, hW_loc.ae_jumpSqSum_ne_top]
      with ω h1 h2 hM_fin hW_fin
    rw [setLIntegral_predQuadVariation_add_jumpSqSumReal,
      ENNReal.ofReal_add (predQuadVariation_nonneg T ω) (jumpSqSumReal_nonneg T ω), ← h1 T,
      hK_eq T ω]
    congr 1
    rw [setLIntegral_stieltjesMeasureOfMono_jumpSqSumReal hM_fin, jumpSqSumReal_of_ne_top hW_fin,
      ENNReal.ofReal_toReal (hW_fin T), jumpSqSum]
    refine tsum_congr fun s ↦ ?_
    rw [h2 s, eNorm_mul, mul_pow]
  -- `W = ∫ 1 dZ - ∫ V' dA - ∫ V' dJ`
  have h_split := hX.ae_stochIntegral_eq_add_add (K := fun _ _ ↦ (1 : ℝ)) hJ_ad hJ_fv hd hM_ad
    hM_cadlag stronglyMeasurable_const (fun _ _ ↦ by simp) hV' hV'_le (fun t ω ↦ one_mul _)
    hZ.isRightContinuous hZ.stronglyMeasurable hZ_eq hW_eq
  refine (measure_mono_ae ?_).trans (h_dom.trans (add_le_add (measure_mono_ae ?_) le_rfl))
  · filter_upwards [h_left] with ω hω h
    change b ≤ _ at h
    rwa [← hω]
  filter_upwards [h_split] with ω h1 hω
  change ENNReal.ofReal a ≤ ⨆ (t : ι) (_ : t ≤ T), ‖W t ω‖ₑ at hω
  refine hω.trans (iSup₂_le fun t ht ↦ ?_)
  have hW_t : W t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (fun _ _ ↦ (1 : ℝ)) Z 𝓕 P t ω
      - stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ) V' A t ω
      - stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ) V' J t ω := by
    rw [h1 t]
    ring
  rw [hW_t]
  refine eNorm_sub_le.trans (add_le_add (eNorm_sub_le.trans (add_le_add ?_ ?_)) ?_)
  · exact le_iSup₂ (f := fun (t : ι) (_ : t ≤ T) ↦ ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun _ _ ↦ (1 : ℝ)) Z 𝓕 P t ω‖ₑ) t ht
  · exact enorm_stieltjesIntegralProcess_lsmul_le_setLIntegral hd.hasFiniteVariation
      (fun _ _ ↦ le_rfl) ht ω
  · exact enorm_stieltjesIntegralProcess_lsmul_le_setLIntegral hJ_fv (fun _ _ ↦ le_rfl) ht ω

/-- **Square integrability against the martingale part** (Mémin), for a fixed `T`: if the integrals
`Y n` of the truncations `V 1_{|V| ≤ n}` form a Cauchy sequence in the Émery topology, then
`∫_{(⊥, T]} |V|² d(⟨M⟩ + ∑ |ΔM|²) < ∞` almost surely, along a decomposition
`X - J = (X - J)_⊥ + M + A` with `M` locally square integrable, `A` predictable, `|V Δ(X - J)| ≤ 1`
and `|V ΔA| ≤ 1`, for `J` with finite variation and `V` integrable against `J`. The integrals of
`|V|² 1_{|V| ≤ n}` are bounded in probability uniformly in `n` by `measure_le_setLIntegral_sq`. -/
lemma CauchyEmery.measure_setLIntegral_sq_eq_top (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) {Y : ℕ → ι → Ω → ℝ} (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t, Y n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun t ω ↦ if |V t ω| ≤ n then V t ω else 0) X 𝓕 P t ω)
    (h : CauchyEmery 𝓕 P Y) {J M A : ι → Ω → ℝ} (hJ_ad : StronglyAdapted 𝓕 J)
    (hJ_fv : HasFiniteVariation J) (hVJ : StieltjesIntegrable V J)
    (hd : IsSemimartingaleDecomposition (fun t ω ↦ X t ω - J t ω) M A 𝓕 P)
    (hM_loc : IsLocallySquareIntegrable M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hA_pred : IsStronglyPredictable 𝓕 A)
    (h_jump : ∀ᵐ ω ∂P, ∀ s,
      |V s ω * (Δ (X · ω) s - Δ (J · ω) s)| ≤ 1 ∧ |V s ω * Δ (A · ω) s| ≤ 1) (T : ι) :
    P {ω | ∫⁻ s in Ioc ⊥ T, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation M P 𝓕 s ω + jumpSqSumReal M s ω)) = ∞} = 0 := by
  have hA_fv := hd.hasFiniteVariation
  have hF_ae := h.ae_setLIntegral_variationProcess_ne_top hX hV hY hY_eq hJ_ad hJ_fv hVJ hd hM_loc
    hM_ad hM_cadlag hA_pred (by filter_upwards [h_jump] with ω hω s using (hω s).1)
  -- the truncations
  set Vn : ℕ → ι → Ω → ℝ := fun n t ω ↦ if |V t ω| ≤ n then V t ω else 0 with hVn_def
  have hVn (n : ℕ) : IsStronglyPredictable 𝓕 (Vn n) := hV.ite_abs_le n
  have hVn_le (n : ℕ) (t : ι) (ω : Ω) : |Vn n t ω| ≤ n := by
    simp only [hVn_def]
    split_ifs with h
    · exact h
    · simp
  have hVn_abs (n : ℕ) (t : ι) (ω : Ω) : ‖Vn n t ω‖ₑ ≤ ‖V t ω‖ₑ := by
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [hVn_def]
    split_ifs <;> simp
  have hVn_mono (t : ι) (ω : Ω) : Monotone fun n ↦ ‖Vn n t ω‖ₑ := fun n m hnm ↦ by
    simp only [hVn_def]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans (Nat.cast_le.2 hnm)) h2
    · simp
    · exact le_rfl
  have hVn_jump (n : ℕ) : ∀ᵐ ω ∂P, ∀ s, |Vn n s ω * (Δ (X · ω) s - Δ (J · ω) s)| ≤ 1 ∧
      |Vn n s ω * Δ (A · ω) s| ≤ 1 := by
    filter_upwards [h_jump] with ω hω s
    simp only [hVn_def]
    split_ifs
    · exact hω s
    · simp
  have hVn_path (n : ℕ) (ω : Ω) : Measurable fun t ↦ ‖Vn n t ω‖ₑ ^ 2 :=
    ((((hVn n).mono 𝓕.predictable_le_prod).comp_measurable
      measurable_prodMk_right).measurable.eNorm).pow_const 2
  -- `∫_{(⊥, T]} |Vn n|² dμ` increases to `∫_{(⊥, T]} |V|² dμ`
  set μ : Ω → Measure ι := fun ω ↦ stieltjesMeasureOfMono
    (fun s ↦ predQuadVariation M P 𝓕 s ω + jumpSqSumReal M s ω)
  set G : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ∫⁻ s in Ioc ⊥ T, ‖Vn n s ω‖ₑ ^ 2 ∂(μ ω)
  have h_sup (ω : Ω) : ∫⁻ s in Ioc ⊥ T, ‖V s ω‖ₑ ^ 2 ∂(μ ω) = ⨆ n, G n ω := by
    rw [← lintegral_iSup (hVn_path · ω) (fun n m hnm s ↦ pow_le_pow_left₀ zero_le
      (hVn_mono s ω hnm) 2)]
    refine lintegral_congr fun s ↦ le_antisymm ?_ (iSup_le fun n ↦ pow_le_pow_left₀ zero_le
      (hVn_abs n s ω) 2)
    obtain ⟨n, hn⟩ := exists_nat_ge |V s ω|
    exact le_iSup_of_le n (by simp [hVn_def, hn])
  -- the bounds on `∫_{(⊥, T]} |V| d|A|` and `∫_{(⊥, T]} |V| d|J|`
  set F : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ s in Ioc ⊥ T, ‖V s ω‖ₑ
    ∂(stieltjesMeasureOfMono (variationProcess A ⊥ · ω))
  have hV_meas : Measurable fun p : ι × Ω ↦ ‖V p.1 p.2‖ₑ :=
    (hV.mono 𝓕.predictable_le_prod).measurable.eNorm
  have hF_meas : Measurable F := measurable_setLIntegral_Ioc_bot
    (hA_fv.stronglyAdapted_variationProcess hd.stronglyAdapted).adapted
    hA_fv.hasFiniteVariation_variationProcess.isRightContinuous hA_fv.monotone_variationProcess
    hV_meas T
  have hF_top : ∀ᵐ ω ∂P, F ω ≠ ∞ := by
    filter_upwards [hF_ae] with ω hω using hω T
  set D : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ s in Ioc ⊥ T, ‖V s ω‖ₑ
    ∂(stieltjesMeasureOfMono (variationProcess J ⊥ · ω)) with hD_def
  have hD_meas : Measurable D := measurable_setLIntegral_Ioc_bot
    (hJ_fv.stronglyAdapted_variationProcess hJ_ad).adapted
    hJ_fv.hasFiniteVariation_variationProcess.isRightContinuous hJ_fv.monotone_variationProcess
    hV_meas T
  have hD_top (ω : Ω) : D ω ≠ ∞ := by
    have h := (hVJ ω T).2
    rw [HasFiniteIntegral, hJ_fv.variation_stieltjesMeasureIic_eq ω T] at h
    exact ((lintegral_mono_set Ioc_subset_Iic_self).trans_lt h).ne
  -- the integrals of the truncations are bounded in probability uniformly in `n`
  refine measure_eq_top_eq_zero_of_forall_measure_le (G := G) (fun ω n m hnm ↦
    lintegral_mono fun s ↦ pow_le_pow_left₀ zero_le (hVn_mono s ω hnm) 2) h_sup fun δ hδ ↦ ?_
  have hδ3 : 0 < δ / 3 := ENNReal.div_pos hδ.ne' ENNReal.ofNat_ne_top
  obtain ⟨a₁, ha₁, h₁⟩ := h.exists_measure_le_iSup_stochIntegral_le hY T hδ3
  obtain ⟨a₂, ha₂, h₂⟩ :=
    exists_measure_le_le_of_ae_ne_top (P := P) hF_meas.aemeasurable hF_top hδ3
  obtain ⟨a₃, ha₃, h₃⟩ :=
    exists_measure_le_le_of_ae_ne_top (P := P) hD_meas.aemeasurable (ae_of_all _ hD_top) hδ3
  set a : ℝ := (a₁ + a₂ + a₃).toReal
  have ha : ENNReal.ofReal a = a₁ + a₂ + a₃ :=
    ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ha₁, ha₂⟩, ha₃⟩)
  refine ⟨2 * ENNReal.ofReal ((a + 2) ^ 2) * P univ, ENNReal.mul_ne_top (ENNReal.mul_ne_top
    ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) (measure_ne_top P univ), fun b hb n ↦ ?_⟩
  refine (measure_le_setLIntegral_sq hX hJ_ad hJ_fv hd hM_loc hM_ad hM_cadlag (hVn n)
    (hVn_le n) (hVn_jump n) (hY n) (hY_eq n) T (a := a) ENNReal.toReal_nonneg hb).trans
    (add_le_add ((measure_mono fun ω hω ↦ ?_).trans ((measure_union_le _ _).trans
      ((add_le_add ((measure_union_le _ _).trans (add_le_add
        (h₁ n (fun _ _ ↦ (1 : ℝ)) stronglyMeasurable_const fun _ _ ↦ by simp) h₂)) h₃).trans_eq
        (ENNReal.add_thirds δ)))) le_rfl)
  have hF' : ∫⁻ s in Ioc ⊥ T, ‖Vn n s ω‖ₑ ∂(stieltjesMeasureOfMono (variationProcess A ⊥ · ω))
      ≤ F ω := lintegral_mono fun s ↦ hVn_abs n s ω
  have hD' : ∫⁻ s in Ioc ⊥ T, ‖Vn n s ω‖ₑ ∂(stieltjesMeasureOfMono (variationProcess J ⊥ · ω))
      ≤ D ω := lintegral_mono fun s ↦ hVn_abs n s ω
  have hω' : ENNReal.ofReal a ≤ (⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral
        (ContinuousLinearMap.lsmul ℝ ℝ) (fun _ _ ↦ (1 : ℝ)) (Y n) 𝓕 P t ω‖ₑ)
      + ∫⁻ s in Ioc ⊥ T, ‖Vn n s ω‖ₑ ∂(stieltjesMeasureOfMono (variationProcess A ⊥ · ω))
      + ∫⁻ s in Ioc ⊥ T, ‖Vn n s ω‖ₑ ∂(stieltjesMeasureOfMono (variationProcess J ⊥ · ω)) :=
    hω
  rw [ha] at hω'
  by_contra hcon
  rw [mem_union, mem_union, not_or, not_or] at hcon
  exact absurd (hω'.trans (add_le_add (add_le_add le_rfl hF') hD'))
    (not_le.2 (ENNReal.add_lt_add (ENNReal.add_lt_add (not_le.1 hcon.1.1) (not_le.1 hcon.1.2))
      (not_le.1 hcon.2)))

/-- **Square integrability against the martingale part** (Mémin): if the integrals `Y n` of the
truncations `V 1_{|V| ≤ n}` form a Cauchy sequence in the Émery topology, then almost surely
`∫_{(⊥, T]} |V|² d(⟨M⟩ + ∑ |ΔM|²) < ∞` for every `T`, along a decomposition
`X - J = (X - J)_⊥ + M + A` with `M` locally square integrable, `A` predictable, `|V Δ(X - J)| ≤ 1`
and `|V ΔA| ≤ 1`, for `J` with finite variation and `V` integrable against `J`. -/
lemma CauchyEmery.ae_setLIntegral_sq_ne_top (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) {Y : ℕ → ι → Ω → ℝ} (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t, Y n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun t ω ↦ if |V t ω| ≤ n then V t ω else 0) X 𝓕 P t ω)
    (h : CauchyEmery 𝓕 P Y) {J M A : ι → Ω → ℝ} (hJ_ad : StronglyAdapted 𝓕 J)
    (hJ_fv : HasFiniteVariation J) (hVJ : StieltjesIntegrable V J)
    (hd : IsSemimartingaleDecomposition (fun t ω ↦ X t ω - J t ω) M A 𝓕 P)
    (hM_loc : IsLocallySquareIntegrable M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hA_pred : IsStronglyPredictable 𝓕 A)
    (h_jump : ∀ᵐ ω ∂P, ∀ s,
      |V s ω * (Δ (X · ω) s - Δ (J · ω) s)| ≤ 1 ∧ |V s ω * Δ (A · ω) s| ≤ 1) :
    ∀ᵐ ω ∂P, ∀ T, ∫⁻ s in Ioc ⊥ T, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation M P 𝓕 s ω + jumpSqSumReal M s ω)) ≠ ∞ := by
  have : Nonempty ι := ⟨⊥⟩
  obtain ⟨u, -, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  have h_all : ∀ᵐ ω ∂P, ∀ k, ∫⁻ s in Ioc ⊥ (u k), ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation M P 𝓕 s ω + jumpSqSumReal M s ω)) ≠ ∞ :=
    ae_all_iff.2 fun k ↦ measure_eq_zero_iff_ae_notMem.1
      (h.measure_setLIntegral_sq_eq_top hX hV hY hY_eq hJ_ad hJ_fv hVJ hd hM_loc hM_ad hM_cadlag
        hA_pred h_jump (u k))
  filter_upwards [h_all] with ω hω T
  obtain ⟨k, hk⟩ := (hu.eventually_ge_atTop T).exists
  exact ne_top_of_le_ne_top (hω k) (lintegral_mono_set (Ioc_subset_Ioc_right hk))

/-- **Maximality of the class of integrands** (Mémin), the hard direction: for a real
semimartingale `X` and a predictable real process `V`, if (versions `Y n` of) the integrals of the
truncations `V 1_{|V| ≤ n}` form a Cauchy sequence in the Émery topology, then `V` is integrable
with respect to `X`.

After removing the finitely many large jumps of `X` and `V ΔX` (a process `J` with finite variation
against which `V` is integrable), `X - J` is special with canonical decomposition
`X - J = (X - J)_⊥ + M + A`, and `V` is integrable against `A`
(`CauchyEmery.ae_setLIntegral_variationProcess_ne_top`) and square integrable against `M`
(`CauchyEmery.ae_setLIntegral_sq_ne_top`). -/
theorem IsSemimartingale.isDecompositionIntegrable_of_cauchyEmery (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) {Y : ℕ → ι → Ω → ℝ} (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t, Y n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun t ω ↦ if |V t ω| ≤ n then V t ω else 0) X 𝓕 P t ω)
    (h : CauchyEmery 𝓕 P Y) :
    IsDecompositionIntegrable V X 𝓕 P := by
  classical
  -- the large jumps
  obtain ⟨J, hJ_ad, hJ_fv, hJ_cadlag, hJ_bot, hVJ, hJ_jump⟩ :=
    hX.exists_jump_le_one hV (h.ae_finite_setOf_one_lt_abs_mul_jump hX hV hY hY_eq)
  -- the canonical decomposition of `X - J`
  have hX' : IsSemimartingale (fun t ω ↦ X t ω - J t ω) 𝓕 P :=
    hX.sub (hJ_fv.isSemimartingale hJ_ad)
  obtain ⟨M, A, hd, hA_pred, -, hM_loc, hM_ad, hM_cadlag, hA_jump⟩ :=
    hX'.exists_decomposition_of_jump_le_one hV (by
      filter_upwards [hJ_jump] with ω hω s
      have h_eq : Δ (fun t ↦ X t ω - J t ω) s = Δ (X · ω) s - Δ (J · ω) s :=
        jump_sub ((hX.isCadlag ω).tendsto_nhdsLT s) ((hJ_cadlag ω).tendsto_nhdsLT s)
      rw [h_eq]
      exact hω s)
  have hA_fv := hd.hasFiniteVariation
  -- integrability against `A` and square integrability against `M`
  have hVA := h.ae_setLIntegral_variationProcess_ne_top hX hV hY hY_eq hJ_ad hJ_fv hVJ hd hM_loc
    hM_ad hM_cadlag hA_pred (by filter_upwards [hJ_jump] with ω hω s using (hω s).2)
  have hVM := h.ae_setLIntegral_sq_ne_top hX hV hY hY_eq hJ_ad hJ_fv hVJ hd hM_loc hM_ad
    hM_cadlag hA_pred (by
      filter_upwards [hJ_jump, hA_jump] with ω h1 h2 s using ⟨(h1 s).2, (h2 s).2⟩)
  -- the finite variation part `A + J`, modified on a null set
  obtain ⟨S₀, hS₀_sub, -, hS₀⟩ := exists_measurable_superset_of_null (ae_iff.1 hVA)
  have hS₀_bot : MeasurableSet[𝓕 ⊥] S₀ := Filtration.IsComplete.measurableSet_of_null hS₀ ⊥
  set A' : ι → Ω → ℝ := fun t ω ↦ if ω ∈ S₀ then 0 else A t ω + J t ω with hA'_def
  have hAJ_fv : HasFiniteVariation (A + J) := hA_fv.add hJ_fv
  have h0_fv := hasFiniteVariation_const (ι := ι) (Ω := Ω) (0 : ℝ)
  have hA'_path (ω : Ω) (hω : ω ∉ S₀) : (A' · ω) = (A · ω) + (J · ω) :=
    funext fun t ↦ by simp [hA'_def, hω]
  have hA'_path₀ (ω : Ω) (hω : ω ∈ S₀) : (A' · ω) = fun _ ↦ 0 :=
    funext fun t ↦ by simp [hA'_def, hω]
  have hA'_fv : HasFiniteVariation A' := by
    refine ⟨fun ω ↦ ?_, fun ω ↦ ?_⟩
    · by_cases hω : ω ∈ S₀
      · rw [hA'_path₀ ω hω]
        exact h0_fv.isRightContinuous ω
      · rw [hA'_path ω hω]
        exact hAJ_fv.isRightContinuous ω
    · by_cases hω : ω ∈ S₀
      · rw [hA'_path₀ ω hω]
        exact h0_fv.locallyBoundedVariationOn ω
      · rw [hA'_path ω hω]
        exact hAJ_fv.locallyBoundedVariationOn ω
  have hA'_ad : StronglyAdapted 𝓕 A' := fun t ↦
    StronglyMeasurable.ite (𝓕.mono bot_le _ hS₀_bot) stronglyMeasurable_const
      ((hd.stronglyAdapted t).add (hJ_ad t))
  have hXNA : ∀ᵐ ω ∂P, ∀ t, X t ω = X ⊥ ω + M t ω + A' t ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hS₀] with ω hω t
    have h1 : X t ω - J t ω = X ⊥ ω - J ⊥ ω + M t ω + A t ω := hd.eq_add t ω
    have hJ0 : J ⊥ ω = 0 := congrFun hJ_bot ω
    simp only [hA'_def, hω, ite_false]
    linarith
  have hVA' : StieltjesIntegrable V A' := by
    intro ω t
    by_cases hω : ω ∈ S₀
    · rw [hA'_path₀ ω hω, stieltjesMeasureIic_const]
      simp
    · rw [hA'_path ω hω, stieltjesMeasureIic_add (hA_fv.locallyBoundedVariationOn ω)
        (hA_fv.isRightContinuous ω) (hJ_fv.locallyBoundedVariationOn ω)
        (hJ_fv.isRightContinuous ω)]
      refine VectorMeasure.Integrable.add_vectorMeasure ?_ (hVJ ω t)
      have h_fin : ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ
          ∂(stieltjesMeasureOfMono (variationProcess A ⊥ · ω)) ≠ ∞ :=
        not_not.1 (fun h ↦ hω (hS₀_sub h)) t
      refine ⟨hV.isStronglyProgressive.aestronglyMeasurable_stieltjesMeasureIic hA_fv ω t, ?_⟩
      rw [HasFiniteIntegral, hA_fv.variation_stieltjesMeasureIic_eq ω t,
        setLIntegral_congr (Iic_ae_eq_Ioc_bot_stieltjesMeasureOfMono _ t)]
      exact h_fin.lt_top
  exact ⟨M, A', hM_loc, hM_ad, hM_cadlag, hA'_ad, hA'_fv, hXNA, hV,
    ae_lintegral_predQuadVariation_ne_top_of_add_jumpSqSumReal hVM, hVA'⟩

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
  ⟨fun hVX ↦ hX.cauchyEmery_of_isDecompositionIntegrable hVX hY hY_eq,
    hX.isDecompositionIntegrable_of_cauchyEmery hV hY hY_eq⟩

end Real

end ProbabilityTheory
