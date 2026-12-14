/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.BichtelerDellacherie.Corollaries
public import BrownianMotion.SemimartingaleIntegral.IntegralProperties

/-!
# Invariance of the stochastic integral under a change of filtration

Let `𝓖 ≤ 𝓕` be filtrations satisfying the usual conditions. A semimartingale `X` for `𝓕` with
values in a separable Hilbert space which is adapted to `𝓖` is a semimartingale for `𝓖`
(Stricker's theorem, `IsSemimartingale.of_le`). The integral does not depend on the filtration
either: a `𝓖`-predictable process `V ∈ L(X)` for `𝓕` belongs to `L(X)` for `𝓖`, and the two
integrals are indistinguishable (Jacod). The converse inclusion fails in general: the integrability
for the smaller filtration does not give the integrability for the larger one.

## Main statements

* `ProbabilityTheory.IsSemimartingale.ae_stochIntegral_of_le`: for a process which is a
  semimartingale for both filtrations, the integrals of a locally bounded `𝓖`-predictable process
  for `𝓖` and `𝓕` agree.
* `ProbabilityTheory.TendstoEmery.of_le`: the convergence in the Émery topology for `𝓕` implies the
  convergence for `𝓖`, for processes which are semimartingales for both.
* `ProbabilityTheory.TendstoUcp.stronglyAdapted`: a limit uniformly on compacts in probability of
  processes adapted to a complete filtration is adapted.
* `ProbabilityTheory.IsSemimartIntegrable.of_le`: a `𝓖`-predictable `V ∈ L(X)` for `𝓕` belongs to
  `L(X)` for `𝓖`, with indistinguishable integrals.

## Implementation notes

The integrals of bounded `𝓖`-predictable processes agree by the monotone class principle for
bounded predictable processes (`IsControlIntegrable.induction_of_norm_le`): a simple process for
`𝓖` is a simple process for `𝓕` with the same elementary integral, and the integrals for both
filtrations are additive and satisfy the dominated convergence theorem. The Émery topology for `𝓖`
is tested with fewer integrands than the one for `𝓕`, on which the integrals agree. The limit of
the integrals of the truncations is then adapted to `𝓖`, hence a semimartingale for `𝓖` by
Stricker's theorem.

## References

* J. Jacod, *Intégrales stochastiques par rapport à une semimartingale vectorielle et changements
  de filtration*, Séminaire de Probabilités XIV, 1980.
* P. Protter, *Stochastic Integration and Differential Equations*, Chapter IV.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal NNReal Topology

section Predictable

variable {ι Ω E : Type*} [Preorder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  {𝓖 𝓕 : Filtration ι mΩ}

/-- The predictable `σ`-algebra is monotone in the filtration. -/
lemma MeasureTheory.Filtration.predictable_mono (h : 𝓖 ≤ 𝓕) : 𝓖.predictable ≤ 𝓕.predictable := by
  refine MeasurableSpace.generateFrom_mono ?_
  rintro s (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩)
  · exact Or.inl ⟨A, h ⊥ _ hA, rfl⟩
  · exact Or.inr ⟨i, A, h i _ hA, rfl⟩

/-- A process predictable for a filtration is predictable for a larger filtration. -/
lemma MeasureTheory.IsStronglyPredictable.mono_filtration [TopologicalSpace E] {V : ι → Ω → E}
    (hV : IsStronglyPredictable 𝓖 V) (h : 𝓖 ≤ 𝓕) : IsStronglyPredictable 𝓕 V :=
  StronglyMeasurable.mono hV (Filtration.predictable_mono h)

end Predictable

namespace ProbabilityTheory

section Adapted

variable {ι Ω G : Type*} [PartialOrder ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓖 : Filtration ι mΩ} [NormedAddCommGroup G] [SecondCountableTopology G]

/-- A limit uniformly on compacts in probability of processes adapted to a complete filtration is
adapted, for values in a separable normed space. -/
lemma TendstoUcp.stronglyAdapted [𝓖.IsComplete P] {Y : ℕ → ι → Ω → G} {Z : ι → Ω → G}
    (h : TendstoUcp P Y Z) (hY : ∀ n, StronglyAdapted 𝓖 (Y n)) :
    StronglyAdapted 𝓖 Z := by
  intro t
  obtain ⟨ns, -, hns⟩ := (h.tendstoInMeasure t).exists_seq_tendsto_ae
  -- the almost sure convergence holds for the restriction of `P` to `𝓖 t`
  have hns' : ∀ᵐ ω ∂(P.trim (𝓖.le t)), Tendsto (fun k ↦ Y (ns k) t ω) atTop (𝓝 (Z t ω)) := by
    rw [ae_iff] at hns ⊢
    rwa [trim_measurableSet_eq _ (Filtration.IsComplete.measurableSet_of_null hns t)]
  obtain ⟨g, hg, hZg⟩ := aestronglyMeasurable_of_tendsto_ae (μ := P.trim (𝓖.le t)) atTop
    (fun k ↦ (hY (ns k) t).aestronglyMeasurable) hns'
  exact Filtration.IsComplete.stronglyMeasurable_of_ae_eq hg (ae_eq_of_ae_eq_trim hZg).symm

end Adapted

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓖 𝓕 : Filtration ι mΩ} [𝓖.IsRightContinuous] [𝓖.IsComplete P] [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {V : ι → Ω → E}

/-- **The integral of a bounded process does not depend on the filtration**: for filtrations
`𝓖 ≤ 𝓕`, a process `X` which is a semimartingale for both, and a bounded `𝓖`-predictable process
`V`, the integrals for `𝓖` and `𝓕` are indistinguishable. -/
theorem IsSemimartingale.ae_stochIntegral_of_le_of_norm_le (h : 𝓖 ≤ 𝓕)
    (hX𝓖 : IsSemimartingale X 𝓖 P) (hX𝓕 : IsSemimartingale X 𝓕 P)
    (hV : IsStronglyPredictable 𝓖 V) {C : ℝ} (hV_le : ∀ t ω, ‖V t ω‖ ≤ C) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B V X 𝓖 P t ω = stochIntegral B V X 𝓕 P t ω := by
  have hbdd {U : ι → Ω → E} {C : ℝ} (hU : ∀ t ω, ‖U t ω‖ ≤ C) (ω : Ω) (t : ι) :
      BddAbove ((fun s ↦ ‖U s ω‖) '' Iic t) :=
    ⟨C, by rintro _ ⟨s, -, rfl⟩; exact hU s ω⟩
  refine IsControlIntegrable.induction_of_norm_le (𝓕 := 𝓖)
    (p := fun V ↦ ∀ᵐ ω ∂P, ∀ t, stochIntegral B V X 𝓖 P t ω = stochIntegral B V X 𝓕 P t ω)
    (fun W ↦ ?_) (fun V₁ V₂ h₁ h₂ hb₁ hb₂ hp₁ hp₂ ↦ ?_) (fun V' V C hV' hC h_lim hp ↦ ?_) hV hV_le
  · -- a simple process for `𝓖` is a simple process for `𝓕`
    let W' : SimpleProcess E 𝓕 :=
      { valueBot := W.valueBot
        value := W.value
        le_of_mem_support_value := W.le_of_mem_support_value
        stronglyMeasurable_valueBot := W.stronglyMeasurable_valueBot.mono (h ⊥)
        stronglyMeasurable_value' := fun p hp ↦ (W.stronglyMeasurable_value' p hp).mono (h p.1)
        bounded_valueBot := W.bounded_valueBot
        bounded_value := W.bounded_value }
    filter_upwards [hX𝓖.stochIntegral_simpleProcess (B := B) W,
      hX𝓕.stochIntegral_simpleProcess (B := B) W'] with ω h₁ h₂ t
    exact (h₁ t).trans (h₂ t).symm
  · obtain ⟨C₁, hC₁⟩ := hb₁
    obtain ⟨C₂, hC₂⟩ := hb₂
    filter_upwards [hX𝓖.stochIntegral_add (B := B) h₁ (hbdd hC₁) h₂ (hbdd hC₂), hp₁, hp₂,
      hX𝓕.stochIntegral_add (B := B) (h₁.mono_filtration h) (hbdd hC₁) (h₂.mono_filtration h)
        (hbdd hC₂)] with ω e e₁ e₂ e₃ t
    rw [e t, e₁ t, e₂ t, e₃ t]
  · have hΦ : IsStronglyPredictable 𝓖 (fun _ _ ↦ C) := stronglyMeasurable_const
    have hΦ_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖(fun _ _ ↦ C : ι → Ω → ℝ) s ω‖) '' Iic t) :=
      ⟨‖C‖, by rintro _ ⟨s, -, rfl⟩; exact le_rfl⟩
    have h₁ := hX𝓖.tendstoUcp_stochIntegral (B := B) hV' hΦ hΦ_bdd hC h_lim
    have h₂ := (hX𝓕.tendstoUcp_stochIntegral (B := B) (fun n ↦ (hV' n).mono_filtration h)
      (hΦ.mono_filtration h) hΦ_bdd hC h_lim).congr fun n ↦ (hp n).mono fun ω hω t ↦ (hω t).symm
    exact h₁.ae_eq h₂

/-- **The integral of a locally bounded process does not depend on the filtration**: for
filtrations `𝓖 ≤ 𝓕`, a process `X` which is a semimartingale for both, and a locally bounded
`𝓖`-predictable process `V`, the integrals for `𝓖` and `𝓕` are indistinguishable. -/
theorem IsSemimartingale.ae_stochIntegral_of_le (h : 𝓖 ≤ 𝓕) (hX𝓖 : IsSemimartingale X 𝓖 P)
    (hX𝓕 : IsSemimartingale X 𝓕 P) (hV : IsStronglyPredictable 𝓖 V)
    (h_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B V X 𝓖 P t ω = stochIntegral B V X 𝓕 P t ω := by
  have hΦ : IsStronglyPredictable 𝓖 (fun t ω ↦ ‖V t ω‖) := hV.norm
  have hΦ_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖‖V s ω‖‖) '' Iic t) := by
    simpa only [norm_norm] using h_bdd ω t
  have h_lim (t : ι) (ω : Ω) :
      Tendsto (fun n : ℕ ↦ if ‖V t ω‖ ≤ n then V t ω else 0) atTop (𝓝 (V t ω)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖V t ω‖⌉₊] with n hn
    simp only [(Nat.le_ceil _).trans (Nat.cast_le.2 hn), ↓reduceIte]
  have h₁ := hX𝓖.tendstoUcp_stochIntegral (B := B) (fun n ↦ hV.ite_norm_le n) hΦ hΦ_bdd
    (fun n t ω ↦ norm_ite_norm_le_self) h_lim
  have h₂ := (hX𝓕.tendstoUcp_stochIntegral (B := B)
    (fun n ↦ (hV.ite_norm_le n).mono_filtration h) (hΦ.mono_filtration h) hΦ_bdd
    (fun n t ω ↦ norm_ite_norm_le_self) h_lim).congr fun n ↦
      (hX𝓖.ae_stochIntegral_of_le_of_norm_le (B := B) h hX𝓕 (hV.ite_norm_le n)
        fun t ω ↦ norm_ite_norm_le_le n.cast_nonneg).mono fun ω hω t ↦ (hω t).symm
  exact h₁.ae_eq h₂

/-- **The convergence in the Émery topology for `𝓕` implies the convergence for `𝓖 ≤ 𝓕`**, for
semimartingales for both filtrations: the Émery topology for `𝓖` is tested with the
`𝓖`-predictable processes, which are `𝓕`-predictable, with the same integrals. -/
lemma TendstoEmery.of_le (h : 𝓖 ≤ 𝓕) {Y : ℕ → ι → Ω → G} {Z : ι → Ω → G}
    (hT : TendstoEmery 𝓕 P Y Z) (hY𝓖 : ∀ n, IsSemimartingale (Y n) 𝓖 P)
    (hZ𝓖 : IsSemimartingale Z 𝓖 P) (hY𝓕 : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hZ𝓕 : IsSemimartingale Z 𝓕 P) :
    TendstoEmery 𝓖 P Y Z := by
  refine ⟨hT.1, fun T ε hε ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hT.2 T ε hε)
    (fun _ ↦ zero_le) fun n ↦ iSup₂_le fun K hK ↦ iSup_le fun hK_le ↦ ?_
  have hD𝓖 : IsSemimartingale (fun t ω ↦ Y n t ω - Z t ω) 𝓖 P := (hY𝓖 n).sub hZ𝓖
  have hD𝓕 : IsSemimartingale (fun t ω ↦ Y n t ω - Z t ω) 𝓕 P := (hY𝓕 n).sub hZ𝓕
  have h_eq := hD𝓖.ae_stochIntegral_of_le_of_norm_le (B := ContinuousLinearMap.lsmul ℝ ℝ) h hD𝓕
    hK fun t ω ↦ (Real.norm_eq_abs _).trans_le (hK_le t ω)
  refine (measure_congr ?_).trans_le
    (le_iSup₂_of_le K (hK.mono_filtration h) (le_iSup_of_le hK_le le_rfl))
  filter_upwards [h_eq] with ω hω
  simp only [hω]

/-- **The integral does not depend on the filtration** (Jacod): for filtrations `𝓖 ≤ 𝓕`, a
semimartingale `X` for `𝓕` adapted to `𝓖`, with values in a separable Hilbert space, and a
`𝓖`-predictable process `V ∈ L(X)` for `𝓕`, with integral in a separable Hilbert space, `V ∈ L(X)`
for `𝓖` and the integrals for `𝓖` and `𝓕` are indistinguishable. -/
theorem IsSemimartIntegrable.of_le [TopologicalSpace.SeparableSpace F]
    [TopologicalSpace.SeparableSpace G] (h : 𝓖 ≤ 𝓕) (hX : IsSemimartingale X 𝓕 P)
    (hX𝓖 : StronglyAdapted 𝓖 X) (hV : IsSemimartIntegrable B V X 𝓕 P)
    (hV𝓖 : IsStronglyPredictable 𝓖 V) :
    IsSemimartIntegrable B V X 𝓖 P ∧
      ∀ᵐ ω ∂P, ∀ t, (V ●[B; 𝓖, P] X) t ω = (V ●[B; 𝓕, P] X) t ω := by
  have hX' : IsSemimartingale X 𝓖 P := hX.of_le h hX𝓖
  have hZ := isSemimartingale_semimartIntegral (B := B) (V := V) (X := X) (𝓕 := 𝓕) (P := P)
  obtain ⟨Y, hY, hY_eq⟩ := hX'.exists_isSemimartingale_stochIntegral_ite (B := B) hV𝓖
  -- the integrals of the truncations for `𝓖` are integrals for `𝓕`
  have hY_eq𝓕 (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, Y n t ω
      = stochIntegral B (fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) X 𝓕 P t ω := by
    filter_upwards [hY_eq n, hX'.ae_stochIntegral_of_le_of_norm_le (B := B) h hX
      (hV𝓖.ite_norm_le n) fun t ω ↦ norm_ite_norm_le_le n.cast_nonneg] with ω h₁ h₂ t
    rw [h₁ t, h₂ t]
  have hY𝓕 (n : ℕ) : IsSemimartingale (Y n) 𝓕 P := by
    obtain ⟨Y', hY', hY'_eq⟩ := hX.exists_isSemimartingale_stochIntegral_ite (B := B)
      (hV𝓖.mono_filtration h)
    refine (hY' n).of_indistinguishable (fun t ↦ ((hY n).stronglyAdapted t).mono (h t))
      (hY n).isCadlag ?_
    filter_upwards [hY_eq𝓕 n, hY'_eq n] with ω h₁ h₂ t
    rw [h₁ t, h₂ t]
  have hT := hV.tendstoEmery hY𝓕 hY_eq𝓕
  -- the limit is adapted to `𝓖`, hence a semimartingale for `𝓖`
  have hZ𝓖 : IsSemimartingale (V ●[B; 𝓕, P] X) 𝓖 P :=
    hZ.of_le h ((hT.tendstoUcp hY𝓕 hZ).stronglyAdapted fun n ↦ (hY n).stronglyAdapted)
  have hT𝓖 := hT.of_le h hY hZ𝓖 hY𝓕 hZ
  have hint := IsSemimartIntegrable.of_tendstoEmery hV𝓖 hY hY_eq hZ𝓖 hT𝓖
  exact ⟨hint, by
    filter_upwards [hint.ae_eq_of_tendstoEmery hY hY_eq hZ𝓖 hT𝓖] with ω hω t using (hω t).symm⟩

end ProbabilityTheory
