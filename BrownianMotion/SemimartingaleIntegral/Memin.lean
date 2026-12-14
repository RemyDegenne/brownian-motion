/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.MartingaleStructure.Decomposition
public import BrownianMotion.MartingaleStructure.LocalQuadVariation
public import BrownianMotion.Semimartingale.Canonical
public import BrownianMotion.SemimartingaleIntegral.Emery

/-! # Removing the large jumps of a semimartingale

Tools for the arguments of Mémin which reduce a semimartingale `X` to a semimartingale with bounded
jumps: the large jumps of `X`, and of `B (V, ΔX)` for a predictable integrand `V`, are finitely many
on compacts and are removed by an adapted process `J` with finite variation, against which `V` is
integrable. The semimartingale `X - J` is then special, and its canonical decomposition
`X - J = (X - J)_⊥ + M + A` has a locally square-integrable martingale part `M` and a predictable
finite variation part `A` with bounded jumps. The tools are used for Mémin's closedness theorem
(`BrownianMotion.SemimartingaleIntegral.Closedness`) and for the description of `L(X)` for vector
integrands by a decomposition (`BrownianMotion.SemimartingaleIntegral.Decomposition`).

## Main statements

* `MeasureTheory.StronglyAdapted.exists_jump_le_one`: removing the large jumps of `X` and
  `B (V, ΔX)`.
* `ProbabilityTheory.IsSemimartingale.exists_isLocallySquareIntegrable_of_jump_le_one`: a
  semimartingale with jumps bounded by `1` has a canonical decomposition `X = X_⊥ + M + A` with `M`
  locally square integrable and `|ΔA| ≤ 1`.
* `ProbabilityTheory.IsSemimartingaleDecomposition.ae_abs_mul_jump_le_one`: along such a
  decomposition of a real `X`, `|V' ΔX| ≤ 1` implies `|V' ΔA| ≤ 1` for a bounded predictable `V'`.
* `ProbabilityTheory.IsSemimartingale.ae_stochIntegral_eq_add_add`: for `Z = ∫ V' dX`, the integral
  `∫ K dZ` splits along a decomposition `X - J = (X - J)_⊥ + M + A` into integrals of `K V'`
  against `M`, `A` and `J`.
* `ProbabilityTheory.HasFiniteVariation.ae_stieltjesIntegralProcess_mul_abs_eq`: for a predictable
  sign `K₀` of `dA`, `∫ K₀ |V'| dA = ∫ |V'| d|A|`.

## Implementation notes

Mémin used these tools to prove the maximality of `L(X)`: `V ∈ L(X)` if and only if the integrals
of the truncations `V 1_{|V| ≤ n}` form a Cauchy sequence in the Émery topology. Here the
maximality is instead a corollary of the completeness of the semimartingales in the Émery topology,
proved through the Bichteler–Dellacherie theorem
(`BrownianMotion.SemimartingaleIntegral.EmeryCompleteness`): the integrals of the truncations
converge to a semimartingale, so that `V ∈ L(X)` by definition, and for real integrands `L(X)` is
the class of the processes integrable for a decomposition of `X`
(`ProbabilityTheory.IsSemimartingale.isSemimartIntegrable_iff_isDecompositionIntegrable`). Mémin's
estimates along the decomposition of `X - J`, with a predictable sign of `dA` and the domination
bounds of Lenglart type, are used for his closedness theorem.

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
  obtain ⟨J, hJ_ad, hJ_fv, hJ_cadlag, hJ_bot, hJ_jump, hT, hJ_eq⟩ :=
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

/-! ### Decompositions of real semimartingales with bounded jumps -/

section Real

variable {X : ι → Ω → ℝ}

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

end Real

end ProbabilityTheory
