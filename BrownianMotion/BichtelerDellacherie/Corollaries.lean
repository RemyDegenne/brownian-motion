/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.BichtelerDellacherie.Theorem

/-!
# Consequences of the Bichteler–Dellacherie theorem

The characterization of the semimartingales with values in a separable Hilbert space as good
integrators gives the following properties, whose direct proofs need more of the general theory.

* **Stricker's theorem** (`IsSemimartingale.of_le`): a semimartingale for a filtration `𝓕` which is
  adapted to a smaller filtration `𝓖` is a semimartingale for `𝓖`.
* **Change of measure** (`IsSemimartingale.of_absolutelyContinuous`): a semimartingale under `P` is
  a semimartingale under every finite measure `Q ≪ P`, in particular under every equivalent
  measure.
* **No extension for non-semimartingales**
  (`isSemimartingale_iff_exists_isElementaryIntegralExtension` and its `_eval` version for
  separable Hilbert spaces): the elementary integral against an adapted càdlàg process `X` has an
  extension to a domain containing the constant processes, satisfying the dominated convergence
  theorem, if and only if `X` is a semimartingale. The general step is
  `IsElementaryIntegralExtension.isGoodIntegrator`.

## References

* P. Protter, *Stochastic Integration and Differential Equations*, Chapter III.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter XII.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace ProbabilityTheory

open scoped SimpleProcess

section OfLE

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {𝓕 𝓖 : Filtration ι mΩ}

/-- A simple process for a filtration `𝓖` is a simple process for every larger filtration. -/
def SimpleProcess.ofLE (h : 𝓖 ≤ 𝓕) (V : SimpleProcess E 𝓖) : SimpleProcess E 𝓕 where
  valueBot := V.valueBot
  value := V.value
  le_of_mem_support_value := V.le_of_mem_support_value
  stronglyMeasurable_valueBot := V.stronglyMeasurable_valueBot.mono (h ⊥)
  stronglyMeasurable_value' p _ := (V.stronglyMeasurable_value p).mono (h p.1)
  bounded_valueBot := V.bounded_valueBot
  bounded_value := V.bounded_value

@[simp]
lemma SimpleProcess.coe_ofLE (h : 𝓖 ≤ 𝓕) (V : SimpleProcess E 𝓖) : ⇑(V.ofLE h) = ⇑V := rfl

@[simp]
lemma SimpleProcess.integral_ofLE {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G) (h : 𝓖 ≤ 𝓕)
    (V : SimpleProcess E 𝓖) (X : ι → Ω → F) :
    (V.ofLE h ●[B] X) = (V ●[B] X) := rfl

/-- A good integrator for a filtration is a good integrator for every smaller filtration. -/
lemma IsGoodIntegrator.of_le {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {B : E →L[ℝ] F →L[ℝ] G} {P : Measure Ω}
    {X : ι → Ω → F} (h : 𝓖 ≤ 𝓕) (hX : IsGoodIntegrator B X 𝓕 P) : IsGoodIntegrator B X 𝓖 P := by
  intro t ε hε
  obtain ⟨C, hC⟩ := hX t ε hε
  exact ⟨C, fun V hV ↦ hC (V.ofLE h) hV⟩

end OfLE

/-- A good integrator under `P` is a good integrator under every finite measure `Q ≪ P`. -/
lemma IsGoodIntegrator.of_absolutelyContinuous {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {B : E →L[ℝ] F →L[ℝ] G}
    {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {𝓕 : Filtration ι mΩ} {X : ι → Ω → F} (hQP : Q ≪ P) (hX : IsGoodIntegrator B X 𝓕 P) :
    IsGoodIntegrator B X 𝓕 Q := by
  intro t ε hε
  -- the absolute continuity of `Q` with respect to `P`, uniformly in the sets
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_setLIntegral_lt_of_measure_lt (μ := P) (f := Q.rnDeriv P)
    (Measure.lintegral_rnDeriv_lt_top Q P).ne hε.ne'
  set δ' : ℝ≥0∞ := min δ 1
  have hδ' : 0 < δ' := lt_min hδ one_pos
  have hδ'_top : δ' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  obtain ⟨C, hC⟩ := hX t (δ' / 2) (ENNReal.half_pos hδ'.ne')
  refine ⟨C, fun V hV ↦ ?_⟩
  rw [← Measure.withDensity_rnDeriv_eq Q P hQP, withDensity_apply']
  refine (hδε _ ?_).le
  calc P {ω | C ≤ ‖(V ●[B] X) t ω‖} ≤ δ' / 2 := hC V hV
    _ < δ' := ENNReal.half_lt_self hδ'.ne' hδ'_top
    _ ≤ δ := min_le_left _ _

section Semimartingale

variable {ι Ω H : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [𝓕.IsComplete P]

/-- **Stricker's theorem**: a semimartingale with values in a separable Hilbert space for a
filtration `𝓕`, adapted to a smaller filtration `𝓖` satisfying the usual conditions, is a
semimartingale for `𝓖`. -/
theorem IsSemimartingale.of_le [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {X : ι → Ω → H} {𝓖 : Filtration ι mΩ}
    [𝓖.IsRightContinuous] [𝓖.IsComplete P] (h : 𝓖 ≤ 𝓕) (hX : IsSemimartingale X 𝓕 P)
    (hX𝓖 : StronglyAdapted 𝓖 X) :
    IsSemimartingale X 𝓖 P :=
  ((hX.isGoodIntegrator _).of_le h).isSemimartingale_eval hX𝓖 hX.isCadlag

/-- **Semimartingales are invariant under absolutely continuous changes of measure**: a
semimartingale with values in a separable Hilbert space under `P` is a semimartingale under every
finite measure `Q ≪ P` for which the filtration is complete, in particular under every equivalent
finite measure. -/
theorem IsSemimartingale.of_absolutelyContinuous [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {X : ι → Ω → H} {Q : Measure Ω}
    [IsFiniteMeasure Q] [𝓕.IsComplete Q] (hQP : Q ≪ P) (hX : IsSemimartingale X 𝓕 P) :
    IsSemimartingale X 𝓕 Q :=
  ((hX.isGoodIntegrator _).of_absolutelyContinuous hQP).isSemimartingale_eval hX.stronglyAdapted
    hX.isCadlag

omit [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- **An extension of the elementary integral makes `X` a good integrator**: if the elementary
integral against `X` has an extension satisfying the dominated convergence theorem, whose domain
contains a process `Φ` dominating the unit ball of `E`, then `X` is a good integrator. -/
theorem IsElementaryIntegralExtension.isGoodIntegrator {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F}
    {I : (ι → Ω → E) → ι → Ω → G} {S : Set (ι → Ω → E)}
    (hI : IsElementaryIntegralExtension B X 𝓕 P I S) {Φ : ι → Ω → E} (hΦ : Φ ∈ S)
    (hΦ_ge : ∀ t ω (e : E), ‖e‖ ≤ 1 → ‖e‖ ≤ ‖Φ t ω‖) :
    IsGoodIntegrator B X 𝓕 P := by
  by_contra h_not
  simp only [IsGoodIntegrator, not_forall, not_exists, not_le] at h_not
  obtain ⟨t, ε, hε, h⟩ := h_not
  choose V hV hVP using fun n : ℕ ↦ h ((n : ℝ) + 1)
  have hε_top : ε ≠ ⊤ := ne_top_of_lt (hVP 0)
  -- the simple processes `V n / (n + 1)` converge uniformly to `0`
  set W : ℕ → SimpleProcess E 𝓕 := fun n ↦ (1 / ((n : ℝ) + 1)) • V n
  have h_coef (n : ℕ) : ‖1 / ((n : ℝ) + 1)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) (by positivity)
  have hW_bdd (n : ℕ) (s : ι) (ω : Ω) : ‖W n s ω‖ ≤ ‖Φ s ω‖ := by
    refine hΦ_ge s ω _ ?_
    simp only [W, SimpleProcess.coe_smul, Pi.smul_apply, norm_smul]
    calc ‖1 / ((n : ℝ) + 1)‖ * ‖V n s ω‖ ≤ 1 * 1 :=
          mul_le_mul (h_coef n) (hV n s ω) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hW_lim (s : ι) (ω : Ω) :
      Tendsto (fun n ↦ W n s ω) atTop (𝓝 (((0 : ℝ) • Φ) s ω)) := by
    simp only [W, SimpleProcess.coe_smul, Pi.smul_apply, zero_smul]
    refine squeeze_zero_norm (fun n ↦ ?_) (tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [norm_smul]
    calc ‖1 / ((n : ℝ) + 1)‖ * ‖V n s ω‖ ≤ ‖1 / ((n : ℝ) + 1)‖ * 1 :=
          mul_le_mul_of_nonneg_left (hV n s ω) (norm_nonneg _)
      _ = 1 / ((n : ℝ) + 1) := by rw [mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h_ucp := hI.tendstoUcp (fun n ↦ hI.mem_simple (W n)) hΦ hW_bdd hW_lim t
    (ENNReal.ofReal 1) (by simp)
  -- but the integrals of `V n / (n + 1)` at `t` exceed `1` with probability at least `ε`
  have h_ge (n : ℕ) : ε < P {ω | ENNReal.ofReal 1 ≤ ⨆ (s : ι) (_ : s ≤ t),
      ‖I (W n) s ω - I ((0 : ℝ) • Φ) s ω‖ₑ} := by
    refine (hVP n).trans_le (measure_mono_ae ?_)
    filter_upwards [hI.simple (W n), hI.smul 0 hΦ] with ω hω hω0 hωn
    change (n : ℝ) + 1 ≤ ‖(V n ●[B] X) t ω‖ at hωn
    change ENNReal.ofReal 1 ≤ ⨆ (s : ι) (_ : s ≤ t), ‖I (W n) s ω - I ((0 : ℝ) • Φ) s ω‖ₑ
    refine le_trans ?_ (le_iSup₂ (f := fun (s : ι) (_ : s ≤ t) ↦
      ‖I (W n) s ω - I ((0 : ℝ) • Φ) s ω‖ₑ) t le_rfl)
    rw [hω t, hω0 t, zero_smul, sub_zero]
    simp only [W]
    rw [SimpleProcess.integral_smul_left, Pi.smul_apply, Pi.smul_apply, ← ofReal_norm, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
    exact hωn
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 h_ucp (ε / 2)
    (ENNReal.half_pos hε.ne')).exists
  exact absurd ((h_ge n).trans_le hn) (not_lt.2 (ENNReal.half_le_self))

/-- **No extension of the elementary integral for non-semimartingales**: the elementary integral
against a real adapted càdlàg process `X` has an extension satisfying the dominated convergence
theorem, to a domain containing the constant process `1`, if and only if `X` is a semimartingale.
The stochastic integral is then such an extension
(`IsSemimartingale.exists_isElementaryIntegralExtension`), unique on its domain
(`IsSemimartingale.ae_eq_stochIntegral_of_isElementaryIntegralExtension`). -/
theorem isSemimartingale_iff_exists_isElementaryIntegralExtension {X : ι → Ω → ℝ}
    (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P ↔ ∃ (I : (ι → Ω → ℝ) → ι → Ω → ℝ) (S : Set (ι → Ω → ℝ)),
      IsElementaryIntegralExtension (ContinuousLinearMap.mul ℝ ℝ) X 𝓕 P I S ∧
        (fun _ _ ↦ (1 : ℝ)) ∈ S := by
  refine ⟨fun h ↦ ?_, fun ⟨I, S, hI, h1⟩ ↦ ?_⟩
  · obtain ⟨A, -, hext⟩ := h.exists_isElementaryIntegralExtension (ContinuousLinearMap.mul ℝ ℝ)
    refine ⟨_, _, hext, IsControlIntegrable.of_bddAbove (isStronglyPredictable_const 𝓕 _)
      fun _ _ ↦ ⟨1, ?_⟩⟩
    rintro _ ⟨s, -, rfl⟩
    simp
  exact IsGoodIntegrator.isSemimartingale hX hX_cadlag
    (hI.isGoodIntegrator h1 fun _ _ e he ↦ by simpa using he)

/-- **No extension of the elementary integral for non-semimartingales**, for processes with values
in a separable Hilbert space `H`: the elementary integral of the simple processes with values in
the dual of `H` against an adapted càdlàg process `X` has an extension satisfying the dominated
convergence theorem, to a domain containing the constant processes, if and only if `X` is a
semimartingale. -/
theorem isSemimartingale_iff_exists_isElementaryIntegralExtension_eval [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {X : ι → Ω → H} (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P ↔
      ∃ (I : (ι → Ω → H →L[ℝ] ℝ) → ι → Ω → ℝ) (S : Set (ι → Ω → H →L[ℝ] ℝ)),
        IsElementaryIntegralExtension (.id ℝ (H →L[ℝ] ℝ)) X 𝓕 P I S ∧
          ∀ φ : H →L[ℝ] ℝ, (fun _ _ ↦ φ) ∈ S := by
  refine ⟨fun h ↦ ?_, fun ⟨I, S, hI, hconst⟩ ↦ ?_⟩
  · obtain ⟨A, -, hext⟩ := h.exists_isElementaryIntegralExtension (.id ℝ (H →L[ℝ] ℝ))
    refine ⟨_, _, hext, fun φ ↦ IsControlIntegrable.of_bddAbove (isStronglyPredictable_const 𝓕 _)
      fun _ _ ↦ ⟨‖φ‖, ?_⟩⟩
    rintro _ ⟨s, -, rfl⟩
    exact le_rfl
  -- a constant functional dominating the unit ball of the dual
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀ : H →L[ℝ] ℝ, ∀ ψ : H →L[ℝ] ℝ, ‖ψ‖ ≤ 1 → ‖ψ‖ ≤ ‖φ₀‖ := by
    rcases subsingleton_or_nontrivial (H →L[ℝ] ℝ) with h | h
    · exact ⟨0, fun ψ _ ↦ by rw [Subsingleton.elim ψ 0]⟩
    · obtain ⟨φ₀, hφ₀⟩ := exists_norm_eq (H →L[ℝ] ℝ) zero_le_one
      exact ⟨φ₀, fun ψ hψ ↦ hφ₀ ▸ hψ⟩
  exact IsGoodIntegrator.isSemimartingale_eval hX hX_cadlag
    (hI.isGoodIntegrator (hconst φ₀) fun _ _ ψ hψ ↦ hφ₀ ψ hψ)

end Semimartingale

end ProbabilityTheory
