/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.HilbertSemimartingale.Control
public import BrownianMotion.SemimartingaleIntegral.EmeryCompleteness

/-! # The integrands of control processes belong to `L(X)`

Let `X` be a semimartingale with values in a separable Hilbert space `F` and `A` a control process
of `X` both for the real integrands and for the integrands in the dual `F →L[ℝ] ℝ`. A real
predictable process `V` integrable with respect to `A`, in the sense that `∫_{(⊥, t]} V² dA < ∞`
for all `t` and `ω` (`IsControlIntegrable`), belongs to `L(X)`, and its integral is the integral
`stochIntegral` with respect to control processes.

The integrals `∫ (V 1_{|V| ≤ n}) dX` of the truncations converge to `∫ V dX` in the Émery topology
as soon as `∫ V dX` is a semimartingale, by the dominated convergence theorem in the Émery topology
for control processes (`tendstoEmery_stochIntegral`). The control process for the dual integrands
makes `∫ V dX` a semimartingale: `A` gives a control process of `∫ V dX` for the dual integrands,
and an adapted càdlàg process with such a control process is a semimartingale (Métivier 23.14).
Neither control process can be omitted in infinite dimension (see
`IsSemimartingale.isSemimartIntegrable_of_isControlIntegrable`). For a real `X`, the two kinds of
control processes are the same.

In finite dimension, a real process integrable with respect to any control process of `X` for the
real integrands is integrable for a decomposition of `X`: `A` is a control process of each
coordinate `⟪b i, X⟫`, Mémin's theorem applies to the coordinates, and the coordinates
characterize the integrable processes
(`IsSemimartingale.isDecompositionIntegrable_iff_forall_inner`).

As a consequence, the sum of two `X`-integrable processes, integrable with respect to possibly
different control processes, belongs to `L(X)`, and its integral is the sum of their integrals.

## Main statements

* `ProbabilityTheory.IsSemimartingale.tendstoEmery_of_isControlIntegrable`: the integrals of the
  truncations of a process integrable with respect to a control process converge in the Émery
  topology to a semimartingale indistinguishable from its integral.
* `ProbabilityTheory.IsSemimartingale.isSemimartIntegrable_of_isControlIntegrable`,
  `ProbabilityTheory.IsSemimartingale.ae_semimartIntegral_add_of_isControlIntegrable`: in a
  separable Hilbert space, the integrands of control processes for the real and for the dual
  integrands belong to `L(X)`, with the same integral, and so do their sums.
* `ProbabilityTheory.IsSemimartingale.cauchyEmery_of_isControlIntegrable`: for a real `X`, the
  integrals of the truncations form a Cauchy sequence in the Émery topology.
* `ProbabilityTheory.IsSemimartingale.isDecompositionIntegrable_of_isControlIntegrable`,
  `ProbabilityTheory.IsSemimartingale.isDecompositionIntegrable_of_isStochIntegrable`: in finite
  dimension, an `X`-integrable real process is integrable for a decomposition of `X`.
* `ProbabilityTheory.IsSemimartingale.isSemimartIntegrable_of_isStochIntegrable`: it belongs to
  `L(X)`, and its integral is the integral with respect to control processes.
* `ProbabilityTheory.IsSemimartingale.ae_semimartIntegral_add_of_isStochIntegrable`: the sum of
  two `X`-integrable real processes belongs to `L(X)` and its integral is the sum of their
  integrals.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, 23.14 and 23.15.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace ProbabilityTheory.SimpleProcess

namespace ProbabilityTheory

variable {ι Ω F F' : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [CompleteSpace F']
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  {A : ι → Ω → ℝ} {V : ι → Ω → ℝ}

/-! ### Convergence of the truncations for a control process -/

section Convergence

omit [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- **The truncations of a process integrable with respect to a control process converge in the
Émery topology**: let `X` be a semimartingale, `A` a control process of `X` for the real
integrands and `V` a predictable real process integrable with respect to `A`. If `Y n` are
semimartingales indistinguishable from the integrals of the truncations `V 1_{|V| ≤ n}` and `Z` is a
semimartingale indistinguishable from `∫ V dX`, then `Y n → Z` in the Émery topology. This is the
dominated convergence theorem `tendstoEmery_stochIntegral`, with the domination `|V|`. -/
theorem IsSemimartingale.tendstoEmery_of_isControlIntegrable {X : ι → Ω → F}
    (hX : IsSemimartingale X 𝓕 P)
    (hA : IsControlProcess (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) X A 𝓕 P)
    (hV : IsControlIntegrable 𝓕 A V) {Y : ℕ → ι → Ω → F}
    (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t, Y n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) X 𝓕 P t ω)
    {Z : ι → Ω → F} (hZ : IsSemimartingale Z 𝓕 P)
    (hZ_eq : ∀ᵐ ω ∂P, ∀ t, Z t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P t ω) :
    TendstoEmery 𝓕 P Y Z := by
  refine tendstoEmery_stochIntegral hX.isRightContinuous hX.stronglyMeasurable hA
    (fun n ↦ hV.isStronglyPredictable.ite_norm_le n) hV.norm (fun _ _ _ ↦ norm_ite_norm_le_self)
    (fun t ω ↦ tendsto_const_nhds.congr' ?_) (fun n ↦ (hY n).isRightContinuous)
    (fun n ↦ (hY n).stronglyMeasurable) hY_eq hZ.isRightContinuous hZ.stronglyMeasurable hZ_eq
  filter_upwards [eventually_ge_atTop ⌈‖V t ω‖⌉₊] with n hn
  rw [ite_eq_left (Nat.ceil_le.1 hn)]

/-- **The integral with respect to a control process of the real and of the dual integrands is a
semimartingale**: let `X` be a semimartingale with values in a separable Hilbert space and `A` a
control process of `X` both for the real integrands and for the integrands in the dual
`F →L[ℝ] ℝ`. For a real predictable process `V` integrable with respect to `A`, `∫ V dX` is
indistinguishable from a semimartingale.

The integral has a control process for the dual integrands, `φ ↦ ∫ φ d(∫ V dX) = ∫ V φ dX`
(`isControlProcess_stochIntegral`), and an adapted càdlàg process with such a control process is a
semimartingale (`IsControlProcess.isSemimartingale_eval`). -/
theorem IsSemimartingale.exists_isSemimartingale_stochIntegral_of_isControlIntegrable
    [TopologicalSpace.SeparableSpace F] {X : ι → Ω → F} (hX : IsSemimartingale X 𝓕 P)
    (hA : IsControlProcess (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) X A 𝓕 P)
    (hA' : IsControlProcess (.id ℝ (F →L[ℝ] ℝ)) X A 𝓕 P) (hV : IsControlIntegrable 𝓕 A V) :
    ∃ Z : ι → Ω → F, IsSemimartingale Z 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, Z t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P t ω := by
  obtain ⟨Z, hZ_ad, hZ_cadlag, hZ_eq⟩ := exists_stronglyAdapted_isCadlag_ae_eq
    (stronglyAdapted_stochIntegral hX.stronglyAdapted) (hX.ae_isCadlag_stochIntegral ⟨A, hA, hV⟩)
  have hZA := isControlProcess_stochIntegral hX.isRightContinuous hX.stronglyMeasurable hA hA'
    (B₁ := ContinuousLinearMap.id ℝ (F →L[ℝ] ℝ))
    (B₃ := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (F →L[ℝ] ℝ) →L[ℝ] F →L[ℝ] ℝ).flip)
    (fun x y z ↦ by simp) hV hZ_eq
  exact ⟨Z, hZA.isSemimartingale_eval hZ_ad hZ_cadlag, hZ_eq⟩

/-- **The integrands of control processes belong to `L(X)`, in infinite dimension**: let `X` be a
semimartingale with values in a separable Hilbert space and `A` a control process of `X` both for
the real integrands and for the integrands in the dual `F →L[ℝ] ℝ`. A real predictable process
integrable with respect to `A` belongs to `L(X)`, and its integral is the integral with respect to
control processes.

The control process for the dual integrands cannot be omitted: for `X_t = ∑ₖ aₖ 1_{t ≥ tₖ} eₖ`
with `∑ₖ |aₖ| < ∞` on a one-point space and `V_{tₖ} = cₖ` with `∑ₖ cₖ² aₖ² < ∞ = ∑ₖ |cₖ aₖ|`, `V`
is integrable with respect to a control process for the real integrands, but `∫ V dX` has infinite
variation. Nor can the control process for the real integrands: for `X = ∑ₖ ∫ σₖ dWᵏ eₖ` with
independent Brownian motions `Wᵏ` and, at each time `t`, `σₖ(t)² = f(t) / N(t)` for `N(t)` indices
`k` and `0` otherwise, `∫ f / N dt` is a control process of `X` for the dual integrands, while
`V ∈ L(X)` requires `∫ V² f dt < ∞`. -/
theorem IsSemimartingale.isSemimartIntegrable_of_isControlIntegrable
    [TopologicalSpace.SeparableSpace F] {X : ι → Ω → F} (hX : IsSemimartingale X 𝓕 P)
    (hA : IsControlProcess (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) X A 𝓕 P)
    (hA' : IsControlProcess (.id ℝ (F →L[ℝ] ℝ)) X A 𝓕 P) (hV : IsControlIntegrable 𝓕 A V) :
    IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t,
        (V ●[𝓕, P] X) t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P t ω := by
  obtain ⟨Z, hZ, hZ_eq⟩ := hX.exists_isSemimartingale_stochIntegral_of_isControlIntegrable hA hA' hV
  obtain ⟨Y, hY, hY_eq⟩ := hX.exists_isSemimartingale_stochIntegral_ite
    (B := ContinuousLinearMap.lsmul ℝ ℝ) hV.isStronglyPredictable
  have h := hX.tendstoEmery_of_isControlIntegrable hA hV hY hY_eq hZ hZ_eq
  have hint := IsSemimartIntegrable.of_tendstoEmery hV.isStronglyPredictable hY hY_eq hZ h
  refine ⟨hint, ?_⟩
  filter_upwards [hint.ae_eq_of_tendstoEmery hY hY_eq hZ h, hZ_eq] with ω h₁ h₂ t
  rw [← h₁ t, h₂ t]

/-- **Sums of integrands of different control processes, in infinite dimension**: for real
processes `V₁` and `V₂` integrable with respect to control processes `A₁` and `A₂` of the
semimartingale `X`, each a control process both for the real and for the dual integrands,
`V₁ + V₂ ∈ L(X)` and `∫ (V₁ + V₂) dX = ∫ V₁ dX + ∫ V₂ dX`, up to indistinguishability, the
integrals on the right being integrals with respect to control processes. -/
theorem IsSemimartingale.ae_semimartIntegral_add_of_isControlIntegrable
    [TopologicalSpace.SeparableSpace F] {X : ι → Ω → F} (hX : IsSemimartingale X 𝓕 P)
    {A₁ A₂ : ι → Ω → ℝ} {V₁ V₂ : ι → Ω → ℝ}
    (hA₁ : IsControlProcess (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) X A₁ 𝓕 P)
    (hA₁' : IsControlProcess (.id ℝ (F →L[ℝ] ℝ)) X A₁ 𝓕 P) (hV₁ : IsControlIntegrable 𝓕 A₁ V₁)
    (hA₂ : IsControlProcess (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) X A₂ 𝓕 P)
    (hA₂' : IsControlProcess (.id ℝ (F →L[ℝ] ℝ)) X A₂ 𝓕 P) (hV₂ : IsControlIntegrable 𝓕 A₂ V₂) :
    IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) (V₁ + V₂) X 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, ((V₁ + V₂) ●[𝓕, P] X) t ω
        = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) V₁ X 𝓕 P t ω
          + stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) V₂ X 𝓕 P t ω := by
  obtain ⟨h₁, e₁⟩ := hX.isSemimartIntegrable_of_isControlIntegrable hA₁ hA₁' hV₁
  obtain ⟨h₂, e₂⟩ := hX.isSemimartIntegrable_of_isControlIntegrable hA₂ hA₂' hV₂
  obtain ⟨h, e⟩ := h₁.add hX h₂
  refine ⟨h, ?_⟩
  filter_upwards [e, e₁, e₂] with ω h₀ h₁ h₂ t
  rw [h₀ t, h₁ t, h₂ t]

end Convergence

/-! ### Real semimartingales and finite dimension -/

/-- **The truncations of a process integrable with respect to a control process are Cauchy in the
Émery topology**: let `X` be a real semimartingale, `A` a control process of `X` and `V` a
predictable process integrable with respect to `A`. If `Y n` are semimartingales
indistinguishable from the integrals of the truncations `V 1_{|V| ≤ n}`, then `Y` is a Cauchy
sequence in the Émery topology. For a real `X`, the control processes for the real and for the dual
integrands are the same, so that the integrals converge to `∫ V dX`
(`IsSemimartingale.tendstoEmery_of_isControlIntegrable`). -/
theorem IsSemimartingale.cauchyEmery_of_isControlIntegrable {X : ι → Ω → ℝ}
    (hX : IsSemimartingale X 𝓕 P)
    (hA : IsControlProcess (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) X A 𝓕 P)
    (hV : IsControlIntegrable 𝓕 A V) {Y : ℕ → ι → Ω → ℝ}
    (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t, Y n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun t ω ↦ if |V t ω| ≤ n then V t ω else 0) X 𝓕 P t ω) :
    CauchyEmery 𝓕 P Y := by
  have h_eq : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) = ContinuousLinearMap.id ℝ (ℝ →L[ℝ] ℝ) := by
    ext φ
    simp
  have hA' : IsControlProcess (.id ℝ (ℝ →L[ℝ] ℝ)) X A 𝓕 P := by
    rw [← h_eq]
    exact hA.comp_left _ fun φ ↦ (φ.le_opNorm 1).trans (by simp)
  obtain ⟨Z, hZ, hZ_eq⟩ := hX.exists_isSemimartingale_stochIntegral_of_isControlIntegrable hA hA' hV
  exact (hX.tendstoEmery_of_isControlIntegrable hA hV hY
    (fun n ↦ by simpa only [Real.norm_eq_abs] using hY_eq n) hZ hZ_eq).cauchyEmery hY hZ

/-- **The integrands of control processes belong to `L(X)`**: let `X` be a semimartingale with
values in a finite-dimensional inner product space and `A` a control process of `X` for the real
integrands. A real predictable process integrable with respect to `A` is integrable for a
decomposition of `X`. -/
theorem IsSemimartingale.isDecompositionIntegrable_of_isControlIntegrable [FiniteDimensional ℝ F]
    {X : ι → Ω → F} (hX : IsSemimartingale X 𝓕 P)
    (hA : IsControlProcess (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) X A 𝓕 P)
    (hV : IsControlIntegrable 𝓕 A V) :
    IsDecompositionIntegrable V X 𝓕 P := by
  set b := stdOrthonormalBasis ℝ F
  refine (hX.isDecompositionIntegrable_iff_forall_inner b hV.isStronglyPredictable).2 fun i ↦ ?_
  -- each coordinate is a real semimartingale controlled by `A`
  have hXi : IsSemimartingale (fun t ω ↦ inner ℝ (b i) (X t ω)) 𝓕 P :=
    hX.continuousLinearMap_comp (innerSL ℝ (b i))
  have hAi : IsControlProcess (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
      (fun t ω ↦ inner ℝ (b i) (X t ω)) A 𝓕 P :=
    hA.continuousLinearMap_comp (innerSL ℝ (b i)) (by rw [innerSL_apply_norm, b.orthonormal.1 i])
  choose Y hY hY_eq using fun n : ℕ ↦ hXi.exists_isSemimartingale_stochIntegral
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (hV.isStronglyPredictable.ite_abs_le n)
    fun _ _ ↦ Real.norm_ite_abs_le_le n.cast_nonneg
  exact (hXi.isDecompositionIntegrable_iff_cauchyEmery hV.isStronglyPredictable hY hY_eq).2
    (hXi.cauchyEmery_of_isControlIntegrable hAi hV hY hY_eq)

/-- **`X`-integrable processes are integrable for a decomposition**: in finite dimension, a real
process integrable with respect to some control process of the semimartingale `X` is integrable for
a decomposition of `X`. -/
theorem IsSemimartingale.isDecompositionIntegrable_of_isStochIntegrable [FiniteDimensional ℝ F]
    {X : ι → Ω → F} (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStochIntegrable (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) V X 𝓕 P) :
    IsDecompositionIntegrable V X 𝓕 P := by
  obtain ⟨A, hA, hVA⟩ := hV
  exact hX.isDecompositionIntegrable_of_isControlIntegrable hA hVA

/-- **The integrands of control processes are integrable**: in finite dimension, a real process
integrable with respect to some control process of the semimartingale `X` is integrable with
respect to `X`, and its integral is the integral with respect to control processes. -/
theorem IsSemimartingale.isSemimartIntegrable_of_isStochIntegrable [FiniteDimensional ℝ F]
    {X : ι → Ω → F} (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStochIntegrable (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) V X 𝓕 P) :
    IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t,
        (V ●[𝓕, P] X) t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P t ω := by
  have h := (hX.isSemimartIntegrable_of_isDecompositionIntegrable
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (hX.isDecompositionIntegrable_of_isStochIntegrable hV)).1
  exact ⟨h, hX.semimartIntegral_eq_stochIntegral h hV⟩

/-- **Sums of integrands of different control processes**: in finite dimension, for real processes
`V₁` and `V₂` integrable with respect to possibly different control processes of the semimartingale
`X`, `V₁ + V₂` is integrable with respect to `X` and `∫ (V₁ + V₂) dX = ∫ V₁ dX + ∫ V₂ dX`, up to
indistinguishability, the integrals on the right being integrals with respect to control
processes. -/
theorem IsSemimartingale.ae_semimartIntegral_add_of_isStochIntegrable [FiniteDimensional ℝ F]
    {X : ι → Ω → F} (hX : IsSemimartingale X 𝓕 P) {V₁ V₂ : ι → Ω → ℝ}
    (hV₁ : IsStochIntegrable (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) V₁ X 𝓕 P)
    (hV₂ : IsStochIntegrable (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) V₂ X 𝓕 P) :
    IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) (V₁ + V₂) X 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, ((V₁ + V₂) ●[𝓕, P] X) t ω
        = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) V₁ X 𝓕 P t ω
          + stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) V₂ X 𝓕 P t ω := by
  obtain ⟨h₁, e₁⟩ := hX.isSemimartIntegrable_of_isStochIntegrable hV₁
  obtain ⟨h₂, e₂⟩ := hX.isSemimartIntegrable_of_isStochIntegrable hV₂
  obtain ⟨h, e⟩ := h₁.add hX h₂
  refine ⟨h, ?_⟩
  filter_upwards [e, e₁, e₂] with ω h₀ h₁ h₂ t
  rw [h₀ t, h₁ t, h₂ t]

end ProbabilityTheory
