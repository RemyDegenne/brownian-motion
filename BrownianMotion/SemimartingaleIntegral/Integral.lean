/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.SemimartingaleIntegral.Modification
public import BrownianMotion.SemimartingaleIntegral.Properties

/-!
# The stochastic integral against a semimartingale

Let `X` be a semimartingale with values in a Hilbert space `F` and `B : E →L[ℝ] F →L[ℝ] G`. A
predictable process `V` is *integrable with respect to `X`* for `B`, `V ∈ L(X)`
(`IsSemimartIntegrable B V X 𝓕 P`), if the integrals `∫ B (V 1_{‖V‖ ≤ n}, dX)` of its truncations,
which are bounded, converge in the Émery topology to a semimartingale. The integral
`∫ B (V, dX)` (`semimartIntegral B V X 𝓕 P`, notation `V ●[B; 𝓕, P] X`) is that limit.

The class depends on `B`: for `X = (W, -W)` in `ℝ²` and `V = c (1, 1)`, `⟪V, dX⟫ = 0`, so that `V`
is integrable for the inner product whatever `c`. It contains the processes integrable for a
decomposition `X = X_⊥ + N + A` (`IsDecompositionIntegrable`, He–Wang–Yan 9.13), with the same
integral (`IsSemimartingale.isSemimartIntegrable_of_isDecompositionIntegrable`), and for a real
integrand it is that class (`IsSemimartingale.isSemimartIntegrable_iff_isDecompositionIntegrable`,
in `BrownianMotion.SemimartingaleIntegral.MeminHilbert`). The integrals are semimartingales by
definition: in infinite dimension the integrals of the truncations can converge in the Émery
topology to a process which is not a semimartingale, and the integrand is then not in `L(X)`.

The approximation by the truncations is not special: for real predictable processes `K n` with
`|K n| ≤ 1`, `K n → 1` and `K n V` bounded, `V ∈ L(X)` if and only if the integrals
`∫ B (K n V, dX)` converge in the Émery topology to a semimartingale, and the limits agree
(`IsSemimartingale.isSemimartIntegrable_of_tendstoEmery_smul`,
`IsSemimartIntegrable.tendstoEmery_smul`). Both directions compare `∫ B (1_{‖V‖ ≤ m} K n V, dX)`
with `∫ 1_{‖V‖ ≤ m} d(∫ B (K n V, dX))` and `∫ K n d(∫ B (V 1_{‖V‖ ≤ m}, dX))` by associativity, and
use the continuity of `Y ↦ ∫ K dY` in the Émery topology (`TendstoEmery.stochIntegral_lsmul`) and
the dominated convergence theorem for bounded integrands. This gives the linearity of the class
and of the integral, and the associativity `∫ B (K V, dX) = ∫ K d(∫ B (V, dX))` for a bounded real
predictable `K`.

## Conventions

* The time index `ι` is a conditionally complete linear order with a least element `⊥` and a
  Polish order topology, for example `ℕ`, `ℝ≥0` or a closed interval of `ℝ`. The integral starts at
  `⊥` and vanishes there: `(V ●[B; 𝓕, P] X) ⊥ = 0` (`semimartIntegral_bot`), as in Jacod–Shiryaev.
  The value of `V` at `⊥` plays no role (`IsSemimartIntegrable.congr_of_bot_lt`).
* The integrator takes values in a Hilbert space `F` and the integral in a Hilbert space `G`; the
  integrand takes values in any real normed space `E`, paired with the integrator by the
  continuous bilinear map `B`. No separability is assumed.
* The definitions make sense for any filtration and measure. The theorems assume a finite measure
  and the usual conditions: `𝓕` is right-continuous and complete.
* Identities between processes hold up to indistinguishability.

## Main definitions

* `ProbabilityTheory.IsSemimartIntegrable B V X 𝓕 P`: `V` is integrable with respect to `X` for
  `B`.
* `ProbabilityTheory.semimartIntegral B V X 𝓕 P` (notation `V ●[B; 𝓕, P] X`, and `V ●[𝓕, P] X`
  for a real integrand `V` and `B` the scalar multiplication): the integral `∫ B (V, dX)`.

## Main statements

* `ProbabilityTheory.IsSemimartIntegrable.tendstoEmery`: the integrals of the truncations converge
  to the integral in the Émery topology.
* `ProbabilityTheory.IsSemimartingale.isSemimartIntegrable_of_isDecompositionIntegrable`: the
  processes integrable for a decomposition belong to `L(X)`, with the same integral.
* `ProbabilityTheory.IsSemimartingale.isSemimartIntegrable_of_bddAbove`,
  `ProbabilityTheory.IsSemimartingale.semimartIntegral_eq_stochIntegral_of_bddAbove`: locally
  bounded predictable processes are integrable, and their integral is the integral with respect to
  control processes.
* `ProbabilityTheory.IsSemimartingale.semimartIntegral_eq_stochIntegral`: agreement with
  `stochIntegral` on the processes integrable with respect to a control process.
* `ProbabilityTheory.IsSemimartingale.isSemimartIntegrable_of_tendstoEmery_smul`,
  `ProbabilityTheory.IsSemimartIntegrable.tendstoEmery_smul`: any dominated approximation by bounded
  scalar multiples gives the integral.
* `ProbabilityTheory.IsSemimartIntegrable.smul_left`: for a bounded predictable real `K`,
  `K V ∈ L(X)` and `∫ B (K V, dX) = ∫ K d(∫ B (V, dX))`.
* `ProbabilityTheory.IsSemimartIntegrable.add`, `ProbabilityTheory.IsSemimartIntegrable.const_smul`:
  `L(X)` is a vector space and the integral is linear.
* `ProbabilityTheory.IsElementaryIntegralExtension.ae_eq_semimartIntegral`: uniqueness of the
  integral among the extensions of the elementary integral. The characterization by
  associativity, valid for vector integrands, and the maximality of `L(X)` are in
  `BrownianMotion.SemimartingaleIntegral.Characterization`.

## References

* M. Émery, *Une topologie sur l'espace des semimartingales*, Séminaire de Probabilités XIII.
* J. Mémin, *Espaces de semi martingales et changement de probabilité*, Z. Wahrsch. Verw. Gebiete
  52, 1980.
* J. Jacod, *Intégrales stochastiques par rapport à une semimartingale vectorielle et changements
  de filtration*, Séminaire de Probabilités XIV.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology ProbabilityTheory.SimpleProcess

/-- The truncation `x 1_{‖x‖ ≤ c}` is bounded by `c ≥ 0`. -/
lemma norm_ite_norm_le_le {E : Type*} [NormedAddCommGroup E] {x : E} {c : ℝ} (hc : 0 ≤ c) :
    ‖if ‖x‖ ≤ c then x else 0‖ ≤ c := by
  split_ifs with h
  · exact h
  · simpa using hc

/-- The truncation `x 1_{‖x‖ ≤ c}` is bounded by `‖x‖`. -/
lemma norm_ite_norm_le_self {E : Type*} [NormedAddCommGroup E] {x : E} {c : ℝ} :
    ‖if ‖x‖ ≤ c then x else 0‖ ≤ ‖x‖ := by
  split_ifs <;> simp

namespace ProbabilityTheory

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {V V₁ V₂ : ι → Ω → E}

/-! ### Integrals against semimartingales of bounded integrands -/

section Bounded

/-- **Subtractivity of the integral in the integrator**, for a bounded predictable integrand. -/
lemma IsSemimartingale.ae_stochIntegral_sub_right {Y₁ Y₂ : ι → Ω → F}
    (hY₁ : IsSemimartingale Y₁ 𝓕 P) (hY₂ : IsSemimartingale Y₂ 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) {C : ℝ} (hV_le : ∀ t ω, ‖V t ω‖ ≤ C) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B V (fun t ω ↦ Y₁ t ω - Y₂ t ω) 𝓕 P t ω
      = stochIntegral B V Y₁ 𝓕 P t ω - stochIntegral B V Y₂ 𝓕 P t ω := by
  have h := (hY₁.sub hY₂).stochIntegral_add_right (B := B) hY₂ hV
    fun ω t ↦ ⟨C, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hV_le s ω⟩
  rw [sub_add_cancel] at h
  filter_upwards [h] with ω hω t
  rw [hω t, add_sub_cancel_right]
  rfl

/-- **Associativity for bounded integrands**: for bounded predictable `V` and real `K` and a
semimartingale `Y` indistinguishable from `∫ B (V, dX)`, `∫ K dY = ∫ B (K V, dX)`. -/
lemma IsSemimartingale.ae_stochIntegral_lsmul_stochIntegral (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) {C : ℝ} (hV_le : ∀ t ω, ‖V t ω‖ ≤ C)
    {Y : ι → Ω → G} (hY : IsSemimartingale Y 𝓕 P)
    (hY_eq : ∀ᵐ ω ∂P, ∀ t, Y t ω = stochIntegral B V X 𝓕 P t ω)
    {K : ι → Ω → ℝ} (hK : IsStronglyPredictable 𝓕 K) {M : ℝ} (hK_le : ∀ t ω, |K t ω| ≤ M) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K Y 𝓕 P t ω
      = stochIntegral B (fun t ω ↦ K t ω • V t ω) X 𝓕 P t ω := by
  have hV_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t) :=
    ⟨C, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hV_le s ω⟩
  have hK_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖K s ω‖) '' Iic t) :=
    ⟨M, fun _ ⟨s, _, hs⟩ ↦ hs ▸ (Real.norm_eq_abs _).trans_le (hK_le s ω)⟩
  have hKV : IsStronglyPredictable 𝓕 (fun t ω ↦ K t ω • V t ω) := hK.smul hV
  have hKV_le (t : ι) (ω : Ω) : ‖K t ω • V t ω‖ ≤ M * C := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hK_le t ω) (hV_le t ω) (norm_nonneg _) ((abs_nonneg _).trans (hK_le t ω))
  have hKV_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖K s ω • V s ω‖) '' Iic t) :=
    ⟨M * C, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hKV_le s ω⟩
  have h := hX.ae_decompositionIntegral_decompositionIntegral_of_norm_le (B := B)
    (B₁ := ContinuousLinearMap.lsmul ℝ ℝ) (B₃ := ContinuousLinearMap.lsmul ℝ ℝ) (B₄ := B)
    (fun x y z ↦ by simp) (hX.isDecompositionIntegrable_of_bddAbove hV hV_bdd) hY
    (by
      filter_upwards [hY_eq, hX.decompositionIntegral_eq_stochIntegral_of_bddAbove (B := B) hV
        hV_bdd] with ω h₁ h₂ t
      rw [h₁ t, h₂ t]) hK (M := M) fun t ω ↦ (Real.norm_eq_abs _).trans_le (hK_le t ω)
  filter_upwards [h, hY.decompositionIntegral_eq_stochIntegral_of_bddAbove
      (B := ContinuousLinearMap.lsmul ℝ ℝ) hK hK_bdd,
    hX.decompositionIntegral_eq_stochIntegral_of_bddAbove (B := B) hKV hKV_bdd] with ω h₁ h₂ h₃ t
  rw [← h₂ t, h₁ t]
  exact h₃ t

end Bounded

/-! ### Convergence in the Émery topology -/

section Emery

omit [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- The convergence in the Émery topology is not affected by replacing the processes and the
limit by indistinguishable semimartingales. -/
lemma TendstoEmery.congr_ae {Y Y' : ℕ → ι → Ω → G} {Z Z' : ι → Ω → G} (h : TendstoEmery 𝓕 P Y Z)
    (hY' : ∀ n, IsSemimartingale (Y' n) 𝓕 P) (hZ' : IsSemimartingale Z' 𝓕 P)
    (hYY' : ∀ n, ∀ᵐ ω ∂P, ∀ t, Y n t ω = Y' n t ω) (hZZ' : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z' t ω) :
    TendstoEmery 𝓕 P Y' Z' := by
  refine ⟨h.1.congr' (Eventually.of_forall fun n ↦ ?_) ?_, fun T ε hε ↦ ?_⟩
  · filter_upwards [hYY' n] with ω hω using hω ⊥
  · filter_upwards [hZZ'] with ω hω using hω ⊥
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.2 T ε hε)
    (fun _ ↦ zero_le) fun n ↦ iSup_mono fun K ↦ iSup_mono fun _ ↦ iSup_mono fun _ ↦ ?_
  have hD : IsSemimartingale (fun t ω ↦ Y' n t ω - Z' t ω) 𝓕 P := (hY' n).sub hZ'
  have h_eq := ae_stochIntegral_eq_of_ae_eq (𝓕 := 𝓕) (B := ContinuousLinearMap.lsmul ℝ ℝ) (V := K)
    (X := fun t ω ↦ Y n t ω - Z t ω) (Y := fun t ω ↦ Y' n t ω - Z' t ω) hD.isRightContinuous
    hD.stronglyMeasurable (by filter_upwards [hYY' n, hZZ'] with ω h₁ h₂ t; rw [h₁ t, h₂ t])
  refine measure_mono_ae ?_
  filter_upwards [h_eq] with ω hω (hmem : ε ≤ _)
  show ε ≤ _
  simpa only [hω] using hmem

/-- The convergence in the Émery topology implies the convergence in ucp of the integrals of a
bounded predictable real process. -/
lemma TendstoEmery.tendstoUcp_stochIntegral {Y : ℕ → ι → Ω → G} {Z : ι → Ω → G}
    (h : TendstoEmery 𝓕 P Y Z) (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hZ : IsSemimartingale Z 𝓕 P) {K : ι → Ω → ℝ} (hK : IsStronglyPredictable 𝓕 K)
    (hK_le : ∀ t ω, |K t ω| ≤ 1) :
    TendstoUcp P (fun n ↦ stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (Y n) 𝓕 P)
      (stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K Z 𝓕 P) := by
  intro T ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.2 T ε hε)
    (fun _ ↦ zero_le) fun n ↦ ?_
  refine le_trans ?_ (le_iSup₂_of_le K hK (le_iSup_of_le hK_le le_rfl))
  refine measure_mono_ae ?_
  filter_upwards [(hY n).ae_stochIntegral_sub_right (B := ContinuousLinearMap.lsmul ℝ ℝ) hZ hK
    (C := 1) fun t ω ↦ (Real.norm_eq_abs _).trans_le (hK_le t ω)] with ω hω (hmem : ε ≤ _)
  show ε ≤ _
  simpa only [hω] using hmem

/-- **Continuity of the integral in the Émery topology**: if the semimartingales `Y n` converge to
`Z` in the Émery topology, then so do versions of the integrals `∫ K dY n` to a version of
`∫ K dZ`, for a predictable real process `K` with `|K| ≤ 1`. -/
lemma TendstoEmery.stochIntegral_lsmul {Y : ℕ → ι → Ω → G} {Z : ι → Ω → G}
    (h : TendstoEmery 𝓕 P Y Z) (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hZ : IsSemimartingale Z 𝓕 P) {K : ι → Ω → ℝ} (hK : IsStronglyPredictable 𝓕 K)
    (hK_le : ∀ t ω, |K t ω| ≤ 1) {W : ℕ → ι → Ω → G} (hW : ∀ n, IsSemimartingale (W n) 𝓕 P)
    (hW_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t,
      W n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (Y n) 𝓕 P t ω)
    {W' : ι → Ω → G}
    (hW'_eq : ∀ᵐ ω ∂P, ∀ t, W' t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K Z 𝓕 P t ω) :
    TendstoEmery 𝓕 P W W' := by
  have hK_norm (t : ι) (ω : Ω) : ‖K t ω‖ ≤ 1 := (Real.norm_eq_abs _).trans_le (hK_le t ω)
  refine ⟨tendstoInMeasure_of_tendsto_ae
    (fun n ↦ ((hW n).stronglyMeasurable ⊥).aestronglyMeasurable) ?_, fun T ε hε ↦ ?_⟩
  · filter_upwards [ae_all_iff.2 hW_eq, hW'_eq] with ω h₁ h₂
    simp only [h₁ _ ⊥, h₂ ⊥, stochIntegral_bot, Pi.zero_apply]
    exact tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.2 T ε hε)
    (fun _ ↦ zero_le) fun n ↦ iSup₂_le fun K' hK' ↦ iSup_le fun hK'_le ↦ ?_
  -- a version `D` of `∫ K d(Y n - Z)`
  have hYZ : IsSemimartingale (fun t ω ↦ Y n t ω - Z t ω) 𝓕 P := (hY n).sub hZ
  obtain ⟨D, hD, hD_eq⟩ := hYZ.exists_isSemimartingale_stochIntegral
    (B := ContinuousLinearMap.lsmul ℝ ℝ) hK hK_norm
  have hWD : ∀ᵐ ω ∂P, ∀ t, W n t ω - W' t ω = D t ω := by
    filter_upwards [hW_eq n, hW'_eq, hD_eq, (hY n).ae_stochIntegral_sub_right
      (B := ContinuousLinearMap.lsmul ℝ ℝ) hZ hK hK_norm] with ω h₁ h₂ h₃ h₄ t
    rw [h₁ t, h₂ t, h₃ t, h₄ t]
  have h₁ := ae_stochIntegral_eq_of_ae_eq (𝓕 := 𝓕) (B := ContinuousLinearMap.lsmul ℝ ℝ) (V := K')
    (X := fun t ω ↦ W n t ω - W' t ω) hD.isRightContinuous hD.stronglyMeasurable hWD
  have h₂ := hYZ.ae_stochIntegral_lsmul_stochIntegral
    (B := ContinuousLinearMap.lsmul ℝ ℝ) hK hK_norm hD hD_eq hK' hK'_le
  refine le_trans ?_ (le_iSup₂_of_le (fun t ω ↦ K' t ω • K t ω) (hK'.smul hK)
    (le_iSup_of_le (fun t ω ↦ ?_) le_rfl))
  · refine measure_mono_ae ?_
    filter_upwards [h₁, h₂] with ω e₁ e₂ (hmem : ε ≤ _)
    show ε ≤ _
    simpa only [e₁, e₂] using hmem
  · dsimp only
    rw [smul_eq_mul, abs_mul]
    exact (mul_le_mul (hK'_le t ω) (hK_le t ω) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- **Sums of limits in the Émery topology.** -/
lemma TendstoEmery.add {Y₁ Y₂ : ℕ → ι → Ω → G} {Z₁ Z₂ : ι → Ω → G}
    (h₁ : TendstoEmery 𝓕 P Y₁ Z₁) (h₂ : TendstoEmery 𝓕 P Y₂ Z₂)
    (hY₁ : ∀ n, IsSemimartingale (Y₁ n) 𝓕 P) (hY₂ : ∀ n, IsSemimartingale (Y₂ n) 𝓕 P)
    (hZ₁ : IsSemimartingale Z₁ 𝓕 P) (hZ₂ : IsSemimartingale Z₂ 𝓕 P) :
    TendstoEmery 𝓕 P (fun n ↦ Y₁ n + Y₂ n) (Z₁ + Z₂) := by
  refine ⟨h₁.1.add h₂.1, fun T ε hε ↦ ?_⟩
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have h_sum := (h₁.2 T (ε / 2) hε2).add (h₂.2 T (ε / 2) hε2)
  rw [add_zero] at h_sum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_sum (fun _ ↦ zero_le)
    fun n ↦ iSup₂_le fun K hK ↦ iSup_le fun hK_le ↦ ?_
  have hK_norm (t : ι) (ω : Ω) : ‖K t ω‖ ≤ 1 := (Real.norm_eq_abs _).trans_le (hK_le t ω)
  have h_eq : (fun t ω ↦ (Y₁ n + Y₂ n) t ω - (Z₁ + Z₂) t ω)
      = (fun t ω ↦ Y₁ n t ω - Z₁ t ω) + fun t ω ↦ Y₂ n t ω - Z₂ t ω := by
    ext t ω
    simp only [Pi.add_apply]
    abel
  have hD₁ : IsSemimartingale (fun t ω ↦ Y₁ n t ω - Z₁ t ω) 𝓕 P := (hY₁ n).sub hZ₁
  have hD₂ : IsSemimartingale (fun t ω ↦ Y₂ n t ω - Z₂ t ω) 𝓕 P := (hY₂ n).sub hZ₂
  have h_add := hD₁.stochIntegral_add_right (B := ContinuousLinearMap.lsmul ℝ ℝ) hD₂ hK
    fun ω t ↦ ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hK_norm s ω⟩
  rw [h_eq]
  refine le_trans ?_ (add_le_add (le_iSup₂_of_le K hK (le_iSup_of_le hK_le le_rfl))
    (le_iSup₂_of_le K hK (le_iSup_of_le hK_le le_rfl)))
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [h_add] with ω hω (hmem : ε ≤ _)
  simp only [mem_union, mem_ofPred_eq]
  by_contra! hlt
  refine (lt_irrefl ε) (hmem.trans_lt ?_)
  calc ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
        ((fun t ω ↦ Y₁ n t ω - Z₁ t ω) + fun t ω ↦ Y₂ n t ω - Z₂ t ω) 𝓕 P t ω‖ₑ
      ≤ (⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
          (fun t ω ↦ Y₁ n t ω - Z₁ t ω) 𝓕 P t ω‖ₑ)
        + ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
          (fun t ω ↦ Y₂ n t ω - Z₂ t ω) 𝓕 P t ω‖ₑ := by
        refine iSup₂_le fun t ht ↦ ?_
        rw [hω t]
        exact (eNorm_add_le _ _).trans (add_le_add (le_iSup₂_of_le t ht le_rfl)
          (le_iSup₂_of_le t ht le_rfl))
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hlt.1 hlt.2
    _ = ε := ENNReal.add_halves ε

/-- **Dominated convergence in the Émery topology**, for bounded predictable real integrands: if
`K n → K₀` pointwise with `|K n| ≤ C`, versions of the integrals `∫ K n dZ` converge to a version
of `∫ K₀ dZ` in the Émery topology. -/
lemma IsSemimartingale.tendstoEmery_stochIntegral_lsmul {Z : ι → Ω → G}
    (hZ : IsSemimartingale Z 𝓕 P) {K : ℕ → ι → Ω → ℝ} {K₀ : ι → Ω → ℝ}
    (hK : ∀ n, IsStronglyPredictable 𝓕 (K n)) (hK₀ : IsStronglyPredictable 𝓕 K₀) {C : ℝ}
    (hK_le : ∀ n t ω, |K n t ω| ≤ C) (hK_lim : ∀ t ω, Tendsto (fun n ↦ K n t ω) atTop (𝓝 (K₀ t ω)))
    {W : ℕ → ι → Ω → G} (hW : ∀ n, IsSemimartingale (W n) 𝓕 P)
    (hW_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t,
      W n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (K n) Z 𝓕 P t ω)
    {W' : ι → Ω → G} (hW' : IsSemimartingale W' 𝓕 P)
    (hW'_eq : ∀ᵐ ω ∂P, ∀ t, W' t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K₀ Z 𝓕 P t ω) :
    TendstoEmery 𝓕 P W W' := by
  have hK₀_le (t : ι) (ω : Ω) : |K₀ t ω| ≤ C :=
    le_of_tendsto' ((hK_lim t ω).abs) fun n ↦ hK_le n t ω
  have hbdd {L : ι → Ω → ℝ} (hL : ∀ t ω, |L t ω| ≤ C) (ω : Ω) (t : ι) :
      BddAbove ((fun s ↦ ‖L s ω‖) '' Iic t) :=
    ⟨C, fun _ ⟨s, _, hs⟩ ↦ hs ▸ (Real.norm_eq_abs _).trans_le (hL s ω)⟩
  have hU : IsDecompositionIntegrable (fun (_ : ι) (_ : Ω) ↦ |C|) Z 𝓕 P :=
    hZ.isDecompositionIntegrable_of_bddAbove (isStronglyPredictable_const 𝓕 _)
      fun ω t ↦ ⟨|C|, fun _ ⟨s, _, hs⟩ ↦ hs ▸ by simp⟩
  refine hZ.tendstoEmery_decompositionIntegral (B := ContinuousLinearMap.lsmul ℝ ℝ) hU hK
    (fun n t ω ↦ ?_) hK_lim hW (fun n ↦ ?_) hW' ?_
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    exact (hK_le n t ω).trans (le_abs_self C)
  · filter_upwards [hW_eq n, hZ.decompositionIntegral_eq_stochIntegral_of_bddAbove
      (B := ContinuousLinearMap.lsmul ℝ ℝ) (hK n) (hbdd (hK_le n))] with ω h₁ h₂ t
    rw [h₁ t, h₂ t]
  · filter_upwards [hW'_eq, hZ.decompositionIntegral_eq_stochIntegral_of_bddAbove
      (B := ContinuousLinearMap.lsmul ℝ ℝ) hK₀ (hbdd hK₀_le)] with ω h₁ h₂ t
    rw [h₁ t, h₂ t]

/-- The integral of the constant `1` against a semimartingale `Z` is `Z - Z_⊥`. -/
lemma IsSemimartingale.ae_stochIntegral_lsmul_one {Z : ι → Ω → G} (hZ : IsSemimartingale Z 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (fun _ _ ↦ (1 : ℝ)) Z 𝓕 P t ω
      = Z t ω - Z ⊥ ω := by
  obtain ⟨A, hA⟩ := hZ.exists_isControlProcess (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)
  have h_pred : IsStronglyPredictable 𝓕
      (fun (s : ι) (_ : Ω) ↦ if (s : WithTop ι) ≤ ⊥ then (0 : ℝ) else 1) :=
    StronglyMeasurable.ite (isStoppingTime_const' 𝓕 ⊥).measurableSet_predictable_setOf_le
      stronglyMeasurable_const stronglyMeasurable_const
  have h_int : IsStochIntegrable (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)
      (fun (s : ι) (_ : Ω) ↦ if (s : WithTop ι) ≤ ⊥ then (0 : ℝ) else 1) Z 𝓕 P :=
    ⟨A, hA, IsControlIntegrable.of_bddAbove h_pred fun ω t ↦ ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ by
      dsimp only
      split_ifs <;> simp⟩⟩
  have h_bot := stochIntegral_congr_of_bot_lt hZ.isRightContinuous hZ.stronglyMeasurable h_int
    (V' := fun _ _ ↦ (1 : ℝ)) (isStronglyPredictable_const 𝓕 _) fun t ht ω ↦ by
      have h : ¬ ((t : WithTop ι) ≤ ⊥) := fun h ↦ (not_le.2 ht) (by simpa using h)
      rw [ite_eq_right h]
  filter_upwards [h_bot.2, hZ.ae_stochIntegral_const (B := ContinuousLinearMap.lsmul ℝ ℝ) (1 : ℝ)]
    with ω h₁ h₂ t
  rw [h₁ t, h₂ t, ContinuousLinearMap.lsmul_apply, one_smul]

end Emery

/-! ### Definition of the integral -/

section Definition

/-- A predictable process `V` is **integrable with respect to `X`** for the bilinear map `B`,
`V ∈ L(X)`, if versions of the integrals `∫ B (V 1_{‖V‖ ≤ n}, dX)` of its truncations, which are
bounded, converge in the Émery topology to a semimartingale. -/
def IsSemimartIntegrable (B : E →L[ℝ] F →L[ℝ] G) (V : ι → Ω → E) (X : ι → Ω → F)
    (𝓕 : Filtration ι mΩ) (P : Measure Ω) : Prop :=
  IsStronglyPredictable 𝓕 V ∧ ∃ Z : ι → Ω → G, IsSemimartingale Z 𝓕 P ∧
    ∃ Y : ℕ → ι → Ω → G, (∀ n, IsSemimartingale (Y n) 𝓕 P) ∧
      (∀ n : ℕ, ∀ᵐ ω ∂P, ∀ t, Y n t ω
        = stochIntegral B (fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) X 𝓕 P t ω) ∧
      TendstoEmery 𝓕 P Y Z

open Classical in
/-- The **stochastic integral** `∫ B (V, dX)` of a process `V` integrable with respect to the
semimartingale `X` (`IsSemimartIntegrable`): the limit in the Émery topology of the integrals of
the truncations `V 1_{‖V‖ ≤ n}`, normalized to vanish at `⊥`. It is `0` if `V` is not
integrable. -/
noncomputable def semimartIntegral (B : E →L[ℝ] F →L[ℝ] G) (V : ι → Ω → E) (X : ι → Ω → F)
    (𝓕 : Filtration ι mΩ) (P : Measure Ω) : ι → Ω → G :=
  if h : IsSemimartIntegrable B V X 𝓕 P then fun t ω ↦ h.2.choose t ω - h.2.choose ⊥ ω else 0

/-- The stochastic integral `∫ B (V, dX)` of a process `V` integrable with respect to the
semimartingale `X`, for the filtration `𝓕` and the measure `P`: notation for
`semimartIntegral B V X 𝓕 P`. -/
scoped notation:25 V " ●[" B "; " 𝓕 ", " P "] " X => semimartIntegral B V X 𝓕 P

/-- The stochastic integral `∫ V dX` of a real process `V` against a semimartingale `X`, for the
filtration `𝓕` and the measure `P`: notation for `semimartIntegral B V X 𝓕 P` with `B` the scalar
multiplication `ContinuousLinearMap.lsmul ℝ ℝ`. -/
scoped notation:25 V " ●[" 𝓕 ", " P "] " X =>
  semimartIntegral (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P

omit [CompleteSpace F] [CompleteSpace G] [IsFiniteMeasure P] [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] in
lemma IsSemimartIntegrable.isStronglyPredictable (hV : IsSemimartIntegrable B V X 𝓕 P) :
    IsStronglyPredictable 𝓕 V := hV.1

omit [CompleteSpace F] [CompleteSpace G] [IsFiniteMeasure P] [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] in
/-- The integral vanishes at `⊥`. -/
@[simp]
lemma semimartIntegral_bot : (V ●[B; 𝓕, P] X) ⊥ = 0 := by
  unfold semimartIntegral
  split_ifs
  · ext ω
    simp
  · rfl

omit [CompleteSpace F] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- **The integral is a semimartingale.** -/
lemma isSemimartingale_semimartIntegral : IsSemimartingale (V ●[B; 𝓕, P] X) 𝓕 P := by
  unfold semimartIntegral
  split_ifs with h
  · obtain ⟨hZ, -⟩ := h.2.choose_spec
    exact hZ.sub ((hasFiniteVariation_const_fun (h.2.choose ⊥)).isSemimartingale
      fun _ ↦ (hZ.stronglyAdapted ⊥).mono (𝓕.mono bot_le))
  · exact (hasFiniteVariation_const_fun (fun _ ↦ (0 : G))).isSemimartingale
      fun _ ↦ stronglyMeasurable_const

/-- The integrals of the truncations of a predictable process have versions which are
semimartingales. -/
lemma IsSemimartingale.exists_isSemimartingale_stochIntegral_ite (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) :
    ∃ Y : ℕ → ι → Ω → G, (∀ n, IsSemimartingale (Y n) 𝓕 P) ∧
      ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ t, Y n t ω
        = stochIntegral B (fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) X 𝓕 P t ω := by
  choose Y hY hY_eq using fun n : ℕ ↦ hX.exists_isSemimartingale_stochIntegral (B := B)
    (hV.ite_norm_le n) (C := n) fun _ _ ↦ norm_ite_norm_le_le n.cast_nonneg
  exact ⟨Y, hY, hY_eq⟩

omit [CompleteSpace F] [CompleteSpace G] [IsFiniteMeasure P] [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] in
/-- A predictable process whose truncations have integrals converging in the Émery topology to a
semimartingale is integrable. -/
lemma IsSemimartIntegrable.of_tendstoEmery (hV : IsStronglyPredictable 𝓕 V)
    {Y : ℕ → ι → Ω → G} (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY_eq : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ t, Y n t ω
      = stochIntegral B (fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) X 𝓕 P t ω)
    {Z : ι → Ω → G} (hZ : IsSemimartingale Z 𝓕 P) (h : TendstoEmery 𝓕 P Y Z) :
    IsSemimartIntegrable B V X 𝓕 P :=
  ⟨hV, Z, hZ, Y, hY, hY_eq, h⟩

omit [CompleteSpace G] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- If versions of integrals vanishing at `⊥` converge in the Émery topology, the limit vanishes at
`⊥` almost surely. -/
lemma TendstoEmery.ae_bot_eq_zero {Y : ℕ → ι → Ω → G} {Z : ι → Ω → G}
    (h : TendstoEmery 𝓕 P Y Z) (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY_bot : ∀ n, ∀ᵐ ω ∂P, Y n ⊥ ω = 0) :
    ∀ᵐ ω ∂P, Z ⊥ ω = 0 := by
  have h0 : TendstoInMeasure P (fun n ↦ Y n ⊥) atTop (fun _ ↦ (0 : G)) := by
    refine tendstoInMeasure_of_tendsto_ae
      (fun n ↦ ((hY n).stronglyMeasurable ⊥).aestronglyMeasurable) ?_
    filter_upwards [ae_all_iff.2 hY_bot] with ω hω
    simp only [hω]
    exact tendsto_const_nhds
  exact tendstoInMeasure_ae_unique h.1 h0

omit [CompleteSpace F] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- **The integrals of the truncations converge to the integral** in the Émery topology, for any
versions of the integrals which are semimartingales. -/
theorem IsSemimartIntegrable.tendstoEmery (hV : IsSemimartIntegrable B V X 𝓕 P)
    {Y : ℕ → ι → Ω → G} (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY_eq : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ t, Y n t ω
      = stochIntegral B (fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) X 𝓕 P t ω) :
    TendstoEmery 𝓕 P Y (V ●[B; 𝓕, P] X) := by
  obtain ⟨hZ, Y₀, hY₀, hY₀_eq, h⟩ := hV.2.choose_spec
  have h_eq : (V ●[B; 𝓕, P] X) = fun t ω ↦ hV.2.choose t ω - hV.2.choose ⊥ ω := by
    unfold semimartIntegral
    rw [dite_eq_left hV]
  have hZ_bot := h.ae_bot_eq_zero hY₀ fun n ↦ by
    filter_upwards [hY₀_eq n] with ω hω
    rw [hω ⊥, stochIntegral_bot, Pi.zero_apply]
  refine h.congr_ae hY isSemimartingale_semimartIntegral (fun n ↦ ?_) ?_
  · filter_upwards [hY₀_eq n, hY_eq n] with ω h₁ h₂ t
    rw [h₁ t, h₂ t]
  · filter_upwards [hZ_bot] with ω hω t
    simp only [h_eq, hω, sub_zero]

omit [CompleteSpace F] in
/-- **Uniqueness of the limit**: a semimartingale which is the limit in the Émery topology of
versions of the integrals of the truncations is indistinguishable from the integral. -/
theorem IsSemimartIntegrable.ae_eq_of_tendstoEmery (hV : IsSemimartIntegrable B V X 𝓕 P)
    {Y : ℕ → ι → Ω → G} (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY_eq : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ t, Y n t ω
      = stochIntegral B (fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) X 𝓕 P t ω)
    {Z : ι → Ω → G} (hZ : IsSemimartingale Z 𝓕 P) (h : TendstoEmery 𝓕 P Y Z) :
    ∀ᵐ ω ∂P, ∀ t, Z t ω = (V ●[B; 𝓕, P] X) t ω :=
  (h.tendstoUcp hY hZ).ae_eq ((hV.tendstoEmery hY hY_eq).tendstoUcp hY
    isSemimartingale_semimartIntegral)

end Definition

/-! ### Comparison with the decomposition integral and with `stochIntegral` -/

section Comparison

/-- **The processes integrable for a decomposition are integrable**, and the two integrals agree:
the integrals of the truncations converge to the decomposition integral in the Émery topology
(`IsSemimartingale.tendstoEmery_decompositionIntegral`). -/
theorem IsSemimartingale.isSemimartIntegrable_of_isDecompositionIntegrable
    (hX : IsSemimartingale X 𝓕 P) (hV : IsDecompositionIntegrable V X 𝓕 P) :
    IsSemimartIntegrable B V X 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, (V ●[B; 𝓕, P] X) t ω = (V ●ᵈ[B; 𝓕, P] X) t ω := by
  have hV_pred := hV.isStronglyPredictable
  obtain ⟨Y, hY, hY_eq⟩ := hX.exists_isSemimartingale_stochIntegral_ite (B := B) hV_pred
  obtain ⟨Z, hZ, hZ_eq⟩ := hX.exists_isSemimartingale_decompositionIntegral (B := B) hV
  have h := hX.tendstoEmery_decompositionIntegral (B := B) hV
    (V' := fun n t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) (fun n ↦ hV_pred.ite_norm_le n)
    (fun _ _ _ ↦ norm_ite_norm_le_self) (fun t ω ↦ ?_) hY (fun n ↦ ?_) hZ hZ_eq
  · have hint := IsSemimartIntegrable.of_tendstoEmery hV_pred hY hY_eq hZ h
    refine ⟨hint, ?_⟩
    filter_upwards [hint.ae_eq_of_tendstoEmery hY hY_eq hZ h, hZ_eq] with ω h₁ h₂ t
    rw [← h₁ t, h₂ t]
  · obtain ⟨N, hN⟩ := exists_nat_ge ‖V t ω‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [ite_eq_left (hN.trans (Nat.cast_le.2 hn))]
  · filter_upwards [hY_eq n, hX.decompositionIntegral_eq_stochIntegral_of_bddAbove (B := B)
      (hV_pred.ite_norm_le n) fun ω t ↦ ⟨n, fun _ ⟨s, _, hs⟩ ↦ hs ▸ norm_ite_norm_le_le
        n.cast_nonneg⟩] with ω h₁ h₂ t
    rw [h₁ t, h₂ t]

/-- Locally bounded predictable processes are integrable. -/
theorem IsSemimartingale.isSemimartIntegrable_of_bddAbove (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) (h_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) :
    IsSemimartIntegrable B V X 𝓕 P :=
  (hX.isSemimartIntegrable_of_isDecompositionIntegrable
    (hX.isDecompositionIntegrable_of_bddAbove hV h_bdd)).1

/-- The integral of a locally bounded predictable process is its integral with respect to control
processes. -/
theorem IsSemimartingale.semimartIntegral_eq_stochIntegral_of_bddAbove
    (hX : IsSemimartingale X 𝓕 P) (hV : IsStronglyPredictable 𝓕 V)
    (h_bdd : ∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) :
    ∀ᵐ ω ∂P, ∀ t, (V ●[B; 𝓕, P] X) t ω = stochIntegral B V X 𝓕 P t ω := by
  filter_upwards [(hX.isSemimartIntegrable_of_isDecompositionIntegrable (B := B)
      (hX.isDecompositionIntegrable_of_bddAbove hV h_bdd)).2,
    hX.decompositionIntegral_eq_stochIntegral_of_bddAbove (B := B) hV h_bdd] with ω h₁ h₂ t
  rw [h₁ t, h₂ t]

/-- **Agreement with the integral with respect to control processes**: on the processes which are
integrable with respect to `X` and with respect to a control process of `X`, the two integrals
are indistinguishable. Both are limits in ucp of the integrals of the truncations. -/
theorem IsSemimartingale.semimartIntegral_eq_stochIntegral (hX : IsSemimartingale X 𝓕 P)
    (hV : IsSemimartIntegrable B V X 𝓕 P) (hV' : IsStochIntegrable B V X 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, (V ●[B; 𝓕, P] X) t ω = stochIntegral B V X 𝓕 P t ω := by
  obtain ⟨A, hA, hVA⟩ := hV'
  have hV_pred := hV.isStronglyPredictable
  obtain ⟨Y, hY, hY_eq⟩ := hX.exists_isSemimartingale_stochIntegral_ite (B := B) hV_pred
  have h₁ := (hV.tendstoEmery hY hY_eq).tendstoUcp hY isSemimartingale_semimartIntegral
  have h₂ := ProbabilityTheory.tendstoUcp_stochIntegral hX.isRightContinuous hX.stronglyMeasurable
    hA
    (V' := fun n t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) (fun n ↦ hV_pred.ite_norm_le n)
    (IsControlIntegrable.norm hVA) (fun _ _ _ ↦ norm_ite_norm_le_self) fun t ω ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge ‖V t ω‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [ite_eq_left (hN.trans (Nat.cast_le.2 hn))]
  exact h₁.ae_eq (h₂.congr fun n ↦ by
    filter_upwards [hY_eq n] with ω hω t
    exact (hω t).symm)

/-- The integral of a simple process is its elementary integral. -/
theorem IsSemimartingale.semimartIntegral_simpleProcess (hX : IsSemimartingale X 𝓕 P)
    (W : SimpleProcess E 𝓕) :
    ∀ᵐ ω ∂P, ∀ t, (⇑W ●[B; 𝓕, P] X) t ω = (W ●[B] X) t ω := by
  obtain ⟨C, hC⟩ := W.coe_bounded
  filter_upwards [hX.semimartIntegral_eq_stochIntegral_of_bddAbove (B := B) W.isStronglyPredictable
      (fun ω t ↦ ⟨C, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hC s ω⟩), hX.stochIntegral_simpleProcess (B := B) W]
    with ω h₁ h₂ t
  rw [h₁ t, h₂ t]

end Comparison

/-! ### Dominated approximations by bounded scalar multiples -/

section Approximation

/-- **Integrability from a dominated approximation**: for predictable real processes `K n` with
`|K n| ≤ 1`, `K n → 1` and `K n V` bounded, if versions of the integrals `∫ B (K n V, dX)` converge
in the Émery topology to a semimartingale `Z`, then `V` is integrable with respect to `X` and
`∫ B (V, dX) = Z`.

For the truncation `V 1_{‖V‖ ≤ m}`, `∫ B (1_{‖V‖ ≤ m} K n V, dX) = ∫ 1_{‖V‖ ≤ m} d(∫ B (K n V, dX))`
converges in ucp both to `∫ B (V 1_{‖V‖ ≤ m}, dX)` and to `∫ 1_{‖V‖ ≤ m} dZ`, and the latter
converge to `Z - Z_⊥` in the Émery topology. -/
theorem IsSemimartingale.isSemimartIntegrable_of_tendstoEmery_smul (hX : IsSemimartingale X 𝓕 P)
    (hV : IsStronglyPredictable 𝓕 V) {K : ℕ → ι → Ω → ℝ} (hK : ∀ n, IsStronglyPredictable 𝓕 (K n))
    (hK_le : ∀ n t ω, |K n t ω| ≤ 1)
    (hK_lim : ∀ t ω, Tendsto (fun n ↦ K n t ω) atTop (𝓝 1))
    {C : ℕ → ℝ} (hKV : ∀ n t ω, ‖K n t ω • V t ω‖ ≤ C n)
    {Y : ℕ → ι → Ω → G} (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t, Y n t ω = stochIntegral B (fun t ω ↦ K n t ω • V t ω) X 𝓕 P t ω)
    {Z : ι → Ω → G} (hZ : IsSemimartingale Z 𝓕 P) (h : TendstoEmery 𝓕 P Y Z) :
    IsSemimartIntegrable B V X 𝓕 P ∧ ∀ᵐ ω ∂P, ∀ t, (V ●[B; 𝓕, P] X) t ω = Z t ω := by
  -- the indicators `1_{‖V‖ ≤ m}`
  set I : ℕ → ι → Ω → ℝ := fun m t ω ↦ if ‖V t ω‖ ≤ m then 1 else 0 with hI_def
  have hI (m : ℕ) : IsStronglyPredictable 𝓕 (I m) :=
    StronglyMeasurable.ite (measurableSet_le (StronglyMeasurable.norm hV).measurable
      measurable_const) stronglyMeasurable_const stronglyMeasurable_const
  have hI_le (m : ℕ) (t : ι) (ω : Ω) : |I m t ω| ≤ 1 := by
    simp only [hI_def]
    split_ifs <;> simp
  have hIV (m : ℕ) : (fun t ω ↦ I m t ω • V t ω)
      = fun t ω ↦ if ‖V t ω‖ ≤ m then V t ω else 0 := by
    ext t ω
    simp only [hI_def]
    split_ifs <;> simp
  have hI_lim (t : ι) (ω : Ω) : Tendsto (fun m ↦ I m t ω) atTop (𝓝 1) := by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖V t ω‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    simp only [hI_def]
    rw [ite_eq_left (hN.trans (Nat.cast_le.2 hm))]
  -- `∫ B (V 1_{‖V‖ ≤ m}, dX) = ∫ 1_{‖V‖ ≤ m} dZ`
  have h_step (m : ℕ) : ∀ᵐ ω ∂P, ∀ t,
      stochIntegral B (fun t ω ↦ if ‖V t ω‖ ≤ m then V t ω else 0) X 𝓕 P t ω
        = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (I m) Z 𝓕 P t ω := by
    have h_assoc (n : ℕ) : ∀ᵐ ω ∂P, ∀ t,
        stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (I m) (Y n) 𝓕 P t ω
          = stochIntegral B (fun t ω ↦ I m t ω • (K n t ω • V t ω)) X 𝓕 P t ω :=
      hX.ae_stochIntegral_lsmul_stochIntegral ((hK n).smul hV) (hKV n) (hY n) (hY_eq n) (hI m)
        (hI_le m)
    have h₁ : TendstoUcp P (fun n ↦ stochIntegral B (fun t ω ↦ I m t ω • (K n t ω • V t ω)) X 𝓕 P)
        (stochIntegral B (fun t ω ↦ if ‖V t ω‖ ≤ m then V t ω else 0) X 𝓕 P) := by
      refine hX.tendstoUcp_stochIntegral (fun n ↦ (hI m).smul ((hK n).smul hV))
        (Φ := fun _ _ ↦ (m : ℝ)) (isStronglyPredictable_const 𝓕 _)
        (fun ω t ↦ ⟨m, by rintro _ ⟨s, _, rfl⟩; simp⟩) (fun n t ω ↦ ?_) fun t ω ↦ ?_
      · simp only [hI_def]
        split_ifs with h'
        · rw [one_smul, norm_smul, Real.norm_eq_abs]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hK_le n t ω)).trans h'
        · simp
      · have h := ((hK_lim t ω).smul_const (V t ω)).const_smul (I m t ω)
        rw [one_smul] at h
        convert h using 2
        simp only [hI_def]
        split_ifs <;> simp
    have h₂ := h.tendstoUcp_stochIntegral hY hZ (hI m) (hI_le m)
    exact h₁.ae_eq (h₂.congr fun n ↦ h_assoc n)
  -- versions of `∫ 1_{‖V‖ ≤ m} dZ` converge to `Z - Z_⊥`
  choose W hW hW_eq using fun m : ℕ ↦ hZ.exists_isSemimartingale_stochIntegral
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (hI m) (C := 1)
    fun t ω ↦ (Real.norm_eq_abs _).trans_le (hI_le m t ω)
  have hZ' : IsSemimartingale (fun t ω ↦ Z t ω - Z ⊥ ω) 𝓕 P :=
    hZ.sub ((hasFiniteVariation_const_fun (Z ⊥)).isSemimartingale
      fun _ ↦ (hZ.stronglyAdapted ⊥).mono (𝓕.mono bot_le))
  have hW_lim := hZ.tendstoEmery_stochIntegral_lsmul hI (isStronglyPredictable_const 𝓕 _)
    (fun m t ω ↦ hI_le m t ω) hI_lim hW hW_eq hZ' (by
      filter_upwards [hZ.ae_stochIntegral_lsmul_one] with ω hω t
      exact (hω t).symm)
  have hW_eq' (m : ℕ) : ∀ᵐ ω ∂P, ∀ t, W m t ω
      = stochIntegral B (fun t ω ↦ if ‖V t ω‖ ≤ m then V t ω else 0) X 𝓕 P t ω := by
    filter_upwards [hW_eq m, h_step m] with ω h₁ h₂ t
    rw [h₁ t, h₂ t]
  have hint := IsSemimartIntegrable.of_tendstoEmery hV hW hW_eq' hZ' hW_lim
  refine ⟨hint, ?_⟩
  -- `Z_⊥ = 0` almost surely
  have hZ_bot := h.ae_bot_eq_zero hY fun n ↦ by
    filter_upwards [hY_eq n] with ω hω
    rw [hω ⊥, stochIntegral_bot, Pi.zero_apply]
  filter_upwards [hint.ae_eq_of_tendstoEmery hW hW_eq' hZ' hW_lim, hZ_bot] with ω h₁ h₂ t
  rw [← h₁ t, h₂, sub_zero]

/-- **Convergence of dominated approximations**: for `V ∈ L(X)` and predictable real processes
`K n` with `|K n| ≤ 1`, `K n → 1` and `K n V` bounded, versions of the integrals
`∫ B (K n V, dX)` converge to `∫ B (V, dX)` in the Émery topology. They are the integrals
`∫ K n d(∫ B (V, dX))`. -/
theorem IsSemimartIntegrable.tendstoEmery_smul (hX : IsSemimartingale X 𝓕 P)
    (hV : IsSemimartIntegrable B V X 𝓕 P) {K : ℕ → ι → Ω → ℝ}
    (hK : ∀ n, IsStronglyPredictable 𝓕 (K n)) (hK_le : ∀ n t ω, |K n t ω| ≤ 1)
    (hK_lim : ∀ t ω, Tendsto (fun n ↦ K n t ω) atTop (𝓝 1))
    {C : ℕ → ℝ} (hKV : ∀ n t ω, ‖K n t ω • V t ω‖ ≤ C n)
    {Y : ℕ → ι → Ω → G} (hY : ∀ n, IsSemimartingale (Y n) 𝓕 P)
    (hY_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t, Y n t ω = stochIntegral B (fun t ω ↦ K n t ω • V t ω) X 𝓕 P t ω) :
    TendstoEmery 𝓕 P Y (V ●[B; 𝓕, P] X) := by
  have hV_pred := hV.isStronglyPredictable
  have hJ := isSemimartingale_semimartIntegral (B := B) (V := V) (X := X) (𝓕 := 𝓕) (P := P)
  obtain ⟨Y', hY', hY'_eq⟩ := hX.exists_isSemimartingale_stochIntegral_ite (B := B) hV_pred
  have hY'_lim := hV.tendstoEmery hY' hY'_eq
  -- `∫ B (K n V, dX) = ∫ K n d(∫ B (V, dX))`
  have h_step (n : ℕ) : ∀ᵐ ω ∂P, ∀ t,
      stochIntegral B (fun t ω ↦ K n t ω • V t ω) X 𝓕 P t ω
        = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (K n) (V ●[B; 𝓕, P] X) 𝓕 P t ω := by
    have h_assoc (m : ℕ) : ∀ᵐ ω ∂P, ∀ t,
        stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (K n) (Y' m) 𝓕 P t ω
          = stochIntegral B (fun t ω ↦ K n t ω • (if ‖V t ω‖ ≤ m then V t ω else 0)) X 𝓕 P t ω :=
      hX.ae_stochIntegral_lsmul_stochIntegral (hV_pred.ite_norm_le m) (C := m)
        (fun _ _ ↦ norm_ite_norm_le_le (Nat.cast_nonneg _)) (hY' m) (hY'_eq m) (hK n) (hK_le n)
    have h₁ : TendstoUcp P (fun m ↦ stochIntegral B
        (fun t ω ↦ K n t ω • (if ‖V t ω‖ ≤ m then V t ω else 0)) X 𝓕 P)
        (stochIntegral B (fun t ω ↦ K n t ω • V t ω) X 𝓕 P) := by
      refine hX.tendstoUcp_stochIntegral (fun m ↦ (hK n).smul (hV_pred.ite_norm_le m))
        (Φ := fun _ _ ↦ C n) (isStronglyPredictable_const 𝓕 _)
        (fun ω t ↦ ⟨‖C n‖, by rintro _ ⟨s, _, rfl⟩; exact le_rfl⟩) (fun m t ω ↦ ?_) fun t ω ↦ ?_
      · split_ifs
        · exact hKV n t ω
        · simpa using (norm_nonneg _).trans (hKV n t ω)
      · obtain ⟨N, hN⟩ := exists_nat_ge ‖V t ω‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with m hm
        rw [ite_eq_left (hN.trans (Nat.cast_le.2 hm))]
    have h₂ := hY'_lim.tendstoUcp_stochIntegral hY' hJ (hK n) (hK_le n)
    exact h₁.ae_eq (h₂.congr fun m ↦ h_assoc m)
  -- the integrals `∫ K n d(∫ B (V, dX))` converge to `∫ B (V, dX)`
  refine hJ.tendstoEmery_stochIntegral_lsmul hK (isStronglyPredictable_const 𝓕 _) hK_le hK_lim hY
    (fun n ↦ ?_) hJ ?_
  · filter_upwards [hY_eq n, h_step n] with ω h₁ h₂ t
    rw [h₁ t, h₂ t]
  · filter_upwards [hJ.ae_stochIntegral_lsmul_one] with ω hω t
    rw [hω t, semimartIntegral_bot, Pi.zero_apply, sub_zero]

end Approximation

/-! ### Algebraic properties -/

section Algebra

/-- **Associativity with a real process bounded by `1`**: for `V ∈ L(X)` and a predictable real
process `K` with `|K| ≤ 1`, `K V ∈ L(X)` and `∫ B (K V, dX) = ∫ K d(∫ B (V, dX))`. See
`IsSemimartIntegrable.smul_left` for any bounded `K`. -/
theorem IsSemimartIntegrable.smul_left_of_abs_le_one (hX : IsSemimartingale X 𝓕 P)
    (hV : IsSemimartIntegrable B V X 𝓕 P) {K : ι → Ω → ℝ} (hK : IsStronglyPredictable 𝓕 K)
    (hK_le : ∀ t ω, |K t ω| ≤ 1) :
    IsSemimartIntegrable B (fun t ω ↦ K t ω • V t ω) X 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, ((fun t ω ↦ K t ω • V t ω) ●[B; 𝓕, P] X) t ω
        = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (V ●[B; 𝓕, P] X) 𝓕 P t ω := by
  have hV_pred := hV.isStronglyPredictable
  have hJ := isSemimartingale_semimartIntegral (B := B) (V := V) (X := X) (𝓕 := 𝓕) (P := P)
  have hK_norm (t : ι) (ω : Ω) : ‖K t ω‖ ≤ 1 := (Real.norm_eq_abs _).trans_le (hK_le t ω)
  obtain ⟨Y', hY', hY'_eq⟩ := hX.exists_isSemimartingale_stochIntegral_ite (B := B) hV_pred
  -- versions of `∫ K d(∫ B (V 1_{‖V‖ ≤ n}, dX))` and of `∫ K d(∫ B (V, dX))`
  choose W hW hW_eq using fun n : ℕ ↦ (hY' n).exists_isSemimartingale_stochIntegral
    (B := ContinuousLinearMap.lsmul ℝ ℝ) hK hK_norm
  obtain ⟨W', hW', hW'_eq⟩ := hJ.exists_isSemimartingale_stochIntegral
    (B := ContinuousLinearMap.lsmul ℝ ℝ) hK hK_norm
  have h_lim := (hV.tendstoEmery hY' hY'_eq).stochIntegral_lsmul hY' hJ hK hK_le hW hW_eq hW'_eq
  -- the approximation of `K V` by `1_{‖V‖ ≤ n} K V`
  set I : ℕ → ι → Ω → ℝ := fun n t ω ↦ if ‖V t ω‖ ≤ n then 1 else 0 with hI_def
  have hI (n : ℕ) : IsStronglyPredictable 𝓕 (I n) :=
    StronglyMeasurable.ite (measurableSet_le (StronglyMeasurable.norm hV_pred).measurable
      measurable_const) stronglyMeasurable_const stronglyMeasurable_const
  have h := hX.isSemimartIntegrable_of_tendstoEmery_smul (B := B) (hK.smul hV_pred) (K := I) hI
    (fun n t ω ↦ by simp only [hI_def]; split_ifs <;> simp)
    (fun t ω ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge ‖V t ω‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      simp only [hI_def]
      rw [ite_eq_left (hN.trans (Nat.cast_le.2 hn))])
    (C := fun n ↦ (n : ℝ)) (fun n t ω ↦ by
      simp only [hI_def]
      split_ifs with h'
      · rw [one_smul, norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hK_le t ω)).trans h'
      · simp) hW (fun n ↦ ?_) hW' h_lim
  · refine ⟨h.1, ?_⟩
    filter_upwards [h.2, hW'_eq] with ω h₁ h₂ t
    rw [h₁ t, h₂ t]
  · filter_upwards [hW_eq n, hX.ae_stochIntegral_lsmul_stochIntegral (hV_pred.ite_norm_le n)
      (C := n) (fun _ _ ↦ norm_ite_norm_le_le (Nat.cast_nonneg _)) (hY' n) (hY'_eq n) hK hK_le]
      with ω h₁ h₂ t
    rw [h₁ t, h₂ t]
    congr 1
    ext s ω'
    simp only [hI_def]
    split_ifs <;> simp

/-- **`L(X)` is closed under addition and the integral is additive.** -/
theorem IsSemimartIntegrable.add (hX : IsSemimartingale X 𝓕 P)
    (hV₁ : IsSemimartIntegrable B V₁ X 𝓕 P) (hV₂ : IsSemimartIntegrable B V₂ X 𝓕 P) :
    IsSemimartIntegrable B (V₁ + V₂) X 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, ((V₁ + V₂) ●[B; 𝓕, P] X) t ω = (V₁ ●[B; 𝓕, P] X) t ω
        + (V₂ ●[B; 𝓕, P] X) t ω := by
  have hV₁_pred := hV₁.isStronglyPredictable
  have hV₂_pred := hV₂.isStronglyPredictable
  -- the indicators of `{‖V₁‖ ≤ n, ‖V₂‖ ≤ n}`
  set I : ℕ → ι → Ω → ℝ := fun n t ω ↦ if ‖V₁ t ω‖ ≤ n ∧ ‖V₂ t ω‖ ≤ n then 1 else 0 with hI_def
  have hI (n : ℕ) : IsStronglyPredictable 𝓕 (I n) :=
    StronglyMeasurable.ite ((measurableSet_le (StronglyMeasurable.norm hV₁_pred).measurable
      measurable_const).inter (measurableSet_le (StronglyMeasurable.norm hV₂_pred).measurable
      measurable_const)) stronglyMeasurable_const stronglyMeasurable_const
  have hI_le (n : ℕ) (t : ι) (ω : Ω) : |I n t ω| ≤ 1 := by
    simp only [hI_def]
    split_ifs <;> simp
  have hI_lim (t : ι) (ω : Ω) : Tendsto (fun n ↦ I n t ω) atTop (𝓝 1) := by
    obtain ⟨N, hN⟩ := exists_nat_ge (max ‖V₁ t ω‖ ‖V₂ t ω‖)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have h' := hN.trans (Nat.cast_le.2 hn)
    simp only [hI_def]
    rw [ite_eq_left ⟨(le_max_left _ _).trans h', (le_max_right _ _).trans h'⟩]
  have hI₁ (n : ℕ) (t : ι) (ω : Ω) : ‖I n t ω • V₁ t ω‖ ≤ n := by
    simp only [hI_def]
    split_ifs with h'
    · simpa using h'.1
    · simp
  have hI₂ (n : ℕ) (t : ι) (ω : Ω) : ‖I n t ω • V₂ t ω‖ ≤ n := by
    simp only [hI_def]
    split_ifs with h'
    · simpa using h'.2
    · simp
  -- versions of the integrals of `1_{…} V₁` and `1_{…} V₂`, and their convergence
  choose Y₁ hY₁ hY₁_eq using fun n : ℕ ↦ hX.exists_isSemimartingale_stochIntegral (B := B)
    ((hI n).smul hV₁_pred) (hI₁ n)
  choose Y₂ hY₂ hY₂_eq using fun n : ℕ ↦ hX.exists_isSemimartingale_stochIntegral (B := B)
    ((hI n).smul hV₂_pred) (hI₂ n)
  have h₁ := hV₁.tendstoEmery_smul hX hI hI_le hI_lim hI₁ hY₁ hY₁_eq
  have h₂ := hV₂.tendstoEmery_smul hX hI hI_le hI_lim hI₂ hY₂ hY₂_eq
  have h_sum := h₁.add h₂ hY₁ hY₂ isSemimartingale_semimartIntegral
    isSemimartingale_semimartIntegral
  have h := hX.isSemimartIntegrable_of_tendstoEmery_smul (B := B) (V := V₁ + V₂)
    (hV₁_pred.add hV₂_pred) hI hI_le hI_lim (C := fun n ↦ 2 * n)
    (fun n t ω ↦ by
      rw [Pi.add_apply, Pi.add_apply, smul_add, two_mul]
      exact (norm_add_le _ _).trans (add_le_add (hI₁ n t ω) (hI₂ n t ω)))
    (fun n ↦ (hY₁ n).add (hY₂ n)) (fun n ↦ ?_)
    (isSemimartingale_semimartIntegral.add isSemimartingale_semimartIntegral) h_sum
  · exact ⟨h.1, h.2⟩
  · have h_add := hX.stochIntegral_add (B := B) ((hI n).smul hV₁_pred)
      (fun ω t ↦ ⟨n, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hI₁ n s ω⟩) ((hI n).smul hV₂_pred)
      (fun ω t ↦ ⟨n, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hI₂ n s ω⟩)
    filter_upwards [hY₁_eq n, hY₂_eq n, h_add] with ω e₁ e₂ e₃ t
    simp only [Pi.add_apply]
    rw [e₁ t, e₂ t, ← e₃ t]
    congr 1
    ext s ω'
    simp [smul_add]

/-- **`L(X)` is closed under scalar multiplication and the integral is homogeneous.** -/
theorem IsSemimartIntegrable.const_smul (hX : IsSemimartingale X 𝓕 P)
    (hV : IsSemimartIntegrable B V X 𝓕 P) (c : ℝ) :
    IsSemimartIntegrable B (c • V) X 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, ((c • V) ●[B; 𝓕, P] X) t ω = c • (V ●[B; 𝓕, P] X) t ω := by
  have hV_pred := hV.isStronglyPredictable
  obtain ⟨Y', hY', hY'_eq⟩ := hX.exists_isSemimartingale_stochIntegral_ite (B := B) hV_pred
  have hY'_lim := hV.tendstoEmery hY' hY'_eq
  set I : ℕ → ι → Ω → ℝ := fun n t ω ↦ if ‖V t ω‖ ≤ n then 1 else 0 with hI_def
  have hI (n : ℕ) : IsStronglyPredictable 𝓕 (I n) :=
    StronglyMeasurable.ite (measurableSet_le (StronglyMeasurable.norm hV_pred).measurable
      measurable_const) stronglyMeasurable_const stronglyMeasurable_const
  -- the versions `c • Y' n` converge to `c • ∫ B (V, dX)`
  have h_lim : TendstoEmery 𝓕 P (fun n ↦ c • Y' n) (c • (V ●[B; 𝓕, P] X)) := by
    have hJ := isSemimartingale_semimartIntegral (B := B) (V := V) (X := X) (𝓕 := 𝓕) (P := P)
    refine ⟨?_, fun T ε hε ↦ ?_⟩
    · refine tendstoInMeasure_of_tendsto_ae
        (fun n ↦ (((hY' n).const_smul c).stronglyMeasurable ⊥).aestronglyMeasurable) ?_
      filter_upwards [ae_all_iff.2 hY'_eq] with ω hω
      simp only [Pi.smul_apply, hω _ ⊥, stochIntegral_bot, semimartIntegral_bot, Pi.zero_apply,
        smul_zero]
      exact tendsto_const_nhds
    · have hc : ‖c‖ₑ + 1 ≠ ∞ := by finiteness
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hY'_lim.2 T (ε / (‖c‖ₑ + 1)) (ENNReal.div_pos hε.ne' hc)) (fun _ ↦ zero_le)
        fun n ↦ iSup₂_mono fun K hK ↦ iSup_mono fun hK_le ↦ ?_
      have hK_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖K s ω‖) '' Iic t) :=
        ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ (Real.norm_eq_abs _).trans_le (hK_le s ω)⟩
      obtain ⟨A, hA⟩ := ((hY' n).sub hJ).exists_isControlProcess
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G)
      have h_smul := stochIntegral_smul_right ((hY' n).sub hJ).isRightContinuous
        ((hY' n).sub hJ).stronglyMeasurable hA (IsControlIntegrable.of_bddAbove hK hK_bdd) c
      have h_eq : (fun t ω ↦ (c • Y' n) t ω - (c • (V ●[B; 𝓕, P] X)) t ω)
          = c • (Y' n - (V ●[B; 𝓕, P] X)) := by
        ext t ω
        simp [smul_sub]
      rw [h_eq]
      refine measure_mono_ae ?_
      filter_upwards [h_smul.2] with ω hω (hmem : ε ≤ _)
      show ε / (‖c‖ₑ + 1) ≤ _
      refine ENNReal.div_le_of_le_mul' (hmem.trans ?_)
      rw [ENNReal.mul_iSup]
      refine iSup_mono fun t ↦ ?_
      rw [ENNReal.mul_iSup]
      refine iSup_mono fun _ ↦ ?_
      rw [hω t, eNorm_smul]
      exact mul_le_mul_left le_self_add _
  have hcY' (n : ℕ) : IsSemimartingale (c • Y' n) 𝓕 P := (hY' n).const_smul c
  have h := hX.isSemimartIntegrable_of_tendstoEmery_smul (B := B) (V := c • V)
    (hV_pred.const_smul c) hI (fun n t ω ↦ by simp only [hI_def]; split_ifs <;> simp)
    (fun t ω ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge ‖V t ω‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      simp only [hI_def]
      rw [ite_eq_left (hN.trans (Nat.cast_le.2 hn))])
    (C := fun n ↦ ‖c‖ * n) (fun n t ω ↦ by
      simp only [hI_def, Pi.smul_apply]
      split_ifs with h'
      · rw [one_smul, norm_smul]
        exact mul_le_mul_of_nonneg_left h' (norm_nonneg _)
      · simp only [zero_smul, norm_zero]
        positivity) hcY' (fun n ↦ ?_)
    (isSemimartingale_semimartIntegral.const_smul c) h_lim
  · exact ⟨h.1, by filter_upwards [h.2] with ω hω t using hω t⟩
  · filter_upwards [hY'_eq n, hX.stochIntegral_smul (B := B) (hV_pred.ite_norm_le n)
      (fun ω t ↦ ⟨n, fun _ ⟨s, _, hs⟩ ↦ hs ▸ norm_ite_norm_le_le n.cast_nonneg⟩) c]
      with ω h₁ h₂ t
    rw [Pi.smul_apply, Pi.smul_apply, h₁ t, ← h₂ t]
    congr 1
    ext s ω'
    simp only [hI_def, Pi.smul_apply]
    split_ifs <;> simp

/-- **Associativity with a bounded real process**: for `V ∈ L(X)` and a predictable real process
`K` with `|K| ≤ C`, `K V ∈ L(X)` and `∫ B (K V, dX) = ∫ K d(∫ B (V, dX))`. -/
theorem IsSemimartIntegrable.smul_left (hX : IsSemimartingale X 𝓕 P)
    (hV : IsSemimartIntegrable B V X 𝓕 P) {K : ι → Ω → ℝ} (hK : IsStronglyPredictable 𝓕 K)
    {C : ℝ} (hK_le : ∀ t ω, |K t ω| ≤ C) :
    IsSemimartIntegrable B (fun t ω ↦ K t ω • V t ω) X 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, ((fun t ω ↦ K t ω • V t ω) ●[B; 𝓕, P] X) t ω
        = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (V ●[B; 𝓕, P] X) 𝓕 P t ω := by
  have hJ := isSemimartingale_semimartIntegral (B := B) (V := V) (X := X) (𝓕 := 𝓕) (P := P)
  -- `K = c K'` with `|K'| ≤ 1`
  set c : ℝ := max C 1 with hc_def
  have hc : 0 < c := lt_of_lt_of_le one_pos (le_max_right _ _)
  set K' : ι → Ω → ℝ := fun t ω ↦ c⁻¹ * K t ω with hK'_def
  have hK' : IsStronglyPredictable 𝓕 K' := hK.const_mul c⁻¹
  have hK'_le (t : ι) (ω : Ω) : |K' t ω| ≤ 1 := by
    rw [hK'_def, abs_mul, abs_inv, abs_of_pos hc, inv_mul_le_iff₀ hc, mul_one]
    exact (hK_le t ω).trans (le_max_left _ _)
  have hcK' : c • K' = K := by
    ext t ω
    simp [hK'_def, ← mul_assoc, mul_inv_cancel₀ hc.ne']
  have hcK'V : (c • fun t ω ↦ K' t ω • V t ω) = fun t ω ↦ K t ω • V t ω := by
    ext t ω
    simp [hK'_def, smul_smul, ← mul_assoc, mul_inv_cancel₀ hc.ne']
  obtain ⟨h₁, h₁_eq⟩ := hV.smul_left_of_abs_le_one hX hK' hK'_le
  obtain ⟨h₂, h₂_eq⟩ := h₁.const_smul hX c
  rw [hcK'V] at h₂ h₂_eq
  refine ⟨h₂, ?_⟩
  have h_smul := hJ.stochIntegral_smul (B := ContinuousLinearMap.lsmul ℝ ℝ) hK'
    (fun ω t ↦ ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ (Real.norm_eq_abs _).trans_le (hK'_le s ω)⟩) c
  rw [hcK'] at h_smul
  filter_upwards [h₁_eq, h₂_eq, h_smul] with ω e₁ e₂ e₃ t
  rw [e₂ t, e₃ t, e₁ t]

/-- **The integrals of indistinguishable processes are indistinguishable.** -/
theorem IsSemimartIntegrable.congr (hX : IsSemimartingale X 𝓕 P)
    (hV₁ : IsSemimartIntegrable B V₁ X 𝓕 P) (hV₂ : IsStronglyPredictable 𝓕 V₂)
    (h_eq : ∀ᵐ ω ∂P, ∀ t, V₁ t ω = V₂ t ω) :
    IsSemimartIntegrable B V₂ X 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, (V₂ ●[B; 𝓕, P] X) t ω = (V₁ ●[B; 𝓕, P] X) t ω := by
  obtain ⟨Y, hY, hY_eq⟩ := hX.exists_isSemimartingale_stochIntegral_ite (B := B)
    hV₁.isStronglyPredictable
  obtain ⟨A, hA⟩ := hX.exists_isControlProcess B
  have hext := isElementaryIntegralExtension_stochIntegral hX.isRightContinuous
    hX.stronglyMeasurable hA
  have hY_eq₂ (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, Y n t ω
      = stochIntegral B (fun t ω ↦ if ‖V₂ t ω‖ ≤ n then V₂ t ω else 0) X 𝓕 P t ω := by
    have hbdd {U : ι → Ω → E} (ω : Ω) (t : ι) :
        BddAbove ((fun s ↦ ‖if ‖U s ω‖ ≤ n then U s ω else 0‖) '' Iic t) :=
      ⟨n, fun _ ⟨s, _, hs⟩ ↦ hs ▸ norm_ite_norm_le_le n.cast_nonneg⟩
    filter_upwards [hY_eq n, hext.congr
      (IsControlIntegrable.of_bddAbove (hV₁.isStronglyPredictable.ite_norm_le n) hbdd)
      (IsControlIntegrable.of_bddAbove (hV₂.ite_norm_le n) hbdd)
      (by filter_upwards [h_eq] with ω hω t; simp only [hω t])] with ω h₁ h₂ t
    rw [h₁ t, h₂ t]
  have h := hV₁.tendstoEmery hY hY_eq
  have hint := IsSemimartIntegrable.of_tendstoEmery hV₂ hY hY_eq₂
    isSemimartingale_semimartIntegral h
  exact ⟨hint, by
    filter_upwards [hint.ae_eq_of_tendstoEmery hY hY_eq₂ isSemimartingale_semimartIntegral h]
      with ω hω t using (hω t).symm⟩

end Algebra

/-! ### Uniqueness -/

/-- **Uniqueness of the integral**: an extension `I` of the elementary integral against `X`
(linear, respecting indistinguishability and satisfying the dominated convergence theorem) whose
domain contains `L(X)` agrees with the integral `∫ B (V, dX)` on `L(X)`, up to
indistinguishability. The integrals of the truncations of `V` are the integrals with respect to a
control process of `X`, for both, and converge in ucp to the integrals of `V`. -/
theorem IsElementaryIntegralExtension.ae_eq_semimartIntegral (hX : IsSemimartingale X 𝓕 P)
    {I : (ι → Ω → E) → ι → Ω → G} {S : Set (ι → Ω → E)}
    (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hS : ∀ V, IsSemimartIntegrable B V X 𝓕 P → V ∈ S) (hV : IsSemimartIntegrable B V X 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t, I V t ω = (V ●[B; 𝓕, P] X) t ω := by
  obtain ⟨C, hC, h_int⟩ := hX.exists_isControlProcess_isDecompositionIntegrable B
  have hV_pred := hV.isStronglyPredictable
  have hbdd (n : ℕ) (ω : Ω) (t : ι) :
      BddAbove ((fun s ↦ ‖if ‖V s ω‖ ≤ n then V s ω else 0‖) '' Iic t) :=
    ⟨n, fun _ ⟨s, _, hs⟩ ↦ hs ▸ norm_ite_norm_le_le n.cast_nonneg⟩
  have hVC (n : ℕ) : IsControlIntegrable 𝓕 C (fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) :=
    IsControlIntegrable.of_bddAbove (hV_pred.ite_norm_le n) (hbdd n)
  have hS' (W : ι → Ω → E) (hW : IsControlIntegrable 𝓕 C W) : W ∈ S :=
    hS W (hX.isSemimartIntegrable_of_isDecompositionIntegrable (h_int W hW)).1
  obtain ⟨Y, hY, hY_eq⟩ := hX.exists_isSemimartingale_stochIntegral_ite (B := B) hV_pred
  have h₁ := hI.tendstoUcp (fun n ↦ hS' _ (hVC n)) (hS V hV) (fun _ _ _ ↦ norm_ite_norm_le_self)
    fun t ω ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge ‖V t ω‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [ite_eq_left (hN.trans (Nat.cast_le.2 hn))]
  have h₂ := (hV.tendstoEmery hY hY_eq).tendstoUcp hY isSemimartingale_semimartIntegral
  refine h₁.ae_eq (h₂.congr fun n ↦ ?_)
  filter_upwards [hY_eq n, hI.ae_eq_stochIntegral hX.isRightContinuous hX.stronglyMeasurable hC
    hS' (hVC n)] with ω e₁ e₂ t
  rw [e₁ t, e₂ t]

end ProbabilityTheory

section Examples

/-! The integral applies to discrete and continuous time, and to operator-valued integrands
`E = F →L[ℝ] G` with `B` the evaluation. -/

open ProbabilityTheory
open scoped NNReal

variable {Ω F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℕ → Ω → F}
    (hX : IsSemimartingale X 𝓕 P) {V₁ V₂ : ℕ → Ω → F →L[ℝ] G}
    (hV₁ : IsSemimartIntegrable (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) V₁ X 𝓕 P)
    (hV₂ : IsSemimartIntegrable (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) V₂ X 𝓕 P) :
    IsSemimartIntegrable (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) (V₁ + V₂) X 𝓕 P :=
  (hV₁.add hX hV₂).1

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → F}
    (hX : IsSemimartingale X 𝓕 P) {V : ℝ≥0 → Ω → ℝ}
    (hV : IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P)
    {K : ℝ≥0 → Ω → ℝ} (hK : IsStronglyPredictable 𝓕 K) (hK_le : ∀ t ω, |K t ω| ≤ 1) :
    ∀ᵐ ω ∂P, ∀ t, ((fun t ω ↦ K t ω • V t ω) ●[𝓕, P] X) t ω
      = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (V ●[𝓕, P] X) 𝓕 P t ω :=
  (hV.smul_left hX hK hK_le).2

end Examples
