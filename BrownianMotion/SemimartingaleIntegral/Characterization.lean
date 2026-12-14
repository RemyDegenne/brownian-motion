/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Ito.RiemannSum
public import BrownianMotion.SemimartingaleIntegral.IntegralProperties

/-!
# Characterization of the stochastic integral, maximality of `L(X)` and Riemann sums

The integral `∫ B (V, dX)` of `BrownianMotion.SemimartingaleIntegral.Integral` is characterized by
three properties, which make sense for vector integrands and any continuous bilinear map `B`:

* on the bounded predictable processes it is the integral with respect to control processes
  (`stochIntegral`), itself the only extension of the elementary integral satisfying the dominated
  convergence theorem (`IsElementaryIntegralExtension.ae_eq_stochIntegral`);
* its values are semimartingales;
* it is associative for the bounded real multipliers: `∫ B (K V, dX) = ∫ K d(∫ B (V, dX))` for a
  predictable real process `K` with `|K| ≤ 1`, and its domain is stable under these multipliers.

`IsSemimartIntegralExtension B X 𝓕 P I S` states these properties of a map `I` on a set `S` of
processes. The integral on `L(X)` has them, every such map agrees with the integral, and its domain
is contained in `L(X)`: `L(X)` is the largest class of predictable processes to which the integral
of bounded processes extends with these properties (Chou–Meyer–Stricker, Jacod).

The characterization of `IsElementaryIntegralExtension.ae_eq_semimartIntegral`, by the dominated
convergence theorem, asks the domain of the extension to be stable under domination by the norm:
`L(X)` is not, for vector integrands, since it depends on `B`. For real integrands it is
(`IsSemimartingale.isElementaryIntegralExtension_semimartIntegral`): a real process dominated by
`|Φ|` is `K Φ` with `|K| ≤ 1`, and `L(X)` is stable under these multipliers.

## Main definitions

* `ProbabilityTheory.IsSemimartIntegralExtension B X 𝓕 P I S`: `I` extends the integral of the
  bounded predictable processes to the set `S`, with semimartingale values, and is associative for
  the bounded real multipliers.

## Main statements

* `ProbabilityTheory.IsSemimartIntegralExtension.isSemimartIntegrable`: **maximality and
  uniqueness**: the domain of such an extension is contained in `L(X)`, and the extension is the
  integral.
* `ProbabilityTheory.IsSemimartingale.isSemimartIntegralExtension_semimartIntegral`: the integral
  on `L(X)` is such an extension.
* `ProbabilityTheory.IsSemimartingale.isSemimartIntegrable_iff_exists_isSemimartIntegralExtension`:
  `L(X)` is the union of the domains of these extensions.
* `ProbabilityTheory.IsSemimartingale.isElementaryIntegralExtension_semimartIntegral`: for real
  integrands, the integral on `L(X)` is an extension of the elementary integral satisfying the
  dominated convergence theorem.
* `ProbabilityTheory.IsSemimartingale.tendstoUcp_semimartIntegral_comp_leftStep`,
  `ProbabilityTheory.IsSemimartingale.ae_semimartIntegral_comp_leftStep`: the integral of the
  left-limit process `Y₋` of an adapted càdlàg process is the limit of the Riemann sums
  `∑_d B (Y_d) (X_{d⁺} - X_d)`, uniformly on compacts in probability.

## Implementation notes

For `V` in the domain `S` and `Z = I V`, the integrals `I (1_{‖V‖ ≤ n} V)` of the truncations are,
by associativity, the integrals `∫ 1_{‖V‖ ≤ n} dZ`, which converge to `∫ 1 dZ = I V` in the Émery
topology by dominated convergence for the semimartingale `Z`. They are also the integrals of the
bounded truncations against `X`, so that `V ∈ L(X)` by definition, with integral `I V`.

## References

* C. S. Chou, P.-A. Meyer, C. Stricker, *Sur les intégrales stochastiques de processus prévisibles
  non bornés*, Séminaire de Probabilités XIV, 1980.
* J. Jacod, *Intégrales stochastiques par rapport à une semimartingale vectorielle et changements
  de filtration*, Séminaire de Probabilités XIV, 1980.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {V : ι → Ω → E}

/-- `I` **extends the integral of the bounded predictable processes against `X` to the set `S`,
with semimartingale values, and is associative for the bounded real multipliers**:

* the processes of `S` are predictable, and `S` contains the bounded predictable processes, on
  which `I` is the integral with respect to control processes `stochIntegral`;
* for `V ∈ S`, `I V` is a semimartingale;
* for `V ∈ S` and a predictable real process `K` with `|K| ≤ 1`, `K V ∈ S` and
  `I (K V) = ∫ K d(I V)`.

The integral on `L(X)` is such an extension
(`IsSemimartingale.isSemimartIntegralExtension_semimartIntegral`), and `L(X)` is the largest domain
of one (`IsSemimartIntegralExtension.isSemimartIntegrable`). -/
structure IsSemimartIntegralExtension (B : E →L[ℝ] F →L[ℝ] G) (X : ι → Ω → F)
    (𝓕 : Filtration ι mΩ) (P : Measure Ω) (I : (ι → Ω → E) → ι → Ω → G)
    (S : Set (ι → Ω → E)) : Prop where
  /-- The processes of the domain are predictable. -/
  isStronglyPredictable {V : ι → Ω → E} : V ∈ S → IsStronglyPredictable 𝓕 V
  /-- The domain contains the bounded predictable processes. -/
  mem_of_norm_le {V : ι → Ω → E} {C : ℝ} : IsStronglyPredictable 𝓕 V →
    (∀ t ω, ‖V t ω‖ ≤ C) → V ∈ S
  /-- On the bounded predictable processes, `I` is the integral with respect to control
  processes. -/
  ae_eq_of_norm_le {V : ι → Ω → E} {C : ℝ} : IsStronglyPredictable 𝓕 V →
    (∀ t ω, ‖V t ω‖ ≤ C) → ∀ᵐ ω ∂P, ∀ t, I V t ω = stochIntegral B V X 𝓕 P t ω
  /-- The values are semimartingales. -/
  isSemimartingale {V : ι → Ω → E} : V ∈ S → IsSemimartingale (I V) 𝓕 P
  /-- The domain is stable under the bounded real multipliers. -/
  smul_mem {V : ι → Ω → E} {K : ι → Ω → ℝ} : V ∈ S → IsStronglyPredictable 𝓕 K →
    (∀ t ω, |K t ω| ≤ 1) → (fun t ω ↦ K t ω • V t ω) ∈ S
  /-- **Associativity** for the bounded real multipliers: `I (K V) = ∫ K d(I V)`. -/
  smul {V : ι → Ω → E} {K : ι → Ω → ℝ} : V ∈ S → IsStronglyPredictable 𝓕 K →
    (∀ t ω, |K t ω| ≤ 1) →
    ∀ᵐ ω ∂P, ∀ t, I (fun t ω ↦ K t ω • V t ω) t ω = (K ●[𝓕, P] I V) t ω

omit [CompleteSpace F] in
/-- **Maximality and uniqueness of the integral**: an extension `I` of the integral of the bounded
predictable processes to a set `S`, with semimartingale values and associative for the bounded real
multipliers, has its domain in `L(X)` and is the integral `∫ B (V, dX)` there. The integrals of
the truncations `I (1_{‖V‖ ≤ n} V) = ∫ 1_{‖V‖ ≤ n} d(I V)` converge to `I V` in the Émery
topology. -/
theorem IsSemimartIntegralExtension.isSemimartIntegrable {I : (ι → Ω → E) → ι → Ω → G}
    {S : Set (ι → Ω → E)} (hI : IsSemimartIntegralExtension B X 𝓕 P I S) (hV : V ∈ S) :
    IsSemimartIntegrable B V X 𝓕 P ∧ ∀ᵐ ω ∂P, ∀ t, I V t ω = (V ●[B; 𝓕, P] X) t ω := by
  have hV_pred := hI.isStronglyPredictable hV
  have hZ := hI.isSemimartingale hV
  -- the indicators `K n = 1_{‖V‖ ≤ n}`
  set K : ℕ → ι → Ω → ℝ := fun n t ω ↦ if ‖V t ω‖ ≤ n then 1 else 0 with hK_def
  have hK (n : ℕ) : IsStronglyPredictable 𝓕 (K n) :=
    StronglyMeasurable.ite (measurableSet_le (StronglyMeasurable.norm hV_pred).measurable
      measurable_const) stronglyMeasurable_const stronglyMeasurable_const
  have hK_le (n : ℕ) (t : ι) (ω : Ω) : |K n t ω| ≤ 1 := by
    simp only [hK_def]
    split_ifs <;> simp
  have hKV (n : ℕ) : (fun t ω ↦ K n t ω • V t ω)
      = fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0 := by
    ext t ω
    simp only [hK_def]
    split_ifs <;> simp
  have hK_lim (t : ι) (ω : Ω) : Tendsto (fun n ↦ K n t ω) atTop (𝓝 1) := by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖V t ω‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    simp [hK_def, hN.trans (Nat.cast_le.2 hn)]
  have h_one_bdd (ω : Ω) (t : ι) :
      BddAbove ((fun s ↦ ‖(fun _ _ ↦ (1 : ℝ)) s ω‖) '' Iic t) :=
    ⟨1, by rintro _ ⟨s, _, rfl⟩; simp⟩
  -- the integrals of the truncations are `∫ K n d(I V)`
  set Y : ℕ → ι → Ω → G := fun n ↦ K n ●[𝓕, P] I V with hY_def
  have hY (n : ℕ) : IsSemimartingale (Y n) 𝓕 P := isSemimartingale_semimartIntegral
  have hY_eq (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, Y n t ω
      = stochIntegral B (fun t ω ↦ if ‖V t ω‖ ≤ n then V t ω else 0) X 𝓕 P t ω := by
    have h₂ := hI.ae_eq_of_norm_le ((hK n).smul hV_pred) (C := n) fun t ω ↦ by
      have e := congr_fun (congr_fun (hKV n) t) ω
      rw [e]
      exact norm_ite_norm_le_le n.cast_nonneg
    filter_upwards [hI.smul hV (hK n) (hK_le n), h₂] with ω h₁ h₂ t
    simp only [hY_def]
    rw [← h₁ t, h₂ t, hKV n]
  -- they converge to `∫ 1 d(I V)` in the Émery topology
  have h_one := hZ.isSemimartIntegrable_of_bddAbove (B := ContinuousLinearMap.lsmul ℝ ℝ)
    (isStronglyPredictable_const 𝓕 1) h_one_bdd
  have hT := h_one.tendstoEmery_semimartIntegral_smul hZ hK (isStronglyPredictable_const 𝓕 1)
    hK_le hK_lim
  simp only [smul_eq_mul, mul_one] at hT
  have hVL := IsSemimartIntegrable.of_tendstoEmery hV_pred hY hY_eq
    isSemimartingale_semimartIntegral hT
  refine ⟨hVL, ?_⟩
  -- `I V = ∫ 1 d(I V)`
  have h_self := hI.smul hV (isStronglyPredictable_const 𝓕 1) fun _ _ ↦ by simp
  simp only [one_smul] at h_self
  filter_upwards [h_self, hVL.ae_eq_of_tendstoEmery hY hY_eq isSemimartingale_semimartIntegral hT]
    with ω h₁ h₂ t
  rw [h₁ t, h₂ t]

/-- **The integral on `L(X)` extends the integral of the bounded predictable processes**, with
semimartingale values, and is associative for the bounded real multipliers. -/
theorem IsSemimartingale.isSemimartIntegralExtension_semimartIntegral
    (hX : IsSemimartingale X 𝓕 P) :
    IsSemimartIntegralExtension B X 𝓕 P (fun V ↦ V ●[B; 𝓕, P] X)
      {V | IsSemimartIntegrable B V X 𝓕 P} where
  isStronglyPredictable hV := hV.isStronglyPredictable
  mem_of_norm_le hV hC :=
    hX.isSemimartIntegrable_of_bddAbove hV fun ω t ↦ ⟨_, by rintro _ ⟨s, _, rfl⟩; exact hC s ω⟩
  ae_eq_of_norm_le hV hC := hX.semimartIntegral_eq_stochIntegral_of_bddAbove hV
    fun ω t ↦ ⟨_, by rintro _ ⟨s, _, rfl⟩; exact hC s ω⟩
  isSemimartingale _ := isSemimartingale_semimartIntegral
  smul_mem hV hK hK_le := (hV.smul_left hX hK hK_le).1
  smul {V K} hV hK hK_le := by
    have hJ := isSemimartingale_semimartIntegral (B := B) (V := V) (X := X) (𝓕 := 𝓕) (P := P)
    filter_upwards [(hV.smul_left hX hK hK_le).2, hJ.semimartIntegral_eq_stochIntegral_of_bddAbove
      (B := ContinuousLinearMap.lsmul ℝ ℝ) hK fun ω t ↦ ⟨1, by
        rintro _ ⟨s, _, rfl⟩; exact (Real.norm_eq_abs _).trans_le (hK_le s ω)⟩] with ω h₁ h₂ t
    rw [h₁ t, h₂ t]

/-- **`L(X)` is the largest domain of an associative extension of the integral of the bounded
predictable processes**: a process is in `L(X)` if and only if it belongs to the domain of an
extension of the integral of the bounded predictable processes, with semimartingale values and
associative for the bounded real multipliers. -/
theorem IsSemimartingale.isSemimartIntegrable_iff_exists_isSemimartIntegralExtension
    (hX : IsSemimartingale X 𝓕 P) :
    IsSemimartIntegrable B V X 𝓕 P ↔ ∃ (I : (ι → Ω → E) → ι → Ω → G) (S : Set (ι → Ω → E)),
      IsSemimartIntegralExtension B X 𝓕 P I S ∧ V ∈ S :=
  ⟨fun hV ↦ ⟨_, _, hX.isSemimartIntegralExtension_semimartIntegral, hV⟩,
    fun ⟨_, _, hI, hV⟩ ↦ (hI.isSemimartIntegrable hV).1⟩

-- TODO: unused
omit [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [IsFiniteMeasure P] [CompleteSpace F] [CompleteSpace G] [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] in
/-- An extension of the elementary integral remains one when the integral is changed on each
process of the domain into an indistinguishable process. -/
lemma IsElementaryIntegralExtension.congr_ae {I I' : (ι → Ω → E) → ι → Ω → G}
    {S : Set (ι → Ω → E)} (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (h : ∀ V ∈ S, ∀ᵐ ω ∂P, ∀ t, I' V t ω = I V t ω) :
    IsElementaryIntegralExtension B X 𝓕 P I' S where
  mem_simple W := hI.mem_simple W
  simple W := by
    filter_upwards [h _ (hI.mem_simple W), hI.simple W] with ω h₁ h₂ t
    rw [h₁ t, h₂ t]
  add_mem h₁ h₂ := hI.add_mem h₁ h₂
  add {V₁ V₂} h₁ h₂ := by
    filter_upwards [h _ (hI.add_mem h₁ h₂), h _ h₁, h _ h₂, hI.add h₁ h₂] with ω e e₁ e₂ e₃ t
    rw [e t, e₁ t, e₂ t, e₃ t]
  smul_mem c hV := hI.smul_mem c hV
  smul {V} c hV := by
    filter_upwards [h _ (hI.smul_mem c hV), h _ hV, hI.smul c hV] with ω e e₁ e₂ t
    rw [e t, e₁ t, e₂ t]
  congr {V₁ V₂} h₁ h₂ h_eq := by
    filter_upwards [h _ h₁, h _ h₂, hI.congr h₁ h₂ h_eq] with ω e₁ e₂ e₃ t
    rw [e₁ t, e₂ t, e₃ t]
  mem_of_tendsto hV' hΦ h_le h_lim := hI.mem_of_tendsto hV' hΦ h_le h_lim
  tendstoUcp {V' V Φ} hV' hΦ h_le h_lim := by
    refine ((hI.tendstoUcp hV' hΦ h_le h_lim).congr fun n ↦ ?_).congr_right ?_
    · filter_upwards [h _ (hV' n)] with ω hω t using (hω t).symm
    · filter_upwards [h _ (hI.mem_of_tendsto hV' hΦ h_le h_lim)] with ω hω t using (hω t).symm

/-- **For real integrands, the integral on `L(X)` is an extension of the elementary integral**:
it agrees with the elementary integral on simple processes, it is linear, it respects
indistinguishability, and `L(X)` is stable under dominated limits, with the dominated convergence
theorem (`IsSemimartIntegrable.tendstoEmery_of_abs_le`). -/
theorem IsSemimartingale.isElementaryIntegralExtension_semimartIntegral
    (hX : IsSemimartingale X 𝓕 P) :
    IsElementaryIntegralExtension (ContinuousLinearMap.lsmul ℝ ℝ) X 𝓕 P
      (fun V ↦ V ●[𝓕, P] X) {V | IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P}
    where
  mem_simple W := by
    obtain ⟨C, hC⟩ := W.coe_bounded
    exact hX.isSemimartIntegrable_of_bddAbove W.isStronglyPredictable
      fun ω t ↦ ⟨C, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hC s ω⟩
  simple W := hX.semimartIntegral_simpleProcess W
  add_mem h₁ h₂ := (IsSemimartIntegrable.add hX h₁ h₂).1
  add h₁ h₂ := (IsSemimartIntegrable.add hX h₁ h₂).2
  smul_mem c h := (IsSemimartIntegrable.const_smul hX h c).1
  smul c h := (IsSemimartIntegrable.const_smul hX h c).2
  congr h₁ h₂ h_eq := by
    filter_upwards [(IsSemimartIntegrable.congr hX h₁ h₂.isStronglyPredictable h_eq).2]
      with ω hω t using (hω t).symm
  mem_of_tendsto hV' hΦ h_le h_lim :=
    (IsSemimartIntegrable.tendstoEmery_of_abs_le hX hΦ
      (fun n ↦ (hV' n).isStronglyPredictable) h_le h_lim).1
  tendstoUcp hV' hΦ h_le h_lim :=
    (IsSemimartIntegrable.tendstoEmery_of_abs_le hX hΦ
      (fun n ↦ (hV' n).isStronglyPredictable) h_le h_lim).2.tendstoUcp
      (fun _ ↦ isSemimartingale_semimartIntegral) isSemimartingale_semimartIntegral

/-! ### Riemann sums -/

section RiemannSum

variable {Y : ι → Ω → E}

/-- **The integral of a step process is a Riemann sum**: for a semimartingale `X`, an adapted
process `Y`, a finite set of times `D` and a time `t`, almost surely,
`∫_{(⊥, t]} B (Y_{leftStep D s}, dX_s) = ∑_{d ∈ Gr} B (Y_d) (X_{d⁺} - X_d)`, where `Gr` is the grid
`{⊥, t} ∪ (D ∩ [⊥, t))` and `d⁺ = gridNext Gr d`. -/
theorem IsSemimartingale.ae_semimartIntegral_comp_leftStep (hX : IsSemimartingale X 𝓕 P)
    (hY : StronglyAdapted 𝓕 Y) (D : Finset ι) (t : ι) :
    ∀ᵐ ω ∂P, ((fun s ω ↦ Y (leftStep D s) ω) ●[B; 𝓕, P] X) t ω
      = ∑ d ∈ insert ⊥ (insert t (D.filter (· < t))),
          B (Y d ω) (X (gridNext (insert ⊥ (insert t (D.filter (· < t)))) d) ω - X d ω) := by
  classical
  obtain ⟨A, hA⟩ := hX.exists_isControlProcess B
  -- the step process takes its values at the finitely many times of `insert ⊥ D`
  have h_mem (s : ι) : leftStep D s ∈ insert ⊥ D := by
    have h := Finset.max'_mem (insert ⊥ {j ∈ D | j < s}) (by simp)
    rcases Finset.mem_insert.1 h with h | h
    · exact Finset.mem_insert.2 (Or.inl h)
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.1 h).1
  have h_bdd (ω : Ω) (t : ι) : BddAbove ((fun s ↦ ‖Y (leftStep D s) ω‖) '' Iic t) := by
    refine (((insert ⊥ D).finite_toSet.image fun d ↦ ‖Y d ω‖).bddAbove).mono ?_
    rintro _ ⟨s, -, rfl⟩
    exact ⟨leftStep D s, h_mem s, rfl⟩
  filter_upwards [hX.semimartIntegral_eq_stochIntegral_of_bddAbove (B := B)
    (hY.isStronglyPredictable_comp_leftStep D) h_bdd,
    ae_stochIntegral_comp_leftStep hX.isCadlag hX.stronglyMeasurable hA hY D t] with ω h₁ h₂
  rw [h₁ t, h₂]

/-- **The integral is the limit of Riemann sums**: for a semimartingale `X` and an adapted process
`Y` with càdlàg paths, the left-limit process `Y₋` is in `L(X)`, and the integrals of the step
processes `Y (leftStep Dₙ ·)`, which are the Riemann sums `∑_d B (Y_d) (X_{d⁺} - X_d)`
(`IsSemimartingale.ae_semimartIntegral_comp_leftStep`), converge to `∫ B (Y₋, dX)` uniformly on
compacts in probability, for finite sets `Dₙ` increasing to a countable dense set. -/
theorem IsSemimartingale.tendstoUcp_semimartIntegral_comp_leftStep (hX : IsSemimartingale X 𝓕 P)
    (hY : StronglyAdapted 𝓕 Y) (hY_cadlag : ∀ ω, IsCadlag (Y · ω)) :
    IsSemimartIntegrable B (leftLimProcess Y) X 𝓕 P ∧
      TendstoUcp P (fun n ↦ (fun s ω ↦ Y (leftStep (denseFinset ι n) s) ω) ●[B; 𝓕, P] X)
        (leftLimProcess Y ●[B; 𝓕, P] X) := by
  obtain ⟨A, hA⟩ := hX.exists_isControlProcess B
  obtain ⟨Φ, -, hΦ_bdd, hΦ_step, hΦ_lim⟩ :=
    exists_isStronglyPredictable_norm_comp_leftStep_le hY hY_cadlag
  have h_bdd {U : ι → Ω → E} (hU : ∀ s ω, ‖U s ω‖ ≤ Φ s ω) (ω : Ω) (t : ι) :
      BddAbove ((fun s ↦ ‖U s ω‖) '' Iic t) := by
    obtain ⟨C, hC⟩ := hΦ_bdd ω t
    exact ⟨C, by rintro _ ⟨s, hs, rfl⟩; exact (hU s ω).trans ((Real.le_norm_self _).trans
      (hC ⟨s, hs, rfl⟩))⟩
  have hY_left := hY.isStronglyPredictable_leftLimProcess_of_isCadlag hY_cadlag
  refine ⟨hX.isSemimartIntegrable_of_bddAbove hY_left (h_bdd hΦ_lim), ?_⟩
  refine ((tendstoUcp_stochIntegral_comp_leftStep hX.isRightContinuous hX.stronglyMeasurable hA
    hY hY_cadlag).congr fun n ↦ ?_).congr_right ?_
  · filter_upwards [hX.semimartIntegral_eq_stochIntegral_of_bddAbove (B := B)
      (hY.isStronglyPredictable_comp_leftStep (denseFinset ι n)) (h_bdd (hΦ_step n))]
      with ω hω t using (hω t).symm
  · filter_upwards [hX.semimartIntegral_eq_stochIntegral_of_bddAbove (B := B) hY_left
      (h_bdd hΦ_lim)] with ω hω t using (hω t).symm

end RiemannSum

end ProbabilityTheory
