/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.Integral.Lenglart

/-! # Characterization of the stochastic integral

We generalize the axiomatic description of the stochastic integral of
`BrownianMotion/StochasticIntegral/StochasticIntegral.lean` to processes with values in Banach
spaces, indexed by a general time set, and to integrals seen as processes: an integral `I` defined
on a set `S` of processes is an *extension of the elementary integral* against `X` if it agrees
with the elementary integral on simple processes, is linear, respects indistinguishability and
satisfies the dominated convergence theorem for the convergence uniformly on compacts in
probability.

We prove that the stochastic integral `stochIntegral B · X 𝓕 P`, on the set of processes which are
integrable with respect to a control process `A` of `X`, is such an extension, and that any
extension whose domain contains these processes agrees with it, up to indistinguishability.

## Main definitions

* `ProbabilityTheory.IsElementaryIntegralExtension B X 𝓕 P I S`: `I` is an extension of the
  elementary integral against `X` on the set `S`.

## Main statements

* `ProbabilityTheory.TendstoUcp.ae_eq`: limits in ucp are unique up to indistinguishability.
* `ProbabilityTheory.isElementaryIntegralExtension_stochIntegral`: the stochastic integral is an
  extension of the elementary integral.
* `ProbabilityTheory.IsElementaryIntegralExtension.ae_eq_stochIntegral`: uniqueness of the
  extension.

## Implementation notes

Unlike `IsRiemannStieltjesExtension`, the domain is not required to be closed under
indistinguishability: without completeness of the filtration, a process indistinguishable from a
predictable process need not be predictable.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

open scoped SimpleProcess

section UcpUnique

variable {ι Ω G : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  [(atTop : Filter ι).IsCountablyGenerated] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup G]

omit [IsDirectedOrder ι] [Nonempty ι] [(atTop : Filter ι).IsCountablyGenerated] in
/-- The convergence in ucp is not affected by replacing the processes by indistinguishable
ones. -/
lemma TendstoUcp.congr {Y Y' : ℕ → ι → Ω → G} {Z : ι → Ω → G} (h : TendstoUcp P Y Z)
    (h_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t, Y n t ω = Y' n t ω) :
    TendstoUcp P Y' Z := by
  intro T ε hε
  refine (h T ε hε).congr fun n ↦ measure_congr ?_
  filter_upwards [h_eq n] with ω hω
  simp_rw [hω]

omit [IsDirectedOrder ι] [Nonempty ι] [(atTop : Filter ι).IsCountablyGenerated] in
/-- The convergence in ucp is not affected by replacing the limit by an indistinguishable
process. -/
lemma TendstoUcp.congr_right {Y : ℕ → ι → Ω → G} {Z Z' : ι → Ω → G} (h : TendstoUcp P Y Z)
    (h_eq : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z' t ω) :
    TendstoUcp P Y Z' := by
  intro T ε hε
  refine (h T ε hε).congr fun n ↦ measure_congr ?_
  filter_upwards [h_eq] with ω hω
  simp_rw [hω]

/-- Limits in ucp are unique, up to indistinguishability. -/
lemma TendstoUcp.ae_eq {Y : ℕ → ι → Ω → G} {Z Z' : ι → Ω → G} (h : TendstoUcp P Y Z)
    (h' : TendstoUcp P Y Z') :
    ∀ᵐ ω ∂P, ∀ t, Z t ω = Z' t ω := by
  -- for every `T` and `ε > 0`, the event `ε ≤ sup_{t ≤ T} ‖Z - Z'‖` is null
  have h_null (T : ι) {ε : ℝ≥0∞} (hε : 0 < ε) :
      P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T), ‖Z t ω - Z' t ω‖ₑ} = 0 := by
    have h_sub (n : ℕ) : {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T), ‖Z t ω - Z' t ω‖ₑ} ⊆
        {ω | ε / 2 ≤ ⨆ (t : ι) (_ : t ≤ T), ‖Y n t ω - Z t ω‖ₑ} ∪
          {ω | ε / 2 ≤ ⨆ (t : ι) (_ : t ≤ T), ‖Y n t ω - Z' t ω‖ₑ} := by
      intro ω hω
      by_contra h_not
      simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hω h_not
      refine (hω.trans_lt ?_).false
      calc ⨆ (t : ι) (_ : t ≤ T), ‖Z t ω - Z' t ω‖ₑ
          ≤ (⨆ (t : ι) (_ : t ≤ T), ‖Y n t ω - Z t ω‖ₑ) +
            ⨆ (t : ι) (_ : t ≤ T), ‖Y n t ω - Z' t ω‖ₑ := by
            refine iSup₂_le fun t ht ↦ ?_
            calc ‖Z t ω - Z' t ω‖ₑ ≤ ‖Y n t ω - Z t ω‖ₑ + ‖Y n t ω - Z' t ω‖ₑ := by
                  rw [← eNorm_neg (Y n t ω - Z t ω)]
                  refine (eNorm_add_le _ _).trans_eq' ?_
                  congr 1
                  abel
              _ ≤ _ := add_le_add
                  (le_iSup₂ (f := fun (t : ι) (_ : t ≤ T) ↦ ‖Y n t ω - Z t ω‖ₑ) t ht)
                  (le_iSup₂ (f := fun (t : ι) (_ : t ≤ T) ↦ ‖Y n t ω - Z' t ω‖ₑ) t ht)
        _ < ε / 2 + ε / 2 := ENNReal.add_lt_add h_not.1 h_not.2
        _ = ε := ENNReal.add_halves ε
    have h_lim : Tendsto (fun n ↦ P {ω | ε / 2 ≤ ⨆ (t : ι) (_ : t ≤ T), ‖Y n t ω - Z t ω‖ₑ} +
        P {ω | ε / 2 ≤ ⨆ (t : ι) (_ : t ≤ T), ‖Y n t ω - Z' t ω‖ₑ}) atTop (𝓝 0) := by
      have := (h T (ε / 2) (ENNReal.half_pos hε.ne')).add (h' T (ε / 2) (ENNReal.half_pos hε.ne'))
      rwa [add_zero] at this
    exact le_antisymm (ge_of_tendsto' h_lim fun n ↦ (measure_mono (h_sub n)).trans
      (measure_union_le _ _)) zero_le
  -- hence `sup_{t ≤ T} ‖Z - Z'‖ = 0` almost surely, for all `T` in a cofinal sequence
  obtain ⟨u, -, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  have h_ae : ∀ᵐ ω ∂P, ∀ m k : ℕ,
      ⨆ (t : ι) (_ : t ≤ u m), ‖Z t ω - Z' t ω‖ₑ < ((k : ℝ≥0∞) + 1)⁻¹ := by
    refine ae_all_iff.2 fun m ↦ ae_all_iff.2 fun k ↦ ?_
    refine measure_eq_zero_iff_ae_notMem.1 (h_null (u m) (ε := ((k : ℝ≥0∞) + 1)⁻¹) ?_) |>.mono
      fun ω hω ↦ not_le.1 hω
    exact ENNReal.inv_pos.2 (by finiteness)
  filter_upwards [h_ae] with ω hω t
  obtain ⟨m, hm⟩ := (hu.eventually_ge_atTop t).exists
  have h_zero : ‖Z t ω - Z' t ω‖ₑ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) zero_le
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hδ.ne'
    rw [zero_add]
    calc ‖Z t ω - Z' t ω‖ₑ ≤ ⨆ (t : ι) (_ : t ≤ u m), ‖Z t ω - Z' t ω‖ₑ :=
          le_iSup₂ (f := fun (t : ι) (_ : t ≤ u m) ↦ ‖Z t ω - Z' t ω‖ₑ) t hm
      _ ≤ ((k : ℝ≥0∞) + 1)⁻¹ := (hω m k).le
      _ ≤ (k : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 le_self_add
      _ ≤ δ := hk.le
  rwa [eNorm_eq_zero, sub_eq_zero] at h_zero

/-- A sequence of processes converging in ucp has a subsequence which converges almost surely,
uniformly on every interval `Iic T`. -/
lemma TendstoUcp.exists_subseq_ae_tendstoUniformlyOn {Y : ℕ → ι → Ω → G} {Z : ι → Ω → G}
    (h : TendstoUcp P Y Z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P, ∀ T, TendstoUniformlyOn (fun k t ↦ Y (φ k) t ω) (Z · ω) atTop (Iic T) := by
  obtain ⟨u, -, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  set e : ℕ → ℝ≥0∞ := fun k ↦ 2⁻¹ ^ k with he_def
  have he_pos (k : ℕ) : 0 < e k := ENNReal.pow_pos (by norm_num) k
  -- a subsequence along which the `k`-th deviation event has probability at most `e k`
  obtain ⟨φ, hφ, hφ_le⟩ := extraction_forall_of_eventually fun k ↦
    (h (u k) (e k) (he_pos k)).eventually (ge_mem_nhds (he_pos k))
  have h_sum : ∑' k, P {ω | e k ≤ ⨆ (t : ι) (_ : t ≤ u k), ‖Y (φ k) t ω - Z t ω‖ₑ} ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hφ_le)
    rw [he_def, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  refine ⟨φ, hφ, ?_⟩
  -- Borel-Cantelli
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_limsup_atTop_eq_zero h_sum)]
    with ω hω T
  rw [mem_limsup_iff_frequently_mem, not_frequently] at hω
  refine EMetric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [hω, hu.eventually_ge_atTop T,
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)).eventually
      (gt_mem_nhds hε)] with k hk hkT hkε t ht
  rw [edist_comm, eDist_eq_eNorm_sub]
  calc ‖Y (φ k) t ω - Z t ω‖ₑ ≤ ⨆ (s : ι) (_ : s ≤ u k), ‖Y (φ k) s ω - Z s ω‖ₑ :=
        le_iSup₂ (f := fun (s : ι) (_ : s ≤ u k) ↦ ‖Y (φ k) s ω - Z s ω‖ₑ) t (ht.trans hkT)
    _ < e k := not_le.1 hk
    _ < ε := hkε

end UcpUnique

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {A : ι → Ω → ℝ} {V : ι → Ω → E}

/-- An integral `I`, defined on a set `S` of processes, is an **extension of the elementary
integral** against `X` if the simple processes belong to `S` and `I` agrees with the elementary
integral on them, `S` is a vector space on which `I` is linear, `I` respects indistinguishability,
and `I` satisfies the dominated convergence theorem for the convergence uniformly on compacts in
probability. All identities hold up to indistinguishability. -/
structure IsElementaryIntegralExtension (B : E →L[ℝ] F →L[ℝ] G) (X : ι → Ω → F)
    (𝓕 : Filtration ι mΩ) (P : Measure Ω) (I : (ι → Ω → E) → ι → Ω → G)
    (S : Set (ι → Ω → E)) : Prop where
  /-- The simple processes belong to the domain. -/
  mem_simple (W : SimpleProcess E 𝓕) : ⇑W ∈ S
  /-- On simple processes, the integral is the elementary integral. -/
  simple (W : SimpleProcess E 𝓕) : ∀ᵐ ω ∂P, ∀ t, I W t ω = (W ●[B] X) t ω
  /-- The domain is closed under addition. -/
  add_mem {V₁ V₂ : ι → Ω → E} : V₁ ∈ S → V₂ ∈ S → V₁ + V₂ ∈ S
  /-- The integral is additive. -/
  add {V₁ V₂ : ι → Ω → E} : V₁ ∈ S → V₂ ∈ S →
    ∀ᵐ ω ∂P, ∀ t, I (V₁ + V₂) t ω = I V₁ t ω + I V₂ t ω
  /-- The domain is closed under scalar multiplication. -/
  smul_mem {V : ι → Ω → E} (c : ℝ) : V ∈ S → c • V ∈ S
  /-- The integral is homogeneous. -/
  smul {V : ι → Ω → E} (c : ℝ) : V ∈ S → ∀ᵐ ω ∂P, ∀ t, I (c • V) t ω = c • I V t ω
  /-- The integrals of indistinguishable processes are indistinguishable. -/
  congr {V₁ V₂ : ι → Ω → E} : V₁ ∈ S → V₂ ∈ S → (∀ᵐ ω ∂P, ∀ t, V₁ t ω = V₂ t ω) →
    ∀ᵐ ω ∂P, ∀ t, I V₁ t ω = I V₂ t ω
  /-- The domain is closed under dominated pointwise limits. -/
  mem_of_tendsto {V' : ℕ → ι → Ω → E} {V Φ : ι → Ω → E} : (∀ n, V' n ∈ S) → Φ ∈ S →
    (∀ n t ω, ‖V' n t ω‖ ≤ ‖Φ t ω‖) → (∀ t ω, Tendsto (fun n ↦ V' n t ω) atTop (𝓝 (V t ω))) →
    V ∈ S
  /-- **Dominated convergence theorem**: the integral is continuous for dominated pointwise
  convergence of the integrands and the convergence in ucp of the integrals. -/
  tendstoUcp {V' : ℕ → ι → Ω → E} {V Φ : ι → Ω → E} : (∀ n, V' n ∈ S) → Φ ∈ S →
    (∀ n t ω, ‖V' n t ω‖ ≤ ‖Φ t ω‖) → (∀ t ω, Tendsto (fun n ↦ V' n t ω) atTop (𝓝 (V t ω))) →
    TendstoUcp P (fun n ↦ I (V' n)) (I V)

/-- **The stochastic integral is an extension of the elementary integral**, on the set of
processes which are integrable with respect to a control process `A` of `X`. -/
theorem isElementaryIntegralExtension_stochIntegral [IsFiniteMeasure P]
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) :
    IsElementaryIntegralExtension B X 𝓕 P (fun V ↦ stochIntegral B V X 𝓕 P)
      {V | IsControlIntegrable 𝓕 A V} where
  mem_simple W := W.isControlIntegrable
  simple W := stochIntegral_simpleProcess hX_rc hX hA W
  add_mem h₁ h₂ := IsControlIntegrable.add h₁ h₂
  add h₁ h₂ := stochIntegral_add hX_rc hX hA h₁ h₂
  smul_mem c h := IsControlIntegrable.smul h c
  smul c h := stochIntegral_smul hX_rc hX hA h c
  congr {V₁ V₂} h₁ h₂ h_eq := by
    have h₁₂ : IsControlIntegrable 𝓕 A (V₁ - V₂) := IsControlIntegrable.sub h₁ h₂
    have hτ : IsStoppingTime 𝓕 (fun _ : Ω ↦ (⊤ : WithTop ι)) := fun i ↦ by simp
    -- the integral of `V₁ - V₂` vanishes, by the control inequality at `⊤`
    have h_zero : controlNormSq P A (fun _ ↦ ⊤) (V₁ - V₂) = 0 := by
      rw [controlNormSq]
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [h_eq] with ω hω
      simp [hω]
    have h_le := lintegral_iSup_stochIntegral_le hX_rc hX hA h₁₂ hτ
    rw [h_zero, nonpos_iff_eq_zero] at h_le
    have h_meas : AEMeasurable (fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < ⊤),
        ‖stochIntegral B (V₁ - V₂) X 𝓕 P t ω‖ₑ ^ 2) P := by
      refine aemeasurable_iSup_lt (f := fun t ω ↦ ‖stochIntegral B (V₁ - V₂) X 𝓕 P t ω‖ₑ ^ 2) ?_
        (fun t ↦ (stronglyMeasurable_stochIntegral hX t).eNorm.pow_const 2) hτ
      filter_upwards [ae_isRightContinuous_stochIntegral hX_rc hX ⟨A, hA, h₁₂⟩] with ω hω
      exact hω.continuous_comp ((ENNReal.continuous_pow 2).comp continuous_eNorm)
    filter_upwards [(lintegral_eq_zero_iff' h_meas).1 h_le, stochIntegral_sub hX_rc hX hA h₁ h₂]
      with ω hω hsub t
    have h := le_iSup₂ (f := fun (t : ι) (_ : (t : WithTop ι) < ⊤) ↦
      ‖stochIntegral B (V₁ - V₂) X 𝓕 P t ω‖ₑ ^ 2) t (WithTop.coe_lt_top t)
    rwa [hω, Pi.zero_apply, nonpos_iff_eq_zero, pow_eq_zero_iff two_ne_zero, eNorm_eq_zero,
      hsub t, sub_eq_zero] at h
  mem_of_tendsto {V' V Φ} hV' hΦ h_le h_lim :=
    (exists_subseq_tendstoUniformlyOn_stochIntegral (B := B) hX_rc hX hA
      (fun n ↦ (hV' n).isStronglyPredictable) (IsControlIntegrable.norm hΦ) h_le h_lim).1
  tendstoUcp {V' V Φ} hV' hΦ h_le h_lim :=
    tendstoUcp_stochIntegral hX_rc hX hA (fun n ↦ (hV' n).isStronglyPredictable)
      (IsControlIntegrable.norm hΦ) h_le h_lim

/-- **Uniqueness of the extension of the elementary integral**: an extension `I` of the elementary
integral against `X` whose domain contains the processes integrable with respect to a control
process `A` of `X` agrees with the stochastic integral on these processes, up to
indistinguishability. -/
theorem IsElementaryIntegralExtension.ae_eq_stochIntegral [IsFiniteMeasure P]
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) {I : (ι → Ω → E) → ι → Ω → G} {S : Set (ι → Ω → E)}
    (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hS : ∀ V, IsControlIntegrable 𝓕 A V → V ∈ S) (hV : IsControlIntegrable 𝓕 A V) :
    ∀ᵐ ω ∂P, ∀ t, I V t ω = stochIntegral B V X 𝓕 P t ω := by
  refine IsControlIntegrable.induction
    (p := fun V ↦ ∀ᵐ ω ∂P, ∀ t, I V t ω = stochIntegral B V X 𝓕 P t ω)
    (fun W ↦ ?_) (fun V₁ V₂ h₁ h₂ hp₁ hp₂ ↦ ?_) (fun V' V Φ hV' hΦ h_le h_lim hp ↦ ?_) hV
  · filter_upwards [hI.simple W, stochIntegral_simpleProcess hX_rc hX hA W] with ω h1 h2 t
    rw [h1 t, h2 t]
  · filter_upwards [hI.add (hS _ h₁) (hS _ h₂), hp₁, hp₂, stochIntegral_add hX_rc hX hA h₁ h₂]
      with ω h h1 h2 h3 t
    rw [h t, h1 t, h2 t, h3 t]
  · obtain ⟨hV_int, hV'_int, -⟩ :=
      exists_subseq_tendstoUniformlyOn_stochIntegral (B := B) hX_rc hX hA hV' hΦ h_le h_lim
    rcases subsingleton_or_nontrivial E with hE | hE
    · have hVV : V = V' 0 := funext fun t ↦ funext fun ω ↦ Subsingleton.elim _ _
      rw [hVV]
      exact hp 0
    -- the dominating process `Φ e`, for a unit vector `e`
    obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
    have hΦe : IsControlIntegrable 𝓕 A (fun t ω ↦ Φ t ω • e) :=
      hΦ.norm.of_norm_le (hΦ.isStronglyPredictable.smul_const e) fun t ω ↦ by
        rw [norm_smul, he, mul_one]
    have h_le' (n : ℕ) (t : ι) (ω : Ω) : ‖V' n t ω‖ ≤ ‖Φ t ω • e‖ := by
      rw [norm_smul, he, mul_one]
      exact (h_le n t ω).trans (Real.le_norm_self _)
    have h1 := hI.tendstoUcp (fun n ↦ hS _ (hV'_int n)) (hS _ hΦe) h_le' h_lim
    have h2 := (tendstoUcp_stochIntegral hX_rc hX hA hV' hΦ h_le h_lim).congr
      fun n ↦ (hp n).mono fun ω hω t ↦ (hω t).symm
    exact h1.ae_eq h2

end ProbabilityTheory

section Examples

open ProbabilityTheory

variable {Ω E F G : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {B : E →L[ℝ] F →L[ℝ] G}

example {𝓕 : Filtration ℕ mΩ} {X : ℕ → Ω → F} {A : ℕ → Ω → ℝ}
    (hX : ∀ t, StronglyMeasurable (X t)) (hA : IsControlProcess B X A 𝓕 P) :
    IsElementaryIntegralExtension B X 𝓕 P (fun V ↦ stochIntegral B V X 𝓕 P)
      {V | IsControlIntegrable 𝓕 A V} :=
  isElementaryIntegralExtension_stochIntegral
    (fun _ ↦ continuous_of_discreteTopology.isRightContinuous) hX hA

example {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → F} {A : ℝ≥0 → Ω → ℝ} {V : ℝ≥0 → Ω → E}
    (hX_rc : ∀ ω, IsRightContinuous (X · ω)) (hX : ∀ t, StronglyMeasurable (X t))
    (hA : IsControlProcess B X A 𝓕 P) {I : (ℝ≥0 → Ω → E) → ℝ≥0 → Ω → G}
    {S : Set (ℝ≥0 → Ω → E)} (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hS : ∀ V, IsControlIntegrable 𝓕 A V → V ∈ S) (hV : IsControlIntegrable 𝓕 A V) :
    ∀ᵐ ω ∂P, ∀ t, I V t ω = stochIntegral B V X 𝓕 P t ω :=
  hI.ae_eq_stochIntegral hX_rc hX hA hS hV

end Examples
