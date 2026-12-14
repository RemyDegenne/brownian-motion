/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.BichtelerDellacherie.Main
public import BrownianMotion.HilbertSemimartingale.Decomposition
public import BrownianMotion.SemimartingaleIntegral.StoppedProcessBefore

/-!
# The Bichteler–Dellacherie theorem

An adapted càdlàg process `X` with values in a separable Hilbert space `H` is a semimartingale if
and only if it is a good integrator for the simple processes with values in the dual of `H`: the
elementary integrals at each time of the simple processes with values in the unit ball of the dual
are bounded in probability. For real processes, this is the classical statement, with the simple
processes bounded by `1`.

The proof follows Beiglböck and Siorpaes:
* processes with a control process are good integrators, for every bilinear map
  (`IsControlProcess.isGoodIntegrator`), hence so are semimartingales, by the existence of control
  processes (`IsSemimartingale.isGoodIntegrator`);
* a good integrator stopped strictly before the first time its norm reaches `n` is a bounded good
  integrator (by the maximal inequality on grids, `measure_exists_le_norm_integral_le`);
* by `exists_isStoppingTime_isQuasimartingale`, it is locally a quasimartingale, hence locally
  a semimartingale (`IsQuasimartingale.isSemimartingale`);
* conclude by localization (`isSemimartingale_of_forall_exists_isStoppingTime`).

## Main statements

* `IsGoodIntegrator.isSemimartingale_eval`: an adapted càdlàg good integrator with values in a
  separable Hilbert space is a semimartingale.
* `IsControlProcess.isGoodIntegrator`: a process with a control process is a good integrator.
* `IsSemimartingale.isGoodIntegrator`: a semimartingale with values in a Hilbert space is a good
  integrator, for every bilinear map.
* `isSemimartingale_iff_isGoodIntegrator_eval`: the Bichteler–Dellacherie theorem, for processes
  with values in a separable Hilbert space.
* `isSemimartingale_iff_isGoodIntegrator`: the Bichteler–Dellacherie theorem, for real processes.

## References

* M. Beiglböck, P. Siorpaes, *Riemann-integration and a new proof of the Bichteler–Dellacherie
  theorem*, Stochastic Processes and their Applications 124 (2014).
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology Function

namespace ProbabilityTheory

open scoped SimpleProcess

section General

variable {ι Ω E F G' : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G'] [NormedSpace ℝ G'] {B : E →L[ℝ] F →L[ℝ] G'} {X : ι → Ω → F}

omit [TopologicalSpace ι] [OrderTopology ι] in
/-- A good integrator `X` stopped strictly before a random time `τ`, such that the stopped process
is bounded by `c`, is a good integrator. -/
lemma isGoodIntegrator_stoppedProcessBefore (hX : StronglyAdapted 𝓕 X)
    (hX_good : IsGoodIntegrator B X 𝓕 P) {τ : Ω → WithTop ι} {c : ℝ}
    (hY_bdd : ∀ t ω, ‖stoppedProcessBefore X τ t ω‖ ≤ c) :
    IsGoodIntegrator B (stoppedProcessBefore X τ) 𝓕 P := by
  classical
  intro T ε hε
  obtain ⟨C, hC, hC_good⟩ := hX_good.exists_nonneg T hε
  refine ⟨C + ‖B‖ * (2 * c), fun V hV ↦ ?_⟩
  set Y := stoppedProcessBefore X τ
  set G : Finset ι := insert T (insert ⊥ (V.value.support.image Prod.fst
    ∪ V.value.support.image Prod.snd))
  have hG : ∀ p ∈ V.value.support, p.1 ∈ G ∧ p.2 ∈ G := fun p hp ↦
    ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ hp))),
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hp)))⟩
  refine le_trans (measure_mono ?_) (measure_exists_le_norm_integral_le hX hC_good V hV hG)
  intro ω (hω : C + ‖B‖ * (2 * c) ≤ ‖(V ●[B] Y) T ω‖)
  have hc : 0 ≤ c := (norm_nonneg _).trans (hY_bdd T ω)
  have hBc : 0 ≤ ‖B‖ * (2 * c) := by positivity
  by_cases hTτ : (T : WithTop ι) < τ ω
  · -- before `τ`, `Y = X`
    refine ⟨T, Finset.mem_insert_self _ _, le_rfl, ?_⟩
    rw [V.integral_apply_congr_Iic (Y' := X) fun s hs ↦
      stoppedProcessBefore_of_lt ((WithTop.coe_le_coe.2 hs).trans_lt hTτ)] at hω
    linarith
  push Not at hTτ
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hTτ)
  have hrT : r ≤ T := WithTop.coe_le_coe.1 (hr ▸ hTτ)
  -- after `τ`, `Y` is constant
  have hY_const (t : ι) (ht : r ≤ t) : Y t ω = Y r ω := by
    simp only [Y]
    rw [stoppedProcessBefore_of_le hr.symm ht, stoppedProcessBefore_of_le hr.symm le_rfl]
  by_cases hA : ({g ∈ G | g < r}).Nonempty
  · -- the last point of the grid before `τ`
    set g := ({g ∈ G | g < r}).max' hA
    have hg := Finset.mem_filter.1 (({g ∈ G | g < r}).max'_mem hA)
    have hmax (g' : ι) (hg' : g' ∈ G) (hg'r : g' < r) : g' ≤ g :=
      Finset.le_max' _ g' (Finset.mem_filter.2 ⟨hg', hg'r⟩)
    have h_split : (V ●[B] Y) T ω
        = (V ●[B] Y) g ω + B (V (gridNext G g) ω) (Y (min (gridNext G g) T) ω - Y g ω) := by
      rw [← sub_eq_iff_eq_add', V.integral_apply_eq_sum_gridNext hG Y T ω,
        V.integral_apply_eq_sum_gridNext hG Y g ω, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single g]
      · simp only [min_eq_right (le_gridNext (G := G) (s := g)), min_self, sub_self, map_zero,
          sub_zero]
        rw [min_eq_left (hg.2.le.trans hrT)]
      · intro g' hg' hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : gridNext G g' ≤ g := gridNext_le hg.1 hlt
          rw [min_eq_left (h1.trans (hg.2.le.trans hrT)), min_eq_left (hlt.le.trans
            (hg.2.le.trans hrT)), min_eq_left h1, min_eq_left hlt.le, sub_self]
        · have hrg' : r ≤ g' := not_lt.1 fun h ↦ absurd (hmax g' hg' h) (not_le.2 hgt)
          rw [min_eq_right hgt.le, min_eq_right (hgt.le.trans le_gridNext), sub_self, map_zero,
            sub_zero, hY_const _ (le_min (hrg'.trans le_gridNext) hrT),
            hY_const _ (le_min hrg' hrT), sub_self, map_zero]
      · exact fun h ↦ absurd hg.1 h
    have h_eq_X : (V ●[B] Y) g ω = (V ●[B] X) g ω := V.integral_apply_congr_Iic fun s hs ↦
      stoppedProcessBefore_of_lt (by rw [← hr]; exact WithTop.coe_lt_coe.2 (hs.trans_lt hg.2))
    refine ⟨g, hg.1, hg.2.le.trans hrT, ?_⟩
    have h2 : ‖B (V (gridNext G g) ω) (Y (min (gridNext G g) T) ω - Y g ω)‖ ≤ ‖B‖ * (2 * c) := by
      have h3 : ‖Y (min (gridNext G g) T) ω - Y g ω‖ ≤ 2 * c :=
        (norm_sub_le _ _).trans (by linarith [hY_bdd (min (gridNext G g) T) ω, hY_bdd g ω])
      calc ‖B (V (gridNext G g) ω) (Y (min (gridNext G g) T) ω - Y g ω)‖
          ≤ ‖B‖ * ‖V (gridNext G g) ω‖ * ‖Y (min (gridNext G g) T) ω - Y g ω‖ :=
            B.le_opNorm₂ _ _
        _ ≤ ‖B‖ * 1 * (2 * c) := by gcongr; exact hV _ ω
        _ = ‖B‖ * (2 * c) := by ring
    rw [h_split, h_eq_X] at hω
    linarith [norm_add_le ((V ●[B] X) g ω)
      (B (V (gridNext G g) ω) (Y (min (gridNext G g) T) ω - Y g ω))]
  · -- no point of the grid before `τ`: `τ = ⊥` and `Y` is constant
    refine ⟨T, Finset.mem_insert_self _ _, le_rfl, ?_⟩
    have hr_bot : r = ⊥ := by
      by_contra h
      exact hA ⟨⊥, Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        bot_lt_iff_ne_bot.2 h⟩⟩
    have hY_zero : (V ●[B] Y) T ω = 0 := by
      rw [SimpleProcess.integral_apply_eq_sum]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [hY_const (min p.2 T) (hr_bot ▸ bot_le), hY_const (min p.1 T) (hr_bot ▸ bot_le), sub_self,
        map_zero]
    rw [hY_zero, norm_zero] at hω
    have : C ≤ 0 := by linarith
    exact this.trans (norm_nonneg _)

omit [TopologicalSpace ι] [OrderTopology ι] in
/-- A good integrator `X` remains a good integrator after subtracting a random variable. -/
lemma IsGoodIntegrator.sub_const (hX_good : IsGoodIntegrator B X 𝓕 P) (c : Ω → F) :
    IsGoodIntegrator B (fun t ω ↦ X t ω - c ω) 𝓕 P := fun t ε hε ↦ by
  obtain ⟨C, hC⟩ := hX_good t ε hε
  refine ⟨C, fun V hV ↦ ?_⟩
  simp_rw [V.integral_apply_sub_const]
  exact hC V hV

variable [CompleteSpace F] [SecondCountableTopology ι] [TopologicalSpace.PseudoMetrizableSpace ι]
  [IsFiniteMeasure P] [𝓕.IsRightContinuous]

/-- **Localization for semimartingales**: an adapted càdlàg process `X` vanishing at `⊥` such that
for every time `T` and `δ > 0` there is a stopping time `σ`, with `σ ≤ T` with probability at most
`δ`, such that `X^σ` is a semimartingale, is a semimartingale. -/
theorem isSemimartingale_of_forall_exists_isStoppingTime [𝓕.IsComplete P]
    (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (hX_bot : X ⊥ = 0)
    (h : ∀ T : ι, ∀ δ : ℝ≥0∞, 0 < δ → ∃ σ : Ω → WithTop ι, IsStoppingTime 𝓕 σ ∧
      P {ω | σ ω ≤ T} ≤ δ ∧ IsSemimartingale (stoppedProcess X σ) 𝓕 P) :
    IsSemimartingale X 𝓕 P := by
  obtain ⟨T, -, hT_tendsto⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  choose σ hσ hσP hσX using fun k : ℕ ↦
    h (T k) ((2 : ℝ≥0∞)⁻¹ ^ k) (ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) k)
  -- Borel–Cantelli: almost surely, eventually `T k < σ k`
  have h_sum : ∑' k, P {ω | σ k ω ≤ T k} ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hσP)
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  have h_pre : IsPreLocalizingSequence 𝓕 σ P := by
    refine ⟨hσ, ?_⟩
    filter_upwards [ae_eventually_notMem h_sum] with ω hω
    refine (WithTop.tendsto_nhds_top_iff _).2 fun i ↦ ?_
    filter_upwards [hω, (Filter.tendsto_atTop.1 hT_tendsto) i] with k hk hik
    have hk' : (T k : WithTop ι) < σ k ω := not_le.1 hk
    exact (WithTop.coe_le_coe.2 hik).trans_lt hk'
  refine isSemimartingale_of_locally hX hX_cadlag
    (isStable_isSemimartingale.locally_of_isPreLocalizingSequence' h_pre fun n ↦ ?_)
  rw [← stoppedProcess_eq_stopIndicator_of_bot_eq_zero hX_bot]
  exact hσX n


end General

section Hilbert

variable {ι Ω H : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [𝓕.IsComplete P] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {X : ι → Ω → H}

/-- **The Bichteler–Dellacherie theorem, for processes vanishing at `⊥`.** -/
theorem IsGoodIntegrator.isSemimartingale_eval_of_bot_eq_zero (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (hX_good : IsGoodIntegrator (.id ℝ (H →L[ℝ] ℝ)) X 𝓕 P)
    (hX_bot : X ⊥ = 0) :
    IsSemimartingale X 𝓕 P := by
  refine isSemimartingale_of_forall_exists_isStoppingTime hX hX_cadlag hX_bot fun T δ hδ ↦ ?_
  -- the first times at which `|X|` reaches `n`
  set A : ι → Ω → ℝ := fun t ω ↦ ‖X t ω‖
  have hA_adapted : StronglyAdapted 𝓕 A := fun t ↦ (hX t).norm
  have hA_cadlag (ω : Ω) : IsCadlag (A · ω) := (hX_cadlag ω).norm
  have hτ_loc : IsLocalizingSequence 𝓕 (fun n : ℕ ↦ leastGE A n) P :=
    isLocalizingSequence_leastGE 𝓕 hA_adapted hA_cadlag
  set τ : ℕ → Ω → WithTop ι := fun n ↦ leastGE A n
  have hτ (n : ℕ) : IsStoppingTime 𝓕 (τ n) := hτ_loc.isStoppingTime n
  -- `P{τ n ≤ T} → 0`
  have h_anti : Antitone fun n ↦ {ω | τ n ω ≤ T} := fun m n hmn ω (hω : τ n ω ≤ T) ↦
    (Function.hittingAfter_set_antitone (A · ω) ⊥
      (Set.Ici_subset_Ici.2 (Nat.cast_le.2 hmn))).trans hω
  have h_meas (n : ℕ) : MeasurableSet {ω | τ n ω ≤ T} := 𝓕.le T _ (hτ n T)
  have h_lim : Tendsto (fun n ↦ P {ω | τ n ω ≤ T}) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (fun n ↦ (h_meas n).nullMeasurableSet) h_anti
      ⟨0, measure_ne_top P _⟩
    have h_zero : P (⋂ n, {ω | τ n ω ≤ T}) = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hτ_loc.tendsto_top)
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢
      intro h_tendsto
      obtain ⟨n, hn⟩ := ((WithTop.tendsto_nhds_top_iff _).1 h_tendsto T).exists
      exact absurd (hω n) (not_le.2 hn)
    rwa [h_zero] at h
  obtain ⟨n, hn⟩ : ∃ n, P {ω | τ n ω ≤ T} ≤ δ / 2 :=
    (ENNReal.tendsto_nhds_zero.1 h_lim _ (ENNReal.half_pos hδ.ne')).exists
  -- `X` stopped strictly before `τ n` is bounded by `n`
  set Y := stoppedProcessBefore X (τ n)
  have hY_bdd (t : ι) (ω : Ω) : ‖Y t ω‖ ≤ n := by
    refine norm_stoppedProcessBefore_le (hX_cadlag ω) (by simp [hX_bot]) (Nat.cast_nonneg n)
      (fun s hs ↦ ?_) t
    have h := Function.notMem_of_lt_hittingAfter (f := (A · ω)) (A := Set.Ici ((n : ℕ) : ℝ))
      bot_le hs
    simp only [Set.mem_Ici, not_le, A] at h
    exact h.le
  have hY_adapted : StronglyAdapted 𝓕 Y := by
    have h_stop : StronglyAdapted 𝓕 (MeasureTheory.stoppedProcess X (τ n)) :=
      (hX.isStronglyProgressive_of_rightContinuous fun ω ↦
        (hX_cadlag ω).isRightContinuous).stronglyAdapted_stoppedProcess (hτ n)
    have h_jump : StronglyAdapted 𝓕 (singleJump (τ n) (jumpAt X (τ n))) :=
      stronglyAdapted_singleJump (hτ n) (hX.stronglyMeasurable_jumpAt P hX_cadlag (hτ n))
    exact fun t ↦ (h_stop t).sub (h_jump t)
  have hY_cadlag (ω : Ω) : IsCadlag (Y · ω) := isCadlag_stoppedProcessBefore (hX_cadlag ω)
  have hY_good : IsGoodIntegrator (.id ℝ (H →L[ℝ] ℝ)) Y 𝓕 P :=
    isGoodIntegrator_stoppedProcessBefore hX hX_good hY_bdd
  -- a time `T' ≥ T` and a cap `θ > T` with `min t θ = min t T'`
  obtain ⟨T', θ, hTT', hθT, hθ⟩ : ∃ (T' : ι) (θ : WithTop ι), T ≤ T' ∧ (T : WithTop ι) < θ ∧
      ∀ t : ι, min (t : WithTop ι) θ = ((min t T' : ι) : WithTop ι) := by
    by_cases h_max : ∃ m : ι, IsMax m
    · obtain ⟨m, hm⟩ := h_max
      have hle (x : ι) : x ≤ m := (le_total x m).elim id fun h ↦ (hm h).trans le_rfl
      exact ⟨m, ⊤, hle T, WithTop.coe_lt_top T, fun t ↦ by simp [min_eq_left (hle t)]⟩
    · push Not at h_max
      obtain ⟨T', hT'⟩ := not_isMax_iff.1 (h_max T)
      exact ⟨T', T', hT'.le, WithTop.coe_lt_coe.2 hT', fun t ↦ by rw [WithTop.coe_min]⟩
  -- the bounded good integrator is locally a quasimartingale
  have hε : 0 < δ / 2 / 6 := ENNReal.div_pos_iff.2 ⟨(ENNReal.half_pos hδ.ne').ne', by simp⟩
  obtain ⟨ρ, hρ, hρP, hρQ⟩ := exists_isStoppingTime_isQuasimartingale hY_adapted hY_bdd
    (fun ω ↦ (hY_cadlag ω).isRightContinuous) hY_good T' hε
  rw [ENNReal.mul_div_cancel (by norm_num) (by simp)] at hρP
  set Q : ι → Ω → H := fun t ω ↦ MeasureTheory.stoppedProcess Y ρ (min t T') ω
  have hθ_st : IsStoppingTime 𝓕 (fun _ : Ω ↦ θ) := fun i ↦ by
    by_cases h : θ ≤ i <;> simp [h]
  set ρθ : Ω → WithTop ι := fun ω ↦ min (ρ ω) θ
  have hρθ : IsStoppingTime 𝓕 ρθ := hρ.min hθ_st
  have hQ_eq : Q = MeasureTheory.stoppedProcess Y ρθ := by
    ext t ω
    simp only [Q, ρθ, MeasureTheory.stoppedProcess]
    rw [← hθ t, min_assoc, min_comm θ (ρ ω)]
  have hQ_cadlag (ω : Ω) : IsCadlag (Q · ω) := by
    rw [hQ_eq]
    exact (hY_cadlag ω).stoppedProcess ρθ
  have hQ_semi : IsSemimartingale Q 𝓕 P := hρQ.isSemimartingale hQ_cadlag
  set J := singleJump (τ n) (jumpAt X (τ n))
  have hJ_semi : IsSemimartingale J 𝓕 P :=
    (hasFiniteVariation_singleJump _ _).isSemimartingale
      (stronglyAdapted_singleJump (hτ n) (hX.stronglyMeasurable_jumpAt P hX_cadlag (hτ n)))
  refine ⟨ρθ ⊓ τ n, hρθ.min (hτ n), ?_, ?_⟩
  · calc P {ω | (ρθ ⊓ τ n) ω ≤ T} ≤ P ({ω | ρ ω ≤ T'} ∪ {ω | τ n ω ≤ T}) := by
          refine measure_mono fun ω (hω : (ρθ ⊓ τ n) ω ≤ T) ↦ ?_
          rw [Pi.inf_apply] at hω
          rcases min_le_iff.1 hω with h | h
          · rcases min_le_iff.1 h with h' | h'
            · exact Or.inl (h'.trans (WithTop.coe_le_coe.2 hTT'))
            · exact absurd h' (not_le.2 hθT)
          · exact Or.inr h
      _ ≤ δ / 2 + δ / 2 := (measure_union_le _ _).trans (add_le_add hρP hn)
      _ = δ := ENNReal.add_halves δ
  · have h_eq : MeasureTheory.stoppedProcess X (ρθ ⊓ τ n)
        = Q + MeasureTheory.stoppedProcess J ρθ := by
      rw [hQ_eq, ← stoppedProcess_stoppedProcess]
      ext t ω
      simp only [Y, stoppedProcessBefore, Pi.add_apply, MeasureTheory.stoppedProcess, Pi.sub_apply]
      abel
    rw [h_eq]
    exact hQ_semi.add (hJ_semi.stoppedProcess hρθ)


/-- **The Bichteler–Dellacherie theorem**: an adapted càdlàg process with values in a separable
Hilbert space `H`, which is a good integrator for the simple processes with values in the dual of
`H`, is a semimartingale. -/
theorem IsGoodIntegrator.isSemimartingale_eval (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (hX_good : IsGoodIntegrator (.id ℝ (H →L[ℝ] ℝ)) X 𝓕 P) :
    IsSemimartingale X 𝓕 P := by
  set X₀ : ι → Ω → H := fun t ω ↦ X t ω - X ⊥ ω
  have hX₀ : IsSemimartingale X₀ 𝓕 P :=
    (hX_good.sub_const (X ⊥)).isSemimartingale_eval_of_bot_eq_zero
      (fun t ↦ (hX t).sub ((hX ⊥).mono (𝓕.mono bot_le)))
      (fun ω ↦ (hX_cadlag ω).sub IsCadlag.const) (by ext ω; simp [X₀])
  have hB : IsSemimartingale (fun _ ↦ X ⊥) 𝓕 P :=
    (hasFiniteVariation_const_fun (X ⊥)).isSemimartingale fun _ ↦ (hX ⊥).mono (𝓕.mono bot_le)
  have h_eq : X = X₀ + fun _ ↦ X ⊥ := by
    ext t ω
    simp [X₀]
  rw [h_eq]
  exact hX₀.add hB

end Hilbert

section Control

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ} {A : ι → Ω → ℝ}

/-- The integral of `1` against `dA` on `(⊥, t]` is finite, for `A` with monotone right-continuous
paths. -/
lemma lintegral_one_Ioc_ne_top (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (ω : Ω) (t : ι) :
    ∫⁻ s in Set.Ioc ⊥ t, ‖(fun (_ : ι) (_ : Ω) ↦ (1 : ℝ)) s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞ := by
  simp only [eNorm_one, one_pow, setLIntegral_one]
  rw [stieltjesMeasureOfMono_Ioc (hA_mono ω) (hA_rc ω)]
  exact ENNReal.ofReal_ne_top

/-- **A process with a control process is a good integrator**: before the first time `σ_k` at
which the control process reaches `k`, the elementary integrals of the simple processes bounded by
`1` are bounded in `L²` by `k`, and `P(σ_k ≤ t) → 0`. -/
theorem IsControlProcess.isGoodIntegrator [IsFiniteMeasure P] {B : E →L[ℝ] F →L[ℝ] G}
    {X : ι → Ω → F} (hA : IsControlProcess B X A 𝓕 P) (hX : ∀ t, StronglyMeasurable (X t)) :
    IsGoodIntegrator B X 𝓕 P := by
  intro t ε hε
  set σ : ℕ → Ω → WithTop ι := fun k ↦ controlTime A (fun (_ : ι) (_ : Ω) ↦ (1 : ℝ)) k
  have h1 := lintegral_one_Ioc_ne_top hA.monotone hA.isRightContinuous
  have hσ (k : ℕ) : IsStoppingTime 𝓕 (σ k) := isStoppingTime_controlTime hA.adapted hA.monotone
    hA.isRightContinuous (isStronglyProgressive_const _ _) h1 k
  -- `P{σ k ≤ t} → 0`
  have h_anti : Antitone fun k ↦ {ω | σ k ω ≤ t} := fun k l hkl ω (hω : σ l ω ≤ t) ↦
    (monotone_controlTime A _ ω hkl).trans hω
  have h_lim : Tendsto (fun k ↦ P {ω | σ k ω ≤ t}) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (fun k ↦ (𝓕.le t _ (hσ k t)).nullMeasurableSet) h_anti
      ⟨0, measure_ne_top P _⟩
    have h_empty : (⋂ k, {ω | σ k ω ≤ t}) = ∅ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_forall, not_le]
      exact (eventually_lt_controlTime hA.monotone hA.isRightContinuous h1 ω t).exists
    rwa [h_empty, measure_empty] at h
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.1 h_lim _ hε2).exists
  -- the constant `C`, with `k² P(Ω) ≤ (ε / 2) C²`
  set M : ℝ≥0∞ := (k : ℝ≥0∞) ^ 2 * P Set.univ
  have hM : M ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top k))
    (measure_ne_top P _)
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hM hε2.ne')
  set C : ℝ := N + 1
  have hC_pos : 0 < C := by positivity
  have hC2_ne : ENNReal.ofReal C ^ 2 ≠ 0 := pow_ne_zero 2 (ENNReal.ofReal_pos.2 hC_pos).ne'
  have hC2_top : ENNReal.ofReal C ^ 2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hC : M ≤ ε / 2 * ENNReal.ofReal C ^ 2 := by
    have hNC : (N : ℝ≥0∞) ≤ ENNReal.ofReal C ^ 2 := by
      rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_pow hC_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    rw [mul_comm]
    exact (ENNReal.div_le_iff_le_mul (Or.inl hε2.ne') (Or.inr hC2_ne)).1 (hN.le.trans hNC)
  refine ⟨C, fun V hV ↦ ?_⟩
  -- the squared integral at time `t`, on the event `t < σ k`
  set S : Set Ω := {ω | (t : WithTop ι) < σ k ω}
  set F : Ω → ℝ≥0∞ := S.indicator fun ω ↦ ‖(V ●[B] X) t ω‖ₑ ^ 2
  have hS : MeasurableSet S := by
    have h := (hσ k t).compl
    simp only [Set.compl_ofPred, not_le] at h
    exact 𝓕.le t _ h
  have hF_meas : Measurable F :=
    ((V.stronglyMeasurable_integral hX t).eNorm.pow_const 2).indicator hS
  have hF_int : ∫⁻ ω, F ω ∂P ≤ M := by
    refine le_trans (lintegral_mono fun ω ↦ ?_) ((hA.lintegral_iSup_le V (hσ k)).trans
      (le_trans (controlNormSq_mono_process (W := fun (_ : ι) (_ : Ω) ↦ (1 : ℝ)) fun s ω ↦ ?_)
      controlNormSq_controlTime_le))
    · by_cases h : (t : WithTop ι) < σ k ω
      · simp only [F, Set.indicator_of_mem (show ω ∈ S from h)]
        exact le_iSup₂ (f := fun (s : ι) (_ : (s : WithTop ι) < σ k ω) ↦
          ‖(V ●[B] X) s ω‖ₑ ^ 2) t h
      · simp only [F, Set.indicator_of_notMem (show ω ∉ S from h)]
        exact zero_le
    · rw [eNorm_one, ← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hV s ω)
  have h_sub : {ω | C ≤ ‖(V ●[B] X) t ω‖} ⊆ {ω | σ k ω ≤ t} ∪ {ω | ENNReal.ofReal C ^ 2 ≤ F ω} := by
    intro ω (hω : C ≤ ‖(V ●[B] X) t ω‖)
    by_cases h : σ k ω ≤ t
    · exact Or.inl h
    · right
      change ENNReal.ofReal C ^ 2 ≤ F ω
      simp only [F, Set.indicator_of_mem (show ω ∈ S from not_le.1 h)]
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hω
  calc P {ω | C ≤ ‖(V ●[B] X) t ω‖}
      ≤ P {ω | σ k ω ≤ t} + P {ω | ENNReal.ofReal C ^ 2 ≤ F ω} :=
        (measure_mono h_sub).trans (measure_union_le _ _)
    _ ≤ ε / 2 + ε / 2 := by
        refine add_le_add hk ((meas_ge_le_lintegral_div hF_meas.aemeasurable hC2_ne
          hC2_top).trans ?_)
        exact ENNReal.div_le_of_le_mul (hF_int.trans hC)
    _ = ε := ENNReal.add_halves ε

end Control

section Semimartingale

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ι → Ω → F}

/-- **Semimartingales are good integrators**, for every bilinear map: a semimartingale has a
control process (`IsSemimartingale.exists_isControlProcess`), hence is a good integrator
(`IsControlProcess.isGoodIntegrator`). -/
theorem IsSemimartingale.isGoodIntegrator (hX : IsSemimartingale X 𝓕 P)
    (B : E →L[ℝ] F →L[ℝ] G) : IsGoodIntegrator B X 𝓕 P :=
  (hX.exists_isControlProcess B).choose_spec.isGoodIntegrator hX.stronglyMeasurable

end Semimartingale

section Characterization

variable {ι Ω H : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]
  [𝓕.IsComplete P]

/-- **The Bichteler–Dellacherie theorem**: an adapted càdlàg process with values in a separable
Hilbert space `H` is a semimartingale if and only if it is a good integrator for the simple
processes with values in the dual of `H`, that is if the elementary integrals at each time of the
simple processes with values in the unit ball of the dual are bounded in probability. -/
theorem isSemimartingale_iff_isGoodIntegrator_eval [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {X : ι → Ω → H}
    (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P ↔ IsGoodIntegrator (.id ℝ (H →L[ℝ] ℝ)) X 𝓕 P :=
  ⟨fun h ↦ h.isGoodIntegrator _, IsGoodIntegrator.isSemimartingale_eval hX hX_cadlag⟩

lemma _root_.ContinuousLinearMap.mul_comp_apply_one :
    (ContinuousLinearMap.mul ℝ ℝ).comp (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
      = .id ℝ (ℝ →L[ℝ] ℝ) :=
  ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext_ring (by simp)

lemma _root_.ContinuousLinearMap.norm_apply_one_le :
    ‖ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa using v.le_opNorm (1 : ℝ)

/-- **The Bichteler–Dellacherie theorem**: a real adapted càdlàg good integrator is a
semimartingale. -/
theorem IsGoodIntegrator.isSemimartingale {X : ι → Ω → ℝ} (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    (hX_good : IsGoodIntegrator (ContinuousLinearMap.mul ℝ ℝ) X 𝓕 P) :
    IsSemimartingale X 𝓕 P := by
  have h := hX_good.comp_left _ ContinuousLinearMap.norm_apply_one_le
  rw [ContinuousLinearMap.mul_comp_apply_one] at h
  exact h.isSemimartingale_eval hX hX_cadlag

/-- **The Bichteler–Dellacherie theorem**: a real adapted càdlàg process is a semimartingale if and
only if it is a good integrator, that is if the elementary integrals at each time of the simple
processes bounded by `1` are bounded in probability. -/
theorem isSemimartingale_iff_isGoodIntegrator {X : ι → Ω → ℝ} (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P ↔ IsGoodIntegrator (ContinuousLinearMap.mul ℝ ℝ) X 𝓕 P :=
  ⟨fun h ↦ h.isGoodIntegrator _, IsGoodIntegrator.isSemimartingale hX hX_cadlag⟩

end Characterization

end ProbabilityTheory

section Examples

open ProbabilityTheory MeasureTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

example {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → ℝ}
    (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P ↔ IsGoodIntegrator (ContinuousLinearMap.mul ℝ ℝ) X 𝓕 P :=
  isSemimartingale_iff_isGoodIntegrator hX hX_cadlag

example {𝓕 : Filtration ℕ mΩ} [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℕ → Ω → ℝ}
    (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P ↔ IsGoodIntegrator (ContinuousLinearMap.mul ℝ ℝ) X 𝓕 P :=
  isSemimartingale_iff_isGoodIntegrator hX hX_cadlag

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous]
    [𝓕.IsComplete P] {X : ℝ≥0 → Ω → H} (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingale X 𝓕 P ↔ IsGoodIntegrator (.id ℝ (H →L[ℝ] ℝ)) X 𝓕 P :=
  isSemimartingale_iff_isGoodIntegrator_eval hX hX_cadlag

end Examples
