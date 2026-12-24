/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Thomas Zhu, Anoop R. Menon, Raphael Coelho
-/
module

public import BrownianMotion.Auxiliary.Martingale
public import BrownianMotion.StochasticIntegral.Cadlag
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Probability.Martingale.OptionalStopping

/-! # Doob's Lᵖ inequality

-/

@[expose] public section

open MeasureTheory Filter Finset Function TopologicalSpace
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {ι Ω E : Type*} [LinearOrder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → E} {𝓕 : Filtration ι mΩ}
  {Y : ι → Ω → ℝ} [IsFiniteMeasure P]

section LpMaximal

open Set intervalIntegral

variable {M Z : Ω → ℝ≥0∞}

/-- The inequality `ε * P.real S ≤ ∫ ω in S, f ω ∂P` for a nonnegative integrable `f`, rewritten
in `ℝ≥0∞`. -/
lemma coe_mul_measure_le_setLIntegral_ofReal {f : Ω → ℝ} {S : Set Ω} {ε : ℝ≥0}
    (hf : Integrable f P) (hf0 : 0 ≤ f) (h : ε * P.real S ≤ ∫ ω in S, f ω ∂P) :
    ε * P S ≤ ∫⁻ ω in S, ENNReal.ofReal (f ω) ∂P := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf.restrict (.of_forall hf0)]
  calc
    (ε : ℝ≥0∞) * P S = .ofReal (ε * P.real S) := by
        rw [ENNReal.ofReal_mul ε.coe_nonneg, ENNReal.ofReal_coe_nnreal, Measure.real,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal h

/-- The case of `lintegral_rpow_le_of_meas_le_lintegral` where `M` is bounded. -/
private lemma lintegral_rpow_le_of_meas_le_lintegral_of_le {K : ℝ≥0} (hMK : ∀ ω, M ω ≤ K)
    (hM : Measurable M) (hZ : AEMeasurable Z P)
    (h : ∀ ε : ℝ≥0, ε * P {ω | ε ≤ M ω} ≤ ∫⁻ ω in {ω | ε ≤ M ω}, Z ω ∂P)
    {p : ℝ} (hp : 1 < p) :
    ∫⁻ ω, M ω ^ p ∂P ≤ ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ ω, Z ω ^ p ∂P := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  let f ω := (M ω).toReal
  have hf : Measurable f := hM.ennreal_toReal
  have hMf ω : M ω = .ofReal (f ω) :=
    (ENNReal.ofReal_toReal ((hMK ω).trans_lt ENNReal.coe_lt_top).ne).symm
  have hset (t : ℝ) : {ω | t ≤ f ω} = {ω | ENNReal.ofReal t ≤ M ω} := by
    ext ω
    exact (ENNReal.ofReal_le_iff_le_toReal ((hMK ω).trans_lt ENNReal.coe_lt_top).ne).symm
  have hpow (q : ℝ) (hq : 0 ≤ q) ω : M ω ^ q = .ofReal (f ω ^ q) := by
    rw [hMf ω, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq]
  have hA : ∫⁻ ω, M ω ^ p ∂P = ENNReal.ofReal p *
      ∫⁻ t in Ioi 0, P {ω | t ≤ f ω} * ENNReal.ofReal (t ^ (p - 1)) := by
    simp_rw [hpow p hp0.le]
    exact lintegral_rpow_eq_lintegral_meas_le_mul P (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      hf.aemeasurable hp0
  have hfin : ∫⁻ ω, M ω ^ p ∂P < ∞ :=
    calc
      ∫⁻ ω, M ω ^ p ∂P ≤ ∫⁻ _, (K : ℝ≥0∞) ^ p ∂P :=
          lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (hMK ω) hp0.le
      _ < ∞ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.coe_ne_top)
          (measure_lt_top _ _)
  have hB : ∫⁻ ω, M ω ^ p ∂P ≤
      ENNReal.ofReal (p / (p - 1)) * ∫⁻ ω, Z ω * M ω ^ (p - 1) ∂P := by
    have hmain (t : ℝ) (ht : 0 < t) : P {ω | t ≤ f ω} * ENNReal.ofReal (t ^ (p - 1)) ≤
        P.withDensity Z {ω | t ≤ f ω} * ENNReal.ofReal (t ^ (p - 2)) := by
      have : t ^ (p - 1) = t ^ (p - 2) * t := by
        rw [← Real.rpow_add_one ht.ne']; ring_nf
      rw [this, ENNReal.ofReal_mul (by positivity), withDensity_apply _
        (measurableSet_le measurable_const hf), hset]
      calc
        _ = (ENNReal.ofReal t * P {ω | ENNReal.ofReal t ≤ M ω}) *
            ENNReal.ofReal (t ^ (p - 2)) := by ring
        _ ≤ _ := mul_le_mul_left (h t.toNNReal) _
    have hint (x : ℝ) : ∫ t in 0..x, t ^ (p - 2) = x ^ (p - 1) / (p - 1) := by
      rw [integral_rpow (Or.inl (by linarith))]
      simp [show p - 2 + 1 = p - 1 by ring, Real.zero_rpow hp1.ne']
    calc
      ∫⁻ ω, M ω ^ p ∂P
      _ = ENNReal.ofReal p * ∫⁻ t in Ioi 0, P {ω | t ≤ f ω} * ENNReal.ofReal (t ^ (p - 1)) := hA
      _ ≤ ENNReal.ofReal p *
          ∫⁻ t in Ioi 0, P.withDensity Z {ω | t ≤ f ω} * ENNReal.ofReal (t ^ (p - 2)) :=
        mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi hmain) _
      _ = ENNReal.ofReal p *
          ∫⁻ ω, ENNReal.ofReal (∫ t in 0..f ω, t ^ (p - 2)) ∂P.withDensity Z := by
        rw [lintegral_comp_eq_lintegral_meas_le_mul _ (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
          hf.aemeasurable (fun t _ ↦ intervalIntegral.intervalIntegrable_rpow' (by linarith))
          ((ae_restrict_iff' measurableSet_Ioi).2
            (.of_forall fun t ht ↦ Real.rpow_nonneg ht.le _))]
      _ = ∫⁻ ω, ENNReal.ofReal (p / (p - 1)) * (Z ω * M ω ^ (p - 1)) ∂P := by
        simp_rw [hint]
        rw [lintegral_withDensity_eq_lintegral_mul₀ hZ
          (((hf.pow_const _).div_const _).ennreal_ofReal).aemeasurable,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ω ↦ ?_
        have : ENNReal.ofReal p * ENNReal.ofReal (f ω ^ (p - 1) / (p - 1)) =
            ENNReal.ofReal (p / (p - 1)) * ENNReal.ofReal (f ω ^ (p - 1)) := by
          rw [← ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_mul (div_nonneg hp0.le hp1.le)]
          congr 1
          ring
        rw [hpow _ hp1.le, Pi.mul_apply, mul_left_comm, this]
        ring
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hq : p.HolderConjugate (p / (p - 1)) := .conjExponent hp
  have hH : ∫⁻ ω, Z ω * M ω ^ (p - 1) ∂P ≤
      (∫⁻ ω, Z ω ^ p ∂P) ^ (1 / p) * (∫⁻ ω, M ω ^ p ∂P) ^ (1 / (p / (p - 1))) := by
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq P hq hZ (hM.pow_const _).aemeasurable).trans_eq ?_
    simp_rw [← ENNReal.rpow_mul, show (p - 1) * (p / (p - 1)) = p by field_simp]
  set A := ∫⁻ ω, M ω ^ p ∂P
  set B := ∫⁻ ω, Z ω ^ p ∂P
  rcases eq_or_ne A 0 with hA0 | hA0
  · simp [hA0]
  have hAq : A ^ (1 / (p / (p - 1))) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 hA0) hfin.ne).ne'
  have hsplit : A ^ (1 / p) * A ^ (1 / (p / (p - 1))) = A := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
      show 1 / p + 1 / (p / (p - 1)) = 1 by simpa [one_div] using hq.inv_add_inv_eq_one,
      ENNReal.rpow_one]
  rw [← ENNReal.rpow_le_rpow_iff (one_div_pos.2 hp0),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
  refine (ENNReal.mul_le_mul_iff_left hAq
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin.ne)).1 ?_
  calc
    A ^ (1 / p) * A ^ (1 / (p / (p - 1))) = A := hsplit
    _ ≤ _ := hB.trans (mul_le_mul_right hH _)
    _ = _ := by ring

/-- If `ε * P {ε ≤ M} ≤ ∫⁻ ω in {ε ≤ M}, Z ω ∂P` for every `ε`, as in Doob's maximal inequality,
then `∫⁻ M ^ p ≤ (p / (p - 1)) ^ p * ∫⁻ Z ^ p` for `1 < p`. -/
lemma lintegral_rpow_le_of_meas_le_lintegral (hM : Measurable M) (hZ : AEMeasurable Z P)
    (h : ∀ ε : ℝ≥0, ε * P {ω | ε ≤ M ω} ≤ ∫⁻ ω in {ω | ε ≤ M ω}, Z ω ∂P)
    {p : ℝ} (hp : 1 < p) :
    ∫⁻ ω, M ω ^ p ∂P ≤ ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ ω, Z ω ^ p ∂P := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hM' (n : ℕ) : Measurable fun ω ↦ min (M ω) n := hM.min measurable_const
  have hlim (ω : Ω) : M ω ^ p = ⨆ n : ℕ, min (M ω) n ^ p := by
    rw [← ENNReal.iSup_rpow_of_pos hp0, ← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  simp_rw [hlim]
  rw [lintegral_iSup (fun n ↦ (hM' n).pow_const p) fun m n hmn ω ↦
    ENNReal.rpow_le_rpow (min_le_min_left _ (by exact_mod_cast hmn)) hp0.le]
  refine iSup_le fun n ↦ lintegral_rpow_le_of_meas_le_lintegral_of_le (K := n)
    (fun ω ↦ by simp) (hM' n) hZ (fun ε ↦ ?_) hp
  by_cases hε : (ε : ℝ≥0∞) ≤ n
  · simpa [le_min_iff, hε] using h ε
  · simp [le_min_iff, hε]

end LpMaximal

section Countable

-- TODO: Mathlib version uses `ε • (P ...) ≤ ENNReal.ofReal (∫ ω in ..., ... ∂P)`
-- which should be changed to `ε • (P.real ...) ≤ ∫ ω in ..., ... ∂P`,
-- using the more recent `Measure.real` API as follows:
lemma maximal_ineq' {𝓕 : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ} (hsub : Submartingale f 𝓕 P)
    (hnonneg : 0 ≤ f) (ε : ℝ≥0) (n : ℕ) :
    ε • P.real {ω | (ε : ℝ) ≤ (range (n + 1)).sup' nonempty_range_add_one fun k => f k ω} ≤
    ∫ ω in {ω | (ε : ℝ) ≤ (range (n + 1)).sup' nonempty_range_add_one fun k => f k ω},
      f n ω ∂P := by
  calc
    _ = (ε * P {ω | (ε : ℝ) ≤ (range (n + 1)).sup' nonempty_range_add_one fun k => f k ω}).toReal :=
      (ENNReal.toReal_smul ..).symm
    _ ≤ _ := by
      apply ENNReal.toReal_le_of_le_ofReal (integral_nonneg (hnonneg n))
      exact maximal_ineq hsub hnonneg n

-- NB: This might be shortended, if the mathlib result is generalized to
-- a more general discrete index space.
/-- Auxiliary lemma for `maximal_ineq_countable` where the index set is a Finset. -/
lemma maximal_ineq_finset (hsub : Submartingale Y 𝓕 P) (hnonneg : 0 ≤ Y) (ε : ℝ≥0) {n : ι}
    {J : Finset ι} (hJn : ∀ i ∈ J, i ≤ n) (hnJ : n ∈ J) :
    ε • P.real {ω | (ε : ℝ) ≤ J.sup' ⟨n, hnJ⟩ fun i ↦ Y i ω} ≤
     ∫ ω in {ω | (ε : ℝ) ≤ J.sup' ⟨n, hnJ⟩ fun i ↦ Y i ω}, Y n ω ∂P := by
  -- Convert to ℕ-indexed submartingale defined by (Y(j₁), ⋯, Y(jₘ), Y(n), Y(n), ⋯)
  -- where J = {j₁, ⋯, jₘ, n}, and j₁ < ⋯ < jₘ = n
  classical
  let toι (k : ℕ) : ι := if hn : k < #J then J.orderEmbOfFin rfl ⟨k, hn⟩ else n
  have toι_mono : Monotone toι := fun k l hkl ↦ by
    unfold toι
    split_ifs with hk hl hl
    exacts [(J.orderEmbOfFin rfl).monotone hkl, hJn _ (orderEmbOfFin_mem ..), by omega, le_refl _]
  have hcongr (ω : Ω) : J.sup' ⟨n, hnJ⟩ (fun i ↦ Y i ω) =
      (range (#J + 1)).sup' nonempty_range_add_one fun k ↦ Y (toι k) ω := by
    unfold toι
    apply le_antisymm
    · refine sup'_le _ _ fun i hi ↦ ?_
      refine le_sup'_of_le _ (b := ((J.orderIsoOfFin rfl).symm ⟨i, hi⟩ : ℕ)) ?_ ?_
      · simp
      · simp [orderEmbOfFin]
    · refine sup'_le _ _ fun k hk ↦ ?_
      apply le_sup' fun i ↦ Y i ω
      split_ifs
      exacts [orderEmbOfFin_mem .., hnJ]
  calc
    _ = ε • P.real
        {ω | (ε : ℝ) ≤ (range (#J + 1)).sup' nonempty_range_add_one fun k ↦ Y (toι k) ω} := by
      simp_rw [hcongr]
    _ ≤ ∫ ω in {ω | (ε : ℝ) ≤ (range (#J + 1)).sup' nonempty_range_add_one fun k ↦ Y (toι k) ω},
        Y n ω ∂P := by
      convert maximal_ineq' (hsub.indexComap toι_mono) (fun _ ↦ hnonneg _) ε #J
      · rfl
      · rfl
      · simp [toι]
    _ = _ := by
      congr! with ω
      simp_rw [hcongr]

variable [Countable ι]

lemma _root_.tendsto_inv_add_atTop_nhds_zero_nat {𝕜 : Type*} [DivisionSemiring 𝕜] [CharZero 𝕜]
    [TopologicalSpace 𝕜] [ContinuousSMul ℚ≥0 𝕜] :
    Tendsto (fun n : ℕ ↦ ((n : 𝕜) + 1)⁻¹) atTop (𝓝 0) :=
  by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := 𝕜)

lemma maximal_ineq_countable_ennreal (hsub : Submartingale Y 𝓕 P) (hnonneg : 0 ≤ Y) (ε : ℝ≥0)
    (n : ι) :
    ε • P.real {ω | (ε : ℝ≥0∞) ≤ ⨆ i ≤ n, ENNReal.ofReal (Y i ω)} ≤
      ∫ ω in {ω | (ε : ℝ≥0∞) ≤ ⨆ i ≤ n, ENNReal.ofReal (Y i ω)}, Y n ω ∂P := by
  let supY (ω : Ω) := ⨆ i ≤ n, ENNReal.ofReal (Y i ω)
  -- WLOG `ε > 0`
  rcases eq_or_ne ε 0 with rfl | hε0
  · simpa using integral_nonneg (hnonneg n)
  -- Construct an increasing sequence `J k` of finite sets with union `(-∞, n]`
  have : Nonempty ι := ⟨n⟩
  obtain ⟨f : ℕ → ι, hf⟩ := exists_surjective_nat ι
  let J (k : ℕ) : Finset ι := insert n ((range k).image f |>.filter (· ≤ n))
  have hJn (k) : ∀ i ∈ J k, i ≤ n := by simp [J]
  have hnJ (k) : n ∈ J k := by simp [J]
  have hJne (k) : (J k).Nonempty := Finset.insert_nonempty ..
  have hJmono {k l : ℕ} (hkl : k ≤ l) : J k ⊆ J l := by unfold J; gcongr
  have hmemJ (k) (h : f k ≤ n) : f k ∈ J (k + 1) := by
    simpa [J, h] using .inr ⟨k, by omega, rfl⟩
  -- The long inequality (see blueprint)
  have hlt (ε' : ℝ≥0) (hε' : ε' < ε) :
    ε' • P.real {ω | (ε' : ℝ≥0∞) < supY ω} ≤ ∫ ω in {ω | (ε' : ℝ≥0∞) ≤ supY ω}, Y n ω ∂P := by
    have hbdd : BddAbove <| Set.range fun k ↦
        ∫ ω in {ω | (ε' : ℝ) ≤ (J k).sup' (hJne k) fun i ↦ Y i ω}, Y n ω ∂P := by
      use ∫ ω, Y n ω ∂P
      simpa [upperBounds] using fun k ↦
        setIntegral_le_integral (hsub.integrable n) (.of_forall (hnonneg n))
    calc
      _ = ε' • P.real (⋃ i ≤ n, {ω | (ε' : ℝ) < Y i ω}) := by
        congr 2
        ext ω
        simp_rw [supY, lt_iSup_iff]
        lift Y to ι → Ω → ℝ≥0 using hnonneg
        simp
      _ = ε' • P.real (⋃ k, {ω | (ε' : ℝ) < (J k).sup' (hJne k) fun i ↦ Y i ω}) := by
        congr!
        ext ω
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, lt_sup'_iff]
        constructor
        · rintro ⟨i, hi, h⟩
          obtain ⟨k, rfl⟩ := hf i
          use k + 1, f k, hmemJ k hi
        · rintro ⟨k, i, hi, h⟩
          use i, by simp [hJn k i hi]
      _ = ⨆ k, ε' • P.real {ω | (ε' : ℝ) < (J k).sup' (hJne k) fun i ↦ Y i ω} := by
        rw [Measure.real, Monotone.measure_iUnion, ENNReal.toReal_iSup]
        · apply Real.mul_iSup_of_nonneg
          simp
        · finiteness
        intro k l hkl
        simpa using fun ω i hi h ↦ ⟨i, hJmono hkl hi, h⟩
      _ ≤ ⨆ k, ε' • P.real {ω | (ε' : ℝ) ≤ (J k).sup' (hJne k) fun i ↦ Y i ω} := by
        gcongr
        · use ε' • P.real Set.univ
          simp only [upperBounds, le_sup'_iff, Set.mem_range, forall_exists_index,
            forall_apply_eq_imp_iff, Set.mem_ofPred_eq]
          intro k
          gcongr
          · finiteness -- gcongr bug?
          simp
        · finiteness -- gcongr bug?
        · exact fun h ↦ h.le
      _ ≤ ⨆ k, ∫ ω in {ω | (ε' : ℝ) ≤ (J k).sup' (hJne k) fun i ↦ Y i ω}, Y n ω ∂P := by
        gcongr with k
        exact maximal_ineq_finset hsub hnonneg ε' (hJn k) (hnJ k)
      _ ≤ ∫ ω in {ω | (ε' : ℝ≥0∞) ≤ supY ω}, Y n ω ∂P := by
        refine (ciSup_le_iff hbdd).mpr fun k ↦ ?_
        gcongr with ω
        · filter_upwards; exact fun ω ↦ hnonneg _ _
        · exact (hsub.integrable n).restrict
        · simp only [le_sup'_iff, forall_exists_index, and_imp]
          intro i hi h
          apply le_iSup₂_of_le i (hJn k i hi)
          lift Y to ι → Ω → ℝ≥0 using hnonneg
          simpa using h
  -- Take `ε' := ε - 1 / (r + 1) ↑ ε` where `r → ∞`
  -- (This is needed instead of `ε' ↑ ε` directly, because `tendsto_measure_iInter_atTop` and
  -- `tendsto_setIntegral_of_antitone` lemmas require `atTop` instead of `𝓝[<] ε`)
  clear * - hε0 hsub hlt
  let ε' (r : ℕ) : ℝ≥0 := ε - (r + 1 : ℝ≥0)⁻¹
  -- TODO: is there a way to avoid duplicaiton below
  have hinter_lt (c : Ω → ℝ≥0∞) : {ω | ε ≤ c ω} = ⋂ r : ℕ, {ω | ε' r < c ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h r
      push_cast [ε']
      exact h.trans_lt' (ENNReal.sub_lt_self (by simp) (by simpa) (by simp))
    · refine fun h ↦ le_of_forall_lt fun ε' hε' ↦ ?_
      have : Tendsto (fun r : ℕ ↦ (((r + 1)⁻¹ : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
        rw [← ENNReal.tendsto_toNNReal_iff (by finiteness) (by finiteness)]
        change Tendsto (fun r : ℕ ↦ _) _ _
        simp only [ne_eq, add_eq_zero, Nat.cast_eq_zero, one_ne_zero, and_false,
          not_false_eq_true, ENNReal.coe_inv, ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_one,
          comp_apply, ENNReal.toNNReal_inv, ENNReal.toNNReal_zero]
        exact tendsto_inv_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
      obtain ⟨r, hr⟩ := this.eventually_lt_const (tsub_pos_of_lt hε') |>.exists
      exact (lt_tsub_comm.mp hr).trans (h r)
  have hinter_le (c : Ω → ℝ≥0∞) : {ω | ε ≤ c ω} = ⋂ r : ℕ, {ω | ε' r ≤ c ω} := by
    -- same as hinter, but with ≤ instead of <
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h r
      push_cast [ε']
      exact h.trans' tsub_le_self
    · refine fun h ↦ le_of_forall_lt fun ε' hε' ↦ ?_
      have : Tendsto (fun r : ℕ ↦ (((r + 1)⁻¹ : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
        rw [← ENNReal.tendsto_toNNReal_iff (by finiteness) (by finiteness)]
        change Tendsto (fun r : ℕ ↦ _) _ _
        simp only [ne_eq, add_eq_zero, Nat.cast_eq_zero, one_ne_zero, and_false,
          not_false_eq_true, ENNReal.coe_inv, ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_one,
          comp_apply, ENNReal.toNNReal_inv, ENNReal.toNNReal_zero]
        exact tendsto_inv_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
      obtain ⟨r, hr⟩ := this.eventually_lt_const (tsub_pos_of_lt hε') |>.exists
      exact (lt_tsub_comm.mp hr).trans_le (h r)
  have hmeasY (i : ι) : Measurable (Y i) :=
    (hsub.stronglyMeasurable i).measurable.mono (𝓕.le _) (le_refl _)
  have hε'mono : Monotone fun r ↦ (ε' r : ℝ≥0∞) := by intro _ _ _; dsimp [ε']; gcongr
  -- LHS of `hlt` tends to LHS of `⊢`
  have hl : Tendsto
      (fun r : ℕ ↦ ε' r • P.real {ω | ε' r < supY ω})
      atTop (𝓝 <| ε • P.real {ω | ε ≤ supY ω}) := by
    apply (show Tendsto .. by simpa using tendsto_inv_add_atTop_nhds_zero_nat.const_sub ε).smul
    erw [ENNReal.tendsto_toReal_iff (by finiteness) (by finiteness)]
    convert tendsto_measure_iInter_atTop ?_ ?_ ?_
    · rfl
    · exact Set.ext_iff.mp (hinter_lt supY) _
    · infer_instance
    · exact fun r ↦ (measurableSet_lt measurable_const (by fun_prop)).nullMeasurableSet
    · exact Set.monotone_preimage.comp_antitone hε'mono.Ioi
    · use 0; finiteness
  -- RHS of `hlt` tends to RHS of `⊢`
  have hr : Tendsto
      (fun r : ℕ ↦ ∫ ω in {ω | ε' r ≤ supY ω}, Y n ω ∂P)
      atTop (𝓝 <| ∫ ω in {ω | ε ≤ supY ω}, Y n ω ∂P) := by
    convert tendsto_setIntegral_of_antitone ?_ ?_ ?_
    · exact Set.ext_iff.mp (hinter_le supY) _
    · infer_instance
    · exact fun r ↦ measurableSet_le measurable_const (by fun_prop)
    · exact Set.monotone_preimage.comp_antitone hε'mono.Ici
    · use 0; exact (hsub.integrable n).integrableOn
  -- Conclude
  exact le_of_tendsto_of_tendsto hl hr (.of_forall fun r ↦ hlt _ (by simpa [ε'] using hε0.bot_lt))

-- TODO: add this to Mathlib
attribute [aesop (rule_sets := [finiteness]) safe apply] ENNReal.nnreal_smul_ne_top

lemma _root_.ENNReal.ofReal_smul {a : ℝ≥0} {b : ℝ} :
    ENNReal.ofReal (a • b) = a • ENNReal.ofReal b := by
  erw [ENNReal.ofReal_mul (by simp)]
  simp
  rfl

/-- Alternative form of `Submartingale.ae_bddAbove`. -/
lemma _root_.MeasureTheory.Submartingale.iSup_ofReal_ne_top (hsub : Submartingale Y 𝓕 P)
    (hnonneg : 0 ≤ Y) (n : ι) : ∀ᵐ ω ∂P, ⨆ i ≤ n, ENNReal.ofReal (Y i ω) ≠ ∞ := by
  let supY (ω : Ω) := ⨆ i ≤ n, ENNReal.ofReal (Y i ω)
  have hmeasY (i : ι) : Measurable (Y i) :=
    (hsub.stronglyMeasurable i).measurable.mono (𝓕.le _) (le_refl _)
  change P {ω | ¬supY ω ≠ ∞} = 0
  push Not
  convert Antitone.measure_iInter (s := fun ε : ℝ≥0 ↦ {ω | (ε : ℝ≥0∞) ≤ supY ω}) ?_ ?_ ?_
  · simp only [Set.mem_eq_mem, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · simp +contextual
    · apply ENNReal.eq_top_of_forall_nnreal_le
  · symm
    erw [← le_bot_iff]
    calc
      _ ≤ ⨅ ε > (0 : ℝ≥0), ENNReal.ofReal (ε⁻¹ • ∫ ω in {ω | ε ≤ supY ω}, Y n ω ∂P) := by
        gcongr with ε
        refine le_iInf fun hε0 ↦ ?_
        rw [ENNReal.ofReal_smul, le_inv_smul_iff_of_pos hε0, ENNReal.le_ofReal_iff_toReal_le]
        · simp only [Measure.nnreal_smul_coe_apply, ENNReal.toReal_mul, ENNReal.coe_toReal]
          exact maximal_ineq_countable_ennreal hsub hnonneg ε n
        · finiteness
        · exact setIntegral_nonneg (measurableSet_le measurable_const (by fun_prop))
            fun ω _ ↦ hnonneg n ω
      _ ≤ ⨅ ε > (0 : ℝ≥0), ENNReal.ofReal (ε⁻¹ • ∫ ω, Y n ω ∂P) := by
        gcongr with ε hε0
        · exact .of_forall (hnonneg n)
        · exact hsub.integrable n
        · exact P.restrict_le_self
      _ = 0 := by
        apply iInf_eq_of_tendsto
        · intro ε₁ ε₂ h
          refine le_iInf fun hε₁ ↦ ?_
          simp only [iInf_pos (hε₁.trans_le h)]
          gcongr
          exact integral_nonneg (hnonneg n)
        · convert (ENNReal.tendsto_ofReal ((tendsto_inv_atTop_zero (𝕜 := ℝ≥0)).smul_const
            (∫ ω, Y n ω ∂P))).congr' ?_
          · simp
          · filter_upwards [eventually_gt_atTop 0] with ε hε0
            simp [hε0]
  · exact Set.monotone_preimage.comp_antitone ENNReal.coe_mono.Ici
  · exact fun r ↦ (measurableSet_le measurable_const (by fun_prop)).nullMeasurableSet
  · use 0; finiteness

/-- Doob's maximal inequality implies that the supremum process of a nonnegative submartingale is
a.s. bounded. -/
lemma _root_.MeasureTheory.Submartingale.ae_bddAbove_Iic (hsub : Submartingale Y 𝓕 P)
    (hnonneg : 0 ≤ Y) (n : ι) :
    ∀ᵐ ω ∂P, BddAbove ((fun i ↦ Y i ω) '' Set.Iic n) := by
  filter_upwards [hsub.iSup_ofReal_ne_top hnonneg n] with ω h
  use (⨆ i ≤ n, ENNReal.ofReal (Y i ω)).toReal
  rintro _ ⟨i, hi : i ≤ n, rfl⟩
  rw [← ENNReal.ofReal_le_iff_le_toReal h]
  exact le_iSup₂ (f := fun i _ ↦ ENNReal.ofReal (Y i ω)) i hi

/-- **Doob's maximal inequality** for a countable index set. -/
theorem maximal_ineq_countable (hsub : Submartingale Y 𝓕 P) (hnonneg : 0 ≤ Y) (ε : ℝ≥0) (n : ι) :
    -- We use `⨆ i : Set.Iic n` instead of `⨆ i ≤ n` because of incomplete API for `cbiSup`.
    ε • P.real {ω | (ε : ℝ) ≤ ⨆ i : Set.Iic n, Y i ω} ≤
      ∫ ω in {ω | (ε : ℝ) ≤ ⨆ i : Set.Iic n, Y i ω}, Y n ω ∂P := by
  have (ω : Ω) : ⨆ i : Set.Iic n, Y i ω = (⨆ i ≤ n, ENNReal.ofReal (Y i ω)).toReal := by
    rw [iSup_subtype', ENNReal.toReal_iSup]
    · congr with i
      rw [ENNReal.toReal_ofReal (hnonneg _ _)]
    · finiteness
  have : {ω | ε ≤ ⨆ i : Set.Iic n, Y i ω} =ᵐ[P] {ω | ε ≤ ⨆ i ≤ n, ENNReal.ofReal (Y i ω)} := by
    filter_upwards [hsub.iSup_ofReal_ne_top hnonneg n] with ω htop
    ext
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_iff_le_toReal htop, this]
  rw [measureReal_congr this, setIntegral_congr_set this]
  exact maximal_ineq_countable_ennreal hsub hnonneg ε n

lemma maximal_ineq_norm_countable (hmar : Martingale X 𝓕 P) (ε : ℝ≥0) (n : ι) :
    ε • P.real {ω | (ε : ℝ) ≤ ⨆ i : Set.Iic n, ‖X i ω‖} ≤
      ∫ ω in {ω | (ε : ℝ) ≤ ⨆ i : Set.Iic n, ‖X i ω‖}, ‖X n ω‖ ∂P :=
  maximal_ineq_countable hmar.submartingale_norm (fun _ _ ↦ norm_nonneg _) ε n

/-- **Doob's `Lᵖ` inequality** for a nonnegative submartingale indexed by a countable set. -/
lemma lintegral_iSup_rpow_le_of_countable (hsub : Submartingale Y 𝓕 P) (hnonneg : 0 ≤ Y) (n : ι)
    {p : ℝ} (hp : 1 < p) :
    ∫⁻ ω, (⨆ i ≤ n, ENNReal.ofReal (Y i ω)) ^ p ∂P ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ ω, ENNReal.ofReal (Y n ω) ^ p ∂P := by
  have hmeas (i : ι) : Measurable (Y i) :=
    (hsub.stronglyMeasurable i).measurable.mono (𝓕.le _) le_rfl
  exact lintegral_rpow_le_of_meas_le_lintegral
    (.iSup fun i ↦ .iSup_Prop _ (hmeas i).ennreal_ofReal) (hmeas n).ennreal_ofReal.aemeasurable
    (fun ε ↦ coe_mul_measure_le_setLIntegral_ofReal (hsub.integrable n) (hnonneg n)
      (maximal_ineq_countable_ennreal hsub hnonneg ε n)) hp

end Countable

@[simp]
lemma preimage_iSup {ι β : Type*} [CompleteLinearOrder β] (f : ι → Ω → β)
    (b : β) : (⨆ i, f i) ⁻¹' (Set.Ioi b) = ⋃ i, f i ⁻¹' (Set.Ioi b) := by
  ext; simp [lt_iSup_iff]

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

lemma measurable_iSup_of_rightContinuous {β : Type*} {f : ι → Ω → β}
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] [CompleteLinearOrder β]
    [OrderTopology β] [SecondCountableTopology β] (hX_cont : ∀ ω, IsRightContinuous (f · ω))
    (hm : ∀ t, Measurable (f t)) :
    Measurable (⨆ i, f i) := by
  refine measurable_of_Ioi fun b => ?_
  simp only [preimage_iSup]
  obtain ⟨T, hT_countable, hT_dense⟩ := TopologicalSpace.exists_countable_dense ι
  let S := T ∪ {x | 𝓝[>] x = ⊥}
  suffices h : ⋃ i, f i ⁻¹' Set.Ioi b = ⋃ i ∈ S, f i ⁻¹' Set.Ioi b from by
    rw [h]
    exact MeasurableSet.biUnion (hT_countable.union countable_setOfPred_isolated_right)
      fun t ht => hm t measurableSet_Ioi
  ext x
  refine ⟨fun h => ?_, fun h => Set.iUnion₂_subset_iUnion _ _ h⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
  by_cases hni : 𝓝[>] i = ⊥
  · have : i ∈ S := by grind
    exact Set.mem_biUnion this hi
  · simp only [nhdsGT_eq_bot_iff, IsTop, not_or, not_forall, not_le, not_exists] at hni
    obtain ⟨j, hj⟩ := hni.1
    have := (hX_cont x i).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hi)
    simp only [mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hj, Set.mem_Ioc] at this
    obtain ⟨u, hu⟩ := this
    have hu2 := hni.2 u
    simp only [CovBy, not_lt, not_and, not_forall, not_le] at hu2
    obtain ⟨v, hiv, hvu⟩ := hu2 hu.1.1
    have : (Set.Ioo i u).Nonempty := Set.nonempty_of_mem ⟨hiv, hvu⟩
    have hS : Dense S := hT_dense.mono (by grind)
    obtain ⟨k, hk⟩ := hS.exists_mem_open isOpen_Ioo this
    exact Set.mem_biUnion hk.1 (hu.2 hk.2)

/-- The running supremum of a right-continuous process, in `ℝ≥0∞`, is measurable. -/
lemma measurable_iSup_Iic_ofReal (hY : ∀ i, Measurable (Y i))
    (hY_cont : ∀ ω, IsRightContinuous (Y · ω)) (n : ι) :
    Measurable fun ω ↦ ⨆ i : Set.Iic n, ENNReal.ofReal (Y i ω) := by
  have : (fun ω ↦ ⨆ i : Set.Iic n, ENNReal.ofReal (Y i ω)) =
      ⨆ i : Set.Iic n, fun ω ↦ ENNReal.ofReal (Y i ω) := by ext; simp
  rw [this]
  refine measurable_iSup_of_rightContinuous (fun ω ↦ ?_) fun t ↦ (hY t).ennreal_ofReal
  refine fun a ↦ ((hY_cont ω).continuous_comp ENNReal.continuous_ofReal a).comp ?_ ?_
  · exact continuous_subtype_val.continuousWithinAt
  · exact fun x ↦ by simp

lemma maximal_ineq_ennreal (hsub : Submartingale Y 𝓕 P) (hnonneg : 0 ≤ Y) (ε : ℝ≥0) (n : ι)
    (hY_cont : ∀ ω, IsRightContinuous (Y · ω)) :
    ε * P.real {ω | (ε : ℝ≥0∞) ≤ ⨆ i : Set.Iic n, ENNReal.ofReal (Y i ω)} ≤
      ∫ ω in {ω | (ε : ℝ≥0∞) ≤ ⨆ i : Set.Iic n, ENNReal.ofReal (Y i ω)}, Y n ω ∂P := by
  obtain ⟨T, hT_countable, hT_dense⟩ := TopologicalSpace.exists_countable_dense (Set.Iic n)
  let S : Set (Set.Iic n) := T ∪ {x | 𝓝[>] x = ⊥}
  have hS : Countable S := by
    rw [Set.countable_coe_iff]
    exact (Set.Countable.mono (by simp) hT_countable).union countable_setOfPred_isolated_right
  have hn : ⟨n, le_rfl⟩ ∈ S := by
    refine Set.mem_union_right ?_ ?_
    have : Set.Ioi (⟨n, le_rfl⟩ : Set.Iic n) = ∅ := by ext x; aesop
    simp_all [nhdsWithin]
  -- `h1` probably should be generalized
  have h1 (ω : Ω) : ⨆ s : S, ENNReal.ofReal (Y s ω) = ⨆ i : Set.Iic n, ENNReal.ofReal (Y i ω) := by
    refine iSup_eq_of_forall_le_of_forall_lt_exists_gt (fun s => ?_) (fun a ha => ?_)
    · exact le_iSup (fun i : Set.Iic n => ENNReal.ofReal (Y i ω)) s
    · obtain ⟨i, hi⟩ := lt_iSup_iff.1 ha
      by_cases hni : 𝓝[>] i = ⊥
      · have : i ∈ S := by grind
        exact ⟨⟨i, this⟩, hi⟩
      · simp only [nhdsGT_eq_bot_iff, IsTop, not_or, not_forall, not_le, not_exists] at hni
        obtain ⟨j, hj⟩ := hni.1
        have hc : IsRightContinuous fun x : Set.Iic n ↦ ENNReal.ofReal (Y x ω) := by
          refine fun a => ((hY_cont ω).continuous_comp ENNReal.continuous_ofReal a).comp ?_ ?_
          · exact continuous_subtype_val.continuousWithinAt
          · exact fun x => by simp
        have := (hc i).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hi)
        simp only [mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hj, Set.mem_Ioc] at this
        obtain ⟨u, hu⟩ := this
        have hu2 := hni.2 u
        simp only [CovBy, not_lt, Subtype.forall, Set.mem_Iic, not_and, not_forall, not_le] at hu2
        obtain ⟨v, h, hiv, hvu⟩ := hu2 hu.1.1
        have : (Set.Ioo i u).Nonempty := Set.nonempty_of_mem ⟨hiv, hvu⟩
        have hS : Dense S := hT_dense.mono (by grind)
        obtain ⟨k, hk⟩ := hS.exists_mem_open isOpen_Ioo this
        exact ⟨⟨k, hk.1⟩, hu.2 hk.2⟩
  have h2 (ω : Ω) : ⨆ s : S, ENNReal.ofReal (Y s ω) =
    ⨆ s ≤ (⟨⟨n, le_rfl⟩, hn⟩ : S), ENNReal.ofReal (Y s ω) := by
    have hle (s : S) : s ≤ (⟨⟨n, le_rfl⟩, hn⟩ : S) := s.1.2
    simp [hle]
  calc
  _ = ε * P.real {ω | ε ≤ ⨆ s : S, ENNReal.ofReal (Y s ω)} := by simp [h1]
  _ = ε * P.real {ω | ε ≤ ⨆ s ≤ (⟨⟨n, le_rfl⟩, hn⟩ : S), ENNReal.ofReal (Y s ω)} := by simp [h2]
  _ ≤ ∫ ω in {ω | (ε : ℝ≥0∞) ≤ ⨆ s ≤ (⟨⟨n, le_rfl⟩, hn⟩ : S), ENNReal.ofReal (Y s ω)},
    Y n ω ∂P := by
    have : Monotone (fun x : S => x.1.1) := Subtype.mono_coe _
    exact maximal_ineq_countable_ennreal (hsub.indexComap this) (fun x => hnonneg _) ε _
  _ ≤ ∫ ω in {ω | (ε : ℝ≥0∞) ≤ ⨆ s : S, ENNReal.ofReal (Y s ω)}, Y n ω ∂P := by simp [h2]
  _ = _ := by simp [h1]

lemma _root_.MeasureTheory.Submartingale.rightCont_iSup_ofReal_ne_top (hsub : Submartingale Y 𝓕 P)
    (hnonneg : 0 ≤ Y) (n : ι) (hY_cont : ∀ ω, IsRightContinuous (Y · ω)) :
    ∀ᵐ ω ∂P, ⨆ i : Set.Iic n, ENNReal.ofReal (Y i ω) ≠ ∞ := by
  let supY (ω : Ω) := ⨆ i : Set.Iic n, ENNReal.ofReal (Y i ω)
  have hmeasY (i : ι) : Measurable (Y i) :=
    (hsub.stronglyMeasurable i).measurable.mono (𝓕.le _) (le_refl _)
  have hmY : Measurable supY := measurable_iSup_Iic_ofReal hmeasY hY_cont n
  change P {ω | ¬supY ω ≠ ∞} = 0
  push Not
  convert Antitone.measure_iInter (s := fun ε : ℝ≥0 ↦ {ω | (ε : ℝ≥0∞) ≤ supY ω}) ?_ ?_ ?_
  · simp only [Set.mem_eq_mem, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · simp +contextual
    · apply ENNReal.eq_top_of_forall_nnreal_le
  · symm
    erw [← le_bot_iff]
    calc
      _ ≤ ⨅ ε > (0 : ℝ≥0), ENNReal.ofReal (ε⁻¹ • ∫ ω in {ω | ε ≤ supY ω}, Y n ω ∂P) := by
        gcongr with ε
        refine le_iInf fun hε0 ↦ ?_
        rw [ENNReal.ofReal_smul, le_inv_smul_iff_of_pos hε0, ENNReal.le_ofReal_iff_toReal_le]
        · simp only [Measure.nnreal_smul_coe_apply, ENNReal.toReal_mul, ENNReal.coe_toReal]
          exact maximal_ineq_ennreal hsub hnonneg ε n hY_cont
        · finiteness
        · exact setIntegral_nonneg (measurableSet_le measurable_const hmY) fun ω _ ↦ hnonneg n ω
      _ ≤ ⨅ ε > (0 : ℝ≥0), ENNReal.ofReal (ε⁻¹ • ∫ ω, Y n ω ∂P) := by
        gcongr with ε hε0
        · exact .of_forall (hnonneg n)
        · exact hsub.integrable n
        · exact P.restrict_le_self
      _ = 0 := by
        apply iInf_eq_of_tendsto
        · intro ε₁ ε₂ h
          refine le_iInf fun hε₁ ↦ ?_
          simp only [iInf_pos (hε₁.trans_le h)]
          gcongr
          exact integral_nonneg (hnonneg n)
        · convert (ENNReal.tendsto_ofReal ((tendsto_inv_atTop_zero (𝕜 := ℝ≥0)).smul_const
            (∫ ω, Y n ω ∂P))).congr' ?_
          · simp
          · filter_upwards [eventually_gt_atTop 0] with ε hε0
            simp [hε0]
  · exact Set.monotone_preimage.comp_antitone ENNReal.coe_mono.Ici
  · exact fun r ↦ (measurableSet_le measurable_const hmY).nullMeasurableSet
  · use 0; finiteness

lemma maximal_ineq_nonneg (hsub : Submartingale Y 𝓕 P) (hnonneg : 0 ≤ Y) (ε : ℝ≥0) (n : ι)
    (hY_cont : ∀ ω, IsRightContinuous (Y · ω)) :
    ε * P.real {ω | (ε : ℝ) ≤ ⨆ i : Set.Iic n, Y i ω} ≤
      ∫ ω in {ω | (ε : ℝ) ≤ ⨆ i : Set.Iic n, Y i ω}, Y n ω ∂P := by
  have (ω : Ω) : ⨆ i : Set.Iic n, Y i ω = (⨆ i : Set.Iic n, ENNReal.ofReal (Y i ω)).toReal := by
    rw [ENNReal.toReal_iSup]
    · congr with i
      rw [ENNReal.toReal_ofReal (hnonneg _ _)]
    · finiteness
  have : {ω | ε ≤ ⨆ i : Set.Iic n, Y i ω} =ᵐ[P]
    {ω | ε ≤ ⨆ i : Set.Iic n, ENNReal.ofReal (Y i ω)} := by
    filter_upwards [hsub.rightCont_iSup_ofReal_ne_top hnonneg n hY_cont] with ω htop
    ext
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_iff_le_toReal htop, this]
  rw [measureReal_congr this, setIntegral_congr_set this]
  exact maximal_ineq_ennreal hsub hnonneg ε n hY_cont

-- Remove the nonnegative constraint on `ε`.
theorem maximal_ineq (hsub : Submartingale Y 𝓕 P) (hnonneg : 0 ≤ Y) (ε : ℝ) (n : ι)
    (hY_cont : ∀ ω, IsRightContinuous (Y · ω)) :
    ε * P.real {ω | ε ≤ ⨆ i : Set.Iic n, Y i ω} ≤
      ∫ ω in {ω | ε ≤ ⨆ i : Set.Iic n, Y i ω}, Y n ω ∂P := by
  by_cases! hε : 0 ≤ ε
  · exact maximal_ineq_nonneg hsub hnonneg ⟨ε, hε⟩ n hY_cont
  · exact (mul_nonpos_of_nonpos_of_nonneg hε.le measureReal_nonneg).trans
      (integral_nonneg (hnonneg n))

lemma maximal_ineq_norm (hmar : Martingale X 𝓕 P) (ε : ℝ) (n : ι)
    (hX_cont : ∀ ω, IsRightContinuous (X · ω)) :
    ε • P.real {ω | ε ≤ ⨆ i : Set.Iic n, ‖X i ω‖} ≤
      ∫ ω in {ω | ε ≤ ⨆ i : Set.Iic n, ‖X i ω‖}, ‖X n ω‖ ∂P := by
  refine maximal_ineq hmar.submartingale_norm (fun _ _ ↦ norm_nonneg _) ε n fun ω => ?_
  exact (hX_cont ω).continuous_comp continuous_norm

/-- **Doob's `Lᵖ` inequality** for a nonnegative right-continuous submartingale. -/
lemma lintegral_iSup_Iic_rpow_le (hsub : Submartingale Y 𝓕 P) (hnonneg : 0 ≤ Y) (n : ι)
    (hY_cont : ∀ ω, IsRightContinuous (Y · ω)) {p : ℝ} (hp : 1 < p) :
    ∫⁻ ω, (⨆ i : Set.Iic n, ENNReal.ofReal (Y i ω)) ^ p ∂P ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ ω, ENNReal.ofReal (Y n ω) ^ p ∂P := by
  have hmeas (i : ι) : Measurable (Y i) :=
    (hsub.stronglyMeasurable i).measurable.mono (𝓕.le _) le_rfl
  exact lintegral_rpow_le_of_meas_le_lintegral (measurable_iSup_Iic_ofReal hmeas hY_cont n)
    (hmeas n).ennreal_ofReal.aemeasurable
    (fun ε ↦ coe_mul_measure_le_setLIntegral_ofReal (hsub.integrable n) (hnonneg n)
      (maximal_ineq_ennreal hsub hnonneg ε n hY_cont)) hp

theorem integral_iSup_le_norm_rpow_le (hmar : Martingale X 𝓕 P) (T : ι)
    (hX_cont : ∀ ω, IsRightContinuous (X · ω)) {p : ℝ} (hp : 1 < p) :
    ∫⁻ ω, (⨆ t ≤ T, ‖X t ω‖ₑ) ^ p ∂P ≤
      (.ofReal ((p / (p - 1)) ^ p : ℝ)) * ∫⁻ ω, ‖X T ω‖ₑ ^ p ∂P := by
  have h (ω : Ω) : ⨆ t ≤ T, ‖X t ω‖ₑ = ⨆ i : Set.Iic T, ‖X i ω‖ₑ := iSup_subtype'
  simpa [h, ofReal_norm] using
    lintegral_iSup_Iic_rpow_le hmar.submartingale_norm (fun _ _ ↦ norm_nonneg _) T
      (fun ω ↦ (hX_cont ω).continuous_comp continuous_norm) hp

theorem integral_iSup_norm_rpow_le (hmar : Martingale X 𝓕 P)
    (hX_cont : ∀ ω, IsRightContinuous (X · ω)) {p : ℝ} (hp : 1 < p) :
    ∫⁻ ω, (⨆ t, ‖X t ω‖ₑ) ^ p ∂P ≤
      (.ofReal ((p / (p - 1)) ^ p : ℝ)) * ⨆ t, ∫⁻ ω, ‖X t ω‖ₑ ^ p ∂P := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [ENNReal.zero_rpow_of_pos hp0]
  obtain ⟨T, hT, hTtop⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  have hsub := hmar.submartingale_norm
  have hcont (ω : Ω) : IsRightContinuous (‖X · ω‖) := (hX_cont ω).continuous_comp continuous_norm
  have hM (n : ℕ) : Measurable fun ω ↦ ⨆ i : Set.Iic (T n), ‖X i ω‖ₑ := by
    simpa [ofReal_norm] using measurable_iSup_Iic_ofReal
      (fun t ↦ (hsub.stronglyMeasurable t).measurable.mono (𝓕.le _) le_rfl) hcont (T n)
  have hsup (ω : Ω) : ⨆ t, ‖X t ω‖ₑ = ⨆ n, ⨆ i : Set.Iic (T n), ‖X i ω‖ₑ :=
    le_antisymm (iSup_le fun t ↦ by
      obtain ⟨n, hn⟩ := (hTtop.eventually_ge_atTop t).exists
      exact le_iSup_of_le n (le_iSup (fun i : Set.Iic (T n) ↦ ‖X i ω‖ₑ) ⟨t, hn⟩))
      (iSup_le fun n ↦ iSup_le fun i ↦ le_iSup (fun t ↦ ‖X t ω‖ₑ) i)
  have hlim (ω : Ω) :
      (⨆ t, ‖X t ω‖ₑ) ^ p = ⨆ n, (⨆ i : Set.Iic (T n), ‖X i ω‖ₑ) ^ p := by
    rw [hsup]
    exact ENNReal.iSup_rpow_of_pos hp0 _
  simp_rw [hlim]
  rw [lintegral_iSup (fun n ↦ (hM n).pow_const p) fun m n hmn ω ↦
    ENNReal.rpow_le_rpow (iSup_le fun i ↦ le_iSup_of_le ⟨i, i.2.trans (hT hmn)⟩ le_rfl) hp0.le]
  refine iSup_le fun n ↦ (?_ : _ ≤ _).trans
    (mul_le_mul_right (le_iSup (fun t ↦ ∫⁻ ω, ‖X t ω‖ₑ ^ p ∂P) (T n)) _)
  simpa [ofReal_norm] using lintegral_iSup_Iic_rpow_le hsub (fun _ _ ↦ norm_nonneg _) (T n)
    hcont hp

end ProbabilityTheory
