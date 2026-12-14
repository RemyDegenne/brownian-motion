/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.SemimartingaleIntegral.IntegralProperties
public import BrownianMotion.SemimartingaleIntegral.Memin

/-! # Closedness of the space of stochastic integrals

Let `X` be a semimartingale, real or with values in a separable Hilbert space. The space of the
stochastic integrals `∫ V dX` of the real processes `V ∈ L(X)` is closed in the Émery topology
(Mémin): if `∫ V n dX → Y` in the Émery topology, for `V n ∈ L(X)` and a semimartingale `Y`, then
there is `W ∈ L(X)` with `∫ W dX = Y - Y_⊥`.

## Main statements

* `ProbabilityTheory.IsSemimartingale.exists_isSemimartIntegrable_of_tendstoEmery`: **Mémin's
  closedness theorem**.
* `ProbabilityTheory.IsSemimartingale.exists_isSemimartIntegrable_of_tendstoEmery_hilbert`: the
  same statement for an integrator with values in a separable Hilbert space, with real integrands.
* `ProbabilityTheory.IsSemimartingale.exists_isSemimartIntegrable_of_tendstoEmery_of_abs_le` and
  its Hilbert version, with suffix `_hilbert`: the same statements for bounded integrands, with
  versions of the integrals `stochIntegral`.
* `ProbabilityTheory.IsSemimartingale.exists_gauge_of_uniformCauchySeqOn`: for bounded integrands
  whose integrals against a real `X` are almost surely uniformly Cauchy on compacts, a gauge
  `Q j n m → 0` such that, along every subsequence which is fast for `Q`, the set where the series
  of the increments of the integrands diverges is negligible for `X`.
* `ProbabilityTheory.IsSemimartingale.isSemimartIntegrable_of_tendsto_of_tendstoEmery`: if bounded
  predictable processes `V n` converge pointwise to `W` and are dominated by a finite predictable
  process, which need not be integrable, and if their integrals converge in the Émery topology to
  a semimartingale `Y`, then `W ∈ L(X)` and `∫ W dX = Y - Y_⊥`.
* `ProbabilityTheory.IsSemimartingale.ae_stochIntegral_eq_zero`: a bounded predictable process
  which vanishes almost everywhere for `d(⟨M⟩ + ∑ |ΔM|²)`, `d|A|` and `d|J|`, along a decomposition
  `X - J = (X - J)_⊥ + M + A`, has a vanishing integral against `X`.
* `ProbabilityTheory.measure_le_add_add_mul_div_of_jump_le`,
  `ProbabilityTheory.measure_le_add_mul_add_mul_div_of_isLocallySquareIntegrable`: refinements of
  the domination bounds of `BrownianMotion.SemimartingaleIntegral.Domination`, in which the bound on
  the jumps only contributes on the event where the dominating process leaves a ball.
* `ProbabilityTheory.TendstoEmery.exists_tendstoEmery_diagonal`: diagonal extraction in the Émery
  topology.

## Implementation notes

The proof follows Mémin's proof of the maximality of `L(X)`
(`BrownianMotion.SemimartingaleIntegral.Memin`), applied to the differences `V n - V m` of a
sequence instead of the truncations of a single integrand. We first describe it for a real `X`.

1. The integrals of suitable truncations of the `V n` also converge to `Y`, so that the `V n` can be
  assumed bounded, and a subsequence of their integrals is almost surely uniformly Cauchy on
  compacts.
2. The jumps `V n ΔX` larger than `1` are then finitely many on compacts, uniformly in `n`. They are
  removed with a process `J` whose variation measure on every `(⊥, t]` is carried by finitely many
  jump times of `X` (`IsSemimartingale.exists_jump_le_one_of_uniformCauchySeqOn`). The canonical
  decomposition `X - J = (X - J)_⊥ + M + A` has `|V n Δ(X - J)| ≤ 1` and `|V n ΔA| ≤ 1`.
3. With a predictable sign of `dA`, domination bounds of Lenglart type show that
  `∫ |V n - V m| d|A|` and `∫ |V n - V m|² d(⟨M⟩ + ∑ |ΔM|²)` tend to `0` in probability on
  compacts. The bounds used in `BrownianMotion.SemimartingaleIntegral.Memin` have an error term
  `(a + c) P(Ω) / b`, for jumps bounded by `c`, which does not tend to `0`; the refined bounds
  replace it with `(a P(Ω) + c p) / b`, where `p → 0` is the probability that the dominating process
  leaves the ball of radius `a`. These quantities, with `sup_{t ≤ T} |Z n - Z m|`, form the gauge
  of `IsSemimartingale.exists_gauge_of_uniformCauchySeqOn`.
4. Along a fast subsequence for the gauge, the series `∑ |V (φ (j + 1)) - V (φ j)|` converges
  outside a predictable set `N` which is null for `d|A|`, `d(⟨M⟩ + ∑ |ΔM|²)` and `d|J|`, so that
  `1_N V (φ j)` has a vanishing integral. The processes `1_{Nᶜ} V (φ j)` converge pointwise to some
  `W` and are dominated by a finite predictable process `G`.
5. Since `G` need not be integrable, the dominated convergence theorem does not apply directly. For
  `U = (1 + |G|)⁻¹`, the processes `U V (φ j)` converge to `U W` and are bounded by `1`, so that
  `∫ U W dX = ∫ U dY`. Since `(1 + |G|) U = 1`, the associativity of the integral gives
  `W ∈ L(X)` and `∫ W dX = ∫ 1 dY = Y - Y_⊥`.

Only step 3 is specific to real integrators: the sign of `dA` is a real integrand, while for a
vector-valued `A` the Émery topology, which tests the integrals against real integrands only,
controls the semivariation of `A` and not its variation. For `X` with values in a separable Hilbert
space, steps 2 to 4 are applied to the coordinates `⟪e k, X⟫` along a dense sequence `e`, with the
same integrands. Their gauges `Q k` are combined into `∑_{k ≤ j} Q k j`, which still tends to `0` in
probability, and a fast subsequence for this sum is eventually fast for every `Q k`. The set `N` is
then negligible for every coordinate, hence for `X`, and steps 1 and 5 hold verbatim. The real
statements are the case `F = ℝ` of the Hilbert ones, except
`IsSemimartingale.exists_isSemimartIntegrable_of_tendstoEmery_of_uniformCauchySeqOn`, which applies
the gauge directly.

## References

* J. Mémin, *Espaces de semi martingales et changement de probabilité*, Z. Wahrsch. Verw. Gebiete
  52, 1980.
* P. Protter, *Stochastic Integration and Differential Equations*, chapter IV.
-/

@[expose] public section

open MeasureTheory Filter Function Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Auxiliary results -/

section Auxiliary

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- If `f ≤ g a + a C` for every `a ∈ (0, 1]`, with `g a → 0` and `C < ∞`, then `f → 0`. -/
lemma _root_.ENNReal.tendsto_nhds_zero_of_forall_le_add_mul {α : Type*} {l : Filter α}
    {f : α → ℝ≥0∞} {g : ℝ → α → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hg : ∀ a : ℝ, 0 < a → Tendsto (g a) l (𝓝 0))
    (hf : ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ x, f x ≤ g a x + ENNReal.ofReal a * C) :
    Tendsto f l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨a, ha, ha1, haC⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ENNReal.ofReal a * C ≤ δ / 2 := by
    have h_lim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1)) * C) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const
        (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat) (Or.inr hC)
      simpa using this
    obtain ⟨k, hk⟩ := (h_lim.eventually (ge_mem_nhds hδ2)).exists
    refine ⟨1 / ((k : ℝ) + 1), by positivity, ?_, hk⟩
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  filter_upwards [(hg a ha).eventually (ge_mem_nhds hδ2)] with x hx
  exact (hf a ha ha1 x).trans ((add_le_add hx haC).trans_eq (ENNReal.add_halves δ))

/-- A series of finite terms which are eventually bounded by the terms of a convergent series
converges. -/
lemma _root_.ENNReal.tsum_ne_top_of_eventually_le {a b : ℕ → ℝ≥0∞} (ha : ∀ j, a j ≠ ∞)
    (hb : ∑' j, b j ≠ ∞) (hab : ∀ᶠ j in atTop, a j ≤ b j) :
    ∑' j, a j ≠ ∞ := by
  classical
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hab
  have h_le (j : ℕ) : a j ≤ (if j < J then a j else 0) + b j := by
    split_ifs with hj
    · exact le_self_add
    · rw [zero_add]
      exact hJ j (not_lt.1 hj)
  have h_fin : ∑' j, (if j < J then a j else 0) = ∑ j ∈ Finset.range J, a j := by
    rw [tsum_eq_sum (s := Finset.range J) fun j hj ↦ ite_eq_right (by simpa using hj)]
    exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_range.1 hj)
  refine ne_top_of_le_ne_top ?_ ((tsum_le_tsum h_le).trans tsum_add.le)
  rw [h_fin]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun j _ ↦ ha j, hb⟩

/-- If the integrals of nonnegative functions `d j` form a convergent series, then the series
`∑ d j` converges almost everywhere. -/
lemma _root_.MeasureTheory.ae_tsum_ne_top_of_tsum_lintegral_ne_top {α : Type*}
    {_ : MeasurableSpace α} {μ : Measure α} {d : ℕ → α → ℝ≥0∞} (hd : ∀ j, AEMeasurable (d j) μ)
    (h : ∑' j, ∫⁻ x, d j x ∂μ ≠ ∞) :
    ∀ᵐ x ∂μ, ∑' j, d j x ≠ ∞ := by
  rw [← lintegral_tsum hd] at h
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hd) h] with x hx using hx.ne

/-- If the series `∑ 2 ^ j ∫ (d j)²` converges, then the series `∑ d j` converges almost
everywhere, since `d j ≤ 2⁻ʲ + 2 ^ j (d j)²`. -/
lemma _root_.MeasureTheory.ae_tsum_ne_top_of_tsum_lintegral_sq_ne_top {α : Type*}
    {_ : MeasurableSpace α} {μ : Measure α} {d : ℕ → α → ℝ≥0∞} (hd : ∀ j, AEMeasurable (d j) μ)
    (h : ∑' j, 2 ^ j * ∫⁻ x, d j x ^ 2 ∂μ ≠ ∞) :
    ∀ᵐ x ∂μ, ∑' j, d j x ≠ ∞ := by
  have h' : ∑' j, ∫⁻ x, 2 ^ j * d j x ^ 2 ∂μ ≠ ∞ := by
    simpa only [lintegral_const_mul'' _ ((hd _).pow_const 2)] using h
  filter_upwards [ae_tsum_ne_top_of_tsum_lintegral_ne_top
    (fun j ↦ ((hd j).pow_const 2).const_mul _) h'] with x hx
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun j ↦
    ENNReal.le_inv_two_pow_add_two_pow_mul_sq (d j x) j)
  rw [tsum_add, ENNReal.tsum_geometric_two]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.ofNat_ne_top, hx⟩

/-- `P(a ≤ f + g) ≤ P(a / 2 ≤ f) + P(a / 2 ≤ g)`. -/
lemma _root_.MeasureTheory.measure_le_add_le_add {f g : Ω → ℝ≥0∞} (a : ℝ≥0∞) :
    P {ω | a ≤ f ω + g ω} ≤ P {ω | a / 2 ≤ f ω} + P {ω | a / 2 ≤ g ω} := by
  refine (measure_mono (t := {ω | a / 2 ≤ f ω} ∪ {ω | a / 2 ≤ g ω}) fun ω hω ↦ ?_).trans
    (measure_union_le _ _)
  change a ≤ f ω + g ω at hω
  by_contra h
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at h
  exact absurd (hω.trans_lt ((ENNReal.add_lt_add h.1 h.2).trans_eq (ENNReal.add_halves a)))
    (lt_irrefl a)

/-- `P(a ≤ f + g + h) ≤ P(a / 3 ≤ f) + P(a / 3 ≤ g) + P(a / 3 ≤ h)`. -/
lemma _root_.MeasureTheory.measure_le_add_add_le_add {f g h : Ω → ℝ≥0∞} (a : ℝ≥0∞) :
    P {ω | a ≤ f ω + g ω + h ω}
      ≤ P {ω | a / 3 ≤ f ω} + P {ω | a / 3 ≤ g ω} + P {ω | a / 3 ≤ h ω} := by
  refine (measure_mono (t := {ω | a / 3 ≤ f ω} ∪ {ω | a / 3 ≤ g ω} ∪ {ω | a / 3 ≤ h ω})
    fun ω hω ↦ ?_).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  change a ≤ f ω + g ω + h ω at hω
  by_contra hc
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hc
  exact absurd (hω.trans_lt ((ENNReal.add_lt_add (ENNReal.add_lt_add hc.1.1 hc.1.2)
    hc.2).trans_eq (ENNReal.add_thirds a))) (lt_irrefl a)

/-- A finite sum of nonnegative random variables which tend to `0` in probability tends to `0` in
probability. -/
lemma _root_.MeasureTheory.tendsto_measure_le_finsetSum {α κ : Type*} {l : Filter α}
    {f : κ → α → Ω → ℝ≥0∞} (s : Finset κ)
    (hf : ∀ k ∈ s, ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun a ↦ P {ω | ε ≤ f k a ω}) l (𝓝 0))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun a ↦ P {ω | ε ≤ ∑ k ∈ s, f k a ω}) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty => simpa [hε.ne'] using tendsto_const_nhds
  | insert k s hk ih =>
    have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
    have h_lim := (hf k (Finset.mem_insert_self k s) _ hε2).add
      (ih (fun k' hk' ↦ hf k' (Finset.mem_insert_of_mem hk')) hε2)
    rw [add_zero] at h_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_lim
      (fun _ ↦ zero_le) fun a ↦ ?_
    simp_rw [Finset.sum_insert hk]
    exact measure_le_add_le_add ε

/-- **Extraction of a fast subsequence** (Borel-Cantelli): if for every `j` the random variables
`Q j n m` tend to `0` in probability as `n, m → ∞`, then for any positive `e` with `∑ e j < ∞`
there is a strictly increasing `φ` such that almost surely `Q j (φ (j + 1)) (φ j) < e j` for all
large `j`. -/
lemma _root_.MeasureTheory.exists_strictMono_ae_eventually_lt {Q : ℕ → ℕ → ℕ → Ω → ℝ≥0∞}
    (hQ : ∀ j (ε : ℝ≥0∞), 0 < ε →
      Tendsto (fun p : ℕ × ℕ ↦ P {ω | ε ≤ Q j p.1 p.2 ω}) atTop (𝓝 0))
    {e : ℕ → ℝ≥0∞} (he : ∀ j, 0 < e j) (he_sum : ∑' j, e j ≠ ∞) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, ∀ᶠ j in atTop, Q j (φ (j + 1)) (φ j) ω < e j := by
  -- ranks after which `Q j` is small with high probability
  have hN (j : ℕ) : ∃ N : ℕ, ∀ n m, N ≤ n → N ≤ m → P {ω | e j ≤ Q j n m ω} ≤ e j := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hQ j (e j) (he j)).eventually (ge_mem_nhds (he j)))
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
  set E : ℕ → Set Ω := fun j ↦ {ω | e j ≤ Q j (φ (j + 1)) (φ j) ω}
  have hE (j : ℕ) : P (E j) ≤ e j :=
    hN j _ _ ((hφ_ge j).trans (hφ_mono.monotone (Nat.le_succ j))) (hφ_ge j)
  have h_sum : ∑' j, P (E j) ≠ ∞ := ne_top_of_le_ne_top he_sum (tsum_le_tsum hE)
  refine ⟨φ, hφ_mono, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_limsup_atTop_eq_zero h_sum)] with ω hω
  rw [mem_limsup_iff_frequently_mem, not_frequently] at hω
  filter_upwards [hω] with j hj
  exact not_le.1 hj

/-- **Almost sure convergence implies convergence in probability**, for a family of random
variables indexed by pairs `(n, m)` with `n, m → ∞`. -/
lemma _root_.MeasureTheory.tendsto_measure_le_of_ae_tendsto_zero [IsFiniteMeasure P]
    {f : ℕ → ℕ → Ω → ℝ≥0∞} (hf : ∀ n m, Measurable (f n m))
    (h : ∀ᵐ ω ∂P, Tendsto (fun p : ℕ × ℕ ↦ f p.1 p.2 ω) atTop (𝓝 0)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun p : ℕ × ℕ ↦ P {ω | ε ≤ f p.1 p.2 ω}) atTop (𝓝 0) := by
  -- the suprema `g N = sup_{n, m ≥ N} f n m` decrease to `0`
  set g : ℕ → Ω → ℝ≥0∞ := fun N ω ↦ ⨆ p ∈ {p : ℕ × ℕ | N ≤ p.1 ∧ N ≤ p.2}, f p.1 p.2 ω
  have hg_meas (N : ℕ) : Measurable (g N) :=
    Measurable.biSup _ (Set.to_countable _) fun p _ ↦ hf p.1 p.2
  have hg_anti : Antitone fun N ↦ {ω | ε ≤ g N ω} := fun N N' hNN' ω (hω : ε ≤ g N' ω) ↦
    hω.trans (biSup_mono fun p hp ↦ ⟨hNN'.trans hp.1, hNN'.trans hp.2⟩)
  have h_null : P (⋂ N, {ω | ε ≤ g N ω}) = 0 := by
    obtain ⟨δ, hδ0, hδε⟩ := exists_between hε
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 h)
    intro h_lim
    obtain ⟨⟨N₁, N₂⟩, hN⟩ := eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1 h_lim) δ hδ0)
    have h_le : g (max N₁ N₂) ω ≤ δ := iSup₂_le fun p hp ↦
      hN p ⟨(le_max_left _ _).trans hp.1, (le_max_right _ _).trans hp.2⟩
    exact absurd ((mem_iInter.1 hω (max N₁ N₂)).trans h_le) (not_le.2 hδε)
  have h_lim : Tendsto (fun N ↦ P {ω | ε ≤ g N ω}) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := P)
      (fun N ↦ (measurableSet_le measurable_const (hg_meas N)).nullMeasurableSet) hg_anti
      ⟨0, measure_ne_top P _⟩
    rwa [h_null] at this
  have h_min : Tendsto (fun p : ℕ × ℕ ↦ min p.1 p.2) atTop atTop :=
    tendsto_atTop.2 fun N ↦ (eventually_ge_atTop (N, N)).mono fun p hp ↦ le_min hp.1 hp.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h_lim.comp h_min)
    (fun _ ↦ zero_le) fun p ↦ measure_mono fun ω (hω : ε ≤ f p.1 p.2 ω) ↦ ?_
  exact hω.trans (le_biSup (f := fun q : ℕ × ℕ ↦ f q.1 q.2 ω)
    (show p ∈ {q : ℕ × ℕ | min p.1 p.2 ≤ q.1 ∧ min p.1 p.2 ≤ q.2} from
      ⟨min_le_left _ _, min_le_right _ _⟩))

end Auxiliary

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-! ### Refined domination bounds -/

section Domination

/-- **Stopping at the first exit from a ball**: for an adapted process `U` with càdlàg paths,
vanishing at `⊥`, with jumps bounded by `c`, the first time `ρ` at which `|U| ≥ a` is a stopping
time, `|U| < a` before `ρ`, `|U| ≤ a + c` up to `ρ`, and `|U_t| ≥ a` for some `t ≤ T` on
`{ρ ≤ T}`. -/
lemma exists_isStoppingTime_abs_lt_and_abs_le_add {U : ι → Ω → ℝ} (hU : StronglyAdapted 𝓕 U)
    (hU_cadlag : ∀ ω, IsCadlag (U · ω)) (hU_bot : ∀ᵐ ω ∂P, U ⊥ ω = 0) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ᵐ ω ∂P, ∀ t, |Δ (U · ω) t| ≤ c) {a : ℝ} (ha : 0 ≤ a) :
    ∃ ρ : Ω → WithTop ι, IsStoppingTime 𝓕 ρ ∧
      (∀ ω (t : ι), (t : WithTop ι) < ρ ω → |U t ω| < a) ∧
      (∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) ≤ ρ ω → |U t ω| ≤ a + c) ∧
      ∀ ω (T : ι), ρ ω ≤ T → ∃ t ≤ T, a ≤ |U t ω| := by
  have hU_prog : IsStronglyProgressive 𝓕 fun t ω ↦ ‖U t ω‖ := fun i ↦
    ((hU.isStronglyProgressive_of_rightContinuous fun ω ↦ (hU_cadlag ω).isRightContinuous) i).norm
  set ρ : Ω → WithTop ι := fun ω ↦ Function.hittingAfter (fun t ↦ ‖U t ω‖) (Ici a) ⊥
  have hρ : IsStoppingTime 𝓕 ρ := hU_prog.isStoppingTime_hittingAfter P measurableSet_Ici ⊥
  -- before `ρ`, `|U| < a`
  have h_lt (ω : Ω) (t : ι) (ht : (t : WithTop ι) < ρ ω) : |U t ω| < a := by
    by_contra h
    rw [not_lt] at h
    exact absurd (Function.hittingAfter_le_of_mem (f := fun t ↦ ‖U t ω‖) bot_le
      (show ‖U t ω‖ ∈ Ici a from h)) (not_le.2 ht)
  refine ⟨ρ, hρ, h_lt, ?_, fun ω T hρT ↦ ?_⟩
  · filter_upwards [hU_bot, hc] with ω h_bot hω t ht
    rcases ht.lt_or_eq with ht | ht
    · exact (h_lt ω t ht).le.trans (le_add_of_nonneg_right hc0)
    have h_left : ‖U t ω - Δ (U · ω) t‖ ≤ a :=
      (hU_cadlag ω).norm_sub_jump_le_of_forall_lt (fun s hs ↦
        (h_lt ω s ((WithTop.coe_lt_coe.2 hs).trans_eq ht)).le) (by simpa [h_bot] using ha)
    calc |U t ω| = ‖(U t ω - Δ (U · ω) t) + Δ (U · ω) t‖ := by rw [sub_add_cancel, Real.norm_eq_abs]
      _ ≤ ‖U t ω - Δ (U · ω) t‖ + ‖Δ (U · ω) t‖ := norm_add_le _ _
      _ ≤ a + c := add_le_add h_left ((Real.norm_eq_abs _).trans_le (hω t))
  · obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hρT)
    refine ⟨x, WithTop.coe_le_coe.1 (hx ▸ hρT), ?_⟩
    have h_mem := Function.hittingAfter_mem_of_isClosed (f := fun t ↦ ‖U t ω‖)
      (fun s ↦ (continuous_norm.continuousAt).comp_continuousWithinAt
        ((hU_cadlag ω).isRightContinuous s)) isClosed_Ici hx.symm
    simpa [Real.norm_eq_abs] using h_mem

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- **Domination of an increasing process by an integrable bound**: let `U = L + C` up to
indistinguishability, with `L` a local martingale vanishing at `⊥` and `C` an adapted process
with nonnegative right-continuous paths. If `U_t ≤ g` for `t ≤ T` up to a stopping time `ρ`, for a
nonnegative integrable `g`, then `P(C_T ≥ b) ≤ P(ρ ≤ T) + E[g] / b`. -/
lemma measure_le_add_div_of_isLocalMartingale_of_le {U L C : ι → Ω → ℝ}
    (hL : IsLocalMartingale L 𝓕 P) (hL_bot : ∀ᵐ ω ∂P, L ⊥ ω = 0) (hC : StronglyAdapted 𝓕 C)
    (hC_rc : ∀ ω, IsRightContinuous (C · ω)) (hC_nonneg : ∀ t ω, 0 ≤ C t ω)
    (hULC : ∀ᵐ ω ∂P, ∀ t, U t ω = L t ω + C t ω)
    {ρ : Ω → WithTop ι} (hρ : IsStoppingTime 𝓕 ρ) (T : ι) {g : Ω → ℝ} (hg : Integrable g P)
    (hg0 : ∀ ω, 0 ≤ g ω)
    (hUg : ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) ≤ ρ ω → t ≤ T → U t ω ≤ g ω) {b : ℝ≥0∞}
    (hb : b ≠ 0) :
    P {ω | b ≤ ENNReal.ofReal (C T ω)}
      ≤ P {ω | ρ ω ≤ T} + (∫⁻ ω, ENNReal.ofReal (g ω) ∂P) / b := by
  obtain ⟨σ, hσ, hσL⟩ := hL
  simp only [stoppedProcess_indicator_eq_stopIndicator] at hσL
  -- the stopped processes at `ρ ⊓ σ k`
  set τ : ℕ → Ω → WithTop ι := fun k ↦ ρ ⊓ σ k
  have hτ (k : ℕ) : IsStoppingTime 𝓕 (τ k) := hρ.min (hσ.isStoppingTime k)
  have hM (k : ℕ) : Martingale (stopIndicator (τ k) L) 𝓕 P := by
    have h := (isStable_martingale (P := P) (𝓕 := 𝓕) _ (hσL k) ρ hρ).1
    rwa [stoppedProcess_indicator_eq_stopIndicator, stopIndicator_stopIndicator] at h
  have hCk_meas (k : ℕ) : StronglyMeasurable (stopIndicator (τ k) C T) :=
    ((stronglyAdapted_stopIndicator hC hC_rc (hτ k)) T).mono (𝓕.le T)
  have hU_le (k : ℕ) : ∀ᵐ ω ∂P, stopIndicator (τ k) U T ω ≤ g ω := by
    filter_upwards [hUg] with ω hω
    rw [stopIndicator_apply]
    split_ifs with h
    · have h_ne : min (T : WithTop ι) (τ k ω) ≠ ⊤ :=
        ((min_le_left _ _).trans_lt (WithTop.coe_lt_top T)).ne
      refine hω _ ?_ ?_
      · rw [WithTop.coe_untopA h_ne]
        exact (min_le_right _ _).trans (min_le_left _ _)
      · rw [← WithTop.coe_le_coe, WithTop.coe_untopA h_ne]
        exact min_le_left _ _
    · exact hg0 ω
  have h_sum (k : ℕ) : ∀ᵐ ω ∂P, stopIndicator (τ k) U T ω
      = stopIndicator (τ k) L T ω + stopIndicator (τ k) C T ω := by
    filter_upwards [hULC] with ω hω
    simp only [stopIndicator_apply]
    split_ifs
    · exact hω _
    · simp
  -- `E[C_{T ∧ ρ ∧ σ k}] ≤ E[g]`
  have h_int_L (k : ℕ) : Integrable (stopIndicator (τ k) L T) P := (hM k).integrable T
  have h_mean (k : ℕ) : ∫ ω, stopIndicator (τ k) L T ω ∂P = 0 := by
    rw [← setIntegral_univ, ← (hM k).setIntegral_eq bot_le MeasurableSet.univ, setIntegral_univ]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hL_bot] with ω hω
    rw [stopIndicator_apply]
    split_ifs
    · have h_min : min ((⊥ : ι) : WithTop ι) (τ k ω) = ((⊥ : ι) : WithTop ι) :=
        min_eq_left (by simp)
      rw [h_min, WithTop.untopA_coe, hω]
      rfl
    · rfl
  have h_C_le (k : ℕ) : ∫⁻ ω, ENNReal.ofReal (stopIndicator (τ k) C T ω) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (g ω) ∂P := by
    have hCk_nonneg (ω : Ω) : 0 ≤ stopIndicator (τ k) C T ω := by
      rw [stopIndicator_apply]
      split_ifs
      · exact hC_nonneg _ ω
      · exact le_rfl
    have hCk_int : Integrable (stopIndicator (τ k) C T) P := by
      refine Integrable.mono' ((h_int_L k).norm.add hg) (hCk_meas k).aestronglyMeasurable ?_
      filter_upwards [h_sum k, hU_le k] with ω h1 h2
      rw [Real.norm_of_nonneg (hCk_nonneg ω), Pi.add_apply, Real.norm_eq_abs]
      linarith [neg_abs_le (stopIndicator (τ k) L T ω)]
    rw [← ofReal_integral_eq_lintegral_ofReal hCk_int (ae_of_all _ hCk_nonneg),
      ← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ hg0)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hUk_int : Integrable (stopIndicator (τ k) U T) P :=
      ((h_int_L k).add hCk_int).congr (by filter_upwards [h_sum k] with ω hω using hω.symm)
    calc ∫ ω, stopIndicator (τ k) C T ω ∂P
        = ∫ ω, (stopIndicator (τ k) U T ω - stopIndicator (τ k) L T ω) ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [h_sum k] with ω hω
          rw [hω]
          ring
      _ = ∫ ω, stopIndicator (τ k) U T ω ∂P := by
          rw [integral_sub hUk_int (h_int_L k), h_mean k, sub_zero]
      _ ≤ ∫ ω, g ω ∂P := integral_mono_ae hUk_int hg (hU_le k)
  exact measure_le_add_div_of_lintegral_stopIndicator_le hC hC_rc hρ hσ.isStoppingTime
    hσ.tendsto_top T h_C_le hb

/-- **Domination of an increasing process, with bounded jumps**, refining
`measure_le_add_div_of_jump_le`: let `U = L + C` up to indistinguishability, with `L` a local
martingale vanishing at `⊥` and `C` an adapted process with nonnegative right-continuous paths, and
let `U` have càdlàg paths vanishing at `⊥` and jumps bounded by `c`. For `a ≥ 0`, with
`p = P(sup_{t ≤ T} |U_t| ≥ a)`, `P(C_T ≥ b) ≤ p + (a P(Ω) + c p) / b`: the jump bound only matters
on the event where `U` leaves the ball of radius `a`. -/
lemma measure_le_add_add_mul_div_of_jump_le {U L C : ι → Ω → ℝ}
    (hL : IsLocalMartingale L 𝓕 P) (hL_bot : ∀ᵐ ω ∂P, L ⊥ ω = 0) (hU : StronglyAdapted 𝓕 U)
    (hU_cadlag : ∀ ω, IsCadlag (U · ω)) (hU_bot : ∀ᵐ ω ∂P, U ⊥ ω = 0)
    (hC : StronglyAdapted 𝓕 C) (hC_rc : ∀ ω, IsRightContinuous (C · ω))
    (hC_nonneg : ∀ t ω, 0 ≤ C t ω) (hULC : ∀ᵐ ω ∂P, ∀ t, U t ω = L t ω + C t ω) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ᵐ ω ∂P, ∀ t, |Δ (U · ω) t| ≤ c) {a : ℝ} (ha : 0 ≤ a) (T : ι)
    {b : ℝ≥0∞} (hb : b ≠ 0) :
    P {ω | b ≤ ENNReal.ofReal (C T ω)} ≤
      P {ω | ENNReal.ofReal a ≤ ⨆ (t : ι) (_ : t ≤ T), ‖U t ω‖ₑ}
        + (ENNReal.ofReal a * P univ + ENNReal.ofReal c
          * P {ω | ENNReal.ofReal a ≤ ⨆ (t : ι) (_ : t ≤ T), ‖U t ω‖ₑ}) / b := by
  obtain ⟨ρ, hρ, hρ_lt, hρ_le, hρ_T⟩ :=
    exists_isStoppingTime_abs_lt_and_abs_le_add hU hU_cadlag hU_bot hc0 hc ha
  set S : Set Ω := {ω | ρ ω ≤ T}
  have hS : MeasurableSet S := 𝓕.le T _ (hρ.measurableSet_le T)
  have hS_le : P S ≤ P {ω | ENNReal.ofReal a ≤ ⨆ (t : ι) (_ : t ≤ T), ‖U t ω‖ₑ} := by
    refine measure_mono fun ω hω ↦ ?_
    obtain ⟨t, htT, ht⟩ := hρ_T ω T hω
    change ENNReal.ofReal a ≤ ⨆ (t : ι) (_ : t ≤ T), ‖U t ω‖ₑ
    refine le_trans ?_ (le_iSup₂ (f := fun (t : ι) (_ : t ≤ T) ↦ ‖U t ω‖ₑ) t htT)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ht
  -- the bound `g = a + c 1_{ρ ≤ T}`
  set g : Ω → ℝ := fun ω ↦ a + S.indicator (fun _ ↦ c) ω with hg_def
  have hg : Integrable g P := (integrable_const a).add ((integrable_const c).indicator hS)
  have hg0 (ω : Ω) : 0 ≤ g ω := add_nonneg ha (Set.indicator_nonneg (fun _ _ ↦ hc0) ω)
  have hUg : ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) ≤ ρ ω → t ≤ T → U t ω ≤ g ω := by
    filter_upwards [hρ_le] with ω hω t ht htT
    change U t ω ≤ a + S.indicator (fun _ ↦ c) ω
    by_cases hωS : ω ∈ S
    · rw [indicator_of_mem hωS]
      exact (le_abs_self _).trans (hω t ht)
    · rw [indicator_of_notMem hωS, add_zero]
      exact (le_abs_self _).trans
        (hρ_lt ω t ((WithTop.coe_le_coe.2 htT).trans_lt (not_le.1 hωS))).le
  have h_int : ∫⁻ ω, ENNReal.ofReal (g ω) ∂P
      = ENNReal.ofReal a * P univ + ENNReal.ofReal c * P S := by
    have h_eq (ω : Ω) : ENNReal.ofReal (g ω)
        = ENNReal.ofReal a + S.indicator (fun _ ↦ ENNReal.ofReal c) ω := by
      rw [hg_def, ENNReal.ofReal_add ha (Set.indicator_nonneg (fun _ _ ↦ hc0) ω)]
      by_cases hωS : ω ∈ S <;> simp [hωS]
    simp_rw [h_eq]
    rw [lintegral_add_left measurable_const, lintegral_const, lintegral_indicator_const hS]
  calc P {ω | b ≤ ENNReal.ofReal (C T ω)}
      ≤ P S + (∫⁻ ω, ENNReal.ofReal (g ω) ∂P) / b :=
        measure_le_add_div_of_isLocalMartingale_of_le hL hL_bot hC hC_rc hC_nonneg hULC hρ T hg
          hg0 hUg hb
    _ ≤ _ := by
        rw [h_int]
        gcongr

/-- **Domination of the quadratic variations** of a locally square-integrable martingale `W`
vanishing at `⊥`, with jumps bounded by `c`, refining
`measure_le_add_div_of_isLocallySquareIntegrable`: for `a ≥ 0`, with
`p = P(sup_{t ≤ T} |W_t| ≥ a)`,
`P(⟨W⟩_T + ∑_{s ≤ T} |ΔW_s|² ≥ b) ≤ p + 2 (a² P(Ω) + (a + c)² p) / b`. -/
lemma measure_le_add_mul_add_mul_div_of_isLocallySquareIntegrable {W : ι → Ω → ℝ}
    (hW : IsLocallySquareIntegrable W 𝓕 P) (hW_ad : StronglyAdapted 𝓕 W)
    (hW_cadlag : ∀ ω, IsCadlag (W · ω)) (hW_bot : ∀ᵐ ω ∂P, W ⊥ ω = 0) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ᵐ ω ∂P, ∀ t, |Δ (W · ω) t| ≤ c) {a : ℝ} (ha : 0 ≤ a) (T : ι) {b : ℝ≥0∞}
    (hb : b ≠ 0) :
    P {ω | b ≤ ENNReal.ofReal (predQuadVariation W P 𝓕 T ω + jumpSqSumReal W T ω)} ≤
      P {ω | ENNReal.ofReal a ≤ ⨆ (t : ι) (_ : t ≤ T), ‖W t ω‖ₑ}
        + 2 * (ENNReal.ofReal (a ^ 2) * P univ + ENNReal.ofReal ((a + c) ^ 2)
          * P {ω | ENNReal.ofReal a ≤ ⨆ (t : ι) (_ : t ≤ T), ‖W t ω‖ₑ}) / b := by
  obtain ⟨ρ, hρ, hρ_lt, hρ_le, hρ_T⟩ :=
    exists_isStoppingTime_abs_lt_and_abs_le_add hW_ad hW_cadlag hW_bot hc0 hc ha
  obtain ⟨σ, hσ, hσW⟩ := id hW
  simp only [stoppedProcess_indicator_eq_stopIndicator] at hσW
  have h_fin := hW.ae_jumpSqSum_ne_top
  set S : Set Ω := {ω | ρ ω ≤ T}
  have hS : MeasurableSet S := 𝓕.le T _ (hρ.measurableSet_le T)
  have hS_le : P S ≤ P {ω | ENNReal.ofReal a ≤ ⨆ (t : ι) (_ : t ≤ T), ‖W t ω‖ₑ} := by
    refine measure_mono fun ω hω ↦ ?_
    obtain ⟨t, htT, ht⟩ := hρ_T ω T hω
    change ENNReal.ofReal a ≤ ⨆ (t : ι) (_ : t ≤ T), ‖W t ω‖ₑ
    refine le_trans ?_ (le_iSup₂ (f := fun (t : ι) (_ : t ≤ T) ↦ ‖W t ω‖ₑ) t htT)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ht
  set C : ι → Ω → ℝ := fun t ω ↦ predQuadVariation W P 𝓕 t ω + jumpSqSumReal W t ω
  have hC : StronglyAdapted 𝓕 C :=
    isStronglyPredictable_predQuadVariation.stronglyAdapted.add
      (hW_ad.jumpSqSumReal hW_cadlag h_fin)
  have hC_rc (ω : Ω) : IsRightContinuous (C · ω) :=
    (isCadlag_predQuadVariation ω).isRightContinuous.add (isRightContinuous_jumpSqSumReal ω)
  set B₀ : ℝ≥0∞ := ENNReal.ofReal (a ^ 2) * P univ + ENNReal.ofReal ((a + c) ^ 2) * P S
  refine (measure_le_add_div_of_lintegral_stopIndicator_le hC hC_rc hρ hσ.isStoppingTime
    hσ.tendsto_top T (B := 2 * B₀) (fun k ↦ ?_) hb).trans
    (add_le_add hS_le (by gcongr; exact add_le_add le_rfl (mul_le_mul' le_rfl hS_le)))
  -- the stopped martingale `W^τ`, with `τ = ρ ⊓ σ k`
  set τ := ρ ⊓ σ k
  have hτ : IsStoppingTime 𝓕 τ := hρ.min (hσ.isStoppingTime k)
  have hWτ : IsSquareIntegrable (stopIndicator τ W) 𝓕 P := by
    have := isStable_isSquareIntegrable _ (hσW k) ρ hρ
    rwa [stoppedProcess_indicator_eq_stopIndicator, stopIndicator_stopIndicator] at this
  -- `|W^τ_T| ≤ a` if `ρ > T`, and `≤ a + c` otherwise
  have hWτ_le : ∀ᵐ ω ∂P, ‖stopIndicator τ W T ω‖ₑ ^ 2
      ≤ ENNReal.ofReal (a ^ 2) + S.indicator (fun _ ↦ ENNReal.ofReal ((a + c) ^ 2)) ω := by
    filter_upwards [hρ_le] with ω hω
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
    rw [stopIndicator_apply]
    split_ifs with h
    · have h_ne : min (T : WithTop ι) (τ ω) ≠ ⊤ :=
        ((min_le_left _ _).trans_lt (WithTop.coe_lt_top T)).ne
      have h_le_ρ : (((min (T : WithTop ι) (τ ω)).untopA : ι) : WithTop ι) ≤ ρ ω := by
        rw [WithTop.coe_untopA h_ne]
        exact (min_le_right _ _).trans (min_le_left _ _)
      by_cases hωS : ω ∈ S
      · rw [indicator_of_mem hωS]
        refine le_add_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) ?_ 2))
        exact hω _ h_le_ρ
      · rw [indicator_of_notMem hωS, add_zero]
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) ?_ 2)
        refine (hρ_lt ω _ (lt_of_le_of_lt ?_ (not_le.1 hωS))).le
        rw [WithTop.coe_untopA h_ne]
        exact min_le_left _ _
    · simp only [abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        ENNReal.ofReal_zero]
      exact zero_le
  have hWτ_bot : ∀ᵐ ω ∂P, stopIndicator τ W ⊥ ω = 0 := by
    filter_upwards [hW_bot] with ω hω
    rw [stopIndicator_apply]
    split_ifs
    · have h_min : min ((⊥ : ι) : WithTop ι) (τ ω) = ((⊥ : ι) : WithTop ι) :=
        min_eq_left (by simp)
      rw [h_min, WithTop.untopA_coe, hω]
    · rfl
  have h_mass : ∫⁻ ω, ‖stopIndicator τ W T ω‖ₑ ^ 2 ∂P ≤ B₀ := by
    refine (lintegral_mono_ae hWτ_le).trans (le_of_eq ?_)
    rw [lintegral_add_left measurable_const, lintegral_const, lintegral_indicator_const hS]
  -- `E ⟨W^τ⟩_T ≤ E |W^τ_T|²`
  have h_pqv : ∫⁻ ω, ENNReal.ofReal (predQuadVariation (stopIndicator τ W) P 𝓕 T ω) ∂P
      ≤ ∫⁻ ω, ‖stopIndicator τ W T ω‖ₑ ^ 2 ∂P := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hWτ.integrable_predQuadVariation T)
      (ae_of_all _ fun ω ↦ predQuadVariation_nonneg T ω)]
    have h_sq : Integrable (fun ω ↦ ‖stopIndicator τ W T ω‖ ^ 2) P := hWτ.integrable_sq T
    calc ENNReal.ofReal (∫ ω, predQuadVariation (stopIndicator τ W) P 𝓕 T ω ∂P)
        ≤ ENNReal.ofReal (∫ ω, ‖stopIndicator τ W T ω‖ ^ 2 ∂P) :=
          ENNReal.ofReal_le_ofReal (hWτ.integral_predQuadVariation_le T)
      _ = ∫⁻ ω, ‖stopIndicator τ W T ω‖ₑ ^ 2 ∂P := by
          rw [ofReal_integral_eq_lintegral_ofReal h_sq (ae_of_all _ fun ω ↦ by positivity)]
          refine lintegral_congr fun ω ↦ ?_
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  -- `E ∑_{s ≤ T} |ΔW^τ_s|² ≤ E |W^τ_T|²`
  have h_jump : ∫⁻ ω, jumpSqSum (stopIndicator τ W) T ω ∂P
      ≤ ∫⁻ ω, ‖stopIndicator τ W T ω‖ₑ ^ 2 ∂P := by
    refine (hWτ.lintegral_jumpSqSum_le T).trans (le_of_eq (lintegral_congr_ae ?_))
    filter_upwards [hWτ_bot] with ω hω
    rw [hω, sub_zero]
  -- the stopped process `C^τ`
  have h_pt : ∀ᵐ ω ∂P, ENNReal.ofReal (stopIndicator τ C T ω)
      ≤ ENNReal.ofReal (predQuadVariation (stopIndicator τ W) P 𝓕 T ω)
        + jumpSqSum (stopIndicator τ W) T ω := by
    filter_upwards [predQuadVariation_stopIndicator hW hW_cadlag hτ, h_fin] with ω hQ hω
    rw [hQ T, jumpSqSum_stopIndicator, stopIndicator_apply, stopIndicator_apply,
      stopIndicator_apply]
    split_ifs
    · refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_)
      rw [jumpSqSumReal_of_ne_top hω, ENNReal.ofReal_toReal (hω _)]
    · simp
  calc ∫⁻ ω, ENNReal.ofReal (stopIndicator τ C T ω) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (predQuadVariation (stopIndicator τ W) P 𝓕 T ω)
        + jumpSqSum (stopIndicator τ W) T ω) ∂P := lintegral_mono_ae h_pt
    _ = ∫⁻ ω, ENNReal.ofReal (predQuadVariation (stopIndicator τ W) P 𝓕 T ω) ∂P
        + ∫⁻ ω, jumpSqSum (stopIndicator τ W) T ω ∂P :=
      lintegral_add_left ((isStronglyPredictable_predQuadVariation.stronglyAdapted T).mono
        (𝓕.le T)).measurable.ennreal_ofReal _
    _ ≤ B₀ + B₀ := add_le_add (h_pqv.trans h_mass) (h_jump.trans h_mass)
    _ = 2 * B₀ := (two_mul _).symm

end Domination

/-! ### Domination along a decomposition with bounded jumps

Generalizations of the estimates of `BrownianMotion.SemimartingaleIntegral.Memin` to a jump bound
`κ` and to the refined domination bounds. -/

section Estimates

variable {X : ι → Ω → ℝ}

/-- **Domination of `∫ |V'| d|A|`** (Mémin), for a bounded predictable `V'` with `Z = ∫ V' dX`,
along a decomposition `X - J = (X - J)_⊥ + M + A` with `A` predictable and `|V' Δ(X - J)| ≤ κ`, `K₀`
being a predictable sign with `∫ K₀ dA = |A|`. For `K = ± K₀` with the sign of `V'`,
`∫ K dZ = L + ∫ |V'| d|A| + ∫ K V' dJ` with `L` a local martingale, so that the refined domination
lemma `measure_le_add_add_mul_div_of_jump_le` bounds `P(∫_{(⊥, T]} |V'| d|A| ≥ b)` by
`p + (a P(Ω) + κ p) / b`, where `p` is the probability that `∫ K dZ` plus `∫_{(⊥, T]} |V'| d|J|` is
at least `a` on `[⊥, T]`. This generalizes a private lemma of
`BrownianMotion.SemimartingaleIntegral.Memin` (where `κ = 1`). -/
lemma exists_measure_le_setLIntegral_variationProcess (hX : IsSemimartingale X 𝓕 P)
    {J M A : ι → Ω → ℝ} (hJ_ad : StronglyAdapted 𝓕 J) (hJ_fv : HasFiniteVariation J)
    (hd : IsSemimartingaleDecomposition (fun t ω ↦ X t ω - J t ω) M A 𝓕 P)
    (hM_loc : IsLocallySquareIntegrable M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hA_pred : IsStronglyPredictable 𝓕 A)
    {K₀ : ι → Ω → ℝ} (hK₀ : IsStronglyPredictable 𝓕 K₀) (hK₀_le : ∀ t ω, |K₀ t ω| ≤ 1)
    (hK₀A : ∀ᵐ ω ∂P, ∀ t, stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ) K₀ A t ω
      = variationProcess A ⊥ t ω)
    {V' : ι → Ω → ℝ} (hV' : IsStronglyPredictable 𝓕 V') {c : ℝ} (hV'_le : ∀ t ω, |V' t ω| ≤ c)
    {κ : ℝ} (hκ : 0 ≤ κ) (h_jump : ∀ᵐ ω ∂P, ∀ s, |V' s ω * (Δ (X · ω) s - Δ (J · ω) s)| ≤ κ)
    {Z : ι → Ω → ℝ} (hZ : IsSemimartingale Z 𝓕 P)
    (hZ_eq : ∀ᵐ ω ∂P, ∀ t, Z t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) V' X 𝓕 P t ω)
    (T : ι) {a : ℝ} (ha : 0 ≤ a) {b : ℝ≥0∞} (hb : b ≠ 0) :
    ∃ K : ι → Ω → ℝ, IsStronglyPredictable 𝓕 K ∧ (∀ t ω, |K t ω| ≤ 1) ∧
      P {ω | b ≤ ∫⁻ s in Ioc ⊥ T, ‖V' s ω‖ₑ ∂(stieltjesMeasureOfMono (variationProcess A ⊥ · ω))}
      ≤ P {ω | ENNReal.ofReal a ≤ (⨆ (t : ι) (_ : t ≤ T),
          ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K Z 𝓕 P t ω‖ₑ)
          + ∫⁻ s in Ioc ⊥ T, ‖V' s ω‖ₑ ∂(stieltjesMeasureOfMono (variationProcess J ⊥ · ω))}
        + (ENNReal.ofReal a * P univ + ENNReal.ofReal κ * P {ω | ENNReal.ofReal a ≤
          (⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K Z 𝓕 P t ω‖ₑ)
          + ∫⁻ s in Ioc ⊥ T, ‖V' s ω‖ₑ
            ∂(stieltjesMeasureOfMono (variationProcess J ⊥ · ω))}) / b := by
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
  set R := variationProcess A ⊥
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
  have h_jumpU : ∀ᵐ ω ∂P, ∀ t, |Δ (fun t ↦ L t ω + C t ω) t| ≤ κ := by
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
      _ ≤ κ := by
          rw [← abs_mul]
          exact h4 t
  -- the domination lemma
  have h_dom := measure_le_add_add_mul_div_of_jump_le (U := fun t ω ↦ L t ω + C t ω) hL
    (ae_of_all _ fun ω ↦ congrFun hL_bot ω) (hL_ad.add hC_pred.stronglyAdapted)
    (fun ω ↦ (hL_cadlag ω).add (hC_cadlag ω))
    (ae_of_all _ fun ω ↦ by simp [hC_def, congrFun hL_bot ω]) hC_pred.stronglyAdapted
    (fun ω ↦ hC_fv.isRightContinuous ω) hC_nonneg (ae_of_all _ fun ω t ↦ rfl) hκ h_jumpU
    ha T hb
  have h_event : P {ω | ENNReal.ofReal a ≤ ⨆ (t : ι) (_ : t ≤ T), ‖L t ω + C t ω‖ₑ}
      ≤ P {ω | ENNReal.ofReal a ≤ (⨆ (t : ι) (_ : t ≤ T),
          ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K Z 𝓕 P t ω‖ₑ)
          + ∫⁻ s in Ioc ⊥ T, ‖V' s ω‖ₑ
            ∂(stieltjesMeasureOfMono (variationProcess J ⊥ · ω))} := by
    refine measure_mono_ae ?_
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
  -- `C_T` is the integral of `|V'|` against `|A|` on `(⊥, T]`
  have hC_eq (ω : Ω) : ENNReal.ofReal (C T ω)
      = ∫⁻ s in Ioc ⊥ T, ‖V' s ω‖ₑ ∂(stieltjesMeasureOfMono (R · ω)) := by
    have h := ofReal_stieltjesIntegralProcess_eq_setLIntegral hR_fv.isRightContinuous hR_mono
      (h := fun t ω ↦ |V' t ω|) (fun ω ↦ continuous_abs.measurable.comp
        (((hV'.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right).measurable))
      (fun t ω ↦ abs_nonneg _) hV'_le T ω
    rw [ContinuousLinearMap.lsmul_flip_self] at h
    rw [hC_def, h]
    simp_rw [Real.eNorm_eq_ofReal_abs]
  simp_rw [← hC_eq]
  refine h_dom.trans (add_le_add h_event ?_)
  gcongr

/-- **Domination of `∫ |V'|² d(⟨M⟩ + ∑ |ΔM|²)`** (Mémin), for a bounded predictable `V'` with
`Z = ∫ V' dX`, along a decomposition `X - J = (X - J)_⊥ + M + A` with `M` locally square integrable,
`|V' Δ(X - J)| ≤ κ` and `|V' ΔA| ≤ κ`. The locally square-integrable martingale `W = ∫ V' dM` has
jumps bounded by `2 κ`, `⟨W⟩ + ∑ |ΔW|² = ∫ |V'|² d(⟨M⟩ + ∑ |ΔM|²)`, and
`W = ∫ 1 dZ - ∫ V' dA - ∫ V' dJ`, so that
`measure_le_add_mul_add_mul_div_of_isLocallySquareIntegrable` applies. This generalizes a private
lemma of `BrownianMotion.SemimartingaleIntegral.Memin` (where `κ = 1`). -/
lemma measure_le_setLIntegral_sq_of_jump_le (hX : IsSemimartingale X 𝓕 P)
    {J M A : ι → Ω → ℝ} (hJ_ad : StronglyAdapted 𝓕 J) (hJ_fv : HasFiniteVariation J)
    (hd : IsSemimartingaleDecomposition (fun t ω ↦ X t ω - J t ω) M A 𝓕 P)
    (hM_loc : IsLocallySquareIntegrable M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω))
    {V' : ι → Ω → ℝ} (hV' : IsStronglyPredictable 𝓕 V') {c : ℝ} (hV'_le : ∀ t ω, |V' t ω| ≤ c)
    {κ : ℝ} (hκ : 0 ≤ κ) (h_jump : ∀ᵐ ω ∂P, ∀ s,
      |V' s ω * (Δ (X · ω) s - Δ (J · ω) s)| ≤ κ ∧ |V' s ω * Δ (A · ω) s| ≤ κ)
    {Z : ι → Ω → ℝ} (hZ : IsSemimartingale Z 𝓕 P)
    (hZ_eq : ∀ᵐ ω ∂P, ∀ t, Z t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) V' X 𝓕 P t ω)
    (T : ι) {a : ℝ} (ha : 0 ≤ a) {b : ℝ≥0∞} (hb : b ≠ 0) :
    P {ω | b ≤ ∫⁻ s in Ioc ⊥ T, ‖V' s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
        (fun s ↦ predQuadVariation M P 𝓕 s ω + jumpSqSumReal M s ω))}
      ≤ P {ω | ENNReal.ofReal a ≤ (⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral
          (ContinuousLinearMap.lsmul ℝ ℝ) (fun _ _ ↦ (1 : ℝ)) Z 𝓕 P t ω‖ₑ)
          + ∫⁻ s in Ioc ⊥ T, ‖V' s ω‖ₑ ∂(stieltjesMeasureOfMono (variationProcess A ⊥ · ω))
          + ∫⁻ s in Ioc ⊥ T, ‖V' s ω‖ₑ ∂(stieltjesMeasureOfMono (variationProcess J ⊥ · ω))}
        + 2 * (ENNReal.ofReal (a ^ 2) * P univ + ENNReal.ofReal ((a + 2 * κ) ^ 2)
          * P {ω | ENNReal.ofReal a ≤ (⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral
          (ContinuousLinearMap.lsmul ℝ ℝ) (fun _ _ ↦ (1 : ℝ)) Z 𝓕 P t ω‖ₑ)
          + ∫⁻ s in Ioc ⊥ T, ‖V' s ω‖ₑ ∂(stieltjesMeasureOfMono (variationProcess A ⊥ · ω))
          + ∫⁻ s in Ioc ⊥ T, ‖V' s ω‖ₑ
            ∂(stieltjesMeasureOfMono (variationProcess J ⊥ · ω))}) / b := by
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
  have hW_jump_le : ∀ᵐ ω ∂P, ∀ t, |Δ (W · ω) t| ≤ 2 * κ := by
    filter_upwards [hW_jump, h_jump] with ω h1 h2 t
    have h_dec : Δ (M · ω) t = (Δ (X · ω) t - Δ (J · ω) t) - Δ (A · ω) t := by
      rw [← jump_sub ((hX.isCadlag ω).tendsto_nhdsLT t) ((hJ_fv.isCadlag ω).tendsto_nhdsLT t)]
      rw [show ((X · ω) - (J · ω)) = (fun s ↦ X s ω - J s ω) from rfl,
        hd.jump_eq_add hM_cadlag ω t]
      ring
    rw [h1 t, h_dec, mul_sub]
    calc |V' t ω * (Δ (X · ω) t - Δ (J · ω) t) - V' t ω * Δ (A · ω) t|
        ≤ |V' t ω * (Δ (X · ω) t - Δ (J · ω) t)| + |V' t ω * Δ (A · ω) t| := abs_sub _ _
      _ ≤ κ + κ := add_le_add (h2 t).1 (h2 t).2
      _ = 2 * κ := by ring
  have h_dom := measure_le_add_mul_add_mul_div_of_isLocallySquareIntegrable hW_loc hW_ad hW_cadlag
    (ae_of_all _ fun ω ↦ congrFun hW_bot ω) (by positivity : (0 : ℝ) ≤ 2 * κ) hW_jump_le ha T hb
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
  have h_event : P {ω | ENNReal.ofReal a ≤ ⨆ (t : ι) (_ : t ≤ T), ‖W t ω‖ₑ}
      ≤ P {ω | ENNReal.ofReal a ≤ (⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral
          (ContinuousLinearMap.lsmul ℝ ℝ) (fun _ _ ↦ (1 : ℝ)) Z 𝓕 P t ω‖ₑ)
          + ∫⁻ s in Ioc ⊥ T, ‖V' s ω‖ₑ ∂(stieltjesMeasureOfMono (variationProcess A ⊥ · ω))
          + ∫⁻ s in Ioc ⊥ T, ‖V' s ω‖ₑ
            ∂(stieltjesMeasureOfMono (variationProcess J ⊥ · ω))} := by
    refine measure_mono_ae ?_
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
    · exact le_iSup₂ (f := fun (t : ι) (_ : t ≤ T) ↦ ‖stochIntegral
        (ContinuousLinearMap.lsmul ℝ ℝ) (fun _ _ ↦ (1 : ℝ)) Z 𝓕 P t ω‖ₑ) t ht
    · exact enorm_stieltjesIntegralProcess_lsmul_le_setLIntegral hd.hasFiniteVariation
        (fun _ _ ↦ le_rfl) ht ω
    · exact enorm_stieltjesIntegralProcess_lsmul_le_setLIntegral hJ_fv (fun _ _ ↦ le_rfl) ht ω
  refine (measure_mono_ae ?_).trans (h_dom.trans (add_le_add h_event ?_))
  · filter_upwards [h_left] with ω hω h
    change b ≤ _ at h
    rwa [← hω]
  · gcongr

end Estimates

/-! ### The large jumps on a progressive set -/

section LargeJumps

section SumSingleJump

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {T : ℕ → Ω → WithTop ι} {ξ : ℕ → Ω → E}

omit [PolishSpace ι] [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- The variation of the Stieltjes measure on `Iic t` of a path of `Σ_n ξ n 1_{[[T n, ∞[[}`, for
locally finite times `T n`, is at most the finite sum of Dirac masses
`Σ_{T n ≤ t} ‖ξ n‖ δ_{T n}`. -/
lemma variation_stieltjesMeasureIic_sumSingleJump_le [SecondCountableTopology ι]
    (hT : ∀ ω (t : ι), {n | T n ω ≤ t}.Finite) (ω : Ω) (t : ι) :
    (stieltjesMeasureIic (sumSingleJump T ξ · ω) t).variation
      ≤ ∑ n ∈ (hT ω t).toFinset, ‖ξ n ω‖ₑ • Measure.dirac (T n ω).untopA := by
  classical
  set F := (hT ω t).toFinset
  -- on `Iic t`, the path is a finite sum of single jumps
  have h_eq : stieltjesMeasureIic (sumSingleJump T ξ · ω) t
      = stieltjesMeasureIic (∑ n ∈ F, (singleJump (T n) (ξ n) · ω)) t := by
    have h_min : (fun s ↦ sumSingleJump T ξ (min s t) ω)
        = fun s ↦ (∑ n ∈ F, (singleJump (T n) (ξ n) · ω)) (min s t) := by
      funext s
      rw [sumSingleJump_eq_sum hT (min_le_right s t) ω, Finset.sum_apply]
    simp only [stieltjesMeasureIic, h_min]
  have h_fv (s : Finset ℕ) : HasFiniteVariation (∑ n ∈ s, singleJump (T n) (ξ n)) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact hasFiniteVariation_const (0 : E)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hasFiniteVariation_singleJump _ _).add ih
  have h_sum (s : Finset ℕ) : stieltjesMeasureIic (∑ n ∈ s, (singleJump (T n) (ξ n) · ω)) t
      = ∑ n ∈ s, stieltjesMeasureIic (singleJump (T n) (ξ n) · ω) t := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact stieltjesMeasureIic_const (0 : E)
    | insert a s ha ih =>
      have hs := h_fv s
      have h_path : (∑ n ∈ s, (singleJump (T n) (ξ n) · ω))
          = ((∑ n ∈ s, singleJump (T n) (ξ n)) · ω) := by
        funext x
        simp [Finset.sum_apply]
      rw [Finset.sum_insert ha, Finset.sum_insert ha, stieltjesMeasureIic_add
        ((hasFiniteVariation_singleJump _ _).locallyBoundedVariationOn ω)
        ((hasFiniteVariation_singleJump _ _).isRightContinuous ω)
        (h_path ▸ hs.locallyBoundedVariationOn ω) (h_path ▸ hs.isRightContinuous ω), ih]
  -- the variation is at most a finite sum of Dirac masses
  refine VectorMeasure.variation_le_of_forall_eNorm_le fun S hS ↦ ?_
  have h_single (n : ℕ) : ‖stieltjesMeasureIic (singleJump (T n) (ξ n) · ω) t S‖ₑ
      ≤ (‖ξ n ω‖ₑ • Measure.dirac (T n ω).untopA) S := by
    rw [stieltjesMeasureIic_singleJump, smul_apply, Measure.dirac_apply' _ hS,
      smul_eq_mul]
    split_ifs with h
    · by_cases hn : (T n ω).untopA ∈ S
      · rw [VectorMeasure.dirac_apply_of_mem hS hn, indicator_of_mem hn, Pi.one_apply,
          mul_one]
      · rw [VectorMeasure.dirac_apply_of_notMem hn, indicator_of_notMem hn]
        simp
    · simp
  have h_ind (s : Finset ℕ) :
      ‖(∑ n ∈ s, stieltjesMeasureIic (singleJump (T n) (ξ n) · ω) t) S‖ₑ
        ≤ (∑ n ∈ s, ‖ξ n ω‖ₑ • Measure.dirac (T n ω).untopA) S := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply,
        add_apply]
      exact (eNorm_add_le _ _).trans (add_le_add (h_single a) ih)
  rw [h_eq, h_sum]
  exact h_ind F

end SumSingleJump

open Classical in
/-- **The jumps of a càdlàg adapted process on a progressive set**, with a bound on the variation
measure: for a progressive set `J₀` whose sections have finitely many points before any time, there
is an adapted process `J` with finite variation and càdlàg paths, vanishing at `⊥`, with jumps
`ΔJ = 1_{J₀} ΔX`, whose variation measure on `(⊥, t]` is at most `Σ_{s ∈ J₀(ω), s ≤ t} ‖ΔX_s‖ δ_s`.
This refines `exists_jump_eq_ite_mem`: `J` is the sum of the single jumps of `X` at the successive
débuts of `J₀`, whose graphs are disjoint. -/
theorem exists_jump_eq_ite_mem_and_setLIntegral_le (P : Measure Ω) [SFinite P] [𝓕.IsComplete P]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {X : ι → Ω → E}
    (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) {J₀ : Set (ι × Ω)}
    (hJ : ProgMeasurableSet J₀ 𝓕) (hJ_fin : ∀ ω b, ({s | (s, ω) ∈ J₀} ∩ Iic b).Finite) :
    ∃ J : ι → Ω → E, StronglyAdapted 𝓕 J ∧ HasFiniteVariation J ∧ (∀ ω, IsCadlag (J · ω)) ∧
      J ⊥ = 0 ∧ (∀ ω t, Δ (J · ω) t = if (t, ω) ∈ J₀ then Δ (X · ω) t else 0) ∧
      ∀ ω t (f : ι → ℝ≥0∞), ∫⁻ s in Ioc ⊥ t, f s
          ∂(stieltjesMeasureOfMono (variationProcess J ⊥ · ω))
        ≤ ∑ s ∈ (hJ_fin ω t).toFinset, f s * ‖Δ (X · ω) s‖ₑ := by
  classical
  borelize E
  set T : ℕ → Ω → WithTop ι := nthDebut J₀
  have hT_stop (n : ℕ) : IsStoppingTime 𝓕 (T n) := isStoppingTime_nthDebut P hJ n
  have h_disj := pairwise_disjoint_stochGraph_nthDebut hJ_fin
  have h_union : ⋃ n, stochGraph (T n) = J₀ := iUnion_stochGraph_nthDebut hJ_fin
  have h_sub (n : ℕ) : stochGraph (T n) ⊆ J₀ := stochGraph_nthDebut_subset hJ_fin n
  -- only finitely many `T n` are before any time
  have hT_fin : ∀ ω (t : ι), {n | T n ω ≤ t}.Finite := by
    intro ω t
    refine Set.Finite.of_finite_image (f := fun n ↦ T n ω)
      (((hJ_fin ω t).image fun s : ι ↦ (s : WithTop ι)).subset ?_) fun n _ m _ hnm ↦ ?_
    · rintro _ ⟨n, hn, rfl⟩
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1
        (ne_top_of_le_ne_top WithTop.coe_ne_top (show T n ω ≤ t from hn))
      exact ⟨s, ⟨h_sub n (show (s, ω) ∈ stochGraph (T n) from hs),
        WithTop.coe_le_coe.1 (hs ▸ (show T n ω ≤ t from hn))⟩, hs⟩
    · by_contra h
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1
        (ne_top_of_le_ne_top WithTop.coe_ne_top (show T n ω ≤ t from ‹n ∈ _›))
      exact disjoint_left.1 (h_disj h) (show (s, ω) ∈ stochGraph (T n) from hs)
        (show (s, ω) ∈ stochGraph (T m) from hs.trans hnm)
  set ξ : ℕ → Ω → E := fun n ↦ jumpAt X (T n)
  have hJ_fv : HasFiniteVariation (sumSingleJump T ξ) := hasFiniteVariation_sumSingleJump hT_fin
  refine ⟨sumSingleJump T ξ, stronglyAdapted_sumSingleJump hT_fin hT_stop
      fun n ↦ hX.stronglyMeasurable_jumpAt P hX_cadlag (hT_stop n),
    hJ_fv, isCadlag_sumSingleJump hT_fin,
    sumSingleJump_bot hT_fin fun n ω h ↦ by
      change jumpAt X (T n) ω = 0
      rw [jumpAt_of_eq_coe (h.trans WithTop.coe_bot.symm), jump_bot], fun ω t ↦ ?_,
    fun ω t f ↦ ?_⟩
  · by_cases ht : t = ⊥
    · simp [ht]
    split_ifs with hJt
    · have h_mem : (t, ω) ∈ ⋃ n, stochGraph (T n) := by
        rw [h_union]
        exact hJt
      obtain ⟨n, hn⟩ := mem_iUnion.1 h_mem
      rw [jump_sumSingleJump_of_eq hT_fin h_disj hn.symm ht]
      exact jumpAt_of_eq_coe hn.symm
    · refine jump_sumSingleJump_of_forall_ne hT_fin fun n hn ↦ hJt ?_
      exact h_sub n (show (t, ω) ∈ stochGraph (T n) from hn.symm)
  -- the times `T n ≤ t` are finite and in `J₀`
  have h_coe (n : ℕ) (hn : n ∈ (hT_fin ω t).toFinset) :
      ∃ s : ι, (s : WithTop ι) = T n ω ∧ s ≤ t := by
    have hn' : T n ω ≤ t := by simpa using hn
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hn')
    exact ⟨s, hs, WithTop.coe_le_coe.1 (hs ▸ hn')⟩
  calc ∫⁻ s in Ioc ⊥ t, f s ∂(stieltjesMeasureOfMono (variationProcess (sumSingleJump T ξ) ⊥ · ω))
      ≤ ∫⁻ s in Iic t, f s
          ∂(stieltjesMeasureOfMono (variationProcess (sumSingleJump T ξ) ⊥ · ω)) :=
        lintegral_mono_set Ioc_subset_Iic_self
    _ = ∫⁻ s, f s ∂(stieltjesMeasureIic (sumSingleJump T ξ · ω) t).variation := by
        rw [hJ_fv.variation_stieltjesMeasureIic_eq ω t]
    _ ≤ ∫⁻ s, f s ∂(∑ n ∈ (hT_fin ω t).toFinset, ‖ξ n ω‖ₑ • Measure.dirac (T n ω).untopA) :=
        lintegral_mono' (variation_stieltjesMeasureIic_sumSingleJump_le hT_fin ω t) le_rfl
    _ = ∑ n ∈ (hT_fin ω t).toFinset, f (T n ω).untopA * ‖Δ (X · ω) (T n ω).untopA‖ₑ := by
        rw [lintegral_finsetSum_measure]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm]
        obtain ⟨s, hs, -⟩ := h_coe n hn
        change f (T n ω).untopA * ‖jumpAt X (T n) ω‖ₑ = _
        rw [← hs, WithTop.untopA_coe, jumpAt_of_eq_coe hs.symm]
    _ = ∑ s ∈ (hT_fin ω t).toFinset.image (fun n ↦ (T n ω).untopA), f s * ‖Δ (X · ω) s‖ₑ := by
        rw [Finset.sum_image]
        intro n hn m hm hnm
        obtain ⟨s, hs, -⟩ := h_coe n hn
        obtain ⟨r, hr, -⟩ := h_coe m hm
        simp only at hnm
        rw [← hs, ← hr, WithTop.untopA_coe, WithTop.untopA_coe] at hnm
        subst hnm
        by_contra h_ne
        exact disjoint_left.1 (h_disj h_ne) (show (s, ω) ∈ stochGraph (T n) from hs)
          (show (s, ω) ∈ stochGraph (T m) from hr)
    _ ≤ ∑ s ∈ (hJ_fin ω t).toFinset, f s * ‖Δ (X · ω) s‖ₑ := by
        refine Finset.sum_le_sum_of_subset fun s hs ↦ ?_
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hs
        obtain ⟨r, hr, hrt⟩ := h_coe n hn
        rw [← hr, WithTop.untopA_coe, Finite.mem_toFinset]
        exact ⟨h_sub n (show (r, ω) ∈ stochGraph (T n) from hr), hrt⟩

end LargeJumps

/-! ### Null integrands -/

section Null

omit [BorelSpace ι] in
/-- `Ioi ⊥` is the union of the intervals `(⊥, u k]` for times `u k → ∞`: if the integrals of `f`
on all the intervals `(⊥, t]` vanish, so does its integral on `Ioi ⊥`. -/
lemma _root_.MeasureTheory.setLIntegral_Ioi_bot_eq_zero_of_forall_Ioc {μ : Measure ι} {f : ι → ℝ≥0∞}
    (hf : ∀ t, ∫⁻ s in Ioc ⊥ t, f s ∂μ = 0) :
    ∫⁻ s in Ioi ⊥, f s ∂μ = 0 := by
  have : Nonempty ι := ⟨⊥⟩
  obtain ⟨u, -, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  have h_union : Ioi ⊥ = ⋃ k, Ioc ⊥ (u k) := by
    ext s
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    refine ⟨fun hs ↦ ?_, fun ⟨k, hk, _⟩ ↦ hk⟩
    obtain ⟨k, hk⟩ := (hu.eventually_ge_atTop s).exists
    exact ⟨k, hs, hk⟩
  rw [h_union]
  refine le_antisymm ((lintegral_iUnion_le _ _).trans ?_) zero_le
  simp [hf]

section General

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] {B : E →L[ℝ] F →L[ℝ] G}

/-- **Integrals against a locally square-integrable martingale of null integrands**: for a locally
square-integrable martingale `M` and a bounded predictable `H` with
`∫_{(⊥, t]} ‖H‖² d(⟨M⟩ + ∑ ‖ΔM‖²) = 0` for every `t` along almost every path, `∫ B (H, dM) = 0`.
The squared control seminorm of `H` for the control process `1 + 4 ‖B‖² (⟨M⟩ + ∑ ‖ΔM‖²)` vanishes.
-/
lemma IsLocallySquareIntegrable.ae_stochIntegral_eq_zero {M : ι → Ω → F}
    (hM_loc : IsLocallySquareIntegrable M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) {H : ι → Ω → E} (hH : IsStronglyPredictable 𝓕 H)
    {c : ℝ} (hH_le : ∀ t ω, ‖H t ω‖ ≤ c)
    (hHM : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖H s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation M P 𝓕 s ω + jumpSqSumReal M s ω)) = 0) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral B H M 𝓕 P t ω = 0 := by
  have hM_rc (ω : Ω) : IsRightContinuous (M · ω) := (hM_cadlag ω).isRightContinuous
  have hM_meas (t : ι) : StronglyMeasurable (M t) := (hM_ad t).mono (𝓕.le t)
  have hA := hM_loc.isControlProcess_martingaleControl (B := B) hM_ad hM_cadlag
  have hH_int : IsControlIntegrable 𝓕 (martingaleControl B M P 𝓕) H := .of_bound hH hH_le
  have hτ : IsStoppingTime 𝓕 (fun _ : Ω ↦ (⊤ : WithTop ι)) :=
    isStoppingTime_const' 𝓕 (⊤ : WithTop ι)
  -- the squared control seminorm of `H` vanishes
  have h_zero : controlNormSq P (martingaleControl B M P 𝓕) (fun _ ↦ ⊤) H = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_ |>.trans (by simp)
    filter_upwards [hHM] with ω hω
    set f : ι → ℝ := fun t ↦ predQuadVariation M P 𝓕 t ω + jumpSqSumReal M t ω
    have hf : Monotone f := (monotone_predQuadVariation ω).add (monotone_jumpSqSumReal ω)
    have hf_rc : IsRightContinuous f :=
      fun t ↦ ((isCadlag_predQuadVariation ω).isRightContinuous t).add
        (isRightContinuous_jumpSqSumReal ω t)
    have hc : (0 : ℝ) ≤ 4 * ‖B‖ ^ 2 := by positivity
    have h_meas : stieltjesMeasureOfMono (martingaleControl B M P 𝓕 · ω)
        = ENNReal.ofReal (4 * ‖B‖ ^ 2) • stieltjesMeasureOfMono f := by
      change stieltjesMeasureOfMono (fun t ↦ 1 + 4 * ‖B‖ ^ 2 * f t) = _
      rw [stieltjesMeasureOfMono_add monotone_const IsRightContinuous.const (hf.const_mul hc)
        (fun x ↦ (continuous_const_mul _).continuousAt.comp_continuousWithinAt (hf_rc x)),
        stieltjesMeasureOfMono_const, zero_add,
        stieltjesMeasureOfMono_const_mul_of_nonneg hf hf_rc hc]
    have h_set : {s : ι | ⊥ < s ∧ (s : WithTop ι) < ⊤} = Ioi ⊥ := by
      ext s
      simp
    simp only [Pi.zero_apply]
    rw [h_set, h_meas, Measure.restrict_smul, lintegral_smul_measure,
      setLIntegral_Ioi_bot_eq_zero_of_forall_Ioc hω, smul_zero, mul_zero]
  have h_le := lintegral_iSup_stochIntegral_le hM_rc hM_meas hA hH_int hτ
  rw [h_zero, nonpos_iff_eq_zero] at h_le
  have h_meas : AEMeasurable (fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < ⊤),
      ‖stochIntegral B H M 𝓕 P t ω‖ₑ ^ 2) P := by
    refine aemeasurable_iSup_lt (f := fun t ω ↦ ‖stochIntegral B H M 𝓕 P t ω‖ₑ ^ 2) ?_
      (fun t ↦ (stronglyMeasurable_stochIntegral hM_meas t).eNorm.pow_const 2) hτ
    filter_upwards [ae_isRightContinuous_stochIntegral hM_rc hM_meas ⟨_, hA, hH_int⟩] with ω hω
    exact hω.continuous_comp ((ENNReal.continuous_pow 2).comp continuous_eNorm)
  filter_upwards [(lintegral_eq_zero_iff' h_meas).1 h_le] with ω hω t
  have h := le_iSup₂ (f := fun (t : ι) (_ : (t : WithTop ι) < ⊤) ↦
    ‖stochIntegral B H M 𝓕 P t ω‖ₑ ^ 2) t (WithTop.coe_lt_top t)
  rwa [hω, Pi.zero_apply, nonpos_iff_eq_zero, pow_eq_zero_iff two_ne_zero, eNorm_eq_zero] at h

end General

variable {X : ι → Ω → ℝ}

/-- **Integrals of null integrands**: let `X - J = (X - J)_⊥ + M + A` with `J` adapted with finite
variation and `M` a locally square-integrable martingale. A bounded predictable `H` such that
`∫ |H|² d(⟨M⟩ + ∑ |ΔM|²)`, `∫ |H| d|A|` and `∫ |H| d|J|` vanish on every interval `(⊥, t]` along
almost every path has a vanishing integral against `X`. -/
lemma IsSemimartingale.ae_stochIntegral_eq_zero (hX : IsSemimartingale X 𝓕 P)
    {J M A : ι → Ω → ℝ} (hJ_ad : StronglyAdapted 𝓕 J) (hJ_fv : HasFiniteVariation J)
    (hd : IsSemimartingaleDecomposition (fun t ω ↦ X t ω - J t ω) M A 𝓕 P)
    (hM_loc : IsLocallySquareIntegrable M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) {H : ι → Ω → ℝ} (hH : IsStronglyPredictable 𝓕 H)
    {c : ℝ} (hH_le : ∀ t ω, |H t ω| ≤ c)
    (hHM : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖H s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation M P 𝓕 s ω + jumpSqSumReal M s ω)) = 0)
    (hHA : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖H s ω‖ₑ
      ∂(stieltjesMeasureOfMono (variationProcess A ⊥ · ω)) = 0)
    (hHJ : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Ioc ⊥ t, ‖H s ω‖ₑ
      ∂(stieltjesMeasureOfMono (variationProcess J ⊥ · ω)) = 0) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) H X 𝓕 P t ω = 0 := by
  have hH_le' (t : ι) (ω : Ω) : ‖H t ω‖ ≤ c := (Real.norm_eq_abs _).trans_le (hH_le t ω)
  obtain ⟨Z, hZ, hZ_eq⟩ := hX.exists_isSemimartingale_stochIntegral
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) hH hH_le'
  have h_split := hX.ae_stochIntegral_eq_add_add (K := fun _ _ ↦ (1 : ℝ)) hJ_ad hJ_fv hd hM_ad
    hM_cadlag stronglyMeasurable_const (fun _ _ ↦ by simp) hH hH_le (fun t ω ↦ one_mul _)
    hZ.isRightContinuous hZ.stronglyMeasurable hZ_eq
    (L := stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) H M 𝓕 P) (ae_of_all _ fun _ _ ↦ rfl)
  filter_upwards [h_split, hZ.ae_stochIntegral_lsmul_one, hZ_eq,
    hM_loc.ae_stochIntegral_eq_zero (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ))
      hM_ad hM_cadlag hH hH_le' hHM, hHA, hHJ]
    with ω h₁ h₂ h₃ h₄ h₅ h₆ t
  have hA0 : stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ) H A t ω = 0 := by
    rw [← eNorm_eq_zero, ← nonpos_iff_eq_zero, ← h₅ t]
    exact enorm_stieltjesIntegralProcess_lsmul_le_setLIntegral hd.hasFiniteVariation
      (fun _ _ ↦ le_rfl) le_rfl ω
  have hJ0 : stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ) H J t ω = 0 := by
    rw [← eNorm_eq_zero, ← nonpos_iff_eq_zero, ← h₆ t]
    exact enorm_stieltjesIntegralProcess_lsmul_le_setLIntegral hJ_fv (fun _ _ ↦ le_rfl) le_rfl ω
  have hZ_bot : Z ⊥ ω = 0 := by rw [h₃ ⊥, stochIntegral_bot, Pi.zero_apply]
  calc stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) H X 𝓕 P t ω = Z t ω - Z ⊥ ω := by
        rw [← h₃ t, hZ_bot, sub_zero]
    _ = 0 := by rw [← h₂ t, h₁ t, h₄ t, hA0, hJ0, add_zero, add_zero]

end Null

/-! ### Diagonal extraction in the Émery topology -/

section Diagonal

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- **Diagonal extraction in the Émery topology**: if `Y n m → Z n` as `m → ∞` and `Z n → Z'` in
the Émery topology, all of them semimartingales, then `Y n (m n) → Z'` for some `m : ℕ → ℕ`. -/
lemma TendstoEmery.exists_tendstoEmery_diagonal {Y : ℕ → ℕ → ι → Ω → G} {Z : ℕ → ι → Ω → G}
    {Z' : ι → Ω → G} (hY : ∀ n m, IsSemimartingale (Y n m) 𝓕 P)
    (hZ : ∀ n, IsSemimartingale (Z n) 𝓕 P) (hZ' : IsSemimartingale Z' 𝓕 P)
    (hYZ : ∀ n, TendstoEmery 𝓕 P (Y n) (Z n)) (hZZ' : TendstoEmery 𝓕 P Z Z') :
    ∃ m : ℕ → ℕ, TendstoEmery 𝓕 P (fun n ↦ Y n (m n)) Z' := by
  have : Nonempty ι := ⟨⊥⟩
  obtain ⟨u, -, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  set e : ℕ → ℝ≥0∞ := fun n ↦ 2⁻¹ ^ n
  have he_pos (n : ℕ) : 0 < e n :=
    ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) n
  have he_lim : Tendsto e atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_iff.2 (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)
  -- the rank `m n` at which `Y n (m n)` is `e n`-close to `Z n` on `[⊥, u j]` for `j ≤ n`
  have h_ev (n : ℕ) : ∀ᶠ m in atTop, P {ω | e n ≤ edist (Y n m ⊥ ω) (Z n ⊥ ω)} ≤ e n ∧
      ∀ j ∈ Finset.range (n + 1), (⨆ (K : ι → Ω → ℝ) (_ : IsStronglyPredictable 𝓕 K)
        (_ : ∀ t ω, |K t ω| ≤ 1), P {ω | e n ≤ ⨆ (t : ι) (_ : t ≤ u j),
          ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
            (fun t ω ↦ Y n m t ω - Z n t ω) 𝓕 P t ω‖ₑ}) ≤ e n :=
    (((hYZ n).1 (e n) (he_pos n)).eventually (ge_mem_nhds (he_pos n))).and
      ((Filter.eventually_all_finset _).2 fun j _ ↦
        ((hYZ n).2 (u j) (e n) (he_pos n)).eventually (ge_mem_nhds (he_pos n)))
  choose m hm using fun n ↦ (h_ev n).exists
  -- the differences `D n = Y n (m n) - Z n` converge to `0`
  set D : ℕ → ι → Ω → G := fun n t ω ↦ Y n (m n) t ω - Z n t ω with hD_def
  have hD (n : ℕ) : IsSemimartingale (D n) 𝓕 P := (hY n (m n)).sub (hZ n)
  have h0 : IsSemimartingale (fun (_ : ι) (_ : Ω) ↦ (0 : G)) 𝓕 P :=
    (hasFiniteVariation_const 0).isSemimartingale fun _ ↦ stronglyMeasurable_const
  have hD0 : TendstoEmery 𝓕 P D (fun _ _ ↦ 0) := by
    refine ⟨fun ε hε ↦ ?_, fun T ε hε ↦ ?_⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he_lim
        (Eventually.of_forall fun _ ↦ zero_le) ?_
      filter_upwards [he_lim.eventually (gt_mem_nhds hε)] with n hn
      refine (measure_mono fun ω hω ↦ ?_).trans (hm n).1
      have h_eq : edist (D n ⊥ ω) 0 = edist (Y n (m n) ⊥ ω) (Z n ⊥ ω) := by
        rw [edist_dist, edist_dist, dist_zero_right, dist_eq_norm]
      exact hn.le.trans ((show ε ≤ edist (D n ⊥ ω) 0 from hω).trans h_eq.le)
    · obtain ⟨j, hj⟩ := (hu.eventually_ge_atTop T).exists
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he_lim
        (Eventually.of_forall fun _ ↦ zero_le) ?_
      filter_upwards [he_lim.eventually (gt_mem_nhds hε), eventually_ge_atTop j] with n hn hjn
      refine le_trans (iSup₂_mono fun K hK ↦ iSup_mono fun hK1 ↦ measure_mono fun ω hω ↦ ?_)
        ((hm n).2 j (Finset.mem_range.2 (Nat.lt_succ_of_le hjn)))
      have h_int : (fun t ω ↦ D n t ω - (fun (_ : ι) (_ : Ω) ↦ (0 : G)) t ω)
          = fun t ω ↦ Y n (m n) t ω - Z n t ω := by
        funext t ω
        simp [hD_def]
      change ε ≤ ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
        (fun t ω ↦ D n t ω - (fun (_ : ι) (_ : Ω) ↦ (0 : G)) t ω) 𝓕 P t ω‖ₑ at hω
      rw [h_int] at hω
      exact hn.le.trans (hω.trans (iSup₂_le fun t ht ↦ le_iSup₂_of_le (f := fun (t : ι)
        (_ : t ≤ u j) ↦ ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
          (fun t ω ↦ Y n (m n) t ω - Z n t ω) 𝓕 P t ω‖ₑ) t (ht.trans hj) le_rfl))
  refine ⟨m, ?_⟩
  convert hD0.add hZZ' hD hZ h0 hZ' using 1
  · funext n t ω
    simp [hD_def]
  · funext t ω
    simp

end Diagonal

/-! ### Removing the large jumps of a sequence of integrals -/

section JumpRemoval

variable {X : ι → Ω → ℝ}

/-- The jumps of a version `Z` of the integral `∫ V dX` of a bounded predictable process are
`V ΔX`, almost surely. -/
lemma IsSemimartingale.ae_jump_eq_mul_of_abs_le (hX : IsSemimartingale X 𝓕 P)
    {V : ι → Ω → ℝ} (hV : IsStronglyPredictable 𝓕 V) {c : ℝ} (hV_le : ∀ t ω, |V t ω| ≤ c)
    {Z : ι → Ω → ℝ}
    (hZ_eq : ∀ᵐ ω ∂P, ∀ t, Z t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P t ω) :
    ∀ᵐ ω ∂P, ∀ s, Δ (Z · ω) s = V s ω * Δ (X · ω) s := by
  have hVI : IsStochIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P :=
    hX.isStochIntegrable_of_bddAbove hV fun ω t ↦ ⟨c, fun _ ⟨s, _, hs⟩ ↦
      hs ▸ (Real.norm_eq_abs _).trans_le (hV_le s ω)⟩
  filter_upwards [hZ_eq, hX.ae_jump_stochIntegral hVI] with ω h1 h2 s
  have h_path : (Z · ω) = (stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) V X 𝓕 P · ω) :=
    funext h1
  rw [h_path, h2 s, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

/-- **Removing the large jumps of a sequence of integrals**: let `Z n` be versions of the integrals
`∫ V n dX` of bounded predictable processes, almost surely uniformly Cauchy on compacts. There is an
adapted process `J` with finite variation and càdlàg paths, vanishing at `⊥`, such that almost
surely the jumps of `X - J` and of all the `V n (X - J)` are bounded by `1`, and whose variation
measure on every `(⊥, t]` is carried by finitely many jump times of `X`:
`∫_{(⊥, t]} f d|J| ≤ ∑_{s ∈ S} f(s) |ΔX_s|` for a finite set `S`.

The jumps `V n ΔX` larger than `1` are finitely many on compacts, uniformly in `n`: after a rank
`k`, the jumps of `Z n` are `1/2`-close to those of `Z k`. -/
lemma IsSemimartingale.exists_jump_le_one_of_uniformCauchySeqOn (hX : IsSemimartingale X 𝓕 P)
    {V : ℕ → ι → Ω → ℝ} (hV : ∀ n, IsStronglyPredictable 𝓕 (V n)) {c : ℕ → ℝ}
    (hV_le : ∀ n t ω, |V n t ω| ≤ c n) {Z : ℕ → ι → Ω → ℝ}
    (hZ : ∀ n, IsSemimartingale (Z n) 𝓕 P)
    (hZ_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t,
      Z n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (V n) X 𝓕 P t ω)
    (h_unif : ∀ᵐ ω ∂P, ∀ T, UniformCauchySeqOn (fun n t ↦ Z n t ω) atTop (Iic T)) :
    ∃ J : ι → Ω → ℝ, StronglyAdapted 𝓕 J ∧ HasFiniteVariation J ∧ (∀ ω, IsCadlag (J · ω)) ∧
      J ⊥ = 0 ∧ (∀ᵐ ω ∂P, ∀ s, |Δ (X · ω) s - Δ (J · ω) s| ≤ 1 ∧
        ∀ n, |V n s ω * (Δ (X · ω) s - Δ (J · ω) s)| ≤ 1) ∧
      ∀ ω t, ∃ S : Finset ι, ∀ f : ι → ℝ≥0∞, ∫⁻ s in Ioc ⊥ t, f s
        ∂(stieltjesMeasureOfMono (variationProcess J ⊥ · ω)) ≤ ∑ s ∈ S, f s * ‖Δ (X · ω) s‖ₑ := by
  classical
  -- the jumps of the integrals
  have h_jump (n : ℕ) := hX.ae_jump_eq_mul_of_abs_le (hV n) (hV_le n) (hZ_eq n)
  -- a null set in `𝓕 ⊥` outside which the paths are good
  obtain ⟨N₀, hN₀_sub, -, hN₀⟩ :=
    exists_measurable_superset_of_null (ae_iff.1 (h_unif.and (ae_all_iff.2 h_jump)))
  have hN₀_bot : MeasurableSet[𝓕 ⊥] N₀ := Filtration.IsComplete.measurableSet_of_null hN₀ ⊥
  have h_good (ω : Ω) (hω : ω ∉ N₀) :
      (∀ T, UniformCauchySeqOn (fun n t ↦ Z n t ω) atTop (Iic T)) ∧
        ∀ n s, Δ (Z n · ω) s = V n s ω * Δ (X · ω) s :=
    not_not.1 fun h ↦ hω (hN₀_sub h)
  -- the progressive processes whose values larger than `1` mark the large jumps
  set W : ℕ → ι → Ω → ℝ := fun n t ω ↦ if ω ∈ N₀ then 0 else
    max ‖Δ (X · ω) t‖ ‖V n t ω * Δ (X · ω) t‖ with hW_def
  have hΔ := hX.stronglyAdapted.isStronglyProgressive_jump hX.isCadlag
  have hW (n : ℕ) : IsStronglyProgressive 𝓕 (W n) := fun i ↦ by
    have hN : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 i)]
        {p : Iic i × Ω | p.2 ∈ N₀} := measurable_snd (𝓕.mono bot_le _ hN₀_bot)
    exact (Measurable.ite hN measurable_const ((hΔ i).norm.measurable.max
      ((((hV n).isStronglyProgressive i).mul (hΔ i)).norm.measurable))).stronglyMeasurable
  set J₀ : Set (ι × Ω) := ⋃ n, {p | 1 < W n p.1 p.2}
  have hJ₀ : ProgMeasurableSet J₀ 𝓕 := by
    refine progMeasurableSet_iff.2 fun t ↦ ?_
    have h_eq : {p : Iic t × Ω | ((p.1 : ι), p.2) ∈ J₀}
        = ⋃ n, {p : Iic t × Ω | ((p.1 : ι), p.2) ∈ {p : ι × Ω | 1 < W n p.1 p.2}} := by
      ext p
      simp [J₀]
    rw [h_eq]
    exact MeasurableSet.iUnion fun n ↦
      progMeasurableSet_iff.1 (measurableSet_Ioi.progMeasurableSet_preimage (hW n)) t
  have hJ₀_fin (ω : Ω) (b : ι) : ({s | (s, ω) ∈ J₀} ∩ Iic b).Finite := by
    by_cases hω : ω ∈ N₀
    · refine (finite_empty).subset fun s ⟨hs, _⟩ ↦ ?_
      obtain ⟨n, hn⟩ := mem_iUnion.1 hs
      have hn' : 1 < W n s ω := hn
      simp only [hW_def, hω, ite_true] at hn'
      norm_num at hn'
    obtain ⟨h_unif_ω, h_jump_ω⟩ := h_good ω hω
    -- after the rank `k`, the jumps of `Z n` are `1/2`-close to those of `Z k`
    obtain ⟨k, hk⟩ := Metric.uniformCauchySeqOn_iff.1 (h_unif_ω b) (1 / 4) (by norm_num)
    refine ((((hX.isCadlag ω).finite_setOf_le_norm_jump_inter_Iic one_pos b)).union
      ((Finset.range (k + 1)).finite_toSet.biUnion fun n _ ↦
        ((hZ n).isCadlag ω).finite_setOf_le_norm_jump_inter_Iic (by norm_num : (0 : ℝ) < 1 / 2)
          b)).subset fun s ⟨hs, hsb⟩ ↦ ?_
    obtain ⟨n, hn⟩ := mem_iUnion.1 hs
    have hn' : 1 < W n s ω := hn
    simp only [hW_def, hω, ite_false] at hn'
    rcases lt_max_iff.1 hn' with h | h
    · exact Or.inl ⟨h.le, hsb⟩
    refine Or.inr (mem_biUnion (x := min n k) (by simp [Nat.lt_succ_of_le (min_le_right _ _)])
      ⟨?_, hsb⟩)
    rcases le_total n k with hnk | hkn
    · rw [min_eq_left hnk, mem_ofPred_eq, h_jump_ω]
      linarith
    rw [min_eq_right hkn, mem_ofPred_eq]
    have h_diff : ‖Δ (Z n · ω) s - Δ (Z k · ω) s‖ ≤ 2 * (1 / 4) := by
      rw [← jump_sub (((hZ n).isCadlag ω).tendsto_nhdsLT s)
        (((hZ k).isCadlag ω).tendsto_nhdsLT s)]
      refine norm_jump_le fun r hr ↦ ?_
      rw [Pi.sub_apply, ← dist_eq_norm]
      exact (hk n hkn k le_rfl r (hr.trans hsb)).le
    have h_le := norm_sub_norm_le (Δ (Z n · ω) s) (Δ (Z k · ω) s)
    rw [h_jump_ω n s] at h_le h_diff
    linarith
  obtain ⟨J, hJ_ad, hJ_fv, hJ_cadlag, hJ_bot, hJ_jump, hJ_le⟩ :=
    exists_jump_eq_ite_mem_and_setLIntegral_le P hX.stronglyAdapted hX.isCadlag hJ₀ hJ₀_fin
  refine ⟨J, hJ_ad, hJ_fv, hJ_cadlag, hJ_bot, ?_, fun ω t ↦ ⟨_, hJ_le ω t⟩⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN₀] with ω hω s
  rw [hJ_jump ω s]
  split_ifs with hs
  · simp
  · have hs' (n : ℕ) : ¬ 1 < W n s ω := fun h ↦ hs (mem_iUnion.2 ⟨n, h⟩)
    simp only [hW_def, hω, ite_false, not_lt, max_le_iff, Real.norm_eq_abs] at hs'
    simp only [sub_zero]
    exact ⟨(hs' 0).1, fun n ↦ (hs' n).2⟩

end JumpRemoval

/-! ### Cauchy estimates along a sequence of integrals -/

section Cauchy

omit [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι] [IsFiniteMeasure P]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- Along a sequence of càdlàg functions which is uniformly Cauchy on `Iic s`, the jumps at `s` form
a Cauchy sequence: `Δ g n s - Δ g m s → 0` as `n, m → ∞`. -/
lemma tendsto_jump_sub_of_uniformCauchySeqOn {g : ℕ → ι → ℝ} (hg : ∀ n, IsCadlag (g n)) {s : ι}
    (h : UniformCauchySeqOn g atTop (Iic s)) :
    Tendsto (fun p : ℕ × ℕ ↦ Δ (g p.1) s - Δ (g p.2) s) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.1 h (η / 4) (by positivity)
  refine ⟨(N, N), fun p hp ↦ ?_⟩
  rw [dist_zero_right, ← jump_sub ((hg p.1).tendsto_nhdsLT s) ((hg p.2).tendsto_nhdsLT s)]
  calc ‖Δ (g p.1 - g p.2) s‖ ≤ 2 * (η / 4) := norm_jump_le fun r hr ↦ by
        rw [Pi.sub_apply, ← dist_eq_norm]
        exact (hN p.1 hp.1 p.2 hp.2 r hr).le
    _ < η := by linarith

variable {X : ι → Ω → ℝ}

/-- **Cauchy estimate against the large jumps**: along bounded predictable processes `V n` whose
integrals `Z n` are almost surely uniformly Cauchy on compacts, `∫_{(⊥, T]} |V n - V m| d|J|` tends
to `0` in probability as `n, m → ∞`, for a process `J` whose variation measure on every `(⊥, t]` is
carried by finitely many jump times of `X`. At a jump time `s`, `(V n - V m) ΔX_s` is the difference
of the jumps of `Z n` and `Z m`. -/
lemma tendsto_measure_setLIntegral_variationProcess_sub_of_le_sum (hX : IsSemimartingale X 𝓕 P)
    {V : ℕ → ι → Ω → ℝ} (hV : ∀ n, IsStronglyPredictable 𝓕 (V n)) {c : ℕ → ℝ}
    (hV_le : ∀ n t ω, |V n t ω| ≤ c n) {Z : ℕ → ι → Ω → ℝ}
    (hZ : ∀ n, IsSemimartingale (Z n) 𝓕 P)
    (hZ_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t,
      Z n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (V n) X 𝓕 P t ω)
    (h_unif : ∀ᵐ ω ∂P, ∀ T, UniformCauchySeqOn (fun n t ↦ Z n t ω) atTop (Iic T))
    {J : ι → Ω → ℝ} (hJ_ad : StronglyAdapted 𝓕 J) (hJ_fv : HasFiniteVariation J)
    (hJ_le : ∀ ω t, ∃ S : Finset ι, ∀ f : ι → ℝ≥0∞, ∫⁻ s in Ioc ⊥ t, f s
      ∂(stieltjesMeasureOfMono (variationProcess J ⊥ · ω)) ≤ ∑ s ∈ S, f s * ‖Δ (X · ω) s‖ₑ)
    (T : ι) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun p : ℕ × ℕ ↦ P {ω | ε ≤ ∫⁻ s in Ioc ⊥ T, ‖V p.1 s ω - V p.2 s ω‖ₑ
      ∂(stieltjesMeasureOfMono (variationProcess J ⊥ · ω))}) atTop (𝓝 0) := by
  -- the jumps of the integrals
  have h_jump (n : ℕ) := hX.ae_jump_eq_mul_of_abs_le (hV n) (hV_le n) (hZ_eq n)
  refine tendsto_measure_le_of_ae_tendsto_zero (f := fun n m ω ↦ ∫⁻ s in Ioc ⊥ T,
    ‖V n s ω - V m s ω‖ₑ ∂(stieltjesMeasureOfMono (variationProcess J ⊥ · ω)))
    (fun n m ↦ measurable_setLIntegral_Ioc_bot
      (hJ_fv.stronglyAdapted_variationProcess hJ_ad).adapted
      hJ_fv.hasFiniteVariation_variationProcess.isRightContinuous hJ_fv.monotone_variationProcess
      (f := fun p ↦ ‖V n p.1 p.2 - V m p.1 p.2‖ₑ)
      ((((hV n).sub (hV m)).mono 𝓕.predictable_le_prod).measurable.eNorm) T) ?_ hε
  filter_upwards [h_unif, ae_all_iff.2 h_jump] with ω h1 h2
  obtain ⟨S, hS⟩ := hJ_le ω T
  have h_term (s : ι) : Tendsto (fun p : ℕ × ℕ ↦ ‖V p.1 s ω - V p.2 s ω‖ₑ * ‖Δ (X · ω) s‖ₑ)
      atTop (𝓝 0) := by
    have h := (tendsto_jump_sub_of_uniformCauchySeqOn (fun n ↦ (hZ n).isCadlag ω) (h1 s)).eNorm
    rw [eNorm_zero] at h
    refine h.congr fun p ↦ ?_
    rw [h2 p.1 s, h2 p.2 s, ← sub_mul, eNorm_mul]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_finsetSum S fun s _ ↦ h_term s) (fun _ ↦ zero_le) fun p ↦ hS _

/-- **Cauchy estimate against the predictable finite variation part** (Mémin): along bounded
predictable processes `V n` whose integrals `Z n` form a Cauchy sequence in the Émery topology, with
`|V n Δ(X - J)| ≤ 1` for a decomposition `X - J = (X - J)_⊥ + M + A` with `A` predictable,
`∫_{(⊥, T]} |V n - V m| d|A|` tends to `0` in probability as `n, m → ∞`, if
`∫_{(⊥, T]} |V n - V m| d|J|` does. This is the refined domination of
`exists_measure_le_setLIntegral_variationProcess` applied to `V n - V m`, with jump bound `2`. -/
lemma tendsto_measure_setLIntegral_variationProcess_sub (hX : IsSemimartingale X 𝓕 P)
    {J M A : ι → Ω → ℝ} (hJ_ad : StronglyAdapted 𝓕 J) (hJ_fv : HasFiniteVariation J)
    (hd : IsSemimartingaleDecomposition (fun t ω ↦ X t ω - J t ω) M A 𝓕 P)
    (hM_loc : IsLocallySquareIntegrable M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hA_pred : IsStronglyPredictable 𝓕 A)
    {V : ℕ → ι → Ω → ℝ} (hV : ∀ n, IsStronglyPredictable 𝓕 (V n)) {c : ℕ → ℝ}
    (hV_le : ∀ n t ω, |V n t ω| ≤ c n)
    (h_jump : ∀ᵐ ω ∂P, ∀ s n, |V n s ω * (Δ (X · ω) s - Δ (J · ω) s)| ≤ 1)
    {Z : ℕ → ι → Ω → ℝ} (hZ : ∀ n, IsSemimartingale (Z n) 𝓕 P)
    (hZ_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t,
      Z n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (V n) X 𝓕 P t ω)
    (h : CauchyEmery 𝓕 P Z)
    (hVJ : ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε → Tendsto (fun p : ℕ × ℕ ↦ P {ω | ε ≤
      ∫⁻ s in Ioc ⊥ T, ‖V p.1 s ω - V p.2 s ω‖ₑ
        ∂(stieltjesMeasureOfMono (variationProcess J ⊥ · ω))}) atTop (𝓝 0))
    (T : ι) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun p : ℕ × ℕ ↦ P {ω | ε ≤ ∫⁻ s in Ioc ⊥ T, ‖V p.1 s ω - V p.2 s ω‖ₑ
      ∂(stieltjesMeasureOfMono (variationProcess A ⊥ · ω))}) atTop (𝓝 0) := by
  have hA_fv := hd.hasFiniteVariation
  -- the sign of `dA`
  obtain ⟨K₀, hK₀, hK₀_le, hK₀A⟩ :=
    ProbabilityTheory.IsStronglyPredictable.exists_stieltjesIntegralProcess_eq_variationProcess
      (P := P) hA_pred hA_fv fun ω ↦ congrFun hd.finiteVariation_bot ω
  rw [ContinuousLinearMap.lsmul_flip_self] at hK₀A
  obtain ⟨C, hC⟩ := hX.exists_isControlProcess
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
  have hV_int (n : ℕ) : IsControlIntegrable 𝓕 C (V n) :=
    .of_bound (hV n) fun t ω ↦ (Real.norm_eq_abs _).trans_le (hV_le n t ω)
  -- the probabilities which tend to `0`
  set q : ℝ≥0∞ → ℕ × ℕ → ℝ≥0∞ := fun a p ↦
    (⨆ (K : ι → Ω → ℝ) (_ : IsStronglyPredictable 𝓕 K) (_ : ∀ t ω, |K t ω| ≤ 1),
      P {ω | a / 2 ≤ ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
        (fun t ω ↦ Z p.1 t ω - Z p.2 t ω) 𝓕 P t ω‖ₑ})
      + P {ω | a / 2 ≤ ∫⁻ s in Ioc ⊥ T, ‖V p.1 s ω - V p.2 s ω‖ₑ
        ∂(stieltjesMeasureOfMono (variationProcess J ⊥ · ω))}
  have hq (a : ℝ≥0∞) (ha : 0 < a) : Tendsto (q a) atTop (𝓝 0) := by
    have ha2 : 0 < a / 2 := ENNReal.half_pos ha.ne'
    simpa using (h.2 T (a / 2) ha2).add (hVJ T (a / 2) ha2)
  refine ENNReal.tendsto_nhds_zero_of_forall_le_add_mul (C := P univ / ε)
    (g := fun a p ↦ q (ENNReal.ofReal a) p + 2 * q (ENNReal.ofReal a) p / ε)
    (ENNReal.div_ne_top (measure_ne_top P univ) hε.ne') (fun a ha ↦ ?_) fun a ha _ p ↦ ?_
  · have h' := hq (ENNReal.ofReal a) (ENNReal.ofReal_pos.2 ha)
    simpa using h'.add (ENNReal.Tendsto.div_const (ENNReal.Tendsto.const_mul h'
      (Or.inr ENNReal.ofNat_ne_top)) (Or.inr hε.ne'))
  -- the refined domination applied to `V p.1 - V p.2`
  have hD : IsStronglyPredictable 𝓕 (fun t ω ↦ V p.1 t ω - V p.2 t ω) := (hV p.1).sub (hV p.2)
  have hD_le (t : ι) (ω : Ω) : |V p.1 t ω - V p.2 t ω| ≤ c p.1 + c p.2 :=
    (abs_sub _ _).trans (add_le_add (hV_le p.1 t ω) (hV_le p.2 t ω))
  have hD_jump : ∀ᵐ ω ∂P, ∀ s,
      |(V p.1 s ω - V p.2 s ω) * (Δ (X · ω) s - Δ (J · ω) s)| ≤ 2 := by
    filter_upwards [h_jump] with ω hω s
    rw [sub_mul]
    exact (abs_sub _ _).trans (by linarith [hω s p.1, hω s p.2])
  have hZD : IsSemimartingale (fun t ω ↦ Z p.1 t ω - Z p.2 t ω) 𝓕 P := (hZ p.1).sub (hZ p.2)
  have hZD_eq : ∀ᵐ ω ∂P, ∀ t, Z p.1 t ω - Z p.2 t ω = stochIntegral
      (ContinuousLinearMap.lsmul ℝ ℝ) (fun t ω ↦ V p.1 t ω - V p.2 t ω) X 𝓕 P t ω := by
    filter_upwards [hZ_eq p.1, hZ_eq p.2, stochIntegral_sub hX.isRightContinuous
      hX.stronglyMeasurable hC (hV_int p.1) (hV_int p.2)] with ω h1 h2 h3 t
    rw [h1 t, h2 t, ← h3 t]
    rfl
  obtain ⟨K, hK, hK_le, hK_bound⟩ := exists_measure_le_setLIntegral_variationProcess hX hJ_ad
    hJ_fv hd hM_loc hM_ad hM_cadlag hA_pred hK₀ hK₀_le hK₀A hD hD_le zero_le_two hD_jump hZD
    hZD_eq T ha.le hε.ne'
  set E := P {ω | ENNReal.ofReal a ≤ (⨆ (t : ι) (_ : t ≤ T),
      ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K (fun t ω ↦ Z p.1 t ω - Z p.2 t ω)
        𝓕 P t ω‖ₑ) + ∫⁻ s in Ioc ⊥ T, ‖V p.1 s ω - V p.2 s ω‖ₑ
          ∂(stieltjesMeasureOfMono (variationProcess J ⊥ · ω))}
  have hE : E ≤ q (ENNReal.ofReal a) p :=
    (measure_le_add_le_add _).trans (add_le_add (le_iSup₂_of_le K hK (le_iSup_of_le hK_le le_rfl))
      le_rfl)
  calc _ ≤ E + (ENNReal.ofReal a * P univ + ENNReal.ofReal 2 * E) / ε := hK_bound
    _ = E + 2 * E / ε + ENNReal.ofReal a * (P univ / ε) := by
        rw [ENNReal.ofReal_ofNat]
        simp only [div_eq_mul_inv]
        ring
    _ ≤ _ := by gcongr

/-- **Cauchy estimate against the martingale part** (Mémin): along bounded predictable processes
`V n` whose integrals `Z n` form a Cauchy sequence in the Émery topology, with `|V n Δ(X - J)| ≤ 1`
and `|V n ΔA| ≤ 1` for a decomposition `X - J = (X - J)_⊥ + M + A` with `M` locally square
integrable, `∫_{(⊥, T]} |V n - V m|² d(⟨M⟩ + ∑ |ΔM|²)` tends to `0` in probability as `n, m → ∞`,
if `∫_{(⊥, T]} |V n - V m| d|A|` and `∫_{(⊥, T]} |V n - V m| d|J|` do. -/
lemma tendsto_measure_setLIntegral_sq_sub (hX : IsSemimartingale X 𝓕 P)
    {J M A : ι → Ω → ℝ} (hJ_ad : StronglyAdapted 𝓕 J) (hJ_fv : HasFiniteVariation J)
    (hd : IsSemimartingaleDecomposition (fun t ω ↦ X t ω - J t ω) M A 𝓕 P)
    (hM_loc : IsLocallySquareIntegrable M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω))
    {V : ℕ → ι → Ω → ℝ} (hV : ∀ n, IsStronglyPredictable 𝓕 (V n)) {c : ℕ → ℝ}
    (hV_le : ∀ n t ω, |V n t ω| ≤ c n)
    (h_jump : ∀ᵐ ω ∂P, ∀ s n, |V n s ω * (Δ (X · ω) s - Δ (J · ω) s)| ≤ 1 ∧
      |V n s ω * Δ (A · ω) s| ≤ 1)
    {Z : ℕ → ι → Ω → ℝ} (hZ : ∀ n, IsSemimartingale (Z n) 𝓕 P)
    (hZ_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t,
      Z n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (V n) X 𝓕 P t ω)
    (h : CauchyEmery 𝓕 P Z)
    (hVA : ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε → Tendsto (fun p : ℕ × ℕ ↦ P {ω | ε ≤
      ∫⁻ s in Ioc ⊥ T, ‖V p.1 s ω - V p.2 s ω‖ₑ
        ∂(stieltjesMeasureOfMono (variationProcess A ⊥ · ω))}) atTop (𝓝 0))
    (hVJ : ∀ (T : ι) (ε : ℝ≥0∞), 0 < ε → Tendsto (fun p : ℕ × ℕ ↦ P {ω | ε ≤
      ∫⁻ s in Ioc ⊥ T, ‖V p.1 s ω - V p.2 s ω‖ₑ
        ∂(stieltjesMeasureOfMono (variationProcess J ⊥ · ω))}) atTop (𝓝 0))
    (T : ι) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun p : ℕ × ℕ ↦ P {ω | ε ≤ ∫⁻ s in Ioc ⊥ T, ‖V p.1 s ω - V p.2 s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono
        (fun s ↦ predQuadVariation M P 𝓕 s ω + jumpSqSumReal M s ω))}) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hX.exists_isControlProcess
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
  have hV_int (n : ℕ) : IsControlIntegrable 𝓕 C (V n) :=
    .of_bound (hV n) fun t ω ↦ (Real.norm_eq_abs _).trans_le (hV_le n t ω)
  have h1 : IsStronglyPredictable 𝓕 (fun (_ : ι) (_ : Ω) ↦ (1 : ℝ)) := stronglyMeasurable_const
  have h1_le (t : ι) (ω : Ω) : |(fun (_ : ι) (_ : Ω) ↦ (1 : ℝ)) t ω| ≤ 1 := by simp
  -- the probabilities which tend to `0`
  set q : ℝ≥0∞ → ℕ × ℕ → ℝ≥0∞ := fun a p ↦
    (⨆ (K : ι → Ω → ℝ) (_ : IsStronglyPredictable 𝓕 K) (_ : ∀ t ω, |K t ω| ≤ 1),
      P {ω | a / 3 ≤ ⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) K
        (fun t ω ↦ Z p.1 t ω - Z p.2 t ω) 𝓕 P t ω‖ₑ})
      + P {ω | a / 3 ≤ ∫⁻ s in Ioc ⊥ T, ‖V p.1 s ω - V p.2 s ω‖ₑ
        ∂(stieltjesMeasureOfMono (variationProcess A ⊥ · ω))}
      + P {ω | a / 3 ≤ ∫⁻ s in Ioc ⊥ T, ‖V p.1 s ω - V p.2 s ω‖ₑ
        ∂(stieltjesMeasureOfMono (variationProcess J ⊥ · ω))}
  have hq (a : ℝ≥0∞) (ha : 0 < a) : Tendsto (q a) atTop (𝓝 0) := by
    have ha3 : 0 < a / 3 := ENNReal.div_pos ha.ne' ENNReal.ofNat_ne_top
    simpa using ((h.2 T (a / 3) ha3).add (hVA T (a / 3) ha3)).add (hVJ T (a / 3) ha3)
  refine ENNReal.tendsto_nhds_zero_of_forall_le_add_mul (C := 2 * P univ / ε)
    (g := fun a p ↦ q (ENNReal.ofReal a) p + 50 * q (ENNReal.ofReal a) p / ε)
    (ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top P univ))
      hε.ne') (fun a ha ↦ ?_) fun a ha ha1 p ↦ ?_
  · have h' := hq (ENNReal.ofReal a) (ENNReal.ofReal_pos.2 ha)
    simpa using h'.add (ENNReal.Tendsto.div_const (ENNReal.Tendsto.const_mul h'
      (Or.inr ENNReal.ofNat_ne_top)) (Or.inr hε.ne'))
  -- the refined domination applied to `V p.1 - V p.2`
  have hD : IsStronglyPredictable 𝓕 (fun t ω ↦ V p.1 t ω - V p.2 t ω) := (hV p.1).sub (hV p.2)
  have hD_le (t : ι) (ω : Ω) : |V p.1 t ω - V p.2 t ω| ≤ c p.1 + c p.2 :=
    (abs_sub _ _).trans (add_le_add (hV_le p.1 t ω) (hV_le p.2 t ω))
  have hD_jump : ∀ᵐ ω ∂P, ∀ s,
      |(V p.1 s ω - V p.2 s ω) * (Δ (X · ω) s - Δ (J · ω) s)| ≤ 2 ∧
        |(V p.1 s ω - V p.2 s ω) * Δ (A · ω) s| ≤ 2 := by
    filter_upwards [h_jump] with ω hω s
    rw [sub_mul, sub_mul]
    exact ⟨(abs_sub _ _).trans (by linarith [(hω s p.1).1, (hω s p.2).1]),
      (abs_sub _ _).trans (by linarith [(hω s p.1).2, (hω s p.2).2])⟩
  have hZD : IsSemimartingale (fun t ω ↦ Z p.1 t ω - Z p.2 t ω) 𝓕 P := (hZ p.1).sub (hZ p.2)
  have hZD_eq : ∀ᵐ ω ∂P, ∀ t, Z p.1 t ω - Z p.2 t ω = stochIntegral
      (ContinuousLinearMap.lsmul ℝ ℝ) (fun t ω ↦ V p.1 t ω - V p.2 t ω) X 𝓕 P t ω := by
    filter_upwards [hZ_eq p.1, hZ_eq p.2, stochIntegral_sub hX.isRightContinuous
      hX.stronglyMeasurable hC (hV_int p.1) (hV_int p.2)] with ω h1 h2 h3 t
    rw [h1 t, h2 t, ← h3 t]
    rfl
  have h_bound := measure_le_setLIntegral_sq_of_jump_le hX hJ_ad hJ_fv hd hM_loc hM_ad hM_cadlag
    hD hD_le zero_le_two hD_jump hZD hZD_eq T ha.le hε.ne'
  set E := P {ω | ENNReal.ofReal a ≤ (⨆ (t : ι) (_ : t ≤ T), ‖stochIntegral
      (ContinuousLinearMap.lsmul ℝ ℝ) (fun _ _ ↦ (1 : ℝ)) (fun t ω ↦ Z p.1 t ω - Z p.2 t ω)
        𝓕 P t ω‖ₑ)
      + ∫⁻ s in Ioc ⊥ T, ‖V p.1 s ω - V p.2 s ω‖ₑ
        ∂(stieltjesMeasureOfMono (variationProcess A ⊥ · ω))
      + ∫⁻ s in Ioc ⊥ T, ‖V p.1 s ω - V p.2 s ω‖ₑ
        ∂(stieltjesMeasureOfMono (variationProcess J ⊥ · ω))}
  have hE : E ≤ q (ENNReal.ofReal a) p :=
    (measure_le_add_add_le_add _).trans (add_le_add (add_le_add
      (le_iSup₂_of_le _ h1 (le_iSup_of_le h1_le le_rfl)) le_rfl) le_rfl)
  have h_coef : ENNReal.ofReal ((a + 2 * 2) ^ 2) ≤ 25 := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have h_coef' : ENNReal.ofReal (a ^ 2) ≤ ENNReal.ofReal a :=
    ENNReal.ofReal_le_ofReal (by nlinarith)
  calc _ ≤ E + 2 * (ENNReal.ofReal (a ^ 2) * P univ + ENNReal.ofReal ((a + 2 * 2) ^ 2) * E) / ε :=
        h_bound
    _ ≤ E + 2 * (ENNReal.ofReal a * P univ + 25 * E) / ε :=
        add_le_add le_rfl (ENNReal.div_le_div_right (mul_le_mul' le_rfl
          (add_le_add (mul_le_mul' h_coef' le_rfl) (mul_le_mul' h_coef le_rfl))) _)
    _ = E + 50 * E / ε + ENNReal.ofReal a * (2 * P univ / ε) := by
        simp only [div_eq_mul_inv]
        ring
    _ ≤ _ := by gcongr

end Cauchy

/-! ### Limits of integrals along a pointwise convergent sequence -/

section Limit

omit [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [PolishSpace ι]
  [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- The set where the series `∑ ‖D j‖` of predictable processes `D j` diverges is predictable. -/
lemma measurableSet_predictable_tsum_eNorm_eq_top {E : Type*} [TopologicalSpace E]
    [ContinuousENorm E] {D : ℕ → ι → Ω → E} (hD : ∀ j, IsStronglyPredictable 𝓕 (D j)) :
    MeasurableSet[𝓕.predictable] {p : ι × Ω | ∑' j, ‖D j p.1 p.2‖ₑ = ∞} := by
  let _ : MeasurableSpace (ι × Ω) := 𝓕.predictable
  exact (Measurable.tsum fun j ↦ (hD j).eNorm) (measurableSet_singleton ∞)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {X : ι → Ω → F}

/-- **Integrals converging in the Émery topology along a pointwise convergent sequence**: let `V n`
be bounded predictable real processes converging pointwise to `W` and dominated by a finite
predictable process `G`, which is not assumed to be integrable. If versions of the integrals
`∫ V n dX` converge in the Émery topology to a semimartingale `Y`, then `W ∈ L(X)` and
`∫ W dX = Y - Y_⊥`. The integrator `X` takes values in a Hilbert space.

For `U = (1 + |G|)⁻¹`, the processes `U V n` converge to `U W` and are bounded by `1`, so that
`∫ U W dX = lim ∫ U V n dX = lim ∫ U d(∫ V n dX) = ∫ U dY`. Then `R = 1 + |G|` is integrable
against `∫ U dY`, since `R U = 1`, and the associativity of the integral gives
`∫ W dX = ∫ R d(∫ U W dX) = ∫ R d(∫ U dY) = ∫ 1 dY`. -/
theorem IsSemimartingale.isSemimartIntegrable_of_tendsto_of_tendstoEmery
    (hX : IsSemimartingale X 𝓕 P) {V : ℕ → ι → Ω → ℝ} (hV : ∀ n, IsStronglyPredictable 𝓕 (V n))
    {c : ℕ → ℝ} (hV_le : ∀ n t ω, |V n t ω| ≤ c n) {G : ι → Ω → ℝ}
    (hG : IsStronglyPredictable 𝓕 G) (hVG : ∀ n t ω, |V n t ω| ≤ G t ω) {W : ι → Ω → ℝ}
    (hW : ∀ t ω, Tendsto (fun n ↦ V n t ω) atTop (𝓝 (W t ω))) {Z : ℕ → ι → Ω → F}
    (hZ : ∀ n, IsSemimartingale (Z n) 𝓕 P)
    (hZ_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t,
      Z n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (V n) X 𝓕 P t ω)
    {Y : ι → Ω → F} (hY : IsSemimartingale Y 𝓕 P) (h : TendstoEmery 𝓕 P Z Y) :
    IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) W X 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, (W ●[𝓕, P] X) t ω = Y t ω - Y ⊥ ω := by
  -- the processes `R = 1 + |G|` and `U = R⁻¹`
  set R : ι → Ω → ℝ := fun t ω ↦ 1 + |G t ω|
  set U : ι → Ω → ℝ := fun t ω ↦ (R t ω)⁻¹
  have hR_pos (t : ι) (ω : Ω) : 0 < R t ω := by positivity
  have hR : IsStronglyPredictable 𝓕 R :=
    (measurable_const.add (continuous_abs.measurable.comp hG.measurable)).stronglyMeasurable
  have hU : IsStronglyPredictable 𝓕 U := (measurable_inv.comp hR.measurable).stronglyMeasurable
  have hU_le (t : ι) (ω : Ω) : |U t ω| ≤ 1 := by
    rw [abs_of_pos (inv_pos.2 (hR_pos t ω))]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (abs_nonneg _))
  have hRU (t : ι) (ω : Ω) : R t ω * U t ω = 1 := mul_inv_cancel₀ (hR_pos t ω).ne'
  have hW_pred : IsStronglyPredictable 𝓕 W :=
    stronglyMeasurable_of_tendsto atTop hV (tendsto_pi_nhds.2 fun p ↦ hW p.1 p.2)
  -- the bounded processes `K n = U V n` and `K₀ = U W`
  set K : ℕ → ι → Ω → ℝ := fun n t ω ↦ U t ω * V n t ω with hK_def
  set K₀ : ι → Ω → ℝ := fun t ω ↦ U t ω * W t ω with hK₀_def
  have hK (n : ℕ) : IsStronglyPredictable 𝓕 (K n) := hU.mul (hV n)
  have hK₀ : IsStronglyPredictable 𝓕 K₀ := hU.mul hW_pred
  have hK_le (n : ℕ) (t : ι) (ω : Ω) : |K n t ω| ≤ 1 := by
    rw [hK_def, abs_mul, abs_of_pos (inv_pos.2 (hR_pos t ω)), inv_mul_le_iff₀ (hR_pos t ω),
      mul_one]
    exact (hVG n t ω).trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
  have hK_lim (t : ι) (ω : Ω) : Tendsto (fun n ↦ K n t ω) atTop (𝓝 (K₀ t ω)) :=
    (hW t ω).const_mul (U t ω)
  have hK₀_le (t : ι) (ω : Ω) : |K₀ t ω| ≤ 1 :=
    le_of_tendsto' ((hK_lim t ω).abs) fun n ↦ hK_le n t ω
  have h_bdd {L : ι → Ω → ℝ} (hL : ∀ t ω, |L t ω| ≤ 1) (ω : Ω) (t : ι) :
      BddAbove ((fun s ↦ ‖L s ω‖) '' Iic t) :=
    ⟨1, fun _ ⟨s, _, hs⟩ ↦ hs ▸ (Real.norm_eq_abs _).trans_le (hL s ω)⟩
  -- `∫ K n dX → ∫ K₀ dX` by dominated convergence
  have h₁ : TendstoEmery 𝓕 P (fun n ↦ (K n ●[𝓕, P] X)) (K₀ ●[𝓕, P] X) :=
    hX.tendstoEmery_stochIntegral_lsmul hK hK₀ hK_le hK_lim
      (fun n ↦ isSemimartingale_semimartIntegral)
      (fun n ↦ hX.semimartIntegral_eq_stochIntegral_of_bddAbove (hK n) (h_bdd (hK_le n)))
      isSemimartingale_semimartIntegral
      (hX.semimartIntegral_eq_stochIntegral_of_bddAbove hK₀ (h_bdd hK₀_le))
  -- `∫ K n dX = ∫ U d(Z n) → ∫ U dY`
  have h₂ : TendstoEmery 𝓕 P (fun n ↦ (K n ●[𝓕, P] X)) (U ●[𝓕, P] Y) := by
    refine h.stochIntegral_lsmul hZ hY hU hU_le (fun n ↦ isSemimartingale_semimartIntegral)
      (fun n ↦ ?_) (hY.semimartIntegral_eq_stochIntegral_of_bddAbove hU (h_bdd hU_le))
    have hVn_le (t : ι) (ω : Ω) : ‖V n t ω‖ ≤ c n := (Real.norm_eq_abs _).trans_le (hV_le n t ω)
    filter_upwards [hX.semimartIntegral_eq_stochIntegral_of_bddAbove
        (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)) (hK n) (h_bdd (hK_le n)),
      hX.ae_stochIntegral_lsmul_stochIntegral
        (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)) (hV n) hVn_le
        (hZ n) (hZ_eq n) hU (M := 1) hU_le] with ω h₁ h₂ t
    rw [h₁ t, h₂ t]
    rfl
  have h_eq : ∀ᵐ ω ∂P, ∀ t, (K₀ ●[𝓕, P] X) t ω = (U ●[𝓕, P] Y) t ω :=
    (h₁.tendstoUcp (fun n ↦ isSemimartingale_semimartIntegral)
      isSemimartingale_semimartIntegral).ae_eq
      (h₂.tendstoUcp (fun n ↦ isSemimartingale_semimartIntegral)
        isSemimartingale_semimartIntegral)
  -- `R ∈ L(∫ U dY)` and `∫ R d(∫ U dY) = ∫ R U dY = Y - Y_⊥`
  have hUY : IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) U Y 𝓕 P :=
    hY.isSemimartIntegrable_of_bddAbove hU (h_bdd hU_le)
  have h_one : (fun t ω ↦ R t ω • U t ω) = fun _ _ ↦ (1 : ℝ) := by
    funext t ω
    exact hRU t ω
  have h_one_int : IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun t ω ↦ R t ω • U t ω) Y 𝓕 P := by
    rw [h_one]
    exact hY.isSemimartIntegrable_of_bddAbove (isStronglyPredictable_const 𝓕 _)
      (h_bdd fun _ _ ↦ by simp)
  obtain ⟨hRUY, hRUY_eq⟩ := hUY.isSemimartIntegrable_semimartIntegral hY hR h_one_int
  -- `R ∈ L(∫ K₀ dX)`, with the same integral
  obtain ⟨hRK, hRK_eq⟩ := hRUY.congr_right isSemimartingale_semimartIntegral
    isSemimartingale_semimartIntegral (X' := K₀ ●[𝓕, P] X) (by
      filter_upwards [h_eq] with ω hω t
      rw [hω t, hω ⊥])
  -- associativity: `W = R K₀ ∈ L(X)` and `∫ W dX = ∫ R d(∫ K₀ dX)`
  have hK₀X : IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) K₀ X 𝓕 P :=
    hX.isSemimartIntegrable_of_bddAbove hK₀ (h_bdd hK₀_le)
  obtain ⟨hWX, hWX_eq⟩ := hK₀X.smul_of_isSemimartIntegrable hX hRK
  have h_W : (fun t ω ↦ R t ω • K₀ t ω) = W := by
    funext t ω
    simp only [hK₀_def, smul_eq_mul, ← mul_assoc, hRU, one_mul]
  rw [h_W] at hWX hWX_eq
  refine ⟨hWX, ?_⟩
  filter_upwards [hWX_eq, hRK_eq, hRUY_eq, hY.semimartIntegral_eq_stochIntegral_of_bddAbove
      (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F))
      (isStronglyPredictable_const 𝓕 (1 : ℝ)) (h_bdd fun _ _ ↦ by simp),
    hY.ae_stochIntegral_lsmul_one] with ω h₁ h₂ h₃ h₄ h₅ t
  rw [h₁ t, h₂ t, h₃ t, h_one, h₄ t, h₅ t]

/-- **Integrals along a sequence with summable increments**: let `V n` be bounded predictable real
processes, `Z n` versions of the integrals `∫ V n dX` against a semimartingale `X` with values in a
Hilbert space, converging in the Émery topology to a semimartingale `Y`, and `N` the predictable set
where the series `∑ |V (n + 1) - V n|` diverges. If the integrals of the processes `1_N V n`
vanish, then there is `W ∈ L(X)` with `∫ W dX = Y - Y_⊥`: the processes `1_{Nᶜ} V n` converge
pointwise to some `W` and are dominated by the finite process
`1_{Nᶜ} (|V 0| + ∑ |V (n + 1) - V n|)`, so that
`IsSemimartingale.isSemimartIntegrable_of_tendsto_of_tendstoEmery` applies. -/
theorem IsSemimartingale.exists_isSemimartIntegrable_of_tendstoEmery_of_tsum
    (hX : IsSemimartingale X 𝓕 P) {V : ℕ → ι → Ω → ℝ} (hV : ∀ n, IsStronglyPredictable 𝓕 (V n))
    {c : ℕ → ℝ} (hV_le : ∀ n t ω, |V n t ω| ≤ c n) {Z : ℕ → ι → Ω → F}
    (hZ : ∀ n, IsSemimartingale (Z n) 𝓕 P)
    (hZ_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t,
      Z n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (V n) X 𝓕 P t ω)
    {Y : ι → Ω → F} (hY : IsSemimartingale Y 𝓕 P) (h : TendstoEmery 𝓕 P Z Y)
    (h_null : ∀ n, ∀ᵐ ω ∂P, ∀ t, stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun t ω ↦ {p : ι × Ω | ∑' j, ‖V (j + 1) p.1 p.2 - V j p.1 p.2‖ₑ = ∞}.indicator
        (Function.uncurry (V n)) (t, ω)) X 𝓕 P t ω = 0) :
    ∃ W : ι → Ω → ℝ, IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) W X 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, (W ●[𝓕, P] X) t ω = Y t ω - Y ⊥ ω := by
  classical
  -- the set `N` where the series of the increments diverges
  set N : Set (ι × Ω) := {p | ∑' j, ‖V (j + 1) p.1 p.2 - V j p.1 p.2‖ₑ = ∞}
  set D : ℕ → ι → Ω → ℝ := fun j t ω ↦ V (j + 1) t ω - V j t ω
  set S : ι → Ω → ℝ≥0∞ := fun t ω ↦ ∑' j, ‖D j t ω‖ₑ
  have hS : Measurable[𝓕.predictable] (Function.uncurry S) := by
    have h (j : ℕ) : Measurable[𝓕.predictable] (fun p : ι × Ω ↦ ‖D j p.1 p.2‖ₑ) :=
      measurable_eNorm.comp ((hV _).sub (hV _)).measurable
    let _ : MeasurableSpace (ι × Ω) := 𝓕.predictable
    exact Measurable.tsum h
  have hN : MeasurableSet[𝓕.predictable] N := hS (measurableSet_singleton ∞)
  -- the processes `1_{Nᶜ} V j`, their limit `W` and the bound `G`
  set V' : ℕ → ι → Ω → ℝ := fun j t ω ↦ if (t, ω) ∈ N then 0 else V j t ω with hV'_def
  set G : ι → Ω → ℝ := fun t ω ↦
    if (t, ω) ∈ N then 0 else (‖V 0 t ω‖ₑ + S t ω).toReal with hG_def
  set W : ι → Ω → ℝ := fun t ω ↦
    if (t, ω) ∈ N then 0 else limUnder atTop (fun j ↦ V j t ω) with hW_def
  have hV' (j : ℕ) : IsStronglyPredictable 𝓕 (V' j) :=
    StronglyMeasurable.ite hN stronglyMeasurable_const (hV j)
  have hG : IsStronglyPredictable 𝓕 G := by
    have h₁ : Measurable[𝓕.predictable]
        (fun p : ι × Ω ↦ (‖V 0 p.1 p.2‖ₑ + S p.1 p.2).toReal) :=
      ((measurable_eNorm.comp (hV 0).measurable).add hS).ennreal_toReal
    exact (Measurable.ite hN measurable_const h₁).stronglyMeasurable
  have hV'_le (j : ℕ) (t : ι) (ω : Ω) : |V' j t ω| ≤ c j := by
    simp only [hV'_def]
    split_ifs
    · simpa using (abs_nonneg _).trans (hV_le j t ω)
    · exact hV_le j t ω
  -- the bound by the series of the increments
  have hV_tel (j : ℕ) (t : ι) (ω : Ω) : ‖V j t ω‖ₑ ≤ ‖V 0 t ω‖ₑ + S t ω := by
    have h_sum : V j t ω = V 0 t ω + ∑ i ∈ Finset.range j, D i t ω := by
      rw [Finset.sum_range_sub (fun i ↦ V i t ω) j]
      ring
    rw [h_sum]
    exact (eNorm_add_le _ _).trans (add_le_add le_rfl
      ((eNorm_sum_le _ _).trans (sum_le_tsum _)))
  have hV'G (j : ℕ) (t : ι) (ω : Ω) : |V' j t ω| ≤ G t ω := by
    simp only [hV'_def, hG_def]
    split_ifs with h
    · simp
    · have h_fin : ‖V 0 t ω‖ₑ + S t ω ≠ ∞ := ENNReal.add_ne_top.2 ⟨eNorm_ne_top, h⟩
      rw [← Real.norm_eq_abs, ← toReal_eNorm]
      exact ENNReal.toReal_mono h_fin (hV_tel j t ω)
  have hW_lim (t : ι) (ω : Ω) : Tendsto (fun j ↦ V' j t ω) atTop (𝓝 (W t ω)) := by
    by_cases h : (t, ω) ∈ N
    · simp only [hV'_def, hW_def, h, ite_true]
      exact tendsto_const_nhds
    · have h_cauchy : CauchySeq (fun j ↦ V j t ω) :=
        cauchySeq_of_edist_le_of_tsum_ne_top (fun j ↦ ‖D j t ω‖ₑ)
          (fun j ↦ by rw [edist_comm, eDist_eq_eNorm_sub]) h
      simp only [hV'_def, hW_def, h, ite_false]
      exact h_cauchy.tendsto_limUnder
  -- the integrals of the `V' j` are those of the `V j`
  have hZ'_eq (j : ℕ) : ∀ᵐ ω ∂P, ∀ t,
      Z j t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (V' j) X 𝓕 P t ω := by
    set H : ι → Ω → ℝ := fun t ω ↦ N.indicator (Function.uncurry (V j)) (t, ω) with hH_def
    have h_sum : V' j + H = V j := by
      funext t ω
      simp only [Pi.add_apply, hV'_def, hH_def, indicator_apply]
      split_ifs <;> simp
    have hH_le (t : ι) (ω : Ω) : |H t ω| ≤ c j := by
      simp only [hH_def, indicator_apply]
      split_ifs
      · exact hV_le j t ω
      · simpa using (abs_nonneg _).trans (hV_le j t ω)
    have h_bdd {L : ι → Ω → ℝ} (hL : ∀ t ω, |L t ω| ≤ c j) (ω : Ω) (t : ι) :
        BddAbove ((fun s ↦ ‖L s ω‖) '' Iic t) :=
      ⟨c j, fun _ ⟨s, _, hs⟩ ↦ hs ▸ (Real.norm_eq_abs _).trans_le (hL s ω)⟩
    filter_upwards [hZ_eq j, hX.stochIntegral_add (B := ContinuousLinearMap.lsmul ℝ ℝ)
      (hV' j) (h_bdd (hV'_le j)) (show IsStronglyPredictable 𝓕 H from (hV j).indicator hN)
      (h_bdd hH_le), h_null j]
      with ω h1 h2 h3 t
    rw [h1 t, ← h_sum, h2 t, h3 t, add_zero]
  exact ⟨W, hX.isSemimartIntegrable_of_tendsto_of_tendstoEmery hV' hV'_le hG hV'G hW_lim hZ
    hZ'_eq hY h⟩

end Limit

/-! ### Closedness of the space of integrals -/

section Closedness

variable {X : ι → Ω → ℝ}

/-- **The canonical decomposition after removing the large jumps**: let `Z n` be versions of the
integrals `∫ V n dX` of bounded predictable processes, almost surely uniformly Cauchy on compacts.
For the process `J` of `IsSemimartingale.exists_jump_le_one_of_uniformCauchySeqOn`, the canonical
decomposition `X - J = (X - J)_⊥ + M + A` has a locally square-integrable martingale part `M`, and
almost surely `|V n Δ(X - J)| ≤ 1` and `|V n ΔA| ≤ 1`. -/
lemma IsSemimartingale.exists_decomposition_of_uniformCauchySeqOn (hX : IsSemimartingale X 𝓕 P)
    {V : ℕ → ι → Ω → ℝ} (hV : ∀ n, IsStronglyPredictable 𝓕 (V n)) {c : ℕ → ℝ}
    (hV_le : ∀ n t ω, |V n t ω| ≤ c n) {Z : ℕ → ι → Ω → ℝ}
    (hZ : ∀ n, IsSemimartingale (Z n) 𝓕 P)
    (hZ_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t,
      Z n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (V n) X 𝓕 P t ω)
    (h_unif : ∀ᵐ ω ∂P, ∀ T, UniformCauchySeqOn (fun n t ↦ Z n t ω) atTop (Iic T)) :
    ∃ J M A : ι → Ω → ℝ, StronglyAdapted 𝓕 J ∧ HasFiniteVariation J ∧
      (∀ ω t, ∃ S : Finset ι, ∀ f : ι → ℝ≥0∞, ∫⁻ s in Ioc ⊥ t, f s
        ∂(stieltjesMeasureOfMono (variationProcess J ⊥ · ω)) ≤ ∑ s ∈ S, f s * ‖Δ (X · ω) s‖ₑ) ∧
      IsSemimartingaleDecomposition (fun t ω ↦ X t ω - J t ω) M A 𝓕 P ∧
      IsStronglyPredictable 𝓕 A ∧ IsLocallySquareIntegrable M 𝓕 P ∧ StronglyAdapted 𝓕 M ∧
      (∀ ω, IsCadlag (M · ω)) ∧
      (∀ᵐ ω ∂P, ∀ s n, |V n s ω * (Δ (X · ω) s - Δ (J · ω) s)| ≤ 1) ∧
      ∀ᵐ ω ∂P, ∀ s n, |V n s ω * Δ (A · ω) s| ≤ 1 := by
  obtain ⟨J, hJ_ad, hJ_fv, hJ_cadlag, -, hJ_jump, hJ_le⟩ :=
    hX.exists_jump_le_one_of_uniformCauchySeqOn hV hV_le hZ hZ_eq h_unif
  have hX' : IsSemimartingale (fun t ω ↦ X t ω - J t ω) 𝓕 P :=
    hX.sub (hJ_fv.isSemimartingale hJ_ad)
  have h_jump_eq (ω : Ω) (s : ι) :
      Δ (fun t ↦ X t ω - J t ω) s = Δ (X · ω) s - Δ (J · ω) s :=
    jump_sub ((hX.isCadlag ω).tendsto_nhdsLT s) ((hJ_cadlag ω).tendsto_nhdsLT s)
  obtain ⟨M, A, hd, hA_pred, -, hM_loc, hM_ad, hM_cadlag, -⟩ :=
    hX'.exists_isLocallySquareIntegrable_of_jump_le_one (by
      filter_upwards [hJ_jump] with ω hω s
      rw [Real.norm_eq_abs, h_jump_eq]
      exact (hω s).1)
  refine ⟨J, M, A, hJ_ad, hJ_fv, hJ_le, hd, hA_pred, hM_loc, hM_ad, hM_cadlag, ?_, ?_⟩
  · filter_upwards [hJ_jump] with ω hω s n using (hω s).2 n
  · have h' (n : ℕ) := hd.ae_abs_mul_jump_le_one hA_pred hM_loc hM_ad hM_cadlag (hV n)
      (hV_le n) (by
        filter_upwards [hJ_jump] with ω hω s
        rw [h_jump_eq]
        exact (hω s).2 n)
    filter_upwards [ae_all_iff.2 h'] with ω hω s n using hω n s

/-- **The divergence set of a fast sequence is negligible**: let `Z n` be versions of the integrals
`∫ V n dX` of bounded predictable processes, `X - J = (X - J)_⊥ + M + A` a decomposition as in
`IsSemimartingale.exists_decomposition_of_uniformCauchySeqOn`, and `u j → ∞`. Assume that almost
surely, for all large `j`, the quantities `sup_{t ≤ u j} |Z (j + 1) - Z j|`,
`∫_{(⊥, u j]} |V (j + 1) - V j| d|A|` and `∫_{(⊥, u j]} |V (j + 1) - V j|² d(⟨M⟩ + ∑ |ΔM|²)` are
smaller than `8⁻ʲ`. Then a bounded predictable `H` which vanishes where the series
`∑ |V (j + 1) - V j|` converges has a vanishing integral against `X`.

The predictable set `N` where the series diverges is null for `d(⟨M⟩ + ∑ |ΔM|²)` and `d|A|`, by
`MeasureTheory.ae_tsum_ne_top_of_tsum_lintegral_sq_ne_top` and
`MeasureTheory.ae_tsum_ne_top_of_tsum_lintegral_ne_top`. It is null for `d|J|`, which is carried by
jump times of `X`, since the jumps `(V (j + 1) - V j) ΔX` of `Z (j + 1) - Z j` are at most
`2 · 8⁻ʲ`. Then `IsSemimartingale.ae_stochIntegral_eq_zero` applies. -/
lemma IsSemimartingale.ae_stochIntegral_eq_zero_of_eventually_lt (hX : IsSemimartingale X 𝓕 P)
    {V : ℕ → ι → Ω → ℝ} (hV : ∀ n, IsStronglyPredictable 𝓕 (V n)) {c : ℕ → ℝ}
    (hV_le : ∀ n t ω, |V n t ω| ≤ c n) {Z : ℕ → ι → Ω → ℝ}
    (hZ : ∀ n, IsSemimartingale (Z n) 𝓕 P)
    (hZ_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t,
      Z n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (V n) X 𝓕 P t ω)
    {J M A : ι → Ω → ℝ} (hJ_ad : StronglyAdapted 𝓕 J) (hJ_fv : HasFiniteVariation J)
    (hJ_le : ∀ ω t, ∃ S : Finset ι, ∀ f : ι → ℝ≥0∞, ∫⁻ s in Ioc ⊥ t, f s
      ∂(stieltjesMeasureOfMono (variationProcess J ⊥ · ω)) ≤ ∑ s ∈ S, f s * ‖Δ (X · ω) s‖ₑ)
    (hd : IsSemimartingaleDecomposition (fun t ω ↦ X t ω - J t ω) M A 𝓕 P)
    (hM_loc : IsLocallySquareIntegrable M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) {u : ℕ → ι} (hu : Tendsto u atTop atTop)
    (hZ_fast : ∀ᵐ ω ∂P, ∀ᶠ j in atTop,
      ⨆ (t : ι) (_ : t ≤ u j), ‖Z (j + 1) t ω - Z j t ω‖ₑ < 8⁻¹ ^ j)
    (hA_fast : ∀ᵐ ω ∂P, ∀ᶠ j in atTop, ∫⁻ s in Ioc ⊥ (u j), ‖V (j + 1) s ω - V j s ω‖ₑ
      ∂(stieltjesMeasureOfMono (variationProcess A ⊥ · ω)) < 8⁻¹ ^ j)
    (hM_fast : ∀ᵐ ω ∂P, ∀ᶠ j in atTop, ∫⁻ s in Ioc ⊥ (u j), ‖V (j + 1) s ω - V j s ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono
        (fun s ↦ predQuadVariation M P 𝓕 s ω + jumpSqSumReal M s ω)) < 8⁻¹ ^ j)
    {H : ι → Ω → ℝ} (hH : IsStronglyPredictable 𝓕 H) {C : ℝ} (hH_le : ∀ t ω, |H t ω| ≤ C)
    (hH_zero : ∀ t ω, ∑' j, ‖V (j + 1) t ω - V j t ω‖ₑ ≠ ∞ → H t ω = 0) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) H X 𝓕 P t ω = 0 := by
  classical
  have hA_fv := hd.hasFiniteVariation
  -- the jumps of the integrals
  have h_jumpZ (n : ℕ) := hX.ae_jump_eq_mul_of_abs_le (hV n) (hV_le n) (hZ_eq n)
  set e : ℕ → ℝ≥0∞ := fun j ↦ 8⁻¹ ^ j with he_def
  have he_top (j : ℕ) : e j ≠ ∞ := ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (by norm_num))
  have he_sum : ∑' j, e j ≠ ∞ := (tsum_geometric_lt_top.2 (ENNReal.inv_lt_one.2 (by norm_num))).ne
  -- the series `S` of the increments `D j`
  set D : ℕ → ι → Ω → ℝ := fun j t ω ↦ V (j + 1) t ω - V j t ω
  have hD (j : ℕ) : IsStronglyPredictable 𝓕 (D j) := (hV _).sub (hV _)
  set S : ι → Ω → ℝ≥0∞ := fun t ω ↦ ∑' j, ‖D j t ω‖ₑ
  have hD_path (j : ℕ) (ω : Ω) : Measurable fun s ↦ ‖D j s ω‖ₑ :=
    measurable_eNorm.comp (((hD j).mono 𝓕.predictable_le_prod).comp_measurable
      measurable_prodMk_right).measurable
  have hS_sec (ω : Ω) : MeasurableSet {s : ι | S s ω = ∞} :=
    (Measurable.tsum fun j ↦ hD_path j ω) (measurableSet_singleton ∞)
  have hD_le (j : ℕ) (s : ι) (ω : Ω) : ‖D j s ω‖ₑ ≤ ENNReal.ofReal (c (j + 1) + c j) := by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (add_le_add (hV_le _ s ω) (hV_le _ s ω)))
  -- finiteness of the measures of the intervals `(⊥, t]`
  obtain ⟨μC, hμC_def⟩ : ∃ μC : Ω → Measure ι, μC = fun ω ↦ stieltjesMeasureOfMono
      (fun s ↦ predQuadVariation M P 𝓕 s ω + jumpSqSumReal M s ω) := ⟨_, rfl⟩
  have hM_fast' : ∀ᵐ ω ∂P, ∀ᶠ j in atTop, ∫⁻ s in Ioc ⊥ (u j), ‖D j s ω‖ₑ ^ 2 ∂(μC ω) < e j := by
    simpa only [hμC_def] using hM_fast
  have hC_mono (ω : Ω) :
      Monotone (fun s ↦ predQuadVariation M P 𝓕 s ω + jumpSqSumReal M s ω) :=
    (monotone_predQuadVariation ω).add (monotone_jumpSqSumReal ω)
  have hC_rc (ω : Ω) :
      IsRightContinuous (fun s ↦ predQuadVariation M P 𝓕 s ω + jumpSqSumReal M s ω) :=
    fun t ↦ ((isCadlag_predQuadVariation ω).isRightContinuous t).add
      (isRightContinuous_jumpSqSumReal ω t)
  have hμC_fin (ω : Ω) (t : ι) : μC ω (Ioc ⊥ t) ≠ ∞ := by
    rw [hμC_def, stieltjesMeasureOfMono_Ioc (hC_mono ω) (hC_rc ω)]
    exact ENNReal.ofReal_ne_top
  have hμA_fin (ω : Ω) (t : ι) :
      stieltjesMeasureOfMono (variationProcess A ⊥ · ω) (Ioc ⊥ t) ≠ ∞ := by
    rw [stieltjesMeasureOfMono_Ioc (hA_fv.monotone_variationProcess ω)
      (hA_fv.hasFiniteVariation_variationProcess.isRightContinuous ω)]
    exact ENNReal.ofReal_ne_top
  /- `N` is null for `d(⟨M⟩ + ∑ |ΔM|²)`, `d|A|` and `d|J|` -/
  have hNM : ∀ᵐ ω ∂P, ∀ t, ∀ᵐ s ∂((μC ω).restrict (Ioc ⊥ t)), S s ω ≠ ∞ := by
    filter_upwards [hM_fast'] with ω hω t
    obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hω
    refine ae_tsum_ne_top_of_tsum_lintegral_sq_ne_top (d := fun j s ↦ ‖D j s ω‖ₑ)
      (fun j ↦ (hD_path j ω).aemeasurable) ?_
    have h28 : (2 : ℝ≥0∞) * 8⁻¹ < 1 := by
      rw [← div_eq_mul_inv, ENNReal.div_lt_iff (by norm_num) (by norm_num), one_mul]
      norm_num
    refine ENNReal.tsum_ne_top_of_eventually_le (b := fun j ↦ (2 * 8⁻¹) ^ j) (fun j ↦ ?_)
      (tsum_geometric_lt_top.2 h28).ne ?_
    · refine ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
          (hμC_fin ω t)) ((lintegral_mono fun s ↦ pow_le_pow_left₀ zero_le (hD_le j s ω) 2).trans
            (setLIntegral_const _ _).le))
    · filter_upwards [eventually_ge_atTop j₀, hu.eventually (eventually_ge_atTop t)] with j hj htj
      calc 2 ^ j * ∫⁻ s in Ioc ⊥ t, ‖D j s ω‖ₑ ^ 2 ∂(μC ω)
          ≤ 2 ^ j * e j := mul_le_mul' le_rfl ((lintegral_mono_set (Ioc_subset_Ioc_right htj)).trans
            (hj₀ j hj).le)
        _ = (2 * 8⁻¹) ^ j := by rw [he_def, mul_pow]
  have hNA : ∀ᵐ ω ∂P, ∀ t, ∀ᵐ s ∂((stieltjesMeasureOfMono (variationProcess A ⊥ · ω)).restrict
      (Ioc ⊥ t)), S s ω ≠ ∞ := by
    filter_upwards [hA_fast] with ω hω t
    obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hω
    refine ae_tsum_ne_top_of_tsum_lintegral_ne_top (d := fun j s ↦ ‖D j s ω‖ₑ)
      (fun j ↦ (hD_path j ω).aemeasurable) ?_
    refine ENNReal.tsum_ne_top_of_eventually_le (b := e) (fun j ↦ ?_) he_sum ?_
    · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hμA_fin ω t))
        ((lintegral_mono fun s ↦ hD_le j s ω).trans (setLIntegral_const _ _).le)
    · filter_upwards [eventually_ge_atTop j₀, hu.eventually (eventually_ge_atTop t)] with j hj htj
      exact (lintegral_mono_set (Ioc_subset_Ioc_right htj)).trans (hj₀ j hj).le
  have hNJ : ∀ᵐ ω ∂P, ∀ t, ∀ᵐ s ∂((stieltjesMeasureOfMono (variationProcess J ⊥ · ω)).restrict
      (Ioc ⊥ t)), S s ω ≠ ∞ := by
    filter_upwards [hZ_fast, ae_all_iff.2 h_jumpZ] with ω hω hjump t
    obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hω
    -- the series converges at the jump times of `X`
    have h_conv (s : ι) (hs : Δ (X · ω) s ≠ 0) : S s ω ≠ ∞ := by
      have hx : ‖Δ (X · ω) s‖ₑ ≠ 0 := by simpa using hs
      refine ENNReal.tsum_ne_top_of_eventually_le (b := fun j ↦ 2 * e j / ‖Δ (X · ω) s‖ₑ)
        (fun j ↦ eNorm_ne_top) ?_ ?_
      · simp_rw [div_eq_mul_inv]
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
        exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top he_sum)
          (ENNReal.inv_ne_top.2 hx)
      filter_upwards [eventually_ge_atTop j₀, hu.eventually (eventually_ge_atTop s)] with j hj hsj
      rw [ENNReal.le_div_iff_mul_le (Or.inl hx) (Or.inl eNorm_ne_top)]
      have h_jump_le : ‖Δ (Z (j + 1) · ω) s - Δ (Z j · ω) s‖ ≤ 2 * (e j).toReal := by
        rw [← jump_sub (((hZ _).isCadlag ω).tendsto_nhdsLT s)
          (((hZ _).isCadlag ω).tendsto_nhdsLT s)]
        refine norm_jump_le fun r hr ↦ ?_
        rw [Pi.sub_apply, ← toReal_eNorm]
        exact ENNReal.toReal_mono (he_top j) ((le_iSup₂ (f := fun (t : ι) (_ : t ≤ u j) ↦
          ‖Z (j + 1) t ω - Z j t ω‖ₑ) r (hr.trans hsj)).trans (hj₀ j hj).le)
      rw [hjump (j + 1) s, hjump j s, ← sub_mul] at h_jump_le
      rw [← eNorm_mul, ← ofReal_norm]
      calc ENNReal.ofReal ‖D j s ω * Δ (X · ω) s‖ ≤ ENNReal.ofReal (2 * (e j).toReal) :=
            ENNReal.ofReal_le_ofReal h_jump_le
        _ = 2 * e j := by
            rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_toReal (he_top j)]
            norm_num
    obtain ⟨T₀, hT₀⟩ := hJ_le ω t
    rw [ae_iff]
    simp only [ne_eq, not_not]
    rw [← lintegral_indicator_one (hS_sec ω)]
    refine le_antisymm ((hT₀ _).trans (le_of_eq (Finset.sum_eq_zero fun s _ ↦ ?_))) zero_le
    by_cases hs : S s ω = ∞
    · have hX0 : Δ (X · ω) s = 0 := not_not.1 fun h ↦ h_conv s h hs
      simp [hX0]
    · simp [indicator_of_notMem (show s ∉ {s : ι | S s ω = ∞} from hs)]
  /- conclusion -/
  have hH_zero' (ω : Ω) (s : ι) (hs : S s ω ≠ ∞) : ‖H s ω‖ₑ = 0 := by
    rw [hH_zero s ω hs, eNorm_zero]
  refine hX.ae_stochIntegral_eq_zero hJ_ad hJ_fv hd hM_loc hM_ad hM_cadlag hH hH_le ?_ ?_ ?_
  · filter_upwards [hNM] with ω hω t
    simp only [hμC_def] at hω
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hω t] with s hs
    rw [hH_zero' ω s hs]
    simp
  · filter_upwards [hNA] with ω hω t
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hω t] with s hs
    rw [hH_zero' ω s hs]
  · filter_upwards [hNJ] with ω hω t
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hω t] with s hs
    rw [hH_zero' ω s hs]

/-- **A gauge for the fast subsequences**: let `Z n` be versions of the integrals `∫ V n dX` of
bounded predictable processes, almost surely uniformly Cauchy on compacts and Cauchy in the Émery
topology. There are random variables `Q j n m ≥ 0` such that
* for every `j`, `Q j n m → 0` in probability as `n, m → ∞`;
* for every sequence `φ` such that almost surely `Q j (φ (j + 1)) (φ j) < 8⁻ʲ` for all large `j`,
  the predictable set `N` where the series `∑ |V (φ (j + 1)) - V (φ j)|` diverges is negligible for
  `X`: every bounded predictable `H` vanishing outside `N` has a vanishing integral against `X`.

Such sequences `φ` exist by `MeasureTheory.exists_strictMono_ae_eventually_lt`. For a vector-valued
integrator, the gauges of countably many coordinates can be combined into a single one, for which
a fast sequence is eventually fast for all the coordinates.

`Q j n m` is the sum of `sup_{t ≤ u j} |Z n - Z m|`, `∫_{(⊥, u j]} |V n - V m| d|A|` and
`∫_{(⊥, u j]} |V n - V m|² d(⟨M⟩ + ∑ |ΔM|²)`, for times `u j → ∞` and the decomposition
`X - J = (X - J)_⊥ + M + A` of `IsSemimartingale.exists_decomposition_of_uniformCauchySeqOn`. The
Cauchy estimates `tendsto_measure_setLIntegral_variationProcess_sub` and
`tendsto_measure_setLIntegral_sq_sub` give the first property, and
`IsSemimartingale.ae_stochIntegral_eq_zero_of_eventually_lt` the second one. -/
lemma IsSemimartingale.exists_gauge_of_uniformCauchySeqOn (hX : IsSemimartingale X 𝓕 P)
    {V : ℕ → ι → Ω → ℝ} (hV : ∀ n, IsStronglyPredictable 𝓕 (V n)) {c : ℕ → ℝ}
    (hV_le : ∀ n t ω, |V n t ω| ≤ c n) {Z : ℕ → ι → Ω → ℝ}
    (hZ : ∀ n, IsSemimartingale (Z n) 𝓕 P)
    (hZ_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t,
      Z n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (V n) X 𝓕 P t ω)
    (h_unif : ∀ᵐ ω ∂P, ∀ T, UniformCauchySeqOn (fun n t ↦ Z n t ω) atTop (Iic T))
    (hC : CauchyEmery 𝓕 P Z) :
    ∃ Q : ℕ → ℕ → ℕ → Ω → ℝ≥0∞, (∀ j (ε : ℝ≥0∞), 0 < ε →
        Tendsto (fun p : ℕ × ℕ ↦ P {ω | ε ≤ Q j p.1 p.2 ω}) atTop (𝓝 0)) ∧
      ∀ φ : ℕ → ℕ, (∀ᵐ ω ∂P, ∀ᶠ j in atTop, Q j (φ (j + 1)) (φ j) ω < 8⁻¹ ^ j) →
        ∀ H : ι → Ω → ℝ, IsStronglyPredictable 𝓕 H → ∀ C : ℝ, (∀ t ω, |H t ω| ≤ C) →
          (∀ t ω, ∑' j, ‖V (φ (j + 1)) t ω - V (φ j) t ω‖ₑ ≠ ∞ → H t ω = 0) →
          ∀ᵐ ω ∂P, ∀ t, stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) H X 𝓕 P t ω = 0 := by
  have hZ_bot : ∀ᵐ ω ∂P, ∀ n, Z n ⊥ ω = 0 := ae_all_iff.2 fun n ↦ by
    filter_upwards [hZ_eq n] with ω hω
    rw [hω ⊥, stochIntegral_bot, Pi.zero_apply]
  -- the large jumps and the canonical decomposition of `X - J`
  obtain ⟨J, M, A, hJ_ad, hJ_fv, hJ_le, hd, hA_pred, hM_loc, hM_ad, hM_cadlag, hXJ_jump,
    hA_jump⟩ := hX.exists_decomposition_of_uniformCauchySeqOn hV hV_le hZ hZ_eq h_unif
  -- the Cauchy estimates
  have hVJ (T : ι) (ε : ℝ≥0∞) (hε : 0 < ε) :=
    tendsto_measure_setLIntegral_variationProcess_sub_of_le_sum hX hV hV_le hZ hZ_eq h_unif hJ_ad
      hJ_fv hJ_le T hε
  have hVA (T : ι) (ε : ℝ≥0∞) (hε : 0 < ε) := tendsto_measure_setLIntegral_variationProcess_sub hX
    hJ_ad hJ_fv hd hM_loc hM_ad hM_cadlag hA_pred hV hV_le hXJ_jump hZ hZ_eq hC hVJ T hε
  have hVM (T : ι) (ε : ℝ≥0∞) (hε : 0 < ε) := tendsto_measure_setLIntegral_sq_sub hX hJ_ad hJ_fv
    hd hM_loc hM_ad hM_cadlag hV hV_le (by
      filter_upwards [hXJ_jump, hA_jump] with ω h1 h2 s n using ⟨h1 s n, h2 s n⟩)
    hZ hZ_eq hC hVA hVJ T hε
  have hVS (T : ι) (ε : ℝ≥0∞) (hε : 0 < ε) : Tendsto (fun p : ℕ × ℕ ↦
      P {ω | ε ≤ ⨆ (t : ι) (_ : t ≤ T), ‖Z p.1 t ω - Z p.2 t ω‖ₑ}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hC.tendsto_measure_iSup_sub hZ T hε) (fun _ ↦ zero_le) fun p ↦ measure_mono_ae ?_
    filter_upwards [hZ_bot] with ω hω h_mem
    change ε ≤ _ at h_mem
    simpa [hω] using h_mem
  -- the gauge, on intervals `(⊥, u j]` with `u j → ∞`
  have : Nonempty ι := ⟨⊥⟩
  obtain ⟨u, -, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  refine ⟨fun j n m ω ↦ (⨆ (t : ι) (_ : t ≤ u j), ‖Z n t ω - Z m t ω‖ₑ)
      + ∫⁻ s in Ioc ⊥ (u j), ‖V n s ω - V m s ω‖ₑ
        ∂(stieltjesMeasureOfMono (variationProcess A ⊥ · ω))
      + ∫⁻ s in Ioc ⊥ (u j), ‖V n s ω - V m s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono
        (fun s ↦ predQuadVariation M P 𝓕 s ω + jumpSqSumReal M s ω)),
    fun j ε hε ↦ ?_, fun φ h_fast H hH C hH_le hH_zero ↦ ?_⟩
  · have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ((hVS (u j) _ hε3).add (hVA (u j) _ hε3)).add (hVM (u j) _ hε3))
      (fun _ ↦ zero_le) fun p ↦ measure_le_add_add_le_add ε
  · exact hX.ae_stochIntegral_eq_zero_of_eventually_lt (V := fun j ↦ V (φ j))
      (c := fun j ↦ c (φ j)) (fun j ↦ hV (φ j)) (fun j ↦ hV_le (φ j)) (fun j ↦ hZ (φ j))
      (fun j ↦ hZ_eq (φ j)) hJ_ad hJ_fv hJ_le hd hM_loc hM_ad hM_cadlag hu
      (h_fast.mono fun ω hω ↦ hω.mono fun j hj ↦ (le_self_add.trans le_self_add).trans_lt hj)
      (h_fast.mono fun ω hω ↦ hω.mono fun j hj ↦ (le_add_self.trans le_self_add).trans_lt hj)
      (h_fast.mono fun ω hω ↦ hω.mono fun j hj ↦ le_add_self.trans_lt hj) hH hH_le hH_zero

end Closedness

/-! ### Closedness for integrators with values in a Hilbert space -/

section Hilbert

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {X : ι → Ω → F}

/-- **Integrals with vanishing coordinates**: let `L k` be countably many continuous linear forms
which separate the points of `F`. If a bounded predictable real `H` has a vanishing integral
against every coordinate `L k ∘ X`, then it has a vanishing integral against `X`. -/
lemma IsSemimartingale.ae_stochIntegral_eq_zero_of_forall_continuousLinearMap
    (hX : IsSemimartingale X 𝓕 P) {κ : Type*} [Countable κ] {L : κ → F →L[ℝ] ℝ}
    (hL : ∀ x, (∀ k, L k x = 0) → x = 0) {H : ι → Ω → ℝ} (hH : IsStronglyPredictable 𝓕 H)
    {C : ℝ} (hH_le : ∀ t ω, |H t ω| ≤ C)
    (h : ∀ k, ∀ᵐ ω ∂P, ∀ t,
      stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) H (fun t ω ↦ L k (X t ω)) 𝓕 P t ω = 0) :
    ∀ᵐ ω ∂P, ∀ t, stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) H X 𝓕 P t ω = 0 := by
  have h' (k : κ) := hX.ae_stochIntegral_continuousLinearMap_comp_of_norm_le (L k) hH
    fun t ω ↦ (Real.norm_eq_abs _).trans_le (hH_le t ω)
  filter_upwards [ae_all_iff.2 h, ae_all_iff.2 h'] with ω h₁ h₂ t
  exact hL _ fun k ↦ (h₂ k t).symm.trans (h₁ k t)

/-- **Closedness of the space of integrals against a Hilbert-valued integrator, for bounded
integrands with almost surely uniformly Cauchy integrals**: the statement of
`IsSemimartingale.exists_isSemimartIntegrable_of_tendstoEmery_of_uniformCauchySeqOn` for an
integrator `X` with values in a separable Hilbert space.

The estimates for the finite variation part are genuinely real: the Émery topology only tests the
integrals against real integrands, which control the semivariation of a vector-valued process and
not its variation. The real gauges `Q k` of the coordinates `⟪e k, X⟫`, for a dense sequence `e`
(`IsSemimartingale.exists_gauge_of_uniformCauchySeqOn`), are combined into `∑_{k ≤ j} Q k j`,
which still tends to `0` in probability. A fast subsequence for it is eventually fast for every
`Q k`, so that the set `N` where `∑ |V (φ (j + 1)) - V (φ j)|` diverges is negligible for every
coordinate, hence for `X`
(`IsSemimartingale.ae_stochIntegral_eq_zero_of_forall_continuousLinearMap`). The separability of
`F` provides this countable family of coordinates, which determines the integrals. -/
theorem IsSemimartingale.exists_isSemimartIntegrable_of_tendstoEmery_of_uniformCauchySeqOn_hilbert
    [TopologicalSpace.SeparableSpace F] (hX : IsSemimartingale X 𝓕 P) {V : ℕ → ι → Ω → ℝ}
    (hV : ∀ n, IsStronglyPredictable 𝓕 (V n)) {c : ℕ → ℝ} (hV_le : ∀ n t ω, |V n t ω| ≤ c n)
    {Z : ℕ → ι → Ω → F} (hZ : ∀ n, IsSemimartingale (Z n) 𝓕 P)
    (hZ_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t,
      Z n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (V n) X 𝓕 P t ω)
    (h_unif : ∀ᵐ ω ∂P, ∀ T, UniformCauchySeqOn (fun n t ↦ Z n t ω) atTop (Iic T))
    {Y : ι → Ω → F} (hY : IsSemimartingale Y 𝓕 P) (h : TendstoEmery 𝓕 P Z Y) :
    ∃ W : ι → Ω → ℝ, IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) W X 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, (W ●[𝓕, P] X) t ω = Y t ω - Y ⊥ ω := by
  classical
  -- the coordinates along a dense sequence separate the points
  obtain ⟨e, he⟩ := TopologicalSpace.exists_dense_seq F
  set L : ℕ → F →L[ℝ] ℝ := fun k ↦ innerSL ℝ (e k) with hL_def
  have hL (x : F) (hx : ∀ k, L k x = 0) : x = 0 := by
    refine inner_self_eq_zero.1 (he.induction_on (p := fun y ↦ inner ℝ y x = 0) x
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const) fun k ↦ ?_)
    simpa [hL_def] using hx k
  -- the gauges of the coordinates
  have hZk_eq (k n : ℕ) : ∀ᵐ ω ∂P, ∀ t, L k (Z n t ω)
      = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (V n) (fun t ω ↦ L k (X t ω)) 𝓕 P t ω := by
    filter_upwards [hZ_eq n, hX.ae_stochIntegral_continuousLinearMap_comp_of_norm_le (L k) (hV n)
      fun t ω ↦ (Real.norm_eq_abs _).trans_le (hV_le n t ω)] with ω h₁ h₂ t
    rw [h₁ t, h₂ t]
  have hZk_unif (k : ℕ) : ∀ᵐ ω ∂P, ∀ T,
      UniformCauchySeqOn (fun n t ↦ L k (Z n t ω)) atTop (Iic T) := by
    filter_upwards [h_unif] with ω hω T
    exact (L k).uniformContinuous.comp_uniformCauchySeqOn (hω T)
  choose Q hQ hQ_null using fun k ↦
    (hX.continuousLinearMap_comp (L k)).exists_gauge_of_uniformCauchySeqOn hV hV_le
      (fun n ↦ (hZ n).continuousLinearMap_comp (L k)) (hZk_eq k) (hZk_unif k)
      ((h.cauchyEmery hZ hY).continuousLinearMap_comp hZ (L k))
  -- a common fast subsequence for the sums `∑_{k ≤ j} Q k j`
  have hQ' (j : ℕ) (ε : ℝ≥0∞) (hε : 0 < ε) : Tendsto (fun p : ℕ × ℕ ↦
      P {ω | ε ≤ ∑ k ∈ Finset.range (j + 1), Q k j p.1 p.2 ω}) atTop (𝓝 0) :=
    tendsto_measure_le_finsetSum (f := fun k (p : ℕ × ℕ) ω ↦ Q k j p.1 p.2 ω) _
      (fun k _ ↦ hQ k j) hε
  obtain ⟨φ, hφ, h_fast⟩ := exists_strictMono_ae_eventually_lt
    (Q := fun j n m ω ↦ ∑ k ∈ Finset.range (j + 1), Q k j n m ω) hQ' (e := fun j ↦ 8⁻¹ ^ j)
    (fun j ↦ ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) j)
    (tsum_geometric_lt_top.2 (ENNReal.inv_lt_one.2 (by norm_num))).ne
  have h_fast' (k : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ j in atTop, Q k j (φ (j + 1)) (φ j) ω < 8⁻¹ ^ j := by
    filter_upwards [h_fast] with ω hω
    filter_upwards [hω, eventually_ge_atTop k] with j hj hkj
    exact (Finset.single_le_sum (fun _ _ ↦ zero_le)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hkj))).trans_lt hj
  -- the set `N` where the series of the increments diverges
  set N : Set (ι × Ω) := {p | ∑' j, ‖V (φ (j + 1)) p.1 p.2 - V (φ j) p.1 p.2‖ₑ = ∞}
  have hN : MeasurableSet[𝓕.predictable] N :=
    measurableSet_predictable_tsum_eNorm_eq_top fun j ↦ (hV (φ (j + 1))).sub (hV (φ j))
  refine hX.exists_isSemimartIntegrable_of_tendstoEmery_of_tsum (V := fun j ↦ V (φ j))
    (c := fun j ↦ c (φ j)) (fun j ↦ hV (φ j)) (fun j ↦ hV_le (φ j)) (fun j ↦ hZ (φ j))
    (fun j ↦ hZ_eq (φ j)) hY ⟨fun ε hε ↦ (h.1 ε hε).comp hφ.tendsto_atTop,
      fun T ε hε ↦ (h.2 T ε hε).comp hφ.tendsto_atTop⟩ fun n ↦ ?_
  have hH_le (t : ι) (ω : Ω) : |N.indicator (Function.uncurry (V (φ n))) (t, ω)| ≤ c (φ n) := by
    rw [indicator_apply]
    split_ifs
    · exact hV_le (φ n) t ω
    · simpa using (abs_nonneg _).trans (hV_le (φ n) t ω)
  exact hX.ae_stochIntegral_eq_zero_of_forall_continuousLinearMap hL
    (H := fun t ω ↦ N.indicator (Function.uncurry (V (φ n))) (t, ω))
    ((hV (φ n)).indicator hN) hH_le fun k ↦ hQ_null k φ (h_fast' k) _
      ((hV (φ n)).indicator hN) _ hH_le fun t ω h ↦ indicator_of_notMem h _

/-- **Closedness of the space of integrals against a Hilbert-valued integrator, for bounded
integrands**: let `Z n` be versions of the integrals `∫ V n dX` of bounded predictable real
processes against a semimartingale `X` with values in a separable Hilbert space, converging in the
Émery topology to a semimartingale `Y`. Then there is `W ∈ L(X)` with `∫ W dX = Y - Y_⊥`. A
subsequence of the `Z n` is almost surely uniformly Cauchy on compacts, so that
`IsSemimartingale.exists_isSemimartIntegrable_of_tendstoEmery_of_uniformCauchySeqOn_hilbert`
applies. -/
theorem IsSemimartingale.exists_isSemimartIntegrable_of_tendstoEmery_of_abs_le_hilbert
    [TopologicalSpace.SeparableSpace F] (hX : IsSemimartingale X 𝓕 P) {V : ℕ → ι → Ω → ℝ}
    (hV : ∀ n, IsStronglyPredictable 𝓕 (V n)) {c : ℕ → ℝ} (hV_le : ∀ n t ω, |V n t ω| ≤ c n)
    {Z : ℕ → ι → Ω → F} (hZ : ∀ n, IsSemimartingale (Z n) 𝓕 P)
    (hZ_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t,
      Z n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (V n) X 𝓕 P t ω)
    {Y : ι → Ω → F} (hY : IsSemimartingale Y 𝓕 P) (h : TendstoEmery 𝓕 P Z Y) :
    ∃ W : ι → Ω → ℝ, IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) W X 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, (W ●[𝓕, P] X) t ω = Y t ω - Y ⊥ ω := by
  obtain ⟨φ, hφ, h_unif⟩ := exists_subseq_ae_uniformCauchySeqOn (P := P)
    (Z := fun n t ω ↦ Z n t ω - Z n ⊥ ω) ((h.cauchyEmery hZ hY).tendsto_measure_iSup_sub hZ)
  have hZ_bot : ∀ᵐ ω ∂P, ∀ n, Z n ⊥ ω = 0 := ae_all_iff.2 fun n ↦ by
    filter_upwards [hZ_eq n] with ω hω
    rw [hω ⊥, stochIntegral_bot, Pi.zero_apply]
  refine hX.exists_isSemimartIntegrable_of_tendstoEmery_of_uniformCauchySeqOn_hilbert
    (V := fun k ↦ V (φ k)) (c := fun k ↦ c (φ k)) (fun k ↦ hV (φ k)) (fun k ↦ hV_le (φ k))
    (fun k ↦ hZ (φ k)) (fun k ↦ hZ_eq (φ k)) ?_ hY
    ⟨fun ε hε ↦ (h.1 ε hε).comp hφ.tendsto_atTop, fun T ε hε ↦ (h.2 T ε hε).comp hφ.tendsto_atTop⟩
  filter_upwards [h_unif, hZ_bot] with ω h1 h2 T
  simpa [h2] using h1 T

/-- **Closedness of the space of stochastic integrals against a Hilbert-valued integrator**
(Mémin): for a semimartingale `X` with values in a separable Hilbert space, the space of the
integrals `∫ V dX` of the real processes `V ∈ L(X)` is closed in the Émery topology. If `∫ V n dX`
converge to a semimartingale `Y` in the Émery topology, there is `W ∈ L(X)` with
`∫ W dX = Y - Y_⊥`.

The integrals of suitable truncations of the `V n` converge to `Y` as well
(`TendstoEmery.exists_tendstoEmery_diagonal`), which reduces the statement to bounded integrands
(`IsSemimartingale.exists_isSemimartIntegrable_of_tendstoEmery_of_abs_le_hilbert`). The
separability of `F` provides a countable family of coordinates which determines the integrals;
see `IsSemimartingale.exists_isSemimartIntegrable_of_tendstoEmery_of_uniformCauchySeqOn_hilbert`. -/
theorem IsSemimartingale.exists_isSemimartIntegrable_of_tendstoEmery_hilbert
    [TopologicalSpace.SeparableSpace F] (hX : IsSemimartingale X 𝓕 P) {V : ℕ → ι → Ω → ℝ}
    (hV : ∀ n, IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) (V n) X 𝓕 P)
    {Y : ι → Ω → F} (hY : IsSemimartingale Y 𝓕 P)
    (h : TendstoEmery 𝓕 P (fun n ↦ V n ●[𝓕, P] X) Y) :
    ∃ W : ι → Ω → ℝ, IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) W X 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, (W ●[𝓕, P] X) t ω = Y t ω - Y ⊥ ω := by
  -- versions of the integrals of the truncations
  choose Z hZ hZ_eq using fun n ↦ hX.exists_isSemimartingale_stochIntegral_ite
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)) (hV n).isStronglyPredictable
  obtain ⟨m, hm⟩ := TendstoEmery.exists_tendstoEmery_diagonal (fun n k ↦ hZ n k)
    (fun n ↦ isSemimartingale_semimartIntegral) hY (fun n ↦ (hV n).tendstoEmery (hZ n) (hZ_eq n))
    h
  refine hX.exists_isSemimartIntegrable_of_tendstoEmery_of_abs_le_hilbert
    (V := fun n t ω ↦ if ‖V n t ω‖ ≤ m n then V n t ω else 0) (c := fun n ↦ m n)
    (fun n ↦ (hV n).isStronglyPredictable.ite_norm_le _) (fun n t ω ↦ ?_) (fun n ↦ hZ n (m n))
    (fun n ↦ hZ_eq n (m n)) hY hm
  rw [← Real.norm_eq_abs]
  exact norm_ite_norm_le_le (Nat.cast_nonneg _)

end Hilbert

/-! ### Closedness for real integrators -/

section Real

variable {X : ι → Ω → ℝ}

/-- **Closedness of the space of integrals, for bounded integrands with almost surely uniformly
Cauchy integrals**: let `Z n` be versions of the integrals `∫ V n dX` of bounded predictable
processes, almost surely uniformly Cauchy on compacts, converging in the Émery topology to a
semimartingale `Y`. Then there is `W ∈ L(X)` with `∫ W dX = Y - Y_⊥`. This is the case `F = ℝ` of
`IsSemimartingale.exists_isSemimartIntegrable_of_tendstoEmery_of_uniformCauchySeqOn_hilbert`. -/
theorem IsSemimartingale.exists_isSemimartIntegrable_of_tendstoEmery_of_uniformCauchySeqOn
    (hX : IsSemimartingale X 𝓕 P) {V : ℕ → ι → Ω → ℝ} (hV : ∀ n, IsStronglyPredictable 𝓕 (V n))
    {c : ℕ → ℝ} (hV_le : ∀ n t ω, |V n t ω| ≤ c n) {Z : ℕ → ι → Ω → ℝ}
    (hZ : ∀ n, IsSemimartingale (Z n) 𝓕 P)
    (hZ_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t,
      Z n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (V n) X 𝓕 P t ω)
    (h_unif : ∀ᵐ ω ∂P, ∀ T, UniformCauchySeqOn (fun n t ↦ Z n t ω) atTop (Iic T))
    {Y : ι → Ω → ℝ} (hY : IsSemimartingale Y 𝓕 P) (h : TendstoEmery 𝓕 P Z Y) :
    ∃ W : ι → Ω → ℝ, IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) W X 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, (W ●[𝓕, P] X) t ω = Y t ω - Y ⊥ ω :=
  hX.exists_isSemimartIntegrable_of_tendstoEmery_of_uniformCauchySeqOn_hilbert hV hV_le hZ hZ_eq
    h_unif hY h

/-- **Closedness of the space of integrals, for bounded integrands**: let `Z n` be versions of the
integrals `∫ V n dX` of bounded predictable processes, converging in the Émery topology to a
semimartingale `Y`. Then there is `W ∈ L(X)` with `∫ W dX = Y - Y_⊥`. This is the case `F = ℝ` of
`IsSemimartingale.exists_isSemimartIntegrable_of_tendstoEmery_of_abs_le_hilbert`. -/
theorem IsSemimartingale.exists_isSemimartIntegrable_of_tendstoEmery_of_abs_le
    (hX : IsSemimartingale X 𝓕 P) {V : ℕ → ι → Ω → ℝ} (hV : ∀ n, IsStronglyPredictable 𝓕 (V n))
    {c : ℕ → ℝ} (hV_le : ∀ n t ω, |V n t ω| ≤ c n) {Z : ℕ → ι → Ω → ℝ}
    (hZ : ∀ n, IsSemimartingale (Z n) 𝓕 P)
    (hZ_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t,
      Z n t ω = stochIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (V n) X 𝓕 P t ω)
    {Y : ι → Ω → ℝ} (hY : IsSemimartingale Y 𝓕 P) (h : TendstoEmery 𝓕 P Z Y) :
    ∃ W : ι → Ω → ℝ, IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) W X 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, (W ●[𝓕, P] X) t ω = Y t ω - Y ⊥ ω :=
  hX.exists_isSemimartIntegrable_of_tendstoEmery_of_abs_le_hilbert hV hV_le hZ hZ_eq hY h

/-- **Closedness of the space of stochastic integrals** (Mémin): for a real semimartingale `X`, the
space of the integrals `∫ V dX`, `V ∈ L(X)`, is closed in the Émery topology. If `∫ V n dX` converge
to a semimartingale `Y` in the Émery topology, there is `W ∈ L(X)` with `∫ W dX = Y - Y_⊥`. This is
the case `F = ℝ` of `IsSemimartingale.exists_isSemimartIntegrable_of_tendstoEmery_hilbert`. -/
theorem IsSemimartingale.exists_isSemimartIntegrable_of_tendstoEmery
    (hX : IsSemimartingale X 𝓕 P) {V : ℕ → ι → Ω → ℝ}
    (hV : ∀ n, IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) (V n) X 𝓕 P)
    {Y : ι → Ω → ℝ} (hY : IsSemimartingale Y 𝓕 P)
    (h : TendstoEmery 𝓕 P (fun n ↦ V n ●[𝓕, P] X) Y) :
    ∃ W : ι → Ω → ℝ, IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) W X 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, (W ●[𝓕, P] X) t ω = Y t ω - Y ⊥ ω :=
  hX.exists_isSemimartIntegrable_of_tendstoEmery_hilbert hV hY h

end Real

end ProbabilityTheory
