/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import BrownianMotion.StochasticIntegral.Jump
public import BrownianMotion.StochasticIntegral.SimpleProcess

/-!
# Jumps of the elementary stochastic integral

The jump of the elementary integral `V ●[B] X` at time `t` is `B (V t) (Δ X t)`, for any process
`X` whose paths have left limits. The jump convention is that of `Function.jump`: at a time that
covers some `s` the jump is the increment from `s`, which makes the statement valid on `ℕ` as well
as on `ℝ≥0`. The algebraic lemmas on `Function.jump` used here are in
`BrownianMotion.StochasticIntegral.Jump`.

## Main statements

* `ProbabilityTheory.SimpleProcess.jump_integral`: `Δ (V ●[B] X) t = B (V t) (Δ X t)`.
* `ProbabilityTheory.SimpleProcess.exists_tendsto_nhdsLT_integral`: the paths of the elementary
  integral against a process whose paths have left limits have left limits.
-/

@[expose] public section

open Filter Function Set
open scoped Topology

open MeasureTheory

namespace ProbabilityTheory

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F}

namespace SimpleProcess

/-- The jump of the elementary integral: `Δ (V ●[B] X) t = B (V t) (Δ X t)`, for a process `X` whose
path has a left limit at `t`. -/
theorem jump_integral (V : SimpleProcess E 𝓕) {ω : Ω} {t : ι}
    (hX : ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) :
    Δ (fun s ↦ (V ●[B] X) s ω) t = B (V t ω) (Δ (X · ω) t) := by
  rcases eq_or_ne t ⊥ with rfl | ht
  · simp
  have h_lim (a : ι) := exists_tendsto_nhdsLT_comp_min (f := (X · ω)) a hX
  have h_min (a : ι) : Δ (fun s ↦ X (min a s) ω) t = if t ≤ a then Δ (X · ω) t else 0 :=
    jump_comp_min (f := fun s ↦ X s ω) a
  simp_rw [integral_apply_eq_sum]
  rw [jump_finsetSum fun p _ ↦ ?_]
  swap
  · obtain ⟨l₂, hl₂⟩ := h_lim p.2
    obtain ⟨l₁, hl₁⟩ := h_lim p.1
    exact ⟨_, ((B (V.value p ω)).continuous.tendsto _).comp (hl₂.sub hl₁)⟩
  have h_term (p : ι × ι) (hp : p ∈ V.value.support) :
      Δ (fun s ↦ B (V.value p ω) (X (min p.2 s) ω - X (min p.1 s) ω)) t
        = (Set.Ioc p.1 p.2).indicator (fun _ ↦ B (V.value p ω) (Δ (X · ω) t)) t := by
    rw [(B (V.value p ω)).jump_comp (f := fun s ↦ X (min p.2 s) ω - X (min p.1 s) ω)
      (by
        obtain ⟨l₂, hl₂⟩ := h_lim p.2
        obtain ⟨l₁, hl₁⟩ := h_lim p.1
        exact ⟨_, hl₂.sub hl₁⟩),
      show (fun s ↦ X (min p.2 s) ω - X (min p.1 s) ω)
        = (fun s ↦ X (min p.2 s) ω) - (fun s ↦ X (min p.1 s) ω) from rfl,
      jump_sub (h_lim p.2) (h_lim p.1), h_min, h_min]
    have hp12 := V.le_of_mem_support_value p hp
    by_cases h1 : t ≤ p.1
    · simp [h1, h1.trans hp12]
    · by_cases h2 : t ≤ p.2
      · simp [h1, h2, Set.indicator_of_mem (show t ∈ Set.Ioc p.1 p.2 from ⟨not_le.1 h1, h2⟩)]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl h_term, apply_eq, Set.indicator_of_notMem (by simpa using ht),
    zero_add, Finsupp.sum, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : t ∈ Set.Ioc p.1 p.2 <;> simp [hp]

/-- The paths of the elementary integral against a process whose path has a left limit at `t` have
a left limit at `t`. -/
lemma exists_tendsto_nhdsLT_integral (V : SimpleProcess E 𝓕) {ω : Ω} {t : ι}
    (hX : ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) :
    ∃ l, Tendsto (fun s ↦ (V ●[B] X) s ω) (𝓝[<] t) (𝓝 l) := by
  simp_rw [SimpleProcess.integral_apply_eq_sum]
  have h_lim (a : ι) := exists_tendsto_nhdsLT_comp_min (f := (X · ω)) a hX
  choose l hl using h_lim
  exact ⟨_, tendsto_finsetSum _ fun p _ ↦
    ((B (V.value p ω)).continuous.tendsto _).comp ((hl p.2).sub (hl p.1))⟩

end SimpleProcess

end ProbabilityTheory
