/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import JSP000954.Sieve

@[expose] public section

/-!
# JSP-000954 / Erdős Problem #1149

Main entrypoint proving:
1. `JSP000954.erdos_1149_tendsto` — pure-Mathlib `Filter.Tendsto` density statement.
2. `Erdos1149.erdos_1149` — exact theorem signature from
   `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/1149.lean`),
   reproducing `Set.partialDensity` and `Set.HasDensity` from
   `FormalConjecturesForMathlib/Data/Set/Density.lean`.
-/

open Filter Set
open scoped Topology

namespace Set

/-- Partial density definition matching `FormalConjecturesForMathlib/Data/Set/Density.lean`. -/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/-- Natural density definition matching `FormalConjecturesForMathlib/Data/Set/Density.lean`. -/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

namespace Erdos1149

/--
Let $\alpha > 0$ be a real number, not an integer. The density of integers $n \ge 1$ for which
$(n, \lfloor n^\alpha \rfloor) = 1$ is $6 / \pi^2$.

Exact theorem signature matching `FormalConjectures/ErdosProblems/1149.lean`.
-/
theorem erdos_1149 (α : ℝ) (hα : 0 < α) (hα' : α ∉ Set.range ((↑) : ℤ → ℝ)) :
    {n : ℕ | 1 ≤ n ∧ n.Coprime ⌊(n : ℝ) ^ α⌋₊}.HasDensity (6 / Real.pi ^ 2) := by
  unfold Set.HasDensity Set.partialDensity
  refine (JSP000954.erdos_1149_tendsto hα hα').congr fun b => ?_
  have hden : (Set.univ ∩ Set.Iio b).ncard = b := by
    rw [Set.univ_inter]
    have hset : Set.Iio b = ((Finset.range b : Finset ℕ) : Set ℕ) := by
      ext n; simp
    rw [hset, Set.ncard_coe_finset, Finset.card_range]
  have hnum : (({n : ℕ | 1 ≤ n ∧ n.Coprime ⌊(n : ℝ) ^ α⌋₊} ∩ Set.univ) ∩ Set.Iio b).ncard =
      ((Finset.Ico 1 b).filter (fun n => n.Coprime ⌊(n : ℝ) ^ α⌋₊)).card := by
    rw [Set.inter_univ]
    have hset : {n : ℕ | 1 ≤ n ∧ n.Coprime ⌊(n : ℝ) ^ α⌋₊} ∩ Set.Iio b =
        (((Finset.Ico 1 b).filter (fun n => n.Coprime ⌊(n : ℝ) ^ α⌋₊) : Finset ℕ) : Set ℕ) := by
      ext n
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_Ico]
      tauto
    rw [hset, Set.ncard_coe_finset]
  rw [hnum, hden]

end Erdos1149
