/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Conjecture 19.18

by P. J. Cameron

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v50), Problem 19.18.
- P. J. Cameron, *Orbits of permutation groups on unordered sets, II*,
  J. London Math. Soc. (2) **23** (1981), no. 2, 249–264.
- M. Pouzet, *When is the orbit algebra of a group an integral domain? Proof of a conjecture of
  P. J. Cameron*, RAIRO Theor. Inform. Appl. **42** (2008), no. 1, 83–103.
-/

@[expose] public section

namespace Kourovka.«19.18»

/--
The reduced incidence algebra $A = \bigoplus_{n \ge 0} V_n$ of finite subsets of $\Omega$ over
$\mathbb{Q}$, where $V_n = \mathbb{Q}^{\binom{\Omega}{n}}$. An element of the direct sum
$\bigoplus_{n \ge 0} V_n$ is represented as a function `Finset Ω → ℚ` that vanishes on all subsets
of sufficiently large cardinality.
-/
@[ext]
structure ReducedIncidenceAlgebra (Ω : Type*) where
  /-- The value of the element on a finite subset of $\Omega$. -/
  toFun : Finset Ω → ℚ
  /-- Elements of $\bigoplus_{n \ge 0} V_n$ vanish above some finite degree. -/
  exists_deg_bound : ∃ N : ℕ, ∀ s : Finset Ω, N ≤ s.card → toFun s = 0

namespace ReducedIncidenceAlgebra

instance {Ω : Type*} : CoeFun (ReducedIncidenceAlgebra Ω) (fun _ => Finset Ω → ℚ) :=
  ⟨ReducedIncidenceAlgebra.toFun⟩

instance {Ω : Type*} : Zero (ReducedIncidenceAlgebra Ω) :=
  ⟨⟨fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩⟩

instance {Ω : Type*} : One (ReducedIncidenceAlgebra Ω) :=
  ⟨⟨fun s => if s.card = 0 then 1 else 0, ⟨1, fun _ hs => if_neg (by omega)⟩⟩⟩

instance {Ω : Type*} : Add (ReducedIncidenceAlgebra Ω) where
  add f g :=
    ⟨fun s => f s + g s, by
      rcases f.exists_deg_bound with ⟨Nf, hNf⟩
      rcases g.exists_deg_bound with ⟨Ng, hNg⟩
      exact ⟨max Nf Ng, fun s hs => by
        rw [hNf s (le_trans (le_max_left _ _) hs), hNg s (le_trans (le_max_right _ _) hs),
          add_zero]⟩⟩

instance {Ω : Type*} : Neg (ReducedIncidenceAlgebra Ω) where
  neg f :=
    ⟨fun s => -f s, by
      rcases f.exists_deg_bound with ⟨Nf, hNf⟩
      exact ⟨Nf, fun s hs => by rw [hNf s hs, neg_zero]⟩⟩

instance {Ω : Type*} : Sub (ReducedIncidenceAlgebra Ω) where
  sub f g :=
    ⟨fun s => f s - g s, by
      rcases f.exists_deg_bound with ⟨Nf, hNf⟩
      rcases g.exists_deg_bound with ⟨Ng, hNg⟩
      exact ⟨max Nf Ng, fun s hs => by
        rw [hNf s (le_trans (le_max_left _ _) hs), hNg s (le_trans (le_max_right _ _) hs),
          sub_zero]⟩⟩

noncomputable instance {Ω : Type*} : Mul (ReducedIncidenceAlgebra Ω) where
  mul f g := by
    classical
    refine ⟨fun s => ∑ t ∈ s.powerset, f t * g (s \ t), ?_⟩
    rcases f.exists_deg_bound with ⟨Nf, hNf⟩
    rcases g.exists_deg_bound with ⟨Ng, hNg⟩
    refine ⟨Nf + Ng, fun s hs => Finset.sum_eq_zero fun t ht => ?_⟩
    have hcard := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp ht)
    by_cases h1 : Nf ≤ t.card
    · rw [hNf t h1, zero_mul]
    · rw [hNg (s \ t) (by omega), mul_zero]

/--
The graded commutative ring structure on the reduced incidence algebra $A = \bigoplus_{n \ge 0} V_n$,
with convolution multiplication $(fg)(X) = \sum_{Y \subseteq X} f(Y) g(X \setminus Y)$. For
homogeneous $f \in V_m$ and $g \in V_n$ and $|X| = m + n$, this restricts to the sum over
$m$-element subsets $Y \subseteq X$.
-/
noncomputable instance {Ω : Type*} : CommRing (ReducedIncidenceAlgebra Ω) := by
  classical
  refine
    { nsmul := nsmulRec
      zsmul := zsmulRec
      npow := npowRec
      add_assoc := fun f g h => by ext s; exact add_assoc _ _ _
      zero_add := fun f => by ext s; exact zero_add _
      add_zero := fun f => by ext s; exact add_zero _
      add_comm := fun f g => by ext s; exact add_comm _ _
      neg_add_cancel := fun f => by ext s; exact neg_add_cancel _
      sub_eq_add_neg := fun f g => by ext s; exact sub_eq_add_neg _ _
      zero_mul := fun f => by
        ext s
        exact Finset.sum_eq_zero fun _ _ => zero_mul _
      mul_zero := fun f => by
        ext s
        exact Finset.sum_eq_zero fun _ _ => mul_zero _
      left_distrib := fun f g h => by
        ext s
        change ∑ t ∈ s.powerset, f t * (g (s \ t) + h (s \ t)) = _
        simp_rw [mul_add, Finset.sum_add_distrib]
        rfl
      right_distrib := fun f g h => by
        ext s
        change ∑ t ∈ s.powerset, (f t + g t) * h (s \ t) = _
        simp_rw [add_mul, Finset.sum_add_distrib]
        rfl
      one_mul := fun f => by
        ext s
        change (∑ t ∈ s.powerset, (if t.card = 0 then (1 : ℚ) else 0) * f (s \ t)) = f s
        rw [Finset.sum_eq_single ∅]
        · simp
        · intro t _ ht
          have hne : t.card ≠ 0 := Finset.card_eq_zero.not.mpr ht
          simp [hne]
        · intro h; exact absurd (Finset.empty_mem_powerset s) h
      mul_one := fun f => by
        ext s
        change (∑ t ∈ s.powerset, f t * (if (s \ t).card = 0 then (1 : ℚ) else 0)) = f s
        rw [Finset.sum_eq_single s]
        · simp
        · intro t ht hts
          have hne : (s \ t).card ≠ 0 := Finset.card_eq_zero.not.mpr fun he =>
            hts (Finset.Subset.antisymm (Finset.mem_powerset.mp ht)
              (Finset.sdiff_eq_empty_iff_subset.mp he))
          simp [hne]
        · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl s)) h
      mul_comm := fun f g => by
        ext s
        change ∑ t ∈ s.powerset, f t * g (s \ t) = ∑ t ∈ s.powerset, g t * f (s \ t)
        refine Finset.sum_bij (fun t _ => s \ t) ?_ ?_ ?_ ?_
        · intro t _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
        · intro t₁ ht₁ t₂ ht₂ h
          rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp ht₁),
            ← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp ht₂), h]
        · intro u hu
          exact ⟨s \ u, Finset.mem_powerset.mpr Finset.sdiff_subset,
            Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hu)⟩
        · intro t ht
          rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp ht), mul_comm]
      mul_assoc := fun f g h => by
        ext s
        change ∑ u ∈ s.powerset, (∑ t ∈ u.powerset, f t * g (u \ t)) * h (s \ u) =
          ∑ t ∈ s.powerset, f t * ∑ v ∈ (s \ t).powerset, g v * h ((s \ t) \ v)
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        have hLHS :
            ∑ u ∈ s.powerset, ∑ t ∈ u.powerset, f t * g (u \ t) * h (s \ u) =
            ∑ u ∈ s.powerset, ∑ t ∈ s.powerset,
              if t ⊆ u then f t * g (u \ t) * h (s \ u) else 0 := by
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext t
          simp only [Finset.mem_powerset, Finset.mem_filter]
          exact ⟨fun htu => ⟨Finset.Subset.trans htu (Finset.mem_powerset.mp hu), htu⟩,
            fun h => h.2⟩
        rw [hLHS, Finset.sum_comm]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun u _ => u \ t) ?_ ?_ ?_ ?_
        · intro u hu
          rw [Finset.mem_filter, Finset.mem_powerset] at hu
          exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hu.1 (Finset.Subset.refl t))
        · intro u₁ hu₁ u₂ hu₂ heq
          rw [Finset.mem_filter] at hu₁ hu₂
          rw [← Finset.union_sdiff_of_subset hu₁.2, ← Finset.union_sdiff_of_subset hu₂.2, heq]
        · intro v hv
          have hvs : v ⊆ s \ t := Finset.mem_powerset.mp hv
          refine ⟨t ∪ v, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨Finset.union_subset (Finset.mem_powerset.mp ht)
              (Finset.Subset.trans hvs Finset.sdiff_subset), Finset.subset_union_left⟩
          · ext x
            simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨htx | hvx, hnt⟩
              · exact absurd htx hnt
              · exact hvx
            · intro hvx
              exact ⟨Or.inr hvx, (Finset.mem_sdiff.mp (hvs hvx)).2⟩
        · intro u hu
          rw [Finset.mem_filter] at hu
          have hsdiff : (s \ t) \ (u \ t) = s \ u := by
            ext x
            simp only [Finset.mem_sdiff, not_and, not_not]
            exact ⟨fun ⟨⟨hxs, hxt⟩, hxu⟩ => ⟨hxs, fun h => hxt (hxu h)⟩,
              fun ⟨hxs, hxu⟩ => ⟨⟨hxs, fun hxt => hxu (hu.2 hxt)⟩, fun h => absurd h hxu⟩⟩
          rw [hsdiff, mul_assoc] }

end ReducedIncidenceAlgebra

/--
The orbit algebra $A^G$ of $G$-invariant elements in the reduced incidence algebra of $\Omega$,
for a permutation group $G \le \operatorname{Sym}(\Omega)$.
-/
noncomputable def orbitAlgebra {Ω : Type*} (G : Subgroup (Equiv.Perm Ω)) :
    Subring (ReducedIncidenceAlgebra Ω) where
  carrier := {f | ∀ g ∈ G, ∀ s : Finset Ω, f (s.map g.toEmbedding) = f s}
  zero_mem' _ _ _ := rfl
  one_mem' g _ s := by
    change (if (s.map g.toEmbedding).card = 0 then (1 : ℚ) else 0) = if s.card = 0 then 1 else 0
    rw [Finset.card_map]
  add_mem' {f₁ f₂} hf₁ hf₂ g hg s := by
    change f₁ (s.map g.toEmbedding) + f₂ (s.map g.toEmbedding) = f₁ s + f₂ s
    rw [hf₁ g hg s, hf₂ g hg s]
  neg_mem' {f} hf g hg s := by
    change -f (s.map g.toEmbedding) = -f s
    rw [hf g hg s]
  mul_mem' {f₁ f₂} hf₁ hf₂ g hg s := by
    classical
    change ∑ t ∈ (s.map g.toEmbedding).powerset, f₁ t * f₂ (s.map g.toEmbedding \ t) =
      ∑ t ∈ s.powerset, f₁ t * f₂ (s \ t)
    symm
    refine Finset.sum_bij (fun t _ => t.map g.toEmbedding) ?_ ?_ ?_ ?_
    · intro t ht
      exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp ht))
    · intro t₁ _ t₂ _ heq
      ext x
      have hx : g x ∈ t₁.map g.toEmbedding ↔ g x ∈ t₂.map g.toEmbedding := by rw [heq]
      simpa using hx
    · intro u hu
      refine ⟨u.map g⁻¹.toEmbedding, ?_, ?_⟩
      · rw [Finset.mem_powerset] at hu ⊢
        intro x hx
        rw [Finset.mem_map] at hx
        rcases hx with ⟨y, hy, rfl⟩
        have hy' := hu hy
        rw [Finset.mem_map] at hy'
        rcases hy' with ⟨z, hz, hzy⟩
        have hEq : g⁻¹ y = z := by
          rw [← hzy]
          exact g.symm_apply_apply z
        simpa [hEq] using hz
      · ext x
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
        · intro hx; exact ⟨g⁻¹ x, ⟨x, hx, rfl⟩, by simp⟩
    · intro t _
      have hsdiff : s.map g.toEmbedding \ t.map g.toEmbedding = (s \ t).map g.toEmbedding := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨⟨y, hy, rfl⟩, hnt⟩
          exact ⟨y, ⟨hy, fun hyt => hnt ⟨y, hyt, rfl⟩⟩, rfl⟩
        · rintro ⟨y, ⟨hy, hnt⟩, rfl⟩
          exact ⟨⟨y, hy, rfl⟩, fun ⟨z, hz, hzy⟩ => hnt (g.injective hzy ▸ hz)⟩
      rw [hsdiff, hf₁ g hg t, hf₂ g hg (s \ t)]

/--
The homogeneous constant function $\mathbf{1}_n \in A^G$ equal to $1$ on all $n$-element subsets
of $\Omega$ and $0$ on all other finite subsets.
-/
noncomputable def constFn {Ω : Type*} (G : Subgroup (Equiv.Perm Ω)) (n : ℕ) : orbitAlgebra G :=
  ⟨⟨fun s => if s.card = n then 1 else 0, ⟨n + 1, fun s hs => if_neg (by omega)⟩⟩,
    fun _ _ s => by simp⟩

/--
The ideal of $A^G$ generated by all positive-degree constant functions
$\{c \cdot \mathbf{1}_n : n \ge 1,\ c \in \mathbb{Q}\}$. (Degree-$0$ constant functions are the
scalars $\mathbb{Q} \cdot \mathbf{1}_0$, which generate the unit ideal; every positive-degree
constant $c \cdot \mathbf{1}_n$ is a multiple of $\mathbf{1}_n$ by the degree-$0$ scalar
$c \cdot \mathbf{1}_0 \in A^G$.)
-/
noncomputable def constIdeal {Ω : Type*} (G : Subgroup (Equiv.Perm Ω)) : Ideal (orbitAlgebra G) :=
  Ideal.span {f : orbitAlgebra G | ∃ n ≥ 1, f = constFn G n}

/--
Given an infinite set $\Omega$, let $A = \bigoplus_{n \ge 0} V_n$ be the reduced incidence algebra
of finite subsets of $\Omega$ over $\mathbb{Q}$, where $V_n = \mathbb{Q}^{\binom{\Omega}{n}}$ and
$(fg)(X) = \sum_{Y \in \binom{X}{m}} f(Y) g(X \setminus Y)$ for $f \in V_m$, $g \in V_n$, and
$|X| = m + n$. For a permutation group $G \le \operatorname{Sym}(\Omega)$, let $A^G$ be the
subalgebra of $G$-invariant elements.

Suppose that $G$ has no finite orbits on $\Omega$. Is it true that the quotient of $A^G$ by the
ideal generated by positive-degree constant functions is an integral domain?
-/
@[category research open, question, AMS 20]
theorem kourovka_19_18 :
    ∀ (Ω : Type*) [Infinite Ω] (G : Subgroup (Equiv.Perm Ω)),
      (∀ x : Ω, (MulAction.orbit G x).Infinite) →
      IsDomain (orbitAlgebra G ⧸ constIdeal G) := by
  sorry

end Kourovka.«19.18»
