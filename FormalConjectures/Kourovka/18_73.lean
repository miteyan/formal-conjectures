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
# Conjecture 18.73

by A. Yu. Olshanskii (2014)

The Kourovka Notebook asks:
> Does every finitely generated solvable group of derived length $l \ge 2$ embed into a
> $2$-generated solvable group of length $l + 1$? Or at least, into some $k$-generated
> $(l + 1)$-solvable group, where $k = k(l)$?

V. A. Roman'kov (2021) proved that every countable solvable group of derived length $l$ with
torsion-free abelianization embeds into a $2$-generated solvable group of derived length $l + 1$.

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v50), Problem 18.73.
- V. A. Roman'kov, *Embedding theorems for solvable groups*, Proc. Amer. Math. Soc. 149 (2021),
  no. 10, 4133–4143.
-/

@[expose] public section

namespace Kourovka.«18.73»

/--
Does every finitely generated solvable group of derived length $l \ge 2$ embed into a
$2$-generated solvable group of derived length $l + 1$?

Here a group $G$ has exact derived length $l$ (for $l \ge 1$) if `derivedSeries G l = ⊥` and
`derivedSeries G (l - 1) ≠ ⊥`.
-/
@[category research open, question, AMS 20]
theorem kourovka_18_73a :
    ∀ (G : Type) [Group G] (l : ℕ), l ≥ 2 → Group.FG G →
      derivedSeries G l = ⊥ → derivedSeries G (l - 1) ≠ ⊥ →
      ∃ (H : Type) (_ : Group H),
        (∃ x y : H, Subgroup.closure {x, y} = ⊤) ∧
        derivedSeries H (l + 1) = ⊥ ∧ derivedSeries H l ≠ ⊥ ∧
        ∃ f : G →* H, Function.Injective f := by
  sorry

end Kourovka.«18.73»
