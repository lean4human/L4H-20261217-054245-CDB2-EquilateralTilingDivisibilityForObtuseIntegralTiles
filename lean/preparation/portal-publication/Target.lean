import Mathlib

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

The tiling predicate adapts Erdos634.Triangle.IsCongruentTriangleTileable
from Formal Conjectures (commit 9bc65daced6ad17f08f3fada894af359ce75c38b),
via the frozen nineteen-tile and side-120 targets.
-/

-- Generalized from the frozen minimum-1440 target to arbitrary primitive tiles and outer sides.
private abbrev E634Triangle := Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))

private def E634SideLengths (triangle : E634Triangle) : Multiset ℝ :=
  {dist (triangle.points 0) (triangle.points 1),
   dist (triangle.points 1) (triangle.points 2),
   dist (triangle.points 2) (triangle.points 0)}

private def E634EquilateralTileable (a b c : ℕ) (side : ℝ) : Prop :=
  ∃ (outer : E634Triangle) (tiles : Finset E634Triangle),
    E634SideLengths outer = ({side, side, side} : Multiset ℝ) ∧
    (∀ tile ∈ tiles, E634SideLengths tile = ({(a : ℝ), (b : ℝ), (c : ℝ)} : Multiset ℝ)) ∧
    (∀ first ∈ tiles, ∀ second ∈ tiles,
      first ≠ second → first.interior ∩ second.interior = ∅) ∧
    (⋃ tile ∈ tiles, tile.closedInterior) = outer.closedInterior

/-- The first sentence of Yan X Zhang's Conjecture 1, arXiv:2512.22696v4, page 6.
The cosine relation assigns the 120-degree angle to the side of length c. -/
def wishpool_target_prop : Prop :=
  ∀ (a b c : ℕ) (side : ℝ),
    0 < a → 0 < b → 0 < c →
    Nat.Coprime a b → Nat.Coprime a c → Nat.Coprime b c →
    c ^ 2 = a ^ 2 + a * b + b ^ 2 →
    0 < side → E634EquilateralTileable a b c side →
    ∃ m : ℕ, 0 < m ∧ side = (m : ℝ) * (a : ℝ) * (b : ℝ)
