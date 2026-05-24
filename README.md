# Pick's Theorem in Lean 4

Formalization of **Pick's Theorem** (Wiedijk #92) for lattice polygons,
in Lean 4 with no Mathlib dependency (only Lean 4 core).

For a lattice polygon with `I` interior lattice points and `B` boundary
lattice points:

    Area = I + B/2 − 1

equivalently, in the kernel-friendly form used here:

    2 · Area + 2 = 2·I + B

No `sorry`. Verified by `lake build Picks`.

## Main results

| Result | Description |
|---|---|
| `picks_theorem` | Pick's formula for any lattice polygon with a `FanPicksWitness` |
| `picks_theorem_int` | Integer form: `2·Area = 2·I + B − 2` |
| `posFan_picks` | Pick's formula for convex CCW polygons (`PosFanPicksWitness`) |
| `posFan_picks_int` | Integer form for the CCW case |
| `fan_square_picks` / `unit_square_picks` | Worked examples: 2-triangle quads |
| `pentagon_picks` | Worked example: 5-vertex convex pentagon |

## Approach

Two layers:

1. **`FanPicksWitness`** — inductive evidence that a polygon can be triangulated
   from a fixed apex into a fan of lattice triangles, each satisfying Pick.
   Provides a kernel-checked compositional proof of Pick's formula.

2. **`PosFanPicksWitness`** — variant requiring only that each fan triangle has
   non-negative signed area (CCW orientation). The `h_area` compatibility
   condition needed by the general witness is then derived for free from
   `natAbs_add_nonneg`. This covers every convex polygon with CCW vertex order.

The key arithmetic identity, `picks_arithmetic`, says that when two
adjacent lattice triangles share a spoke of `k` lattice points, their
Pick formulas merge correctly. The structural induction on
`FanPicksWitness` dispatches each merge step to this identity.

## Status

- Pick for any explicit `FanPicksWitness` (kernel-verified)
- Pick for any `PosFanPicksWitness` (convex CCW polygons)
- Concrete witnesses: unit square (`unit_square_picks`),
  2-triangle quad (`fan_square_picks`), 5-vertex pentagon (`pentagon_picks`)
- Open: automatic triangulation of arbitrary simple polygons
  (requires the two-ears theorem and effectively Jordan for polygons)

## Build

    lake build

Lean 4.29.1, no Mathlib.
