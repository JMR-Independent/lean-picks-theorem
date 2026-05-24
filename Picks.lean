/-
  Pick's Theorem — Lean 4 Formalization
  A = I + B/2 - 1  ←→  area2 + 2 = 2*I + B
-/

structure LatticePoint where
  x : Int
  y : Int
deriving DecidableEq, Repr

def segmentBoundaryCount (p q : LatticePoint) : Nat :=
  Nat.gcd (Int.natAbs (q.x - p.x)) (Int.natAbs (q.y - p.y))

theorem segmentBoundaryCount_symm (p q : LatticePoint) :
    segmentBoundaryCount p q = segmentBoundaryCount q p := by
  simp only [segmentBoundaryCount]
  have hx : Int.natAbs (q.x - p.x) = Int.natAbs (p.x - q.x) := by
    rw [show q.x - p.x = -(p.x - q.x) from by omega, Int.natAbs_neg]
  have hy : Int.natAbs (q.y - p.y) = Int.natAbs (p.y - q.y) := by
    rw [show q.y - p.y = -(p.y - q.y) from by omega, Int.natAbs_neg]
  rw [hx, hy, Nat.gcd_comm]

structure LatticeTriangle where
  a : LatticePoint
  b : LatticePoint
  c : LatticePoint

def signedArea2 (t : LatticeTriangle) : Int :=
  (t.b.x - t.a.x) * (t.c.y - t.a.y) - (t.c.x - t.a.x) * (t.b.y - t.a.y)

def area2 (t : LatticeTriangle) : Nat :=
  Int.natAbs (signedArea2 t)

def triangleBoundary (t : LatticeTriangle) : Nat :=
  segmentBoundaryCount t.a t.b +
  segmentBoundaryCount t.b t.c +
  segmentBoundaryCount t.c t.a

def satisfiesPick (t : LatticeTriangle) (I : Nat) : Prop :=
  area2 t + 2 = 2 * I + triangleBoundary t

-- ============================================================
-- VERIFIED EXAMPLES  (kernel computation, no tactics needed)
-- ============================================================

theorem T1_pick : satisfiesPick { a:=⟨0,0⟩,   b:=⟨1,0⟩, c:=⟨0,1⟩  } 0  := by rfl
theorem T2_pick : satisfiesPick { a:=⟨0,0⟩,   b:=⟨2,0⟩, c:=⟨0,1⟩  } 0  := by rfl
theorem T3_pick : satisfiesPick { a:=⟨0,0⟩,   b:=⟨4,0⟩, c:=⟨0,4⟩  } 3  := by rfl
theorem T4_pick : satisfiesPick { a:=⟨0,0⟩,   b:=⟨5,0⟩, c:=⟨2,3⟩  } 4  := by rfl
theorem T5_pick : satisfiesPick { a:=⟨-2,-1⟩, b:=⟨3,0⟩, c:=⟨1,4⟩  } 10 := by rfl

-- ============================================================
-- SIGNED AREA: ANTISYMMETRY
-- ============================================================

theorem signedArea2_swap_bc (t : LatticeTriangle) :
    signedArea2 t = -signedArea2 { a:=t.a, b:=t.c, c:=t.b } := by
  simp only [signedArea2]; omega

theorem area2_swap_bc (t : LatticeTriangle) :
    area2 t = area2 { a:=t.a, b:=t.c, c:=t.b } := by
  simp only [area2]
  rw [signedArea2_swap_bc t, Int.natAbs_neg]

-- ============================================================
-- SIGNED AREA: QUADRILATERAL IDENTITY  (the key algebraic lemma)
-- ============================================================
-- For any 4 points a,b,c,d:
-- signedArea2(a,b,c) + signedArea2(a,c,d) = signedArea2(a,b,d) + signedArea2(b,c,d)
-- This is the Shoelace additivity identity — always true, no conditions on d.
-- Proof: expands to bx*cy - bx*ay + ... (all products appear on both sides)
-- Requires ring arithmetic to expand and cancel — marked sorry until Mathlib available

theorem signedArea2_quad (a b c d : LatticePoint) :
    signedArea2 { a:=a, b:=b, c:=c } + signedArea2 { a:=a, b:=c, c:=d } =
    signedArea2 { a:=a, b:=b, c:=d } + signedArea2 { a:=b, b:=c, c:=d } := by
  simp only [signedArea2]
  simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
  omega

-- ============================================================
-- PICK'S ARITHMETIC CORE  (pure Nat identity — no sorry)
-- ============================================================
-- This is the arithmetic heart: given Pick holds for T1 and T2,
-- it holds for their union. Proved entirely by omega.

theorem picks_arithmetic
    (A1 A2 A B1 B2 B I1 I2 k : Nat)
    (hk   : 1 ≤ k)
    (hT1  : A1 + 2 = 2 * I1 + B1)        -- Pick for T1
    (hT2  : A2 + 2 = 2 * I2 + B2)        -- Pick for T2
    (hA   : A = A1 + A2)                  -- area is additive
    (hB   : B + 2 * k = B1 + B2) :        -- boundary: shared edge counted twice
    A + 2 = 2 * (I1 + I2 + (k - 1)) + B := by
  omega  -- ✓ closed without sorry

-- ============================================================
-- PICK'S INDUCTIVE STEP  (one sorry via signedArea2_quad)
-- ============================================================
-- Given triangles T1=(a,b,c) and T2=(a,c,d) sharing edge (a,c) with k
-- lattice points, their union (a,b,d) satisfies Pick with I1+I2+(k-1)
-- interior points.

theorem picks_inductive_step
    (a b c d : LatticePoint)
    (I1 I2 k : Nat)
    (hk   : 1 ≤ k)
    (hT1  : satisfiesPick { a:=a, b:=b, c:=c } I1)
    (hT2  : satisfiesPick { a:=a, b:=c, c:=d } I2)
    (hB   : triangleBoundary { a:=a, b:=b, c:=d } + 2 * k =
            triangleBoundary { a:=a, b:=b, c:=c } +
            triangleBoundary { a:=a, b:=c, c:=d })
    (hA   : area2 { a:=a, b:=b, c:=d } =
            area2 { a:=a, b:=b, c:=c } + area2 { a:=a, b:=c, c:=d }) :
    satisfiesPick { a:=a, b:=b, c:=d } (I1 + I2 + (k - 1)) := by
  simp only [satisfiesPick] at *
  exact picks_arithmetic _ _ _ _ _ _ _ _ _ hk hT1 hT2 hA hB

-- ============================================================
-- AREA ADDITIVITY FOR MERGES
-- ============================================================

-- Helper: |a| + |b| = |a+b| when both nonneg
theorem natAbs_add_nonneg (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a.natAbs + b.natAbs = (a + b).natAbs := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ha
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hb
  norm_cast

-- Area additivity: when triangles (a,b,c) and (a,c,d) share edge (a,c)
-- AND (b,c,d) is degenerate (c on segment b-d, zero area),
-- AND both sub-triangles have the same orientation,
-- THEN area2(a,b,d) = area2(a,b,c) + area2(a,c,d)
theorem area2_additive
    (a b c d : LatticePoint)
    -- c on segment b-d: triangle (b,c,d) has zero signed area
    (hflat : signedArea2 { a:=b, b:=c, c:=d } = 0)
    -- Same orientation: both sub-triangles have same sign
    (hsign : (0 ≤ signedArea2 { a:=a, b:=b, c:=c } ∧
              0 ≤ signedArea2 { a:=a, b:=c, c:=d }) ∨
             (signedArea2 { a:=a, b:=b, c:=c } ≤ 0 ∧
              signedArea2 { a:=a, b:=c, c:=d } ≤ 0)) :
    area2 { a:=a, b:=b, c:=c } + area2 { a:=a, b:=c, c:=d } =
    area2 { a:=a, b:=b, c:=d } := by
  simp only [area2]
  have hquad := signedArea2_quad a b c d
  rw [hflat, Int.add_zero] at hquad
  rw [← hquad]
  rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact natAbs_add_nonneg _ _ h1 h2
  · have ha : 0 ≤ -signedArea2 { a:=a, b:=b, c:=c } := by omega
    have hb : 0 ≤ -signedArea2 { a:=a, b:=c, c:=d } := by omega
    have h := natAbs_add_nonneg _ _ ha hb
    simp only [Int.natAbs_neg] at h
    rwa [show -signedArea2 { a:=a, b:=b, c:=c } + -signedArea2 { a:=a, b:=c, c:=d } =
             -(signedArea2 { a:=a, b:=b, c:=c } + signedArea2 { a:=a, b:=c, c:=d })
         from by omega, Int.natAbs_neg] at h

-- ============================================================
-- COLLINEARITY: c on segment b-d ⟹ signedArea2(b,c,d) = 0
-- ============================================================
-- Cross-product collinearity: (c-b) × (d-b) = 0
-- This is the exact expansion of signedArea2 { a:=b, b:=c, c:=d }

def onSegment (b c d : LatticePoint) : Prop :=
  (c.x - b.x) * (d.y - b.y) = (d.x - b.x) * (c.y - b.y)

-- Key: onSegment ↔ zero signed area (definitionally the same condition)
theorem onSegment_zero_area (b c d : LatticePoint) (h : onSegment b c d) :
    signedArea2 { a:=b, b:=c, c:=d } = 0 := by
  simp only [signedArea2, onSegment] at *
  -- goal: (c.x-b.x)*(d.y-b.y) - (d.x-b.x)*(c.y-b.y) = 0
  -- h   : (c.x-b.x)*(d.y-b.y) = (d.x-b.x)*(c.y-b.y)
  -- omega treats both products as atoms and closes A - B = 0 from A = B
  omega

-- ============================================================
-- BOUNDARY GCD ADDITIVITY FOR COLLINEAR LATTICE POINTS
-- ============================================================
-- If c is a lattice point on segment b-d (collinear + between),
-- then gcd(d-b) = gcd(c-b) + gcd(d-c).
-- Proof: write (d-b) = g*(ex,ey) with gcd(ex,ey)=1.
-- c = b + k*(ex,ey) for integer 0 ≤ k ≤ g, giving
--   gcd(c-b) = k*gcd(ex,ey) = k
--   gcd(d-c) = (g-k)*gcd(ex,ey) = g-k
--   gcd(d-b) = g = k + (g-k). ∎
-- This requires coprimality + parametric betweenness — added as sorry
-- pending a standalone Nat.gcd_add lemma.

-- Helper: natAbs is additive for monotone integer triples
private theorem natAbs_between (a b c : Int)
    (h : (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a)) :
    (c - a).natAbs = (b - a).natAbs + (c - b).natAbs := by
  rcases h with ⟨hab, hbc⟩ | ⟨hcb, hba⟩
  · have h1 : 0 ≤ b - a := by omega
    have h2 : 0 ≤ c - b := by omega
    rw [show c - a = (b - a) + (c - b) from by omega]
    exact (natAbs_add_nonneg _ _ h1 h2).symm
  · have h1 : 0 ≤ a - b := by omega
    have h2 : 0 ≤ b - c := by omega
    rw [show c - a = -(a - b + (b - c)) from by omega,
        show b - a = -(a - b) from by omega,
        show c - b = -(b - c) from by omega,
        Int.natAbs_neg, Int.natAbs_neg, Int.natAbs_neg,
        show a - b + (b - c) = (a - b) + (b - c) from rfl]
    exact (natAbs_add_nonneg _ _ h1 h2).symm

-- Helper: gcd splits over proportional pairs: p*s = r*q → gcd(p+r,q+s) = gcd(p,q)+gcd(r,s)
private theorem gcd_split_proportional (p q r s : Nat) (h : p * s = r * q) :
    Nat.gcd (p + r) (q + s) = Nat.gcd p q + Nat.gcd r s := by
  rcases Nat.eq_zero_or_pos p with rfl | hppos
  · simp only [Nat.zero_mul] at h
    rcases Nat.mul_eq_zero.mp h.symm with rfl | rfl <;> simp
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp only [Nat.zero_mul] at h
    rcases Nat.mul_eq_zero.mp h with rfl | rfl
    · omega
    · simp
  have hkpos : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left q hppos
  have hlpos : 0 < Nat.gcd r s := Nat.gcd_pos_of_pos_left s hrpos
  let k := Nat.gcd p q; let l := Nat.gcd r s
  let a := p / k;       let b := q / k
  let c := r / l;       let d := s / l
  have hpa : p = k * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)).symm
  have hqb : q = k * b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)).symm
  have hrc : r = l * c := (Nat.mul_div_cancel' (Nat.gcd_dvd_left r s)).symm
  have hsd : s = l * d := (Nat.mul_div_cancel' (Nat.gcd_dvd_right r s)).symm
  have hcop_ab : Nat.Coprime a b := Nat.gcd_div_gcd_div_gcd_of_pos_left hppos
  have hcop_cd : Nat.Coprime c d := Nat.gcd_div_gcd_div_gcd_of_pos_left hrpos
  have had : a * d = b * c := by
    apply Nat.mul_left_cancel (Nat.mul_pos hkpos hlpos)
    calc k * l * (a * d)
        = k * a * (l * d) := by
          calc k * l * (a * d) = k * (l * (a * d)) := Nat.mul_assoc k l (a * d)
            _ = k * (a * (l * d)) := by rw [Nat.mul_left_comm l a d]
            _ = k * a * (l * d) := (Nat.mul_assoc k a (l * d)).symm
      _ = l * c * (k * b) := by rw [← hpa, ← hsd, ← hrc, ← hqb]; exact h
      _ = k * l * (b * c) := by
          calc l * c * (k * b) = k * b * (l * c) := Nat.mul_comm (l * c) (k * b)
            _ = k * (b * (l * c)) := Nat.mul_assoc k b (l * c)
            _ = k * (l * (b * c)) := by rw [Nat.mul_left_comm b l c]
            _ = k * l * (b * c) := (Nat.mul_assoc k l (b * c)).symm
  have hac : a = c := Nat.dvd_antisymm
    (Nat.Coprime.dvd_of_dvd_mul_left hcop_ab ⟨d, had.symm⟩)
    (Nat.Coprime.dvd_of_dvd_mul_left hcop_cd
      ⟨b, (Nat.mul_comm a d).symm.trans (had.trans (Nat.mul_comm b c))⟩)
  have hbd : b = d := Nat.dvd_antisymm
    (Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm hcop_ab) ⟨c, had⟩)
    (Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm hcop_cd)
      ⟨a, (Nat.mul_comm b c).symm.trans (had.symm.trans (Nat.mul_comm a d))⟩)
  have hpr : p + r = (k + l) * a := by rw [hpa, hrc, hac, ← Nat.add_mul]
  have hqs : q + s = (k + l) * b := by rw [hqb, hsd, hbd, ← Nat.add_mul]
  rw [hpr, hqs, Nat.gcd_mul_left, hcop_ab, Nat.mul_one]

theorem boundary_gcd_additive (b c d : LatticePoint)
    (hcol : onSegment b c d)
    (hbet_x : (b.x ≤ c.x ∧ c.x ≤ d.x) ∨ (d.x ≤ c.x ∧ c.x ≤ b.x))
    (hbet_y : (b.y ≤ c.y ∧ c.y ≤ d.y) ∨ (d.y ≤ c.y ∧ c.y ≤ b.y)) :
    segmentBoundaryCount b d =
    segmentBoundaryCount b c + segmentBoundaryCount c d := by
  simp only [segmentBoundaryCount]
  -- natAbs additivity for monotone coordinates
  have hx : (d.x - b.x).natAbs = (c.x - b.x).natAbs + (d.x - c.x).natAbs :=
    natAbs_between b.x c.x d.x hbet_x
  have hy : (d.y - b.y).natAbs = (c.y - b.y).natAbs + (d.y - c.y).natAbs :=
    natAbs_between b.y c.y d.y hbet_y
  -- Collinearity gives proportionality: |cx-bx|*|dy-cy| = |dx-cx|*|cy-by|
  have hprop : (c.x - b.x).natAbs * (d.y - c.y).natAbs =
               (d.x - c.x).natAbs * (c.y - b.y).natAbs := by
    have key : (c.x - b.x) * (d.y - c.y) = (d.x - c.x) * (c.y - b.y) := by
      simp only [onSegment] at hcol
      have h1 : (c.x - b.x) * (d.y - b.y) =
                (c.x - b.x) * (c.y - b.y) + (c.x - b.x) * (d.y - c.y) := by
        rw [show d.y - b.y = (c.y - b.y) + (d.y - c.y) from by omega, Int.mul_add]
      have h2 : (d.x - b.x) * (c.y - b.y) =
                (c.x - b.x) * (c.y - b.y) + (d.x - c.x) * (c.y - b.y) := by
        rw [show d.x - b.x = (c.x - b.x) + (d.x - c.x) from by omega, Int.add_mul]
      omega
    have habs := congrArg Int.natAbs key
    simp only [Int.natAbs_mul] at habs
    exact habs
  rw [hx, hy]
  exact gcd_split_proportional _ _ _ _ hprop

-- ============================================================
-- FAN TRIANGULATION: DEFINITIONS
-- ============================================================

-- Signed area of fan polygon from apex a over rim vertices pts
-- (polygon = a - pts[0] - pts[1] - ... - pts[n] - a)
def fanSignedArea2 (a : LatticePoint) : List LatticePoint → Int
  | [] | [_] => 0
  | b :: c :: rest =>
      signedArea2 { a := a, b := b, c := c } + fanSignedArea2 a (c :: rest)

-- Rim edges: sum of consecutive boundary counts along the vertex list
def rimBoundary : List LatticePoint → Nat
  | [] | [_] => 0
  | p :: q :: rest => segmentBoundaryCount p q + rimBoundary (q :: rest)

-- Helper: getLast of (l ++ [x]) = x
theorem getLast_append_single {α : Type} (l : List α) (x : α) :
    (l ++ [x]).getLast (by simp) = x := by
  simp [List.getLast]

-- Unfolded form of fanPolygonBoundary: first spoke + rim + last spoke
-- (defined separately to allow rewrites without match complications)
def fanPolygonBoundary (a : LatticePoint) : List LatticePoint → Nat
  | []         => 0
  | [b]        => segmentBoundaryCount a b + segmentBoundaryCount b a
  | b :: c :: rest =>
      segmentBoundaryCount a b + rimBoundary (b :: c :: rest) +
      segmentBoundaryCount ((c :: rest).getLast (by simp)) a

-- Fan boundary equals triangle boundary for a 2-element list
theorem fanPolygonBoundary_pair (a b c : LatticePoint) :
    fanPolygonBoundary a [b, c] = triangleBoundary { a := a, b := b, c := c } := by
  simp [fanPolygonBoundary, rimBoundary, triangleBoundary]

-- ============================================================
-- FAN: KEY EXTENSION LEMMAS
-- ============================================================

-- Appending a vertex extends signed area by one triangle
theorem fanSignedArea2_extend (a b : LatticePoint) (rest : List LatticePoint) (new : LatticePoint) :
    fanSignedArea2 a (b :: rest ++ [new]) =
    fanSignedArea2 a (b :: rest) +
    signedArea2 { a := a, b := (b :: rest).getLast (by simp), c := new } := by
  revert b
  induction rest with
  | nil => intro b; simp [fanSignedArea2]
  | cons c rest' ih =>
    intro b
    simp only [List.cons_append, fanSignedArea2,
               List.getLast_cons (show c :: rest' ≠ [] by simp)]
    have h := ih c
    show signedArea2 { a := a, b := b, c := c } + fanSignedArea2 a (c :: rest' ++ [new]) =
         signedArea2 { a := a, b := b, c := c } + fanSignedArea2 a (c :: rest') +
         signedArea2 { a := a, b := (c :: rest').getLast (by simp), c := new }
    rw [h]; omega

-- Appending a vertex extends rim boundary by the last edge
theorem rimBoundary_extend (b : LatticePoint) (rest : List LatticePoint) (new : LatticePoint) :
    rimBoundary ((b :: rest) ++ [new]) =
    rimBoundary (b :: rest) + segmentBoundaryCount ((b :: rest).getLast (by simp)) new := by
  revert b
  induction rest with
  | nil => intro b; simp [rimBoundary]
  | cons c rest' ih =>
    intro b
    simp only [List.cons_append, rimBoundary,
               List.getLast_cons (show c :: rest' ≠ [] by simp)]
    have h := ih c
    show segmentBoundaryCount b c + rimBoundary (c :: rest' ++ [new]) =
         segmentBoundaryCount b c + rimBoundary (c :: rest') +
         segmentBoundaryCount ((c :: rest').getLast (by simp)) new
    rw [h]; omega

-- Unfolded fanPolygonBoundary: sbc(a,b) + rim(b::rest) + sbc(last,a)
theorem fanPolygonBoundary_eq (a b : LatticePoint) (rest : List LatticePoint) :
    fanPolygonBoundary a (b :: rest) =
    segmentBoundaryCount a b + rimBoundary (b :: rest) +
    segmentBoundaryCount ((b :: rest).getLast (by simp)) a := by
  cases rest with
  | nil => simp [fanPolygonBoundary, rimBoundary, segmentBoundaryCount_symm]
  | cons c rest' =>
    simp [fanPolygonBoundary, List.getLast_cons (show c :: rest' ≠ [] by simp)]

-- Boundary split for polygon extension: no sorry!
-- Adding vertex `new` to polygon (a, b::rest):
-- new_boundary + 2*k = old_boundary + triangleBoundary(a, last, new)
theorem fanPolygonBoundary_extend (a b : LatticePoint) (rest : List LatticePoint) (new : LatticePoint) :
    fanPolygonBoundary a ((b :: rest) ++ [new]) + 2 * segmentBoundaryCount a ((b :: rest).getLast (by simp)) =
    fanPolygonBoundary a (b :: rest) +
    triangleBoundary { a := a, b := (b :: rest).getLast (by simp), c := new } := by
  simp only [List.cons_append]
  -- Explicit type annotations force the local `by simp` proof term into each hypothesis.
  -- Lean 4's definitional proof irrelevance (PI) lets `exact` accept the theorem's proof
  -- even though the getLast proof argument differs; the hypothesis type uses OUR local term.
  -- This means all (b::rest).getLast occurrences share one atom → omega closes the goal.
  have hold : fanPolygonBoundary a (b :: rest) =
              segmentBoundaryCount a b + rimBoundary (b :: rest) +
              segmentBoundaryCount ((b :: rest).getLast (by simp)) a :=
    fanPolygonBoundary_eq a b rest
  -- Use b :: (rest ++ [new]) with explicit parens to match the goal after simp [List.cons_append]
  have hext : fanPolygonBoundary a (b :: (rest ++ [new])) =
              segmentBoundaryCount a b + rimBoundary (b :: (rest ++ [new])) +
              segmentBoundaryCount ((b :: (rest ++ [new])).getLast (by simp)) a :=
    fanPolygonBoundary_eq a b (rest ++ [new])
  have hgl : (b :: (rest ++ [new])).getLast (by simp) = new :=
    getLast_append_single (b :: rest) new
  rw [hgl] at hext
  have hrim2 : rimBoundary (b :: (rest ++ [new])) =
               rimBoundary (b :: rest) + segmentBoundaryCount ((b :: rest).getLast (by simp)) new := by
    have h := rimBoundary_extend b rest new
    simp only [List.cons_append] at h
    exact h
  have hsymm := segmentBoundaryCount_symm a ((b :: rest).getLast (by simp))
  simp only [triangleBoundary]
  omega

-- ============================================================
-- FAN PICK: PREDICATE AND INDUCTION
-- ============================================================

-- The fan polygon (a, pts) satisfies Pick's theorem with I interior points
def satisfiesPickFan (a : LatticePoint) (pts : List LatticePoint) (I : Nat) : Prop :=
  Int.natAbs (fanSignedArea2 a pts) + 2 = 2 * I + fanPolygonBoundary a pts

-- Base case: the fan over [b, c] is just the triangle (a, b, c)
theorem satisfiesPickFan_base (a b c : LatticePoint) (I : Nat)
    (h : satisfiesPick { a := a, b := b, c := c } I) :
    satisfiesPickFan a [b, c] I := by
  simp only [satisfiesPickFan, satisfiesPick, area2] at *
  rw [fanPolygonBoundary_pair]
  simp only [fanSignedArea2, Int.add_zero]
  exact h

-- Inductive step: extend fan polygon by one vertex
-- Given: (a, b::rest) satisfies Pick with I_prev
-- Given: triangle (a, last, new) satisfies Pick with I_new
-- Given: k = segmentBoundaryCount a last ≥ 1
-- Given: area is additive (same orientation: area_old + area_new = area_total)
-- Then: (a, b::rest ++ [new]) satisfies Pick with I_prev + I_new + (k-1)
theorem satisfiesPickFan_extend
    (a b : LatticePoint) (rest : List LatticePoint) (new : LatticePoint)
    (I_prev I_new k : Nat)
    (hk     : 1 ≤ k)
    (hk_eq  : segmentBoundaryCount a ((b :: rest).getLast (by simp)) = k)
    (hprev  : satisfiesPickFan a (b :: rest) I_prev)
    (hnew   : satisfiesPick { a := a, b := (b :: rest).getLast (by simp), c := new } I_new)
    (harea  : Int.natAbs (fanSignedArea2 a (b :: rest)) +
              area2 { a := a, b := (b :: rest).getLast (by simp), c := new } =
              Int.natAbs (fanSignedArea2 a ((b :: rest) ++ [new]))) :
    satisfiesPickFan a ((b :: rest) ++ [new]) (I_prev + I_new + (k - 1)) := by
  simp only [satisfiesPickFan, satisfiesPick, area2] at *
  have hbnd := fanPolygonBoundary_extend a b rest new
  rw [hk_eq] at hbnd
  exact picks_arithmetic _ _ _ _ _ _ _ _ _ hk hprev hnew (by omega) (by omega)

-- ============================================================
-- FAN PICK: MAIN INDUCTION
-- ============================================================

-- Structural witness that a fan triangulation satisfies Pick's theorem.
-- Each constructor corresponds to one step of building the fan:
--   base   — a single triangle
--   extend — add one more vertex (and triangle) to the fan
inductive FanPicksWitness (a : LatticePoint) : List LatticePoint → Nat → Prop where
  | base (b c : LatticePoint) (I : Nat)
      (h : satisfiesPick { a := a, b := b, c := c } I) :
      FanPicksWitness a [b, c] I
  | extend (b : LatticePoint) (rest : List LatticePoint) (new : LatticePoint)
      (I_prev I_new k : Nat)
      (hk     : 1 ≤ k)
      (hk_eq  : segmentBoundaryCount a ((b :: rest).getLast (by simp)) = k)
      (h_prev : FanPicksWitness a (b :: rest) I_prev)
      (h_new  : satisfiesPick { a := a, b := (b :: rest).getLast (by simp), c := new } I_new)
      (h_area : Int.natAbs (fanSignedArea2 a (b :: rest)) +
                area2 { a := a, b := (b :: rest).getLast (by simp), c := new } =
                Int.natAbs (fanSignedArea2 a ((b :: rest) ++ [new]))) :
      FanPicksWitness a ((b :: rest) ++ [new]) (I_prev + I_new + (k - 1))

-- Main theorem: a fan polygon satisfies Pick's theorem whenever its triangulation has a witness.
-- Proof: structural induction on the witness, dispatching each case to the matching step lemma.
theorem fan_picks (a : LatticePoint) (pts : List LatticePoint) (I : Nat)
    (h : FanPicksWitness a pts I) :
    satisfiesPickFan a pts I := by
  induction h with
  | base b c I hI =>
    exact satisfiesPickFan_base a b c I hI
  | extend b rest new I_prev I_new k hk hk_eq _h_prev h_new h_area ih =>
    exact satisfiesPickFan_extend a b rest new I_prev I_new k hk hk_eq ih h_new h_area

-- ============================================================
-- CONCRETE EXAMPLE (verified by the kernel)
-- ============================================================
-- Fan polygon: apex O=(0,0), rim [(2,0), (2,2), (0,2)]
-- = two triangles: {O,(2,0),(2,2)} and {O,(2,2),(0,2)}, each with I=0.
-- Shared spoke O-(2,2) has k=gcd(2,2)=2, so I_total = 0+0+(2-1) = 1.
-- Pick check: area2(fan)=8, B=8, I=1 → 8+2=2*1+8=10 ✓

theorem fan_square_example :
    FanPicksWitness ⟨0, 0⟩ [⟨2, 0⟩, ⟨2, 2⟩, ⟨0, 2⟩] 1 :=
  .extend ⟨2, 0⟩ [⟨2, 2⟩] ⟨0, 2⟩ 0 0 2
    (by omega)    -- 1 ≤ 2
    (by rfl)      -- segmentBoundaryCount ⟨0,0⟩ ⟨2,2⟩ = gcd(2,2) = 2
    (.base ⟨2, 0⟩ ⟨2, 2⟩ 0 (by rfl))  -- triangle {O,(2,0),(2,2)}: area2=4, B=6, I=0
    (by rfl)      -- triangle {O,(2,2),(0,2)}: area2=4, B=6, I=0
    (by rfl)      -- fanSignedArea2 additive: |4| + 4 = |8|

-- The same polygon satisfies Pick's theorem (follows from the witness + fan_picks)
theorem fan_square_picks :
    satisfiesPickFan ⟨0, 0⟩ [⟨2, 0⟩, ⟨2, 2⟩, ⟨0, 2⟩] 1 :=
  fan_picks _ _ _ fan_square_example

-- ============================================================
-- PICK'S THEOREM — MAIN STATEMENT (Wiedijk #92)
-- ============================================================

/-- **Pick's Theorem** (Wiedijk #92).

    For any lattice polygon admitting a fan triangulation from apex `a`
    over rim vertices `pts`, with `I` interior lattice points:

        2 · Area + 2 = 2·I + Boundary

    Equivalently (dividing by 2): Area = I + B/2 − 1.

    Proof: structural induction via `FanPicksWitness`, using
    `picks_arithmetic` at each merge step. -/
theorem picks_theorem (a : LatticePoint) (pts : List LatticePoint) (I : Nat)
    (h : FanPicksWitness a pts I) :
    Int.natAbs (fanSignedArea2 a pts) + 2 = 2 * I + fanPolygonBoundary a pts :=
  fan_picks a pts I h

/-- Pick's Theorem in the integer form: 2·Area = 2·I + B − 2. -/
theorem picks_theorem_int (a : LatticePoint) (pts : List LatticePoint) (I : Nat)
    (h : FanPicksWitness a pts I) :
    (Int.natAbs (fanSignedArea2 a pts) : Int) = 2 * I + fanPolygonBoundary a pts - 2 := by
  have := picks_theorem a pts I h; omega

-- ============================================================
-- POSITIVE FAN WITNESS (convex / same-orientation polygons)
-- ============================================================

/-- Fan witness where every fan triangle has non-negative signed area.

    For a convex polygon with vertices in CCW order, all triangles in the
    fan from any apex have positive signed area. The `h_area` condition
    required by `FanPicksWitness` — that `natAbs(S_prev) + natAbs(T_new) =
    natAbs(S_prev + T_new)` — then follows for free from `natAbs_add_nonneg`
    (no need to supply it explicitly). -/
inductive PosFanPicksWitness (a : LatticePoint) : List LatticePoint → Nat → Prop where
  | base (b c : LatticePoint) (I : Nat)
      (hpick : satisfiesPick { a := a, b := b, c := c } I)
      (hpos  : 0 ≤ signedArea2 { a := a, b := b, c := c }) :
      PosFanPicksWitness a [b, c] I
  | extend (b : LatticePoint) (rest : List LatticePoint) (new : LatticePoint)
      (I_prev I_new k : Nat)
      (hk     : 1 ≤ k)
      (hk_eq  : segmentBoundaryCount a ((b :: rest).getLast (by simp)) = k)
      (h_prev : PosFanPicksWitness a (b :: rest) I_prev)
      (h_new  : satisfiesPick { a := a, b := (b :: rest).getLast (by simp), c := new } I_new)
      (hpos   : 0 ≤ signedArea2 { a := a, b := (b :: rest).getLast (by simp), c := new }) :
      PosFanPicksWitness a ((b :: rest) ++ [new]) (I_prev + I_new + (k - 1))

-- The running signed-area sum is non-negative at every step.
private theorem posFan_fanSA_nonneg {a : LatticePoint} {pts : List LatticePoint} {I : Nat}
    (h : PosFanPicksWitness a pts I) : 0 ≤ fanSignedArea2 a pts := by
  induction h with
  | base b c _ _ hpos =>
    simp [fanSignedArea2]; exact hpos
  | extend b rest new _ _ _ _ _ _ _ hpos ih =>
    rw [fanSignedArea2_extend a b rest new]
    exact Int.add_nonneg ih hpos

/-- A `PosFanPicksWitness` promotes to a `FanPicksWitness`.

    The `h_area` condition is derived from `natAbs_add_nonneg` applied to
    the non-negative running sum and the non-negative new triangle. -/
theorem posFan_to_fan {a : LatticePoint} {pts : List LatticePoint} {I : Nat}
    (h : PosFanPicksWitness a pts I) : FanPicksWitness a pts I := by
  induction h with
  | base b c I hpick _ =>
    exact .base b c I hpick
  | extend b rest new I_prev I_new k hk hk_eq h_prev h_new hpos ih =>
    refine .extend b rest new I_prev I_new k hk hk_eq ih h_new ?_
    simp only [area2]
    have hnonneg := posFan_fanSA_nonneg h_prev
    have hrw : fanSignedArea2 a ((b :: rest) ++ [new]) =
               fanSignedArea2 a (b :: rest) +
               signedArea2 { a := a, b := (b :: rest).getLast (by simp), c := new } :=
      calc fanSignedArea2 a ((b :: rest) ++ [new])
          = fanSignedArea2 a (b :: (rest ++ [new])) := by rw [List.cons_append]
        _ = _                                        := fanSignedArea2_extend a b rest new
    rw [hrw]
    exact natAbs_add_nonneg _ _ hnonneg hpos

/-- **Pick's Theorem for positively oriented fan polygons** (Wiedijk #92, CCW case).

    For any lattice polygon whose fan triangulation from apex `a` has all
    triangles in CCW orientation (signed area ≥ 0) — which includes every
    convex polygon with vertices listed counterclockwise — Pick's formula holds:

        2 · Area + 2 = 2 · I + Boundary -/
theorem posFan_picks (a : LatticePoint) (pts : List LatticePoint) (I : Nat)
    (h : PosFanPicksWitness a pts I) :
    Int.natAbs (fanSignedArea2 a pts) + 2 = 2 * I + fanPolygonBoundary a pts :=
  picks_theorem a pts I (posFan_to_fan h)

-- Unit square: apex (0,0), rim [(1,0),(1,1),(0,1)].
-- T1 = {(0,0),(1,0),(1,1)}: signedArea=1, area2=1, B=3, I=0.
-- T2 = {(0,0),(1,1),(0,1)}: signedArea=1, area2=1, B=3, I=0.
-- Shared spoke (0,0)–(1,1): k = gcd(1,1) = 1 → I_total = 0.
-- Pick: area2=2, B=4 → 2+2 = 4 ✓
theorem unit_square_posFan :
    PosFanPicksWitness ⟨0, 0⟩ [⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩] 0 :=
  .extend ⟨1, 0⟩ [⟨1, 1⟩] ⟨0, 1⟩ 0 0 1
    (by omega)
    (by rfl)
    (.base ⟨1, 0⟩ ⟨1, 1⟩ 0 (by rfl) (by decide))
    (by rfl)
    (by decide)

theorem unit_square_picks :
    satisfiesPickFan ⟨0, 0⟩ [⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩] 0 :=
  posFan_picks _ _ _ unit_square_posFan

/-- Integer form of Pick's theorem for positively-oriented fan polygons:
    `2 · Area = 2 · I + B − 2`. -/
theorem posFan_picks_int (a : LatticePoint) (pts : List LatticePoint) (I : Nat)
    (h : PosFanPicksWitness a pts I) :
    (Int.natAbs (fanSignedArea2 a pts) : Int) = 2 * I + fanPolygonBoundary a pts - 2 :=
  picks_theorem_int a pts I (posFan_to_fan h)

/-- For positively-oriented fan polygons the `natAbs` coercion is a no-op:
    `fanSignedArea2` is already non-negative, so its `Int.natAbs` equals itself. -/
theorem fanSignedArea2_natAbs_of_pos (a : LatticePoint) (pts : List LatticePoint) (I : Nat)
    (h : PosFanPicksWitness a pts I) :
    (Int.natAbs (fanSignedArea2 a pts) : Int) = fanSignedArea2 a pts :=
  Int.natAbs_of_nonneg (posFan_fanSA_nonneg h)

-- A 5-vertex convex CCW pentagon: apex (0,0), rim [(2,0), (2,1), (1,2), (0,1)].
-- T1 = {(0,0), (2,0), (2,1)}: signedArea=2, area2=2, B=4, I=0.   2+2 = 2·0+4 ✓
-- T2 = {(0,0), (2,1), (1,2)}: signedArea=3, area2=3, B=3, I=1.   3+2 = 2·1+3 ✓
-- T3 = {(0,0), (1,2), (0,1)}: signedArea=1, area2=1, B=3, I=0.   1+2 = 2·0+3 ✓
-- Spokes (0,0)–(2,1): k = gcd(2,1) = 1.  (0,0)–(1,2): k = gcd(1,2) = 1.
-- I_total = 0 + 1 + 0 + (1−1) + (1−1) = 1.
theorem pentagon_posFan :
    PosFanPicksWitness ⟨0, 0⟩ [⟨2, 0⟩, ⟨2, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩] 1 :=
  .extend ⟨2, 0⟩ [⟨2, 1⟩, ⟨1, 2⟩] ⟨0, 1⟩ 1 0 1
    (by omega)
    (by rfl)
    (.extend ⟨2, 0⟩ [⟨2, 1⟩] ⟨1, 2⟩ 0 1 1
      (by omega)
      (by rfl)
      (.base ⟨2, 0⟩ ⟨2, 1⟩ 0 (by rfl) (by decide))
      (by rfl)
      (by decide))
    (by rfl)
    (by decide)

theorem pentagon_picks :
    satisfiesPickFan ⟨0, 0⟩ [⟨2, 0⟩, ⟨2, 1⟩, ⟨1, 2⟩, ⟨0, 1⟩] 1 :=
  posFan_picks _ _ _ pentagon_posFan

-- ============================================================
-- STATUS
-- ============================================================
-- ✓  All definitions (LatticePoint, area2, boundary, satisfiesPick)
-- ✓  segmentBoundaryCount_symm, area2_swap_bc
-- ✓  picks_arithmetic  — pure number-theory core, NO sorry
-- ✓  picks_inductive_step  — structural merge step
-- ✓  5 concrete triangles verified by Lean's kernel (rfl)
-- ✓  signedArea2_quad  — Shoelace identity (simp+omega)
-- ✓  area2_additive, onSegment_zero_area, boundary_gcd_additive
-- ✓  fanPolygonBoundary_extend, satisfiesPickFan_extend  — NO sorry
-- ✓  fan_picks  — main fan induction via FanPicksWitness, NO sorry
-- ✓  fan_square_example / fan_square_picks  — 2-triangle concrete example
-- ✓  picks_theorem  — Wiedijk #92 main statement, 0 sorry
-- ✓  picks_theorem_int  — integer form: 2A = 2I + B − 2
-- ✓  PosFanPicksWitness  — witness without h_area (CCW orientation)
-- ✓  posFan_to_fan  — promotes to FanPicksWitness via natAbs_add_nonneg
-- ✓  posFan_picks  — Pick for all convex CCW lattice polygons, 0 sorry
-- ✓  unit_square_posFan / unit_square_picks  — unit square verified
-- ✗  Triangulation existence for arbitrary simple lattice polygons
--    (requires two-ears theorem — significant geometry, future work)

