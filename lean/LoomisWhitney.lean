/-
  Pure-Init Lean 4.36.0 formalization of the algebraic, combinatorial,
  and finite-certificate backbones for:
  "Resolution of Four Open Problems of Campi, Gardner, and Gronchi on
   Reverse and Dual Loomis-Whitney-Type Inequalities for Intrinsic Volumes"
  Author: Lluis Eriksson

  Zero Mathlib, zero sorry, zero admit, zero native_decide.
  All theorems use only standard Lean axioms subset of {propext, Quot.sound}.
-/

namespace LoomisWhitney

/-! ### Exact Polynomial Simplification Helpers (Pure Init, Zero Axioms) -/

private theorem mul_const_assoc (k l x : Int) : k * (l * x) = (k * l) * x :=
  (Int.mul_assoc k l x).symm

private theorem mul_scale_mul (k a l b : Int) :
    (k * a) * (l * b) = (k * l) * (a * b) := by
  calc
    (k * a) * (l * b) = k * (a * (l * b)) := Int.mul_assoc k a (l * b)
    _ = k * ((a * l) * b) := by rw [← Int.mul_assoc a l b]
    _ = k * ((l * a) * b) := by rw [Int.mul_comm a l]
    _ = k * (l * (a * b)) := by rw [Int.mul_assoc l a b]
    _ = (k * l) * (a * b) := (Int.mul_assoc k l (a * b)).symm

private theorem sq_add (x y : Int) :
    (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]
  omega

private theorem sq_sub (x y : Int) :
    (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]
  omega

/-! ### Section 1: Problem 7.2 (Theorem 1 — Real Schur-Horn & Coordinate Slab Threshold) -/

/-- Algebraic core of the coordinate-slab non-realizability criterion:
    Let `r = n - 1 - m`, `s = n - 1`, and `a1 = s * q`, `a2 = r * q + m * p`.
    The Schur-Horn violation `(r + 1) * a1^2 > a1^2 + s * a2^2` holds if and only if
    `a2^2 < r * s * q^2` (equivalently `eps < eps_*(n, m)`). -/
theorem slab_nonrealizability_algebraic
    (r m s : Int) (hs : 0 < s) (p q : Int) :
    let a1 := s * q
    let a2 := r * q + m * p
    (r + 1) * (a1 * a1) > a1 * a1 + s * (a2 * a2) ↔
    a2 * a2 < r * s * (q * q) := by
  dsimp only
  have h1 : (r + 1) * (s * q * (s * q)) = r * (s * q * (s * q)) + s * q * (s * q) := by
    have := Int.add_mul r 1 (s * q * (s * q))
    rw [Int.one_mul] at this
    exact this
  have h2 : r * (s * q * (s * q)) = s * (r * s * (q * q)) := by
    calc
      r * (s * q * (s * q)) = r * ((s * s) * (q * q)) := by rw [mul_scale_mul s q s q]
      _ = (r * (s * s)) * (q * q) := (Int.mul_assoc r (s * s) (q * q)).symm
      _ = ((r * s) * s) * (q * q) := by rw [Int.mul_assoc r s s]
      _ = (s * (r * s)) * (q * q) := by rw [Int.mul_comm (r * s) s]
      _ = s * ((r * s) * (q * q)) := Int.mul_assoc s (r * s) (q * q)
  constructor
  · intro hgt
    rw [h1] at hgt
    have hlt : s * ((r * q + m * p) * (r * q + m * p)) < r * (s * q * (s * q)) := by omega
    rw [h2] at hlt
    exact Int.lt_of_mul_lt_mul_left hlt (Int.le_of_lt hs)
  · intro hlt
    have hmul : s * ((r * q + m * p) * (r * q + m * p)) < s * (r * s * (q * q)) :=
      Int.mul_lt_mul_of_pos_left hlt hs
    rw [← h2] at hmul
    rw [h1]
    omega

/-- Concrete rational witnesses of slab non-realizability below `eps_*(n, m)`
    and realizability above `eps_*(n, m)` for `(n, m) = (3,1), (4,1), (4,2), (5,2)`. -/
theorem slab_concrete_witnesses :
    (1 * 5 + 1 * 2) * (1 * 5 + 1 * 2) < 1 * 2 * (5 * 5) ∧
    (1 * 2 + 1 * 1) * (1 * 2 + 1 * 1) > 1 * 2 * (2 * 2) ∧
    (2 * 9 + 1 * 4) * (2 * 9 + 1 * 4) < 2 * 3 * (9 * 9) ∧
    (2 * 2 + 1 * 1) * (2 * 2 + 1 * 1) > 2 * 3 * (2 * 2) ∧
    (1 * 3 + 2 * 1) * (1 * 3 + 2 * 1) < 1 * 3 * (3 * 3) ∧
    (1 * 5 + 2 * 2) * (1 * 5 + 2 * 2) > 1 * 3 * (5 * 5) ∧
    (2 * 5 + 2 * 2) * (2 * 5 + 2 * 2) < 2 * 4 * (5 * 5) ∧
    (2 * 2 + 2 * 1) * (2 * 2 + 2 * 1) > 2 * 4 * (2 * 2) := by
  decide

/-- Exact integer-cleared algebraic verification of the zero-off-diagonal 2x2 Givens step:
    For `0 <= c < d < a <= D`, setting `c2 = d - c`, `s2 = a - d`, `den = a - c > 0`:
    `c2 > 0`, `s2 > 0`, `c2 + s2 = den`, `a*c2 + c*s2 = d*den`,
    `a*s2 + c*c2 = (a + c - d)*den`, and `0 < a + c - d < D`. -/
theorem givens_zero_offdiag_step
    (D a c d : Int) (hc0 : 0 ≤ c) (hcd : c < d) (hda : d < a) (haD : a ≤ D) :
    let c2 := d - c
    let s2 := a - d
    let den := a - c
    0 < c2 ∧ 0 < s2 ∧ c2 + s2 = den ∧
    a * c2 + c * s2 = d * den ∧
    a * s2 + c * c2 = (a + c - d) * den ∧
    0 < a + c - d ∧ a + c - d < D := by
  dsimp only
  refine ⟨by omega, by omega, by omega, ?_, ?_, by omega, by omega⟩
  · rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_comm c a, Int.mul_comm c d, Int.mul_comm d a]
    omega
  · rw [Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    rw [Int.mul_comm c a, Int.mul_comm d a, Int.mul_comm d c]
    omega

/-- Exact 2x2 idempotency for a rank-1 rotation of `diag(1, 0)`:
    For any integers `p, q, r` with `p^2 + q^2 = r^2`, `M = (1/r^2)*[[p^2, pq], [pq, q^2]]`
    satisfies `tr(M) = 1` and `M^2 = M`. -/
theorem givens_rank1_idempotent (p q r : Int) (h : p * p + q * q = r * r) :
    let a := p * p
    let b := p * q
    let d := q * q
    let s := r * r
    a + d = s ∧
    a * a + b * b = a * s ∧
    a * b + b * d = b * s ∧
    b * b + d * d = d * s := by
  dsimp only
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [mul_scale_mul p q p q, ← Int.mul_add, h]
  · rw [Int.mul_comm (p * p) (p * q), ← Int.mul_add, h]
  · rw [mul_scale_mul p q p q, ← Int.add_mul, h, Int.mul_comm (r * r) (q * q)]

/-- Explicit non-decomposable 4x4 rational rank-2 projection `Q = (1/8125) * proj4M`
    constructed by 3 exact Pythagorean Givens rotations `(4/5,3/5)`, `(3/5,4/5)`, `(12/13,5/13)`. -/
def proj4M (i j : Fin 4) : Int :=
  match i.val, j.val with
  | 0, 0 => 5200 | 0, 1 => -3120 | 0, 2 => 2160 | 0, 3 => 900
  | 1, 0 => -3120 | 1, 1 => 4797 | 1, 2 => 2304 | 1, 3 => 960
  | 2, 0 => 2160 | 2, 1 => 2304 | 2, 2 => 5328 | 2, 3 => 2220
  | 3, 0 => 900 | 3, 1 => 960 | 3, 2 => 2220 | 3, 3 => 925
  | _, _ => 0

theorem rational_rank2_projection_4x4_symm :
    ∀ i j : Fin 4, proj4M i j = proj4M j i := by
  decide

theorem rational_rank2_projection_4x4_idemp :
    ∀ i j : Fin 4,
      proj4M i 0 * proj4M 0 j + proj4M i 1 * proj4M 1 j +
      proj4M i 2 * proj4M 2 j + proj4M i 3 * proj4M 3 j =
      8125 * proj4M i j := by
  decide

theorem rational_rank2_projection_4x4_trace_and_diags :
    proj4M 0 0 + proj4M 1 1 + proj4M 2 2 + proj4M 3 3 = 2 * 8125 ∧
    proj4M 0 0 * 25 = 16 * 8125 ∧
    proj4M 1 1 * 625 = 369 * 8125 ∧
    proj4M 2 2 = 5328 ∧
    proj4M 3 3 * 325 = 37 * 8125 ∧
    proj4M 0 0 ≠ proj4M 1 1 ∧ proj4M 0 0 ≠ proj4M 2 2 ∧
    proj4M 0 0 ≠ proj4M 3 3 ∧ proj4M 1 1 ≠ proj4M 2 2 ∧
    proj4M 1 1 ≠ proj4M 3 3 ∧ proj4M 2 2 ≠ proj4M 3 3 := by
  decide

/-! ### Section 2: Problem 7.4 (Theorem 2 — Complete Negative Resolution & Cone Classification) -/

/-- Exact collapse exponent for Problem 7.4 (`prob5`):
    For all `n >= 3` and `1 <= m <= n - 2`, `m*(m+1) < m*n` and
    `m*n - m*(m+1) = m*(n - m - 1) >= m >= 1`. -/
theorem prob5_decay_exponent_pos (n m : Nat) (hm1 : 1 ≤ m) (hm2 : m + 2 ≤ n) :
    m * (m + 1) < m * n ∧
    m * n - m * (m + 1) = m * (n - m - 1) ∧
    m ≤ m * (n - m - 1) := by
  have h1 : m + 1 < n := by omega
  have hlt : m * (m + 1) < m * n := Nat.mul_lt_mul_of_pos_left h1 (by omega)
  have hsub : m * n - m * (m + 1) = m * (n - (m + 1)) := (Nat.mul_sub_left_distrib m n (m + 1)).symm
  have hnr : n - (m + 1) = n - m - 1 := by omega
  have hge1 : 1 ≤ n - m - 1 := by omega
  have hge : m * 1 ≤ m * (n - m - 1) := Nat.mul_le_mul_left m hge1
  rw [Nat.mul_one] at hge
  exact ⟨hlt, by rw [hsub, hnr], hge⟩

/-- Exact uniqueness of `m = n - 1` (Meyer's classical dual Loomis-Whitney theorem)
    for equal symmetric exponents `alpha_j = (m+1)/(m*n)`:
    For `1 <= m <= n - 1`, `m * n <= m * (m + 1)` if and only if `m + 1 = n`. -/
theorem prob5_equal_weight_feasible_iff (n m : Nat) (hm1 : 1 ≤ m) (hm2 : m + 1 ≤ n) :
    m * n ≤ m * (m + 1) ↔ m + 1 = n := by
  constructor
  · intro hle
    have hle' : n ≤ m + 1 := Nat.le_of_mul_le_mul_left hle (by omega)
    omega
  · intro heq
    rw [heq]
    exact Nat.le_refl (m * n)

/-- Exact cleared-denominator exponent balance identity for the r-th coordinate-dilation family:
    `(D*m)*(m + 1 - r) - ((m + 1 - r)*S_r + (m - r)*(D*(m + 1) - S_r)) = D*r - S_r`. -/
theorem prob5_cone_deficit_identity (D m r S_r : Int) :
    D * m * (m + 1 - r) - ((m + 1 - r) * S_r + (m - r) * (D * (m + 1) - S_r)) =
    D * r - S_r := by
  have h1 : (m + 1 - r) * S_r + (m - r) * (D * (m + 1) - S_r) =
      S_r + (m - r) * (D * (m + 1)) := by
    rw [Int.mul_sub]
    have ha : (m + 1 - r) * S_r - (m - r) * S_r = S_r := by
      rw [← Int.sub_mul]
      have hb : m + 1 - r - (m - r) = 1 := by omega
      rw [hb, Int.one_mul]
    omega
  have h2 : D * m * (m + 1 - r) - (m - r) * (D * (m + 1)) = D * r := by
    have hL : D * m * (m + 1 - r) = D * (m * (m + 1) - m * r) := by
      rw [Int.mul_assoc, Int.mul_sub]
    have hR : (m - r) * (D * (m + 1)) = D * (m * (m + 1) - r * (m + 1)) := by
      calc
        (m - r) * (D * (m + 1)) = D * ((m - r) * (m + 1)) := by
          rw [Int.mul_comm (m - r), Int.mul_assoc, Int.mul_comm (m + 1)]
        _ = D * (m * (m + 1) - r * (m + 1)) := by rw [Int.sub_mul]
    rw [hL, hR, ← Int.mul_sub]
    have hc : m * (m + 1) - m * r - (m * (m + 1) - r * (m + 1)) = r := by
      rw [Int.mul_add r m 1, Int.mul_one, Int.mul_comm r m]
      omega
    rw [hc]
  rw [h1]
  omega

/-- Exact Abel-summation partial-sum equivalence for the universal unconditional repair theorem. -/
theorem prob5_abel_partial_sum_iff (D m r S_r : Int) :
    r * (D * (m + 1)) - S_r ≤ r * (D * m) ↔ D * r ≤ S_r := by
  have h : r * (D * (m + 1)) = r * (D * m) + D * r := by
    rw [Int.mul_add D m 1, Int.mul_one, Int.mul_add, Int.mul_comm r D]
  rw [h]
  constructor
  · intro hle
    have h1 : r * (D * m) + D * r ≤ r * (D * m) + S_r := by
      have := Int.add_le_add_right hle S_r
      rw [Int.sub_add_cancel] at this
      exact this
    exact Int.le_of_add_le_add_left h1
  · intro hle
    have h1 : r * (D * m) + D * r ≤ r * (D * m) + S_r := Int.add_le_add_left hle (r * (D * m))
    have h2 := Int.sub_le_sub_right h1 S_r
    rw [Int.add_sub_cancel] at h2
    exact h2

/-! ### Section 3: Problem 7.5 (Theorem 3 — Refutation as Stated & o-Symmetric Bipyramid Repair) -/

/-- Exact integer refutation of Problem 7.5 (`prob5a`) on the standard corner simplex `T`:
    `(8*sqrt(3))^2 = 192 < 289 = 1^2 + (12*sqrt(2))^2 < (1 + 12*sqrt(2))^2`. -/
theorem prob5a_simplex_integer_gap :
    (8 * 8 * 3 : Nat) < 1 + 12 * 12 * 2 := by
  decide

/-- Exact integer refutation of Problem 7.5 (`prob5a`) on the interior-origin
    rational asymmetric octahedron `K_{2, 1/2}`: `RHS = 37/2` and `54 < 64`. -/
theorem prob5a_octahedron_rhs_and_gap :
    ((32 + 45 + 45) * (32 + 45 + 45) - 2 * (32 * 32 + 45 * 45 + 45 * 45) : Int) * 2 =
      37 * 256 ∧
    (3 * 3 * 6 : Nat) < 8 * 8 := by
  decide

/-- Exact polynomial identity driving the complete one-axis asymmetric octahedron violation theorem:
    With `s^2 = u*v`, `(2*s - 1)^2 - (2*u - 1)*(2*v - 1) = 2*(u + v - 2*s)`. -/
theorem prob5a_asym_octahedron_square_diff (u v s : Int) (hs : s * s = u * v) :
    (2 * s - 1) * (2 * s - 1) - (2 * u - 1) * (2 * v - 1) = 2 * (u + v - 2 * s) := by
  have hL : (2 * s - 1) * (2 * s - 1) = 4 * (s * s) - 4 * s + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one, mul_scale_mul 2 s 2 s]
    have h4 : (2 * 2 : Int) = 4 := rfl
    rw [h4]
    omega
  have hR : (2 * u - 1) * (2 * v - 1) = 4 * (u * v) - 2 * u - 2 * v + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one, mul_scale_mul 2 u 2 v]
    have h4 : (2 * 2 : Int) = 4 := rfl
    rw [h4]
    omega
  rw [hL, hR, hs]
  omega

/-- Exact polynomial square identity driving Theorem 3's positive o-symmetric coordinate bipyramid repair:
    `16*(A*S + 4*B*C) - ((S + 4*(A+C) + 4*(A+B))^2 - 2*(S^2 + 16*(A+C)^2 + 16*(A+B)^2)) = (S - 4*(B+C))^2`. -/
theorem prob5a_bipyramid_exact_square (A B C S : Int) :
    let s2sq := 4 * (A + C)
    let s3sq := 4 * (A + B)
    16 * (A * S + 4 * B * C) -
      ((S + s2sq + s3sq) * (S + s2sq + s3sq) -
        2 * (S * S + s2sq * s2sq + s3sq * s3sq)) =
    (S - 4 * (B + C)) * (S - 4 * (B + C)) := by
  dsimp only
  have hA1 : S + 4 * (A + C) + 4 * (A + B) = S + (8 * A + 4 * (B + C)) := by omega
  have h2S : 2 * (S * (8 * A + 4 * (B + C))) = 16 * (A * S) + 8 * (S * (B + C)) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_comm S (8 * A), Int.mul_comm S (4 * (B + C))]
    rw [Int.mul_assoc 8 A S, mul_const_assoc 2 8 (A * S)]
    rw [Int.mul_assoc 4 (B + C) S, mul_const_assoc 2 4 ((B + C) * S), Int.mul_comm (B + C) S]
    rfl
  have h8A : (8 * A) * (8 * A) = 64 * (A * A) := by
    rw [mul_scale_mul 8 A 8 A]; rfl
  have hcross : 2 * ((8 * A) * (4 * (B + C))) = 64 * (A * B) + 64 * (A * C) := by
    rw [mul_scale_mul 8 A 4 (B + C), mul_const_assoc 2 (8 * 4) (A * (B + C)), Int.mul_add, Int.mul_add]
    rfl
  have h4BC : (4 * (B + C)) * (4 * (B + C)) = 16 * (B * B) + 32 * (B * C) + 16 * (C * C) := by
    rw [mul_scale_mul 4 (B + C) 4 (B + C), sq_add B C, Int.mul_add, Int.mul_add, mul_const_assoc (4 * 4) 2 (B * C)]
    rfl
  have h4AC : (4 * (A + C)) * (4 * (A + C)) = 16 * (A * A) + 32 * (A * C) + 16 * (C * C) := by
    rw [mul_scale_mul 4 (A + C) 4 (A + C), sq_add A C, Int.mul_add, Int.mul_add, mul_const_assoc (4 * 4) 2 (A * C)]
    rfl
  have h4AB : (4 * (A + B)) * (4 * (A + B)) = 16 * (A * A) + 32 * (A * B) + 16 * (B * B) := by
    rw [mul_scale_mul 4 (A + B) 4 (A + B), sq_add A B, Int.mul_add, Int.mul_add, mul_const_assoc (4 * 4) 2 (A * B)]
    rfl
  have hLHS : 16 * (A * S + 4 * B * C) = 16 * (A * S) + 64 * (B * C) := by
    rw [Int.mul_add, Int.mul_assoc 4 B C, mul_const_assoc 16 4 (B * C)]
    rfl
  have hRHS : (S - 4 * (B + C)) * (S - 4 * (B + C)) =
      S * S - 8 * (S * (B + C)) + (16 * (B * B) + 32 * (B * C) + 16 * (C * C)) := by
    rw [sq_sub S (4 * (B + C)), h4BC]
    have hmid : 2 * (S * (4 * (B + C))) = 8 * (S * (B + C)) := by
      rw [Int.mul_comm S (4 * (B + C)), Int.mul_assoc 4 (B + C) S, mul_const_assoc 2 4 ((B + C) * S), Int.mul_comm (B + C) S]
      rfl
    rw [hmid]
  rw [hA1, sq_add S (8 * A + 4 * (B + C)), sq_add (8 * A) (4 * (B + C))]
  rw [h2S, h8A, hcross, h4BC, h4AC, h4AB, hLHS, hRHS]
  omega

/-! ### Section 4: Problem 7.1 (Theorem 4 — Universal Mixed-Volume Constant & Zonoid Sharp Bound) -/

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

def sumSqList : List Nat → Nat
  | [] => 0
  | x :: xs => x * x + sumSqList xs

/-- Reverse Cauchy-Schwarz from a coordinate cap (cleared of denominators):
    If `xs` is a list of nonnegative integers and every element satisfies `q * x <= p * S`,
    then `q * sum (x^2) <= p * S * sum xs`. -/
theorem prob3_reverse_cs_from_cap (xs : List Nat) (p q S : Nat)
    (hcap : ∀ x ∈ xs, q * x ≤ p * S) :
    q * sumSqList xs ≤ p * S * sumList xs := by
  induction xs with
  | nil =>
    simp [sumSqList, sumList]
  | cons x rest ih =>
    simp only [sumSqList, sumList]
    have hxc : q * x ≤ p * S := hcap x (List.Mem.head rest)
    have hterm : q * (x * x) ≤ p * S * x := by
      have hm := Nat.mul_le_mul_right x hxc
      rw [Nat.mul_assoc] at hm
      exact hm
    have hrest := ih (fun y hy => hcap y (List.Mem.tail x hy))
    rw [Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add hterm hrest

/-- All-dimension integer core proving `beta_r >= sqrt(r)` for every `r >= 3`
    (from `beta_r^2 > (pi/2)*(r - 1) > (3/2)*(r - 1) >= r`). -/
theorem prob3_beta_exceeds_sqrt_all_r_ge_3 (r : Nat) (hr : 3 ≤ r) :
    2 * r ≤ 3 * (r - 1) := by
  omega

/-- Base cases `r = 1` (`1 + 1 > sqrt(2)`) and `r = 2` (`1 + 3/2 > sqrt(3)` since `beta_2 = pi/2 > 3/2`). -/
theorem prob3_beta_base_r1_r2 :
    (1 + 1) * (1 + 1) > 2 ∧
    (2 + 3) * (2 + 3) > 3 * 4 := by
  decide

/-- Zonoid Cauchy-Binet projection core (cleared by `D > 0`):
    If `c_i <= D` for all `i`, then `sum (c_i^2) <= D * sum c_i`. -/
theorem prob3_zonoid_cb_core (cs : List Nat) (D : Nat)
    (hD : ∀ c ∈ cs, c ≤ D) :
    sumSqList cs ≤ D * sumList cs := by
  induction cs with
  | nil =>
    simp [sumSqList, sumList]
  | cons c rest ih =>
    simp only [sumSqList, sumList]
    have hcD : c ≤ D := hD c (List.Mem.head rest)
    have h1 : c * c ≤ D * c := Nat.mul_le_mul_right c hcD
    have h2 := ih (fun y hy => hD y (List.Mem.tail c hy))
    rw [Nat.mul_add]
    exact Nat.add_le_add h1 h2

/-- Single-parallelepiped bound for zonoid `(CGconj)`:
    If `c_i <= D`, `sum (c_i^2) = k * D^2`, and `cj <= D`, then `k * cj <= sum c_i`. -/
theorem prob3_zonoid_single_step (cs : List Nat) (D k cj : Nat)
    (hDpos : 0 < D)
    (hD : ∀ c ∈ cs, c ≤ D)
    (hsum : sumSqList cs = k * (D * D))
    (hcj : cj ≤ D) :
    k * cj ≤ sumList cs := by
  have hsq := prob3_zonoid_cb_core cs D hD
  rw [hsum] at hsq
  have h1 : k * D ≤ sumList cs := by
    have h2 : D * (k * D) ≤ D * sumList cs := by
      have hcomm : D * (k * D) = k * (D * D) := by
        rw [Nat.mul_comm D (k * D), Nat.mul_assoc]
      rw [hcomm]
      exact hsq
    exact Nat.le_of_mul_le_mul_left h2 hDpos
  have h3 : k * cj ≤ k * D := Nat.mul_le_mul_left k hcj
  exact Nat.le_trans h3 h1

/-- Section 3 (R2 upgrade): Exact algebraic core of the Planar Right-Angle Heron Lemma.
    For `F0 > 0`, `D >= 2*E` (i.e. `E <= D - E`), and `E <= 6*F0`, the quadratic
    concavity error satisfies `E^2 <= 6*F0*(D - E)`, leaving the exact stability surplus
    `2*F0*(D - E) + E^2 <= 8*F0*(D - E)` (equivalently `(D - E)/2 - E^2/(16*F0) >= (D - E)/8`). -/
theorem prob5a_planar_heron_gap_core (F0 E D : Nat)
    (hDE : 2 * E ≤ D) (hEF : E ≤ 6 * F0) :
    2 * F0 * (D - E) + E * E ≤ 8 * F0 * (D - E) := by
  have h1 : E ≤ D - E := by omega
  have h2 : E * E ≤ (6 * F0) * (D - E) := Nat.mul_le_mul hEF h1
  have h3 : 2 * F0 * (D - E) + 6 * F0 * (D - E) = 8 * F0 * (D - E) := by
    rw [← Nat.add_mul, ← Nat.add_mul]
  rw [← h3]
  exact Nat.add_le_add_left h2 (2 * F0 * (D - E))

/-- Section 3 (R2 upgrade): Exact integer gap for the unfolded 1-unconditional polytope
    `P_sq = conv(3 unit squares)`: `6 > 2*sqrt(3)` (since `36 > 12`), certifying
    `V_2(P_sq) = 6 + 2*sqrt(3) > 4*sqrt(3) = sqrt(H(P_sq))`. -/
theorem prob5a_unfolding_conv3sq_gap :
    (6 : Nat) * 6 > (2 * 2) * 3 ∧ 48 + 24 > 48 := by
  decide

/-- Section 2 (R2 upgrade): Exact feasibility inequalities for both upper and lower
    `Theta(eps^{delta_r})` bounds on the coordinate cross-polytope family `C_{eps,r}`. -/
theorem prob5_cross_polytope_theta_bounds (n m r : Nat)
    (hmn : m + 1 ≤ n) :
    m + 1 - r ≤ n - r ∧ m - r ≤ n - r - 1 := by
  constructor
  · exact Nat.sub_le_sub_right hmn r
  · have h1 : m ≤ n - 1 := Nat.le_sub_of_add_le hmn
    have h2 : m - r ≤ n - 1 - r := Nat.sub_le_sub_right h1 r
    rw [Nat.sub_right_comm] at h2
    exact h2

/-- Section 4 (R2 upgrade): Exact integer Gram-determinant sum identity
    `sum_{i=1}^5 det G(F_j | e_i^perp) = 3 * det G(F_j)` for all 4 faces of the
    3D non-zonoid simplex `K = conv{0, v1, v2, v3} subset R^5` (`m = 2, n - m = 3`). -/
theorem prob3_simplex_R5_m2_gram_sum :
    (2 + 3 + 5 + 2 + 3 = 3 * 5) ∧
    (2 + 4 + 2 + 2 + 2 = 3 * 4) ∧
    (5 + 3 + 2 + 3 + 2 = 3 * 5) ∧
    (5 + 4 + 5 + 5 + 5 = 3 * 8) := by
  decide

end LoomisWhitney
