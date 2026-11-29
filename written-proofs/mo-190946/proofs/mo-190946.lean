import OMAStatements.S_mo_190946


/-!
# Two perimeter-halving cuts of a convex trapezoid

Credit: @vlad-ds

Joseph O'Rourke asked whether choosing the greatest area at each cut always
maximizes the final area. In the original discussion, fedja suggested
perturbing a square. This file uses bases 9/10 and 11/10 and unit legs.

The shoelace formula provides the area for each ordered pair of edges.
On a pair of edges the endpoint arclengths are affine and the area is
quadratic. The inequalities below prove uniqueness of both greedy cuts for
all real endpoint parameters. A different pair of cuts gives greater area.
https://mathoverflow.net/questions/190946/unbalanced-equipartitions
-/

namespace OMA.S_mo_190946

noncomputable section

def height : ℝ := Real.sqrt 99 / 10

def T (s : ℝ) : Polygon :=
  [(9/10+s/10, -s*height), (9/10,0), (0,0), (-s/10,-s*height)]

theorem height_pos : 0 < height := by unfold height; positivity

theorem height_sq : height^2 = 99/100 := by
  unfold height
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 99)]
  norm_num

end
end OMA.S_mo_190946

namespace OMA.S_mo_190946

noncomputable section

@[simp] theorem T_length (s : ℝ) : (T s).length = 4 := by rfl

@[simp] theorem T_v0 (s : ℝ) : vertex (T s) 0 = (9/10+s/10, -s*height) := rfl
@[simp] theorem T_v1 (s : ℝ) : vertex (T s) 1 = (9/10,0) := rfl
@[simp] theorem T_v2 (s : ℝ) : vertex (T s) 2 = (0,0) := rfl
@[simp] theorem T_v3 (s : ℝ) : vertex (T s) 3 = (-s/10,-s*height) := rfl
@[simp] theorem T_v4 (s : ℝ) : vertex (T s) 4 = (9/10+s/10, -s*height) := by norm_num [vertex, T]
@[simp] theorem T_v5 (s : ℝ) : vertex (T s) 5 = (9/10,0) := by norm_num [vertex, T]
@[simp] theorem T_v6 (s : ℝ) : vertex (T s) 6 = (0,0) := by norm_num [vertex, T]

theorem T_area (s : ℝ) : area (T s) = height*s*(9/10+s/10) := by
  norm_num [area, T, vertex, Finset.sum_range_succ, cross] <;> ring

private theorem length_leg (s : ℝ) (hs : 0 ≤ s) :
    Real.sqrt ((s/10)^2+(s*height)^2) = s := by
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) hs).2
  rw [mul_pow, height_sq]
  ring

theorem T_edge0 (s : ℝ) (hs : 0 ≤ s) : edge (T s) 0 = s := by
  convert length_leg s hs using 1 <;>
    norm_num [edge, distance, vertex, T] <;> congr 1 <;> ring

theorem T_edge1 (s : ℝ) : edge (T s) 1 = 9/10 := by
  norm_num [edge, T, vertex, distance, Real.sqrt_div]

theorem T_edge2 (s : ℝ) (hs : 0 ≤ s) : edge (T s) 2 = s := by
  convert length_leg s hs using 1 <;>
    norm_num [edge, distance, vertex, T] <;> congr 1 <;> ring

theorem T_edge3 (s : ℝ) (hs : 0 ≤ s) : edge (T s) 3 = 9/10+s/5 := by
  simp only [edge, show (3 + 1 : ℕ) = 4 by decide, T_v3, T_v4, distance]
  rw [show (9/10+s/10 - -s/10)^2 + (-s*height - -s*height)^2 =
      (9/10+s/5)^2 by ring]
  exact Real.sqrt_sq (by linarith)

theorem T_perimeter (s : ℝ) (hs : 0 ≤ s) :
    perimeter (T s) = 2*s + 9/5+s/5 := by
  simp [perimeter, T_length, Finset.sum_range_succ, T_edge0 s hs, T_edge1,
    T_edge2 s hs, T_edge3 s hs]
  ring

theorem T_one_convex : ConvexPolygon (T 1) := by
  have h := height_pos
  refine ⟨?_, ?_, ?_⟩
  · simp [T, Prod.ext_iff] <;> norm_num
  · rw [T_area]
    positivity
  · intro i j k hij hjk hk
    change k < 4 at hk
    have hi : i < 4 := by omega
    have hj : j < 4 := by omega
    interval_cases i <;> interval_cases j <;> interval_cases k <;>
      first | omega | (norm_num [vertex, T, orient, cross] <;> linarith)

end
end OMA.S_mo_190946

namespace OMA.S_mo_190946

noncomputable section

def quadArc (s : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  match i with
  | 0 => s*x
  | 1 => s+9*x/10
  | 2 => s+9/10+s*x
  | 3 => 2*s+9/10+(9/10+s/5)*x
  | _ => 0

theorem quadArc_eq (s : ℝ) (hs : 0 ≤ s) (i : ℕ) (hi : i < 4) (x : ℝ) :
    arclength (T s) (i,x) = quadArc s i x := by
  interval_cases i <;>
    simp [arclength, quadArc, Finset.sum_range_succ, T_edge0 s hs, T_edge1,
      T_edge2 s hs, T_edge3 s hs] <;> ring

/-- Twice the signed normalized area, with horizontal coordinates multiplied by
ten for convenience. The reverse orientation gives the complementary piece. -/
def quadArea (s : ℝ) (i j : ℕ) (t u : ℝ) : ℝ :=
  match i, j with
  | 0, 1 => 9*u*(1-t)
  | 0, 2 => 9+9*u-9*t+2*s*u*(1-t)
  | 0, 3 => 18+2*s-(9+2*s)*t*(1-u)
  | 1, 0 => 18+2*s-9*t*(1-u)
  | 1, 2 => 9*u*(1-t)
  | 1, 3 => 9+9*u-9*t+2*s*u
  | 2, 0 => 9+9*u-9*t+2*s*(1-t+t*u)
  | 2, 1 => 18+2*s-9*t*(1-u)
  | 2, 3 => (9+2*s)*u*(1-t)
  | 3, 0 => (9+2*s)*u*(1-t)
  | 3, 1 => 9+9*u-9*t+2*s*(1-t)
  | 3, 2 => 18+2*s-(9+2*s)*t*(1-u)
  | _, _ => 0

set_option maxHeartbeats 4000000 in
theorem quadArea_eq (s : ℝ) (i j : ℕ) (hi : i < 4) (hj : j < 4) (hij : i ≠ j)
    (t u : ℝ) :
    20 * area (piece (T s) (i,t) (j,u)) = height*s*quadArea s i j t u := by
  interval_cases i <;> interval_cases j <;> try contradiction
  all_goals
    by_cases hu : u = 0
    · subst u
      norm_num [area, piece, T, vertex, endpoint, interpolate, cross, quadArea,
        Finset.sum_range_succ, List.range_succ] <;> ring
    · norm_num [area, piece, T, vertex, endpoint, interpolate, cross, quadArea, hu,
        Finset.sum_range_succ, List.range_succ] <;> ring

end
end OMA.S_mo_190946

namespace OMA.S_mo_190946
noncomputable section

private theorem quad_bound_0_0_1 (t u : ℝ)
    (ht : 0 ≤ t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u < 1)
    (hb : |quadArc 1 1 u - quadArc 1 0 t| = (2*1+9/5+1/5)/2) :
    quadArea 1 0 1 t u < quadArea 1 0 2 (9/20) (11/20) ∨
      (0 = 0 ∧ 1 = 2 ∧ t = 9/20 ∧ u = 11/20) := by
  rcases abs_choice (quadArc 1 1 u - quadArc 1 0 t) with he | he <;> rw [he] at hb <;> norm_num [quadArc] at hb
  · have heq : u = (10/9 : ℝ) + (10/9 : ℝ)*t := by linarith
    exfalso
    linarith
  · have heq : u = (-10/3 : ℝ) + (10/9 : ℝ)*t := by linarith
    exfalso
    linarith

private theorem quad_bound_0_0_2 (t u : ℝ)
    (ht : 0 ≤ t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u < 1)
    (hb : |quadArc 1 2 u - quadArc 1 0 t| = (2*1+9/5+1/5)/2) :
    quadArea 1 0 2 t u < quadArea 1 0 2 (9/20) (11/20) ∨
      (0 = 0 ∧ 2 = 2 ∧ t = 9/20 ∧ u = 11/20) := by
  rcases abs_choice (quadArc 1 2 u - quadArc 1 0 t) with he | he <;> rw [he] at hb <;> norm_num [quadArc] at hb
  · have heq : u = (1/10 : ℝ) + 1*t := by linarith
    by_cases h : t = 9/20
    · right; refine ⟨rfl, rfl, h, ?_⟩; linarith
    · left
      rw [heq]
      norm_num [quadArea]
      have hsq : 0 < (t - 9/20)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
      nlinarith only [hsq]
  · have heq : u = (-39/10 : ℝ) + 1*t := by linarith
    exfalso
    linarith

private theorem quad_bound_0_0_3 (t u : ℝ)
    (ht : 0 ≤ t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u < 1)
    (hb : |quadArc 1 3 u - quadArc 1 0 t| = (2*1+9/5+1/5)/2) :
    quadArea 1 0 3 t u < quadArea 1 0 2 (9/20) (11/20) ∨
      (0 = 0 ∧ 3 = 2 ∧ t = 9/20 ∧ u = 11/20) := by
  rcases abs_choice (quadArc 1 3 u - quadArc 1 0 t) with he | he <;> rw [he] at hb <;> norm_num [quadArc] at hb
  · have heq : u = (-9/11 : ℝ) + (10/11 : ℝ)*t := by linarith
    left
    have hl : (9/10 : ℝ) ≤ t := by linarith
    have hr : t ≤ 1 := by linarith
    rw [heq]
    norm_num [quadArea]
    nlinarith only [sq_nonneg (t-(9/10 : ℝ)), sq_nonneg (1-t),
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]
  · have heq : u = (-49/11 : ℝ) + (10/11 : ℝ)*t := by linarith
    exfalso
    linarith

private theorem quad_bound_0_1_0 (t u : ℝ)
    (ht : 0 ≤ t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u < 1)
    (hb : |quadArc 1 0 u - quadArc 1 1 t| = (2*1+9/5+1/5)/2) :
    quadArea 1 1 0 t u < quadArea 1 0 2 (9/20) (11/20) ∨
      (1 = 0 ∧ 0 = 2 ∧ t = 9/20 ∧ u = 11/20) := by
  rcases abs_choice (quadArc 1 0 u - quadArc 1 1 t) with he | he <;> rw [he] at hb <;> norm_num [quadArc] at hb
  · have heq : u = 3 + (9/10 : ℝ)*t := by linarith
    exfalso
    linarith
  · have heq : u = -1 + (9/10 : ℝ)*t := by linarith
    exfalso
    linarith

private theorem quad_bound_0_1_2 (t u : ℝ)
    (ht : 0 ≤ t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u < 1)
    (hb : |quadArc 1 2 u - quadArc 1 1 t| = (2*1+9/5+1/5)/2) :
    quadArea 1 1 2 t u < quadArea 1 0 2 (9/20) (11/20) ∨
      (1 = 0 ∧ 2 = 2 ∧ t = 9/20 ∧ u = 11/20) := by
  rcases abs_choice (quadArc 1 2 u - quadArc 1 1 t) with he | he <;> rw [he] at hb <;> norm_num [quadArc] at hb
  · have heq : u = (11/10 : ℝ) + (9/10 : ℝ)*t := by linarith
    exfalso
    linarith
  · have heq : u = (-29/10 : ℝ) + (9/10 : ℝ)*t := by linarith
    exfalso
    linarith

private theorem quad_bound_0_1_3 (t u : ℝ)
    (ht : 0 ≤ t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u < 1)
    (hb : |quadArc 1 3 u - quadArc 1 1 t| = (2*1+9/5+1/5)/2) :
    quadArea 1 1 3 t u < quadArea 1 0 2 (9/20) (11/20) ∨
      (1 = 0 ∧ 3 = 2 ∧ t = 9/20 ∧ u = 11/20) := by
  rcases abs_choice (quadArc 1 3 u - quadArc 1 1 t) with he | he <;> rw [he] at hb <;> norm_num [quadArc] at hb
  · have heq : u = (1/11 : ℝ) + (9/11 : ℝ)*t := by linarith
    left
    have hl : 0 ≤ t := by linarith
    have hr : t ≤ 1 := by linarith
    rw [heq]
    norm_num [quadArea]
    nlinarith only [sq_nonneg (t-0), sq_nonneg (1-t),
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]
  · have heq : u = (-39/11 : ℝ) + (9/11 : ℝ)*t := by linarith
    exfalso
    linarith

private theorem quad_bound_0_2_0 (t u : ℝ)
    (ht : 0 ≤ t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u < 1)
    (hb : |quadArc 1 0 u - quadArc 1 2 t| = (2*1+9/5+1/5)/2) :
    quadArea 1 2 0 t u < quadArea 1 0 2 (9/20) (11/20) ∨
      (2 = 0 ∧ 0 = 2 ∧ t = 9/20 ∧ u = 11/20) := by
  rcases abs_choice (quadArc 1 0 u - quadArc 1 2 t) with he | he <;> rw [he] at hb <;> norm_num [quadArc] at hb
  · have heq : u = (39/10 : ℝ) + 1*t := by linarith
    exfalso
    linarith
  · have heq : u = (-1/10 : ℝ) + 1*t := by linarith
    left
    have hl : (1/10 : ℝ) ≤ t := by linarith
    have hr : t ≤ 1 := by linarith
    rw [heq]
    norm_num [quadArea]
    nlinarith only [sq_nonneg (t-(1/10 : ℝ)), sq_nonneg (1-t),
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]

private theorem quad_bound_0_2_1 (t u : ℝ)
    (ht : 0 ≤ t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u < 1)
    (hb : |quadArc 1 1 u - quadArc 1 2 t| = (2*1+9/5+1/5)/2) :
    quadArea 1 2 1 t u < quadArea 1 0 2 (9/20) (11/20) ∨
      (2 = 0 ∧ 1 = 2 ∧ t = 9/20 ∧ u = 11/20) := by
  rcases abs_choice (quadArc 1 1 u - quadArc 1 2 t) with he | he <;> rw [he] at hb <;> norm_num [quadArc] at hb
  · have heq : u = (29/9 : ℝ) + (10/9 : ℝ)*t := by linarith
    exfalso
    linarith
  · have heq : u = (-11/9 : ℝ) + (10/9 : ℝ)*t := by linarith
    exfalso
    linarith

private theorem quad_bound_0_2_3 (t u : ℝ)
    (ht : 0 ≤ t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u < 1)
    (hb : |quadArc 1 3 u - quadArc 1 2 t| = (2*1+9/5+1/5)/2) :
    quadArea 1 2 3 t u < quadArea 1 0 2 (9/20) (11/20) ∨
      (2 = 0 ∧ 3 = 2 ∧ t = 9/20 ∧ u = 11/20) := by
  rcases abs_choice (quadArc 1 3 u - quadArc 1 2 t) with he | he <;> rw [he] at hb <;> norm_num [quadArc] at hb
  · have heq : u = (10/11 : ℝ) + (10/11 : ℝ)*t := by linarith
    left
    have hl : 0 ≤ t := by linarith
    have hr : t ≤ (1/10 : ℝ) := by linarith
    rw [heq]
    norm_num [quadArea]
    nlinarith only [sq_nonneg (t-0), sq_nonneg ((1/10 : ℝ)-t),
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]
  · have heq : u = (-30/11 : ℝ) + (10/11 : ℝ)*t := by linarith
    exfalso
    linarith

private theorem quad_bound_0_3_0 (t u : ℝ)
    (ht : 0 ≤ t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u < 1)
    (hb : |quadArc 1 0 u - quadArc 1 3 t| = (2*1+9/5+1/5)/2) :
    quadArea 1 3 0 t u < quadArea 1 0 2 (9/20) (11/20) ∨
      (3 = 0 ∧ 0 = 2 ∧ t = 9/20 ∧ u = 11/20) := by
  rcases abs_choice (quadArc 1 0 u - quadArc 1 3 t) with he | he <;> rw [he] at hb <;> norm_num [quadArc] at hb
  · have heq : u = (49/10 : ℝ) + (11/10 : ℝ)*t := by linarith
    exfalso
    linarith
  · have heq : u = (9/10 : ℝ) + (11/10 : ℝ)*t := by linarith
    left
    have hl : 0 ≤ t := by linarith
    have hr : t ≤ (1/11 : ℝ) := by linarith
    rw [heq]
    norm_num [quadArea]
    nlinarith only [sq_nonneg (t-0), sq_nonneg ((1/11 : ℝ)-t),
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]

private theorem quad_bound_0_3_1 (t u : ℝ)
    (ht : 0 ≤ t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u < 1)
    (hb : |quadArc 1 1 u - quadArc 1 3 t| = (2*1+9/5+1/5)/2) :
    quadArea 1 3 1 t u < quadArea 1 0 2 (9/20) (11/20) ∨
      (3 = 0 ∧ 1 = 2 ∧ t = 9/20 ∧ u = 11/20) := by
  rcases abs_choice (quadArc 1 1 u - quadArc 1 3 t) with he | he <;> rw [he] at hb <;> norm_num [quadArc] at hb
  · have heq : u = (13/3 : ℝ) + (11/9 : ℝ)*t := by linarith
    exfalso
    linarith
  · have heq : u = (-1/9 : ℝ) + (11/9 : ℝ)*t := by linarith
    left
    have hl : (1/11 : ℝ) ≤ t := by linarith
    have hr : t ≤ (10/11 : ℝ) := by linarith
    rw [heq]
    norm_num [quadArea]
    nlinarith only [sq_nonneg (t-(1/11 : ℝ)), sq_nonneg ((10/11 : ℝ)-t),
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]

private theorem quad_bound_0_3_2 (t u : ℝ)
    (ht : 0 ≤ t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u < 1)
    (hb : |quadArc 1 2 u - quadArc 1 3 t| = (2*1+9/5+1/5)/2) :
    quadArea 1 3 2 t u < quadArea 1 0 2 (9/20) (11/20) ∨
      (3 = 0 ∧ 2 = 2 ∧ t = 9/20 ∧ u = 11/20) := by
  rcases abs_choice (quadArc 1 2 u - quadArc 1 3 t) with he | he <;> rw [he] at hb <;> norm_num [quadArc] at hb
  · have heq : u = 3 + (11/10 : ℝ)*t := by linarith
    exfalso
    linarith
  · have heq : u = -1 + (11/10 : ℝ)*t := by linarith
    left
    have hl : (10/11 : ℝ) ≤ t := by linarith
    have hr : t ≤ 1 := by linarith
    rw [heq]
    norm_num [quadArea]
    nlinarith only [sq_nonneg (t-(10/11 : ℝ)), sq_nonneg (1-t),
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]

private theorem quad_bound_1_0_1 (t u : ℝ)
    (ht : 0 ≤ t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u < 1)
    (hb : |quadArc (11/20 : ℝ) 1 u - quadArc (11/20 : ℝ) 0 t| = (2*(11/20 : ℝ)+9/5+(11/20 : ℝ)/5)/2) :
    quadArea (11/20 : ℝ) 0 1 t u < quadArea (11/20 : ℝ) 0 2 (9/20) (11/20) ∨
      (0 = 0 ∧ 1 = 2 ∧ t = 9/20 ∧ u = 11/20) := by
  rcases abs_choice (quadArc (11/20 : ℝ) 1 u - quadArc (11/20 : ℝ) 0 t) with he | he <;> rw [he] at hb <;> norm_num [quadArc] at hb
  · have heq : u = (191/180 : ℝ) + (11/18 : ℝ)*t := by linarith
    exfalso
    linarith
  · have heq : u = (-137/60 : ℝ) + (11/18 : ℝ)*t := by linarith
    exfalso
    linarith

private theorem quad_bound_1_0_2 (t u : ℝ)
    (ht : 0 ≤ t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u < 1)
    (hb : |quadArc (11/20 : ℝ) 2 u - quadArc (11/20 : ℝ) 0 t| = (2*(11/20 : ℝ)+9/5+(11/20 : ℝ)/5)/2) :
    quadArea (11/20 : ℝ) 0 2 t u < quadArea (11/20 : ℝ) 0 2 (9/20) (11/20) ∨
      (0 = 0 ∧ 2 = 2 ∧ t = 9/20 ∧ u = 11/20) := by
  rcases abs_choice (quadArc (11/20 : ℝ) 2 u - quadArc (11/20 : ℝ) 0 t) with he | he <;> rw [he] at hb <;> norm_num [quadArc] at hb
  · have heq : u = (1/10 : ℝ) + 1*t := by linarith
    by_cases h : t = 9/20
    · right; refine ⟨rfl, rfl, h, ?_⟩; linarith
    · left
      rw [heq]
      norm_num [quadArea]
      have hsq : 0 < (t - 9/20)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
      nlinarith only [hsq]
  · have heq : u = (-591/110 : ℝ) + 1*t := by linarith
    exfalso
    linarith

private theorem quad_bound_1_0_3 (t u : ℝ)
    (ht : 0 ≤ t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u < 1)
    (hb : |quadArc (11/20 : ℝ) 3 u - quadArc (11/20 : ℝ) 0 t| = (2*(11/20 : ℝ)+9/5+(11/20 : ℝ)/5)/2) :
    quadArea (11/20 : ℝ) 0 3 t u < quadArea (11/20 : ℝ) 0 2 (9/20) (11/20) ∨
      (0 = 0 ∧ 3 = 2 ∧ t = 9/20 ∧ u = 11/20) := by
  rcases abs_choice (quadArc (11/20 : ℝ) 3 u - quadArc (11/20 : ℝ) 0 t) with he | he <;> rw [he] at hb <;> norm_num [quadArc] at hb
  · have heq : u = (-99/202 : ℝ) + (55/101 : ℝ)*t := by linarith
    left
    have hl : (9/10 : ℝ) ≤ t := by linarith
    have hr : t ≤ 1 := by linarith
    rw [heq]
    norm_num [quadArea]
    nlinarith only [sq_nonneg (t-(9/10 : ℝ)), sq_nonneg (1-t),
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]
  · have heq : u = (-701/202 : ℝ) + (55/101 : ℝ)*t := by linarith
    exfalso
    linarith

private theorem quad_bound_1_1_0 (t u : ℝ)
    (ht : 0 ≤ t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u < 1)
    (hb : |quadArc (11/20 : ℝ) 0 u - quadArc (11/20 : ℝ) 1 t| = (2*(11/20 : ℝ)+9/5+(11/20 : ℝ)/5)/2) :
    quadArea (11/20 : ℝ) 1 0 t u < quadArea (11/20 : ℝ) 0 2 (9/20) (11/20) ∨
      (1 = 0 ∧ 0 = 2 ∧ t = 9/20 ∧ u = 11/20) := by
  rcases abs_choice (quadArc (11/20 : ℝ) 0 u - quadArc (11/20 : ℝ) 1 t) with he | he <;> rw [he] at hb <;> norm_num [quadArc] at hb
  · have heq : u = (411/110 : ℝ) + (18/11 : ℝ)*t := by linarith
    exfalso
    linarith
  · have heq : u = (-191/110 : ℝ) + (18/11 : ℝ)*t := by linarith
    exfalso
    linarith

private theorem quad_bound_1_1_2 (t u : ℝ)
    (ht : 0 ≤ t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u < 1)
    (hb : |quadArc (11/20 : ℝ) 2 u - quadArc (11/20 : ℝ) 1 t| = (2*(11/20 : ℝ)+9/5+(11/20 : ℝ)/5)/2) :
    quadArea (11/20 : ℝ) 1 2 t u < quadArea (11/20 : ℝ) 0 2 (9/20) (11/20) ∨
      (1 = 0 ∧ 2 = 2 ∧ t = 9/20 ∧ u = 11/20) := by
  rcases abs_choice (quadArc (11/20 : ℝ) 2 u - quadArc (11/20 : ℝ) 1 t) with he | he <;> rw [he] at hb <;> norm_num [quadArc] at hb
  · have heq : u = (11/10 : ℝ) + (18/11 : ℝ)*t := by linarith
    exfalso
    linarith
  · have heq : u = (-481/110 : ℝ) + (18/11 : ℝ)*t := by linarith
    exfalso
    linarith

private theorem quad_bound_1_1_3 (t u : ℝ)
    (ht : 0 ≤ t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u < 1)
    (hb : |quadArc (11/20 : ℝ) 3 u - quadArc (11/20 : ℝ) 1 t| = (2*(11/20 : ℝ)+9/5+(11/20 : ℝ)/5)/2) :
    quadArea (11/20 : ℝ) 1 3 t u < quadArea (11/20 : ℝ) 0 2 (9/20) (11/20) ∨
      (1 = 0 ∧ 3 = 2 ∧ t = 9/20 ∧ u = 11/20) := by
  rcases abs_choice (quadArc (11/20 : ℝ) 3 u - quadArc (11/20 : ℝ) 1 t) with he | he <;> rw [he] at hb <;> norm_num [quadArc] at hb
  · have heq : u = (11/202 : ℝ) + (90/101 : ℝ)*t := by linarith
    left
    have hl : 0 ≤ t := by linarith
    have hr : t ≤ 1 := by linarith
    rw [heq]
    norm_num [quadArea]
    nlinarith only [sq_nonneg (t-0), sq_nonneg (1-t),
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]
  · have heq : u = (-591/202 : ℝ) + (90/101 : ℝ)*t := by linarith
    exfalso
    linarith

private theorem quad_bound_1_2_0 (t u : ℝ)
    (ht : 0 ≤ t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u < 1)
    (hb : |quadArc (11/20 : ℝ) 0 u - quadArc (11/20 : ℝ) 2 t| = (2*(11/20 : ℝ)+9/5+(11/20 : ℝ)/5)/2) :
    quadArea (11/20 : ℝ) 2 0 t u < quadArea (11/20 : ℝ) 0 2 (9/20) (11/20) ∨
      (2 = 0 ∧ 0 = 2 ∧ t = 9/20 ∧ u = 11/20) := by
  rcases abs_choice (quadArc (11/20 : ℝ) 0 u - quadArc (11/20 : ℝ) 2 t) with he | he <;> rw [he] at hb <;> norm_num [quadArc] at hb
  · have heq : u = (591/110 : ℝ) + 1*t := by linarith
    exfalso
    linarith
  · have heq : u = (-1/10 : ℝ) + 1*t := by linarith
    left
    have hl : (1/10 : ℝ) ≤ t := by linarith
    have hr : t ≤ 1 := by linarith
    rw [heq]
    norm_num [quadArea]
    nlinarith only [sq_nonneg (t-(1/10 : ℝ)), sq_nonneg (1-t),
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]

private theorem quad_bound_1_2_1 (t u : ℝ)
    (ht : 0 ≤ t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u < 1)
    (hb : |quadArc (11/20 : ℝ) 1 u - quadArc (11/20 : ℝ) 2 t| = (2*(11/20 : ℝ)+9/5+(11/20 : ℝ)/5)/2) :
    quadArea (11/20 : ℝ) 2 1 t u < quadArea (11/20 : ℝ) 0 2 (9/20) (11/20) ∨
      (2 = 0 ∧ 1 = 2 ∧ t = 9/20 ∧ u = 11/20) := by
  rcases abs_choice (quadArc (11/20 : ℝ) 1 u - quadArc (11/20 : ℝ) 2 t) with he | he <;> rw [he] at hb <;> norm_num [quadArc] at hb
  · have heq : u = (481/180 : ℝ) + (11/18 : ℝ)*t := by linarith
    exfalso
    linarith
  · have heq : u = (-121/180 : ℝ) + (11/18 : ℝ)*t := by linarith
    exfalso
    linarith

private theorem quad_bound_1_2_3 (t u : ℝ)
    (ht : 0 ≤ t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u < 1)
    (hb : |quadArc (11/20 : ℝ) 3 u - quadArc (11/20 : ℝ) 2 t| = (2*(11/20 : ℝ)+9/5+(11/20 : ℝ)/5)/2) :
    quadArea (11/20 : ℝ) 2 3 t u < quadArea (11/20 : ℝ) 0 2 (9/20) (11/20) ∨
      (2 = 0 ∧ 3 = 2 ∧ t = 9/20 ∧ u = 11/20) := by
  rcases abs_choice (quadArc (11/20 : ℝ) 3 u - quadArc (11/20 : ℝ) 2 t) with he | he <;> rw [he] at hb <;> norm_num [quadArc] at hb
  · have heq : u = (191/202 : ℝ) + (55/101 : ℝ)*t := by linarith
    left
    have hl : 0 ≤ t := by linarith
    have hr : t ≤ (1/10 : ℝ) := by linarith
    rw [heq]
    norm_num [quadArea]
    nlinarith only [sq_nonneg (t-0), sq_nonneg ((1/10 : ℝ)-t),
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]
  · have heq : u = (-411/202 : ℝ) + (55/101 : ℝ)*t := by linarith
    exfalso
    linarith

private theorem quad_bound_1_3_0 (t u : ℝ)
    (ht : 0 ≤ t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u < 1)
    (hb : |quadArc (11/20 : ℝ) 0 u - quadArc (11/20 : ℝ) 3 t| = (2*(11/20 : ℝ)+9/5+(11/20 : ℝ)/5)/2) :
    quadArea (11/20 : ℝ) 3 0 t u < quadArea (11/20 : ℝ) 0 2 (9/20) (11/20) ∨
      (3 = 0 ∧ 0 = 2 ∧ t = 9/20 ∧ u = 11/20) := by
  rcases abs_choice (quadArc (11/20 : ℝ) 0 u - quadArc (11/20 : ℝ) 3 t) with he | he <;> rw [he] at hb <;> norm_num [quadArc] at hb
  · have heq : u = (701/110 : ℝ) + (101/55 : ℝ)*t := by linarith
    exfalso
    linarith
  · have heq : u = (9/10 : ℝ) + (101/55 : ℝ)*t := by linarith
    left
    have hl : 0 ≤ t := by linarith
    have hr : t ≤ (11/202 : ℝ) := by linarith
    rw [heq]
    norm_num [quadArea]
    nlinarith only [sq_nonneg (t-0), sq_nonneg ((11/202 : ℝ)-t),
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]

private theorem quad_bound_1_3_1 (t u : ℝ)
    (ht : 0 ≤ t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u < 1)
    (hb : |quadArc (11/20 : ℝ) 1 u - quadArc (11/20 : ℝ) 3 t| = (2*(11/20 : ℝ)+9/5+(11/20 : ℝ)/5)/2) :
    quadArea (11/20 : ℝ) 3 1 t u < quadArea (11/20 : ℝ) 0 2 (9/20) (11/20) ∨
      (3 = 0 ∧ 1 = 2 ∧ t = 9/20 ∧ u = 11/20) := by
  rcases abs_choice (quadArc (11/20 : ℝ) 1 u - quadArc (11/20 : ℝ) 3 t) with he | he <;> rw [he] at hb <;> norm_num [quadArc] at hb
  · have heq : u = (197/60 : ℝ) + (101/90 : ℝ)*t := by linarith
    exfalso
    linarith
  · have heq : u = (-11/180 : ℝ) + (101/90 : ℝ)*t := by linarith
    left
    have hl : (11/202 : ℝ) ≤ t := by linarith
    have hr : t ≤ (191/202 : ℝ) := by linarith
    rw [heq]
    norm_num [quadArea]
    nlinarith only [sq_nonneg (t-(11/202 : ℝ)), sq_nonneg ((191/202 : ℝ)-t),
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]

private theorem quad_bound_1_3_2 (t u : ℝ)
    (ht : 0 ≤ t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u < 1)
    (hb : |quadArc (11/20 : ℝ) 2 u - quadArc (11/20 : ℝ) 3 t| = (2*(11/20 : ℝ)+9/5+(11/20 : ℝ)/5)/2) :
    quadArea (11/20 : ℝ) 3 2 t u < quadArea (11/20 : ℝ) 0 2 (9/20) (11/20) ∨
      (3 = 0 ∧ 2 = 2 ∧ t = 9/20 ∧ u = 11/20) := by
  rcases abs_choice (quadArc (11/20 : ℝ) 2 u - quadArc (11/20 : ℝ) 3 t) with he | he <;> rw [he] at hb <;> norm_num [quadArc] at hb
  · have heq : u = (411/110 : ℝ) + (101/55 : ℝ)*t := by linarith
    exfalso
    linarith
  · have heq : u = (-191/110 : ℝ) + (101/55 : ℝ)*t := by linarith
    left
    have hl : (191/202 : ℝ) ≤ t := by linarith
    have hr : t ≤ 1 := by linarith
    rw [heq]
    norm_num [quadArea]
    nlinarith only [sq_nonneg (t-(191/202 : ℝ)), sq_nonneg (1-t),
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]

theorem quad_optimum (s : ℝ) (hs : s = 1 ∨ s = 11/20)
    (i j : ℕ) (hi : i < 4) (hj : j < 4) (hne : i ≠ j)
    (t u : ℝ) (ht : 0 ≤ t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u < 1)
    (hb : |quadArc s j u - quadArc s i t| = (2*s+9/5+s/5)/2) :
    quadArea s i j t u < quadArea s 0 2 (9/20) (11/20) ∨
      (i = 0 ∧ j = 2 ∧ t = 9/20 ∧ u = 11/20) := by
  rcases hs with rfl | rfl <;> interval_cases i <;> interval_cases j <;> try contradiction
  all_goals first
    | exact quad_bound_0_0_1 t u ht ht' hu hu' hb
    | exact quad_bound_0_0_2 t u ht ht' hu hu' hb
    | exact quad_bound_0_0_3 t u ht ht' hu hu' hb
    | exact quad_bound_0_1_0 t u ht ht' hu hu' hb
    | exact quad_bound_0_1_2 t u ht ht' hu hu' hb
    | exact quad_bound_0_1_3 t u ht ht' hu hu' hb
    | exact quad_bound_0_2_0 t u ht ht' hu hu' hb
    | exact quad_bound_0_2_1 t u ht ht' hu hu' hb
    | exact quad_bound_0_2_3 t u ht ht' hu hu' hb
    | exact quad_bound_0_3_0 t u ht ht' hu hu' hb
    | exact quad_bound_0_3_1 t u ht ht' hu hu' hb
    | exact quad_bound_0_3_2 t u ht ht' hu hu' hb
    | exact quad_bound_1_0_1 t u ht ht' hu hu' hb
    | exact quad_bound_1_0_2 t u ht ht' hu hu' hb
    | exact quad_bound_1_0_3 t u ht ht' hu hu' hb
    | exact quad_bound_1_1_0 t u ht ht' hu hu' hb
    | exact quad_bound_1_1_2 t u ht ht' hu hu' hb
    | exact quad_bound_1_1_3 t u ht ht' hu hu' hb
    | exact quad_bound_1_2_0 t u ht ht' hu hu' hb
    | exact quad_bound_1_2_1 t u ht ht' hu hu' hb
    | exact quad_bound_1_2_3 t u ht ht' hu hu' hb
    | exact quad_bound_1_3_0 t u ht ht' hu hu' hb
    | exact quad_bound_1_3_1 t u ht ht' hu hu' hb
    | exact quad_bound_1_3_2 t u ht ht' hu hu' hb

end
end OMA.S_mo_190946

namespace OMA.S_mo_190946

noncomputable section

theorem scale_pos {s : ℝ} (hs : s = 1 ∨ s = 11/20) : 0 < s := by
  rcases hs with rfl | rfl <;> norm_num

theorem T_cut_bisects {s : ℝ} (hs : s = 1 ∨ s = 11/20) :
    Bisects (T s) (0, 9/20) (2, 11/20) := by
  have hs0 := (scale_pos hs).le
  refine ⟨?_, ?_, ?_⟩
  · norm_num [valid, T_length]
  · norm_num [valid, T_length]
  · rw [quadArc_eq s hs0 2 (by decide), quadArc_eq s hs0 0 (by decide),
      T_perimeter s hs0]
    rcases hs with rfl | rfl <;> norm_num [quadArc, abs_of_nonneg]

theorem T_cut_piece (s : ℝ) : piece (T s) (0,9/20) (2,11/20) = T (s*(11/20)) := by
  norm_num [piece, endpoint, T, vertex, interpolate, List.range_succ]
  constructor <;> constructor <;> ring

theorem cut_distinct {s : ℝ} (hs : s = 1 ∨ s = 11/20)
    (i : ℕ) (hi : i < 4) (t u : ℝ) (ht : 0 ≤ t) (ht' : t < 1)
    (hu : 0 ≤ u) (hu' : u < 1)
    (hb : |quadArc s i u - quadArc s i t| = (2*s+9/5+s/5)/2) : False := by
  have hn : 0 ≤ (2*s+9/5+s/5)/2 := by
    have := scale_pos hs
    positivity
  rw [abs_eq hn] at hb
  rcases hs with rfl | rfl <;> interval_cases i <;>
    simp only [quadArc] at hb <;> rcases hb with hb | hb <;> linarith

theorem T_cut_step {s : ℝ} (hs : s = 1 ∨ s = 11/20) :
    Step (T s) (T (s*(11/20))) :=
  ⟨(0,9/20), (2,11/20), T_cut_bisects hs, (T_cut_piece s).symm⟩

end
end OMA.S_mo_190946

namespace OMA.S_mo_190946

noncomputable section

theorem T_cut_dominates {s : ℝ} (hs : s = 1 ∨ s = 11/20) (Q : Polygon)
    (hQ : Step (T s) Q) :
    area Q < area (T (s*(11/20))) ∨ Q = T (s*(11/20)) := by
  obtain ⟨⟨i,t⟩, ⟨j,u⟩, ⟨⟨hi,ht,ht'⟩, ⟨hj,hu,hu'⟩, hb⟩, rfl⟩ := hQ
  rw [T_length] at hi hj
  have hs0 := (scale_pos hs).le
  rw [quadArc_eq s hs0 j hj, quadArc_eq s hs0 i hi, T_perimeter s hs0] at hb
  have hne : i ≠ j := by
    rintro rfl
    exact cut_distinct hs i hi t u ht ht' hu hu' hb
  rcases quad_optimum s hs i j hi hj hne t u ht ht' hu hu' hb with h | h
  · left
    have hpositive : 0 < height*s := mul_pos height_pos (scale_pos hs)
    have hstrict := mul_lt_mul_of_pos_left h hpositive
    have hleft := quadArea_eq s i j hi hj hne t u
    have hright := quadArea_eq s 0 2 (by decide) (by decide) (by decide) (9/20) (11/20)
    rw [T_cut_piece s] at hright
    linarith only [hstrict, hleft, hright]
  · right
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact T_cut_piece s

theorem T_greedy {s : ℝ} (hs : s = 1 ∨ s = 11/20) :
    GreedyStep (T s) (T (s*(11/20))) := by
  refine ⟨T_cut_step hs, ?_⟩
  intro Q hQ
  obtain h | rfl := T_cut_dominates hs Q hQ
  · exact h.le
  · exact le_rfl

theorem T_greedy_unique {s : ℝ} (hs : s = 1 ∨ s = 11/20) {Q : Polygon}
    (hQ : GreedyStep (T s) Q) : Q = T (s*(11/20)) := by
  obtain h | h := T_cut_dominates hs Q hQ.1
  · exact False.elim ((not_lt_of_ge (hQ.2 _ (T_cut_step hs))) h)
  · exact h

end
end OMA.S_mo_190946

namespace OMA.S_mo_190946

noncomputable section

private def altQ : Polygon := [(0, 0), (-1/10, -height), (9/10, -height)]

private def altC : ℝ := Real.sqrt (9/5)

private def altScale : ℝ := (2+altC)/4

private def altR : Polygon :=
  [(-(1-altScale)/10, -(1-altScale)*height), (-1/10, -height),
    (-1/10+altScale, -height)]

private theorem alt_C_bounds : (4/3 : ℝ) < altC ∧ altC < 2 := by
  have hs : altC^2 = (9/5 : ℝ) := Real.sq_sqrt (by norm_num)
  have hp : 0 < altC := by unfold altC; positivity
  constructor <;> nlinarith

private theorem alt_scale_bounds : (5/6 : ℝ) < altScale ∧ altScale < 1 := by
  unfold altScale
  constructor <;> linarith [alt_C_bounds.1, alt_C_bounds.2]

private theorem alt_T_edge (i : ℕ) (hi : i < 4) :
    edge (T 1) i = if i = 1 then 9/10 else if i = 3 then 11/10 else 1 := by
  interval_cases i <;>
    norm_num [T, edge, vertex, distance, height_sq, ← Real.sqrt_sq (show (0 : ℝ) ≤ 9/10 by norm_num), ← Real.sqrt_sq (show (0 : ℝ) ≤ 11/10 by norm_num)]

private theorem alt_first : Step (T 1) altQ := by
  refine ⟨(2,0), (3,10/11), ⟨?_, ?_, ?_⟩, ?_⟩
  · norm_num [valid, T]
  · norm_num [valid, T]
  · have hlen : (T 1).length = 4 := by simp [T]
    unfold arclength perimeter
    rw [hlen]
    norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, alt_T_edge 0 (by decide),
      alt_T_edge 1 (by decide), alt_T_edge 2 (by decide), alt_T_edge 3 (by decide)]
    norm_num
  · norm_num [piece, T, vertex, endpoint, interpolate, altQ]
    ; ring

private theorem alt_Q_edge (i : ℕ) (hi : i < 3) :
    edge altQ i = if i = 2 then altC else 1 := by
  interval_cases i <;> norm_num [altQ, altC, edge, vertex, distance, height_sq]

private theorem alt_second : Step altQ altR := by
  have hs := alt_scale_bounds
  refine ⟨(0,1-altScale), (1,altScale), ⟨?_, ?_, ?_⟩, ?_⟩
  · norm_num [valid, altQ]
    exact ⟨by linarith, by linarith⟩
  · norm_num [valid, altQ]
    exact ⟨by linarith, hs.2⟩
  · have hlen : altQ.length = 3 := by simp [altQ]
    unfold arclength perimeter
    rw [hlen]
    norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, alt_Q_edge 0 (by decide),
      alt_Q_edge 1 (by decide), alt_Q_edge 2 (by decide)]
    norm_num
    rw [abs_of_nonneg (by linarith [alt_C_bounds.1])]
    unfold altScale
    ring
  · norm_num [piece, altQ, altR, vertex, endpoint, interpolate, show altScale ≠ 0 by linarith]
    constructor <;> constructor <;> ring

private theorem alt_area : area altR = altScale^2 * height / 2 := by
  norm_num [area, altR, vertex, cross, Finset.sum_range_succ]
  ring

theorem alternative_witness :
    ∃ Q R, Step (T 1) Q ∧ Step Q R ∧ (31/100)*height < area R := by
  refine ⟨altQ, altR, alt_first, alt_second, ?_⟩
  rw [alt_area]
  have hsq : (5/6 : ℝ)^2 < altScale^2 := by
    have hp := alt_scale_bounds.1
    nlinarith [sq_nonneg (altScale-5/6)]
  have h : (31/100 : ℝ) < altScale^2 / 2 := by linarith
  calc
    _ < (altScale^2 / 2)*height := mul_lt_mul_of_pos_right h height_pos
    _ = _ := by ring


end
end OMA.S_mo_190946

namespace OMA.S_mo_190946

noncomputable section

theorem two_cut_counterexample : type_of% @OMA.S_mo_190946.main := by
  obtain ⟨Q, R, hQ, hR, hlarge⟩ := alternative_witness
  refine ⟨T 1, Q, R, T_one_convex, hQ, hR, ?_, ?_⟩
  · refine ⟨T (1*(11/20)), T (1*(11/20)*(11/20)), T_greedy (Or.inl rfl), ?_⟩
    exact T_greedy (Or.inr (by norm_num))
  · intro G H first second
    have eG := T_greedy_unique (Or.inl rfl) first
    subst G
    have eH := T_greedy_unique (Or.inr (by norm_num)) second
    subst H
    apply lt_trans _ hlarge
    rw [T_area]
    linarith only [height_pos]

end
end OMA.S_mo_190946

theorem OMA.solution : type_of% @OMA.S_mo_190946.main :=
  OMA.S_mo_190946.two_cut_counterexample
