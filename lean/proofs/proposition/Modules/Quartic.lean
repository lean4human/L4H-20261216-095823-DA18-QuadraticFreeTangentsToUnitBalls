/- DA19 proof by chloechewx, CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
https://github.com/lean4human/L4H-20261216-095823-DA19-DisjointUnitBallsQuadraticFreeTangents/blob/035867dcb8b71910c8e920308e600652b3d4002c/lean/proofs/proposition/Modules/Quartic.lean
Reused in DA18 with only this credit added.
-/

import Parabola

namespace Tangent

def Q (A B D E F x : ℝ) : ℝ := A*x^4 + B*x^3 + D*x^2 + E*x + F

theorem quad_zero {a b c x y z : ℝ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h1 : a*x^2+b*x+c = 0) (h2 : a*y^2+b*y+c = 0) (h3 : a*z^2+b*z+c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have u : a*(x+y)+b = 0 := by
    apply (mul_eq_zero.mp (show (x-y)*(a*(x+y)+b)=0 by linear_combination h1-h2)).resolve_left
    exact sub_ne_zero.mpr hxy
  have v : a*(x+z)+b = 0 := by
    apply (mul_eq_zero.mp (show (x-z)*(a*(x+z)+b)=0 by linear_combination h1-h3)).resolve_left
    exact sub_ne_zero.mpr hxz
  have ha : a = 0 := (mul_eq_zero.mp (show a*(y-z)=0 by linear_combination u-v)).resolve_right
    (sub_ne_zero.mpr hyz)
  subst a
  simp only [zero_mul, zero_add] at u h1
  exact ⟨rfl,u,by simpa [u] using h1⟩

theorem cubic_zero {a b c d x y z w : ℝ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (h1 : a*x^3+b*x^2+c*x+d = 0) (h2 : a*y^3+b*y^2+c*y+d = 0)
    (h3 : a*z^3+b*z^2+c*z+d = 0) (h4 : a*w^3+b*w^2+c*w+d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have aux (s : ℝ) (hs : x ≠ s) (h : a*s^3+b*s^2+c*s+d = 0) :
      a*s^2+(b+a*x)*s+(c+b*x+a*x^2) = 0 := by
    apply (mul_eq_zero.mp (show (x-s)*(a*s^2+(b+a*x)*s+(c+b*x+a*x^2)) = 0 by
      linear_combination h1-h)).resolve_left (sub_ne_zero.mpr hs)
  obtain ⟨ha,hb,hc⟩ := quad_zero hyz hyw hzw (aux y hxy h2) (aux z hxz h3) (aux w hxw h4)
  subst a
  simp only [zero_mul, add_zero] at hb hc
  subst b
  simp only [zero_mul, add_zero] at hc
  subst c
  exact ⟨rfl,rfl,rfl,by simpa using h1⟩

structure Four where
  x : ℝ
  y : ℝ
  z : ℝ
  w : ℝ
  xy : x ≠ y
  xz : x ≠ z
  xw : x ≠ w
  yz : y ≠ z
  yw : y ≠ w
  zw : z ≠ w
  pos : 0 < x+y+z+w

def Four.s1 (d : Four) := d.x+d.y+d.z+d.w
def Four.s2 (d : Four) := d.x*d.y+d.x*d.z+d.x*d.w+d.y*d.z+d.y*d.w+d.z*d.w
def Four.s3 (d : Four) := d.x*d.y*d.z+d.x*d.y*d.w+d.x*d.z*d.w+d.y*d.z*d.w
def Four.s4 (d : Four) := d.x*d.y*d.z*d.w

theorem coeffs (d : Four) {A B D E F : ℝ}
    (h1 : Q A B D E F d.x = 0) (h2 : Q A B D E F d.y = 0)
    (h3 : Q A B D E F d.z = 0) (h4 : Q A B D E F d.w = 0) :
    B + A*d.s1 = 0 ∧ D - A*d.s2 = 0 ∧ E + A*d.s3 = 0 ∧ F - A*d.s4 = 0 := by
  have sub (v : ℝ) (h : Q A B D E F v = 0)
      (hz : (v-d.x)*(v-d.y)*(v-d.z)*(v-d.w) = 0) :
      (B+A*d.s1)*v^3+(D-A*d.s2)*v^2+(E+A*d.s3)*v+(F-A*d.s4)=0 := by
    unfold Q at h
    unfold Four.s1 Four.s2 Four.s3 Four.s4
    linear_combination h - A*hz
  exact cubic_zero d.xy d.xz d.xw d.yz d.yw d.zw
    (sub _ h1 (by simp)) (sub _ h2 (by simp)) (sub _ h3 (by simp)) (sub _ h4 (by simp))

def touches (e u v r s t x : ℝ) : Prop :=
  Q (e^2*(1-v^2)) (-2*e*u*v) (1-u^2-2*e*s) (-2*r) (r^2+s^2+t^2-1) x = 0

def fourLines (e : ℝ) (d : Four) (L : Set Point61) : Prop :=
  ∃ u v w r s t : ℝ, u^2+v^2+w^2=1 ∧ r*u+s*v+t*w=0 ∧
    L = Set.range (fun a : ℝ => ((r,s,t) : Point61) + a • ((u,v,w) : Point61)) ∧
    touches e u v r s t d.x ∧ touches e u v r s t d.y ∧
    touches e u v r s t d.z ∧ touches e u v r s t d.w

theorem leading {u v w r s t e b : ℝ}
    (hn : u^2+v^2+w^2=1) (ho : r*u+s*v+t*w=0)
    (hc : 1-u^2-2*e*s-e^2*(1-v^2)*b=0) : 1-v^2 ≠ 0 := by
  intro h
  have hu : u = 0 := by nlinarith [sq_nonneg w]
  have hw : w = 0 := by nlinarith [sq_nonneg u]
  have hv : v ≠ 0 := by intro h'; simp [h'] at h
  rw [hu, hw, mul_zero, mul_zero, zero_add, add_zero] at ho
  have hs := (mul_eq_zero.mp ho).resolve_right hv
  simp [hu,hs,h] at hc

theorem no_fifth (d : Four) {e u v w r s t x : ℝ}
    (he : 0 < e) (hn : u^2+v^2+w^2=1) (ho : r*u+s*v+t*w=0)
    (hx : touches e u v r s t d.x) (hy : touches e u v r s t d.y)
    (hz : touches e u v r s t d.z) (hw : touches e u v r s t d.w)
    (h : touches e u v r s t x) :
    x = d.x ∨ x = d.y ∨ x = d.z ∨ x = d.w := by
  obtain ⟨h1,h2,h3,h4⟩ := coeffs d hx hy hz hw
  have hne := leading hn ho h2
  have eq : e^2*(1-v^2)*((x-d.x)*(x-d.y)*(x-d.z)*(x-d.w)) = 0 := by
    unfold touches Q at h
    unfold Four.s1 at h1
    unfold Four.s2 at h2
    unfold Four.s3 at h3
    unfold Four.s4 at h4
    linear_combination h - x^3*h1 - x^2*h2 - x*h3 - h4
  have prod := (mul_eq_zero.mp eq).resolve_left (mul_ne_zero (pow_ne_zero _ he.ne') hne)
  simpa only [mul_eq_zero, sub_eq_zero, or_assoc] using prod

end Tangent
