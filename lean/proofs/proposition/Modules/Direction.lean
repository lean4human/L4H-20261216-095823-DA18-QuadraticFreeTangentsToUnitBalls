/- DA19 proof by chloechewx, CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
https://github.com/lean4human/L4H-20261216-095823-DA19-DisjointUnitBallsQuadraticFreeTangents/blob/035867dcb8b71910c8e920308e600652b3d4002c/lean/proofs/proposition/Modules/Direction.lean
Reused in DA18 with only this credit added.
-/

import Quartic

namespace Tangent

noncomputable def equation (e : ℝ) (d : Four) : Polynomial ℝ :=
  let X := (Polynomial.X : Polynomial ℝ)
  let c := Polynomial.C (R := ℝ)
  let D := 1-X^2
  let U := c (e*d.s1/2)*D
  let R := c (e^2*d.s3/2)*D
  let S := (1-c (e^2*d.s2)*D)*X^2-U^2
  let V := c (2*e)*X^2
  let W := D*X^2-U^2
  let T := V^2*(1+c (e^2*d.s4)*D-R^2)-S^2
  W*T - (V*R*U+S*X^2)^2

theorem equation_ne (e : ℝ) (d : Four) : equation e d ≠ 0 := by
  have eval : (equation e d).eval 1 = -1 := by simp [equation]
  intro h
  rw [h, Polynomial.eval_zero] at eval
  norm_num at eval

theorem identity_aux (u v w r s t V : ℝ)
    (hn : u^2+v^2+w^2=1) (ho : r*u+s*v+t*w=0) :
    ((1-v^2)*v^2-(u*v)^2) *
        (V^2*((r^2+s^2+t^2)-r^2)-(V*s)^2) -
        (V*r*(u*v)+V*s*v^2)^2 = 0 := by
  have e : r*u+s*v = -(t*w) := by linarith
  have h : (1-v^2)*v^2-(u*v)^2 = w^2*v^2 := by linear_combination -v^2*hn
  rw [h, show V*r*(u*v)+V*s*v^2 = V*v*(r*u+s*v) by ring, e]
  ring

theorem direction (d : Four) {e u v w r s t : ℝ}
    (he : 0 < e) (hn : u^2+v^2+w^2=1) (ho : r*u+s*v+t*w=0)
    (hx : touches e u v r s t d.x) (hy : touches e u v r s t d.y)
    (hz : touches e u v r s t d.z) (hw : touches e u v r s t d.w) :
    (equation e d).IsRoot v ∧
    u = (e*d.s1/2)*(1-v^2)/v ∧
    r = (e^2*d.s3/2)*(1-v^2) ∧
    s = (1-u^2-e^2*(1-v^2)*d.s2)/(2*e) ∧
    w^2 = 1-u^2-v^2 ∧ t^2 = 1+e^2*d.s4*(1-v^2)-r^2-s^2 := by
  obtain ⟨ha,hb,hc,hd⟩ := coeffs d hx hy hz hw
  have hu : (e*d.s1/2)*(1-v^2) = u*v := by
    apply mul_left_cancel₀ (show (2:ℝ)*e ≠ 0 by positivity)
    linear_combination ha
  have hv : v ≠ 0 := by
    have hp : 0 < d.s1 := d.pos
    have hne := leading hn ho hb
    intro zero
    exact (mul_ne_zero (by positivity : e*d.s1/2 ≠ 0) hne) (hu.trans (by rw [zero,mul_zero]))
  have hr : (e^2*d.s3/2)*(1-v^2) = r := by linear_combination hc/2
  have hs : (1-e^2*d.s2*(1-v^2))*v^2-(u*v)^2 = 2*e*v^2*s := by
    linear_combination v^2*hb
  have ht : 1+e^2*d.s4*(1-v^2) = r^2+s^2+t^2 := by linear_combination -hd
  refine ⟨?_, (eq_div_iff hv).mpr hu.symm, hr.symm,
    (eq_div_iff (by positivity)).mpr (by linear_combination -hb), by linarith, by linarith⟩
  simp only [Polynomial.IsRoot, equation, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  rw [hu, hr, hs, ht]
  exact identity_aux u v w r s t (2*e*v^2) hn ho

end Tangent
