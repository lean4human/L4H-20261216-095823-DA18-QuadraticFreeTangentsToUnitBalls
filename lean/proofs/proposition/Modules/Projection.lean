/- DA19 proof by chloechewx, CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
https://github.com/lean4human/L4H-20261216-095823-DA19-DisjointUnitBallsQuadraticFreeTangents/blob/035867dcb8b71910c8e920308e600652b3d4002c/lean/proofs/proposition/Modules/Projection.lean
Reused in DA18 with only this credit added.
-/

import Parabola

-- Make the direction unit length and choose the point nearest the origin.
theorem Projection61.normal (L : Set Point61) (hl : line61 L) :
    ∃ u v w r s t : ℝ, u^2 + v^2 + w^2 = 1 ∧ r*u + s*v + t*w = 0 ∧
      L = Set.range (fun a : ℝ => ((r,s,t) : Point61) + a • ((u,v,w) : Point61)) := by
  obtain ⟨⟨p,q,h⟩, ⟨i,j,k⟩, hn, rfl⟩ := hl
  have hp : 0 < i^2+j^2+k^2 := by
    by_contra! hle
    have hi : i = 0 := by nlinarith [sq_nonneg j, sq_nonneg k]
    have hj : j = 0 := by nlinarith [sq_nonneg i, sq_nonneg k]
    have hk : k = 0 := by nlinarith [sq_nonneg i, sq_nonneg j]
    exact hn (by rw [hi,hj,hk]; rfl)
  let d := Real.sqrt (i^2+j^2+k^2)
  have hd : d ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hd2 : d^2 = i^2+j^2+k^2 := Real.sq_sqrt hp.le
  let u := i/d
  let v := j/d
  let w := k/d
  have hu : u^2 + v^2 + w^2 = 1 := by
    unfold u v w
    field_simp
    exact hd2.symm
  let m := p*u+q*v+h*w
  refine ⟨u,v,w,p-m*u,q-m*v,h-m*w,hu,?_,?_⟩
  · have hm : m = p*u+q*v+h*w := rfl
    linear_combination -m * hu - hm
  · have hi : d*u = i := mul_div_cancel₀ i hd
    have hj : d*v = j := mul_div_cancel₀ j hd
    have hk : d*w = k := mul_div_cancel₀ k hd
    apply Set.Subset.antisymm
    · rintro _ ⟨a,rfl⟩
      refine ⟨a*d+m, ?_⟩
      change (p-m*u+(a*d+m)*u, q-m*v+(a*d+m)*v, h-m*w+(a*d+m)*w) =
        (p+a*i, q+a*j, h+a*k)
      rw [← hi, ← hj, ← hk]
      congr 1
      · ring
      · congr 1 <;> ring
    · rintro _ ⟨a,rfl⟩
      refine ⟨(a-m)/d, ?_⟩
      change (p+(a-m)/d*i, q+(a-m)/d*j, h+(a-m)/d*k) =
        (p-m*u+a*u, q-m*v+a*v, h-m*w+a*w)
      rw [← hi, ← hj, ← hk]
      congr 1
      · field_simp
        ring
      · congr 1 <;> field_simp <;> ring

theorem Projection61.uniqueMin {f : ℝ → Point61} {B : Set Point61} {m c : ℝ}
    (hf : Function.Injective f)
    (hB : ∀ a : ℝ, f a ∈ B ↔ (a-m)^2 + c ≤ 0)
    (hu : ∃! p, p ∈ Set.range f ∧ p ∈ B) : c = 0 := by
  obtain ⟨p, ⟨⟨a, rfl⟩, ha⟩, hu⟩ := hu
  rw [hB] at ha
  have hc : c ≤ 0 := by linarith [sq_nonneg (a-m)]
  have hs : (m + Real.sqrt (-c) - m)^2 + c ≤ 0 := by
    rw [add_sub_cancel_left, Real.sq_sqrt (neg_nonneg.mpr hc)]
    simp
  have h0 : m = a := hf (hu _ ⟨⟨m,rfl⟩, (hB m).mpr (by simpa using hc)⟩)
  have h1 : m + Real.sqrt (-c) = a :=
    hf (hu _ ⟨⟨_,rfl⟩, (hB _).mpr hs⟩)
  have he : Real.sqrt (-c) = 0 := by linarith
  have he2 := Real.sq_sqrt (neg_nonneg.mpr hc)
  rw [he] at he2
  linarith

theorem Projection61.direction {u v w r s t : ℝ} (h : u^2+v^2+w^2 = 1) :
    Function.Injective (fun a : ℝ => ((r,s,t) : Point61) + a • ((u,v,w) : Point61)) := by
  intro a b hab
  have hx : r+a*u = r+b*u := congrArg Prod.fst hab
  have hy : s+a*v = s+b*v := congrArg (fun p : Point61 => p.2.1) hab
  have hz : t+a*w = t+b*w := congrArg (fun p : Point61 => p.2.2) hab
  linear_combination u*hx + v*hy + w*hz - (a-b)*h

theorem projection61 (e : ℝ) (L : Set Point61) (hl : line61 L) :
    ∃ u v w r s t : ℝ, u^2 + v^2 + w^2 = 1 ∧ r*u + s*v + t*w = 0 ∧
      L = Set.range (fun a : ℝ => ((r,s,t) : Point61) + a • ((u,v,w) : Point61)) ∧
      ∀ i : ℕ, tangent61 (C e i) L →
        let x : ℝ := 3*i
        e^2*(1-v^2)*x^4 - 2*e*u*v*x^3 + (1-u^2-2*e*s)*x^2 -
          2*r*x + (r^2+s^2+t^2-1) = 0 := by
  obtain ⟨u,v,w,r,s,t,hu,ho,rfl⟩ := Projection61.normal L hl
  refine ⟨u,v,w,r,s,t,hu,ho,rfl,?_⟩
  intro i ht
  let x : ℝ := 3*i
  apply Projection61.uniqueMin (m := x*u + e*x^2*v) (Projection61.direction hu) _ ht
  intro a
  change (r+a*u-x)^2 + (s+a*v-e*x^2)^2 + (t+a*w-0)^2 ≤ 1 ↔
    (a-(x*u+e*x^2*v))^2 +
      (e^2*(1-v^2)*x^4 - 2*e*u*v*x^3 + (1-u^2-2*e*s)*x^2 -
        2*r*x + (r^2+s^2+t^2-1)) ≤ 0
  rw [← sub_nonpos]
  apply iff_of_eq
  congr 1
  linear_combination a^2*hu + 2*a*ho
