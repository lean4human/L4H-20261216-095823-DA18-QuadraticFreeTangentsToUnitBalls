/- DA19 proof by chloechewx, CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
https://github.com/lean4human/L4H-20261216-095823-DA19-DisjointUnitBallsQuadraticFreeTangents/blob/035867dcb8b71910c8e920308e600652b3d4002c/lean/proofs/proposition/Modules/FiniteLines.lean
Reused in DA18 with only this credit added.
-/

import Direction

namespace Tangent

theorem finite_squares (a : ℝ) : {z : ℝ | z^2 = a}.Finite := by
  by_cases h : ∃ z : ℝ, z^2 = a
  · obtain ⟨z, rfl⟩ := h
    apply (Set.finite_singleton z |>.insert (-z)).subset
    intro x hx
    change x^2 = z^2 at hx
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hx).symm
  · push Not at h
    simp [h]

theorem finite_four (e : ℝ) (he : 0 < e) (d : Four) :
    {L : Set Point61 | fourLines e d L}.Finite := by
  classical
  let U (v : ℝ) := (e*d.s1/2)*(1-v^2)/v
  let R (v : ℝ) := (e^2*d.s3/2)*(1-v^2)
  let S (v : ℝ) := (1-(U v)^2-e^2*(1-v^2)*d.s2)/(2*e)
  let W (v : ℝ) := {w : ℝ | w^2 = 1-(U v)^2-v^2}
  let T (v : ℝ) := {t : ℝ | t^2 = 1+e^2*d.s4*(1-v^2)-(R v)^2-(S v)^2}
  let image (v w t : ℝ) : Set Point61 :=
    Set.range (fun a : ℝ => ((R v,S v,t) : Point61) + a • ((U v,v,w) : Point61))
  let roots := (equation e d).roots.toFinset
  have cover : (⋃ v ∈ roots, ⋃ w ∈ W v, image v w '' T v).Finite := by
    apply roots.finite_toSet.biUnion
    intro v _
    apply (show (W v).Finite from finite_squares _).biUnion
    intro w _
    exact (show (T v).Finite from finite_squares _).image _
  apply cover.subset
  rintro L ⟨u,v,w,r,s,t,hn,ho,rfl,hx,hy,hz,hw⟩
  obtain ⟨hv, hu, hr, hs, hW, hT⟩ := direction d he hn ho hx hy hz hw
  have root : v ∈ roots := Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots (equation_ne e d)).mpr hv)
  subst u r s
  exact Set.mem_biUnion root (Set.mem_biUnion (show w ∈ W v from hW)
    (Set.mem_image_of_mem (image v w) (show t ∈ T v from hT)))

end Tangent
