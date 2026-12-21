/- DA19 proof by chloechewx, CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
https://github.com/lean4human/L4H-20261216-095823-DA19-DisjointUnitBallsQuadraticFreeTangents/blob/035867dcb8b71910c8e920308e600652b3d4002c/lean/proofs/proposition/Modules/General.lean
Reused in DA18 with only this credit added.
-/

import Quartic
import Projection

open Tangent

private theorem selectFour61 {n : ℕ} (I : Finset (Fin n)) (hI : I.card = 4)
    (X : Fin n → ℝ) (hinj : Function.Injective X) (hn : ∀ i, 0 ≤ X i) :
    ∃ d : Four,
      (∀ P : ℝ → Prop, (∀ i ∈ I, P (X i)) → P d.x ∧ P d.y ∧ P d.z ∧ P d.w) ∧
      ∀ i, X i = d.x ∨ X i = d.y ∨ X i = d.z ∨ X i = d.w → i ∈ I := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := Finset.card_eq_four.mp hI
  have hpos : 0 < X a + X b + X c + X d := by
    rcases lt_or_gt_of_ne (hinj.ne hab) with h | h <;>
      linarith [hn a, hn b, hn c, hn d]
  refine ⟨⟨X a, X b, X c, X d, hinj.ne hab, hinj.ne hac, hinj.ne had,
    hinj.ne hbc, hinj.ne hbd, hinj.ne hcd, hpos⟩, ?_, ?_⟩
  · intro P hp
    exact ⟨hp a (by simp), hp b (by simp), hp c (by simp), hp d (by simp)⟩
  · intro i
    simp only [hinj.eq_iff, Finset.mem_insert, Finset.mem_singleton, imp_self]

theorem general61_of_finite
    (fin : ∀ (e : ℝ), 0 < e → ∀ d : Four, {L : Set Point61 | fourLines e d L}.Finite)
    (n : ℕ) (e : ℝ) (he : 0 < e) : general61 (fun i : Fin n => C e i.val) := by
  let X := fun i : Fin n => (3 : ℝ) * i.val
  have hinj : Function.Injective X := by
    intro i j h
    have hv : (i.val : ℝ) = j.val := mul_left_cancel₀ (by norm_num : (3 : ℝ) ≠ 0) h
    exact Fin.ext (by exact_mod_cast hv)
  have hn (i) : 0 ≤ X i := by unfold X; positivity
  have projected (L : Set Point61) (hl : line61 L) :
      ∃ u v w r s t : ℝ, u^2+v^2+w^2=1 ∧ r*u+s*v+t*w=0 ∧
        L = Set.range (fun a : ℝ => ((r,s,t) : Point61) + a • ((u,v,w) : Point61)) ∧
        ∀ i : Fin n, tangent61 (C e i.val) L → touches e u v r s t (X i) := by
    obtain ⟨u,v,w,r,s,t,hu,ho,hL,hq⟩ := projection61 e L hl
    refine ⟨u,v,w,r,s,t,hu,ho,hL,?_⟩
    intro i hi
    unfold touches Q X
    linear_combination hq i.val hi
  refine ⟨fun _ _ h => hinj (congrArg Prod.fst h), ?_, ?_⟩
  · intro I hI
    obtain ⟨d, hd, _⟩ := selectFour61 I hI X hinj hn
    apply (fin e he d).subset
    rintro L ⟨hl, ht⟩
    obtain ⟨u,v,w,r,s,t,hu,ho,hL,hq⟩ := projected L hl
    exact ⟨u,v,w,r,s,t,hu,ho,hL,hd (touches e u v r s t)
      (fun i hi => hq i (ht i hi))⟩
  · intro L hl I hI ht
    obtain ⟨j, J, hj, rfl, hJ⟩ := Finset.card_eq_succ.mp hI
    obtain ⟨d, hd, hm⟩ := selectFour61 J hJ X hinj hn
    obtain ⟨u,v,w,r,s,t,hu,ho,_,hq⟩ := projected L hl
    obtain ⟨hx,hy,hz,hw⟩ := hd (touches e u v r s t)
      (fun i hi => hq i (ht i (Finset.mem_insert_of_mem hi)))
    exact hj (hm j (no_fifth d he hu ho hx hy hz hw (hq j (ht j (by simp)))))
