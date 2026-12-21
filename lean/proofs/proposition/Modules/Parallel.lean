/- DA19 proof by chloechewx, CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
https://github.com/lean4human/L4H-20261216-095823-DA19-DisjointUnitBallsQuadraticFreeTangents/blob/035867dcb8b71910c8e920308e600652b3d4002c/lean/proofs/proposition/Modules/Parallel.lean
Reused in DA18 with only this credit added.
-/

import Parabola

noncomputable def Parallel61.graph (m k z : ℝ) : Set Point61 :=
  Set.range (fun t : ℝ => (t, m*t + k, z))

theorem Parallel61.isLine (m k z : ℝ) : line61 (Parallel61.graph m k z) := by
  refine ⟨(0,k,z), (1,m,0), ?_, ?_⟩
  · intro h
    have : (1 : ℝ) = 0 := congrArg Prod.fst h
    exact one_ne_zero this
  · unfold Parallel61.graph
    apply congrArg Set.range
    funext t
    change (t, m*t+k, z) = ((0:ℝ) + t*1, k+t*m, z+t*0)
    simp [add_comm, mul_comm]

-- Split the squared distance into terms along and across the projected line.
theorem Parallel61.inBall {m k z d x y t : ℝ}
    (hz : (1+m^2) * (z^2 - 1) = -d^2) :
    (t, m*t+k, z) ∈ ball61 (x,y,0) ↔
      ((1+m^2)*t - (x + m*(y-k)))^2 + ((y-m*x-k)^2 - d^2) ≤ 0 := by
  change (t-x)^2 + (m*t+k-y)^2 + (z-0)^2 ≤ 1 ↔ _
  have h : 0 < 1+m^2 := by positivity
  rw [← sub_nonpos, ← mul_le_mul_iff_right₀ h, mul_zero]
  have eq : (1+m^2)*((t-x)^2 + (m*t+k-y)^2 + (z-0)^2 - 1) =
      ((1+m^2)*t - (x + m*(y-k)))^2 + ((y-m*x-k)^2 - d^2) := by
    linear_combination hz
  rw [eq]

theorem Parallel61.touch {m k z d x y : ℝ}
    (hz : (1+m^2) * (z^2 - 1) = -d^2)
    (hxy : (y-m*x-k)^2 - d^2 = 0) :
    tangent61 (x,y,0) (Parallel61.graph m k z) := by
  let t := (x + m*(y-k))/(1+m^2)
  have hp : 0 < 1+m^2 := by positivity
  have ht : (1+m^2)*t = x + m*(y-k) := by
    exact mul_div_cancel₀ _ hp.ne'
  refine ⟨(t, m*t+k, z), ⟨⟨t, rfl⟩, ?_⟩, ?_⟩
  · rw [Parallel61.inBall hz, hxy, ht]
    simp
  · rintro p ⟨⟨s, rfl⟩, hs⟩
    rw [Parallel61.inBall hz, hxy, add_zero] at hs
    have hsq := (le_antisymm hs (sq_nonneg _))
    have heq := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have : s = t := mul_left_cancel₀ hp.ne' (heq.trans ht.symm)
    rw [this]

theorem Parallel61.miss {m k z d x y : ℝ}
    (hz : (1+m^2) * (z^2 - 1) = -d^2)
    (hxy : 0 < (y-m*x-k)^2 - d^2) :
    Disjoint (Parallel61.graph m k z) (ball61 (x,y,0)) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨s, rfl⟩ hs
  rw [Parallel61.inBall hz] at hs
  exact (not_le.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) hxy)) hs

theorem Parallel61.adjacent {i a : ℕ} (h₁ : i ≠ a) (h₂ : i ≠ a+1) :
    0 < ((i:ℝ) - a) * ((i:ℝ) - (a+1 : ℕ)) := by
  rcases (show i < a ∨ a + 1 < i by omega) with h | h
  · have h' : i < a+1 := by omega
    exact mul_pos_of_neg_of_neg (sub_neg.mpr (by exact_mod_cast h))
      (sub_neg.mpr (by exact_mod_cast h'))
  · have h' : a < i := by omega
    exact mul_pos (sub_pos.mpr (by exact_mod_cast h')) (sub_pos.mpr (by exact_mod_cast h))

theorem Parallel61.height (m d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    ∃ z : ℝ, (1+m^2) * (z^2 - 1) = -d^2 := by
  have hp : 0 < 1+m^2 := by positivity
  have hl : 0 ≤ 1 - d^2 / (1+m^2) := by
    rw [sub_nonneg, div_le_iff₀ hp]
    nlinarith [sq_nonneg m]
  refine ⟨Real.sqrt (1 - d^2 / (1+m^2)), ?_⟩
  rw [Real.sq_sqrt hl]
  field_simp
  ring

-- The projection takes each of two values twice at the selected indices.
theorem parallel61 {n a b : ℕ} {e : ℝ} (hn : 0 < n) (he : e = 1 / (9 * (n : ℝ)^2))
    (hab : a + 1 < b) (hb : b + 1 < n) :
    ∃ L, line61 L ∧
      (∀ i : ℕ, i ∈ ({a, a + 1, b, b + 1} : Finset ℕ) → tangent61 (C e i) L) ∧
      (∀ i : ℕ, i ∉ ({a, a + 1, b, b + 1} : Finset ℕ) → Disjoint L (ball61 (C e i))) := by
  let m : ℝ := 3 * e * (a+b+1 : ℝ)
  let k : ℝ := -9 * e * (a*(b+1 : ℝ)+(a+1 : ℝ)*b) / 2
  let d : ℝ := 9 * e * ((b : ℝ)-a) / 2
  have hepos : 0 < e := by rw [he]; positivity
  have hab' : (a:ℝ) < b := by exact_mod_cast (show a < b by omega)
  have hd : 0 ≤ d := by
    have : 0 < (b:ℝ) - a := sub_pos.mpr hab'
    unfold d
    positivity
  have hd' : d ≤ 1 := by
    have hh : (b:ℝ) + 1 < n := by exact_mod_cast hb
    have ha : (0:ℝ) ≤ a := by positivity
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    unfold d
    rw [he]
    field_simp
    nlinarith
  obtain ⟨z, hz⟩ := Parallel61.height m d hd hd'
  have factor (i : ℕ) :
      (e * (3 * (i:ℝ))^2 - m*(3*i) - k)^2 - d^2 =
      (9 * e)^2 * (((i:ℝ)-a) * ((i:ℝ)-(a+1 : ℕ))) *
        (((i:ℝ)-b) * ((i:ℝ)-(b+1 : ℕ))) := by
    unfold m k d
    push_cast
    ring
  refine ⟨_, Parallel61.isLine m k z, ?_, ?_⟩
  · intro i hi
    apply Parallel61.touch hz
    rw [factor]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp
  · intro i hi
    apply Parallel61.miss hz
    rw [factor]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact mul_pos (mul_pos (by positivity) (Parallel61.adjacent hi.1 hi.2.1))
      (Parallel61.adjacent hi.2.2.1 hi.2.2.2)
