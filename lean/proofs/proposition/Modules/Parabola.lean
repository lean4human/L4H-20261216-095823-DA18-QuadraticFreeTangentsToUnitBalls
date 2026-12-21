/- DA19 proof by chloechewx, CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
https://github.com/lean4human/L4H-20261216-095823-DA19-DisjointUnitBallsQuadraticFreeTangents/blob/035867dcb8b71910c8e920308e600652b3d4002c/lean/proofs/proposition/Modules/Parabola.lean
Reused in DA18 with only this credit added.
-/

import Mathlib
import Target

noncomputable def C (e : ℝ) (i : ℕ) : Point61 :=
  (3 * i, e * (3 * i)^2, 0)
