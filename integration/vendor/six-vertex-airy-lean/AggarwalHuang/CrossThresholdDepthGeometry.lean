import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Edge-depth geometry outside a local count-variance window
-/

namespace AggarwalHuang

open Set

/-- Across a threshold, the complement of its half-depth local rectangle
has total edge depth at most five times the observation separation. -/
theorem crossThreshold_depth_sum_le_five_distance {E s y z : ℝ}
    (hy : s<y) (hz : z≤s) (hNot : (y,z)∉
      Ioc s (s+(E-s)/2) ×ˢ Ioc (s-(E-s)/2) s) :
    (E-y)+(E-z)≤5*|z-y| := by
  have hDistance : (E-s)/2≤y-z := by
    by_cases hY : y≤s+(E-s)/2
    · have hZ : z≤s-(E-s)/2 := by
        by_contra hZ
        exact hNot ⟨⟨hy,hY⟩,⟨lt_of_not_ge hZ,hz⟩⟩
      linarith only [hZ,hy]
    · linarith only [lt_of_not_ge hY,hz]
  rw [abs_of_neg (by linarith only [hy,hz] : z-y<0)]
  linarith only [hy,hDistance]

end AggarwalHuang
