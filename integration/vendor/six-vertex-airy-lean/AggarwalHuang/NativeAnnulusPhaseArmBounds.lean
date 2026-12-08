import AggarwalHuang.NativeAnnulusPhaseAggregation

/-! # Signed parameter and phase bounds on the actual native annulus arms -/
namespace AggarwalHuang
open Set
noncomputable section

theorem nativeClosedAnnulusArm_parameter_bounds {r s : ℝ} (hr : 0 < r) (f : Bool)
    (hs : s ∈ nativeClosedAnnulusArm r f) :
    0 < (if f then (1:ℝ) else -1)*s ∧ r ≤ |s| ∧ |s| ≤ 10*r := by
  cases f
  · change -(10*r) ≤ s ∧ s ≤ -r at hs
    have hsNeg : s < 0 := by linarith only [hs.2,hr]
    simp only [Bool.false_eq_true,↓reduceIte,neg_one_mul,abs_of_neg hsNeg]
    exact ⟨neg_pos.mpr hsNeg,by linarith only [hs.2],by linarith only [hs.1]⟩
  · change r ≤ s ∧ s ≤ 10*r at hs
    have hsPos : 0 < s := hr.trans_le hs.1
    simpa only [↓reduceIte,one_mul,abs_of_pos hsPos] using And.intro hsPos hs

theorem morseSignedOpenInterval_parameter_bounds {R s : ℝ} (f : Bool)
    (hs : s ∈ morseSignedOpenInterval R f) :
    0 < (if f then (1:ℝ) else -1)*s ∧ |s| ≤ R := by
  cases f
  · change -R < s ∧ s < 0 at hs
    simp only [Bool.false_eq_true,↓reduceIte,neg_one_mul,abs_of_neg hs.2]
    exact ⟨neg_pos.mpr hs.2,by linarith only [hs.1]⟩
  · change 0 < s ∧ s < R at hs
    simpa only [↓reduceIte,one_mul,abs_of_pos hs.1] using And.intro hs.1 hs.2.le

end
end AggarwalHuang
