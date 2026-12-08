import AggarwalHuang.ThreePointEstimate

/-!
# The parabolic chord in the high-point estimate

Section 6.5 tests the top curve at fraction 1/40000 of the way between
the two selected endpoints. Keeping the bridge length in both terms
of the calculation avoids a loss from independent extrema in (6.24).
-/

namespace AggarwalHuang

open Set SixVertexJams.Brownian

noncomputable section

def highPointFraction : ℝ := 1/40000

def highPointUnitTime : UnitTime :=
  ⟨highPointFraction, by norm_num [highPointFraction], by norm_num [highPointFraction]⟩

private theorem highPoint_gain {x : ℝ} (hx : x ∈ Icc (16:ℝ) 32) :
    (1/170 : ℝ) ≤
      (5/4)*Real.sqrt (highPointFraction*(1-highPointFraction))*Real.sqrt x -
      highPointFraction*(1-highPointFraction)*x^2/Real.sqrt 2 -
      (1-highPointFraction)/100 - 20*highPointFraction := by
  let β := highPointFraction
  have hβ : 0 ≤ β*(1-β) := by norm_num [β, highPointFraction]
  have hβlo : (1/201:ℝ) ≤ Real.sqrt (β*(1-β)) :=
    (Real.le_sqrt (by norm_num) hβ).mpr (by norm_num [β,highPointFraction])
  have hx₀ : 0 ≤ x := (by norm_num : (0:ℝ) ≤ 16).trans hx.1
  have hxlin : (x+24)/10 ≤ Real.sqrt x := by
    apply (Real.le_sqrt (by linarith only [hx.1]) hx₀).mpr
    have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.1) (by linarith only [hx.2] : x-36 ≤ 0)
    nlinarith only [h]
  have hs2 := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)
  have hslo : (7/5:ℝ) ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hβhi : β*(1-β)/Real.sqrt 2 ≤ 1/56000 := (div_le_iff₀ hs2).mpr (by
    dsimp only [β,highPointFraction]
    linarith only [hslo])
  have hPos : 0 ≤ (x+24)/10 := by linarith only [hx.1]
  have hGain := mul_le_mul_of_nonneg_left
    (mul_le_mul hβlo hxlin hPos (Real.sqrt_nonneg _)) (by norm_num : (0:ℝ) ≤ 5/4)
  have hLoss := mul_le_mul_of_nonneg_right hβhi (sq_nonneg x)
  have hLoss' : β*(1-β)*x^2/Real.sqrt 2 ≤ x^2/56000 := by
    have he : β*(1-β)*x^2/Real.sqrt 2 = (β*(1-β)/Real.sqrt 2)*x^2 := by ring
    rw [he]
    exact hLoss.trans_eq (by ring)
  have hx2 : x^2 ≤ 48*x-512 := by
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.1) (sub_nonpos.mpr hx.2)]
  change (1/170 : ℝ) ≤
    (5/4)*Real.sqrt (β*(1-β))*Real.sqrt x - β*(1-β)*x^2/Real.sqrt 2 - (1-β)/100 - 20*β
  dsimp only [β,highPointFraction] at *
  nlinarith only [hGain, hLoss', hx2, hx.2]

/-- The chord and any normalized top fluctuation of at least
(5/4) times its spectral scale place the top curve above the TOP
threshold by a fixed fraction of the mesoscopic height scale. -/
theorem highPoint_chord_lower_bound {k : ℕ} (hk : 0 < k) {a b u v : ℝ}
    (h₁ : 16*onScaleTime k ≤ b-a) (h₂ : b-a ≤ 32*onScaleTime k)
    (hu : parabolicHeight a - onScaleTime k^2/100 ≤ u)
    (hv : parabolicHeight b - 20*onScaleTime k^2 ≤ v) :
    let r := onScaleTime k
    let β := highPointFraction
    let t := (1-β)*a+β*b
    parabolicHeight t+r^2/170 ≤
      unitChord u v highPointUnitTime +
        Real.sqrt (b-a) * ((5/4)*Real.sqrt (β*(1-β))*Real.sqrt (k:ℝ)) := by
  intro r β t
  have hr : 0 < r := onScaleTime_pos hk
  let x := (b-a)/r
  have hx : x ∈ Icc (16:ℝ) 32 := ⟨(le_div_iff₀ hr).mpr h₁,(div_le_iff₀ hr).mpr h₂⟩
  have hx₀ : 0 ≤ x := (by norm_num : (0:ℝ) ≤ 16).trans hx.1
  have hK : (k:ℝ) = r^3 := (onScaleTime_cube k).symm
  have hxEq : b-a = r*x := by
    dsimp only [x]
    rw [mul_comm, div_mul_cancel₀ _ hr.ne']
  have hs : Real.sqrt (b-a) * Real.sqrt (k:ℝ) = r^2 * Real.sqrt x := by
    rw [hxEq,hK]
    calc
      _ = (Real.sqrt r * Real.sqrt (r^3))*Real.sqrt x := by rw [Real.sqrt_mul hr.le]; ring
      _ = _ := by
        rw [← Real.sqrt_mul hr.le, show r*r^3 = (r^2)^2 by ring, Real.sqrt_sq (sq_nonneg _)]
  have hP : (1-β)*parabolicHeight a + β*parabolicHeight b =
      parabolicHeight t - β*(1-β)*(b-a)^2/Real.sqrt 2 := by
    dsimp only [t, parabolicHeight]
    ring
  have hChord : (1-β)*(parabolicHeight a-r^2/100) + β*(parabolicHeight b-20*r^2) ≤
      unitChord u v highPointUnitTime := by
    rw [unitChord_apply]
    change _ ≤ u+(v-u)*β
    have hu' := mul_le_mul_of_nonneg_left hu (by norm_num [β,highPointFraction] : 0 ≤ 1-β)
    have hv' := mul_le_mul_of_nonneg_left hv (by norm_num [β,highPointFraction] : 0 ≤ β)
    linarith only [hu',hv']
  have hGain := mul_le_mul_of_nonneg_right (highPoint_gain hx) (sq_nonneg r)
  change (1/170:ℝ)*r^2 ≤
    ((5/4)*Real.sqrt (β*(1-β))*Real.sqrt x - β*(1-β)*x^2/Real.sqrt 2 -
      (1-β)/100 - 20*β)*r^2 at hGain
  have hTerm : Real.sqrt (b-a)*((5/4)*Real.sqrt (β*(1-β))*Real.sqrt (k:ℝ)) =
      ((5/4)*Real.sqrt (β*(1-β))*Real.sqrt x)*r^2 := by
    linear_combination ((5/4)*Real.sqrt (β*(1-β))) * hs
  rw [hTerm]
  rw [hxEq] at hP
  have hChord' : parabolicHeight t -
      (β*(1-β)*x^2/Real.sqrt 2 + (1-β)/100 + 20*β)*r^2 ≤
      unitChord u v highPointUnitTime := by
    convert hChord using 1
    rw [show (1-β)*(parabolicHeight a-r^2/100) + β*(parabolicHeight b-20*r^2) =
      (1-β)*parabolicHeight a + β*parabolicHeight b - ((1-β)/100+20*β)*r^2 by ring,
      hP]
    ring
  linear_combination hGain + hChord' 

end

end AggarwalHuang
