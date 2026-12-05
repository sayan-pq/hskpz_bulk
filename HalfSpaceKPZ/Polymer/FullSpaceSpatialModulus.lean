module

public import HalfSpaceKPZ.Polymer.FullSpaceStationaryRetention
public import HalfSpaceKPZ.Polymer.DyadicPathTightness

/-! # Spatial increment tails for the full-space narrow-wedge SHE -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The scaled narrow-wedge height at a fixed duration, with spatial scale
(t^{2/3}) and free-energy scale (t^{1/3}). -/
@[expose] def fullSHEFixedTimeSpatialHeight {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (u : ℝ) (ω : NoiseTests → ℝ) : ℝ :=
  let S := t^(1/3:ℝ)
  (log (F.kernel ⟨((0,0),(S^2*u,t)),mem_univ _,mem_univ _,ht⟩ ω)+t/24)/S

/-- At any two macroscopic spatial positions in a fixed compact interval, the
narrow-wedge increment obeys an estimate with an exponentially unlikely
localization error and a Gaussian increment error. -/
theorem exists_fullSHESpatialHeight_increment_exp_bound_of_crossoverLaw
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {t : ℝ} (ht : 0 < t), 4 ≤ (t/2)^(1/3:ℝ) →
      ∀ x y R m r : ℝ, x < y → 0 ≤ R → |x| ≤ R → |y| ≤ R → 64*(R+1) ≤ m → 0 ≤ r →
      whiteNoiseLaw {ω | m*(y-x)+r+2*exp (-(m^2/8)) <
        |fullSHEFixedTimeSpatialHeight ht F y ω-fullSHEFixedTimeSpatialHeight ht F x ω|} ≤
      ENNReal.ofReal (C*exp (-c*m)+2*exp (-r^2/(2*(y-x)))) := by
  obtain ⟨C,c,hC,hc,hR⟩ := exists_fullStationarySHE_rightRetention_of_crossoverLaw F mF hLaw
  obtain ⟨D⟩ := nonempty_continuousSHEVersion_dirichlet
  refine ⟨2*C,c,by positivity,hc,?_⟩
  intro t ht ht₀ x y R m r hxy hR₀ hx hy hm hr
  let S := t^(1/3:ℝ)
  have hS : 0 < S := rpow_pos_of_pos ht _
  have hS₁ : 1 ≤ S := by
    have h := rpow_le_rpow (show 0 ≤ t/2 by positivity) (show t/2 ≤ t by linarith)
      (show 0 ≤ (1/3:ℝ) by norm_num)
    linarith
  let X := S^2*x
  let Y := S^2*y
  let θ := m/S
  let Q := exp (-(m^2/8)*S)
  let q := 1-Q
  have hm₆₄ : 64 ≤ m := by linarith
  have hm₀ : 0 < m := by linarith
  have hQ : Q ≤ 1/2 := by
    have hA : 2 ≤ (m^2/8)*S := by
      have he : 2 ≤ m^2/8 := by nlinarith
      exact he.trans (le_mul_of_one_le_right (by positivity) hS₁)
    calc
      Q ≤ exp (-1) := exp_le_exp.mpr (by nlinarith)
      _ ≤ 1/2 := by
        rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
        norm_num
        linarith [add_one_le_exp (1:ℝ)]
  have hq : 0 < q := by unfold q; linarith
  obtain ⟨Rneg,mNeg,_,_⟩ := (nonempty_continuousSHEVersion_robin (-θ)).some.exists_jointlyMeasurable
  obtain ⟨Rpos,mPos,_,_⟩ := (nonempty_continuousSHEVersion_robin θ).some.exists_jointlyMeasurable
  have hXY : X < Y := mul_lt_mul_of_pos_left hxy (sq_pos_of_pos hS)
  have hX : |X| ≤ R*S^2 := by
    unfold X
    rw [abs_mul,abs_of_nonneg (sq_nonneg S),mul_comm R]
    exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
  have hY : |-Y| ≤ R*S^2 := by
    unfold Y
    rw [abs_neg,abs_mul,abs_of_nonneg (sq_nonneg S),mul_comm R]
    exact mul_le_mul_of_nonneg_left hy (sq_nonneg _)
  let K (z : ℝ) := F.kernel ⟨((0,0),(z,t)),mem_univ _,mem_univ _,ht⟩
  have hA := measure_fullSHE_abs_logSpatialIncrement_gt_le ht hXY D F mF
    (mul_nonneg hS.le hr) hq Rneg Rpos mNeg mPos
  dsimp only at hA
  rw [measure_fullStationarySHE_leftRetention_eq_right ht F mF θ Y q] at hA
  have hB := hA.trans (add_le_add
    (add_le_add (hR ht ht₀ X R m hR₀ hX hm) (hR ht ht₀ (-Y) R m hR₀ hY hm)) le_rfl)
  have hGauss : -(S*r)^2/(2*(Y-X)) = -r^2/(2*(y-x)) := by
    have hE : Y-X = S^2*(y-x) := by unfold X Y; ring
    rw [hE]
    field_simp [hS.ne',(sub_pos.mpr hxy).ne']
  rw [hGauss] at hB
  have hLog : -log q ≤ 2*exp (-(m^2/8))*S := by
    have h₀ := log_le_sub_one_of_pos (inv_pos.mpr hq)
    rw [log_inv] at h₀
    refine h₀.trans ?_
    rw [show q⁻¹-1 = (1-q)/q by field_simp]
    apply (div_le_iff₀ hq).2
    have hQ' : Q ≤ exp (-(m^2/8)) := by
      unfold Q
      rw [exp_le_exp]
      have h := mul_le_mul_of_nonneg_left hS₁ (show 0 ≤ m^2/8 by positivity)
      nlinarith
    have hOne : 1 ≤ 2*S*q := by
      have h' : 1/2 ≤ q := by unfold q; linarith
      calc
        _ = 2*1*(1/2:ℝ) := by norm_num
        _ ≤ _ := by gcongr
    calc
      1-q = Q := by unfold q; ring
      _ ≤ exp (-(m^2/8)) := hQ'
      _ ≤ exp (-(m^2/8))*(2*S*q) := le_mul_of_one_le_right (exp_nonneg _) hOne
      _ = _ := by ring
  refine (measure_mono (t := {ω | θ*(Y-X)+S*r-log q < |log (K Y ω)-log (K X ω)|}) ?_).trans ?_
  · intro ω h
    change _ < |(log (K Y ω)+t/24)/S-(log (K X ω)+t/24)/S| at h
    rw [← sub_div,show log (K Y ω)+t/24-(log (K X ω)+t/24) =
      log (K Y ω)-log (K X ω) by ring,abs_div,abs_of_pos hS] at h
    have hL := (lt_div_iff₀ hS).mp h
    have he : θ*(Y-X) = S*(m*(y-x)) := by
      unfold θ Y X
      field_simp [hS.ne']
    have h' : θ*(Y-X)+S*r-log q ≤ (m*(y-x)+r+2*exp (-(m^2/8)))*S := by
      rw [he]
      nlinarith
    exact h'.trans_lt hL
  · refine hB.trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

end HalfSpaceKPZ.Polymer
