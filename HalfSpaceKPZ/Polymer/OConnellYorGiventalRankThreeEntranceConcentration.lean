module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankThreeEntranceEnergy
import HalfSpaceKPZ.Polymer.ACQSquareMomentBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # A uniform Laplace bound for the rank-three entrance branch -/

noncomputable section
public section

open Filter MeasureTheory Real Set Metric
open scoped Topology

namespace HalfSpaceKPZ.Polymer

abbrev OYRankThreeHiddenOffsets := ℝ × ℝ × ℝ

theorem integrable_exp_rankThreeEntranceEnergy {b : ℝ} (hb : 0 < b) :
    Integrable (fun p : OYRankThreeHiddenOffsets ↦ exp (-b*oyRankThreeEntranceEnergy 0 p)) := by
  let f (x : ℝ) := exp (-(b/3)*|x|)
  have hf : Integrable f := by
    simpa only [pow_zero,one_mul] using integrable_one_add_abs_pow_mul_exp_neg_abs 0 (div_pos hb (by norm_num : (0:ℝ)<3))
  have hF : Integrable (fun p : OYRankThreeHiddenOffsets ↦ f p.1*(f p.2.1*f p.2.2)) := by
    exact hf.mul_prod (hf.mul_prod hf)
  refine hF.mono' ?_ (ae_of_all _ fun p ↦ ?_)
  · exact (continuous_exp.comp (continuous_const.mul (continuous_oyRankThreeEntranceEnergy.comp
      (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
  rw [Real.norm_eq_abs,abs_of_nonneg (exp_pos _).le]
  simp only [f,← exp_add,exp_le_exp]
  have hNorm := norm_le_oyRankThreeEntranceEnergy p
  have ha : |p.1| ≤ ‖p‖ := by simp only [Prod.norm_def,Real.norm_eq_abs]; exact le_max_left _ _
  have hs : |p.2.1| ≤ ‖p‖ := by simp only [Prod.norm_def,Real.norm_eq_abs]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hz : |p.2.2| ≤ ‖p‖ := by simp only [Prod.norm_def,Real.norm_eq_abs]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hSum : |p.1|+|p.2.1|+|p.2.2| ≤ 3*oyRankThreeEntranceEnergy 0 p := by linarith
  nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hSum)]

set_option maxHeartbeats 750000 in
/-- Uniformly for upper rows sufficiently near their deterministic
entrance scale, the normalized rank-three triangle weight concentrates
exponentially on every neighborhood of the centered hidden row. -/
theorem exists_oyRankThreeEntranceLaplaceBound (ε : ℝ) (hε : 0 < ε) :
    ∃ η C κ : ℝ, 0 < η ∧ 0 < C ∧ 0 < κ ∧
      ∀ t : ℝ, t ∈ Ioo 0 1 → ∀ δ : Fin 3 → ℝ, ‖δ‖ ≤ η →
        let w (p : OYRankThreeHiddenOffsets) := exp (-(oyRankThreeEntranceEnergy δ p)/t)
        Integrable w ∧ 0 < (∫ p, w p) ∧
          (∫ p in {p : OYRankThreeHiddenOffsets | ε ≤ ‖p‖}, w p)/(∫ p, w p) ≤ C*exp (-κ/t) := by
  obtain ⟨g,hg,hGap⟩ := exists_gap_oyRankThreeEntranceEnergy ε hε
  let u := 8+g/4
  let v := 8+g/2
  let κ := v-u
  have hvu : 0 < κ := by dsimp [κ,u,v]; linarith
  have hBelow : ∀ᶠ a : ℝ in 𝓝 0, v < exp (-a)*(8+g) := by
    have hc : Continuous (fun a : ℝ ↦ exp (-a)*(8+g)) := by fun_prop
    apply (isOpen_lt continuous_const hc).mem_nhds
    change v < exp (-(0:ℝ))*(8+g)
    simp only [neg_zero,exp_zero,one_mul,v]
    linarith
  obtain ⟨r,hr,hLow⟩ := Metric.mem_nhds_iff.mp hBelow
  have hAbove : ∀ᶠ q : (Fin 3 → ℝ) × OYRankThreeHiddenOffsets in 𝓝 0, oyRankThreeEntranceEnergy q.1 q.2 < u := by
    apply (isOpen_lt continuous_oyRankThreeEntranceEnergy continuous_const).mem_nhds
    change oyRankThreeEntranceEnergy 0 0 < u
    rw [oyRankThreeEntranceEnergy_zero]
    dsimp [u]
    linarith
  obtain ⟨s,hs,hHigh⟩ := Metric.mem_nhds_iff.mp hAbove
  let η := min r s/2
  have hη : 0 < η := half_pos (lt_min hr hs)
  have hηr : η < r := (half_lt_self (lt_min hr hs)).trans_le (min_le_left _ _)
  have hηs : η < s := (half_lt_self (lt_min hr hs)).trans_le (min_le_right _ _)
  have hL : v ≤ exp (-η)*(8+g) := (hLow (show η ∈ ball (0:ℝ) r by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hη]
    exact hηr)).le
  let B := ball (0:OYRankThreeHiddenOffsets) (s/2)
  have mB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hBpos : 0 < (volume : Measure OYRankThreeHiddenOffsets).real B := by
    have hp : (volume : Measure OYRankThreeHiddenOffsets) B ≠ 0 := (Metric.measure_ball_pos _ _ (half_pos hs)).ne'
    have hf : (volume : Measure OYRankThreeHiddenOffsets) B ≠ ⊤ := measure_ball_lt_top.ne
    exact ENNReal.toReal_pos hp hf
  let c := exp (-η)
  let F (p : OYRankThreeHiddenOffsets) := exp (-c*oyRankThreeEntranceEnergy 0 p)
  have hF : Integrable F := integrable_exp_rankThreeEntranceEnergy (exp_pos _)
  have hFpos : 0 < ∫ p, F p := by
    rw [integral_pos_iff_support_of_nonneg (fun p ↦ (exp_pos _).le) hF]
    have hSupp : Function.support F = univ := by
      exact eq_univ_of_forall fun p ↦ (exp_pos _).ne'
    rw [hSupp]
    exact (Metric.measure_ball_pos (volume : Measure OYRankThreeHiddenOffsets) 0 (half_pos hs)).trans_le
      (measure_mono (subset_univ B))
  let C := (∫ p, F p)*exp v / (volume : Measure OYRankThreeHiddenOffsets).real B
  have hC : 0 < C := div_pos (mul_pos hFpos (exp_pos _)) hBpos
  refine ⟨η,C,κ,hη,hC,hvu,?_⟩
  intro t ht δ hδ
  let w (p : OYRankThreeHiddenOffsets) := exp (-(oyRankThreeEntranceEnergy δ p)/t)
  let A : Set OYRankThreeHiddenOffsets := {p | ε ≤ ‖p‖}
  have mA : MeasurableSet A := measurableSet_le measurable_const continuous_norm.measurable
  have hBounds (p : OYRankThreeHiddenOffsets) : c*oyRankThreeEntranceEnergy 0 p ≤ oyRankThreeEntranceEnergy δ p :=
    (oyRankThreeEntranceEnergy_bounds δ hη.le (fun i ↦ (norm_le_pi_norm δ i).trans hδ) p).1
  have hw (p : OYRankThreeHiddenOffsets) : 0 ≤ w p := (exp_pos _).le
  have hwi : Integrable w := by
    apply (integrable_exp_rankThreeEntranceEnergy (div_pos (exp_pos (-η)) ht.1)).mono'
    · exact (continuous_exp.comp ((continuous_oyRankThreeEntranceEnergy.comp
        (continuous_const.prodMk continuous_id)).neg.div_const t)).aestronglyMeasurable
    · refine ae_of_all _ fun p ↦ ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (hw p)]
      change exp (-(oyRankThreeEntranceEnergy δ p)/t) ≤ exp (-(c/t)*oyRankThreeEntranceEnergy 0 p)
      apply exp_le_exp.mpr
      rw [show -(c/t)*oyRankThreeEntranceEnergy 0 p = -(c*oyRankThreeEntranceEnergy 0 p)/t by ring]
      exact div_le_div_of_nonneg_right (neg_le_neg (hBounds p)) ht.1.le
  have hNear (p : OYRankThreeHiddenOffsets) (hp : p ∈ B) : exp (-u/t) ≤ w p := by
    have hp' : ‖p‖ < s := (show ‖p‖ < s/2 by simpa only [B,mem_ball,dist_zero_right] using hp).trans (half_lt_self hs)
    have hball : (δ,p) ∈ ball (0:(Fin 3 → ℝ) × OYRankThreeHiddenOffsets) s := by
      rw [mem_ball,dist_zero_right,Prod.norm_def]
      exact max_lt (hδ.trans_lt hηs) hp'
    have hpE : oyRankThreeEntranceEnergy δ p < u := hHigh hball
    exact exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hpE.le) ht.1.le)
  have hDenom : (volume : Measure OYRankThreeHiddenOffsets).real B*exp (-u/t) ≤ ∫ p, w p := by
    have hFin : (volume : Measure OYRankThreeHiddenOffsets) B ≠ ⊤ := measure_ball_lt_top.ne
    have hConst : IntegrableOn (fun _ : OYRankThreeHiddenOffsets ↦ exp (-u/t)) B := integrableOn_const hFin (by finiteness)
    calc
      _ = ∫ p in B, exp (-u/t) := by simp only [setIntegral_const,smul_eq_mul]
      _ ≤ ∫ p in B, w p := setIntegral_mono_on hConst hwi.integrableOn mB hNear
      _ ≤ _ := setIntegral_le_integral hwi (ae_of_all _ hw)
  have hDenomPos : 0 < ∫ p, w p := (mul_pos hBpos (exp_pos _)).trans_le hDenom
  have hTail (p : OYRankThreeHiddenOffsets) (hp : p ∈ A) : w p ≤ exp (-v*(1/t-1))*F p := by
    have hG : v ≤ oyRankThreeEntranceEnergy δ p := hL.trans <|
      (mul_le_mul_of_nonneg_left (hGap p hp) (exp_pos _).le).trans (hBounds p)
    have hInv : 0 ≤ 1/t-1 := sub_nonneg.mpr ((le_div_iff₀ ht.1).mpr (by simpa using ht.2.le))
    change exp (-(oyRankThreeEntranceEnergy δ p)/t) ≤ exp (-v*(1/t-1))*exp (-c*oyRankThreeEntranceEnergy 0 p)
    rw [← exp_add]
    apply exp_le_exp.mpr
    rw [show -(oyRankThreeEntranceEnergy δ p)/t =
      -(oyRankThreeEntranceEnergy δ p)*(1/t-1)-oyRankThreeEntranceEnergy δ p by ring]
    nlinarith only [mul_le_mul_of_nonneg_right hG hInv,hBounds p]
  have hNum : (∫ p in A, w p) ≤ exp (-v*(1/t-1))*∫ p, F p := by
    calc
      _ ≤ ∫ p in A, exp (-v*(1/t-1))*F p := setIntegral_mono_on hwi.integrableOn
        (hF.const_mul _).integrableOn mA hTail
      _ ≤ ∫ p, exp (-v*(1/t-1))*F p := setIntegral_le_integral (hF.const_mul _)
        (ae_of_all _ fun p ↦ (mul_pos (exp_pos _) (exp_pos _)).le)
      _ = _ := integral_const_mul _ _
  refine ⟨hwi,hDenomPos,?_⟩
  have hCden : 0 < (volume : Measure OYRankThreeHiddenOffsets).real B*exp (-u/t) := mul_pos hBpos (exp_pos _)
  calc
    _ ≤ (exp (-v*(1/t-1))*∫ p, F p)/((volume : Measure OYRankThreeHiddenOffsets).real B*exp (-u/t)) :=
      div_le_div₀ (mul_pos (exp_pos _) hFpos).le hNum hCden hDenom
    _ = C*(exp (-v/t)/exp (-u/t)) := by
      rw [show -v*(1/t-1) = v+(-v/t) by ring,exp_add]
      unfold C
      field_simp
    _ = _ := by
      rw [show exp (-v/t)/exp (-u/t) = exp (-κ/t) by
        rw [← exp_sub]
        congr 1
        dsimp [κ]
        ring]

end HalfSpaceKPZ.Polymer
