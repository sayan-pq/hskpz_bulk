import AggarwalHuang.SmallSupportDysonCriticalGap25
import AggarwalHuang.SmallSupportDysonAffineGap
import AggarwalHuang.LogSquareTailAllDimensions

/-!
# The coefficient-25 gap estimate at every fixed time and dimension

The critical-time estimate transports exactly under translation and
positive dilation.  On a prescribed compact time interval, its
logarithmic-nineteenth error fits inside the logarithmic-twentieth
allowance.  The probability bound one covers the finitely many
initial dimensions after increasing the prefactor.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Dyson
open scoped ENNReal Topology

noncomputable section

theorem eventually_smallSupport_dysonGap_twentyFive_scaled :
    ∀ᶠ m : ℕ in atTop,∀ t : ℝ,0 < t → ∀ b : ℝ,∀ x : closedChamber (m+1),
      (∀ i,|x.val i-b| ≤ Real.sqrt t/200) →
      dysonMotionMeasure (t/criticalCount m) x
        (spectralGapFailure (m+1) (25*Real.sqrt t/onScaleTime (m+1)^2)
          (Real.sqrt t*(Real.log (criticalCount m))^19/onScaleTime (m+1)^2)) ≤
        ENNReal.ofReal (2*Real.exp (-(1/2:ℝ)*(Real.log (criticalCount m))^2)) := by
  filter_upwards [eventually_smallSupport_dysonCritical_gap_twentyFive] with m hm
  intro t ht b x hx
  let c := Real.sqrt t
  have hc : 0 < c := Real.sqrt_pos.mpr ht
  have hN : 0 < criticalCount m := criticalCount_pos m
  let z : closedChamber (m+1) := ⟨fun i => (x.val i-b)/c,
    fun i j hij => (div_le_div_iff_of_pos_right hc).mpr (sub_le_sub_right (x.property hij) b)⟩
  have hz : ∀ i,|z.val i| ≤ (1/200:ℝ) := by
    intro i
    change |(x.val i-b)/c| ≤ 1/200
    rw [abs_div,abs_of_pos hc]
    apply (div_le_iff₀ hc).mpr
    convert hx i using 1
    ring
  have hSource : shiftDysonChamber b (scaleChamberPoint c hc.le z)=x := by
    apply Subtype.ext
    funext i
    change c*((x.val i-b)/c)+b=x.val i
    field_simp
    ring
  have hTime : c^2*(criticalCount m)⁻¹=t/criticalCount m := by
    dsimp only [c]
    rw [Real.sq_sqrt ht.le,div_eq_mul_inv]
  have hTimePos : 0 < c^2*(criticalCount m)⁻¹ :=
    mul_pos (sq_pos_of_pos hc) (inv_pos.mpr hN)
  rw [show 25*Real.sqrt t/onScaleTime (m+1)^2 = c*(25/onScaleTime (m+1)^2) by dsimp only [c]; ring,
    show Real.sqrt t*(Real.log (criticalCount m))^19/onScaleTime (m+1)^2 =
      c*((Real.log (criticalCount m))^19/onScaleTime (m+1)^2) by dsimp only [c]; ring,
    ← hTime,← hSource,dysonMotionMeasure_spectralGapFailure_shift hTimePos,
    dysonMotionMeasure_spectralGapFailure_scale (inv_pos.mpr hN) hc]
  exact hm z hz

theorem smallSupport_dysonGap_twentyFive_all_dimensions
    {B : ℝ} (hB : 1 ≤ B) :
    ∃ C > (0:ℝ),∀ m : ℕ,∀ t ∈ Icc B⁻¹ B,∀ b : ℝ,∀ x : closedChamber (m+1),
      (∀ i,|x.val i-b| ≤ (1/200:ℝ)/Real.sqrt B) →
      dysonMotionMeasure (t/criticalCount m) x
        (spectralGapFailure (m+1) (25*Real.sqrt t/onScaleTime (m+1)^2)
          ((Real.log (criticalCount m))^20/onScaleTime (m+1)^2)) ≤
        ENNReal.ofReal (C*Real.exp (-(1/2:ℝ)*(Real.log (criticalCount m))^2)) := by
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  let I (m : ℕ) := ℝ × ℝ × closedChamber (m+1)
  let H (m : ℕ) (p : I m) := p.1 ∈ Icc B⁻¹ B ∧
    ∀ i,|p.2.2.val i-p.2.1| ≤ (1/200:ℝ)/Real.sqrt B
  let P (m : ℕ) (p : I m) := dysonMotionMeasure (p.1/criticalCount m) p.2.2
    (spectralGapFailure (m+1) (25*Real.sqrt p.1/onScaleTime (m+1)^2)
      ((Real.log (criticalCount m))^20/onScaleTime (m+1)^2))
  have hP : ∀ m p,H m p → P m p ≤ 1 := by
    intro m p hp
    have ht : 0 < p.1 := (inv_pos.mpr hBpos).trans_le hp.1.1
    haveI : IsProbabilityMeasure (dysonMotionMeasure (p.1/criticalCount m) p.2.2) :=
      dysonMotionMeasure_isProbability (div_pos ht (criticalCount_pos m)) p.2.2
    exact prob_le_one
  have hLogAt : Tendsto (fun m : ℕ => Real.log (criticalCount m)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hTail : ∀ᶠ m : ℕ in atTop,∀ p,H m p → P m p ≤
      ENNReal.ofReal (2*Real.exp (-(1/2:ℝ)*(Real.log ((m:ℝ)+1))^2)) := by
    filter_upwards [eventually_smallSupport_dysonGap_twentyFive_scaled,
      hLogAt.eventually_ge_atTop (Real.sqrt B)] with m hm hLog
    intro p hp
    have ht : 0 < p.1 := (inv_pos.mpr hBpos).trans_le hp.1.1
    have hRoot : (Real.sqrt B)⁻¹ ≤ Real.sqrt p.1 := by
      simpa only [Real.sqrt_inv] using Real.sqrt_le_sqrt hp.1.1
    have hSource : ∀ i,|p.2.2.val i-p.2.1| ≤ Real.sqrt p.1/200 := by
      intro i
      refine (hp.2 i).trans ?_
      have h := mul_le_mul_of_nonneg_left hRoot (by norm_num : (0:ℝ) ≤ 1/200)
      convert h using 1 <;> ring
    have hLogPos : 0 ≤ Real.log (criticalCount m) := (Real.sqrt_nonneg B).trans hLog
    have hError : Real.sqrt p.1*(Real.log (criticalCount m))^19/onScaleTime (m+1)^2 ≤
        (Real.log (criticalCount m))^20/onScaleTime (m+1)^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      rw [show (20:ℕ)=1+19 from rfl,pow_add,pow_one]
      exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hp.1.2).trans hLog) (pow_nonneg hLogPos _)
    have hSmall := hm p.1 ht p.2.1 p.2.2 hSource
    have hSub := spectralGapFailure_mono_threshold (n:=m+1) (R:=25*Real.sqrt p.1/onScaleTime (m+1)^2)
      le_rfl hError
    have h := (measure_mono (μ:=dysonMotionMeasure (p.1/criticalCount m) p.2.2) hSub).trans hSmall
    simpa only [P,criticalCount] using h
  obtain ⟨C,hC,hAll⟩ := exists_all_dimension_logSquare_bound_on_of_eventually P H hP
    (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) < 1/2) hTail
  refine ⟨C,hC,?_⟩
  intro m t ht b x hx
  simpa only [P,criticalCount] using hAll m (t,b,x) ⟨ht,hx⟩

theorem smallSupport_dysonGap_twentyFive_of_intervalWidth
    {B : ℝ} (hB : 1 ≤ B) :
    ∃ C > (0:ℝ),∀ m : ℕ,∀ t ∈ Icc B⁻¹ B,∀ a b : ℝ,a ≤ b →
      b-a ≤ 1/(100*Real.sqrt B) → ∀ x : closedChamber (m+1),(∀ i,x.val i ∈ Icc a b) →
      dysonMotionMeasure (t/criticalCount m) x
        (spectralGapFailure (m+1) (25*Real.sqrt t/onScaleTime (m+1)^2)
          ((Real.log (criticalCount m))^20/onScaleTime (m+1)^2)) ≤
        ENNReal.ofReal (C*Real.exp (-(1/2:ℝ)*(Real.log (criticalCount m))^2)) := by
  obtain ⟨C,hC,hAll⟩ := smallSupport_dysonGap_twentyFive_all_dimensions hB
  refine ⟨C,hC,?_⟩
  intro m t ht a b _hab hWidth x hx
  apply hAll m t ht ((a+b)/2) x
  have hCoeff : 1/(100*Real.sqrt B)=2*((1/200:ℝ)/Real.sqrt B) := by ring
  rw [hCoeff] at hWidth
  intro i
  rw [abs_le]
  have hX := hx i
  constructor <;> nlinarith only [hX.1,hX.2,hWidth]

end
end AggarwalHuang
