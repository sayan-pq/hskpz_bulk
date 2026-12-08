import AggarwalHuang.DysonPairDescentGeometry
import AggarwalHuang.VerticalGraphPole

/-!
# The bounded piecewise-linear descent path as a vertical graph
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory
open scoped Topology Interval

noncomputable section

def dysonPairDescentRealVelocity (a : ℝ) : ℝ :=
  if a<(-1/8:ℝ) then 0 else if a<0 then -1/2 else if a<(1/8:ℝ) then 1/2 else 0

private theorem pairDescentReal_negative {u v a : ℝ} (ha : a∈Icc (-1/8:ℝ) 0) :
    dysonPairDescentReal u v a=u+(-a-v)/2 := by
  rw [dysonPairDescentReal,abs_of_nonpos ha.2,min_eq_left (by linarith only [ha.1])]
private theorem pairDescentReal_positive {u v a : ℝ} (ha : a∈Icc (0:ℝ) (1/8)) :
    dysonPairDescentReal u v a=u+(a-v)/2 := by
  rw [dysonPairDescentReal,abs_of_nonneg ha.1,min_eq_left ha.2]

theorem hasDerivWithinAt_dysonPairDescentReal (u v a : ℝ) :
    HasDerivWithinAt (dysonPairDescentReal u v) (dysonPairDescentRealVelocity a) (Ioi a) a := by
  unfold dysonPairDescentRealVelocity
  split_ifs with hNeg hZero hPos
  · have hConst (q : ℝ) (hq : q≤(-1/8:ℝ)) : dysonPairDescentReal u v q=u+1/16-v/2 :=
      dysonPairDescentReal_eq_constant (by rw [abs_of_nonpos (by linarith : q≤0)]; linarith only [hq])
    apply (hasDerivAt_const a (u+1/16-v/2)).hasDerivWithinAt.congr_of_eventuallyEq
    · exact (Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hNeg)).mono
        (fun q hq => hConst q (show q<(-1/8:ℝ) from hq).le)
    · exact hConst a hNeg.le
  · have hD : HasDerivAt (fun q : ℝ => u+(-q-v)/2) (-1/2) a := by
      have h := ((((hasDerivAt_id a).neg).sub_const v).div_const 2).const_add u
      simpa only [id_eq,Pi.neg_apply] using h
    apply hD.hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hZero),
        self_mem_nhdsWithin] with q hq hqa
      exact pairDescentReal_negative ⟨(le_of_not_gt hNeg).trans (show a<q from hqa).le,(show q<0 from hq).le⟩
    · exact pairDescentReal_negative ⟨le_of_not_gt hNeg,hZero.le⟩
  · have hD : HasDerivAt (fun q : ℝ => u+(q-v)/2) (1/2) a := by
      have h := (((hasDerivAt_id a).sub_const v).div_const 2).const_add u
      simpa only [id_eq,Pi.neg_apply] using h
    apply hD.hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hPos),
        self_mem_nhdsWithin] with q hq hqa
      exact pairDescentReal_positive ⟨(le_of_not_gt hZero).trans (show a<q from hqa).le,(show q<1/8 from hq).le⟩
    · exact pairDescentReal_positive ⟨le_of_not_gt hZero,hPos.le⟩
  · have hConst (q : ℝ) (hq : (1/8:ℝ)≤q) : dysonPairDescentReal u v q=u+1/16-v/2 :=
      dysonPairDescentReal_eq_constant (by rw [abs_of_nonneg (by linarith : 0≤q)]; exact hq)
    apply (hasDerivAt_const a (u+1/16-v/2)).hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact hConst q ((le_of_not_gt hPos).trans (show a<q from hq).le)
    · exact hConst a (le_of_not_gt hPos)

theorem abs_dysonPairDescentRealVelocity_le (a : ℝ) : |dysonPairDescentRealVelocity a|≤(1/2:ℝ) := by
  unfold dysonPairDescentRealVelocity
  split_ifs <;> norm_num

theorem measurable_dysonPairDescentRealVelocity : Measurable dysonPairDescentRealVelocity := by
  unfold dysonPairDescentRealVelocity
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const))

def dysonPairDescentGraph (u v : ℝ) : VerticalGraph where
  path := fun a => (dysonPairDescentReal u v a:ℂ)+(a:ℂ)*I
  velocity := fun a => (dysonPairDescentRealVelocity a:ℂ)+I
  continuous_path := by
    exact (Complex.continuous_ofReal.comp (continuous_dysonPairDescentReal u v)).add
      (Complex.continuous_ofReal.mul continuous_const)
  im_path := fun a => by simp [Complex.add_im,Complex.mul_im]
  hasDerivWithinAt_path := fun a => by
    have hReal := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt a
      (hasDerivWithinAt_dysonPairDescentReal u v a)
    have hImag := (((hasDerivAt_id a).ofReal_comp).mul_const I).hasDerivWithinAt (s:=Ioi a)
    convert hReal.add hImag using 1
    · rfl
    · simp
  intervalIntegrable_velocity := fun a b => by
    rw [intervalIntegrable_iff]
    apply Integrable.mono' (g:=fun _ : ℝ => (2:ℝ))
      (integrableOn_const (μ:=volume) (s:=Set.uIoc a b) (by
        rw [Set.uIoc,Real.volume_Ioc]
        exact ENNReal.ofReal_ne_top))
    · exact (((Complex.measurable_ofReal.comp measurable_dysonPairDescentRealVelocity).add_const I).aestronglyMeasurable.restrict)
    · exact ae_of_all _ fun q => by
        have h := norm_add_le (dysonPairDescentRealVelocity q:ℂ) I
        rw [Complex.norm_real,Real.norm_eq_abs,Complex.norm_I] at h
        linarith only [h,abs_dysonPairDescentRealVelocity_le q]

theorem norm_dysonPairDescentGraph_velocity_le (u v a : ℝ) :
    ‖(dysonPairDescentGraph u v).velocity a‖≤2 := by
  have h := norm_add_le (dysonPairDescentRealVelocity a:ℂ) I
  rw [Complex.norm_real,Real.norm_eq_abs,Complex.norm_I] at h
  exact h.trans (by linarith only [abs_dysonPairDescentRealVelocity_le a])

theorem abs_re_dysonPairDescentGraph_path_le (u v a : ℝ) :
    |((dysonPairDescentGraph u v).path a).re|≤|u|+|v|+1 := by
  have h := dysonPairDescentReal_bounds u v a
  have hEq : ((dysonPairDescentGraph u v).path a).re=dysonPairDescentReal u v a := by
    simp only [dysonPairDescentGraph,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero]
  rw [hEq,abs_le]
  constructor <;> linarith [h.1,h.2,le_abs_self u,neg_abs_le u,le_abs_self v,neg_abs_le v]

end
end AggarwalHuang
