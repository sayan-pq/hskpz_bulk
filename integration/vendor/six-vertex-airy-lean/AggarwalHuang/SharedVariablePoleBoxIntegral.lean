import AggarwalHuang.VerticalPoleLogSlice
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-!
# Box integrals for two poles sharing one real coordinate

Fractional powers separate the two transverse singularities. Their
one-dimensional translated integrals are bounded uniformly in all
shifts, including shifts through the box.
-/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

def positiveTruncatedPower (R p x : ℝ) : ℝ := (Ioo 0 R).indicator (fun y : ℝ => y^p) x

def symmetricTruncatedPower (R p x : ℝ) : ℝ :=
  positiveTruncatedPower R p x+positiveTruncatedPower R p (-x)

theorem integrable_positiveTruncatedPower {R p : ℝ} (hR : 0 < R) (hp : -1 < p) :
    Integrable (positiveTruncatedPower R p) volume := by
  unfold positiveTruncatedPower
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioo
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp
    (intervalIntegral.intervalIntegrable_rpow' hp)).mono_set Ioo_subset_Ioc_self

theorem integral_positiveTruncatedPower {R p : ℝ} (hR : 0 < R) (hp : -1 < p) :
    (∫ x : ℝ,positiveTruncatedPower R p x)=R^(p+1)/(p+1) := by
  unfold positiveTruncatedPower
  rw [integral_indicator measurableSet_Ioo,←integral_Ioc_eq_integral_Ioo,
    ←intervalIntegral.integral_of_le hR.le,integral_rpow (Or.inl hp)]
  simp only [Real.zero_rpow (by linarith : p+1≠0),sub_zero]

theorem symmetricTruncatedPower_nonneg (R p x : ℝ) :
    0 ≤ symmetricTruncatedPower R p x := by
  unfold symmetricTruncatedPower positiveTruncatedPower
  apply add_nonneg <;> apply Set.indicator_nonneg <;> intro y hy
  all_goals exact Real.rpow_nonneg hy.1.le _

theorem integrable_symmetricTruncatedPower {R p : ℝ} (hR : 0 < R) (hp : -1 < p) :
    Integrable (symmetricTruncatedPower R p) volume :=
  (integrable_positiveTruncatedPower hR hp).add ((integrable_positiveTruncatedPower hR hp).comp_neg)

theorem integral_symmetricTruncatedPower {R p : ℝ} (hR : 0 < R) (hp : -1 < p) :
    (∫ x : ℝ,symmetricTruncatedPower R p x)=2*R^(p+1)/(p+1) := by
  unfold symmetricTruncatedPower
  rw [integral_add (integrable_positiveTruncatedPower hR hp)
    ((integrable_positiveTruncatedPower hR hp).comp_neg),integral_neg_eq_self,
    integral_positiveTruncatedPower hR hp]
  ring

theorem abs_rpow_le_symmetricTruncatedPower_add {R p : ℝ} (hR : 0 < R) (hp : p < 0) (x : ℝ) :
    |x|^p ≤ symmetricTruncatedPower R p x+R^p := by
  by_cases hx : |x| < R
  · have he : symmetricTruncatedPower R p x=|x|^p := by
      by_cases hx0 : x=0
      · subst x
        simp [symmetricTruncatedPower,positiveTruncatedPower,Real.zero_rpow hp.ne]
      by_cases hxp : 0 < x
      · rw [abs_of_pos hxp] at hx ⊢
        simp [symmetricTruncatedPower,positiveTruncatedPower,hxp,hx,not_lt.mpr (le_of_lt hxp)]
      · have hxn : x < 0 := lt_of_le_of_ne (le_of_not_gt hxp) hx0
        rw [abs_of_neg hxn] at hx ⊢
        simp [symmetricTruncatedPower,positiveTruncatedPower,hxn,hx,hxp]
    rw [he]
    exact le_add_of_nonneg_right (Real.rpow_nonneg hR.le _)
  · have hxr : R ≤ |x| := le_of_not_gt hx
    exact (Real.rpow_le_rpow_of_nonpos hR hxr hp.le).trans
      (le_add_of_nonneg_left (symmetricTruncatedPower_nonneg R p x))

/-- A translated fractional singularity has a uniform finite box integral. -/
theorem integrable_abs_sub_rpow_box_and_integral_le {R p : ℝ}
    (hR : 0 < R) (hp : -1 < p) (hp0 : p < 0) (a : ℝ) :
    let μ := (volume : Measure ℝ).restrict (Icc (-R) R)
    Integrable (fun x : ℝ => |x-a|^p) μ ∧
      (∫ x : ℝ,|x-a|^p ∂μ) ≤ (2/(p+1)+2)*R^(p+1) := by
  intro μ
  let G (x : ℝ) := symmetricTruncatedPower R p (x-a)
  let D (x : ℝ) := G x+R^p
  have hG : Integrable G volume := (integrable_symmetricTruncatedPower hR hp).comp_sub_right a
  have hGμ : Integrable G μ := hG.integrableOn
  have hD : Integrable D μ := hGμ.add (integrable_const _)
  have hMeas : AEStronglyMeasurable (fun x : ℝ => |x-a|^p) μ := by
    apply Measurable.aestronglyMeasurable
    fun_prop
  have hDom (x : ℝ) : ‖|x-a|^p‖ ≤ D x := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact abs_rpow_le_symmetricTruncatedPower_add hR hp0 (x-a)
  have hI : Integrable (fun x : ℝ => |x-a|^p) μ := hD.mono' hMeas (ae_of_all _ hDom)
  refine ⟨hI,(integral_mono_ae hI hD (ae_of_all _ fun x => (le_abs_self _).trans (hDom x))).trans ?_⟩
  have hGLe : (∫ x : ℝ,G x ∂μ) ≤ 2*R^(p+1)/(p+1) := by
    calc
      _ ≤ ∫ x : ℝ,G x := setIntegral_le_integral hG (ae_of_all _ fun x => symmetricTruncatedPower_nonneg R p (x-a))
      _ = _ := by dsimp only [G]; rw [integral_sub_right_eq_self,integral_symmetricTruncatedPower hR hp]
  have hConst : (∫ _ : ℝ,R^p ∂μ)=2*R^(p+1) := by
    rw [integral_const]
    simp only [μ,MeasurableSet.univ,measureReal_restrict_apply,univ_inter,smul_eq_mul,
      Real.volume_real_Icc_of_le (by linarith only [hR] : -R ≤ R)]
    rw [Real.rpow_add_one hR.ne']
    ring
  dsimp only [D]
  rw [integral_add hGμ (integrable_const _),hConst]
  have hp1 : 0 < p+1 := by linarith only [hp]
  calc
    _ ≤ 2*R^(p+1)/(p+1)+2*R^(p+1) := add_le_add_left hGLe _
    _ = _ := by ring

/-- Fractional separation of a genuine two-coordinate simple pole. -/
theorem verticalPoleSlice_le_fractional_product {h k : ℝ} (hh : h ≠ 0) (hk : k ≠ 0) :
    verticalPoleSlice h k ≤ |h|^(-(1/4:ℝ))*|k|^(-(3/4:ℝ)) := by
  let S := Real.sqrt (h^2+k^2)
  have hS : 0 < S := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hh) (sq_nonneg k))
  have h₁ : |h| ≤ S := Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg k,sq_abs h])
  have h₂ : |k| ≤ S := Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg h,sq_abs k])
  have hP₁ := Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hh) h₁ (by norm_num : -(1/4:ℝ) ≤ 0)
  have hP₂ := Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hk) h₂ (by norm_num : -(3/4:ℝ) ≤ 0)
  calc
    _ = S^(-(1/4:ℝ))*S^(-(3/4:ℝ)) := by
      rw [←Real.rpow_add hS]
      norm_num only [show -(1/4:ℝ)+ -(3/4:ℝ)= -1 by norm_num,Real.rpow_neg_one]
      rfl
    _ ≤ _ := mul_le_mul hP₁ hP₂ (Real.rpow_nonneg hS.le _) (Real.rpow_nonneg (abs_nonneg _) _)

theorem shared_fractional_pair_le_half_sum {h k y z : ℝ}
    (hh : h ≠ 0) (hk : k ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    verticalPoleSlice h y*verticalPoleSlice k z ≤
      ((|h|^(-(1/2:ℝ))+|k|^(-(1/2:ℝ)))/2)*|y|^(-(3/4:ℝ))*|z|^(-(3/4:ℝ)) := by
  have hSep := mul_le_mul (verticalPoleSlice_le_fractional_product hh hy)
    (verticalPoleSlice_le_fractional_product hk hz)
    (by unfold verticalPoleSlice; positivity) (by positivity)
  have hSquare (r : ℝ) : (|r|^(-(1/4:ℝ)))^2=|r|^(-(1/2:ℝ)) := by
    rw [←Real.rpow_mul_natCast (abs_nonneg r) (-(1/4:ℝ)) 2]
    norm_num
  have hYoung : |h|^(-(1/4:ℝ))*|k|^(-(1/4:ℝ)) ≤
      (|h|^(-(1/2:ℝ))+|k|^(-(1/2:ℝ)))/2 := by
    have hSq := sq_nonneg (|h|^(-(1/4:ℝ))-|k|^(-(1/4:ℝ)))
    rw [sub_sq,hSquare h,hSquare k] at hSq
    linarith
  have hYZ : 0 ≤ |y|^(-(3/4:ℝ))*|z|^(-(3/4:ℝ)) := by positivity
  calc
    _ ≤ (|h|^(-(1/4:ℝ))*|y|^(-(3/4:ℝ)))*
      (|k|^(-(1/4:ℝ))*|z|^(-(3/4:ℝ))) := hSep
    _ = (|h|^(-(1/4:ℝ))*|k|^(-(1/4:ℝ)))*
      (|y|^(-(3/4:ℝ))*|z|^(-(3/4:ℝ))) := by ring
    _ ≤ ((|h|^(-(1/2:ℝ))+|k|^(-(1/2:ℝ)))/2)*
      (|y|^(-(3/4:ℝ))*|z|^(-(3/4:ℝ))) := mul_le_mul_of_nonneg_right hYoung hYZ
    _ = _ := by ring

def sharedVariablePoleBoxKernel (a b c d : ℝ) (p : ℝ × (ℝ × ℝ)) : ℝ :=
  verticalPoleSlice (p.1-a) (p.2.1-b)*verticalPoleSlice (p.1-c) (p.2.2-d)

set_option maxHeartbeats 800000 in
/-- Two shifted planar poles sharing one coordinate are genuinely
integrable in the three-dimensional box, uniformly in all shifts. -/
theorem integrable_sharedVariablePoleBoxKernel_and_integral_le {R : ℝ} (hR : 0 < R)
    (a b c d : ℝ) :
    let μ := (volume : Measure ℝ).restrict (Icc (-R) R)
    Integrable (sharedVariablePoleBoxKernel a b c d) (μ.prod (μ.prod μ)) ∧
      (∫ p : ℝ × (ℝ × ℝ),sharedVariablePoleBoxKernel a b c d p ∂μ.prod (μ.prod μ)) ≤ 600*R := by
  intro μ
  let X₁ (q : ℝ) := |q-a|^(-(1/2:ℝ))
  let X₂ (q : ℝ) := |q-c|^(-(1/2:ℝ))
  let Y (q : ℝ) := |q-b|^(-(3/4:ℝ))
  let Z (q : ℝ) := |q-d|^(-(3/4:ℝ))
  let X (q : ℝ) := (X₁ q+X₂ q)/2
  let D (p : ℝ × (ℝ × ℝ)) := X p.1*(Y p.2.1*Z p.2.2)
  obtain ⟨hX₁,hX₁B⟩ := integrable_abs_sub_rpow_box_and_integral_le hR
    (by norm_num : -1 < -(1/2:ℝ)) (by norm_num : -(1/2:ℝ) < 0) a
  obtain ⟨hX₂,hX₂B⟩ := integrable_abs_sub_rpow_box_and_integral_le hR
    (by norm_num : -1 < -(1/2:ℝ)) (by norm_num : -(1/2:ℝ) < 0) c
  obtain ⟨hY,hYB⟩ := integrable_abs_sub_rpow_box_and_integral_le hR
    (by norm_num : -1 < -(3/4:ℝ)) (by norm_num : -(3/4:ℝ) < 0) b
  obtain ⟨hZ,hZB⟩ := integrable_abs_sub_rpow_box_and_integral_le hR
    (by norm_num : -1 < -(3/4:ℝ)) (by norm_num : -(3/4:ℝ) < 0) d
  have hXI : Integrable X μ := (hX₁.add hX₂).div_const 2
  have hDI : Integrable D (μ.prod (μ.prod μ)) := hXI.mul_prod (hY.mul_prod hZ)
  have hMeas : AEStronglyMeasurable (sharedVariablePoleBoxKernel a b c d) (μ.prod (μ.prod μ)) := by
    apply Measurable.aestronglyMeasurable
    unfold sharedVariablePoleBoxKernel verticalPoleSlice
    fun_prop
  have hNe (v : ℝ) : ∀ᵐ q : ℝ ∂μ,q ≠ v := by
    apply ae_restrict_of_ae
    simpa only [Set.mem_singleton_iff] using (Set.countable_singleton v).ae_notMem (volume : Measure ℝ)
  have hA : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂μ.prod (μ.prod μ),p.1 ≠ a :=
    Measure.quasiMeasurePreserving_fst.ae (hNe a)
  have hC : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂μ.prod (μ.prod μ),p.1 ≠ c :=
    Measure.quasiMeasurePreserving_fst.ae (hNe c)
  have hB : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂μ.prod (μ.prod μ),p.2.1 ≠ b :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae (hNe b))
  have hD : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂μ.prod (μ.prod μ),p.2.2 ≠ d :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae (hNe d))
  have hDom : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂μ.prod (μ.prod μ),
      ‖sharedVariablePoleBoxKernel a b c d p‖ ≤ D p := by
    filter_upwards [hA,hC,hB,hD] with p ha hc hb hd
    rw [Real.norm_of_nonneg (by unfold sharedVariablePoleBoxKernel verticalPoleSlice; positivity)]
    have h := shared_fractional_pair_le_half_sum (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hc)
      (sub_ne_zero.mpr hb) (sub_ne_zero.mpr hd)
    convert h using 1
    dsimp only [sharedVariablePoleBoxKernel,D,X,X₁,X₂,Y,Z]
    ring
  have hI : Integrable (sharedVariablePoleBoxKernel a b c d) (μ.prod (μ.prod μ)) := hDI.mono' hMeas hDom
  refine ⟨hI,(integral_mono_ae hI hDI (hDom.mono fun p hp => (le_abs_self _).trans hp)).trans ?_⟩
  have hXBound : (∫ q : ℝ,X q ∂μ) ≤ 6*R^(1/2:ℝ) := by
    dsimp only [X]
    rw [integral_div,integral_add hX₁ hX₂]
    norm_num at hX₁B hX₂B
    linarith only [hX₁B,hX₂B]
  have hYBound : (∫ q : ℝ,Y q ∂μ) ≤ 10*R^(1/4:ℝ) := by
    norm_num at hYB
    exact hYB
  have hZBound : (∫ q : ℝ,Z q ∂μ) ≤ 10*R^(1/4:ℝ) := by
    norm_num at hZB
    exact hZB
  have hXN : 0 ≤ ∫ q : ℝ,X q ∂μ := integral_nonneg (fun q => by dsimp only [X,X₁,X₂]; positivity)
  have hYN : 0 ≤ ∫ q : ℝ,Y q ∂μ := integral_nonneg (fun q => by dsimp only [Y]; positivity)
  have hZN : 0 ≤ ∫ q : ℝ,Z q ∂μ := integral_nonneg (fun q => by dsimp only [Z]; positivity)
  dsimp only [D]
  rw [integral_prod_mul X (fun p : ℝ × ℝ => Y p.1*Z p.2),integral_prod_mul Y Z]
  have hYZ := mul_le_mul hYBound hZBound hZN (by positivity : 0 ≤ 10*R^(1/4:ℝ))
  calc
    _ ≤ (6*R^(1/2:ℝ))*((10*R^(1/4:ℝ))*(10*R^(1/4:ℝ))) :=
      mul_le_mul hXBound hYZ (mul_nonneg hYN hZN) (by positivity)
    _ = 600*R := by
      have hPow : R^(1/2:ℝ)*R^(1/4:ℝ)*R^(1/4:ℝ)=R := by
        rw [←Real.rpow_add hR,←Real.rpow_add hR]
        norm_num
      nlinarith only [hPow]

/-- The square-root pole and the paper's negative-half-power notation
agree also at the totalized singular point. -/
theorem verticalPoleSlice_eq_rpow (h k : ℝ) :
    verticalPoleSlice h k=(h^2+k^2)^(-(1/2:ℝ)) := by
  rw [Real.rpow_neg (by positivity : 0 ≤ h^2+k^2),←Real.sqrt_eq_rpow]
  rfl

theorem integrable_sharedVariablePoleBox_rpow_and_integral_le {R : ℝ} (hR : 0 < R)
    (a b c d : ℝ) :
    let μ := (volume : Measure ℝ).restrict (Icc (-R) R)
    let K (p : ℝ × (ℝ × ℝ)) :=
      ((p.1-a)^2+(p.2.1-b)^2)^(-(1/2:ℝ))*((p.1-c)^2+(p.2.2-d)^2)^(-(1/2:ℝ))
    Integrable K (μ.prod (μ.prod μ)) ∧ (∫ p,K p ∂μ.prod (μ.prod μ)) ≤ 600*R := by
  intro μ K
  have hEq : sharedVariablePoleBoxKernel a b c d=K := by
    funext p
    simp only [sharedVariablePoleBoxKernel,verticalPoleSlice_eq_rpow,K]
  simpa only [hEq] using integrable_sharedVariablePoleBoxKernel_and_integral_le hR a b c d

/-- A fourth unrestricted box coordinate contributes its exact length
`2R`, giving the scale `R²` for the corresponding four-variable box. -/
theorem integrable_sharedVariablePoleBox_four_and_integral_le {R : ℝ} (hR : 0 < R)
    (a b c d : ℝ) :
    let μ := (volume : Measure ℝ).restrict (Icc (-R) R)
    Integrable (fun p : (ℝ × (ℝ × ℝ)) × ℝ => sharedVariablePoleBoxKernel a b c d p.1)
      ((μ.prod (μ.prod μ)).prod μ) ∧
      (∫ p : (ℝ × (ℝ × ℝ)) × ℝ,sharedVariablePoleBoxKernel a b c d p.1
        ∂((μ.prod (μ.prod μ)).prod μ)) ≤ 1200*R^2 := by
  intro μ
  obtain ⟨hI,hB⟩ := integrable_sharedVariablePoleBoxKernel_and_integral_le hR a b c d
  have hIF := hI.mul_prod (integrable_const (1:ℝ) : Integrable (fun _ : ℝ => (1:ℝ)) μ)
  simp only [mul_one] at hIF
  refine ⟨hIF,?_⟩
  have hEq : (∫ p : (ℝ × (ℝ × ℝ)) × ℝ,sharedVariablePoleBoxKernel a b c d p.1
      ∂((μ.prod (μ.prod μ)).prod μ))=
      (∫ p : ℝ × (ℝ × ℝ),sharedVariablePoleBoxKernel a b c d p ∂μ.prod (μ.prod μ))*(2*R) := by
    have h := integral_prod_mul (μ := μ.prod (μ.prod μ)) (ν := μ)
      (sharedVariablePoleBoxKernel a b c d) (fun _ : ℝ => (1:ℝ))
    simp only [mul_one] at h
    rw [h,integral_const]
    simp only [μ,MeasurableSet.univ,measureReal_restrict_apply,univ_inter,smul_eq_mul,mul_one,
      Real.volume_real_Icc_of_le (by linarith only [hR] : -R ≤ R)]
    ring
  rw [hEq]
  have h := mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ 2*R)
  nlinarith only [h]

end
end AggarwalHuang
