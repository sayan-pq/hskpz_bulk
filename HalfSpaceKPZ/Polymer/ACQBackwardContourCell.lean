module

public import HalfSpaceKPZ.Polymer.ACQBackwardResidueKernel
public import HalfSpaceKPZ.Polymer.ACQHomogeneousPairSplit
public import HalfSpaceKPZ.Polymer.ACQFarLeftMellin
import HalfSpaceKPZ.Polymer.ComplexSineStripBound
import HalfSpaceKPZ.Polymer.ACQSquareMomentBounds

/-! # Exact backward contour sweep through one Mellin cell -/

noncomputable section

public section

open Complex Filter Finset MeasureTheory Real Set
open scoped Topology Interval ComplexConjugate

namespace HalfSpaceKPZ.Polymer

private abbrev cellVertical (x y : ℝ) : ℂ := (x:ℂ)+(y:ℂ)*I

private theorem cellVertical_re (x y : ℝ) : (cellVertical x y).re = x := by
  simp [cellVertical,Complex.add_re,Complex.mul_re]

private theorem cellVertical_im (x y : ℝ) : (cellVertical x y).im = y := by
  simp [cellVertical,Complex.add_im,Complex.mul_im]

private abbrev cellMellin (d : ℕ) (γ r : ℝ) : ℂ → ℂ :=
  logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r

private abbrev cellMellinRegular (d : ℕ) (γ r : ℝ) : ℂ → ℂ :=
  logGammaRegularFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r

@[expose] def backwardContourCellMellinInverse (d : ℕ) (γ r δ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-((Real.log r:ℂ)*z))*(Complex.Gamma (z+(δ:ℂ))/Complex.Gamma ((γ:ℂ)-z))^d

private theorem backwardContourCellMellinInverse_zero (d : ℕ) (γ r : ℝ) (z : ℂ) :
    backwardContourCellMellinInverse d γ r 0 z = (cellMellin d γ r z)⁻¹ := by
  simp only [cellMellin,backwardContourCellMellinInverse,logGammaMellinFactor,Complex.ofReal_zero,add_zero,sub_zero,
    prod_const,card_univ,Fintype.card_fin,mul_inv,inv_pow,inv_inv,← Complex.exp_neg,div_eq_mul_inv,mul_pow]
  ring

private theorem backwardContourCellMellinInverse_one (d : ℕ) (γ r : ℝ) (z : ℂ) :
    backwardContourCellMellinInverse d γ r 1 z = (cellMellinRegular d γ r z)⁻¹ := by
  simp only [cellMellinRegular,backwardContourCellMellinInverse,logGammaRegularFactor,Complex.ofReal_zero,Complex.ofReal_one,
    sub_zero,prod_const,card_univ,Fintype.card_fin,mul_inv,inv_pow,inv_inv,← Complex.exp_neg,div_eq_mul_inv,mul_pow]
  ring

private theorem cellMellin_eq_regular_mul (d : ℕ) (γ r : ℝ) (z : ℂ) :
    cellMellin d γ r z = cellMellinRegular d γ r z*z^d := by
  simpa only [Complex.ofReal_zero,sub_zero,prod_const,card_univ,Fintype.card_fin,mul_comm] using
    logGammaMellinFactor_eq_nodal_mul (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r z

private theorem analyticAt_Gamma_cell {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ Complex.Gamma z := by
  have hD : DifferentiableOn ℂ Complex.Gamma {z | 0 < z.re} := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    apply Complex.differentiableAt_Gamma
    intro n hn
    have e := congrArg Complex.re hn
    simp only [Complex.neg_re,Complex.natCast_re] at e
    change 0 < w.re at hw
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact hD.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)

private theorem analyticAt_backwardContourCellMellinInverse (d : ℕ) (γ r δ : ℝ) {z : ℂ}
    (hδ : 0 < z.re+δ) (hγ : z.re < γ) :
    AnalyticAt ℂ (backwardContourCellMellinInverse d γ r δ) z := by
  have ha : 0 < (z+(δ:ℂ)).re := by simpa using hδ
  have hb : 0 < ((γ:ℂ)-z).re := by simpa using sub_pos.mpr hγ
  have hA : AnalyticAt ℂ (fun w : ℂ ↦ Gamma (w+(δ:ℂ))) z :=
    (analyticAt_Gamma_cell ha).comp (f := fun w : ℂ ↦ w+(δ:ℂ)) (by fun_prop)
  have hB : AnalyticAt ℂ (fun w : ℂ ↦ Gamma ((γ:ℂ)-w)) z :=
    (analyticAt_Gamma_cell hb).comp (f := fun w : ℂ ↦ (γ:ℂ)-w) (by fun_prop)
  exact (show AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (-((Real.log r:ℂ)*w))) z by fun_prop).mul
    ((hA.div hB (Gamma_ne_zero_of_re_pos hb)).pow d)

private theorem exists_backwardContourCellMellinInverse_bound (d : ℕ) (γ r δ a b : ℝ)
    (hδ : 0 < a+δ) (hγ : b < γ) (hCompar : b+δ ≤ γ-b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re ∈ Icc a b → ‖backwardContourCellMellinInverse d γ r δ z‖ ≤ C := by
  let f (x : ℝ) := Real.Gamma (x+δ)/Real.Gamma (γ-x)
  have hContinuous (u : ℝ) (hu : 0 < u) : ContinuousAt Real.Gamma u := by
    have hd : DifferentiableAt ℝ Real.Gamma u := by
      apply Real.differentiableAt_Gamma
      intro n hn
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact hd.continuousAt
  have mF : ContinuousOn f (Icc a b) := by
    intro x hx
    have hp : 0 < x+δ := by linarith [hx.1]
    have hq : 0 < γ-x := by linarith [hx.2]
    have hA := (hContinuous (x+δ) hp).comp' (f := fun y : ℝ ↦ y+δ) (by fun_prop)
    have hB := (hContinuous (γ-x) hq).comp' (f := fun y : ℝ ↦ γ-y) (by fun_prop)
    exact (hA.div hB (Real.Gamma_pos_of_pos hq).ne').continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image mF
  let D := max |a| |b|
  let C := Real.exp (|Real.log r| * D)*(1+|B|)^d
  refine ⟨C,by unfold C; positivity,fun z hz ↦ ?_⟩
  let u := z.re+δ
  let v := γ-z.re
  let y := z.im
  have hu : 0 < u := by unfold u; linarith [hz.1]
  have huv : u ≤ v := by unfold u v; linarith [hz.2]
  have hv : 0 < v := hu.trans_le huv
  have eA : z+(δ:ℂ) = cellVertical u y := by
    apply Complex.ext
    · simp [u,Complex.add_re]
    · simp [y,Complex.add_im]
  have eB : (γ:ℂ)-z = conj (cellVertical v y) := by
    apply Complex.ext
    · simp [v,Complex.sub_re]
    · simp [y,Complex.sub_im]
  have hγN : 0 < ‖Gamma (cellVertical v y)‖ := norm_pos_iff.mpr
    (Gamma_ne_zero_of_re_pos (by simpa only [cellVertical_re] using hv))
  have hF : ‖Gamma (z+(δ:ℂ))/Gamma ((γ:ℂ)-z)‖ ≤ 1+|B| := by
    rw [eA,eB,Gamma_conj,norm_div,Complex.norm_conj]
    apply le_trans ?_ ((hB (mem_image_of_mem f hz)).trans (by linarith [le_abs_self B]))
    have he := norm_Gamma_vertical_div_Gamma_le hu huv y
    change ‖Gamma (cellVertical u y)‖/‖Gamma (cellVertical v y)‖ ≤ Real.Gamma u/Real.Gamma v
    apply (div_le_div_iff₀ hγN (Real.Gamma_pos_of_pos hv)).mpr
    simpa only [mul_comm (Real.Gamma u)] using
      (div_le_div_iff₀ (Real.Gamma_pos_of_pos hu) (Real.Gamma_pos_of_pos hv)).mp he
  have hE : ‖Complex.exp (-((Real.log r:ℂ)*z))‖ ≤ Real.exp (|Real.log r| * D) := by
    rw [Complex.norm_exp,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    apply Real.exp_le_exp.mpr
    have hLa : -D ≤ a := by linarith [neg_le_abs a,show |a| ≤ D from le_max_left _ _]
    have hm : |z.re| ≤ D := abs_le.2
      ⟨hLa.trans hz.1,hz.2.trans ((le_abs_self b).trans (le_max_right _ _))⟩
    exact (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hm (abs_nonneg _))
  unfold backwardContourCellMellinInverse C
  rw [norm_mul,norm_pow]
  exact mul_le_mul hE (pow_le_pow_left₀ (norm_nonneg _) hF _) (by positivity) (by positivity)

private theorem cell_expTail_integrable (C : ℝ) :
    Integrable (fun y : ℝ ↦ C*Real.exp (-Real.pi*|y|)) := by
  simpa only [pow_zero,one_mul] using (integrable_one_add_abs_pow_mul_exp_neg_abs 0 Real.pi_pos).const_mul C

private theorem cell_circle_eq_verticalSub_of_expTail (A H : ℂ → ℂ) (n : ℕ)
    (hEq : ∀ z, H z = A z/z^(n+1))
    (hA : ∀ z, z.re ∈ Icc (-(1/4:ℝ)) (1/4) → AnalyticAt ℂ A z)
    {C : ℝ} (hV : ∀ x y : ℝ, |x| = 1/4 → ‖H (cellVertical x y)‖ ≤ C*Real.exp (-Real.pi*|y|))
    (hH : ∀ z : ℂ, z.re ∈ Icc (-(1/4:ℝ)) (1/4) → 1 ≤ |z.im| →
      ‖H z‖ ≤ C*Real.exp (-Real.pi*|z.im|)) :
    (∮ z in C(0,1/4), H z) =
      I*((∫ y : ℝ, H (cellVertical (1/4) y))-(∫ y : ℝ, H (cellVertical (-(1/4)) y))) := by
  have hI (x : ℝ) (hx : |x| = 1/4) : Integrable (fun y : ℝ ↦ H (cellVertical x y)) := by
    have hC : Continuous (fun y : ℝ ↦ H (cellVertical x y)) := by
      simp_rw [hEq]
      apply continuous_iff_continuousAt.mpr
      intro y
      have hA' := hA (cellVertical x y) (by rw [cellVertical_re]; exact abs_le.mp hx.le)
      have hy : cellVertical x y ≠ 0 := by
        intro e
        have ee := congrArg Complex.re e
        rw [cellVertical_re,Complex.zero_re] at ee
        rw [ee,abs_zero] at hx
        norm_num at hx
      have hC' : ContinuousAt (fun y : ℝ ↦ cellVertical x y) y := by unfold cellVertical; fun_prop
      have hPow : ContinuousAt (fun z : ℂ ↦ z^(n+1)) (cellVertical x y) := by fun_prop
      exact (hA'.continuousAt.div hPow (pow_ne_zero _ hy)).comp' hC'
    exact (cell_expTail_integrable C).mono' hC.aestronglyMeasurable (ae_of_all _ fun y ↦ hV x y hx)
  have hT {s : ℕ → ℝ} (hs : Tendsto (fun n ↦ |s n|) atTop atTop) :
      Tendsto (fun n ↦ ∫ x in -(1/4:ℝ)..1/4, H (cellVertical x (s n))) atTop (𝓝 0) := by
    have he : Tendsto (fun n ↦ Real.exp (-Real.pi*|s n|)) atTop (𝓝 0) := by
      have h := Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos Real.pi_pos).mpr hs))
      simpa only [Function.comp_def,neg_mul] using h
    have hL : Tendsto (fun n ↦ C*Real.exp (-Real.pi*|s n|)*|(1/4:ℝ)- -(1/4)|) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_mul] using (he.const_mul C).mul_const |(1/4:ℝ)- -(1/4)|
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hL
    filter_upwards [hs.eventually_ge_atTop 1] with n hn
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le (by norm_num : -(1/4:ℝ) ≤ 1/4)] at hx
    exact (hH _ (by rw [cellVertical_re]; exact ⟨hx.1.le,hx.2⟩)
      (by rwa [cellVertical_im])).trans_eq (by rw [cellVertical_im])
  have hNat : Tendsto (fun n : ℕ ↦ |(n:ℝ)|) atTop atTop := by
    simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using (tendsto_natCast_atTop_atTop (R := ℝ))
  have hNeg : Tendsto (fun n : ℕ ↦ |-(n:ℝ)|) atTop atTop := by simpa only [abs_neg] using hNat
  have h := circleIntegral_div_pow_eq_verticalIntegral_sub A n (a := -(1/4)) (b := 1/4) (R := 1/4)
    (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl (fun z h₁ h₂ ↦ hA z ⟨h₁,h₂⟩)
    (by simpa only [hEq] using hI (-(1/4)) (by norm_num))
    (by simpa only [hEq] using hI (1/4) (by norm_num))
    (by simpa only [hEq,cellVertical,Complex.ofReal_neg,Complex.ofReal_natCast] using hT (s := fun n : ℕ ↦ -(n:ℝ)) hNeg)
    (by simpa only [hEq,cellVertical,Complex.ofReal_natCast] using hT (s := fun n : ℕ ↦ (n:ℝ)) hNat)
  simp_rw [hEq]
  exact h.symm

/-- The regularized amplitude in a backward contour cell. The offset
of the reciprocal Gamma is one for the Gamma strip and zero for the
sine strip. -/
@[expose] def backwardContourCellAmplitude (d m : ℕ) (γ r δ : ℝ) (w w' z : ℂ) : ℂ :=
  backwardMellinRatio d m γ r z*logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r w*
    backwardContourCellMellinInverse d γ r δ z*(w'+(m:ℂ)-z)⁻¹

/-- The Mellin integrand after recentering a translated cell and separating
the constant `(-1)^m` from the crossed sine periods. -/
@[expose] def backwardContourCellIntegrand (d m : ℕ) (γ r : ℝ) (w w' z : ℂ) : ℂ :=
  backwardMellinRatio d m γ r z *
    logGammaContourPair (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r w (w'+(m:ℂ)) z

theorem backwardContourCellIntegrand_eq_sine_mul_amplitude (d m : ℕ) (γ r : ℝ) (w w' z : ℂ) :
    backwardContourCellIntegrand d m γ r w w' z =
      ((Real.pi:ℂ)/Complex.sin ((Real.pi:ℂ)*(z-w)))*backwardContourCellAmplitude d m γ r 0 w w' z := by
  simp only [backwardContourCellIntegrand,backwardContourCellAmplitude,backwardContourCellMellinInverse_zero,
    cellMellin,logGammaContourPair,div_eq_mul_inv,mul_inv]
  ring

private theorem backwardContourCellIntegrand_eq_gamma_regular (d m : ℕ) (γ r : ℝ) (w w' z : ℂ) :
    backwardContourCellIntegrand d m γ r w w' z =
      (((Real.pi:ℂ)/Complex.sin ((Real.pi:ℂ)*(z-w)))*
        backwardContourCellAmplitude d m γ r 1 w w' z)/z^d := by
  rw [backwardContourCellIntegrand_eq_sine_mul_amplitude]
  simp only [backwardContourCellAmplitude,backwardContourCellMellinInverse_one,backwardContourCellMellinInverse_zero,
    cellMellin_eq_regular_mul d γ r z,div_eq_mul_inv,mul_inv]
  ring

/-- The recentered cell amplitude is bounded and holomorphic throughout
either closed strip, with the required positive Gap at the Cauchy pole. -/
theorem backwardContourCellAmplitude_properties (d m : ℕ) {γ r δ a b : ℝ}
    (w w' : ℂ) (hδ : 0 < a+δ) (hbγ : b < γ) (hb₁ : b < 1)
    (hc : b+δ ≤ γ-b) (hGap : b < w'.re+(m:ℝ)) :
    (∀ z, z.re ∈ Icc a b → AnalyticAt ℂ (backwardContourCellAmplitude d m γ r δ w w') z) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z, z.re ∈ Icc a b → ‖backwardContourCellAmplitude d m γ r δ w w' z‖ ≤ C := by
  have hre (z : ℂ) : (w'+(m:ℂ)-z).re = w'.re+(m:ℝ)-z.re := by
    simp only [Complex.add_re,Complex.sub_re,Complex.natCast_re]
  have hq (z : ℂ) (hz : z.re ∈ Icc a b) : 0 < (w'+(m:ℂ)-z).re := by
    rw [hre]
    linarith [hz.2]
  constructor
  · intro z hz
    have hR := analyticAt_backwardMellinRatio d m γ r (hz.2.trans_lt hb₁) (hz.2.trans_lt hbγ)
    have hI := analyticAt_backwardContourCellMellinInverse d γ r δ (by linarith [hz.1]) (hz.2.trans_lt hbγ)
    have hQ : AnalyticAt ℂ (fun z : ℂ ↦ (w'+(m:ℂ)-z)⁻¹) z := by
      have hBase : AnalyticAt ℂ (fun z : ℂ ↦ w'+(m:ℂ)-z) z := by fun_prop
      exact hBase.inv (fun he ↦ (hq z hz).ne' (congrArg Complex.re he))
    have hF : AnalyticAt ℂ (fun _ : ℂ ↦ cellMellin d γ r w) z := analyticAt_const
    exact ((hR.mul hF).mul hI).mul hQ
  · obtain ⟨D,hD,hI⟩ := exists_backwardContourCellMellinInverse_bound d γ r δ a b hδ hbγ hc
    let L := |r|^m*(((1-b)⁻¹*(γ-b)⁻¹)^d)^m
    let G := w'.re+(m:ℝ)-b
    have hG : 0 < G := sub_pos.mpr hGap
    refine ⟨L*‖cellMellin d γ r w‖*D*G⁻¹,by unfold L; positivity,?_⟩
    intro z hz
    have hQ : ‖(w'+(m:ℂ)-z)⁻¹‖ ≤ G⁻¹ := by
      rw [norm_inv]
      apply inv_anti₀ hG
      have hN := Complex.re_le_norm (w'+(m:ℂ)-z)
      rw [hre] at hN
      exact (show G ≤ w'.re+(m:ℝ)-z.re by unfold G; linarith [hz.2]).trans hN
    have hR : ‖backwardMellinRatio d m γ r z‖ ≤ L :=
      norm_backwardMellinRatio_le_of_re_le d m hb₁ hbγ hz.2
    simp only [backwardContourCellAmplitude,norm_mul]
    gcongr
    exact hI _ hz

theorem backwardContourCellAmplitude_at_opposite (d m : ℕ) {γ r : ℝ} (hγ : 3/2 ≤ γ)
    {w : ℂ} (hw : w.re = 1/2) (w' : ℂ) :
    backwardContourCellAmplitude d m γ r 0 w w' w =
      backwardMellinRatio d m γ r w*(w'+(m:ℂ)-w)⁻¹ := by
  have hF : cellMellin d γ r w ≠ 0 := by
    apply logGammaMellinFactor_ne_zero_of_strip
    · intro j
      linarith
    · intro j
      linarith
    · intro j he
      have e := congrArg Complex.re he
      rw [hw,Complex.ofReal_re] at e
      norm_num at e
  rw [backwardContourCellAmplitude,backwardContourCellMellinInverse_zero]
  change (backwardMellinRatio d m γ r w*cellMellin d γ r w)*(cellMellin d γ r w)⁻¹ * _ = _
  rw [mul_assoc (backwardMellinRatio d m γ r w),mul_inv_cancel₀ hF,mul_one]

/-- The two sides of the translated Gamma cell give its exact circle
integral in recentered coordinates. -/
theorem circleIntegral_backwardContourCell_eq_gamma_verticalSub (n m : ℕ) {γ : ℝ} (hγ : 3/2 ≤ γ)
    (r : ℝ) (w w' : ℂ) (hw : w.re = 1/2) (hw' : w'.re = 1/2) :
    let H := backwardContourCellIntegrand (n+1) m γ r w w'
    (∮ z in C(0,1/4), H z) =
      I*((∫ y : ℝ, H (initialVerticalPoint (1/4) y))-(∫ y : ℝ, H (initialVerticalPoint (-(1/4)) y))) := by
  intro H
  let B := backwardContourCellAmplitude (n+1) m γ r 1 w w'
  let A (z : ℂ) := ((Real.pi:ℂ)/Complex.sin ((Real.pi:ℂ)*(z-w)))*B z
  have hGap : (1/4:ℝ) < w'.re+(m:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨hD,D,hD₀,hB⟩ := backwardContourCellAmplitude_properties (n+1) m (γ := γ) (r := r) w w'
    (a := -(1/4)) (b := 1/4) (δ := 1) (by norm_num) (by linarith) (by norm_num) (by linarith) hGap
  obtain ⟨S,hS,hSin⟩ := exists_norm_inv_sin_pi_mul_bound_Icc
    (a := -(3/4)) (b := -(1/4)) (by norm_num) (by norm_num) (by norm_num)
  let C := (Real.pi*S*Real.exp (Real.pi*|w.im|))*D*(4:ℝ)^(n+1)
  have hEq (z : ℂ) : H z = A z/z^(n+1) :=
    backwardContourCellIntegrand_eq_gamma_regular (n+1) m γ r w w' z
  have hA (z : ℂ) (hz : z.re ∈ Icc (-(1/4:ℝ)) (1/4)) : AnalyticAt ℂ A z := by
    have hRe : (z-w).re < 0 := by rw [Complex.sub_re,hw]; linarith [hz.2]
    have hS₀ := complex_sin_pi_mul_ne_zero_of_strip (z := z-w)
      (by rw [Complex.sub_re,hw]; linarith [hz.1]) (hRe.trans zero_lt_one)
      (fun e ↦ hRe.ne (by rw [e,Complex.zero_re]))
    have hAnalytic : AnalyticAt ℂ (fun v : ℂ ↦ Complex.sin ((Real.pi:ℂ)*(v-w))) z := by fun_prop
    exact (analyticAt_const.div hAnalytic hS₀).mul (hD z hz)
  have hEnv (z : ℂ) (hz : z.re ∈ Icc (-(1/4:ℝ)) (1/4)) (hn : 1/4 ≤ ‖z‖) :
      ‖H z‖ ≤ C*Real.exp (-Real.pi*|z.im|) := by
    have hSin₁ := hSin (z-w)
      (by rw [Complex.sub_re,hw]; exact ⟨by linarith [hz.1],by linarith [hz.2]⟩)
    have hSin₂ : ‖(Complex.sin ((Real.pi:ℂ)*(z-w)))⁻¹‖ ≤
        S*Real.exp (Real.pi*|w.im|)*Real.exp (-Real.pi*|z.im|) := by
      refine hSin₁.trans ?_
      rw [mul_assoc,← Real.exp_add]
      gcongr
      rw [Complex.sub_im]
      have h := abs_sub_abs_le_abs_sub z.im w.im
      nlinarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
    have hInv : ‖z⁻¹‖ ≤ 4 := by
      rw [norm_inv]
      simpa only [inv_div,div_one] using inv_anti₀ (by norm_num : (0:ℝ) < 1/4) hn
    rw [hEq]
    simp only [A,div_eq_mul_inv,norm_mul,← inv_pow,norm_pow,
      Complex.norm_of_nonneg Real.pi_pos.le]
    calc
      _ ≤ Real.pi*(S*Real.exp (Real.pi*|w.im|)*Real.exp (-Real.pi*|z.im|))*D*(4:ℝ)^(n+1) := by
        apply mul_le_mul
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hSin₂ Real.pi_pos.le) (hB _ hz)
            (norm_nonneg _) (by positivity)
        · exact pow_le_pow_left₀ (norm_nonneg _) hInv _
        · positivity
        · positivity
      _ = _ := by unfold C; ring
  apply cell_circle_eq_verticalSub_of_expTail A H n hEq hA
  · intro x y hx
    refine (hEnv _ (by rw [cellVertical_re]; exact abs_le.mp hx.le) ?_).trans_eq ?_
    · simpa only [cellVertical_re,hx] using Complex.abs_re_le_norm (cellVertical x y)
    · rw [cellVertical_im]
  · intro z hz hy
    exact hEnv z hz ((by norm_num : (1/4:ℝ) ≤ 1).trans (hy.trans (Complex.abs_im_le_norm z)))

private theorem backwardMellinRatio_ne_zero_cell (d m : ℕ) {γ r : ℝ}
    (hr : 0 < r) {z : ℂ} (hz : z.re < 1) (hγ : z.re < γ) :
    backwardMellinRatio d m γ r z ≠ 0 := by
  unfold backwardMellinRatio
  refine mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne')) ?_
  apply Finset.prod_ne_zero_iff.mpr
  intro l _
  refine pow_ne_zero _ (inv_ne_zero (mul_ne_zero (sub_ne_zero.mpr ?_) (sub_ne_zero.mpr ?_)))
  · intro e
    have h := congrArg Complex.re e
    simp only [Nat.cast_add, Nat.cast_one, Complex.add_re, Complex.natCast_re, Complex.one_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) l]
  · intro e
    have h := congrArg Complex.re e
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) l]

private theorem cellSin_sub_nat_mul_pi (z : ℂ) (m : ℕ) :
    Complex.sin (z-(m:ℂ)*(Real.pi:ℂ)) = (-1:ℂ)^m*Complex.sin z := by
  have he : z-(m:ℂ)*(Real.pi:ℂ) = -((m:ℂ)*(Real.pi:ℂ))+z := by ring
  rw [he,Complex.sin_add,Complex.sin_neg,Complex.sin_nat_mul_pi,neg_zero,zero_mul,zero_add,
    Complex.cos_neg,← Complex.ofReal_natCast,← Complex.ofReal_mul,
    ← Complex.ofReal_cos,Real.cos_nat_mul_pi,Complex.ofReal_pow,Complex.ofReal_neg,
    Complex.ofReal_one]

/-- Exact recentering across any integer number of backward Mellin shifts,
including points where the Gamma factor vanishes. -/
theorem logGammaContourPair_sub_nat_eq_backwardContourCell (d m : ℕ) {γ r : ℝ}
    (hr : 0 < r) {w w' z : ℂ} (hz : z.re < 1) (hγ : z.re < γ) :
    logGammaContourPair (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r w w' (z-(m:ℂ)) =
      (-1:ℂ)^m*backwardContourCellIntegrand d m γ r w w' z := by
  let F := cellMellin d γ r
  let R := backwardMellinRatio d m γ r z
  have hF : F z = R*F (z-(m:ℂ)) :=
    homogeneousMellinFactor_eq_backwardRatio_mul d m hr hz hγ
  have hR : R ≠ 0 := backwardMellinRatio_ne_zero_cell d m hr hz hγ
  have hDiv : (F (z-(m:ℂ)))⁻¹ = R*(F z)⁻¹ := by
    rw [hF,mul_inv,← mul_assoc,mul_inv_cancel₀ hR,one_mul]
  have hSin : Complex.sin ((Real.pi:ℂ)*(z-(m:ℂ)-w)) =
      (-1:ℂ)^m*Complex.sin ((Real.pi:ℂ)*(z-w)) := by
    rw [show (Real.pi:ℂ)*(z-(m:ℂ)-w) = (Real.pi:ℂ)*(z-w)-(m:ℂ)*(Real.pi:ℂ) by ring]
    exact cellSin_sub_nat_mul_pi _ _
  have hInv : (((-1:ℂ)^m)⁻¹) = (-1:ℂ)^m := by
    simp only [← inv_pow,inv_neg,inv_one]
  change ((Real.pi:ℂ)/Complex.sin ((Real.pi:ℂ)*(z-(m:ℂ)-w)))*F w/
      (F (z-(m:ℂ))*(w'-(z-(m:ℂ)))) =
    (-1:ℂ)^m*(R*(((Real.pi:ℂ)/Complex.sin ((Real.pi:ℂ)*(z-w)))*F w/
      (F z*(w'+(m:ℂ)-z))))
  rw [hSin,show w'-(z-(m:ℂ)) = w'+(m:ℂ)-z by ring]
  simp only [div_eq_mul_inv,mul_inv,hInv,hDiv]
  ring

/-- Recenter the vertical integral along a backward-shifted contour. -/
theorem integral_logGammaContourPair_sub_nat_eq_backwardContourCell (d m : ℕ)
    {γ r a : ℝ} (hr : 0 < r) (ha : a < 1) (haγ : a < γ) (w w' : ℂ) :
    (∫ y : ℝ, logGammaContourPair (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r w w'
      (initialVerticalPoint (a-(m:ℝ)) y)) =
    (-1:ℂ)^m*(∫ y : ℝ, backwardContourCellIntegrand d m γ r w w' (initialVerticalPoint a y)) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have he : initialVerticalPoint (a-(m:ℝ)) y = initialVerticalPoint a y-(m:ℂ) := by
    simp only [initialVerticalPoint,Complex.ofReal_sub,Complex.ofReal_natCast]
    ring
  rw [he]
  exact logGammaContourPair_sub_nat_eq_backwardContourCell d m hr
    (by change (cellVertical a y).re < 1; rwa [cellVertical_re])
    (by change (cellVertical a y).re < γ; rwa [cellVertical_re])

end HalfSpaceKPZ.Polymer
