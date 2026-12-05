module

public import HalfSpaceKPZ.Polymer.ACQCircleNodeResidues
public import HalfSpaceKPZ.Polymer.VerticalLaurentPole
import HalfSpaceKPZ.Polymer.ComplexSineStripBound
import HalfSpaceKPZ.Polymer.ACQSquareMomentBounds

/-! # The two vertical sides of the initial square Mellin pairing -/

public section

open Filter Finset MeasureTheory Set Real
open scoped Topology ComplexConjugate

namespace HalfSpaceKPZ.Polymer

private theorem analyticAt_Gamma_halfPlane {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ Complex.Gamma z := by
  let S : Set ℂ := {w | 0 < w.re}
  have hs : IsOpen S := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ Complex.Gamma S := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    apply Complex.differentiableAt_Gamma
    intro m hm
    have he := congrArg Complex.re hm
    simp only [Complex.neg_re,Complex.natCast_re] at he
    change 0 < w.re at hw
    linarith [Nat.cast_nonneg (α := ℝ) m]
  exact hd.analyticAt (hs.mem_nhds hz)

private theorem analyticAt_homogeneous_numerator (d : ℕ) (γ r : ℝ) {v w w' : ℂ}
    (hγ : 3/2 ≤ γ) (hw : w.re = 1/2) (hw' : w'.re = 1/2)
    (hv : v.re ∈ Set.Icc (-(1/4)) (1/4)) :
    let G := logGammaRegularFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r
    let F := logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r
    AnalyticAt ℂ (fun z ↦ (((π:ℂ)/Complex.sin ((π:ℂ)*(z-w)))*F w)/(G z*(w'-z))) v := by
  intro G F
  have h₁ : 0 < ((γ:ℂ)-v).re := by rw [Complex.sub_re,Complex.ofReal_re]; linarith [hv.2]
  have h₂ : 0 < (v+1).re := by rw [Complex.add_re,Complex.one_re]; linarith [hv.1]
  have hΓ₁ : AnalyticAt ℂ (fun z : ℂ ↦ Complex.Gamma ((γ:ℂ)-z)) v :=
    (analyticAt_Gamma_halfPlane h₁).comp (by fun_prop)
  have hΓ₂ : AnalyticAt ℂ (fun z : ℂ ↦ Complex.Gamma (z+1)) v :=
    (analyticAt_Gamma_halfPlane h₂).comp (f := fun z : ℂ ↦ z+1) (by fun_prop)
  have hΓ₂' := hΓ₂.inv (Complex.Gamma_ne_zero_of_re_pos h₂)
  have hSimple (z : ℂ) : G z = Complex.exp ((log r:ℂ)*z)*
      Complex.Gamma ((γ:ℂ)-z)^d*((Complex.Gamma (z+1))⁻¹)^d := by
    simp [G,logGammaRegularFactor]
  have hG : AnalyticAt ℂ G v := by
    rw [show G = _ from funext hSimple]
    exact ((show AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp ((log r:ℂ)*z)) v by fun_prop).mul
      (hΓ₁.pow d)).mul (hΓ₂'.pow d)
  have hG₀ : G v ≠ 0 := by
    rw [hSimple]
    exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ (Complex.Gamma_ne_zero_of_re_pos h₁)))
      (pow_ne_zero _ (inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos h₂)))
  have hSW : (v-w).re < 0 := by rw [Complex.sub_re,hw]; linarith [hv.2]
  have hS : Complex.sin ((π:ℂ)*(v-w)) ≠ 0 :=
    complex_sin_pi_mul_ne_zero_of_strip (by rw [Complex.sub_re,hw]; linarith [hv.1])
      (hSW.trans zero_lt_one) (fun h ↦ hSW.ne (by rw [h,Complex.zero_re]))
  have hW : w'-v ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    rw [Complex.sub_re,hw',Complex.zero_re] at he
    linarith [hv.2]
  exact (((show AnalyticAt ℂ (fun _ : ℂ ↦ (π:ℂ)) v by fun_prop).div
    (by fun_prop) hS).mul (by fun_prop)).div (hG.mul (by fun_prop)) (mul_ne_zero hG₀ hW)

private theorem norm_homogeneous_regular_inv_uniform (d : ℕ) {γ : ℝ} (hγ : 3/2 ≤ γ)
    (r : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ v : ℂ, v.re ∈ Set.Icc (-(1/4)) (1/4) →
      ‖(logGammaRegularFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r v)⁻¹‖ ≤ C := by
  let J (x : ℝ) := Real.Gamma (1+x)/Real.Gamma (γ-x)
  have hJ : ContinuousOn J (Set.Icc (-(1/4)) (1/4)) := by
    intro x hx
    have hD (t : ℝ) (ht : 0 < t) : ContinuousAt Real.Gamma t := by
      have hd : DifferentiableAt ℝ Real.Gamma t := by
        apply Real.differentiableAt_Gamma
        intro m hm
        linarith [Nat.cast_nonneg (α := ℝ) m]
      exact hd.continuousAt
    have h₁ := hD (1+x) (by linarith [hx.1])
    have h₂ := hD (γ-x) (by linarith [hx.2])
    exact ((h₁.comp' (f := fun u : ℝ ↦ 1+u) (by fun_prop)).div
      (h₂.comp' (f := fun u : ℝ ↦ γ-u) (by fun_prop))
      (Real.Gamma_pos_of_pos (by linarith [hx.2])).ne').continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hJ
  let U := 1+|B|
  have hU : 0 < U := by unfold U; positivity
  let C := exp (|log r|/4)*U^d
  refine ⟨C,by positivity,?_⟩
  intro v hv
  let x := v.re
  let y := v.im
  have hArg₁ : v+1 = ((1+x:ℝ):ℂ)+(y:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [x,y,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    ring
  have hArg₂ : (γ:ℂ)-v = conj (((γ-x:ℝ):ℂ)+(y:ℂ)*Complex.I) := by
    apply Complex.ext <;> simp [x,y,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im]
  have hQ := norm_Gamma_vertical_div_Gamma_le (u := 1+x) (v := γ-x)
    (by dsimp [x]; linarith [hv.1]) (by dsimp [x]; linarith [hv.2]) y
  have hGp := Real.Gamma_pos_of_pos (show 0 < 1+x by dsimp [x]; linarith [hv.1])
  have hGq := Real.Gamma_pos_of_pos (show 0 < γ-x by dsimp [x]; linarith [hv.2])
  have hCq : 0 < ‖Complex.Gamma ((γ:ℂ)-v)‖ := norm_pos_iff.mpr
    (Complex.Gamma_ne_zero_of_re_pos (by rw [Complex.sub_re,Complex.ofReal_re]; linarith [hv.2]))
  rw [← hArg₁] at hQ
  have hQc : ‖Complex.Gamma ((γ:ℂ)-v)‖ =
      ‖Complex.Gamma (((γ-x:ℝ):ℂ)+(y:ℂ)*Complex.I)‖ := by
    rw [hArg₂,Complex.Gamma_conj,Complex.norm_conj]
  rw [← hQc] at hQ
  have hΓ : ‖Complex.Gamma (v+1)‖/‖Complex.Gamma ((γ:ℂ)-v)‖ ≤ U := by
    have hh : ‖Complex.Gamma (v+1)‖/‖Complex.Gamma ((γ:ℂ)-v)‖ ≤ J x :=
      (div_le_div_iff₀ hCq hGq).mpr (by
        simpa only [J,mul_comm (Real.Gamma (1+x))] using (div_le_div_iff₀ hGp hGq).mp hQ)
    exact hh.trans ((hB (mem_image_of_mem J hv)).trans (by unfold U; linarith [le_abs_self B]))
  have hE : ‖(Complex.exp ((log r:ℂ)*v))⁻¹‖ ≤ exp (|log r|/4) := by
    rw [← Complex.exp_neg,Complex.norm_exp,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    apply Real.exp_le_exp.mpr
    have hx : |v.re| ≤ 1/4 := abs_le.mpr hv
    calc
      _ ≤ |log r * v.re| := neg_le_abs _
      _ = |log r| * |v.re| := abs_mul _ _
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hx (abs_nonneg (log r))]
  simp only [logGammaRegularFactor,Complex.ofReal_zero,sub_zero,prod_const,card_univ,Fintype.card_fin,
    mul_inv,inv_pow,inv_inv,norm_mul,norm_pow,norm_inv]
  calc
    _ = ‖(Complex.exp ((log r:ℂ)*v))⁻¹‖*(‖Complex.Gamma (v+1)‖/‖Complex.Gamma ((γ:ℂ)-v)‖)^d := by
      simp only [norm_inv,div_eq_mul_inv,mul_pow]; ring
    _ ≤ C := mul_le_mul hE (pow_le_pow_left₀ (by positivity) hΓ _) (by positivity) (by positivity)

private theorem exists_homogeneous_pair_envelope (n : ℕ) {γ : ℝ} (hγ : 3/2 ≤ γ)
    (r : ℝ) (w w' : ℂ) (hw : w.re = 1/2) (hw' : w'.re = 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℂ, v.re ∈ Set.Icc (-(1/4)) (1/4) → 1/4 ≤ ‖v‖ →
      ‖logGammaContourPair (fun _ : Fin (n+1) ↦ 0) (fun _ ↦ γ) r w w' v‖ ≤
        C*exp (-π*|v.im|) := by
  obtain ⟨D,hD,hG⟩ := norm_homogeneous_regular_inv_uniform (n+1) hγ r
  obtain ⟨S,hS,hSine⟩ := exists_norm_inv_sin_pi_mul_bound_Icc
    (a := -(3/4)) (b := -(1/4)) (by norm_num) (by norm_num) (by norm_num)
  let F := logGammaMellinFactor (fun _ : Fin (n+1) ↦ 0) (fun _ ↦ γ) r
  let C := π*S*exp (π*|w.im|)*‖F w‖*(4:ℝ)^(n+1)*D*4
  refine ⟨C,by positivity,?_⟩
  intro v hv hvn
  have hSin := hSine (v-w) (by rw [Complex.sub_re,hw]; constructor <;> linarith [hv.1,hv.2])
  have hS' : ‖(Complex.sin ((π:ℂ)*(v-w)))⁻¹‖ ≤ S*exp (π*|w.im|)*exp (-π*|v.im|) := by
    refine hSin.trans ?_
    rw [mul_assoc,← exp_add]
    gcongr
    rw [Complex.sub_im]
    have hh := abs_sub_abs_le_abs_sub v.im w.im
    nlinarith [mul_le_mul_of_nonneg_left hh pi_pos.le]
  have hW : ‖(w'-v)⁻¹‖ ≤ 4 := by
    rw [norm_inv]
    have h := Complex.abs_re_le_norm (w'-v)
    rw [Complex.sub_re,hw'] at h
    have h' : (1/4:ℝ) ≤ ‖w'-v‖ := (by linarith [hv.2] : (1/4:ℝ) ≤ 1/2-v.re).trans
      ((le_abs_self _).trans h)
    simpa only [inv_div,div_one] using inv_anti₀ (by norm_num : 0 < (1/4:ℝ)) h'
  have hV : ‖v⁻¹‖ ≤ 4 := by
    rw [norm_inv]
    simpa only [inv_div,div_one] using inv_anti₀ (by norm_num : 0 < (1/4:ℝ)) hvn
  have hGv := hG v hv
  rw [logGammaContourPair,logGammaMellinFactor_eq_nodal_mul _ _ _ v]
  simp only [Complex.ofReal_zero,sub_zero,prod_const,card_univ,Fintype.card_fin,div_eq_mul_inv,
    mul_inv,norm_mul,← inv_pow,norm_pow,Complex.norm_of_nonneg pi_pos.le]
  calc
    _ ≤ π*(S*exp (π*|w.im|)*exp (-π*|v.im|))*‖F w‖*((4:ℝ)^(n+1)*D*4) := by gcongr
    _ = _ := by unfold C; ring

/-- For the homogeneous square, each circle pairing equals the right
vertical pairing minus the left vertical pairing in the initial strip.
This step keeps the Mellin `w` variables on their original line. -/
theorem circleIntegral_homogeneousPair_eq_initial_vertical_sub (n : ℕ) {γ : ℝ} (hγ : 3/2 ≤ γ)
    (r : ℝ) (w w' : ℂ) (hw : w.re = 1/2) (hw' : w'.re = 1/2) :
    let H := logGammaContourPair (fun _ : Fin (n+1) ↦ 0) (fun _ ↦ γ) r w w'
    (∮ v in C(0,1/4), H v) = Complex.I *
      ((∫ y : ℝ, H (((1/4:ℝ):ℂ)+(y:ℂ)*Complex.I)) -
        ∫ y : ℝ, H (((-(1/4:ℝ)):ℂ)+(y:ℂ)*Complex.I)) := by
  intro H
  let G := logGammaRegularFactor (fun _ : Fin (n+1) ↦ 0) (fun _ ↦ γ) r
  let F := logGammaMellinFactor (fun _ : Fin (n+1) ↦ 0) (fun _ ↦ γ) r
  let A (z : ℂ) := (((π:ℂ)/Complex.sin ((π:ℂ)*(z-w)))*F w)/(G z*(w'-z))
  have hA (z : ℂ) (hz₁ : -(1/4:ℝ) ≤ z.re) (hz₂ : z.re ≤ 1/4) : AnalyticAt ℂ A z :=
    analyticAt_homogeneous_numerator (n+1) γ r hγ hw hw' ⟨hz₁,hz₂⟩
  have hEq (z : ℂ) : H z = A z/z^(n+1) := by
    unfold H A F logGammaContourPair
    rw [logGammaMellinFactor_eq_nodal_mul _ _ _ z]
    simp only [Complex.ofReal_zero,sub_zero,prod_const,card_univ,Fintype.card_fin,div_div,G]
    ring_nf
  obtain ⟨C,hC,hEnvelope⟩ := exists_homogeneous_pair_envelope n hγ r w w' hw hw'
  have hRe (x y : ℝ) : ((x:ℂ)+(y:ℂ)*Complex.I).re = x := by simp [Complex.add_re,Complex.mul_re]
  have hIm (x y : ℝ) : ((x:ℂ)+(y:ℂ)*Complex.I).im = y := by simp [Complex.add_im,Complex.mul_im]
  have hV (x : ℝ) (hx : |x| = 1/4) (y : ℝ) : ‖H ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ C*exp (-π*|y|) := by
    refine (hEnvelope _ ?_ ?_).trans_eq ?_
    · rw [hRe]
      exact abs_le.mp hx.le
    · have h := Complex.abs_re_le_norm ((x:ℂ)+(y:ℂ)*Complex.I)
      simpa only [hRe,hx] using h
    · rw [hIm]
  have hI (x : ℝ) (hx : |x| = 1/4) : Integrable (fun y : ℝ ↦ H ((x:ℂ)+(y:ℂ)*Complex.I)) := by
    have hX : x ∈ Set.Icc (-(1/4:ℝ)) (1/4) := abs_le.mp hx.le
    have hZ (y : ℝ) : (x:ℂ)+(y:ℂ)*Complex.I ≠ 0 := by
      intro h
      have h₀ := congrArg Complex.re h
      rw [hRe,Complex.zero_re] at h₀
      rw [h₀,abs_zero] at hx
      norm_num at hx
    have hc : Continuous (fun y : ℝ ↦ H ((x:ℂ)+(y:ℂ)*Complex.I)) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      simp_rw [hEq]
      have hAn := hA ((x:ℂ)+(y:ℂ)*Complex.I) (by simpa only [hRe] using hX.1)
        (by simpa only [hRe] using hX.2)
      have hC : ContinuousAt (fun z : ℂ ↦ A z/z^(n+1)) ((x:ℂ)+(y:ℂ)*Complex.I) :=
        hAn.continuousAt.div (by fun_prop) (pow_ne_zero _ (hZ y))
      exact hC.comp' (f := fun v : ℝ ↦ (x:ℂ)+(v:ℂ)*Complex.I) (by fun_prop)
    have hB : Integrable (fun y : ℝ ↦ C*exp (-π*|y|)) := by
      simpa only [pow_zero,one_mul] using (integrable_one_add_abs_pow_mul_exp_neg_abs 0 pi_pos).const_mul C
    exact hB.mono' hc.aestronglyMeasurable (ae_of_all _ (hV x hx))
  have hT {s : ℕ → ℝ} (hs : Tendsto (fun n ↦ |s n|) atTop atTop) :
      Tendsto (fun n ↦ ∫ x in -(1/4:ℝ)..1/4, H ((x:ℂ)+(s n:ℂ)*Complex.I)) atTop (𝓝 0) := by
    have hE : Tendsto (fun n ↦ C*exp (-π*|s n|)*|(1/4:ℝ)- -(1/4)|) atTop (𝓝 0) := by
      have hs' := (tendsto_const_mul_atTop_of_pos pi_pos).mpr hs
      have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hs')
      simpa only [Function.comp_def,neg_mul,mul_zero,zero_mul] using (he.const_mul C).mul_const |(1/4:ℝ)- -(1/4)|
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hE
    filter_upwards [hs.eventually_ge_atTop (1/4)] with n hn
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hxx : x ∈ Set.Icc (-(1/4:ℝ)) (1/4) := by
      rw [uIoc_of_le (by norm_num : -(1/4:ℝ) ≤ 1/4)] at hx
      exact ⟨hx.1.le,hx.2⟩
    have hi := Complex.abs_im_le_norm ((x:ℂ)+(s n:ℂ)*Complex.I)
    rw [hIm] at hi
    exact (hEnvelope _ (by simpa only [hRe] using hxx) (hn.trans hi)).trans_eq (by rw [hIm])
  have hNat : Tendsto (fun n : ℕ ↦ |(n:ℝ)|) atTop atTop := by
    simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using (tendsto_natCast_atTop_atTop (R := ℝ))
  have hNneg : Tendsto (fun n : ℕ ↦ |-(n:ℝ)|) atTop atTop := by simpa only [abs_neg] using hNat
  simp_rw [hEq]
  symm
  have h := circleIntegral_div_pow_eq_verticalIntegral_sub A n (a := -(1/4)) (b := 1/4) (R := 1/4)
    (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl hA
    (by simpa only [hEq] using hI (-(1/4)) (by norm_num))
    (by simpa only [hEq] using hI (1/4) (by norm_num))
    (by simpa only [hEq,Complex.ofReal_neg] using hT (s := fun n : ℕ ↦ -(n:ℝ)) hNneg)
    (by simpa only [hEq,Complex.ofReal_natCast] using hT (s := fun n : ℕ ↦ (n:ℝ)) hNat)
  simpa only [Complex.ofReal_neg] using h

end HalfSpaceKPZ.Polymer
