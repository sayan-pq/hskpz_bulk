import AggarwalHuang.HermiteWaveProjection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Dividing the count variance into a local window and separated regions
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open scoped Interval Topology

noncomputable section

private theorem hermiteWaveKernel_sq_le_Wronskian (n : ℕ) {x y : ℝ} (hxy : y < x) :
    let A (z : ℝ) := hermiteWave (n+1) z ^ 2
    let B (z : ℝ) := (deriv (hermiteWave (n+1)) z)^2
    hermiteWaveKernel (n+1) x y^2 ≤
      3*((A x*B y+B x*A y)/(x-y)^2)+(3/4)*A x*A y := by
  intro A B
  let v := hermiteWave (n+1)
  let w := deriv v
  let a := v x*w y/(x-y)
  let b := w x*v y/(x-y)
  let c := v x*v y/2
  have hDiff : x-y ≠ 0 := sub_ne_zero.mpr hxy.ne'
  have hK : hermiteWaveKernel (n+1) x y = a-b-c := by
    apply mul_right_cancel₀ hDiff
    rw [mul_comm (hermiteWaveKernel _ _ _) (x-y),hermiteWaveKernel_mul_sub]
    unfold a b c v w
    field_simp
    ring
  rw [hK]
  have h : (a-b-c)^2 ≤ 3*(a^2+b^2+c^2) := by
    nlinarith only [sq_nonneg (a+b),sq_nonneg (a+c),sq_nonneg (b-c)]
  refine h.trans_eq ?_
  unfold a b c A B v w
  simp only [div_pow]
  ring

private theorem integral_Ioc_inv_sub_sq_le {a s x : ℝ} (hax : a ≤ s) (hsx : s < x) :
    (∫ y in Ioc a s, ((x-y)^2)⁻¹) ≤ (x-s)⁻¹ := by
  rw [← intervalIntegral.integral_of_le hax]
  have hF (y : ℝ) (hy : y ∈ Icc a s) :
      HasDerivAt (fun z => (x-z)⁻¹) (((x-y)^2)⁻¹) y := by
    have hPos : x-y ≠ 0 := sub_ne_zero.mpr (hy.2.trans_lt hsx).ne'
    convert ((hasDerivAt_const y x).sub (hasDerivAt_id y)).inv hPos using 1
    · rfl
    · simp [div_eq_mul_inv]
  have hCont : ContinuousOn (fun y => ((x-y)^2)⁻¹) (Icc a s) := by
    refine ((continuousOn_const.sub continuousOn_id).pow 2).inv₀ ?_
    exact fun y hy => pow_ne_zero _ (sub_ne_zero.mpr (hy.2.trans_lt hsx).ne')
  have hFT : (∫ y in a..s, ((x-y)^2)⁻¹) = (x-s)⁻¹-(x-a)⁻¹ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le hax])
      (hCont.intervalIntegrable_of_Icc hax)
  rw [hFT]
  exact sub_le_self _ (inv_nonneg.mpr (sub_nonneg.mpr (hax.trans hsx.le)))

private theorem integral_Ioc_inv_sub {s ℓ d : ℝ} (hℓ : 0 < ℓ) (hld : ℓ ≤ d) :
    (∫ x in Ioc (s+ℓ) (s+d), (x-s)⁻¹) = Real.log (d/ℓ) := by
  rw [← intervalIntegral.integral_of_le (add_le_add_right hld s)]
  have hT := intervalIntegral.integral_comp_sub_right
    (a := s+ℓ) (b := s+d) (fun x : ℝ => x⁻¹) s
  rw [add_sub_cancel_left,add_sub_cancel_left,integral_inv_of_pos hℓ (hℓ.trans_le hld)] at hT
  exact hT

private theorem hermite_count_variance_separated (n : ℕ) {s d : ℝ} (hd : 0 < d)
    {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hSub : S ⊆ Ioi s) (hSep : ∀ x ∈ S, ∀ y ∈ T, d ≤ x-y) :
    let A (z : ℝ) := hermiteWave (n+1) z ^ 2
    let B (z : ℝ) := (deriv (hermiteWave (n+1)) z)^2
    (∫ x in S, (∫ y in T, hermiteWaveKernel (n+1) x y ^ 2)) ≤
      (3/d^2)*((∫ x in Ioi s, A x)*(∫ y, B y)+(∫ x in Ioi s, B x)*(∫ y, A y))+
        (3/4)*(∫ x in Ioi s, A x)*(∫ y, A y) := by
  intro A B
  let a := ∫ y, A y
  let b := ∫ y, B y
  have hA : Integrable A volume := integrable_sq_hermiteWave _
  have hB : Integrable B volume := integrable_sq_deriv_hermiteWave _
  have hAn (z : ℝ) : 0 ≤ A z := sq_nonneg _
  have hBn (z : ℝ) : 0 ≤ B z := sq_nonneg _
  have ha : 0 ≤ a := integral_nonneg hAn
  have hb : 0 ≤ b := integral_nonneg hBn
  let J (x : ℝ) := (3/d^2)*(A x*b+B x*a)+(3/4)*A x*a
  have hJ : Integrable J volume :=
    (((hA.mul_const b).add (hB.mul_const a)).const_mul (3/d^2)).add
      (((hA.const_mul (3/4)).mul_const a))
  have hInner (x : ℝ) (hx : x ∈ S) :
      (∫ y in T, hermiteWaveKernel (n+1) x y^2) ≤ J x := by
    let L (y : ℝ) := (3/d^2)*(A x*B y+B x*A y)+(3/4)*A x*A y
    have hL : Integrable L volume :=
      (((hB.const_mul (A x)).add (hA.const_mul (B x))).const_mul (3/d^2)).add (hA.const_mul _)
    have hKL (y : ℝ) (hy : y ∈ T) : hermiteWaveKernel (n+1) x y ^ 2 ≤ L y := by
      have hxy : y < x := sub_pos.mp (hd.trans_le (hSep x hx y hy))
      have hK := hermiteWaveKernel_sq_le_Wronskian n hxy
      dsimp only at hK
      refine hK.trans ?_
      refine add_le_add_left ?_ _
      have hp := pow_le_pow_left₀ hd.le (hSep x hx y hy) 2
      have hN : 0 ≤ A x*B y+B x*A y := by positivity
      have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hN (pow_pos hd _) hp)
        (show (0:ℝ) ≤ 3 by norm_num)
      exact h.trans_eq (by ring)
    have hM := setIntegral_mono_on (integrable_sq_hermiteWaveKernel_right _ _).restrict hL.restrict hT hKL
    refine hM.trans ((setIntegral_le_integral hL (ae_of_all _ fun y => by unfold L; positivity)).trans_eq ?_)
    unfold L J
    have hSum : Integrable (fun y => A x*B y+B x*A y) volume :=
      (hB.const_mul (A x)).add (hA.const_mul (B x))
    rw [integral_add (hSum.const_mul (3/d^2)) (hA.const_mul ((3/4)*A x)),
      integral_const_mul,integral_add (hB.const_mul (A x)) (hA.const_mul (B x)),
      integral_const_mul,integral_const_mul,integral_const_mul]
  have hM := setIntegral_mono_on (integrable_integral_sq_hermiteWaveKernel _ T).restrict hJ.restrict hS hInner
  refine hM.trans ((setIntegral_mono_set hJ.restrict
    (ae_of_all _ fun x => by unfold J; positivity)
    (ae_of_all _ fun z => show z ∈ S → z ∈ Ioi s from @hSub z)).trans_eq ?_)
  change (∫ x in Ioi s, J x) = _
  unfold J
  have hSum : Integrable (fun x => A x*b+B x*a) (volume.restrict (Ioi s)) :=
    ((hA.mul_const b).add (hB.mul_const a)).restrict
  have hTerm : Integrable (fun x => (3/4:ℝ)*A x*a) (volume.restrict (Ioi s)) :=
    ((hA.const_mul (3/4)).mul_const a).restrict
  rw [integral_add (hSum.const_mul (3/d^2)) hTerm,integral_const_mul,
    integral_add (hA.mul_const b).restrict (hB.mul_const a).restrict,
    integral_mul_const,integral_mul_const,integral_mul_const,integral_const_mul]

/-- The near part of the variance uses the projection identity and the
intermediate part uses the Wronskian, with the diagonal cut out. -/
theorem gueCountVarianceProxy_le_window (n : ℕ) (s : ℝ) {ρ ℓ d C : ℝ}
    (hρ : 0 < ρ) (hℓ : 0 < ℓ) (hld : ℓ ≤ d) (hC : 0 ≤ C)
    (hWave : ∀ x ∈ Icc (s-d) (s+d), hermiteWave (n+1) x ^ 2 ≤ C/ρ ∧
      (deriv (hermiteWave (n+1)) x)^2 ≤ C*ρ)
    (hDiag : ∀ x ∈ Icc s (s+ℓ), hermiteWaveKernel (n+1) x x ≤ C*ρ) :
    let A (z : ℝ) := hermiteWave (n+1) z ^ 2
    let B (z : ℝ) := (deriv (hermiteWave (n+1)) z)^2
    let P := (3/d^2)*((∫ x in Ioi s, A x)*(∫ y, B y)+(∫ x in Ioi s, B x)*(∫ y, A y))+
      (3/4)*(∫ x in Ioi s, A x)*(∫ y, A y)
    gueCountVarianceProxy (n+1) s ≤ C*ρ*ℓ+6*C^2*Real.log (d/ℓ)+
      (3/4)*(∫ x in Ioi s, A x)*(∫ y, A y)+2*P := by
  intro A B P
  let I := Ioc s (s+ℓ)
  let J := Ioc (s+ℓ) (s+d)
  let O := Ioi (s+d)
  let N := Ioc (s-d) s
  let F := Iic (s-d)
  let T := Iic s
  let K (x y : ℝ) := hermiteWaveKernel (n+1) x y ^ 2
  let G (x : ℝ) := ∫ y in T, K x y
  have hd := hℓ.trans_le hld
  have hI : Integrable G volume := integrable_integral_sq_hermiteWaveKernel _ _
  have hK (x : ℝ) : Integrable (K x) volume := integrable_sq_hermiteWaveKernel_right _ _
  have hA : Integrable A volume := integrable_sq_hermiteWave _
  have hB : Integrable B volume := integrable_sq_deriv_hermiteWave _
  have hNear : (∫ x in I, G x) ≤ C*ρ*ℓ := by
    have hc : IntegrableOn (fun _ => C*ρ) I volume := integrableOn_const (by
      simp [I,Real.volume_Ioc])
    have h := setIntegral_mono_on hI.restrict hc measurableSet_Ioc
      (fun x (hx : x ∈ I) =>
        (integralOn_sq_hermiteWaveKernel_right_le_diag _ _ _).trans (hDiag x ⟨hx.1.le,hx.2⟩))
    refine h.trans_eq ?_
    rw [← intervalIntegral.integral_of_le (show s ≤ s+ℓ by linarith),intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have hOut : (∫ x in O, G x) ≤ P :=
    hermite_count_variance_separated n hd measurableSet_Ioi measurableSet_Iic
      (fun x (hx : x ∈ O) => by have hh := mem_Ioi.mp hx; exact mem_Ioi.mpr (by linarith))
      (fun x (hx : x ∈ O) y (hy : y ∈ T) => by
        have hh := mem_Ioi.mp hx
        have hh' := mem_Iic.mp hy
        linarith only [hh,hh'])
  have hFar : (∫ x in J, (∫ y in F, K x y)) ≤ P :=
    hermite_count_variance_separated n hd measurableSet_Ioc measurableSet_Iic
      (fun x (hx : x ∈ J) => mem_Ioi.mpr (by linarith only [hx.1,hℓ]))
      (fun x (hx : x ∈ J) y (hy : y ∈ F) => by linarith only [hx.1,mem_Iic.mp hy,hℓ])
  let a := ∫ y, A y
  let H (x : ℝ) := 6*C^2*(x-s)⁻¹+(3/4)*A x*a
  have hH (x : ℝ) (hx : x ∈ J) : (∫ y in N, K x y) ≤ H x := by
    have hsx : s < x := by linarith only [hx.1,hℓ]
    have hxW : x ∈ Icc (s-d) (s+d) := ⟨by linarith only [hx.1,hd,hℓ],hx.2⟩
    obtain ⟨hxA,hxB⟩ := hWave x hxW
    let Bnd (y : ℝ) := 6*C^2*((x-y)^2)⁻¹+(3/4)*A x*A y
    have hInv : IntegrableOn (fun y => ((x-y)^2)⁻¹) N volume := by
      change IntegrableOn _ (Ioc (s-d) s) volume
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_le_self s hd.le)).mp
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (sub_le_self s hd.le)]
      exact ((continuousOn_const.sub continuousOn_id).pow 2).inv₀ fun y hy =>
        pow_ne_zero _ (sub_ne_zero.mpr (hy.2.trans_lt hsx).ne')
    have hBnd : IntegrableOn Bnd N volume := (hInv.const_mul _).add (hA.restrict.const_mul _)
    have hDom (y : ℝ) (hy : y ∈ N) : K x y ≤ Bnd y := by
      have hyW : y ∈ Icc (s-d) (s+d) := ⟨hy.1.le,by linarith only [hy.2,hd]⟩
      obtain ⟨hyA,hyB⟩ := hWave y hyW
      have hK' := hermiteWaveKernel_sq_le_Wronskian n (hy.2.trans_lt hsx)
      have hP : A x*B y+B x*A y ≤ 2*C^2 := by
        have h₁ := mul_le_mul hxA hyB (sq_nonneg _) (by positivity : 0 ≤ C/ρ)
        have h₂ := mul_le_mul hxB hyA (sq_nonneg _) (by positivity : 0 ≤ C*ρ)
        change A x*B y ≤ (C/ρ)*(C*ρ) at h₁
        change B x*A y ≤ (C*ρ)*(C/ρ) at h₂
        exact (add_le_add h₁ h₂).trans_eq (by field_simp; ring)
      refine hK'.trans (add_le_add_left ?_ _)
      have h := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hP (sq_nonneg (x-y))) (show (0:ℝ) ≤ 3 by norm_num)
      exact h.trans_eq (by simp [div_eq_mul_inv]; ring)
    have hM := setIntegral_mono_on (hK x).restrict hBnd measurableSet_Ioc hDom
    refine hM.trans ?_
    unfold Bnd H
    rw [integral_add (hInv.const_mul _) (hA.restrict.const_mul _),integral_const_mul,integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (integral_Ioc_inv_sub_sq_le (sub_le_self s hd.le) hsx)
      (by positivity)) (mul_le_mul_of_nonneg_left (setIntegral_le_integral hA
      (ae_of_all _ fun _ => sq_nonneg _)) (by positivity))
  have hInvJ : IntegrableOn (fun x => (x-s)⁻¹) J volume := by
    change IntegrableOn _ (Ioc (s+ℓ) (s+d)) volume
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (add_le_add_right hld s)).mp
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (add_le_add_right hld s)]
    exact (continuousOn_id.sub continuousOn_const).inv₀ fun x hx =>
      sub_ne_zero.mpr (show s < x by linarith only [hx.1,hℓ]).ne'
  have hMid : (∫ x in J, (∫ y in N, K x y)) ≤
      6*C^2*Real.log (d/ℓ)+(3/4)*(∫ x in Ioi s, A x)*a := by
    have hInt := (integrable_integral_sq_hermiteWaveKernel (n+1) N).restrict (s := J)
    have hHInt : IntegrableOn H J volume := (hInvJ.const_mul _).add
      ((hA.restrict.const_mul (3/4)).mul_const a)
    refine (setIntegral_mono_on hInt hHInt measurableSet_Ioc hH).trans ?_
    unfold H
    rw [integral_add (hInvJ.const_mul _) ((hA.restrict.const_mul (3/4)).mul_const a),
      integral_const_mul,integral_Ioc_inv_sub hℓ hld,integral_mul_const,integral_const_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hA.restrict (ae_of_all _ fun _ => sq_nonneg _)
        (ae_of_all _ fun x (hx : x ∈ J) => mem_Ioi.mpr (by linarith only [hx.1,hℓ]))) (by norm_num))
      (integral_nonneg fun _ => sq_nonneg _)) _
  have hT_eq : F ∪ N = T := by
    ext y
    constructor <;> intro hy
    · rcases hy with hy | hy
      · exact mem_Iic.mpr ((mem_Iic.mp hy).trans (sub_le_self s hd.le))
      · exact hy.2
    · by_cases h : y ≤ s-d
      · exact Or.inl h
      · exact Or.inr ⟨lt_of_not_ge h, hy⟩
  have hIJ_eq : I ∪ J = Ioc s (s+d) := by
    exact Ioc_union_Ioc_eq_Ioc (by linarith) (add_le_add_right hld s)
  have hAll : (I ∪ J) ∪ O = Ioi s := by rw [hIJ_eq,Ioc_union_Ioi_eq_Ioi (by linarith)]
  have hDisjFN : Disjoint F N := Set.disjoint_left.mpr fun _ hf hn =>
    (not_lt_of_ge (mem_Iic.mp hf)) hn.1
  have hDisjIJ : Disjoint I J := Set.disjoint_left.mpr fun _ hi hj => (not_lt_of_ge hi.2) hj.1
  have hDisjO : Disjoint (I ∪ J) O := by
    rw [hIJ_eq]
    exact Set.disjoint_left.mpr fun _ hi ho => (not_lt_of_ge hi.2) ho
  have hParts : ∫ x in Ioi s, G x = (∫ x in I, G x)+(∫ x in J, G x)+(∫ x in O, G x) := by
    rw [← hAll,setIntegral_union hDisjO measurableSet_Ioi hI.restrict hI.restrict,
      setIntegral_union hDisjIJ measurableSet_Ioc hI.restrict hI.restrict]
  have hGm : (∫ x in J, G x) = (∫ x in J, (∫ y in F, K x y))+(∫ x in J, (∫ y in N, K x y)) := by
    have hEq (x : ℝ) : G x = (∫ y in F, K x y)+(∫ y in N, K x y) := by
      unfold G
      rw [← hT_eq,setIntegral_union hDisjFN measurableSet_Ioc (hK x).restrict (hK x).restrict]
    simp_rw [hEq]
    exact integral_add (integrable_integral_sq_hermiteWaveKernel _ _).restrict
      (integrable_integral_sq_hermiteWaveKernel _ _).restrict
  rw [gueCountVarianceProxy_eq_waveKernel]
  change ∫ x in Ioi s, G x ≤ _
  rw [hParts,hGm]
  have h := add_le_add (add_le_add hNear (add_le_add hFar hMid)) hOut
  exact h.trans_eq (by unfold a; ring)

end
end AggarwalHuang
