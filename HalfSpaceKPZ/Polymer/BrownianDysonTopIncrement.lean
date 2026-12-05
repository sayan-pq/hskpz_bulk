module

public import HalfSpaceKPZ.Polymer.GelfandTsetlinTopGapTail
public import HalfSpaceKPZ.Polymer.BrownianKarlinMcGregor
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Lower-tail control of the top increment of a Brownian Dyson transition -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem brownianBridgeChamberSurvivalProbability_le_raise_top
    {n : ℕ} (T : ℝ≥0) (x y : Fin (n+1) → ℝ) {h : ℝ} (hh : 0 ≤ h) :
    brownianBridgeChamberSurvivalProbability T x y ≤
      brownianBridgeChamberSurvivalProbability T x (y+fun i ↦ if i = Fin.last n then h else 0) := by
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro p hp t ht i j hij
  have hi : i ≠ Fin.last n := ne_of_lt (hij.trans_le (Fin.le_last _))
  have hp' := hp t ht hij
  change brownianBridgePath T (x i) ((y+fun k ↦ if k = Fin.last n then h else 0) i) (p i) t <
    brownianBridgePath T (x j) ((y+fun k ↦ if k = Fin.last n then h else 0) j) (p j) t
  rw [Pi.add_apply,ite_eq_right hi,add_zero]
  refine hp'.trans_le ?_
  by_cases hj : j = Fin.last n
  · rw [Pi.add_apply,ite_eq_left hj]
    change bridge T (x j) (y j) (fun s (f : C(ℝ≥0,ℝ)) ↦ f s) t (p j) ≤
      bridge T (x j) (y j+h) (fun s (f : C(ℝ≥0,ℝ)) ↦ f s) t (p j)
    unfold bridge
    have h := mul_nonneg (show 0 ≤ (t:ℝ)/(T:ℝ) by positivity) hh
    linarith only [h]
  · rw [Pi.add_apply,ite_eq_right hj,add_zero]

private theorem independentHeatDensity_raise_top
    {n : ℕ} {T : ℝ≥0} (hT : 0 < T) (x y : Fin (n+1) → ℝ) (h : ℝ) :
    independentHeatDensity T x y =
      Real.exp ((2*h*(y (Fin.last n)-x (Fin.last n))+h^2)/(2*(T:ℝ)))*
        independentHeatDensity T x (y+fun i ↦ if i = Fin.last n then h else 0) := by
  unfold independentHeatDensity
  simp only [Fin.prod_univ_castSucc,Pi.add_apply,Fin.castSucc_ne_last,ite_false,add_zero,ite_true]
  rw [mul_left_comm]
  congr 1
  let u := y (Fin.last n)-x (Fin.last n)
  change heatKernel T u = Real.exp ((2*h*u+h^2)/(2*(T:ℝ)))*heatKernel T (y (Fin.last n)+h-x (Fin.last n))
  rw [show y (Fin.last n)+h-x (Fin.last n) = u+h by unfold u; ring]
  simp only [heatKernel_apply]
  rw [mul_left_comm,← Real.exp_add]
  congr 2
  have hT' : (T:ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp
  ring

/-- On arrival rows of diameter at most `D`, tilting the top endpoint
by `h` bounds the probability of a top increment at most `b`. -/
theorem brownianDysonKernel_topIncrement_le
    {n : ℕ} {T : ℝ≥0} (hT : 0 < T) {x : Fin (n+1) → ℝ} (hx : StrictMono x)
    (D b : ℝ) {h : ℝ} (hh : 0 ≤ h) (hD : 0 < D+h) :
    brownianDysonKernel T x {y | y (Fin.last n)-y 0 ≤ D ∧ y (Fin.last n)-x (Fin.last n) ≤ b} ≤
      ENNReal.ofReal (Real.exp ((2*h*b+h^2)/(2*(T:ℝ))-(n:ℝ)*h/(D+h))) := by
  let e : Fin (n+1) → ℝ := fun i ↦ if i = Fin.last n then h else 0
  let E : Set (Fin (n+1) → ℝ) := {y | y (Fin.last n)-y 0 ≤ D ∧ y (Fin.last n)-x (Fin.last n) ≤ b}
  let C := Real.exp ((2*h*b+h^2)/(2*(T:ℝ))-(n:ℝ)*h/(D+h))
  let F := brownianDysonDensity T x
  have mE : MeasurableSet E := by
    have mTop : Measurable (fun y : Fin (n+1) → ℝ ↦ y (Fin.last n)) := measurable_pi_apply _
    have mBottom : Measurable (fun y : Fin (n+1) → ℝ ↦ y 0) := measurable_pi_apply _
    exact (measurableSet_le (mTop.sub mBottom) (measurable_const (a := D))).inter
      (measurableSet_le (mTop.sub_const (x (Fin.last n))) (measurable_const (a := b)))
  have hX : 0 < (Matrix.vandermonde x).det := by
    rw [Matrix.det_vandermonde]
    exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ sub_pos.mpr (hx (Finset.mem_Ioi.mp hj))
  have hNonnegV (y : Fin (n+1) → ℝ) (hy : StrictMono y) :
      0 ≤ (Matrix.vandermonde y).det := by
    rw [Matrix.det_vandermonde]
    exact Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j hj ↦
      sub_nonneg.mpr (hy.monotone (Finset.mem_Ioi.mp hj).le)
  have hLaw (y : Fin (n+1) → ℝ) (hy : StrictMono y) : brownianDysonTransitionDensity T x y =
      (Matrix.vandermonde y).det/(Matrix.vandermonde x).det*
        (brownianBridgeChamberSurvivalProbability T x y*independentHeatDensity T x y) := by
    unfold brownianDysonTransitionDensity
    rw [brownianBridgeChamberSurvivalProbability_eq_det_div x y hx hy hT]
    have hp : 0 < independentHeatDensity T x y := Finset.prod_pos fun _ _ ↦ heatKernel_pos hT.ne' _
    rw [div_mul_cancel₀ _ hp.ne']
  have hEst (y : Fin (n+1) → ℝ) (hyE : y ∈ E) : F y ≤ ENNReal.ofReal C*F (y+e) := by
    by_cases hy : StrictMono y
    · let z := y+e
      have hz : StrictMono z := by
        intro i j hij
        have hi : i ≠ Fin.last n := ne_of_lt (hij.trans_le (Fin.le_last _))
        rw [show z i = y i by simp [z,e,Pi.add_apply,ite_eq_right hi]]
        exact (hy hij).trans_le (le_add_of_nonneg_right (by unfold e; split <;> positivity))
      have hRange (i : Fin n) : y (Fin.last n)+h-y i.castSucc ≤ D+h := by
        have hi := hy.monotone (Fin.zero_le i.castSucc)
        have hyE' : y (Fin.last n)-y 0 ≤ D := hyE.1
        linarith only [hi,hyE']
      have hV := div_le_div_of_nonneg_right (det_vandermonde_raise_top_le y (D+h) h hy hD hh hRange) hX.le
      have hS := brownianBridgeChamberSurvivalProbability_le_raise_top T x y hh
      have hDen (v : Fin (n+1) → ℝ) : 0 ≤ independentHeatDensity T x v :=
        Finset.prod_nonneg fun _ _ ↦ heatKernel_nonneg _ _
      have hH : independentHeatDensity T x y ≤
          Real.exp ((2*h*b+h^2)/(2*(T:ℝ)))*independentHeatDensity T x z := by
        rw [independentHeatDensity_raise_top hT x y h]
        apply mul_le_mul_of_nonneg_right _ (hDen z)
        apply Real.exp_le_exp.mpr
        have hb : y (Fin.last n)-x (Fin.last n) ≤ b := hyE.2
        have hb' := mul_le_mul_of_nonneg_left hb (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hh)
        exact div_le_div_of_nonneg_right (by linarith only [hb']) (by positivity)
      have hProd := mul_le_mul hS hH (hDen y)
        (show 0 ≤ brownianBridgeChamberSurvivalProbability T x z from ENNReal.toReal_nonneg)
      have hBound := mul_le_mul hV hProd
        (mul_nonneg (show 0 ≤ brownianBridgeChamberSurvivalProbability T x y from ENNReal.toReal_nonneg)
          (hDen y)) (div_nonneg (mul_nonneg (Real.exp_nonneg _) (hNonnegV z hz)) hX.le)
      change brownianDysonDensity T x y ≤ ENNReal.ofReal C*brownianDysonDensity T x z
      rw [brownianDysonDensity,ite_eq_left hy,brownianDysonDensity,ite_eq_left hz,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      rw [hLaw y hy,hLaw z hz]
      rw [sub_eq_add_neg,Real.exp_add]
      convert hBound using 1; ring
    · simp [F,brownianDysonDensity,hy]
  have hMP : MeasurePreserving (fun y ↦ y+e) volume volume := measurePreserving_add_right volume e
  have mShift : MeasurableEmbedding (fun y ↦ y+e) := (MeasurableEquiv.addRight e).measurableEmbedding
  have mF : Measurable F := (measurable_brownianDysonDensity T).comp (measurable_const.prodMk measurable_id)
  change brownianDysonKernel T x E ≤ ENNReal.ofReal C
  rw [brownianDysonKernel_apply_of_strictMono T hx,withDensity_apply _ mE]
  change (∫⁻ y in E, F y) ≤ ENNReal.ofReal C
  calc
    _ ≤ ∫⁻ y in E, ENNReal.ofReal C*F (y+e) := setLIntegral_mono' mE hEst
    _ = ENNReal.ofReal C*(∫⁻ y in (fun y ↦ y+e) '' E, F y) := by
      change (∫⁻ y in E, ENNReal.ofReal C*(F ∘ fun y ↦ y+e) y) = _
      rw [lintegral_const_mul _ (mF.comp mShift.measurable)]
      exact congrArg (fun a ↦ ENNReal.ofReal C*a) (hMP.setLIntegral_comp_emb mShift F E)
    _ ≤ ENNReal.ofReal C*(∫⁻ y, F y) := mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
    _ = _ := by rw [lintegral_brownianDysonDensity hT hx,mul_one]

/-- When the available diameter is at least the diffusion scale times
half the square root of the number of other lines, the top increment
cutoff `nT/(8D)` has the stated exponential bound. -/
theorem brownianDysonKernel_topIncrement_small_le
    {n : ℕ} {T : ℝ≥0} (hT : 0 < T) {x : Fin (n+1) → ℝ} (hx : StrictMono x)
    {D : ℝ} (hD : 0 < D) (hScale : (n:ℝ)*(T:ℝ) ≤ 4*D^2) :
    brownianDysonKernel T x {y | y (Fin.last n)-y 0 ≤ D ∧
      y (Fin.last n)-x (Fin.last n) ≤ (n:ℝ)*(T:ℝ)/(8*D)} ≤
      ENNReal.ofReal (Real.exp (-((n:ℝ)^2*(T:ℝ)/(16*D^2)))) := by
  let b := (n:ℝ)*(T:ℝ)/(8*D)
  let h := (n:ℝ)*(T:ℝ)/(4*D)
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hSum : 0 < D+h := add_pos_of_pos_of_nonneg hD hh
  have hhD : h ≤ D := by
    apply (div_le_iff₀ (show 0 < 4*D by positivity)).mpr
    nlinarith only [hScale]
  refine (brownianDysonKernel_topIncrement_le hT hx D b hh hSum).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hFrac : (n:ℝ)*h/(2*D) ≤ (n:ℝ)*h/(D+h) :=
    div_le_div_of_nonneg_left (by positivity) hSum (by linarith only [hhD])
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hEq : (2*h*b+h^2)/(2*(T:ℝ))-(n:ℝ)*h/(2*D) = -((n:ℝ)^2*(T:ℝ)/(16*D^2)) := by
    unfold b h
    field_simp
    ring
  linarith only [hFrac,hEq]

end HalfSpaceKPZ.Polymer
