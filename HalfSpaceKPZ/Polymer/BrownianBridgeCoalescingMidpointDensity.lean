module

public import HalfSpaceKPZ.Polymer.BrownianDysonEquallySpacedEntrance
import Mathlib.Tactic.FieldSimp

/-! # Pointwise determinant limits for coalescing Brownian bridge pins -/

noncomputable section
public section

open Filter Finset Matrix Real Set
open scoped NNReal Topology Matrix

namespace HalfSpaceKPZ.Polymer

private theorem det_vandermonde_pos_of_strictMono {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) :
    0 < (Matrix.vandermonde x).det := by
  rw [Matrix.det_vandermonde]
  exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ sub_pos.mpr (hx (Finset.mem_Ioi.mp hj))

private theorem normalizedExpSlope_coalescing {T : ℝ≥0} (hT : 0 < T) (i j : ℕ) (hij : i < j) :
    Tendsto (fun ε : ℝ ↦ rankThreeEntranceExpSlope ε (ε*i/(T:ℝ)) (ε*j/(T:ℝ)) / (ε*j-ε*i))
      (𝓝[>] 0) (𝓝 (1/(T:ℝ))) := by
  have hT' : 0 < (T:ℝ) := hT
  have hdiff : 0 < (j:ℝ)-i := sub_pos.mpr (by exact_mod_cast hij)
  have hε₀ : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hPos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hPow : Tendsto (fun ε : ℝ ↦ ε^2) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa only [zero_pow (by norm_num : (2:ℕ) ≠ 0)] using hε₀.pow 2,?_⟩
    exact hPos.mono fun _ h ↦ sq_pos_of_pos h
  have h := ((slope_exp_scaled_diff_limit ((i:ℝ)/T) ((j:ℝ)/T)).comp hPow).div_const ((j:ℝ)-i)
  have hLim : (((j:ℝ)/T)-((i:ℝ)/T))/((j:ℝ)-i) = 1/(T:ℝ) := by
    field_simp [hT'.ne',hdiff.ne']
  rw [hLim] at h
  refine h.congr' (hPos.mono fun ε hε ↦ ?_)
  unfold rankThreeEntranceExpSlope
  have hArg (a : ℝ) : ε^2*(a/(T:ℝ)) = ε*(ε*a/(T:ℝ)) := by ring
  simp only [Function.comp_apply,hArg]
  field_simp [hε.ne',hdiff.ne',show ε*(j:ℝ)-ε*i ≠ 0 by nlinarith only [mul_pos hε hdiff]]

private theorem tendsto_equallySpacedGaussianProducts {n : ℕ} (T : ℝ≥0) :
    Tendsto (fun ε : ℝ ↦ ∏ i : Fin n, exp (-(ε*i.val)^2/(2*(T:ℝ))))
      (𝓝[>] 0) (𝓝 1) := by
  have hC : Continuous (fun ε : ℝ ↦ ∏ i : Fin n, exp (-(ε*i.val)^2/(2*(T:ℝ)))) := by fun_prop
  have h := hC.continuousAt (x := (0:ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  simpa using h

/-- The normalized return determinant for an equally spaced pin vector
has the correct finite nonzero double-coalescence limit. -/
theorem tendsto_brownianDeterminantTransition_double_coalescing {n : ℕ} {T : ℝ≥0} (hT : 0 < T) :
    let x (ε : ℝ) := brownianDysonEquallySpacedStart (n := n) ε
    Tendsto (fun ε ↦ brownianDeterminantTransition T (x ε) (x ε) / (Matrix.vandermonde (x ε)).det^2)
      (𝓝[>] 0) (𝓝 ((∏ _ : Fin n, heatKernel T 0) /
        ((∏ i : Fin n, (i.val.factorial:ℝ))*(T:ℝ)^(∑ i : Fin n,(Finset.Ioi i).card)))) := by
  intro x
  let S := ∏ i : Fin n, (i.val.factorial:ℝ)
  let A (ε : ℝ) := ∏ i : Fin n, exp (-(ε*i.val)^2/(2*(T:ℝ)))
  let H (ε : ℝ) := ∏ i : Fin n, heatKernel T (x ε i)
  let G (ε : ℝ) := ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
    rankThreeEntranceExpSlope ε (x ε i/(T:ℝ)) (x ε j/(T:ℝ))/(x ε j-x ε i)
  have h0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hA : Tendsto A (𝓝[>] 0) (𝓝 1) := tendsto_equallySpacedGaussianProducts T
  have hH : Tendsto H (𝓝[>] 0) (𝓝 (∏ _ : Fin n, heatKernel T 0)) := by
    unfold H
    refine tendsto_finsetProd _ fun i _ ↦ ?_
    have h := (continuous_heatKernel T).continuousAt.tendsto.comp (h0.mul_const (i.val:ℝ))
    simpa only [x,brownianDysonEquallySpacedStart,Function.comp_def,zero_mul] using h
  have hG : Tendsto G (𝓝[>] 0) (𝓝 (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, 1/(T:ℝ))) := by
    unfold G
    refine tendsto_finsetProd _ fun i _ ↦ tendsto_finsetProd _ fun j hj ↦ ?_
    exact normalizedExpSlope_coalescing hT i.val j.val (Fin.val_strictMono (Finset.mem_Ioi.mp hj))
  have hLim := (((hA.const_mul S⁻¹).mul hH).mul hG)
  have hGLim : (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, 1/(T:ℝ)) =
      ((T:ℝ)^(∑ i : Fin n,(Finset.Ioi i).card))⁻¹ := by
    simp only [Finset.prod_const,one_div,inv_pow]
    rw [show (∏ i : Fin n, ((T:ℝ) ^ (Finset.Ioi i).card)⁻¹) =
      (∏ i : Fin n, (T:ℝ) ^ (Finset.Ioi i).card)⁻¹ from
        Finset.prod_inv_distrib (fun i : Fin n ↦ (T:ℝ) ^ (Finset.Ioi i).card)]
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hGLim] at hLim
  have hLimAt : S⁻¹*1*(∏ _ : Fin n, heatKernel T 0)*((T:ℝ)^(∑ i : Fin n,(Finset.Ioi i).card))⁻¹ =
      ((∏ _ : Fin n, heatKernel T 0) /
        ((∏ i : Fin n, (i.val.factorial:ℝ))*(T:ℝ)^(∑ i : Fin n,(Finset.Ioi i).card))) := by
    unfold S
    rw [div_eq_mul_inv,_root_.mul_inv_rev]
    ring
  rw [hLimAt] at hLim
  have hPos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  refine hLim.congr' (hPos.mono fun ε hε ↦ ?_)
  have hx : StrictMono (x ε) := strictMono_brownianDysonEquallySpacedStart hε
  let V := (Matrix.vandermonde (x ε)).det
  have hV : V ≠ 0 := (det_vandermonde_pos_of_strictMono hx).ne'
  have hD := brownianDysonTransitionDensity_equallySpaced T ε (x ε)
  have hD' : brownianDysonTransitionDensity T (x ε) (x ε) =
      brownianDeterminantTransition T (x ε) (x ε) := by
    unfold brownianDysonTransitionDensity
    change V/V * _ = _
    rw [div_self hV,one_mul]
  rw [hD'] at hD
  have hG' : G ε = (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      rankThreeEntranceExpSlope ε (x ε i/(T:ℝ)) (x ε j/(T:ℝ)))/V := by
    unfold V G
    simp only [Matrix.det_vandermonde,Finset.prod_div_distrib]
  change S⁻¹*A ε*H ε*G ε = brownianDeterminantTransition T (x ε) (x ε)/V^2
  rw [hG',hD]
  change _ = (V/S*A ε*H ε*(∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
    rankThreeEntranceExpSlope ε (x ε i/(T:ℝ)) (x ε j/(T:ℝ))))/V^2
  field_simp [hV]

/-- Normalizing one coalescing pin vector by its Vandermonde leaves a single
Vandermonde at the fixed interior coordinates. -/
theorem tendsto_brownianDeterminantTransition_single_coalescing {n : ℕ} (T : ℝ≥0)
    (y : Fin n → ℝ) (hy : StrictMono y) :
    let x (ε : ℝ) := brownianDysonEquallySpacedStart (n := n) ε
    Tendsto (fun ε ↦ brownianDeterminantTransition T (x ε) y / (Matrix.vandermonde (x ε)).det)
      (𝓝[>] 0) (𝓝 (((∏ i, heatKernel T (y i)) * (Matrix.vandermonde y).det) /
        ((∏ i : Fin n, (i.val.factorial:ℝ))*(T:ℝ)^(∑ i : Fin n,(Finset.Ioi i).card)))) := by
  intro x
  let S := ∏ i : Fin n, (i.val.factorial:ℝ)
  let V := (Matrix.vandermonde y).det
  let A (ε : ℝ) := ∏ i : Fin n, exp (-(ε*i.val)^2/(2*(T:ℝ)))
  let H := ∏ i : Fin n, heatKernel T (y i)
  let G (ε : ℝ) := ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
    rankThreeEntranceExpSlope ε (y i/(T:ℝ)) (y j/(T:ℝ))
  have hA : Tendsto A (𝓝[>] 0) (𝓝 1) := tendsto_equallySpacedGaussianProducts T
  have hG : Tendsto G (𝓝[>] 0) (𝓝 (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      (y j/(T:ℝ)-y i/(T:ℝ)))) := by
    unfold G
    exact tendsto_finsetProd _ fun i _ ↦ tendsto_finsetProd _ fun j _ ↦
      slope_exp_scaled_diff_limit _ _
  have hGLim : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (y j/(T:ℝ)-y i/(T:ℝ))) =
      V / (T:ℝ)^(∑ i : Fin n,(Finset.Ioi i).card) := by
    unfold V
    simp only [← sub_div,Finset.prod_div_distrib,Finset.prod_const,Matrix.det_vandermonde,
      Finset.prod_pow_eq_pow_sum]
  rw [hGLim] at hG
  have hLim := (hA.mul_const (H/S)).mul hG
  have hLimAt : 1*(H/S)*(V/(T:ℝ)^(∑ i : Fin n,(Finset.Ioi i).card)) =
      H*V/(S*(T:ℝ)^(∑ i : Fin n,(Finset.Ioi i).card)) := by
    simp only [one_mul,div_eq_mul_inv,_root_.mul_inv_rev]
    ring
  rw [hLimAt] at hLim
  have hPos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  refine hLim.congr' (hPos.mono fun ε hε ↦ ?_)
  let U := (Matrix.vandermonde (x ε)).det
  have hU : U ≠ 0 := (det_vandermonde_pos_of_strictMono
    (strictMono_brownianDysonEquallySpacedStart hε)).ne'
  have hV : V ≠ 0 := (det_vandermonde_pos_of_strictMono hy).ne'
  have hD := brownianDysonTransitionDensity_equallySpaced T ε y
  unfold brownianDysonTransitionDensity at hD
  change V/U * brownianDeterminantTransition T (x ε) y = V/S*A ε*H*G ε at hD
  change A ε*(H/S)*G ε = brownianDeterminantTransition T (x ε) y/U
  apply mul_left_cancel₀ hV
  rw [← mul_div_assoc V,← div_mul_eq_mul_div, hD]
  ring

private theorem brownianDeterminantTransition_symm {n : ℕ} (T : ℝ≥0) (x y : Fin n → ℝ) :
    brownianDeterminantTransition T x y = brownianDeterminantTransition T y x := by
  unfold brownianDeterminantTransition
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  change heatKernel T (y i-x j) = heatKernel T (x j-y i)
  rw [← neg_sub,heatKernel_neg]

private theorem heatKernel_two_sq (z : ℝ) :
    heatKernel 2 z ^ 2 = heatKernel 4 0 * heatKernel 1 z := by
  simp only [heatKernel_apply,NNReal.coe_ofNat,NNReal.coe_one,zero_pow (by decide : (2:ℕ) ≠ 0),
    neg_zero,zero_div,exp_zero,mul_one,mul_pow,inv_pow,sq_sqrt (by positivity : 0 ≤ 2*π*2)]
  rw [← mul_assoc,← _root_.mul_inv,← sqrt_mul (by positivity : 0 ≤ 2*π*4)]
  rw [show (2*π*4)*(2*π) = (2*π*2)^2 by ring,sqrt_sq (by positivity : 0 ≤ 2*π*2)]
  rw [pow_two,← exp_add,show -z^2/(2*2) + -z^2/(2*2) = -z^2/2 by ring]

/-- At time two of a duration-four bridge, coalescing equally spaced pins give
the variance-one ordered Dyson entrance density at every strictly ordered point. -/
theorem tendsto_brownianDeterminantBridge_midpoint_coalescing {n : ℕ}
    (y : Fin n → ℝ) (hy : StrictMono y) :
    let x (ε : ℝ) := brownianDysonEquallySpacedStart (n := n) ε
    Tendsto (fun ε ↦ brownianDeterminantTransition 2 (x ε) y *
      brownianDeterminantTransition 2 y (x ε) / brownianDeterminantTransition 4 (x ε) (x ε))
      (𝓝[>] 0) (𝓝 (brownianDysonEntranceDensity 1 y)) := by
  intro x
  let V := (Matrix.vandermonde y).det
  let H (T : ℝ≥0) := ∏ i, heatKernel T (y i)
  let K := ∏ _i : Fin n, heatKernel 4 0
  let S := ∏ i : Fin n, (i.val.factorial:ℝ)
  let p := ∑ i : Fin n,(Finset.Ioi i).card
  have hS : S ≠ 0 := (Finset.prod_pos fun _ _ ↦ by positivity).ne'
  have hK : K ≠ 0 := (Finset.prod_pos fun _ _ ↦ heatKernel_pos (by norm_num) _).ne'
  have hDen : K/(S*(4:ℝ)^p) ≠ 0 := div_ne_zero hK (mul_ne_zero hS (by positivity))
  have ha := tendsto_brownianDeterminantTransition_single_coalescing 2 y hy
  have hb := tendsto_brownianDeterminantTransition_double_coalescing (n := n) (T := 4) (by norm_num)
  change Tendsto (fun ε ↦ brownianDeterminantTransition 2 (x ε) y / (Matrix.vandermonde (x ε)).det)
    (𝓝[>] 0) (𝓝 (H 2*V/(S*(2:ℝ)^p))) at ha
  change Tendsto (fun ε ↦ brownianDeterminantTransition 4 (x ε) (x ε) / (Matrix.vandermonde (x ε)).det^2)
    (𝓝[>] 0) (𝓝 (K/(S*(4:ℝ)^p))) at hb
  have hLim := (ha.pow 2).div hb hDen
  have hProd : (H 2)^2 = K*H 1 := by
    unfold H K
    simp only [← Finset.prod_pow,heatKernel_two_sq,Finset.prod_mul_distrib]
  have hLimAt : (H 2*V/(S*(2:ℝ)^p))^2/(K/(S*(4:ℝ)^p)) = brownianDysonEntranceDensity 1 y := by
    change _ = (H 1)*V^2/((↑(1:ℝ≥0):ℝ)^(∑ i : Fin n,i.val)*S)
    rw [div_pow,mul_pow,mul_pow,hProd,← pow_mul, mul_comm p 2,pow_mul,show (2:ℝ)^2 = 4 by norm_num]
    simp only [NNReal.coe_one,one_pow,one_mul]
    field_simp [hS,hK]
  rw [hLimAt] at hLim
  have hPos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  refine hLim.congr' (hPos.mono fun ε hε ↦ ?_)
  have hV := (det_vandermonde_pos_of_strictMono
    (strictMono_brownianDysonEquallySpacedStart (n := n) hε)).ne'
  change (brownianDeterminantTransition 2 (x ε) y / (Matrix.vandermonde (x ε)).det)^2 /
    (brownianDeterminantTransition 4 (x ε) (x ε) / (Matrix.vandermonde (x ε)).det^2) =
    brownianDeterminantTransition 2 (x ε) y * brownianDeterminantTransition 2 y (x ε) /
      brownianDeterminantTransition 4 (x ε) (x ε)
  rw [div_pow,div_div_div_cancel_right₀ (pow_ne_zero 2 hV),pow_two]
  rw [brownianDeterminantTransition_symm 2 y (x ε)]

end HalfSpaceKPZ.Polymer
