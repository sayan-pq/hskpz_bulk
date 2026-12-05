module

public import HalfSpaceKPZ.Polymer.WhittakerRectangularBarnesRecurrence
public import HalfSpaceKPZ.Polymer.WhittakerBarnesAllShapes
import HalfSpaceKPZ.Polymer.WhittakerBaxterApproximation
import HalfSpaceKPZ.Polymer.WhittakerBoundaryDomination

/-! # Pinning the rectangular Barnes constant by a two-shape limit -/

public section

open Filter Finset Matrix MeasureTheory Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private noncomputable def barnesShiftedGammaRatio (c : ℝ) (z : ℂ) (N : ℕ) : ℂ :=
  Complex.exp (-(log (N:ℝ):ℂ)*z)*Complex.Gamma (((N+c:ℝ):ℂ)+z)/Complex.Gamma ((N+c:ℝ):ℂ)

private theorem tendsto_barnesShiftedGammaRatio {c : ℝ} (hc : 0 < c) (z : ℂ) :
    Tendsto (barnesShiftedGammaRatio c z) atTop (𝓝 1) := by
  have h := (tendsto_whittakerGammaRatio ((c:ℂ)-1+z)).div
    (tendsto_whittakerGammaRatio ((c:ℂ)-1)) (by norm_num : (1:ℂ) ≠ 0)
  rw [div_one] at h
  refine h.congr (fun N ↦ ?_)
  have hN : Complex.Gamma ((N:ℂ)+1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    simp only [Complex.add_re,Complex.natCast_re,Complex.one_re]; positivity)
  have hcN : Complex.Gamma ((N+c:ℝ):ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    simp only [Complex.ofReal_re]; positivity)
  have hBase : (N:ℂ)+1+((c:ℂ)-1) = ((N+c:ℝ):ℂ) := by push_cast; ring
  have hShift : (N:ℂ)+1+((c:ℂ)-1+z) = ((N+c:ℝ):ℂ)+z := by push_cast; ring
  have hE : Complex.exp (-(log (N:ℝ):ℂ)*((c:ℂ)-1+z)) =
      Complex.exp (-(log (N:ℝ):ℂ)*((c:ℂ)-1))*Complex.exp (-(log (N:ℝ):ℂ)*z) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  simp only [Pi.div_apply]
  rw [hBase,hShift,hE,barnesShiftedGammaRatio]
  field_simp [Complex.exp_ne_zero _,hN,hcN]

private noncomputable def barnesGammaPairRatio (c d : ℝ) (N : ℕ) (y : ℝ) : ℂ :=
  (Complex.Gamma (((N+c:ℝ):ℂ)+(y:ℂ)*Complex.I)/Complex.Gamma ((N+c:ℝ):ℂ))*
    (Complex.Gamma (((N+d:ℝ):ℂ)-(y:ℂ)*Complex.I)/Complex.Gamma ((N+d:ℝ):ℂ))

private theorem tendsto_barnesGammaPairRatio {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (y : ℝ) :
    Tendsto (fun N ↦ barnesGammaPairRatio c d N y) atTop (𝓝 1) := by
  have h := (tendsto_barnesShiftedGammaRatio hc ((y:ℂ)*Complex.I)).mul
    (tendsto_barnesShiftedGammaRatio hd (-((y:ℂ)*Complex.I)))
  rw [one_mul] at h
  refine h.congr fun N ↦ ?_
  simp only [barnesGammaPairRatio,barnesShiftedGammaRatio,← sub_eq_add_neg]
  rw [show -(log (N:ℝ):ℂ)*(-((y:ℂ)*Complex.I)) = -(-(log (N:ℝ):ℂ)*((y:ℂ)*Complex.I)) by ring,
    Complex.exp_neg]
  field_simp [Complex.exp_ne_zero]

/-- The Gamma norm on a positive vertical line is bounded by its value on the real axis. -/
theorem norm_Gamma_vertical_le {c : ℝ} (hc : 0 < c) (y : ℝ) :
    ‖Complex.Gamma ((c:ℂ)+(y:ℂ)*Complex.I)‖ ≤ ‖Complex.Gamma (c:ℂ)‖ := by
  have hRe : (((c:ℂ)+(y:ℂ)*Complex.I)).re = c := by simp [Complex.mul_re]
  rw [← integral_complexLogInverseGammaWeight (z := (c:ℂ)+(y:ℂ)*Complex.I) (by rwa [hRe]),
    ← integral_complexLogInverseGammaWeight (z := (c:ℂ)) (by exact hc)]
  have hNorm (x : ℝ) : (‖complexLogInverseGammaWeight ((c:ℂ)+(y:ℂ)*Complex.I) x‖:ℂ) =
      complexLogInverseGammaWeight (c:ℂ) x := by
    rw [complexLogInverseGammaWeight,Complex.norm_exp,Complex.ofReal_exp,complexLogInverseGammaWeight]
    simp only [Complex.sub_re,Complex.neg_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,mul_zero,
      sub_zero,Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_mul,hRe]
  have hReal (x : ℝ) : (‖complexLogInverseGammaWeight (c:ℂ) x‖:ℂ) =
      complexLogInverseGammaWeight (c:ℂ) x := by
    unfold complexLogInverseGammaWeight
    rw [Complex.norm_exp,Complex.ofReal_exp]
    simp only [Complex.sub_re,Complex.neg_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,mul_zero,
      sub_zero,Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_mul]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [← integral_norm_eq_norm_integral_of_real_nonneg _ hReal]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ Complex.ofReal_injective ((hNorm x).trans (hReal x).symm)

private theorem norm_barnesGammaPairRatio_le {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (N : ℕ) (y : ℝ) :
    ‖barnesGammaPairRatio c d N y‖ ≤ 1 := by
  have hcN : 0 < (N:ℝ)+c := by positivity
  have hdN : 0 < (N:ℝ)+d := by positivity
  have hNc : 0 < ‖Complex.Gamma ((N+c:ℝ):ℂ)‖ := norm_pos_iff.mpr
    (Complex.Gamma_ne_zero_of_re_pos (by simpa only [Complex.ofReal_re] using hcN))
  have hNd : 0 < ‖Complex.Gamma ((N+d:ℝ):ℂ)‖ := norm_pos_iff.mpr
    (Complex.Gamma_ne_zero_of_re_pos (by simpa only [Complex.ofReal_re] using hdN))
  simp only [barnesGammaPairRatio,norm_mul,norm_div]
  have h₁ := (div_le_one hNc).mpr (norm_Gamma_vertical_le hcN y)
  have h₂ := (div_le_one hNd).mpr (norm_Gamma_vertical_le hdN (-y))
  simp only [Complex.ofReal_neg,neg_mul,← sub_eq_add_neg] at h₂
  exact (mul_le_mul h₁ h₂ (by positivity) zero_le_one).trans_eq (one_mul _)

private theorem rectangularBarnesGammaProduct_shift_last {n : ℕ} (a b : Fin (n+2) → ℝ) (N : ℕ) (z : ℂ) :
    whittakerBarnesGammaProduct (Function.update a (Fin.last (n+1)) (a (Fin.last (n+1))+N))
      (Function.update b (Fin.last (n+1)) (b (Fin.last (n+1))+N)) z =
      whittakerBarnesGammaProduct (fun i : Fin (n+1) ↦ a i.castSucc) (fun i : Fin (n+1) ↦ b i.castSucc) z *
        (Complex.Gamma (((N+a (Fin.last (n+1)):ℝ):ℂ)+z)*
          Complex.Gamma (((N+b (Fin.last (n+1)):ℝ):ℂ)-z)) := by
  have hProd (c : Fin (n+2) → ℝ) (v : ℂ) :
      (∏ i, Complex.Gamma (((Function.update c (Fin.last (n+1)) (c (Fin.last (n+1))+N) i:ℝ):ℂ)+v)) =
        (∏ i : Fin (n+1), Complex.Gamma ((c i.castSucc:ℂ)+v))*
          Complex.Gamma (((N+c (Fin.last (n+1)):ℝ):ℂ)+v) := by
    rw [Fin.prod_univ_castSucc]
    simp only [Function.update_self,Function.update_of_ne (Fin.castSucc_ne_last _),add_comm (c (Fin.last (n+1)))]
  simp only [whittakerBarnesGammaProduct,sub_eq_add_neg,hProd]
  ring

/-- Moving one shape from each side to infinity brings the rectangular
spectral integral to the square Barnes integral one rank lower. -/
theorem tendsto_whittakerRectangularBarnesIntegral_shift_last {n : ℕ}
    (a b : Fin (n+2) → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    let l := Fin.last (n+1)
    let A (N : ℕ) := Function.update a l (a l+N)
    let B (N : ℕ) := Function.update b l (b l+N)
    Tendsto (fun N ↦ whittakerRectangularBarnesIntegral (A N) (B N) /
      (Complex.Gamma ((N+a l:ℝ):ℂ)*Complex.Gamma ((N+b l:ℝ):ℂ))^(n+1)) atTop
      (𝓝 (∫ ξ : Fin (n+1) → ℝ,
        (∏ i, whittakerBarnesGammaProduct (fun j : Fin (n+1) ↦ a j.castSucc)
          (fun j : Fin (n+1) ↦ b j.castSucc) ((ξ i:ℂ)*Complex.I)) ∂whittakerSklyaninMeasure n)) := by
  intro l A B
  let a₀ (i : Fin (n+1)) := a i.castSucc
  let b₀ (i : Fin (n+1)) := b i.castSucc
  let c := a l
  let d := b l
  let e (N : ℕ) : ℂ := (Complex.Gamma ((N+c:ℝ):ℂ)*Complex.Gamma ((N+d:ℝ):ℂ))⁻¹
  let M (N : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
    Matrix.of fun i j ↦ whittakerBarnesMomentAt (A N) (B N) j.val 0 (whittakerBarnesRotation i) 0
  have hA (N : ℕ) (i : Fin (n+2)) : 0 < A N i := by
    by_cases h : i=l
    · subst i; simpa only [A,Function.update_self] using add_pos_of_pos_of_nonneg (ha l) (Nat.cast_nonneg N)
    · simpa only [A,Function.update_of_ne h] using ha i
  have hB (N : ℕ) (i : Fin (n+2)) : 0 < B N i := by
    by_cases h : i=l
    · subst i; simpa only [B,Function.update_self] using add_pos_of_pos_of_nonneg (hb l) (Nat.cast_nonneg N)
    · simpa only [B,Function.update_of_ne h] using hb i
  have hRot (i : Fin (n+1)) : whittakerBarnesRotation i.succ+π = whittakerBarnesRotation i := by
    simp only [whittakerBarnesRotation,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    ring
  have hMoment (i j : Fin (n+1)) : Tendsto (fun N ↦ (e N • M N) i j) atTop
      (𝓝 (whittakerBarnesMomentMatrix a₀ b₀ 0 i j)) := by
    let θ := whittakerBarnesRotation i
    let F (y : ℝ) := whittakerBarnesIntegrand a₀ b₀ j.val 0 θ ((y:ℂ)*Complex.I)
    let G (N : ℕ) (y : ℝ) := F y * barnesGammaPairRatio c d N y
    have hI : Integrable F := by
      simpa only [F,Complex.ofReal_zero,zero_add] using
        integrable_whittakerBarnesIntegrand a₀ b₀ j.val 0 θ 0
          (fun k ↦ by simpa only [a₀,add_zero] using ha k.castSucc)
          (fun k ↦ by simpa only [b₀,sub_zero] using hb k.castSucc) (abs_whittakerBarnesRotation_le i)
    have hEq (N : ℕ) (y : ℝ) : G N y =
        e N*whittakerBarnesIntegrand (A N) (B N) j.val 0 θ ((y:ℂ)*Complex.I) := by
      have hF := rectangularBarnesGammaProduct_shift_last a b N ((y:ℂ)*Complex.I)
      change whittakerBarnesGammaProduct (A N) (B N) ((y:ℂ)*Complex.I) = _ at hF
      simp only [G,F,barnesGammaPairRatio,e,whittakerBarnesIntegrand,hF]
      ring
    have hJ (N : ℕ) : Integrable (G N) := by
      have hI' := integrable_whittakerBarnesIntegrand (A N) (B N) j.val 0 θ 0
        (by simpa using hA N) (by simpa using hB N) ((abs_whittakerBarnesRotation_le i).trans
          (show (n:ℝ)*π ≤ (n+1:ℕ)*π by push_cast; linarith [pi_pos]))
      exact (hI'.const_mul (e N)).congr (ae_of_all _ fun y ↦ by
        simpa only [Complex.ofReal_zero,zero_add] using (hEq N y).symm)
    have hLim := tendsto_integral_filter_of_dominated_convergence (F := G) (f := F) (fun y ↦ ‖F y‖)
      (Eventually.of_forall fun N ↦ (hJ N).aestronglyMeasurable)
      (Eventually.of_forall fun N ↦ ae_of_all _ fun y ↦ by
        change ‖F y*barnesGammaPairRatio c d N y‖ ≤ ‖F y‖
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_barnesGammaPairRatio_le (ha l) (hb l) N y))
      hI.norm (ae_of_all _ fun y ↦ by
        simpa only [G,mul_one] using (tendsto_barnesGammaPairRatio (ha l) (hb l) y).const_mul (F y))
    have hL := hLim.const_mul ((2*(π:ℂ))⁻¹)
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,M,whittakerBarnesMomentMatrix,
      whittakerBarnesMomentAt,Complex.ofReal_zero,zero_add]
    refine hL.congr' (Eventually.of_forall fun N ↦ ?_)
    simp only [hEq,integral_const_mul]
    ring
  have hDet := tendsto_det_of_entrywise hMoment
  have h := hDet.div_const ((2*(π:ℂ)*Complex.I)^(spectrumPairs (n+1)).card)
  rw [← integral_whittakerBarnes_eq_moment_det a₀ b₀ (fun i ↦ ha i.castSucc) (fun i ↦ hb i.castSucc) 0] at h
  simp only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul] at h
  refine h.congr' (Eventually.of_forall fun N ↦ ?_)
  dsimp only
  rw [whittakerRectangularBarnesIntegral_eq_moment_minor (A N) (B N) (hA N) (hB N)]
  simp only [hRot,M,Matrix.det_smul,Fintype.card_fin,e,inv_pow]
  ring

private noncomputable def rectangularBarnesGammaValue {m : ℕ} (a b : Fin m → ℝ) (c d : ℝ) : ℂ :=
  (∏ i, ∏ j, Complex.Gamma ((a i+b j:ℝ):ℂ)) *
    (∏ i, Complex.Gamma ((a i+d:ℝ):ℂ)) * (∏ j, Complex.Gamma ((c+b j:ℝ):ℂ)) *
    Complex.Gamma ((c+d:ℝ):ℂ) / Complex.Gamma ((c+d+(∑ i, a i)+(∑ j, b j):ℝ):ℂ)

private theorem prod_barnesShiftedGammaRatio {m : ℕ} (v : Fin m → ℝ) (c : ℝ) (N : ℕ) :
    (∏ i, barnesShiftedGammaRatio c (v i:ℂ) N) =
      Complex.exp (-(log (N:ℝ):ℂ)*((∑ i, v i:ℝ):ℂ))*
        (∏ i, Complex.Gamma ((N+c+v i:ℝ):ℂ))/Complex.Gamma ((N+c:ℝ):ℂ)^m := by
  simp only [barnesShiftedGammaRatio,prod_div_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    ← Complex.exp_sum,← mul_sum,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_sum]

private theorem gamma_nonzero_real_pos {c : ℝ} (hc : 0 < c) : Complex.Gamma (c:ℂ) ≠ 0 :=
  Complex.Gamma_ne_zero_of_re_pos (by simpa only [Complex.ofReal_re] using hc)

private theorem rectangularBarnesGammaValue_symm {m : ℕ} (a b : Fin m → ℝ) (c d : ℝ) :
    rectangularBarnesGammaValue a b c d = rectangularBarnesGammaValue b a d c := by
  have hG : (∏ i, ∏ j, Complex.Gamma ((a i+b j:ℝ):ℂ)) =
      ∏ j, ∏ i, Complex.Gamma ((b j+a i:ℝ):ℂ) := by
    rw [Finset.prod_comm]
    simp only [add_comm]
  have hSum : c+d+(∑ i, a i)+(∑ i, b i) = d+c+(∑ i, b i)+(∑ i, a i) := by ring
  have hA : (∏ i, Complex.Gamma ((a i+d:ℝ):ℂ)) = ∏ i, Complex.Gamma ((d+a i:ℝ):ℂ) :=
    prod_congr rfl fun _ _ ↦ by rw [add_comm]
  have hB : (∏ i, Complex.Gamma ((c+b i:ℝ):ℂ)) = ∏ i, Complex.Gamma ((b i+c:ℝ):ℂ) :=
    prod_congr rfl fun _ _ ↦ by rw [add_comm]
  unfold rectangularBarnesGammaValue
  rw [hG,hSum,hA,hB,add_comm c d]
  ring

private theorem rectangularBarnesGammaValue_increment_left {n : ℕ} (a b : Fin (n+1) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    rectangularBarnesGammaValue a b (c+1) d =
      (((c+d:ℝ):ℂ)*(∏ i, ((c+b i:ℝ):ℂ)) / (((c+d+(∑ i, a i)+(∑ j, b j):ℝ):ℂ))) *
        rectangularBarnesGammaValue a b c d := by
  let sA := ∑ i, a i
  let sB := ∑ i, b i
  have hsA : 0 < sA := sum_pos (fun i _ ↦ ha i) univ_nonempty
  have hsB : 0 < sB := sum_pos (fun i _ ↦ hb i) univ_nonempty
  have hGamma (x : ℝ) (hx : 0 < x) : Complex.Gamma ((x+1:ℝ):ℂ) = (x:ℂ)*Complex.Gamma x := by
    rw [Complex.ofReal_add,Complex.ofReal_one,Complex.Gamma_add_one _ (Complex.ofReal_ne_zero.mpr hx.ne')]
  have hAB : c+1+d = c+d+1 := by ring
  have hSum : c+1+d+sA+sB = (c+d+sA+sB)+1 := by ring
  have hEach (i : Fin (n+1)) : Complex.Gamma ((c+1+b i:ℝ):ℂ) =
      ((c+b i:ℝ):ℂ)*Complex.Gamma ((c+b i:ℝ):ℂ) := by
    rw [show c+1+b i = c+b i+1 by ring,hGamma _ (add_pos hc (hb i))]
  unfold rectangularBarnesGammaValue
  change (∏ i, ∏ j, Complex.Gamma ((a i+b j:ℝ):ℂ)) *
    (∏ i, Complex.Gamma ((a i+d:ℝ):ℂ)) * (∏ j, Complex.Gamma ((c+1+b j:ℝ):ℂ)) *
    Complex.Gamma ((c+1+d:ℝ):ℂ) / Complex.Gamma ((c+1+d+sA+sB:ℝ):ℂ) = _
  simp_rw [hEach,prod_mul_distrib,hSum,hAB,hGamma _ (add_pos hc hd),hGamma _ (show 0 < c+d+sA+sB by positivity)]
  ring

private theorem rectangularBarnesGammaValue_increment_right {n : ℕ} (a b : Fin (n+1) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    rectangularBarnesGammaValue a b c (d+1) =
      (((c+d:ℝ):ℂ)*(∏ i, ((a i+d:ℝ):ℂ)) / (((c+d+(∑ i, a i)+(∑ j, b j):ℝ):ℂ))) *
        rectangularBarnesGammaValue a b c d := by
  rw [rectangularBarnesGammaValue_symm a b c (d+1),
    rectangularBarnesGammaValue_increment_left b a hb ha hd hc,rectangularBarnesGammaValue_symm b a d c]
  rw [show d+c+(∑ i, b i)+(∑ i, a i) = c+d+(∑ i, a i)+(∑ i, b i) by ring]
  simp only [add_comm d c,show ∀ i, d+a i = a i+d from fun _ ↦ add_comm _ _]

private theorem rectangularBarnesGammaValue_ne_zero {n : ℕ} (a b : Fin (n+1) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    rectangularBarnesGammaValue a b c d ≠ 0 := by
  have hsA : 0 < ∑ i, a i := sum_pos (fun i _ ↦ ha i) univ_nonempty
  have hsB : 0 < ∑ i, b i := sum_pos (fun i _ ↦ hb i) univ_nonempty
  unfold rectangularBarnesGammaValue
  apply div_ne_zero
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun j _ ↦ gamma_nonzero_real_pos (add_pos (ha i) (hb j)))
      (prod_ne_zero_iff.mpr fun i _ ↦ gamma_nonzero_real_pos (add_pos (ha i) hd)))
      (prod_ne_zero_iff.mpr fun i _ ↦ gamma_nonzero_real_pos (add_pos hc (hb i))))
      (gamma_nonzero_real_pos (add_pos hc hd))
  · exact gamma_nonzero_real_pos (by positivity)

private theorem tendsto_rectangularBarnesGammaValue {n : ℕ} (a b : Fin (n+1) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    Tendsto (fun N : ℕ ↦ rectangularBarnesGammaValue a b ((N:ℝ)+c) ((N:ℝ)+d) /
      (Complex.Gamma ((N+c:ℝ):ℂ)*Complex.Gamma ((N+d:ℝ):ℂ))^(n+1)) atTop
      (𝓝 (∫ ξ : Fin (n+1) → ℝ, (∏ i, whittakerBarnesGammaProduct a b ((ξ i:ℂ)*Complex.I))
        ∂whittakerSklyaninMeasure n)) := by
  let sA := ∑ i, a i
  let sB := ∑ i, b i
  let s := sA+sB
  let K := Complex.exp (-(log 2:ℂ)*(s:ℂ))
  let G := ∏ i, ∏ j, Complex.Gamma ((a i+b j:ℝ):ℂ)
  have hsA : 0 < sA := sum_pos (fun i _ ↦ ha i) univ_nonempty
  have hsB : 0 < sB := sum_pos (fun i _ ↦ hb i) univ_nonempty
  have hs : 0 < s := add_pos hsA hsB
  have hL : Tendsto (fun N ↦ ∏ i : Fin (n+1), barnesShiftedGammaRatio c (b i:ℂ) N) atTop (𝓝 1) := by
    simpa only [prod_const_one] using tendsto_finsetProd (univ : Finset (Fin (n+1)))
      (fun i _ ↦ tendsto_barnesShiftedGammaRatio hc (b i:ℂ))
  have hR : Tendsto (fun N ↦ ∏ i : Fin (n+1), barnesShiftedGammaRatio d (a i:ℂ) N) atTop (𝓝 1) := by
    simpa only [prod_const_one] using tendsto_finsetProd (univ : Finset (Fin (n+1)))
      (fun i _ ↦ tendsto_barnesShiftedGammaRatio hd (a i:ℂ))
  have hN : Tendsto (fun N : ℕ ↦ 2*N) atTop atTop := tendsto_atTop_mono (fun N ↦ by change N ≤ 2*N; omega) tendsto_id
  have hS := (tendsto_barnesShiftedGammaRatio (add_pos hc hd) (s:ℂ)).comp hN
  have hLimit := (((hL.mul hR).div hS (by norm_num : (1:ℂ) ≠ 0)).const_mul G).mul_const K
  simp only [mul_one,div_one,Function.comp_def] at hLimit
  have hValue : (∫ ξ : Fin (n+1) → ℝ, (∏ i, whittakerBarnesGammaProduct a b ((ξ i:ℂ)*Complex.I))
        ∂whittakerSklyaninMeasure n) = G*K := by
    have h := integral_whittakerBarnes_eq_of_pos a b ha hb 0
    have hAbel : (whittakerBarnesAbelExponent a b 0:ℂ) = -(log 2:ℂ)*(s:ℂ) := by
      simp only [whittakerBarnesAbelExponent,mul_zero,exp_zero,show (1:ℝ)+1 = 2 by norm_num,zero_sub,
        Complex.ofReal_neg,Complex.ofReal_mul,s,sA,sB]
      ring
    have hP : (∏ i, ∏ j, Complex.Gamma ((a j:ℂ)+(b i:ℂ))) = G := by
      unfold G
      simp only [Complex.ofReal_add]
      exact Finset.prod_comm
    simpa only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,hAbel,hP,K] using h
  rw [hValue]
  refine hLimit.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hNpos
  let x : ℝ := N+c
  let y : ℝ := N+d
  let E := Complex.exp (-(log (N:ℝ):ℂ)*(sA:ℂ))
  let F := Complex.exp (-(log (N:ℝ):ℂ)*(sB:ℂ))
  let H := Complex.exp (-(log ((2*N:ℕ):ℝ):ℂ)*(s:ℂ))
  have hExp : K*E*F = H := by
    unfold K E F H
    rw [← Complex.exp_add,← Complex.exp_add,Nat.cast_mul,Nat.cast_ofNat,
      log_mul (by norm_num) (Nat.cast_ne_zero.mpr hNpos.ne'),Complex.ofReal_add]
    congr 1
    push_cast [s]
    ring
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hAB : ((2*N:ℕ):ℝ)+(c+d) = x+y := by unfold x y; push_cast; ring
  have hABs : x+y+s = x+y+sA+sB := by unfold s; ring
  have hCross (i : Fin (n+1)) : y+a i = a i+y := add_comm _ _
  simp only [Pi.div_apply]
  rw [prod_barnesShiftedGammaRatio,prod_barnesShiftedGammaRatio,barnesShiftedGammaRatio,hAB]
  change G * ((F*(∏ i, Complex.Gamma ((x+b i:ℝ):ℂ))/Complex.Gamma (x:ℂ)^(n+1))*
      (E*(∏ i, Complex.Gamma ((y+a i:ℝ):ℂ))/Complex.Gamma (y:ℂ)^(n+1))/
        (H*Complex.Gamma (((x+y:ℝ):ℂ)+(s:ℂ))/Complex.Gamma ((x+y:ℝ):ℂ))) * K =
    rectangularBarnesGammaValue a b x y / (Complex.Gamma (x:ℂ)*Complex.Gamma (y:ℂ))^(n+1)
  simp only [hCross,rectangularBarnesGammaValue,mul_pow,← Complex.ofReal_add,hABs,G]
  field_simp [gamma_nonzero_real_pos hx,gamma_nonzero_real_pos hy,gamma_nonzero_real_pos (add_pos hx hy),
    gamma_nonzero_real_pos (show 0 < x+y+sA+sB by positivity),show H ≠ 0 from Complex.exp_ne_zero _]
  rw [← hExp]
  ring

/-- The rectangular Barnes integral with one more shape than spectral
coordinate on each side equals its Gamma product divided by the Gamma
function of the total shape. -/
theorem whittakerRectangularBarnesIntegral_eq_gamma {n : ℕ} (a b : Fin (n+2) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    whittakerRectangularBarnesIntegral a b =
      (∏ i, ∏ j, Complex.Gamma ((a i+b j:ℝ):ℂ))/
        Complex.Gamma (((∑ i, a i)+(∑ j, b j):ℝ):ℂ) := by
  let l := Fin.last (n+1)
  let a₀ (i : Fin (n+1)) := a i.castSucc
  let b₀ (i : Fin (n+1)) := b i.castSucc
  let sA := ∑ i, a₀ i
  let sB := ∑ i, b₀ i
  let c := a l
  let d := b l
  let A (x : ℝ) := Function.update a l x
  let B (y : ℝ) := Function.update b l y
  let I (x y : ℝ) := whittakerRectangularBarnesIntegral (A x) (B y)
  let G (x y : ℝ) := rectangularBarnesGammaValue a₀ b₀ x y
  have hA (x : ℝ) (hx : 0 < x) (i : Fin (n+2)) : 0 < A x i := by
    by_cases h : i=l
    · subst i; simpa only [A,Function.update_self] using hx
    · simpa only [A,Function.update_of_ne h] using ha i
  have hB (y : ℝ) (hy : 0 < y) (i : Fin (n+2)) : 0 < B y i := by
    by_cases h : i=l
    · subst i; simpa only [B,Function.update_self] using hy
    · simpa only [B,Function.update_of_ne h] using hb i
  have hSum (x y : ℝ) : (∑ i, (A x i:ℂ))+(∑ i, (B y i:ℂ)) = ((x+y+sA+sB:ℝ):ℂ) := by
    rw [← Complex.ofReal_sum,← Complex.ofReal_sum,← Complex.ofReal_add]
    congr 1
    rw [Fin.sum_univ_castSucc (A x),Fin.sum_univ_castSucc (B y)]
    simp only [A,B,Function.update_self,Function.update_of_ne (Fin.castSucc_ne_last _),sA,sB,a₀,b₀,l]
    ring
  have hL (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : I (x+1) y =
      (((x+y:ℝ):ℂ)*(∏ i, ((x+b₀ i:ℝ):ℂ)) / ((x+y+sA+sB:ℝ):ℂ)) * I x y := by
    have h := whittakerRectangularBarnesIntegral_increment_left (A x) (B y) (hA x hx) (hB y hy) l
    have hUpd : Function.update (A x) l (A x l+1) = A (x+1) := by unfold A; rw [Function.update_self,Function.update_idem]
    have hProd : (∏ i, ((A x l:ℂ)+(B y i:ℂ))) = ((x+y:ℝ):ℂ)*∏ i, ((x+b₀ i:ℝ):ℂ) := by
      rw [Fin.prod_univ_castSucc]
      simp only [A,B,Function.update_self,Function.update_of_ne (Fin.castSucc_ne_last _),b₀,l,Complex.ofReal_add]
      ring
    rwa [hUpd,hProd,hSum] at h
  have hR (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : I x (y+1) =
      (((x+y:ℝ):ℂ)*(∏ i, ((a₀ i+y:ℝ):ℂ)) / ((x+y+sA+sB:ℝ):ℂ)) * I x y := by
    have h := whittakerRectangularBarnesIntegral_increment_right (A x) (B y) (hA x hx) (hB y hy) l
    have hUpd : Function.update (B y) l (B y l+1) = B (y+1) := by unfold B; rw [Function.update_self,Function.update_idem]
    have hProd : (∏ i, ((A x i:ℂ)+(B y l:ℂ))) = ((x+y:ℝ):ℂ)*∏ i, ((a₀ i+y:ℝ):ℂ) := by
      rw [Fin.prod_univ_castSucc]
      simp only [A,B,Function.update_self,Function.update_of_ne (Fin.castSucc_ne_last _),a₀,l,Complex.ofReal_add]
      ring
    rwa [hUpd,hProd,hSum] at h
  have hG (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : G x y ≠ 0 :=
    rectangularBarnesGammaValue_ne_zero a₀ b₀ (fun i ↦ ha i.castSucc) (fun i ↦ hb i.castSucc) hx hy
  let D (N : ℕ) := I ((N:ℝ)+c) ((N:ℝ)+d) / G ((N:ℝ)+c) ((N:ℝ)+d)
  have hStep (N : ℕ) : D (N+1) = D N := by
    let x : ℝ := N+c
    let y : ℝ := N+d
    have hx : 0 < x := add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) (ha l)
    have hy : 0 < y := add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) (hb l)
    have hX : (((N+1:ℕ):ℝ)+c) = x+1 := by unfold x; push_cast; ring
    have hY : (((N+1:ℕ):ℝ)+d) = y+1 := by unfold y; push_cast; ring
    unfold D
    rw [hX,hY,hL x (y+1) hx (by positivity),hR x y hx hy]
    change _ = I x y / G x y
    have hGL := rectangularBarnesGammaValue_increment_left a₀ b₀ (fun i ↦ ha i.castSucc)
      (fun i ↦ hb i.castSucc) hx (show 0 < y+1 by positivity)
    have hGR := rectangularBarnesGammaValue_increment_right a₀ b₀ (fun i ↦ ha i.castSucc)
      (fun i ↦ hb i.castSucc) hx hy
    change G (x+1) (y+1) = _ * G x (y+1) at hGL
    change G x (y+1) = _ * G x y at hGR
    rw [hGL,hGR]
    have hPos : 0 < x+(y+1)+sA+sB := by
      have hsa : 0 < sA := sum_pos (fun i _ ↦ ha i.castSucc) univ_nonempty
      have hsb : 0 < sB := sum_pos (fun i _ ↦ hb i.castSucc) univ_nonempty
      positivity
    have hPos' : 0 < x+y+sA+sB := by
      have hsa : 0 < sA := sum_pos (fun i _ ↦ ha i.castSucc) univ_nonempty
      have hsb : 0 < sB := sum_pos (fun i _ ↦ hb i.castSucc) univ_nonempty
      positivity
    have hLprod : (∏ i, ((x+b₀ i:ℝ):ℂ)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦
      Complex.ofReal_ne_zero.mpr (add_pos hx (hb i.castSucc)).ne'
    have hRprod : (∏ i, ((a₀ i+y:ℝ):ℂ)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦
      Complex.ofReal_ne_zero.mpr (add_pos (ha i.castSucc) hy).ne'
    field_simp [hLprod,hRprod,Complex.ofReal_ne_zero.mpr hPos.ne',Complex.ofReal_ne_zero.mpr hPos'.ne',
      Complex.ofReal_ne_zero.mpr (show 0 < x+(y+1) by positivity).ne',Complex.ofReal_ne_zero.mpr (add_pos hx hy).ne',
      hG x y hx hy]
    simp only [sA,sB]
    ring
  have hConstant (N : ℕ) : D N = D 0 := by induction N with
    | zero => rfl
    | succ N h => exact (hStep N).trans h
  let W := ∫ ξ : Fin (n+1) → ℝ, (∏ i, whittakerBarnesGammaProduct a₀ b₀ ((ξ i:ℂ)*Complex.I))
      ∂whittakerSklyaninMeasure n
  have hW : W ≠ 0 := by
    unfold W
    have h := integral_whittakerBarnes_eq_of_pos a₀ b₀ (fun i ↦ ha i.castSucc) (fun i ↦ hb i.castSucc) 0
    simp only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul] at h
    rw [h]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun j _ ↦ by
      simpa only [a₀,b₀,Complex.ofReal_add] using gamma_nonzero_real_pos (add_pos (ha j.castSucc) (hb i.castSucc)))
      (Complex.exp_ne_zero _)
  have hIL := tendsto_whittakerRectangularBarnesIntegral_shift_last a b ha hb
  have hGL := tendsto_rectangularBarnesGammaValue a₀ b₀ (fun i ↦ ha i.castSucc) (fun i ↦ hb i.castSucc) (ha l) (hb l)
  have hLimit := hIL.div hGL hW
  rw [div_self hW] at hLimit
  have hD : Tendsto D atTop (𝓝 1) := by
    refine hLimit.congr fun N ↦ ?_
    have hcN : 0 < (N:ℝ)+c := by exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) (ha l)
    have hdN : 0 < (N:ℝ)+d := by exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) (hb l)
    let q := (Complex.Gamma ((N+c:ℝ):ℂ)*Complex.Gamma ((N+d:ℝ):ℂ))^(n+1)
    have hAeq : Function.update a (Fin.last (n+1)) (a (Fin.last (n+1))+N) = A (N+c) := by
      unfold A c l
      rw [add_comm (N:ℝ)]
    have hBeq : Function.update b (Fin.last (n+1)) (b (Fin.last (n+1))+N) = B (N+d) := by
      unfold B d l
      rw [add_comm (N:ℝ)]
    simp only [Pi.div_apply,hAeq,hBeq]
    change (I ((N:ℝ)+c) ((N:ℝ)+d) / q)/(G ((N:ℝ)+c) ((N:ℝ)+d) / q) =
      I ((N:ℝ)+c) ((N:ℝ)+d) / G ((N:ℝ)+c) ((N:ℝ)+d)
    exact div_div_div_cancel_right₀
      (pow_ne_zero _ (mul_ne_zero (gamma_nonzero_real_pos hcN) (gamma_nonzero_real_pos hdN))) _ _
  have hC : Tendsto D atTop (𝓝 (D 0)) := tendsto_const_nhds.congr (fun N ↦ (hConstant N).symm)
  have h0 := tendsto_nhds_unique hC hD
  have hFinal : whittakerRectangularBarnesIntegral a b = G c d := by
    have hE : I c d / G c d = 1 := by simpa only [D,Nat.cast_zero,zero_add] using h0
    rcases (div_eq_iff (hG c d (ha l) (hb l))).mp hE with he
    simpa only [I,A,B,c,d,Function.update_eq_self,one_mul] using he
  rw [hFinal]
  unfold G rectangularBarnesGammaValue
  have hP (i : Fin (n+1)) : (∏ j, Complex.Gamma ((a i.castSucc+b j:ℝ):ℂ)) =
      (∏ j : Fin (n+1), Complex.Gamma ((a₀ i+b₀ j:ℝ):ℂ))*Complex.Gamma ((a₀ i+d:ℝ):ℂ) := by
    rw [Fin.prod_univ_castSucc]
  rw [Fin.prod_univ_castSucc (fun i ↦ ∏ j, Complex.Gamma ((a i+b j:ℝ):ℂ)),
    Fin.prod_univ_castSucc (fun j ↦ Complex.Gamma ((a l+b j:ℝ):ℂ)),Fin.sum_univ_castSucc a,Fin.sum_univ_castSucc b]
  simp_rw [hP,prod_mul_distrib]
  rw [show (∑ i : Fin (n+1), a i.castSucc)+a l+((∑ i : Fin (n+1), b i.castSucc)+b l) = c+d+sA+sB by
    unfold c d sA sB a₀ b₀; ring]
  simp only [a₀,b₀,c,d,l]
  ring

end HalfSpaceKPZ.Polymer
