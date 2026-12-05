module

public import HalfSpaceKPZ.Polymer.WhittakerMixedBarnesIntegral
public import HalfSpaceKPZ.Polymer.WhittakerMixedBarnesInterpolation
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # The shape recurrence of the companion mixed Barnes integral -/

public section

open Filter Finset MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

private theorem ae_injective_realSpectralCoordinates (n : ℕ) :
    ∀ᵐ y : Fin (n+1) → ℝ ∂volume, Function.Injective y := by
  have h (i j : Fin (n+1)) : ∀ᵐ y : Fin (n+1) → ℝ ∂volume, i ≠ j → y i ≠ y j := by
    by_cases hij : i=j
    · exact ae_of_all _ fun _ h ↦ (h hij).elim
    · obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
      have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) i
      have hMeas : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.1 ≠ p.2 k} := by
        change MeasurableSet ({p : ℝ × (Fin n → ℝ) | p.1 = p.2 k}ᶜ)
        exact (measurableSet_eq_fun (g := fun p : ℝ × (Fin n → ℝ) ↦ p.2 k)
          measurable_fst (by fun_prop)).compl
      have hP : ∀ᵐ p ∂(volume.prod volume : Measure (ℝ × (Fin n → ℝ))), p.1 ≠ p.2 k := by
        apply (Measure.ae_prod_iff_ae_ae hMeas).mpr
        refine ae_of_all _ fun w ↦ ?_
        have hn : ∀ᵐ t : ℝ ∂volume, w ≠ t := by simp [ae_iff,measure_singleton]
        exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ (volume : Measure ℝ)) k).ae hn
      filter_upwards [he.quasiMeasurePreserving.ae hP] with z hz _
      change z i ≠ z (i.succAbove k) at hz
      rwa [hk] at hz
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (h i)] with y hy i j he
  exact not_not.mp (fun hij ↦ hy i j hij he)

private theorem mixedBarnesCompanionProduct_increment_last {n : ℕ} (a : Fin (n+3) → ℂ)
    (β z : Fin (n+1) → ℂ) (hA : ∀ i, a (Fin.last (n+2))-z i ≠ 0)
    (hS : (∑ i, a i)-(∑ j, z j) ≠ 0) :
    mixedBarnesCompanionProduct (Function.update a (Fin.last (n+2)) (a (Fin.last (n+2))+1)) β z =
      mixedBarnesCompanionProduct a β z *
        ((∏ i, (a (Fin.last (n+2))-z i))/((∑ i, a i)-(∑ j, z j))) := by
  let l := Fin.last (n+2)
  let A := Function.update a l (a l+1)
  have hS' : (∑ i, A i)-(∑ j, z j) = ((∑ i, a i)-(∑ j, z j))+1 := by
    rw [Fin.sum_univ_castSucc A,Fin.sum_univ_castSucc a]
    simp only [A,l,Function.update_self,Function.update_of_ne (Fin.castSucc_ne_last _)]
    ring
  have hΓ (v : ℂ) (h : a l-v ≠ 0) : mixedBarnesCoordinateFactor A β v =
      (a l-v)*mixedBarnesCoordinateFactor a β v := by
    unfold mixedBarnesCoordinateFactor
    rw [Fin.prod_univ_castSucc (fun i ↦ Complex.Gamma (A i-v)),
      Fin.prod_univ_castSucc (fun i ↦ Complex.Gamma (a i-v))]
    simp only [A,l,Function.update_self,Function.update_of_ne (Fin.castSucc_ne_last _)]
    rw [show a (Fin.last (n+2))+1-v = (a (Fin.last (n+2))-v)+1 by ring,Complex.Gamma_add_one _ h]
    ring
  change mixedBarnesCompanionProduct A β z = _
  unfold mixedBarnesCompanionProduct mixedBarnesProduct
  rw [hS',Complex.Gamma_add_one _ hS,mul_inv]
  have hCoef (i : Fin (n+1)) := hΓ (z i) (hA i)
  simp_rw [hCoef,prod_mul_distrib,div_eq_mul_inv]
  ring

private theorem total_companion_shape_pos {n : ℕ} {a : Fin (n+3) → ℂ} {δ : ℝ}
    (hδ : 0 < δ) (ha : ∀ i, δ < (a i).re) (z : Fin (n+1) → ℂ) (hz : ∀ i, (z i).re = δ) :
    0 < ((∑ i, a i)-(∑ j, z j)).re := by
  have hRe {m : ℕ} (g : Fin m → ℂ) : (∑ i, g i).re = ∑ i, (g i).re := by
    simpa only [Complex.reCLM_apply] using map_sum Complex.reCLM g univ
  have h := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin (n+3)))) univ_nonempty (fun i _ ↦ ha i)
  simp only [Complex.sub_re,hRe,hz,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  push_cast at h ⊢
  linarith

private theorem companion_summand_total {n : ℕ} (a : Fin (n+3) → ℂ) (β : Fin (n+1) → ℂ) {δ : ℝ}
    (hδ : 0 < δ) (ha : ∀ i, δ < (a i).re) (z : Fin (n+1) → ℂ) (hz : ∀ i, (z i).re = δ)
    (hInj : Function.Injective z) (hSq : Function.Injective (fun i ↦ (z i)^2)) :
    let l := Fin.last (n+2)
    let A := a l
    (∑ i, mixedBarnesCompanionUnshiftedTerm a β A i z) +
      ((-1:ℂ)^(n+1))*(∑ i, mixedBarnesCompanionShiftedTerm a β A i z) =
      (-1:ℂ)^(n+1)*((∏ j, (A^2-(β j)^2))*mixedBarnesCompanionProduct a β z-
        (∏ j : Fin (n+2), (a j.castSucc+A))*
          mixedBarnesCompanionProduct (Function.update a l (A+1)) β z) := by
  intro l A
  let S := (∑ j, a j)-(∑ j, z j)
  let W := mixedBarnesCompanionProduct a β z
  let D := ∏ j, (A-z j)
  let T := ∏ j, (A^2-(z j)^2)
  let E := ∏ j : Fin (n+2), (a j.castSucc+A)
  let Q := ∏ j, (A^2-(β j)^2)
  let ε : ℂ := (-1:ℂ)^(n+1)
  have hA (j : Fin (n+1)) : A-z j ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have he := congrArg Complex.re h
    rw [hz] at he
    exact (ha l).ne' he
  have hNeg (j : Fin (n+1)) : z j ≠ -A := by
    intro h
    have he := congrArg Complex.re h
    rw [hz,Complex.neg_re] at he
    have haL : δ < A.re := ha l
    linarith
  have hS : S ≠ 0 := fun h ↦ (total_companion_shape_pos hδ ha z hz).ne' (by simpa only [S,Complex.zero_re] using congrArg Complex.re h)
  have hGoodSq (j : Fin (n+1)) : (z j)^2 ≠ A^2 := by
    intro h
    have hm : (A-z j)*(z j+A) = 0 := by linear_combination -h
    exact (mul_ne_zero (hA j) (fun h ↦ hNeg j (eq_neg_of_add_eq_zero_left h))) hm
  have hShift : mixedBarnesCompanionProduct (Function.update a l (A+1)) β z = W*(D/S) :=
    mixedBarnesCompanionProduct_increment_last a β z hA hS
  have hR := mixedBarnes_shiftedPolynomial_sum z β A hSq hGoodSq
  have hU := mixedBarnes_unshiftedShape_sum_companion z (fun j : Fin (n+2) ↦ a j.castSucc) A hInj hNeg
  have hSU : A+(∑ j : Fin (n+2), a j.castSucc)-(∑ j, z j) = S := by
    unfold S
    rw [Fin.sum_univ_castSucc a]
    unfold A l
    ring
  have hUSum : (∑ i, mixedBarnesCompanionUnshiftedTerm a β A i z) = (W/S)*(ε*(S*T-E*D)) := by
    unfold mixedBarnesCompanionUnshiftedTerm
    have hRe : ε*(S*T-E*D) = ∑ i, (∏ k : Fin (n+2), (a k.castSucc-z i))*(A-z i)*
        (∏ j ∈ univ.erase i, (A^2-(z j)^2))/(∏ j ∈ univ.erase i, (z i-z j)) := by
      rw [hSU] at hU
      exact hU.symm
    rw [hRe,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Fin.prod_univ_castSucc (fun k ↦ a k-z i)]
    unfold W S A l
    simp only [div_eq_mul_inv,mul_inv]
    ring
  have hRSum : (∑ i, mixedBarnesCompanionShiftedTerm a β A i z) = W*(Q-T) := by
    unfold mixedBarnesCompanionShiftedTerm
    rw [← hR,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold W
    ring
  rw [hUSum,hRSum,hShift]
  field_simp [hS]
  ring

/-- Integrating the regularized contour weights gives the exact increment
of one negative companion shape. The hypotheses state the absolute
integrability needed for Fubini and finite summation. -/
theorem mixedBarnesCompanionIntegral_increment_last {n : ℕ} (a : Fin (n+3) → ℂ)
    (β : Fin (n+1) → ℂ) {δ : ℝ} (hδ : 0 < δ) (ha : ∀ i, δ < (a i).re) (hβ : ∀ i, |(β i).re| < δ)
    (hU : ∀ i, Integrable (fun y ↦ mixedBarnesCompanionUnshiftedTerm a β (a (Fin.last (n+2))) i
      (finiteVerticalPoint (fun _ ↦ δ) y)))
    (hR : ∀ i, Integrable (fun y ↦ mixedBarnesCompanionShiftedTerm a β (a (Fin.last (n+2))) i
      (finiteVerticalPoint (fun _ ↦ δ) y)))
    (hI : Integrable (fun y ↦ mixedBarnesCompanionProduct a β (finiteVerticalPoint (fun _ ↦ δ) y)))
    (hJ : Integrable (fun y ↦ mixedBarnesCompanionProduct
      (Function.update a (Fin.last (n+2)) (a (Fin.last (n+2))+1)) β (finiteVerticalPoint (fun _ ↦ δ) y))) :
    mixedBarnesCompanionIntegral (Function.update a (Fin.last (n+2)) (a (Fin.last (n+2))+1)) β δ =
      ((∏ j, ((a (Fin.last (n+2)))^2-(β j)^2))/
        (∏ j : Fin (n+2), (a j.castSucc+a (Fin.last (n+2)))))*mixedBarnesCompanionIntegral a β δ := by
  let l := Fin.last (n+2)
  let A := a l
  let ε : ℂ := (-1:ℂ)^(n+1)
  let z := finiteVerticalPoint (fun _ : Fin (n+1) ↦ δ)
  let W (y : Fin (n+1) → ℝ) := mixedBarnesCompanionProduct a β (z y)
  let V (y : Fin (n+1) → ℝ) := mixedBarnesCompanionProduct (Function.update a l (A+1)) β (z y)
  let U (i : Fin (n+1)) (y : Fin (n+1) → ℝ) := mixedBarnesCompanionUnshiftedTerm a β A i (z y)
  let R (i : Fin (n+1)) (y : Fin (n+1) → ℝ) := mixedBarnesCompanionShiftedTerm a β A i (z y)
  let Q := ∏ j, (A^2-(β j)^2)
  let E := ∏ j : Fin (n+2), (a j.castSucc+A)
  have hSign : (-1:ℂ)^n+ε = 0 := by unfold ε; rw [pow_succ]; ring
  have hε : ε ≠ 0 := pow_ne_zero _ (by norm_num)
  have hSum : (∫ y, (∑ i, U i y)+ε*(∑ i, R i y)) = 0 := by
    have hUS := integrable_finsetSum univ fun i _ ↦ hU i
    have hRS := integrable_finsetSum univ fun i _ ↦ hR i
    rw [integral_add hUS (hRS.const_mul ε),integral_const_mul,
      integral_finsetSum _ (fun i _ ↦ hU i),integral_finsetSum _ (fun i _ ↦ hR i)]
    have hStep (i : Fin (n+1)) : (∫ y, U i y) = (-1:ℂ)^n*(∫ y, R i y) :=
      integral_mixedBarnesCompanionTerm_shift a β A i hδ ha hβ (hU i) (hR i)
    change (∑ i, (∫ y, U i y))+ε*(∑ i, ∫ y, R i y) = 0
    simp_rw [hStep]
    rw [← mul_sum,← add_mul,hSign,zero_mul]
  have hAE : ∀ᵐ y : Fin (n+1) → ℝ, (∑ i, U i y)+ε*(∑ i, R i y) = ε*(Q*W y-E*V y) := by
    filter_upwards [ae_injective_realSpectralCoordinates n] with y hy
    have hz (i : Fin (n+1)) : (z y i).re = δ := by simp [z,finiteVerticalPoint,Complex.mul_re]
    have hi (i : Fin (n+1)) : (z y i).im = y i := by simp [z,finiteVerticalPoint,Complex.mul_im]
    have hZ : Function.Injective (z y) := fun i j h ↦ by
      apply hy
      simpa only [hi] using congrArg Complex.im h
    have hSq : Function.Injective (fun i ↦ (z y i)^2) := fun i j h ↦ by
      apply hy
      have hE := congrArg Complex.im h
      simp only [pow_two,Complex.mul_im,hz,hi] at hE
      have hh : (2*δ)*(y i) = (2*δ)*(y j) := by linarith
      exact mul_left_cancel₀ (by positivity : (2*δ:ℝ) ≠ 0) hh
    exact companion_summand_total a β hδ ha (z y) hz hZ hSq
  rw [integral_congr_ae hAE,integral_const_mul,integral_sub (hI.const_mul Q) (hJ.const_mul E),
    integral_const_mul,integral_const_mul] at hSum
  have hE : E ≠ 0 := prod_ne_zero_iff.mpr fun i _ h ↦ by
    have he := congrArg Complex.re h
    simp only [Complex.add_re,Complex.zero_re] at he
    linarith [ha i.castSucc,ha l]
  have h := (sub_eq_zero.mp ((mul_eq_zero.mp hSum).resolve_left hε)).symm
  have hEq : (∫ y, V y) = (Q/E)*(∫ y, W y) := by
    apply mul_left_cancel₀ hE
    rw [h,← mul_assoc,mul_comm E (Q/E),div_mul_cancel₀ _ hE]
  unfold mixedBarnesCompanionIntegral
  change (∫ y, V y)/_ = (Q/E)*((∫ y, W y)/_)
  rw [hEq]
  ring

end HalfSpaceKPZ.Polymer
