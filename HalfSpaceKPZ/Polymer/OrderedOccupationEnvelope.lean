module

public import HalfSpaceKPZ.Polymer.OrderedOccupationMoments

/-! # Summable moment envelopes from successive cut bounds -/

noncomputable section

public section

open Finset MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

/-- Only the gaps from the initial time to the last observed cut occur
in a conditional occupation bound for an unpinned chain. -/
@[expose] def oyInitialInverseSqrtGapProduct {n : ℕ} (s : ℝ) (q : Fin n → ℝ) : ℝ :=
  let u := Fin.cons (α := fun _ ↦ ℝ) s q
  ∏ i : Fin n, gapPower ((1/2:ℝ)-1) (u i.succ-u i.castSucc)

theorem oyInverseSqrtGapProduct_eq_initial_mul_terminal {n : ℕ} (s t : ℝ) (q : Fin n → ℝ) :
    oyInverseSqrtGapProduct s t q = oyInitialInverseSqrtGapProduct s q *
      gapPower ((1/2:ℝ)-1) (t-(Fin.cons (α := fun _ ↦ ℝ) s q) (Fin.last n)) := by
  unfold oyInverseSqrtGapProduct oyInitialInverseSqrtGapProduct
  rw [Fin.prod_univ_castSucc]
  simp only [oyPathTimes,Fin.cons_snoc_eq_snoc_cons,Fin.succ_castSucc,Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last]

theorem oyInitialInverseSqrtGapProduct_le {n : ℕ} {s t : ℝ} (hst : s < t)
    {q : Fin n → ℝ} (hq : q ∈ oyJumpSimplex n s t) :
    oyInitialInverseSqrtGapProduct s q ≤ √(t-s)*oyInverseSqrtGapProduct s t q := by
  let d := t-(Fin.cons (α := fun _ ↦ ℝ) s q) (Fin.last n)
  have hd : 0 < d := by
    have hh := oyPathTimes_strictMono_of_mem hst hq (Fin.castSucc_lt_succ (i := Fin.last n))
    simpa only [oyPathTimes,Fin.cons_snoc_eq_snoc_cons,Fin.succ_last,Fin.snoc_last,Fin.snoc_castSucc,d,sub_pos] using hh
  have hds : d ≤ t-s := by
    have h := (oyPathTimes_strictMono_of_mem hst hq).monotone (Fin.zero_le (Fin.last n).castSucc)
    exact sub_le_sub_left (by
      simpa only [oyPathTimes,Fin.cons_snoc_eq_snoc_cons,Fin.val_zero,Fin.snoc_zero,Fin.snoc_castSucc,
        Fin.cons_zero] using h) t
  have hU : 0 ≤ oyInitialInverseSqrtGapProduct s q := by
    unfold oyInitialInverseSqrtGapProduct gapPower
    exact Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  rw [oyInverseSqrtGapProduct_eq_initial_mul_terminal]
  change _ ≤ √(t-s)*(oyInitialInverseSqrtGapProduct s q * gapPower ((1/2:ℝ)-1) d)
  rw [show gapPower ((1/2:ℝ)-1) d = (√d)⁻¹ by
    rw [gapPower_eq _ hd,show (1/2:ℝ)-1 = -(1/2:ℝ) by norm_num,Real.rpow_neg hd.le,Real.sqrt_eq_rpow]]
  calc
    _ = √d*(oyInitialInverseSqrtGapProduct s q*(√d)⁻¹) := by field_simp [(Real.sqrt_pos.mpr hd).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hds) (by positivity)

/-- Any product bound in the successive observed gaps gives an exponential
moment bound depending only on the gap constant, prefactor, and time span. -/
theorem exists_integral_exp_le_of_initial_cut_bound {s t : ℝ} (hst : s < t)
    (D B : ℝ) (hD : 0 ≤ D) (hB : 0 ≤ B) :
    ∃ C : ℝ, ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (A : X × ℝ → ℝ) (_hA : Measurable A) {M : ℝ} (_hM : ∀ x v, 0 ≤ A (x,v) ∧ A (x,v) ≤ M),
      (∀ n : ℕ, ∀ q ∈ oyJumpSimplex n s t,
        (∫ x, ∏ i : Fin n,A (x,q i) ∂μ) ≤ D*B^n*oyInitialInverseSqrtGapProduct s q) →
      (∫ x, Real.exp (∫ v in Ioo s t, A (x,v)) ∂μ) ≤ C := by
  let g := Real.Gamma (1/2)
  let R (n : ℕ) := D*g*(B*√(t-s)*g)^n/Real.Gamma (((n:ℝ)+1)/2)
  have hg : 0 < g := Real.Gamma_pos_of_pos (by norm_num)
  have hR : Summable R := by
    have he (n : ℕ) : ((n:ℝ)+1)/2 = (n:ℝ)/2+1/2 := by ring
    simp only [R,he,mul_div_assoc]
    exact (summable_pow_div_Gamma_half_add _ (by positivity) (by norm_num : 0 < (1/2:ℝ))).mul_left _
  refine ⟨∑' n,R n,?_⟩
  intro X _ μ _ A hA M hM hCut
  let U (x : X) := ∫ v in Ioo s t, A (x,v)
  let ν : Measure ℝ := volume.restrict (Ioo s t)
  have : IsFiniteMeasure ν := by
    constructor
    rw [Measure.restrict_apply_univ,Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hU : Measurable U := (hA.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hUM (x : X) : 0 ≤ U x ∧ U x ≤ ν.real univ*M := by
    have hX : Measurable (fun v ↦ A (x,v)) := hA.comp (measurable_const.prodMk measurable_id)
    have hI : Integrable (fun v ↦ A (x,v)) ν :=
      (integrable_const M).mono' hX.aestronglyMeasurable (ae_of_all _ fun v ↦ by
        rw [Real.norm_of_nonneg (hM x v).1]
        exact (hM x v).2)
    exact ⟨integral_nonneg (fun v ↦ (hM x v).1),
      (integral_mono hI (integrable_const M) (fun v ↦ (hM x v).2)).trans_eq (integral_const M)⟩
  apply integral_exp_le_tsum_of_occupation_moments μ hU (ae_of_all _ hUM) R hR
  intro n
  change (∫ x, (∫ v in Ioo s t, A (x,v))^n/(n.factorial:ℝ) ∂μ) ≤ _
  rw [integral_pow_occupation_div_factorial_eq_ordered μ n s t A hA hM]
  let S := oyJumpSimplex n s t
  let V (q : Fin n → ℝ) := ∫ x, ∏ i : Fin n,A (x,q i) ∂μ
  let W (q : Fin n → ℝ) := (D*B^n*√(t-s))*oyInverseSqrtGapProduct s t q
  have hIS : IsFiniteMeasure ((volume : Measure (Fin n → ℝ)).restrict S) :=
    isFiniteMeasure_oyJumpSimplex_restrict n s t
  have hIV : IntegrableOn V S := (integrable_occupation_product μ n s t A hA hM).integral_prod_right
  have hIW : IntegrableOn W S := (integral_oyInverseSqrtGapProduct n hst).1.const_mul _
  refine (integral_mono_ae hIV hIW ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem (isOpen_oyJumpSimplex n s t).measurableSet] with q hq
    exact (hCut n q hq).trans ((mul_le_mul_of_nonneg_left (oyInitialInverseSqrtGapProduct_le hst hq)
      (mul_nonneg hD (pow_nonneg hB _))).trans_eq (mul_assoc _ _ _).symm)
  · unfold W
    rw [integral_const_mul,(integral_oyInverseSqrtGapProduct n hst).2]
    have hElapsed : √(t-s)*(t-s)^(((n:ℝ)+1)/2-1) = (√(t-s))^n := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (sub_nonneg.mpr hst.le),
        ← Real.rpow_add (sub_pos.mpr hst)]
      congr 1
      ring
    change (D*B^n*√(t-s))*((t-s)^(((n:ℝ)+1)/2-1)*(g^(n+1)/_)) = R n
    unfold R
    rw [mul_pow,mul_pow,pow_succ g]
    rw [show (D*B^n*√(t-s))*((t-s)^(((n:ℝ)+1)/2-1)*(g^n*g/Real.Gamma (((n:ℝ)+1)/2))) =
        D*B^n*(√(t-s)*(t-s)^(((n:ℝ)+1)/2-1))*(g^n*g/Real.Gamma (((n:ℝ)+1)/2)) by ring,hElapsed]
    ring

end HalfSpaceKPZ.Polymer
