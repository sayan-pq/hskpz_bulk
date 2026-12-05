module

public import HalfSpaceKPZ.Polymer.AiryDifferentialEquation
public import HalfSpaceKPZ.Polymer.AiryKernelTrace
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.MonotoneConvergence

open scoped Topology

/-! # Two-sided square-root growth of the negative Airy diagonal -/

noncomputable section

public section

open Filter MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

private def airyNegativePosition (t : ℝ) : ℝ := airyAi (-t)

private def airyNegativeSlope (t : ℝ) : ℝ := deriv airyAi (-t)

private theorem hasDerivAt_airyNegativePosition (t : ℝ) :
    HasDerivAt airyNegativePosition (-airyNegativeSlope t) t := by
  have h := (hasDerivAt_airyAi (-t)).comp t (hasDerivAt_id t).neg
  unfold airyNegativePosition airyNegativeSlope
  simpa only [Function.comp_def,id_eq,mul_neg,mul_one] using h

private theorem hasDerivAt_airyNegativeSlope (t : ℝ) :
    HasDerivAt airyNegativeSlope (t*airyNegativePosition t) t := by
  have h := (hasDerivAt_deriv_airyAi (-t)).comp t (hasDerivAt_id t).neg
  unfold airyNegativePosition airyNegativeSlope
  simpa only [Function.comp_def,id_eq,mul_neg,mul_one,neg_mul,neg_neg]
    using h

private def airyNegativeScaledEnergy (t : ℝ) : ℝ :=
  t^(-1/2:ℝ)*(airyNegativeSlope t)^2+t^(1/2:ℝ)*(airyNegativePosition t)^2

private def airyNegativeModifiedEnergy (t : ℝ) : ℝ :=
  airyNegativeScaledEnergy t - (1/2:ℝ)*t^(-3/2:ℝ)*airyNegativePosition t*airyNegativeSlope t

private theorem rpow_mul_rpow_cancel (t e : ℝ) (ht : 0 < t) :
    t^e*t^(-e) = 1 := by rw [← Real.rpow_add ht,add_neg_cancel,Real.rpow_zero]

private theorem mul_rpow_pred_eq_rpow (t e : ℝ) (ht : 0 < t) :
    t*t^(e-1) = t^e := by
  calc
    _ = t^(1:ℝ)*t^(e-1) := by rw [Real.rpow_one]
    _ = t^((1:ℝ)+(e-1)) := (Real.rpow_add ht _ _).symm
    _ = _ := by congr 1; ring

private theorem hasDerivAt_airyNegativeModifiedEnergy {t : ℝ} (ht : 0 < t) :
    HasDerivAt airyNegativeModifiedEnergy
      ((3/4:ℝ)*t^(-5/2:ℝ)*airyNegativePosition t*airyNegativeSlope t) t := by
  let a := airyNegativePosition
  let b := airyNegativeSlope
  have ha := hasDerivAt_airyNegativePosition t
  have hb := hasDerivAt_airyNegativeSlope t
  have h₁ := (Real.hasDerivAt_rpow_const (p := (-1/2:ℝ)) (Or.inl ht.ne')).mul (hb.pow 2)
  have h₂ := (Real.hasDerivAt_rpow_const (p := (1/2:ℝ)) (Or.inl ht.ne')).mul (ha.pow 2)
  have h₃ := ((((Real.hasDerivAt_rpow_const (p := (-3/2:ℝ)) (Or.inl ht.ne')).const_mul
    (1/2:ℝ)).mul ha).mul hb)
  have h := (h₁.add h₂).sub h₃
  have hA : t*t^(-1/2:ℝ) = t^(1/2:ℝ) := by
    simpa only [show (1/2:ℝ)-1 = -1/2 by norm_num] using mul_rpow_pred_eq_rpow t (1/2) ht
  have hB : t*t^(-3/2:ℝ) = t^(-1/2:ℝ) := by
    simpa only [show (-1/2:ℝ)-1 = -3/2 by norm_num] using mul_rpow_pred_eq_rpow t (-1/2) ht
  convert h using 1
  · rfl
  · simp only [Pi.pow_apply,Pi.mul_apply,Nat.cast_ofNat,show (2:ℕ)-1 = 1 by decide,pow_one,
      show (-1/2:ℝ)-1 = -3/2 by norm_num,show (1/2:ℝ)-1 = -1/2 by norm_num,
      show (-3/2:ℝ)-1 = -5/2 by norm_num]
    linear_combination -(2*airyNegativePosition t*airyNegativeSlope t)*hA +
      ((1/2:ℝ)*(airyNegativePosition t)^2)*hB

private theorem abs_airyNegative_product_le_half_energy {t : ℝ} (ht : 0 < t) :
    |airyNegativePosition t*airyNegativeSlope t| ≤ airyNegativeScaledEnergy t/2 := by
  let a := airyNegativePosition t
  let b := airyNegativeSlope t
  let A := t^(1/4:ℝ)*a
  let B := t^(-1/4:ℝ)*b
  have hAB : A*B = a*b := by
    unfold A B
    have hh : t^(1/4:ℝ)*t^(-1/4:ℝ) = 1 := by
      simpa only [neg_div] using rpow_mul_rpow_cancel t (1/4) ht
    linear_combination (a*b)*hh
  have hAsq : A^2 = t^(1/2:ℝ)*a^2 := by
    unfold A
    rw [mul_pow,← Real.rpow_mul_natCast ht.le]
    norm_num
  have hBsq : B^2 = t^(-1/2:ℝ)*b^2 := by
    unfold B
    rw [mul_pow,← Real.rpow_mul_natCast ht.le]
    norm_num
  have h := sq_nonneg (|A|-|B|)
  rw [sub_sq,sq_abs,sq_abs,mul_assoc 2 |A| |B|,← abs_mul,hAB,hAsq,hBsq] at h
  unfold airyNegativeScaledEnergy
  change |a*b| ≤ (t^(-1/2:ℝ)*b^2+t^(1/2:ℝ)*a^2)/2
  linarith only [h]

private theorem airyNegativeScaledEnergy_nonneg (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ airyNegativeScaledEnergy t := by unfold airyNegativeScaledEnergy; positivity

private theorem airyNegativeModifiedEnergy_comparison {t : ℝ} (ht : 1 ≤ t) :
    (3/4:ℝ)*airyNegativeScaledEnergy t ≤ airyNegativeModifiedEnergy t ∧
    airyNegativeModifiedEnergy t ≤ (5/4:ℝ)*airyNegativeScaledEnergy t := by
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hb : t^(-3/2:ℝ) ≤ 1 := by
    have h := Real.rpow_le_rpow_of_nonpos (x := 1) (y := t) zero_lt_one ht
      (by norm_num : (-3/2:ℝ) ≤ 0)
    simpa only [Real.one_rpow] using h
  have hc : |(1/2:ℝ)*t^(-3/2:ℝ)*airyNegativePosition t*airyNegativeSlope t| ≤
      airyNegativeScaledEnergy t/4 := by
    rw [mul_assoc _ (airyNegativePosition t) (airyNegativeSlope t),abs_mul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/2*t^(-3/2:ℝ))]
    calc
      _ ≤ (1/2:ℝ)*t^(-3/2:ℝ)*(airyNegativeScaledEnergy t/2) :=
        mul_le_mul_of_nonneg_left (abs_airyNegative_product_le_half_energy ht') (by positivity)
      _ ≤ _ := by
        nlinarith only [mul_le_mul_of_nonneg_right hb (airyNegativeScaledEnergy_nonneg t ht'.le)]
  obtain ⟨hl,hu⟩ := abs_le.mp hc
  unfold airyNegativeModifiedEnergy
  exact ⟨by linarith only [hu],by linarith only [hl]⟩

private theorem airyNegativeModifiedEnergy_nonneg {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ airyNegativeModifiedEnergy t :=
  (mul_nonneg (by norm_num) (airyNegativeScaledEnergy_nonneg t (zero_le_one.trans ht))).trans
    (airyNegativeModifiedEnergy_comparison ht).1

private theorem abs_deriv_airyNegativeModifiedEnergy_le {t : ℝ} (ht : 1 ≤ t) :
    |(3/4:ℝ)*t^(-5/2:ℝ)*airyNegativePosition t*airyNegativeSlope t| ≤
      (1/2:ℝ)*t^(-5/2:ℝ)*airyNegativeModifiedEnergy t := by
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have h := abs_airyNegative_product_le_half_energy ht'
  rw [mul_assoc _ (airyNegativePosition t) (airyNegativeSlope t),abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 3/4*t^(-5/2:ℝ))]
  calc
    _ ≤ (3/4:ℝ)*t^(-5/2:ℝ)*(airyNegativeScaledEnergy t/2) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_left (airyNegativeModifiedEnergy_comparison ht).1
        (show 0 ≤ t^(-5/2:ℝ) from by positivity)]

private theorem airyKernel_negative_eq_scaledEnergy {t : ℝ} (ht : 0 < t) :
    airyKernel (-t) (-t) = t^(1/2:ℝ)*airyNegativeScaledEnergy t := by
  rw [airyKernel_diag_eq_deriv]
  unfold airyNegativeScaledEnergy airyNegativePosition airyNegativeSlope
  have hA : t^(1/2:ℝ)*t^(-1/2:ℝ) = 1 := by simpa only [neg_div] using rpow_mul_rpow_cancel t (1/2) ht
  have hB : t^(1/2:ℝ)*t^(1/2:ℝ) = t := by
    rw [← Real.rpow_add ht,show (1/2:ℝ)+1/2 = 1 by norm_num,Real.rpow_one]
  linear_combination -(deriv airyAi (-t))^2*hA - (airyAi (-t))^2*hB

private theorem airyNegativeModifiedEnergy_one_pos : 0 < airyNegativeModifiedEnergy 1 := by
  have h := airyKernel_zero_pos.trans_le (airyKernel_zero_le_diagonal (by norm_num : -(1:ℝ) ≤ 0))
  rw [airyKernel_negative_eq_scaledEnergy (t := 1) one_pos,Real.one_rpow,one_mul] at h
  exact (mul_pos (by norm_num) h).trans_le (airyNegativeModifiedEnergy_comparison le_rfl).1

private theorem hasDerivAt_airyNegativeEnergyWeight (c : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (c*s^(-3/2:ℝ)))
      (Real.exp (c*t^(-3/2:ℝ))*(c*(-3/2:ℝ)*t^(-5/2:ℝ))) t := by
  have h := ((Real.hasDerivAt_rpow_const (p := (-3/2:ℝ)) (Or.inl ht.ne')).const_mul c).exp
  simpa only [show (-3/2:ℝ)-1 = -5/2 by norm_num,mul_assoc] using h

private theorem monotoneOn_airyNegativeWeightedEnergy :
    MonotoneOn (fun t : ℝ ↦ Real.exp (-(1/3:ℝ)*t^(-3/2:ℝ))*airyNegativeModifiedEnergy t)
      (Ici 1) := by
  let L (t : ℝ) := Real.exp (-(1/3:ℝ)*t^(-3/2:ℝ))*airyNegativeModifiedEnergy t
  have hd (t : ℝ) (ht : t ∈ Ici 1) : ∃ c : ℝ, 0 ≤ c ∧ HasDerivAt L c t := by
    have hp : 0 < t := zero_lt_one.trans_le ht
    refine ⟨_,?_,(hasDerivAt_airyNegativeEnergyWeight (-(1/3)) hp).mul
      (hasDerivAt_airyNegativeModifiedEnergy hp)⟩
    have hb := (abs_le.mp (abs_deriv_airyNegativeModifiedEnergy_le ht)).1
    have hc := mul_le_mul_of_nonneg_left hb (Real.exp_nonneg (-(1/3:ℝ)*t^(-3/2:ℝ)))
    nlinarith only [hc]
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact fun t ht ↦ ((hd t ht).choose_spec.2).continuousAt.continuousWithinAt
  · exact fun t ht ↦ ((hd t (interior_subset ht)).choose_spec.2).differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨c,hc,hDeriv⟩ := hd t (interior_subset ht)
    rwa [hDeriv.deriv]

private theorem antitoneOn_airyNegativeWeightedEnergy :
    AntitoneOn (fun t : ℝ ↦ Real.exp ((1/3:ℝ)*t^(-3/2:ℝ))*airyNegativeModifiedEnergy t)
      (Ici 1) := by
  let U (u : ℝ) := Real.exp ((1/3:ℝ)*u^(-3/2:ℝ))*airyNegativeModifiedEnergy u
  have hU (u : ℝ) (hu : u ∈ Ici 1) : ∃ c : ℝ, c ≤ 0 ∧ HasDerivAt U c u := by
    have hp : 0 < u := zero_lt_one.trans_le hu
    refine ⟨_,?_,(hasDerivAt_airyNegativeEnergyWeight (1/3) hp).mul
      (hasDerivAt_airyNegativeModifiedEnergy hp)⟩
    have hb := (abs_le.mp (abs_deriv_airyNegativeModifiedEnergy_le hu)).2
    have hc := mul_le_mul_of_nonneg_left hb (Real.exp_nonneg ((1/3:ℝ)*u^(-3/2:ℝ)))
    nlinarith only [hc]
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact fun u hu ↦ ((hU u hu).choose_spec.2).continuousAt.continuousWithinAt
  · exact fun u hu ↦ ((hU u (interior_subset hu)).choose_spec.2).differentiableAt.differentiableWithinAt
  · intro u hu
    obtain ⟨c,hc,hd⟩ := hU u (interior_subset hu)
    rwa [hd.deriv]

private theorem airyNegativeModifiedEnergy_bounds {t : ℝ} (ht : 1 ≤ t) :
    exp (-(1/3:ℝ))*airyNegativeModifiedEnergy 1 ≤ airyNegativeModifiedEnergy t ∧
    airyNegativeModifiedEnergy t ≤ exp (1/3:ℝ)*airyNegativeModifiedEnergy 1 := by
  let Q := airyNegativeModifiedEnergy
  let L (u : ℝ) := Real.exp (-(1/3:ℝ)*u^(-3/2:ℝ))*Q u
  let U (u : ℝ) := Real.exp ((1/3:ℝ)*u^(-3/2:ℝ))*Q u
  have hLo := monotoneOn_airyNegativeWeightedEnergy (show (1:ℝ) ∈ Ici 1 from le_rfl) ht ht
  have hHi := antitoneOn_airyNegativeWeightedEnergy (show (1:ℝ) ∈ Ici 1 from le_rfl) ht ht
  have hLt : L t ≤ Q t := by
    unfold L
    exact mul_le_of_le_one_left (airyNegativeModifiedEnergy_nonneg ht)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))
  have hUt : Q t ≤ U t := by
    unfold U
    exact le_mul_of_one_le_left (airyNegativeModifiedEnergy_nonneg ht)
      (Real.one_le_exp_iff.mpr (by positivity))
  simpa only [L,U,Q,Real.one_rpow,mul_one] using And.intro (hLo.trans hLt) (hUt.trans hHi)

/-- The negative Airy kernel diagonal is comparable to the square root
of the distance below the soft edge, uniformly beyond unit distance. -/
theorem exists_airyKernel_negative_diagonal_bounds :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ t : ℝ, 1 ≤ t →
      a*Real.sqrt t ≤ airyKernel (-t) (-t) ∧ airyKernel (-t) (-t) ≤ b*Real.sqrt t := by
  let a := (4/5:ℝ)*Real.exp (-(1/3))*airyNegativeModifiedEnergy 1
  let b := (4/3:ℝ)*Real.exp (1/3)*airyNegativeModifiedEnergy 1
  have hq := airyNegativeModifiedEnergy_one_pos
  refine ⟨a,b,by unfold a; positivity,by unfold b; positivity,fun t ht ↦ ?_⟩
  have hp : 0 < t := zero_lt_one.trans_le ht
  obtain ⟨hL,hU⟩ := airyNegativeModifiedEnergy_bounds ht
  obtain ⟨hQ₁,hQ₂⟩ := airyNegativeModifiedEnergy_comparison ht
  have ha : a ≤ airyNegativeScaledEnergy t := by unfold a; linarith only [hL,hQ₂]
  have hb : airyNegativeScaledEnergy t ≤ b := by unfold b; linarith only [hU,hQ₁]
  rw [airyKernel_negative_eq_scaledEnergy hp,← Real.sqrt_eq_rpow,mul_comm a,mul_comm b]
  exact ⟨mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _),
    mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)⟩


/-- The number-intensity trace above a negative cutoff grows as the
three-halves power of the distance below the soft edge. -/
theorem exists_airyKernel_negative_trace_bounds :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ t : ℝ, 2 ≤ t →
      a*t*Real.sqrt t ≤ (∫ x in Ioi (-t), airyKernel x x) ∧
      (∫ x in Ioi (-t), airyKernel x x) ≤ b*t*Real.sqrt t := by
  obtain ⟨a,b,ha,hb,h⟩ := exists_airyKernel_negative_diagonal_bounds
  let K (x : ℝ) := airyKernel x x
  let D := ∫ x in Ioi (-(1:ℝ)), K x
  have hK (x : ℝ) : 0 ≤ K x := by
    unfold K
    unfold airyKernel
    exact integral_nonneg fun _ ↦ mul_self_nonneg _
  have hD : 0 ≤ D := integral_nonneg hK
  refine ⟨a/4,b+D,by positivity,add_pos_of_pos_of_nonneg hb hD,fun t ht ↦ ?_⟩
  have hp : 0 ≤ t := by linarith
  have hsplit : -t ≤ -(1:ℝ) := by linarith
  have hhalf : -t ≤ -t/2 := by linarith
  have hSmallSqrt : Real.sqrt t/2 ≤ Real.sqrt (t/2) := by
    rw [Real.sqrt_div hp]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
      (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)])
  have hLower (x : ℝ) (hx : x ∈ Ioc (-t) (-t/2)) :
      a*(Real.sqrt t/2) ≤ K x := by
    have hxp : 1 ≤ -x := by linarith [hx.2]
    have hS := hSmallSqrt.trans (Real.sqrt_le_sqrt (show t/2 ≤ -x by linarith [hx.2]))
    exact (mul_le_mul_of_nonneg_left hS ha.le).trans (by
      simpa only [neg_neg] using (h (-x) hxp).1)
  have iK : IntegrableOn K (Ioi (-t)) := integrableOn_airyKernel_diagonal _
  have hUpper (x : ℝ) (hx : x ∈ Ioc (-t) (-(1:ℝ))) :
      K x ≤ b*Real.sqrt t := by
    have hxp : 1 ≤ -x := by linarith [hx.2]
    have hS := Real.sqrt_le_sqrt (show -x ≤ t by linarith [hx.1])
    exact (by simpa only [neg_neg] using (h (-x) hxp).2 : K x ≤ b*Real.sqrt (-x)).trans
      (mul_le_mul_of_nonneg_left hS hb.le)
  have hVolLo : (∫ _ in Ioc (-t) (-t/2), a*(Real.sqrt t/2)) =
      (a/4)*t*Real.sqrt t := by
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hhalf]
    ring
  have hVolHi : (∫ _ in Ioc (-t) (-(1:ℝ)), b*Real.sqrt t) = (t-1)*(b*Real.sqrt t) := by
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hsplit]
    ring
  constructor
  · rw [← hVolLo]
    refine (setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
      (iK.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc hLower).trans ?_
    exact setIntegral_mono_set iK (Eventually.of_forall hK)
      (Eventually.of_forall fun _ hX ↦ Ioc_subset_Ioi_self hX)
  · have hSum : (∫ x in Ioi (-t), K x) = (∫ x in Ioc (-t) (-(1:ℝ)), K x)+D := by
      rw [← Ioc_union_Ioi_eq_Ioi hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (iK.mono_set Ioc_subset_Ioi_self) (integrableOn_airyKernel_diagonal (-(1:ℝ)))]
    have hShort : (∫ x in Ioc (-t) (-(1:ℝ)), K x) ≤ (t-1)*(b*Real.sqrt t) := by
      rw [← hVolHi]
      exact setIntegral_mono_on (iK.mono_set Ioc_subset_Ioi_self)
        (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc hUpper
    have hS : 1 ≤ Real.sqrt t := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    have hLarge : 1 ≤ t*Real.sqrt t := one_le_mul_of_one_le_of_one_le (by linarith) hS
    have hD' : D ≤ D*(t*Real.sqrt t) := le_mul_of_one_le_right hD hLarge
    rw [hSum]
    nlinarith only [hShort,hD',mul_nonneg hb.le (Real.sqrt_nonneg t)]


/-- The negative Airy diagonal has square-root growth with an inverse
depth error. The value of the leading coefficient is fixed separately. -/
theorem exists_tendsto_airyKernel_negative_diagonal_with_error :
    ∃ c B : ℝ, 0 < c ∧ 0 ≤ B ∧
      Tendsto (fun t : ℝ ↦ airyKernel (-t) (-t)/Real.sqrt t) atTop (𝓝 c) ∧
      ∀ t ≥ 1, |t*(airyKernel (-t) (-t)-c*Real.sqrt t)| ≤ B := by
  let Q := airyNegativeModifiedEnergy
  let W (t : ℝ) := Real.exp (-(1/3:ℝ)*t^(-3/2:ℝ))*Q t
  let V (t : ℝ) := W (max 1 t)
  have hMono : Monotone V := by
    intro s t hst
    exact monotoneOn_airyNegativeWeightedEnergy (le_max_left _ _) (le_max_left _ _)
      (max_le_max_left _ hst)
  have hBdd : BddAbove (range V) := by
    refine ⟨Real.exp (1/3:ℝ)*Q 1,?_⟩
    rintro _ ⟨t,rfl⟩
    have ht : 1 ≤ max 1 t := le_max_left _ _
    exact (mul_le_of_le_one_left (airyNegativeModifiedEnergy_nonneg ht)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))).trans
      (airyNegativeModifiedEnergy_bounds ht).2
  let c := ⨆ t : ℝ, V t
  have hC : 0 < c := by
    have hV : 0 < V 1 := by
      unfold V W Q
      rw [max_self]
      exact mul_pos (Real.exp_pos _) airyNegativeModifiedEnergy_one_pos
    exact hV.trans_le (le_ciSup hBdd 1)
  have hV := tendsto_atTop_ciSup hMono hBdd
  have hW : Tendsto W atTop (𝓝 c) := hV.congr' (by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    unfold V
    rw [max_eq_right ht])
  have hρ : Tendsto (fun t : ℝ ↦ t^(-3/2:ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/2)
  have hWeight : Tendsto (fun t : ℝ ↦ Real.exp ((1/3:ℝ)*t^(-3/2:ℝ))) atTop (𝓝 1) := by
    have h := Real.continuous_exp.continuousAt.tendsto.comp (hρ.const_mul (1/3:ℝ))
    simpa only [mul_zero,Real.exp_zero,Function.comp_def] using h
  have hQ : Tendsto Q atTop (𝓝 c) := by
    have h := hW.mul hWeight
    rw [mul_one] at h
    refine h.congr fun t ↦ ?_
    unfold W
    rw [mul_comm (Real.exp _) (Q t),mul_assoc,← Real.exp_add]
    rw [show -(1/3:ℝ)*t^(-3/2:ℝ)+(1/3:ℝ)*t^(-3/2:ℝ) = 0 by ring,Real.exp_zero,mul_one]
  let E (t : ℝ) := (1/2:ℝ)*t^(-3/2:ℝ)*airyNegativePosition t*airyNegativeSlope t
  let M := (4/3:ℝ)*Real.exp (1/3:ℝ)*Q 1
  let N := Real.exp (1/3:ℝ)*Q 1
  have hN : 0 ≤ N := mul_nonneg (Real.exp_nonneg _) airyNegativeModifiedEnergy_one_pos.le
  have hM : 0 ≤ M := by dsimp [M,Q]; positivity [airyNegativeModifiedEnergy_one_pos]
  have hErrE (t : ℝ) (ht : 1 ≤ t) : ‖E t‖ ≤ (M/4)*t^(-3/2:ℝ) := by
    have ht' := zero_lt_one.trans_le ht
    have hR : airyNegativeScaledEnergy t ≤ M := by
      unfold M Q
      linarith only [(airyNegativeModifiedEnergy_comparison ht).1,(airyNegativeModifiedEnergy_bounds ht).2]
    unfold E
    rw [Real.norm_eq_abs,mul_assoc _ (airyNegativePosition t) (airyNegativeSlope t),abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (1/2:ℝ)*t^(-3/2:ℝ))]
    have hP : |airyNegativePosition t*airyNegativeSlope t| ≤ M/2 :=
      (abs_airyNegative_product_le_half_energy ht').trans (div_le_div_of_nonneg_right hR (by norm_num))
    exact (mul_le_mul_of_nonneg_left hP (by positivity)).trans_eq (by ring)
  have hE : Tendsto E atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop (1:ℝ)).mono hErrE)
      (by simpa only [mul_zero] using hρ.const_mul (M/4))
  have hR : Tendsto airyNegativeScaledEnergy atTop (𝓝 c) := by
    have h := hQ.add hE
    rw [add_zero] at h
    refine h.congr fun t ↦ ?_
    unfold Q airyNegativeModifiedEnergy E
    ring
  let B := N*Real.exp (1/3)/3+M/4
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨c,B,hC,hB,hR.congr' ?_,?_⟩
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [airyKernel_negative_eq_scaledEnergy ht,← Real.sqrt_eq_rpow,mul_comm,
      mul_div_cancel_right₀ _ (Real.sqrt_pos_of_pos ht).ne']
  · intro t ht
    have ht' := zero_lt_one.trans_le ht
    let s := (1/3:ℝ)*t^(-3/2:ℝ)
    have hs : 0 ≤ s := by unfold s; positivity
    have hs' : s ≤ 1/3 := by
      apply mul_le_of_le_one_right (by norm_num)
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos zero_lt_one ht (by norm_num : (-3/2:ℝ) ≤ 0)
    have hLo : exp (-s)*Q t ≤ c := by
      apply ge_of_tendsto hW
      filter_upwards [eventually_ge_atTop t] with u hu
      simpa only [W,s,neg_mul] using monotoneOn_airyNegativeWeightedEnergy ht (ht.trans hu) hu
    have hHi : c ≤ exp s*Q t := by
      have hh := hWeight.mul hQ
      rw [one_mul] at hh
      apply le_of_tendsto hh
      filter_upwards [eventually_ge_atTop t] with u hu
      exact antitoneOn_airyNegativeWeightedEnergy ht (ht.trans hu) hu
    have hQt : Q t ≤ N := (airyNegativeModifiedEnergy_bounds ht).2
    have hExp : exp s - 1 ≤ s*exp (1/3) := by
      have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (-s)) (exp_nonneg s)
      rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hh
      have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs') hs
      nlinarith only [hh,h]
    have hDiff : |Q t-c| ≤ N*exp (1/3)*s := by
      apply abs_le.mpr
      constructor
      · have hh := mul_le_mul hQt hExp (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hs)) hN
        nlinarith only [hHi,hh]
      · have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-s)) (airyNegativeModifiedEnergy_nonneg ht)
        have hmul := mul_le_mul_of_nonneg_right hQt hs
        have hE₁ : 1 ≤ exp (1/3:ℝ) := Real.one_le_exp_iff.mpr (by norm_num)
        have hmul' := mul_le_mul_of_nonneg_right hE₁ (mul_nonneg hN hs)
        nlinarith only [hLo,hh,hmul,hmul']
    have hScaled : |airyNegativeScaledEnergy t-c| ≤ B*t^(-3/2:ℝ) := by
      rw [show airyNegativeScaledEnergy t-c = (Q t-c)+E t by unfold Q E airyNegativeModifiedEnergy; ring]
      have h := abs_add_le (Q t-c) (E t)
      have h' := hErrE t ht
      rw [Real.norm_eq_abs] at h'
      unfold B s at *
      linarith only [h,hDiff,h']
    calc
      _ = (t*sqrt t)*|airyNegativeScaledEnergy t-c| := by
        rw [airyKernel_negative_eq_scaledEnergy ht',← sqrt_eq_rpow,mul_comm c (sqrt t),
          ← mul_sub,abs_mul,abs_mul,
          abs_of_nonneg ht'.le,abs_of_nonneg (sqrt_nonneg _),mul_assoc]
      _ ≤ (t*sqrt t)*(B*t^(-3/2:ℝ)) :=
        mul_le_mul_of_nonneg_left hScaled (by positivity)
      _ = B := by
        have htS : t*sqrt t*t^(-3/2:ℝ) = 1 := by
          rw [sqrt_eq_rpow,show t*t^(1/2:ℝ) = t^(3/2:ℝ) by
            rw [← show (1:ℝ)+1/2 = 3/2 by norm_num,Real.rpow_add ht',Real.rpow_one]]
          simpa only [neg_div] using rpow_mul_rpow_cancel t (3/2) ht'
        calc
          _ = B*(t*sqrt t*t^(-3/2:ℝ)) := by ring
          _ = _ := by rw [htS,mul_one]

/-- The normalized negative Airy diagonal has a positive limit. -/
theorem exists_tendsto_airyKernel_negative_diagonal_div_sqrt :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun t : ℝ ↦ airyKernel (-t) (-t)/Real.sqrt t) atTop (𝓝 c) := by
  obtain ⟨c,_,hc,_,h,_⟩ := exists_tendsto_airyKernel_negative_diagonal_with_error
  exact ⟨c,hc,h⟩

end HalfSpaceKPZ.Polymer
