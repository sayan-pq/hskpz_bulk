module

public import HalfSpaceKPZ.Polymer.OrderedOccupationMoments
import HalfSpaceKPZ.Polymer.OConnellYorGeometricStripMoment

/-! # Ordered upper-strip moments keep the factorial normalization -/

noncomputable section

public section

open Finset MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

private theorem sub_pow_succ_le_mul_sub_pow {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (n : ℕ) :
    x^(n+1)-y^(n+1) ≤ ((n:ℝ)+1)*(x-y)*x^n := by
  have hx : 0 ≤ x := hy.trans hyx
  have hD : 0 ≤ x-y := sub_nonneg.mpr hyx
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = x*(x^(n+1)-y^(n+1))+(x-y)*y^(n+1) := by rw [pow_succ x (n+1),pow_succ y (n+1)]; ring
      _ ≤ x*(((n:ℝ)+1)*(x-y)*x^n)+(x-y)*x^(n+1) :=
        add_le_add (mul_le_mul_of_nonneg_left ih hx)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyx _) hD)
      _ = _ := by rw [Nat.cast_succ,pow_succ x n]; ring

/-- The exact factorial-normalized ordered occupation integral on a final
strip is the difference of the full and truncated unordered moments. -/
theorem integral_oyJumpSimplex_upperStrip_prod {t b : ℝ} (_hb : 0 ≤ b) (hbt : b ≤ t) (n : ℕ)
    {f : ℝ → ℝ} (mf : Measurable f) {C : ℝ} (hf : ∀ u, 0 ≤ f u ∧ f u ≤ C) :
    (∫ q in oyJumpSimplex (n+1) 0 t ∩ {q | b < q (Fin.last n)}, ∏ i, f (q i)) =
      ((∫ u in Ioo 0 t, f u)^(n+1) - (∫ u in Ioo 0 b, f u)^(n+1))/((n+1).factorial:ℝ) := by
  let U := oyJumpSimplex (n+1) 0 t
  let G := oyJumpSimplex (n+1) 0 b
  let B := U ∩ {q | b < q (Fin.last n)}
  let H (q : Fin (n+1) → ℝ) := ∏ i, f (q i)
  have hG : G ⊆ U := fun q hq ↦ ⟨hq.1,fun i ↦ ⟨(hq.2 i).1,(hq.2 i).2.trans_le hbt⟩⟩
  have hB : B ⊆ U := inter_subset_left
  have hBm : MeasurableSet B := (isOpen_oyJumpSimplex _ _ _).measurableSet.inter
    (measurableSet_lt measurable_const (measurable_pi_apply _))
  have hDisjoint : Disjoint G B := Set.disjoint_left.mpr fun q hq hqB ↦ ((hq.2 _).2).not_gt hqB.2
  have hAvoid : ∀ᵐ q : Fin (n+1) → ℝ ∂volume, q (Fin.last n) ≠ b := by
    rw [ae_iff,volume_pi]
    simpa only [Set.preimage,Function.eval,Set.mem_singleton_iff,not_not] using
      Measure.pi_eval_preimage_null (fun _ : Fin (n+1) ↦ (volume : Measure ℝ)) (i := Fin.last n)
        (s := ({b} : Set ℝ)) (measure_singleton _)
  have hCover : U =ᵐ[volume] G ∪ B := by
    filter_upwards [hAvoid] with q hq
    refine ⟨fun hqU ↦ ?_,fun hqGB ↦ hqGB.elim (fun h ↦ hG h) (fun h ↦ hB h)⟩
    rcases lt_or_gt_of_ne hq with hq' | hq'
    · exact Or.inl ⟨hqU.1,fun i ↦ ⟨(hqU.2 i).1,
        (hqU.1.monotone (Fin.le_last i)).trans_lt hq'⟩⟩
    · exact Or.inr ⟨hqU,hq'⟩
  have hInt : IntegrableOn H U := by
    let := isFiniteMeasure_oyJumpSimplex_restrict (n+1) 0 t
    have mH : Measurable H := Finset.univ.measurable_fun_prod fun i _ ↦ mf.comp (measurable_pi_apply i)
    apply Integrable.of_bound mH.aestronglyMeasurable ((max C 0)^(n+1))
    exact ae_of_all _ fun q ↦ by
      rw [Real.norm_of_nonneg (prod_nonneg fun i _ ↦ (hf _).1),← Fin.prod_const]
      exact prod_le_prod₀ (fun i _ ↦ (hf _).1) (fun i _ ↦ (hf _).2.trans (le_max_left _ _))
  have hSum : (∫ q in U,H q) = (∫ q in G,H q)+(∫ q in B,H q) :=
    (setIntegral_congr_set hCover).trans (setIntegral_union hDisjoint hBm (hInt.mono_set hG) (hInt.mono_set hB))
  have hI (v : ℝ) : IntegrableOn f (Ioo 0 v) := by
    let hFin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo 0 v)) := by
      constructor
      rw [Measure.restrict_apply_univ,Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top
    exact Integrable.of_bound mf.aestronglyMeasurable C (ae_of_all _ fun u ↦ by
      rw [Real.norm_of_nonneg (hf u).1]; exact (hf u).2)
  have hMain := integral_oyJumpSimplex_prod (n+1) 0 t f mf (hI t)
  have hTrunc := integral_oyJumpSimplex_prod (n+1) 0 b f mf (hI b)
  change (∫ q in U,H q) = _ at hMain
  change (∫ q in G,H q) = _ at hTrunc
  rw [hMain,hTrunc] at hSum
  change (∫ q in B,H q) = _
  rw [sub_div]
  linarith

/-- One bad-time factor survives the ordered upper-strip restriction. -/
theorem integral_oyJumpSimplex_upperStrip_prod_le {t b : ℝ} (hb : 0 ≤ b) (hbt : b ≤ t) (n : ℕ)
    {f : ℝ → ℝ} (mf : Measurable f) {C : ℝ} (hf : ∀ u, 0 ≤ f u ∧ f u ≤ C) :
    (∫ q in oyJumpSimplex (n+1) 0 t ∩ {q | b < q (Fin.last n)}, ∏ i, f (q i)) ≤
      (∫ u in Ioo b t, f u)*(∫ u in Ioo 0 t, f u)^n/(n.factorial:ℝ) := by
  let X := ∫ u in Ioo (0:ℝ) t, f u
  let Y := ∫ u in Ioo (0:ℝ) b, f u
  let D := ∫ u in Ioo b t, f u
  have hI (a b : ℝ) : IntegrableOn f (Ioo a b) := by
    let hFin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo a b)) := by
      constructor
      rw [Measure.restrict_apply_univ,Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top
    exact Integrable.of_bound mf.aestronglyMeasurable C (ae_of_all _ fun u ↦ by
      rw [Real.norm_of_nonneg (hf u).1]; exact (hf u).2)
  have hY : 0 ≤ Y := integral_nonneg fun u ↦ (hf u).1
  have hYX : Y ≤ X := setIntegral_mono_set (hI _ _) (ae_of_all _ fun u ↦ (hf u).1)
    (ae_of_all _ fun u hu ↦ ⟨hu.1,hu.2.trans_le hbt⟩)
  have hSplit : X = Y+D := by
    have hJ (s t : ℝ) (hst : s ≤ t) : IntervalIntegrable f volume s t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mpr (hI s t)
    have hEq := intervalIntegral.integral_add_adjacent_intervals (hJ 0 b hb) (hJ b t hbt)
    rw [intervalIntegral.integral_of_le hb,intervalIntegral.integral_of_le hbt,
      intervalIntegral.integral_of_le (hb.trans hbt)] at hEq
    simp only [integral_Ioc_eq_integral_Ioo] at hEq
    exact hEq.symm
  rw [integral_oyJumpSimplex_upperStrip_prod hb hbt n mf hf]
  change (X^(n+1)-Y^(n+1))/((n+1).factorial:ℝ) ≤ D*X^n/(n.factorial:ℝ)
  refine (div_le_div_of_nonneg_right (sub_pow_succ_le_mul_sub_pow hY hYX n) (Nat.cast_nonneg _)).trans_eq ?_
  rw [show X-Y = D by linarith [hSplit],Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),show (n:ℝ)+1 ≠ 0 by positivity]

/-- An exponential bound for the whole overlap and a one-cut estimate on
the terminal strip give geometric bounds at all higher orders simultaneously. -/
theorem integral_oyJumpSimplex_upperStrip_prod_le_geometric {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {t b a : ℝ} (hb : 0 ≤ b) (hbt : b ≤ t) (ha : 0 < a) (n : ℕ)
    {F : Ω × ℝ → ℝ} (mF : Measurable F) {C : ℝ} (hF : ∀ z, 0 ≤ F z ∧ F z ≤ C)
    (hExp : Integrable (fun ω ↦ exp ((2*a+1)*(∫ u in Ioo 0 t, F (ω,u)))) μ) :
    (∫ q in oyJumpSimplex (n+1) 0 t ∩ {q | b < q (Fin.last n)},
      (∫ ω, ∏ j : Fin (n+1), F (ω,q j) ∂μ)) ≤
      a⁻¹^n * √(∫ u in Ioo b t, (∫ ω, F (ω,u) ∂μ)) *
        √(∫ ω, exp ((2*a+1)*(∫ u in Ioo 0 t, F (ω,u))) ∂μ) := by
  let X (ω : Ω) := ∫ u in Ioo (0:ℝ) t, F (ω,u)
  let Y (ω : Ω) := ∫ u in Ioo b t, F (ω,u)
  let Q := oyJumpSimplex (n+1) 0 t ∩ {q | b < q (Fin.last n)}
  let H (z : Ω × (Fin (n+1) → ℝ)) := ∏ j : Fin (n+1), F (z.1,z.2 j)
  let Z (ω : Ω) := ∫ q in Q, H (ω,q)
  have hFinite (s t : ℝ) : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo s t)) := by
    constructor
    rw [Measure.restrict_apply_univ,Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  let := hFinite 0 t
  let := hFinite b t
  have mX : Measurable X := mF.stronglyMeasurable.integral_prod_right'.measurable
  have mY : Measurable Y := mF.stronglyMeasurable.integral_prod_right'.measurable
  have hProd : Integrable F (μ.prod (volume.restrict (Ioo b t))) :=
    Integrable.of_bound mF.aestronglyMeasurable C (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (hF z).1]; exact (hF z).2)
  have hYi : Integrable Y μ := hProd.integral_prod_left
  have hZ : Integrable H (μ.prod (volume.restrict Q)) := by
    have h := integrable_occupation_product μ (n+1) 0 t F mF (fun ω u ↦ hF (ω,u))
    exact h.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono inter_subset_left le_rfl))
  have hZi : Integrable Z μ := hZ.integral_prod_left
  have hPoint (ω : Ω) : 0 ≤ Y ω ∧ Y ω ≤ X ω ∧ Z ω ≤ Y ω*X ω^n/(n.factorial:ℝ) := by
    let f (u : ℝ) := F (ω,u)
    have mf : Measurable f := mF.comp (measurable_const.prodMk measurable_id)
    have hfI : IntegrableOn f (Ioo 0 t) := Integrable.of_bound mf.aestronglyMeasurable C
      (ae_of_all _ fun u ↦ by rw [Real.norm_of_nonneg (hF (ω,u)).1]; exact (hF (ω,u)).2)
    exact ⟨integral_nonneg fun u ↦ (hF (ω,u)).1,
      setIntegral_mono_set hfI (ae_of_all _ fun u ↦ (hF (ω,u)).1)
        (ae_of_all _ fun u hu ↦ ⟨hb.trans_lt hu.1,hu.2⟩),
      integral_oyJumpSimplex_upperStrip_prod_le hb hbt n mf (fun u ↦ hF (ω,u))⟩
  have h := integral_oyGeometricStripMoment_le μ ha n mX mY hYi hZi hExp (ae_of_all _ hPoint)
  have hMass : (∫ ω,Y ω ∂μ) = ∫ u in Ioo b t, (∫ ω,F (ω,u) ∂μ) :=
    (integral_prod F hProd).symm.trans (integral_prod_symm F hProd)
  have hOrder : (∫ ω,Z ω ∂μ) = ∫ q in Q, (∫ ω,H (ω,q) ∂μ) :=
    (integral_prod H hZ).symm.trans (integral_prod_symm H hZ)
  rw [hMass,hOrder] at h
  exact h

end HalfSpaceKPZ.Polymer
