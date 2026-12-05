module

public import HalfSpaceKPZ.Polymer.KPZScaledTentForceMoment
public import HalfSpaceKPZ.Polymer.KPZScaledBottomRankResampling

/-! # Macroscopic force estimates for dyadic cells -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

/-- Left end of the dyadic cell of length `L / 2^n` with index `k`. -/
@[expose] def kpzDyadicCellStart (a : ℝ) (L : ℝ≥0) (n k : ℕ) : ℝ :=
  a+(k:ℝ)*((L:ℝ)/2^n)

private theorem midpointTent_le_one (T s : ℝ≥0) :
    brownianBridgeMidpointTent T s ≤ 1 := by
  change 2*min (((min s T:ℝ≥0):ℝ)/(T:ℝ)) (1-((min s T:ℝ≥0):ℝ)/(T:ℝ)) ≤ 1
  set x := ((min s T:ℝ≥0):ℝ)/(T:ℝ)
  linarith only [min_le_left x (1-x),min_le_right x (1-x)]

/-- Tent forces in all dyadic cells are bounded by twice the macroscopic
tent force. The macroscopic window has midpoint at the target's right endpoint. -/
theorem sum_kpzScaledAdjacentTentForce_dyadic_le (m : ℕ) (a : ℝ) {L : ℝ≥0} (hL : 0 < L)
    (n : ℕ) (c : ℝ≥0) (p : ℕ → C(ℝ,ℝ)) :
    ∑ k ∈ Finset.range (2^n), kpzScaledAdjacentTentForce m (kpzDyadicCellStart a L n k)
      (L/(2:ℝ≥0)^n) c p ≤ 2*kpzScaledAdjacentTentForce m (a-L) (4*L) c p := by
  let H := scaledPrefactorExponentialBridgeHamiltonian 2 c
  let E (x : ℝ) := H (p (m+1) x-p m x)
  let d : ℝ≥0 := L/(2:ℝ≥0)^n
  let x := kpzDyadicCellStart a L n
  let b := a-(L:ℝ)
  let T : ℝ≥0 := 4*L
  let Q := (1-exp (-√2))*(c:ℝ)
  let G (t : ℝ) := brownianBridgeMidpointTent T (t-b).toNNReal*E t
  have hL' : (0:ℝ) < L := hL
  have hT : 0 < T := by unfold T; positivity
  have hQ : 0 ≤ Q := mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (sqrt_nonneg _))))
    (NNReal.coe_nonneg _)
  have cE : Continuous E := by unfold E; fun_prop
  have hE (t : ℝ) : 0 ≤ E t := scaledPrefactorExponentialBridgeHamiltonian_nonneg (by norm_num) _ _
  have cG : Continuous G := ((brownianBridgeMidpointTent T).continuous.comp (by fun_prop)).mul cE
  have hG (t : ℝ) : 0 ≤ G t := mul_nonneg (brownianBridgeMidpointTent_nonneg hT _) (hE _)
  have hX₀ : x 0 = a := by simp [x,kpzDyadicCellStart]
  have hX₁ : x (2^n) = a+L := by
    unfold x kpzDyadicCellStart
    push_cast
    field_simp
  have hX (k : ℕ) : x (k+1) = x k+d := by
    unfold x d kpzDyadicCellStart
    push_cast
    ring
  have hShift {F : ℝ → ℝ} (u : ℝ) (D : ℝ≥0) :
      (∫ s in Icc (0:ℝ) (D:ℝ), F (u+s)) = ∫ s in Icc u (u+(D:ℝ)), F s := by
    rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc]
    calc
      _ = ∫ s in (0:ℝ)..(D:ℝ), F (u+s) := (intervalIntegral.integral_of_le D.property).symm
      _ = ∫ s in u..(u+(D:ℝ)), F s := by rw [intervalIntegral.integral_comp_add_left,add_zero]
      _ = _ := intervalIntegral.integral_of_le (le_add_of_nonneg_right D.property)
  have hCell (k : ℕ) : kpzScaledAdjacentTentForce m (x k) d c p ≤
      Q*(∫ t in Icc (x k) (x (k+1)), E t) := by
    rw [hX,← hShift]
    unfold kpzScaledAdjacentTentForce
    rw [← mul_assoc]
    change Q*(∫ s in Icc (0:ℝ) (d:ℝ), brownianBridgeMidpointTent d s.toNNReal*E (x k+s)) ≤ _
    apply mul_le_mul_of_nonneg_left _ hQ
    have cR : Continuous (fun t : ℝ ↦ E (x k+t)) := cE.comp (continuous_const.add continuous_id)
    have cL : Continuous (fun t : ℝ ↦ brownianBridgeMidpointTent d t.toNNReal*E (x k+t)) :=
      ((brownianBridgeMidpointTent d).continuous.comp continuous_real_toNNReal).mul cR
    exact setIntegral_mono_on cL.integrableOn_Icc cR.integrableOn_Icc measurableSet_Icc
      (fun s _ ↦ mul_le_of_le_one_left (hE (x k+s)) (midpointTent_le_one _ _))
  have hPartition : ∑ k ∈ Finset.range (2^n), ∫ t in Icc (x k) (x (k+1)), E t =
      ∫ t in Icc a (a+(L:ℝ)), E t := by
    have hI := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := x) (n := 2^n)
      (fun k _ ↦ cE.intervalIntegrable (x k) (x (k+1)))
    rw [hX₀,hX₁,intervalIntegral.integral_of_le (by linarith only [hL'.le]),← integral_Icc_eq_integral_Ioc] at hI
    refine (Finset.sum_congr rfl (fun k _ ↦ ?_)).trans hI
    rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (by rw [hX]; exact le_add_of_nonneg_right d.property)]
  have hSub : Icc a (a+(L:ℝ)) ⊆ Icc b (b+(T:ℝ)) := by
    intro t ht
    have hL₀ := hL'.le
    exact ⟨by dsimp [b]; linarith only [ht.1,hL₀],by dsimp [b,T]; linarith only [ht.2,hL₀]⟩
  have hDom : (∫ t in Icc a (a+(L:ℝ)), E t) ≤ 2*∫ t in Icc b (b+(T:ℝ)), G t := by
    rw [← integral_const_mul]
    refine (setIntegral_mono_on cE.integrableOn_Icc ((cG.const_mul (2:ℝ))).integrableOn_Icc
      measurableSet_Icc (fun t ht ↦ ?_)).trans
      (setIntegral_mono_set ((cG.const_mul (2:ℝ))).integrableOn_Icc
        (ae_of_all _ fun t ↦ mul_nonneg two_pos.le (hG t)) (Eventually.of_forall hSub))
    have ht₀ : 0 ≤ t-b := by dsimp [b]; linarith only [ht.1,hL'.le]
    have e : (((t-b).toNNReal:ℝ≥0):ℝ) = t-b := Real.coe_toNNReal _ ht₀
    have hw := brownianBridgeMidpointTent_ge_half hT (t := (t-b).toNNReal)
      (by rw [e]; dsimp [T,b]; linarith only [ht.1])
      (by rw [e]; dsimp [T,b]; linarith only [ht.2,hL'.le])
    change E t ≤ 2*(brownianBridgeMidpointTent T (t-b).toNNReal*E t)
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (hE t) (by linarith only [hw])
  have hMacro : (∫ t in Icc b (b+(T:ℝ)), G t) =
      ∫ s in Icc (0:ℝ) (T:ℝ), brownianBridgeMidpointTent T s.toNNReal*E (b+s) := by
    rw [← hShift]
    apply setIntegral_congr_fun measurableSet_Icc
    intro s _
    change brownianBridgeMidpointTent T (b+s-b).toNNReal*E (b+s) = _
    rw [add_sub_cancel_left]
  calc
    _ ≤ ∑ k ∈ Finset.range (2^n), Q*(∫ t in Icc (x k) (x (k+1)), E t) :=
      Finset.sum_le_sum fun k _ ↦ hCell k
    _ = Q*(∫ t in Icc a (a+(L:ℝ)), E t) := by rw [← Finset.mul_sum,hPartition]
    _ ≤ Q*(2*∫ t in Icc b (b+(T:ℝ)), G t) := mul_le_mul_of_nonneg_left hDom hQ
    _ = _ := by rw [hMacro]; unfold kpzScaledAdjacentTentForce Q; ring

/-- The cap readout can be measured on the exterior of any cell whenever
its three sample times belong to that exterior. -/
theorem exists_kpzScaledTentForceCap_eq_bottomRankExterior_preimage
    (r m k : ℕ) (hr : r ≤ m+1) (a b : ℝ) (T D : ℝ≥0) (M : ℝ)
    (v : (Fin (r+1) → ℝ) → ℝ) (hv : Continuous v)
    (h₀ : a ∈ (Iic b ∪ Ici (b+(D:ℝ)) : Set ℝ))
    (h₁ : a+((T/2:ℝ≥0):ℝ) ∈ (Iic b ∪ Ici (b+(D:ℝ)) : Set ℝ))
    (h₂ : a+(T:ℝ) ∈ (Iic b ∪ Ici (b+(D:ℝ)) : Set ℝ)) :
    ∃ S : Set (KPZScaledBottomRankExterior m k b D), MeasurableSet S ∧
      kpzScaledTentForceCap r a T M v = kpzScaledBottomRankExteriorReadout m k b D ⁻¹' S := by
  let j : Fin (r+1) → Fin (m+1+1) := fun i ↦ Fin.castLE (Nat.succ_le_succ hr) i
  let F (x : OYSpatialOutsideTime b D) (z : KPZScaledBottomRankExterior m k b D) :=
    v (fun i ↦ z.1.2 (j i) x)
  let x₀ : OYSpatialOutsideTime b D := ⟨a,h₀⟩
  let x₁ : OYSpatialOutsideTime b D := ⟨a+((T/2:ℝ≥0):ℝ),h₁⟩
  let x₂ : OYSpatialOutsideTime b D := ⟨a+(T:ℝ),h₂⟩
  have mF (x : OYSpatialOutsideTime b D) : Measurable (F x) :=
    hv.measurable.comp (Measurable.of_eval fun i ↦
      (ContinuousMap.measurable_eval x).comp ((measurable_pi_apply (j i)).comp measurable_fst.snd))
  refine ⟨{z | |F x₀ z| ≤ M ∧ |F x₁ z| ≤ M ∧ |F x₂ z| ≤ M},?_,?_⟩
  · exact (measurableSet_le (continuous_abs.measurable.comp (mF x₀)) measurable_const).inter
      ((measurableSet_le (continuous_abs.measurable.comp (mF x₁)) measurable_const).inter
        (measurableSet_le (continuous_abs.measurable.comp (mF x₂)) measurable_const))
  · rfl

/-- Both pins of each dyadic cell lie in the target closed interval. -/
theorem kpzDyadicCell_endpoints_mem (a : ℝ) (L : ℝ≥0) (n k : ℕ) (hk : k < 2^n) :
    a ≤ kpzDyadicCellStart a L n k ∧
      kpzDyadicCellStart a L n k+((L/(2:ℝ≥0)^n:ℝ≥0):ℝ) ≤ a+(L:ℝ) := by
  have hP : 0 < (2:ℝ)^n := pow_pos (by norm_num) _
  have hK : (k:ℝ)+1 ≤ (2:ℝ)^n := by exact_mod_cast Nat.succ_le_of_lt hk
  unfold kpzDyadicCellStart
  push_cast
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  calc
    _ = a+((k:ℝ)+1)*((L:ℝ)/2^n) := by ring
    _ ≤ a+(2:ℝ)^n*((L:ℝ)/2^n) := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hK (show 0 ≤ (L:ℝ)/2^n by positivity))
    _ = _ := by field_simp

/-- The macroscopic three-time cap is an exact exterior test of each
dyadic bottom-line Gibbs redraw in the target window. -/
theorem exists_kpzScaledTentForceCap_macro_eq_dyadicExterior_preimage
    (r m j : ℕ) (hr : r ≤ m+1) (a : ℝ) (L : ℝ≥0) (n k : ℕ) (hk : k < 2^n) (M : ℝ)
    (v : (Fin (r+1) → ℝ) → ℝ) (hv : Continuous v) :
    ∃ S : Set (KPZScaledBottomRankExterior m j (kpzDyadicCellStart a L n k) (L/(2:ℝ≥0)^n)),
      MeasurableSet S ∧ kpzScaledTentForceCap r (a-L) (4*L) M v =
        kpzScaledBottomRankExteriorReadout m j (kpzDyadicCellStart a L n k) (L/(2:ℝ≥0)^n) ⁻¹' S := by
  obtain ⟨h₀,h₁⟩ := kpzDyadicCell_endpoints_mem a L n k hk
  apply exists_kpzScaledTentForceCap_eq_bottomRankExterior_preimage r m j hr _ _ _ _ M v hv
  · exact Or.inl ((sub_le_self _ L.property).trans h₀)
  · apply Or.inr
    change kpzDyadicCellStart a L n k+((L/(2:ℝ≥0)^n:ℝ≥0):ℝ) ≤ a-(L:ℝ)+(((4*L)/2:ℝ≥0):ℝ)
    push_cast at h₁ ⊢
    linarith only [h₁]
  · apply Or.inr
    change kpzDyadicCellStart a L n k+((L/(2:ℝ≥0)^n:ℝ≥0):ℝ) ≤ a-(L:ℝ)+((4*L:ℝ≥0):ℝ)
    refine h₁.trans ?_
    push_cast
    have hL₀ : (0:ℝ) ≤ L := L.property
    linarith

end HalfSpaceKPZ.Polymer
