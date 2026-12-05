module

public import HalfSpaceKPZ.Polymer.KPZScaledDyadicSecondModulus

/-! # A dyadic modulus for an arbitrary bottom-rank Gibbs redraw -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal BigOperators Topology

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- For any selected rank, two adjacent capped force first moments
control its dyadic Hölder seminorm on the target window. -/
theorem measure_kpzScaledBottomRankDyadic_modulus_le
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))) (m k : ℕ) (a : ℝ) {L : ℝ≥0} (hL : 0 < L)
    (c : ℝ≥0) {M D A : ℝ} (hD : 0 < D) (hA : 0 ≤ A) (hTol : kpzDyadicMidpointTolerance L D ≤ A/4)
    (v : (Fin (m+1) → ℝ) → ℝ) (w : (Fin (m+1+1) → ℝ) → ℝ)
    (hv : Continuous v) (hw : Continuous w) (Q₀ Q₁ : ℝ≥0∞)
    (hGibbs : ∀ b (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockPrefixExterior (m+1) k b T
      let I := oySpatialTopBlockWindow (m+1) b T
      μ.toMeasure.map (fun p ↦ (E p,I p)) =
        (μ.toMeasure.map E).compProd (kpzScaledSoftPrefixKernel (m+1) k b hT c))
    (hForce₀ : (∫⁻ p in kpzScaledTentForceCap m (a-L) (4*L) M v,
      ENNReal.ofReal (kpzScaledAdjacentTentForce m (a-L) (4*L) c p) ∂μ.toMeasure) ≤ Q₀)
    (hForce₁ : (∫⁻ p in kpzScaledTentForceCap (m+1) (a-L) (4*L) M w,
      ENNReal.ofReal (kpzScaledAdjacentTentForce (m+1) (a-L) (4*L) c p) ∂μ.toMeasure) ≤ Q₁) :
    let C := kpzScaledTentForceCap m (a-L) (4*L) M v ∩ kpzScaledTentForceCap (m+1) (a-L) (4*L) M w
    let H := (A+2*(A*((3:ℝ)/4))/(1-(3:ℝ)/4))*(2:ℝ)^(1/4:ℝ)
    let Q := ENNReal.ofReal (2*√2/(1-exp (-√2)))*(Q₀+Q₁)
    μ.toMeasure {p | ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1,
        H*dist s t^(1/4:ℝ) < dist (p (m+1) (a+(L:ℝ)*s)) (p (m+1) (a+(L:ℝ)*t))} ≤
      μ.toMeasure Cᶜ+μ.toMeasure {p | A < dist (p (m+1) (a+L)) (p (m+1) a)}+
        kpzDyadicMidpointTailMassBudget L Q D := by
  intro C H Q
  let X := ℕ → C(ℝ,ℝ)
  let f (p : X) (s : ℝ) := p (m+1) (a+(L:ℝ)*s)
  let E : Set X := {p | ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1,
      H*dist s t^(1/4:ℝ) < dist (f p s) (f p t)}
  let B : Set X := {p | A < dist (f p 1) (f p 0)}
  let V (n : ℕ) := kpzScaledDyadicMidpointBad m a L D n
  have hExterior (n : ℕ) (j : Fin (2^n)) :
      ∃ S : Set (KPZScaledBottomRankExterior m k (kpzDyadicCellStart a L n j.val) (L/(2:ℝ≥0)^n)),
        MeasurableSet S ∧ C = kpzScaledBottomRankExteriorReadout m k
          (kpzDyadicCellStart a L n j.val) (L/(2:ℝ≥0)^n) ⁻¹' S := by
    obtain ⟨S₀,mS₀,h₀⟩ := exists_kpzScaledTentForceCap_macro_eq_dyadicExterior_preimage m m k (Nat.le_succ _)
      a L n j.val j.isLt M v hv
    obtain ⟨S₁,mS₁,h₁⟩ := exists_kpzScaledTentForceCap_macro_eq_dyadicExterior_preimage (m+1) m k le_rfl
      a L n j.val j.isLt M w hw
    refine ⟨S₀ ∩ S₁,mS₀.inter mS₁,?_⟩
    unfold C
    rw [h₀,h₁,preimage_inter]
  have mC : MeasurableSet C :=
    (measurableSet_kpzScaledTentForceCap m _ _ _ v hv).inter (measurableSet_kpzScaledTentForceCap (m+1) _ _ _ w hw)
  have hForce (n : ℕ) : (∑ j : Fin (2^n), ∫⁻ p in C,
      ENNReal.ofReal (|kpzScaledBottomRankMidpointTentForce m k (kpzDyadicCellStart a L n j.val)
        (L/(2:ℝ≥0)^n) c p|) ∂μ.toMeasure) ≤ Q := by
    refine (sum_lintegral_kpzScaledDyadicMidpointForce_le_macro μ.toMeasure m k a hL n c C).trans ?_
    exact mul_le_mul' le_rfl (add_le_add
      ((lintegral_mono_set inter_subset_left).trans hForce₀)
      ((lintegral_mono_set inter_subset_right).trans hForce₁))
  have hV (n : ℕ) : μ.toMeasure (C ∩ V n) ≤
      ENNReal.ofReal ((2*(Nat.factorial 8:ℝ)/(2*D^2/(L:ℝ))^8)*((2:ℝ)*(8/9)^8)^n)+
        ENNReal.ofReal (((L:ℝ)/(4*D))*((2:ℝ)/3)^n)*Q :=
    measure_kpzScaledDyadicMidpointBad_inter_le μ m k a hL hD n c C Q
      (fun j ↦ hGibbs _ _ (by positivity)) (hExterior n) (hForce n)
  have hSum : ∑' n, μ.toMeasure (C ∩ V n) ≤ kpzDyadicMidpointTailMassBudget L Q D :=
    tsum_le_kpzDyadicMidpointTailMassBudget hL hD Q _ hV
  have hR : (3/4:ℝ) ≤ (1/2:ℝ)^(1/4:ℝ) := by
    have hPow : (((1/2:ℝ)^(1/4:ℝ))^(4:ℕ)) = 1/2 := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : 0 ≤ (1/2:ℝ))]
      norm_num
    apply le_of_pow_le_pow_left₀ (n := 4) (by positivity) (by positivity)
    exact (show ((3/4:ℝ)^4) ≤ 1/2 by norm_num).trans_eq hPow.symm
  have hB : kpzDyadicMidpointTolerance L D ≤ A*((3:ℝ)/4-1/2) := by
    linarith only [hTol]
  have hBound := measure_dyadic_modulus_bad_le (μ.toMeasure.restrict C) f
    (fun p ↦ (p (m+1)).continuous.comp (by fun_prop)) hA
    (show 0 < (1/4:ℝ) by norm_num) (show 0 < (3/4:ℝ) by norm_num)
    (show (3/4:ℝ) < 1 by norm_num) hR hB
  have hEvent (n : ℕ) : {p | ∃ k : ℤ, 0 ≤ k ∧ k < ((2^n:ℕ):ℤ) ∧
      kpzDyadicMidpointTolerance L D*((3:ℝ)/4)^n < |dyadicMidpointChordDefect (f p) n k|} ⊆ V n := by
    rintro p ⟨k,hk₀,hk₁,hp⟩
    have hEq : ((k.toNat:ℕ):ℤ) = k := Int.toNat_of_nonneg hk₀
    have hJ : k.toNat < 2^n := by exact_mod_cast (show ((k.toNat:ℕ):ℤ) < ((2^n:ℕ):ℤ) from hEq ▸ hk₁)
    let j : Fin (2^n) := ⟨k.toNat,hJ⟩
    refine ⟨j,?_⟩
    rw [← hEq] at hp
    rwa [abs_dyadicMidpointChordDefect_affine_eq p (m+1) a L n k.toNat] at hp
  have hRestrict : (μ.toMeasure.restrict C) E ≤ μ.toMeasure B+kpzDyadicMidpointTailMassBudget L Q D := by
    refine hBound.trans (add_le_add ?_ ?_)
    · exact Measure.restrict_le_self B
    · refine (tsum_le_tsum (fun n ↦ ?_)).trans hSum
      rw [Measure.restrict_apply' mC,inter_comm]
      exact measure_mono (inter_subset_inter_right _ (hEvent n))
  have hSub : E ⊆ Cᶜ ∪ (E ∩ C) := by
    intro p hp
    by_cases h : p ∈ C
    · exact Or.inr ⟨hp,h⟩
    · exact Or.inl h
  change μ.toMeasure E ≤ μ.toMeasure Cᶜ+μ.toMeasure {p | A < dist (p (m+1) (a+L)) (p (m+1) a)}+
    kpzDyadicMidpointTailMassBudget L Q D
  refine ((measure_mono hSub).trans (measure_union_le ..)).trans ?_
  rw [← Measure.restrict_apply' mC,add_assoc]
  simpa only [B,f,mul_zero,mul_one,add_zero] using add_le_add le_rfl hRestrict

end HalfSpaceKPZ.Polymer
