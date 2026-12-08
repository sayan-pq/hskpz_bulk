import AHPortCompat
import AggarwalHuang.AiryCoarseShortTimeEnvelope
import AggarwalHuang.AiryCoarseLowerMargin

/-!
# The actual lower Airy reference for the coarse bridge comparison

The paper's constant `A₀=2A²+B+3` determines the Airy curvature.  The
negative shift `-M-log(n)^2` orders the endpoints and leaves a positive
margin below the good bottom curve of the target bridge.
-/

namespace AggarwalHuang

open Set MeasureTheory SixVertexJams SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1000000

def coarseLowerAiryConstant (A B : ℝ) : ℝ := 2*A^2+B+3

theorem coarseLowerAiryConstant_pos {A B : ℝ} (hB : 0 ≤ B) :
    0 < coarseLowerAiryConstant A B := by
  unfold coarseLowerAiryConstant
  nlinarith only [sq_nonneg A,hB]

theorem coarseAiryReferenceHeight_arch_formula {B : ℝ} (hB : 0 < B)
    (T : ℝ) (j : ℕ) (t : ℝ) :
    coarseAiryReferenceHeight B T j t =
      (9*Real.pi^2*B^3/16)*t*(T-t)-((j:ℝ)+1)^(2/3:ℝ)/B := by
  have h := airyCoarseScale_archCoefficient hB
  rw [show 4*Real.sqrt 2*(airyCoarseScale B)^3=
    4*(Real.sqrt 2*(airyCoarseScale B)^3) by ring,mul_inv] at h
  norm_num at h
  have hCoeff : (Real.sqrt 2*(airyCoarseScale B)^3)⁻¹=9*Real.pi^2*B^3/16 := by
    rw [mul_inv]
    linarith only [h]
  unfold coarseAiryReferenceHeight
  simp_rw [div_eq_mul_inv]
  rw [hCoeff]
  ring

theorem coarseFiniteAiryEnvelope_negative_shift_bounds {B T M : ℝ}
    {n : ℕ} {L : Ensemble} (hL : L ∈ coarseFiniteAiryEnvelope B T n)
    (j : ℕ) (hj : j < 2*n) (t : ℝ) (ht : t ∈ Icc 0 T) :
    coarseAiryReferenceHeight B T j t-M-2*(Real.log n)^2 ≤
        affineShift 0 (-M-(Real.log n)^2) L j t ∧
      affineShift 0 (-M-(Real.log n)^2) L j t ≤ coarseAiryReferenceHeight B T j t-M := by
  have hErr := abs_le.mp (hL j hj t ht)
  have hScale : (Real.log n)^2*airyRankScale j ≤ (Real.log n)^2 :=
    mul_le_of_le_one_right (sq_nonneg _) (airyRankScale_le_one j)
  simp only [affineShift_apply,zero_mul,zero_add]
  constructor <;> linarith only [hErr.1,hErr.2,hScale]

theorem coarseLowerAiryReferenceHeight_le_floor {A B T : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) {n j : ℕ} (hj : j+1=n)
    (hT : 0 ≤ T) (hTn : T ≤ A*(n:ℝ)^(1/3:ℝ)) (t : ℝ) (ht : t ∈ Icc 0 T) :
    coarseAiryReferenceHeight (coarseLowerAiryConstant A B)⁻¹ T j t ≤
      -(B+4*Real.sqrt A+1/3)*(n:ℝ)^(2/3:ℝ) := by
  let H := coarseLowerAiryConstant A B
  have hH : 0 < H := coarseLowerAiryConstant_pos hB
  have hRef : 0 < H⁻¹ := inv_pos.mpr hH
  have hRank : ((j:ℝ)+1)^(2/3:ℝ)=(n:ℝ)^(2/3:ℝ) := by
    congr 1
    exact_mod_cast hj
  have hArch := scaled_airy_arch_bounds (airyCoarseScale_pos hRef) ht
  rw [airyCoarseScale_archShift hRef] at hArch
  have hUpper : coarseAiryReferenceHeight H⁻¹ T j t ≤
      (9*Real.pi^2/(64*H^3))*T^2-H*(n:ℝ)^(2/3:ℝ) := by
    change -t^2/(Real.sqrt 2*(airyCoarseScale H⁻¹)^3)+T*t/(Real.sqrt 2*(airyCoarseScale H⁻¹)^3)-
      ((j:ℝ)+1)^(2/3:ℝ)/H⁻¹ ≤ _
    rw [hRank,div_inv_eq_mul]
    have hEq : 9*Real.pi^2*(H⁻¹)^3*T^2/64=(9*Real.pi^2/(64*H^3))*T^2 := by
      field_simp
    rw [hEq] at hArch
    nlinarith only [hArch.2]
  have hThird : ((n:ℝ)^(1/3:ℝ))^2=(n:ℝ)^(2/3:ℝ) := by
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  have hT2 : T^2 ≤ A^2*(n:ℝ)^(2/3:ℝ) := by
    simpa only [mul_pow,hThird] using pow_le_pow_left₀ hT hTn 2
  have hArch2 := mul_le_mul_of_nonneg_left hT2
    (show 0 ≤ 9*Real.pi^2/(64*H^3) by positivity)
  have hMargin := coarse_lower_airy_margin_with_gap hA hB
  have hConst : H=2*A^2+B+3 := rfl
  have hCoeff : (9*Real.pi^2/(64*H^3))*A^2-H ≤ -(B+4*Real.sqrt A+1/3) := by
    change 4*Real.sqrt A+9*Real.pi^2*A^2/(64*H^3)+1/3 ≤ 2*A^2+3 at hMargin
    rw [show 9*Real.pi^2*A^2/(64*H^3)=(9*Real.pi^2/(64*H^3))*A^2 by ring] at hMargin
    nlinarith only [hMargin,hConst]
  have hScale := mul_le_mul_of_nonneg_right hCoeff (Real.rpow_nonneg (Nat.cast_nonneg n) (2/3:ℝ))
  nlinarith only [hUpper,hArch2,hScale]

def coarseLowerAiryLaw (Q : ProbabilityMeasure Ensemble) (A B T M : ℝ) (n : ℕ) : Measure Ensemble :=
  (((Q : Measure Ensemble).map scaledParabolicAiry).map
    (coarseAffineAiry (coarseLowerAiryConstant A B)⁻¹ T)).map
      (affineShift 0 (-M-(Real.log n)^2))

instance coarseLowerAiryLaw_isProbability (Q : ProbabilityMeasure Ensemble)
    (A B T M : ℝ) (n : ℕ) : IsProbabilityMeasure (coarseLowerAiryLaw Q A B T M n) := by
  haveI : IsProbabilityMeasure ((Q : Measure Ensemble).map scaledParabolicAiry) :=
    Measure.isProbabilityMeasure_map measurable_scaledParabolicAiry.aemeasurable
  haveI : IsProbabilityMeasure (((Q : Measure Ensemble).map scaledParabolicAiry).map
      (coarseAffineAiry (coarseLowerAiryConstant A B)⁻¹ T)) :=
    Measure.isProbabilityMeasure_map (measurable_coarseAffineAiry _ T).aemeasurable
  exact Measure.isProbabilityMeasure_map (measurable_affineShift 0 _).aemeasurable

theorem hasBrownianGibbs_coarseLowerAiryLaw {Q : ProbabilityMeasure Ensemble}
    (hG : HasBrownianGibbs 1 ((Q : Measure Ensemble).map scaledParabolicAiry))
    {A B : ℝ} (hB : 0 ≤ B) (T M : ℝ) (n : ℕ) :
    HasBrownianGibbs 1 (coarseLowerAiryLaw Q A B T M n) :=
  (HasBrownianGibbs.coarseAffineAiry hG (inv_pos.mpr (coarseLowerAiryConstant_pos hB)) T).add_affine 0 _

def coarseLowerReferenceExteriorEvent (A B T M : ℝ) (m : ℕ) : Set Ensemble :=
  {L | (∀ i : Fin (m+1),
      L i.val 0 ≤ -M-B*((i.val:ℝ)+1)^(2/3:ℝ) ∧
      L i.val T ≤ -M-B*((i.val:ℝ)+1)^(2/3:ℝ)) ∧
    ∀ t ∈ Icc 0 T, L (m+1) t ≤ -M-(B+4*Real.sqrt A+1/3)*((m+2:ℕ):ℝ)^(2/3:ℝ)}

theorem measurableSet_coarseLowerReferenceExteriorEvent (A B T M : ℝ) (m : ℕ) :
    MeasurableSet[exteriorSigma 0 m 0 T] (coarseLowerReferenceExteriorEvent A B T M m) := by
  letI : MeasurableSpace Ensemble := exteriorSigma 0 m 0 T
  have hEnd : MeasurableSet {L : Ensemble | ∀ i : Fin (m+1),
      L i.val 0 ≤ -M-B*((i.val:ℝ)+1)^(2/3:ℝ) ∧
      L i.val T ≤ -M-B*((i.val:ℝ)+1)^(2/3:ℝ)} := by
    have hEq : {L : Ensemble | ∀ i : Fin (m+1),
        L i.val 0 ≤ -M-B*((i.val:ℝ)+1)^(2/3:ℝ) ∧
        L i.val T ≤ -M-B*((i.val:ℝ)+1)^(2/3:ℝ)} =
      ⋂ i : Fin (m+1), {L : Ensemble |
        L i.val 0 ≤ -M-B*((i.val:ℝ)+1)^(2/3:ℝ) ∧
        L i.val T ≤ -M-B*((i.val:ℝ)+1)^(2/3:ℝ)} := by ext L; simp
    rw [hEq]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_le (measurable_eval_exterior 0 m i.val 0 T 0 (by simp)) measurable_const).inter
        (measurableSet_le (measurable_eval_exterior 0 m i.val 0 T T (by simp)) measurable_const)
  let F (L : Ensemble) (t : ℝ) := L (m+1) t-(-M-(B+4*Real.sqrt A+1/3)*((m+2:ℕ):ℝ)^(2/3:ℝ))
  have hFloor : MeasurableSet {L : Ensemble | ∀ t ∈ Icc 0 T,
      L (m+1) t ≤ -M-(B+4*Real.sqrt A+1/3)*((m+2:ℕ):ℝ)^(2/3:ℝ)} := by
    have hEq : {L : Ensemble | ∀ t ∈ Icc 0 T,
        L (m+1) t ≤ -M-(B+4*Real.sqrt A+1/3)*((m+2:ℕ):ℝ)^(2/3:ℝ)} =
      {L : Ensemble | ∀ t ∈ Icc 0 T, F L t ≤ 0} := by
      ext L
      simp only [mem_setOf_eq,F,sub_nonpos]
    rw [hEq]
    exact measurableSet_forall_continuous_nonpos_on (Icc 0 T) F
      (fun L => (L (m+1)).continuous.sub continuous_const)
      (fun t => (measurable_eval_exterior 0 m (m+1) 0 T t (by simp)).sub_const _)
  exact hEnd.inter hFloor

theorem coarseFiniteAiryEnvelope_negative_shift_mem_exterior {A B T M : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T) (m : ℕ)
    (hTn : T ≤ A*((m+2:ℕ):ℝ)^(1/3:ℝ)) {L : Ensemble}
    (hL : L ∈ coarseFiniteAiryEnvelope (coarseLowerAiryConstant A B)⁻¹ T (m+2)) :
    affineShift 0 (-M-(Real.log ((m+2:ℕ):ℝ))^2) L ∈
      coarseLowerReferenceExteriorEvent A B T M m := by
  have hH : B ≤ coarseLowerAiryConstant A B := by
    unfold coarseLowerAiryConstant
    nlinarith only [sq_nonneg A]
  have hEndpoint (i : Fin (m+1)) (t : ℝ) (ht : t=0 ∨ t=T) :
      affineShift 0 (-M-(Real.log ((m+2:ℕ):ℝ))^2) L i.val t ≤
        -M-B*((i.val:ℝ)+1)^(2/3:ℝ) := by
    have htRange : t∈Icc 0 T := by rcases ht with rfl|rfl <;> exact ⟨by linarith,by linarith⟩
    have h := (coarseFiniteAiryEnvelope_negative_shift_bounds (M:=M) hL i.val (by omega) t htRange).2
    have hProfile : coarseAiryReferenceHeight (coarseLowerAiryConstant A B)⁻¹ T i.val t=
        -coarseLowerAiryConstant A B*((i.val:ℝ)+1)^(2/3:ℝ) := by
      rcases ht with rfl|rfl <;>
        simp only [coarseAiryReferenceHeight_zero,coarseAiryReferenceHeight_endpoint,div_inv_eq_mul] <;> ring
    rw [hProfile] at h
    nlinarith only [h,mul_le_mul_of_nonneg_right hH
      (Real.rpow_nonneg (by positivity : 0≤(i.val:ℝ)+1) (2/3:ℝ))]
  constructor
  · exact fun i => ⟨hEndpoint i 0 (Or.inl rfl),hEndpoint i T (Or.inr rfl)⟩
  · intro t ht
    have h := (coarseFiniteAiryEnvelope_negative_shift_bounds (M:=M) hL (m+1) (by omega) t ht).2
    have hFloor := coarseLowerAiryReferenceHeight_le_floor hA hB (show (m+1)+1=m+2 by omega) hT hTn t ht
    linarith only [h,hFloor]

private theorem coarse_lower_time_le_polynomial {A T : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hAn : A ≤ (n:ℝ)) (hTn : T ≤ A*(n:ℝ)^(1/3:ℝ)) : T ≤ (n:ℝ)^(4/3:ℝ) := by
  have hnP : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hPow : (n:ℝ)^(4/3:ℝ)=(n:ℝ)*(n:ℝ)^(1/3:ℝ) := by
    rw [show (4/3:ℝ)=1+(1/3:ℝ) by norm_num,Real.rpow_add hnP,Real.rpow_one]
  exact (hTn.trans (mul_le_mul_of_nonneg_right hAn (Real.rpow_nonneg hnP.le _))).trans_eq hPow.symm

theorem coarseLowerReferenceExteriorEvent_measure_half {Q : ProbabilityMeasure Ensemble}
    (hQ : Airy.IsStationaryAiryLaw (Q : Measure Ensemble))
    (hG : HasBrownianGibbs 1 ((Q : Measure Ensemble).map scaledParabolicAiry))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ K : ℕ, 3 ≤ K ∧ ∀ (m : ℕ), K ≤ m+2 →
      ∀ (T : ℝ), 0 ≤ T → T ≤ A*((m+2:ℕ):ℝ)^(1/3:ℝ) → ∀ M : ℝ,
        ENNReal.ofReal (1/2:ℝ) ≤ (coarseLowerAiryLaw Q A B T M (m+2))
          (coarseLowerReferenceExteriorEvent A B T M m) := by
  have hRef := inv_pos.mpr (coarseLowerAiryConstant_pos (A:=A) hB)
  obtain ⟨K,hK,hHalf⟩ := coarseFiniteAiryEnvelope_measure_half_nonneg_time hQ hG hRef
    (by norm_num : (0:ℝ)≤4/3)
  let K' := max K ⌈A⌉₊
  refine ⟨K',hK.trans (le_max_left _ _),?_⟩
  intro m hm T hT hTn M
  have hKn : K ≤ m+2 := (le_max_left _ _).trans hm
  have hAn : A ≤ ((m+2:ℕ):ℝ) := (Nat.le_ceil A).trans
    (by exact_mod_cast (le_max_right K ⌈A⌉₊).trans hm)
  have hTpoly := coarse_lower_time_le_polynomial (by omega : 1≤m+2) hAn hTn
  have hDB : MeasurableSet (coarseLowerReferenceExteriorEvent A B T M m) :=
    exteriorSigma_le 0 m 0 T _ (measurableSet_coarseLowerReferenceExteriorEvent A B T M m)
  rw [coarseLowerAiryLaw,Measure.map_apply (measurable_affineShift 0 _) hDB]
  exact (hHalf (m+2) hKn T hT hTpoly).trans (measure_mono
    (fun L hL => coarseFiniteAiryEnvelope_negative_shift_mem_exterior hA hB hT m hTn hL))

def coarseLowerReferenceProfile (A B T M : ℝ) (n j : ℕ) (t : ℝ) : ℝ :=
  (9*Real.pi^2/(16*(coarseLowerAiryConstant A B)^3))*t*(T-t)-M-
    2*(Real.log n)^2-coarseLowerAiryConstant A B*((j:ℝ)+1)^(2/3:ℝ)

theorem coarseLowerReferenceProfile_eq {A B : ℝ} (hB : 0 ≤ B)
    (T M : ℝ) (n j : ℕ) (t : ℝ) :
    coarseLowerReferenceProfile A B T M n j t=
      coarseAiryReferenceHeight (coarseLowerAiryConstant A B)⁻¹ T j t-M-2*(Real.log n)^2 := by
  rw [coarseAiryReferenceHeight_arch_formula (inv_pos.mpr (coarseLowerAiryConstant_pos hB))]
  unfold coarseLowerReferenceProfile
  rw [div_inv_eq_mul]
  field_simp [(coarseLowerAiryConstant_pos hB).ne']
  ring

def coarseLowerReferenceCrossing (A B T M : ℝ) (n j : ℕ) : Set Ensemble :=
  {L | ∃ t ∈ Icc 0 T, L j t < coarseLowerReferenceProfile A B T M n j t}

theorem measurableSet_coarseLowerReferenceCrossing (A B T M : ℝ) (n j : ℕ) :
    MeasurableSet (coarseLowerReferenceCrossing A B T M n j) := by
  let F (L : Ensemble) (t : ℝ) := coarseLowerReferenceProfile A B T M n j t-L j t
  have h := measurableSet_forall_continuous_nonpos_on (Icc 0 T) F
    (fun L => by unfold F coarseLowerReferenceProfile; fun_prop)
    (fun t => measurable_const.sub (measurable_eval j t))
  have hEq : coarseLowerReferenceCrossing A B T M n j={L | ∀ t ∈ Icc 0 T,F L t≤0}ᶜ := by
    ext L
    simp only [coarseLowerReferenceCrossing,mem_setOf_eq,mem_compl_iff,not_forall,not_le,
      exists_prop,F,sub_pos]
  rw [hEq]
  exact h.compl

theorem coarseLowerAiryLaw_lowerCrossing_le {Q : ProbabilityMeasure Ensemble}
    (hQ : Airy.IsStationaryAiryLaw (Q : Measure Ensemble))
    (hG : HasBrownianGibbs 1 ((Q : Measure Ensemble).map scaledParabolicAiry))
    {A B : ℝ} (_hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ K : ℕ, 3 ≤ K ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ), K ≤ n → ∀ (T : ℝ), 0 ≤ T → T ≤ A*(n:ℝ)^(1/3:ℝ) → ∀ M : ℝ,
        ∀ j : ℕ, j < 2*n → (coarseLowerAiryLaw Q A B T M n)
          (coarseLowerReferenceCrossing A B T M n j) ≤
            ENNReal.ofReal (C*Real.exp (-c*(Real.log n)^2)) := by
  have hRef := inv_pos.mpr (coarseLowerAiryConstant_pos (A:=A) hB)
  obtain ⟨K,hK,C,c,hC,hc,hTail⟩ := coarseFiniteAiryEnvelope_compl_measure_le_nonneg_time hQ hG hRef
    (by norm_num : (0:ℝ)≤4/3)
  let K' := max K ⌈A⌉₊
  refine ⟨K',hK.trans (le_max_left _ _),C,c,hC,hc,?_⟩
  intro n hn T hT hTn M j hj
  have hKn : K ≤ n := (le_max_left _ _).trans hn
  have hAn : A ≤ (n:ℝ) := (Nat.le_ceil A).trans
    (by exact_mod_cast (le_max_right K ⌈A⌉₊).trans hn)
  have hTpoly := coarse_lower_time_le_polynomial (by omega : 1≤n) hAn hTn
  rw [coarseLowerAiryLaw,Measure.map_apply (measurable_affineShift 0 _)
    (measurableSet_coarseLowerReferenceCrossing A B T M n j)]
  refine (measure_mono (t:=(coarseFiniteAiryEnvelope (coarseLowerAiryConstant A B)⁻¹ T n)ᶜ) ?_).trans
    (hTail n hKn T hT hTpoly)
  rintro L ⟨t,ht,hCross⟩ hGood
  rw [coarseLowerReferenceProfile_eq hB] at hCross
  exact not_lt_of_ge (coarseFiniteAiryEnvelope_negative_shift_bounds (M:=M) hGood j hj t ht).1 hCross

end
end AggarwalHuang
