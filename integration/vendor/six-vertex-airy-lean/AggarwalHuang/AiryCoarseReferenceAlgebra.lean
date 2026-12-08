import AggarwalHuang.AiryUniformRankEnvelope

/-!
# The exact scaled and shifted Airy reference in the coarse comparison

These identities keep the diffusion-one normalization of the Airy
reference used in Lemmas 4.35 and 11.4, including the arch coefficient.
-/

namespace AggarwalHuang

open Set MeasureTheory SixVertexJams SixVertexJams.LineEnsemble

noncomputable section

set_option maxHeartbeats 1000000

def airyCoarseRankCoefficient : ℝ :=
  (2:ℝ)^(-(7/6:ℝ))*(3*Real.pi)^(2/3:ℝ)

theorem airyCoarseRankCoefficient_pos : 0 < airyCoarseRankCoefficient := by
  unfold airyCoarseRankCoefficient
  positivity

theorem airyCoarseRankCoefficient_eq :
    airyCoarseRankCoefficient = (3*Real.pi/2)^(2/3:ℝ)/Real.sqrt 2 := by
  have h2 : 0 < (2:ℝ) := by norm_num
  have h3 : 0 ≤ 3*Real.pi := by positivity
  unfold airyCoarseRankCoefficient
  symm
  rw [Real.div_rpow h3 h2.le,Real.sqrt_eq_rpow,div_div,←Real.rpow_add h2,
    div_eq_mul_inv,←Real.rpow_neg h2.le,mul_comm]
  congr 2
  norm_num

theorem airyCoarseRankCoefficient_cube :
    airyCoarseRankCoefficient^3 = 9*Real.pi^2/(8*Real.sqrt 2) := by
  have hPow : ((3*Real.pi/2)^(2/3:ℝ))^3 = (3*Real.pi/2)^2 := by
    rw [←Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hSqrt : (Real.sqrt 2)^3=2*Real.sqrt 2 := by
    calc
      _ = (Real.sqrt 2)^2*Real.sqrt 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  rw [airyCoarseRankCoefficient_eq,div_pow,hPow,hSqrt]
  ring

def airyCoarseScale (B : ℝ) : ℝ := (B*airyCoarseRankCoefficient)⁻¹

theorem airyCoarseScale_pos {B : ℝ} (hB : 0 < B) : 0 < airyCoarseScale B :=
  inv_pos.mpr (mul_pos hB airyCoarseRankCoefficient_pos)

theorem airyCoarseScale_mul_rankCoefficient {B : ℝ} (hB : 0 < B) :
    airyCoarseScale B*airyCoarseRankCoefficient = B⁻¹ := by
  unfold airyCoarseScale
  field_simp [hB.ne',airyCoarseRankCoefficient_pos.ne']

/-- Brownian scaling by `q`, followed by the midpoint time shift and
the constant arch shift, gives an exact quadratic reference profile. -/
theorem scaled_shifted_airyReferenceHeight {q : ℝ} (hq : 0 < q)
    (j : ℕ) (T t : ℝ) :
    q*airyReferenceHeight j ((t-T/2)/q^2)+T^2/(4*Real.sqrt 2*q^3) =
      -t^2/(Real.sqrt 2*q^3)+T*t/(Real.sqrt 2*q^3)-
        q*airyCoarseRankCoefficient*((j:ℝ)+1)^(2/3:ℝ) := by
  unfold airyReferenceHeight airyCoarseRankCoefficient
  field_simp [hq.ne',(Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne']
  ring

theorem coarse_scaled_shifted_airyReferenceHeight {B : ℝ} (hB : 0 < B)
    (j : ℕ) (T t : ℝ) :
    airyCoarseScale B*airyReferenceHeight j ((t-T/2)/(airyCoarseScale B)^2)+
        T^2/(4*Real.sqrt 2*(airyCoarseScale B)^3) =
      -t^2/(Real.sqrt 2*(airyCoarseScale B)^3)+T*t/(Real.sqrt 2*(airyCoarseScale B)^3)-
        ((j:ℝ)+1)^(2/3:ℝ)/B := by
  rw [scaled_shifted_airyReferenceHeight (airyCoarseScale_pos hB),
    airyCoarseScale_mul_rankCoefficient hB]
  ring

theorem airyCoarseScale_archCoefficient {B : ℝ} (hB : 0 < B) :
    (4*Real.sqrt 2*(airyCoarseScale B)^3)⁻¹ = 9*Real.pi^2*B^3/64 := by
  have hSqrt : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hC := airyCoarseRankCoefficient_cube
  unfold airyCoarseScale
  rw [mul_inv_rev,inv_pow,inv_inv,mul_pow]
  rw [hC]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne']
  nlinarith only [hSqrt]

theorem airyCoarseScale_archShift {B : ℝ} (hB : 0 < B) (T : ℝ) :
    T^2/(4*Real.sqrt 2*(airyCoarseScale B)^3) = 9*Real.pi^2*B^3*T^2/64 := by
  rw [div_eq_mul_inv,airyCoarseScale_archCoefficient hB]
  ring

theorem scaled_midpoint_time_mem {q T R t : ℝ} (hq : 0 < q)
    (hR : T/(2*q^2) ≤ R) (ht : t ∈ Icc 0 T) :
    (t-T/2)/q^2 ∈ Icc (-R) R := by
  have hq2 : 0 < q^2 := sq_pos_of_pos hq
  have hL : -T/(2*q^2) ≤ (t-T/2)/q^2 := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2*q^2) hq2).mpr
    nlinarith only [ht.1,mul_nonneg hq2.le ht.1]
  have hU : (t-T/2)/q^2 ≤ T/(2*q^2) := by
    apply (div_le_div_iff₀ hq2 (by positivity : 0 < 2*q^2)).mpr
    nlinarith only [ht.2,mul_le_mul_of_nonneg_left ht.2 hq2.le]
  have hLower : -R ≤ -T/(2*q^2) := by simpa only [neg_div] using neg_le_neg hR
  exact ⟨hLower.trans hL,hU.trans hR⟩

theorem scaled_airy_arch_bounds {q T t : ℝ} (hq : 0 < q) (ht : t ∈ Icc 0 T) :
    0 ≤ -t^2/(Real.sqrt 2*q^3)+T*t/(Real.sqrt 2*q^3) ∧
      -t^2/(Real.sqrt 2*q^3)+T*t/(Real.sqrt 2*q^3) ≤ T^2/(4*Real.sqrt 2*q^3) := by
  have hDen : 0 < Real.sqrt 2*q^3 := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (pow_pos hq _)
  have hId : -t^2/(Real.sqrt 2*q^3)+T*t/(Real.sqrt 2*q^3) =
      (T*t-t^2)/(Real.sqrt 2*q^3) := by ring
  rw [hId]
  constructor
  · exact div_nonneg (by nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]) hDen.le
  · apply (div_le_div_iff₀ hDen (by positivity : 0 < 4*Real.sqrt 2*q^3)).mpr
    nlinarith only [mul_nonneg hDen.le (sq_nonneg (T-2*t))]

/-- The same scaling sends the simultaneous Airy error envelope to the
corresponding deterministic error around the exact quadratic reference. -/
theorem airyUniformRankEnvelope_scaled_error {ε M R T q t : ℝ}
    (hq : 0 < q) {L : Ensemble} (hL : L ∈ airyUniformRankEnvelope ε M R)
    (j : ℕ) (ht : (t-T/2)/q^2 ∈ Icc (-R) R) :
    |(q*L j ((t-T/2)/q^2)+T^2/(4*Real.sqrt 2*q^3))-
      (-t^2/(Real.sqrt 2*q^3)+T*t/(Real.sqrt 2*q^3)-
        q*airyCoarseRankCoefficient*((j:ℝ)+1)^(2/3:ℝ))| ≤
      q*ε*((j:ℝ)+1)^(2/3:ℝ)+q*M := by
  have h := mul_le_mul_of_nonneg_left (hL j _ ht) hq.le
  rw [←scaled_shifted_airyReferenceHeight hq]
  have hEq : (q*L j ((t-T/2)/q^2)+T^2/(4*Real.sqrt 2*q^3))-
      (q*airyReferenceHeight j ((t-T/2)/q^2)+T^2/(4*Real.sqrt 2*q^3)) =
        q*airyReferenceResidual j ((t-T/2)/q^2) L := by
    unfold airyReferenceResidual
    ring
  rw [hEq,abs_mul,abs_of_pos hq]
  exact h.trans_eq (by ring)

theorem airyUniformRankEnvelope_coarse_scaled_error {ε M R T t B : ℝ}
    (hB : 0 < B) {L : Ensemble} (hL : L ∈ airyUniformRankEnvelope ε M R)
    (j : ℕ) (ht : (t-T/2)/(airyCoarseScale B)^2 ∈ Icc (-R) R) :
    |(airyCoarseScale B*L j ((t-T/2)/(airyCoarseScale B)^2)+
        9*Real.pi^2*B^3*T^2/64)-
      (-t^2/(Real.sqrt 2*(airyCoarseScale B)^3)+T*t/(Real.sqrt 2*(airyCoarseScale B)^3)-
        ((j:ℝ)+1)^(2/3:ℝ)/B)| ≤
      airyCoarseScale B*ε*((j:ℝ)+1)^(2/3:ℝ)+airyCoarseScale B*M := by
  have h := airyUniformRankEnvelope_scaled_error (airyCoarseScale_pos hB) hL j ht
  rwa [airyCoarseScale_archShift hB,airyCoarseScale_mul_rankCoefficient hB,
    show B⁻¹*((j:ℝ)+1)^(2/3:ℝ) = ((j:ℝ)+1)^(2/3:ℝ)/B by ring] at h

end
end AggarwalHuang
