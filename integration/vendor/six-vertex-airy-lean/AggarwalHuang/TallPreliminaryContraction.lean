import AggarwalHuang.TallDensityMeshModulus

/-!
# Time and height contraction in Lemma 13.4
-/

namespace AggarwalHuang

open Set Filter
open scoped Topology

noncomputable section

/-- The height contraction parameter in (13.25). -/
def tallPreliminaryContraction (B L α : ℝ) : ℝ := 2*B*L^(α-1)

theorem tallPreliminaryContraction_pos {B L α : ℝ} (hB : 0 < B) (hL : 0 < L) :
    0 < tallPreliminaryContraction B L α := by
  unfold tallPreliminaryContraction
  positivity

theorem tallPreliminaryContraction_small {B α : ℝ} (hα : α < 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, tallPreliminaryContraction B L α < η := by
  have h : Tendsto (fun L : ℝ => L^(α-1)) atTop (𝓝 0) := by
    rw [show α-1=-(1-α) by ring]
    exact tendsto_rpow_neg_atTop (sub_pos.mpr hα)
  have h' : Tendsto (fun L : ℝ => tallPreliminaryContraction B L α) atTop (𝓝 0) := by
    simpa only [tallPreliminaryContraction,mul_zero] using h.const_mul (2*B)
  exact h'.eventually_lt_const hη

/-- The contracted floor sits above the original bottom curve. -/
theorem tallPreliminary_contractedFloor {B L α K x f : ℝ}
    (hB : 0 < B) (hL : 2*B^2 ≤ L) (hK : 0 ≤ K)
    (hθ : tallPreliminaryContraction B L α ≤ 1)
    (hx : x ≤ (B-B⁻¹*L)*K) (hf : x-L^α*K ≤ f) :
    x ≤ (1-tallPreliminaryContraction B L α)*f := by
  have hLpos : 0 < L := (by positivity : 0 < 2*B^2).trans_le hL
  let θ := tallPreliminaryContraction B L α
  have hθp : 0 ≤ θ := (tallPreliminaryContraction_pos hB hLpos).le
  have hBnd : L/(2*B) ≤ B⁻¹*L-B := by
    apply (div_le_iff₀ (by positivity : 0 < 2*B)).mpr
    calc
      L ≤ 2*L-2*B^2 := by linarith only [hL]
      _ = (B⁻¹*L-B)*(2*B) := by field_simp [hB.ne']
  have hPower : θ*(L/(2*B))=L^α := by
    unfold θ tallPreliminaryContraction
    have h := (Real.rpow_add hLpos (α-1) 1).symm
    rw [sub_add_cancel,Real.rpow_one] at h
    calc
      2*B*L^(α-1)*(L/(2*B)) = L^(α-1)*L := by field_simp [hB.ne']
      _ = L^α := h
  have hx' : x ≤ -(L/(2*B))*K := by
    exact hx.trans (mul_le_mul_of_nonneg_right (by linarith only [hBnd]) hK)
  have hGain : L^α*K ≤ θ*(-x) := calc
    _ = θ*((L/(2*B))*K) := by rw [← mul_assoc,hPower]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hx']) hθp
  have hPad : 0 ≤ θ*(L^α*K) := mul_nonneg hθp (mul_nonneg (Real.rpow_nonneg hLpos.le _) hK)
  calc
    x ≤ (1-θ)*(x-L^α*K) := by nlinarith only [hGain,hPad]
    _ ≤ (1-θ)*f := mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hθ)

theorem tallPreliminary_contractedTime {A R θ t : ℝ}
    (hA : 0 ≤ A) (hR : 2*A ≤ R) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ht : t ∈ Icc (-A) A) :
    (1-θ)^2*t ∈ Icc (-A) A ∧ |(1-θ)^2*t-t| ≤ θ*R := by
  have hs : (1-θ)^2 ≤ 1 := by
    convert pow_le_pow_left₀ (sub_nonneg.mpr hθ1) (show 1-θ ≤ 1 by linarith) (2:ℕ)
    norm_num
  have ht' : |t| ≤ A := abs_le.mpr ht
  have hM : |(1-θ)^2*t| ≤ A := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left ht' (sq_nonneg _)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs hA)
  refine ⟨abs_le.mp hM,?_⟩
  rw [show (1-θ)^2*t-t=((1-θ)^2-1)*t by ring,abs_mul,abs_of_nonpos (sub_nonpos.mpr hs)]
  calc
    _ ≤ (-((1-θ)^2-1))*A := mul_le_mul_of_nonneg_left ht' (by linarith only [hs])
    _ ≤ (2*θ)*A := mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg θ]) hA
    _ ≤ θ*R := by
      rw [show (2*θ)*A=θ*(2*A) by ring]
      exact mul_le_mul_of_nonneg_left hR hθ0

/-- The logarithmic modulus in (13.27) is monotone over the interval
of contractions used in that estimate. -/
theorem tallPreliminary_log_time_bound {R θ t : ℝ} (hR : 0 < R)
    (hθ : 0 ≤ θ) (hSmall : θ < 1/10) (ht : 0 ≤ t) (hT : t ≤ θ*R) :
    t*(Real.log (R/t))^2 ≤ R*θ*(Real.log θ)^2 := by
  rcases ht.eq_or_lt with h0 | ht
  · rw [← h0,zero_mul]
    positivity
  have hθp : 0 < θ := (pos_of_mul_pos_left (ht.trans_le hT) hR.le)
  let u := 100*t/R
  let v := 100*θ
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have huv : u ≤ v := by
    apply (div_le_iff₀ hR).mpr
    simpa [v,mul_assoc] using mul_le_mul_of_nonneg_left hT (by norm_num : 0 ≤ (100:ℝ))
  have hv' : v < 10 := by dsimp [v]; linarith only [hSmall]
  have hLog := tallDensityLogModulus_rounding hv (show 0 ≤ (0:ℝ) by norm_num)
    hu (by simpa only [add_zero] using huv) (by simpa only [add_zero] using hv')
  have hMono : tallDensityLogModulus u ≤ tallDensityLogModulus v := by
    simpa [tallDensityLogModulus] using hLog
  have huEq : (R/100)*tallDensityLogModulus u = t*(Real.log (R/t))^2 := by
    unfold tallDensityLogModulus u
    rw [show 100/(100*t/R)=R/t by field_simp [hR.ne',ht.ne']]
    ring_nf
    field_simp [hR.ne']
  have hvEq : (R/100)*tallDensityLogModulus v = R*θ*(Real.log θ)^2 := by
    unfold tallDensityLogModulus v
    rw [show 100/(100*θ)=θ⁻¹ by field_simp [hθp.ne'],Real.log_inv]
    ring
  rw [← huEq,← hvEq]
  exact mul_le_mul_of_nonneg_left hMono (by positivity)

end
end AggarwalHuang
