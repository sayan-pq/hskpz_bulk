import AggarwalHuang.DysonSaddleLogPolynomialBounds
import AggarwalHuang.DysonMixedPhasePolynomialCutoff

/-! # Common source bounds for two distinct observation saddles -/

namespace AggarwalHuang

open Complex Set

noncomputable section

theorem norm_steep_point_le_source_radius {n : ℕ} (x : Fin n → ℝ)
    {t E A q σ : ℝ} (ht : 0 < t) (hA : 0 ≤ A) (hX : ∀ i,|x i| ≤ A)
    (hq : 0 ≤ q) (hσ : |σ|=1) {c w : ℂ}
    (hW : finiteDysonPhase t E x w=c+((σ*q:ℝ):ℂ)) :
    ‖w‖ ≤ dysonPhasePairRadiusBase n t E A c+q := by
  have hPhase : ‖finiteDysonPhase t E x w‖ ≤ ‖c‖+q := by
    rw [hW]
    have h := norm_add_le c ((σ*q:ℝ):ℂ)
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_mul,hσ,one_mul,abs_of_nonneg hq] using h
  have hNorm := norm_finiteDysonPhase_sublevel_le_polynomial ht hA
    (add_nonneg (norm_nonneg c) hq) x hX hPhase
  unfold dysonPhasePairRadiusBase
  nlinarith only [hNorm,abs_nonneg E]

theorem dysonCriticalPhase_eq_mass_saddle {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v E : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hE : dysonGraphEdge t x u v=E) :
    dysonCriticalPhase x ht E=finiteDysonPhase t E x (stieltjesSpectralPoint u v) := by
  unfold dysonCriticalPhase
  rw [← hE,stieltjesSubordination_at_dysonSaddle x ht hv hMass]

def dysonMixedSourceRadius {m : ℕ} (x : Fin (m+1) → ℝ) {t : ℝ} (ht : 0 < t) (a b A : ℝ) : ℝ :=
  max (dysonPhasePairRadiusBase (m+1) t a A (dysonCriticalPhase x ht a))
    (dysonPhasePairRadiusBase (m+1) t b A (dysonCriticalPhase x ht b))

theorem dysonMixedSourceRadius_bounds {m : ℕ} (x : Fin (m+1) → ℝ)
    {t a b A : ℝ} (ht : 0 < t) (hA : 0 ≤ A) :
    1 ≤ dysonMixedSourceRadius x ht a b A ∧
      |a| ≤ dysonMixedSourceRadius x ht a b A ∧ |b| ≤ dysonMixedSourceRadius x ht a b A := by
  have ha := dysonPhasePairRadiusBase_bounds (n := m+1) (E := a) ht.le hA (dysonCriticalPhase x ht a)
  have hb := dysonPhasePairRadiusBase_bounds (n := m+1) (E := b) ht.le hA (dysonCriticalPhase x ht b)
  exact ⟨ha.1.trans (le_max_left _ _),ha.2.trans (le_max_left _ _),hb.2.trans (le_max_right _ _)⟩

theorem norm_mixed_steep_pair_le_source_radius {m : ℕ} (x : Fin (m+1) → ℝ)
    {t a b A q r σ : ℝ} (ht : 0 < t) (hA : 0 ≤ A) (hX : ∀ i,|x i| ≤ A)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hσ : |σ|=1) {w z : ℂ}
    (hW : finiteDysonPhase t a x w=dysonCriticalPhase x ht a+((σ*q:ℝ):ℂ))
    (hZ : finiteDysonPhase t b x z=dysonCriticalPhase x ht b-((σ*r:ℝ):ℂ)) :
    ‖w‖ ≤ dysonMixedSourceRadius x ht a b A+(q+r) ∧
      ‖z‖ ≤ dysonMixedSourceRadius x ht a b A+(q+r) := by
  have hw := norm_steep_point_le_source_radius x ht hA hX hq hσ hW
  have hZ' : finiteDysonPhase t b x z=dysonCriticalPhase x ht b+(((-σ)*r:ℝ):ℂ) := by
    rw [hZ];push_cast;ring
  have hz := norm_steep_point_le_source_radius x ht hA hX hr (by simpa only [abs_neg] using hσ) hZ'
  have hBa := le_max_left
    (dysonPhasePairRadiusBase (m+1) t a A (dysonCriticalPhase x ht a))
    (dysonPhasePairRadiusBase (m+1) t b A (dysonCriticalPhase x ht b))
  have hBb := le_max_right
    (dysonPhasePairRadiusBase (m+1) t a A (dysonCriticalPhase x ht a))
    (dysonPhasePairRadiusBase (m+1) t b A (dysonCriticalPhase x ht b))
  change _ ≤ dysonMixedSourceRadius x ht a b A at hBa hBb
  constructor <;> linarith only [hw,hz,hBa,hBb,hq,hr]

theorem dysonMixedSourceRadius_le_commonCap_cube {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b A P : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (ha : |a| ≤ P) (hb : |b| ≤ P) :
    dysonMixedSourceRadius x ht a b A ≤ 256*P^3 := by
  have hN' : ((m+1:ℕ):ℝ) ≤ P := by simpa only [criticalCount,Nat.cast_add,Nat.cast_one] using hN
  have hCa := norm_dysonSaddlePhase_le_commonCap x ht hv₁ hMass₁ hP hN hT hInv hA hAP hX ha
  have hCb := norm_dysonSaddlePhase_le_commonCap x ht hv₂ hMass₂ hP hN hT hInv hA hAP hX hb
  unfold dysonMixedSourceRadius
  rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ hGraph₁,
    dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ hGraph₂]
  exact max_le (dysonPhasePairRadiusBase_le_commonCap_cube hP hN' hT hA hAP ha hCa)
    (dysonPhasePairRadiusBase_le_commonCap_cube hP hN' hT hA hAP hb hCb)

theorem dyson_mixed_radius_log_prefactors_le_commonCap {m : ℕ} (x : Fin (m+1) → ℝ)
    {t a b A P : ℝ} (ht : 0 < t) (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hRadius : dysonMixedSourceRadius x ht a b A ≤ 256*P^3) :
    let B := dysonMixedSourceRadius x ht a b A
    let H := Real.sqrt t/4
    max (Real.log (2*B)) (Real.log (2*B/t+((m+1:ℕ):ℝ)/H)) ≤ Real.log 768+6*Real.log P ∧
      max (Real.log (2*B)) (-Real.log H) ≤ Real.log 768+6*Real.log P := by
  intro B H
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hP3 : P ≤ P^(3:ℝ) := by
    norm_num
    calc
      _ ≤ P*P^2 := le_mul_of_one_le_right hP0.le (one_le_pow₀ hP)
      _ = _ := by ring
  have hN' : ((m+1:ℕ):ℝ) ≤ P := by simpa only [criticalCount,Nat.cast_add,Nat.cast_one] using hN
  have hHCap : H⁻¹ ≤ 256*P^(3:ℝ) := by
    have h := inv_sqrt_time_quarter_le_four_commonCap hP hInv
    change (Real.sqrt t/4)⁻¹ ≤ _
    nlinarith only [h,hP3,Real.rpow_nonneg hP0.le (3:ℝ)]
  have h := dyson_phase_log_prefactors_le (B := B) (H := H) hP (by norm_num : (1:ℝ) ≤ 256)
    (by norm_num : (0:ℝ) ≤ 3) (dysonMixedSourceRadius_bounds x ht (a := a) (b := b) hA).1 ht
    (by dsimp only [H];positivity) (hN'.trans hP3)
    (by convert hRadius using 1; norm_num) (hInv.trans hP3) hHCap
  simpa only [show (3:ℝ)*256=768 by norm_num,show (2:ℝ)*3=6 by norm_num] using h

end
end AggarwalHuang
