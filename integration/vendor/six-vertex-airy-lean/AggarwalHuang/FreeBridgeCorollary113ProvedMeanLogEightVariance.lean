import AggarwalHuang.FreeBridgeCorollary113LogEightVariancePaperTime
import AggarwalHuang.FreeBridgePolynomialMeanControl

/-! # Corollary 11.3 at the original times, with only count variance remaining -/
namespace AggarwalHuang
open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal
noncomputable section

set_option maxHeartbeats 1500000

theorem exists_freeBridgeCorollary113_of_logEight_count_variance_at_paper_times
    {Dpoly C B Cmoment : ℝ} (hDpoly : 0 < Dpoly) (hC : 0 < C)
    (hB : 5 ≤ B) (hCmoment : 8192 ≤ Cmoment) :
    ∃ R : ℝ,2 ≤ R ∧ ∃ (K : ℕ) (_hK : 4 ≤ K),
      ∀ (k : ℕ) (_hk : K ≤ k),∀ m : ℕ,k ≤ m+2 → ((m+2:ℕ):ℝ) ≤ (k:ℝ)^Dpoly →
      ∀ L : ℝ,1 ≤ L → L ≤ ((m+2:ℕ):ℝ) →
        ((m+2:ℕ):ℝ)/(k:ℝ)=L^(3/2:ℝ) →
      ∀ Dheight : ℝ,3 ≤ Dheight →
      let scale := (k:ℝ)^(-(1/2:ℝ))
      ∀ {x y : Fin (m+2) → ℝ},StrictAnti x → StrictAnti y →
      (∀ i,scale*x i ∈ Icc
          (-B-B*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)) (B-(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)/B) ∧
        scale*y i ∈ Icc
          (-B-B*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)) (B-(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)/B)) →
      (scale*x 0 ≤ 0 ∧ scale*y 0 ≤ 0) →
      ∀ (τ : UnitTime) (_hτ : 0 < (τ:ℝ)) (_hτ' : (τ:ℝ) < 1),
      B⁻¹ ≤ (τ:ℝ) → (τ:ℝ) ≤ 1-B⁻¹ →
      (∀ v : closedChamber (m+2),(∀ i,v.val i ∈ Icc (-4*(2*B)*L) 0) → ∀ s : ℝ,
        closedDysonCountVariance ((k:ℝ)⁻¹*((τ:ℝ)*(1-(τ:ℝ)))) v s ≤
          Cmoment*Real.log ((m+2:ℕ):ℝ)^8) →
      ∃ (ν : Measure ℝ) (r : ℝ → ℝ),
        Integrable r volume ∧ ν=volume.withDensity (fun q => ENNReal.ofReal (r q)) ∧
        IsFiniteMeasure ν ∧ ν.real univ=((m+2:ℕ):ℝ)/(k:ℝ) ∧
        (∀ q,0 ≤ r q ∧ r q ≤ R*(max 1 (-q))^(3/4:ℝ)) ∧
        (∀ q ∉ Icc (-R*L) (R*L^(3/4:ℝ)),r q=0) ∧
        (∀ j : ℤ,(⌊Real.log ((m+2:ℕ):ℝ)^6⌋₊:ℤ)+1 ≤ j → j ≤ m+2 →
          finiteClassicalLocation ν (m+2) j ∈
            Icc ((-R*((j:ℝ)/(k:ℝ))^(2/3:ℝ)-R:ℝ):EReal)
              ((R-R⁻¹*((j:ℝ)/(k:ℝ))^(2/3:ℝ):ℝ):EReal)) ∧
        (∀ q : ℝ,q ≤ -1 → ν.real (Ici q) ≤ R*|q|^(3/2:ℝ)) ∧
        ν.real (Ici R) ≤ R/(k:ℝ)*Real.log ((m+2:ℕ):ℝ)^6 ∧
        let d (j : ℕ) := ⌈C*Real.log ((m+2:ℕ):ℝ)*Real.sqrt (max ((j:ℝ)+1) (k:ℝ))⌉₊
        freeOrderedBridgeMeasure x y
          (finiteBridgeQuantileEvent (m+1) (m+2) τ scale (finiteClassicalLocation ν (m+2)) d 0)ᶜ ≤
            ENNReal.ofReal (Real.exp (-(C^2/96)*Real.log ((m+2:ℕ):ℝ)^2)) := by
  obtain ⟨R,hR,K₀,hK₀,hProfile⟩ :=
    exists_freeBridgeCorollary113_of_count_moments_logEight_variance_at_paper_times hDpoly hC hB
      (by linarith only [hCmoment] : 0 ≤ Cmoment)
  have hNatB : ∀ᶠ k : ℕ in atTop,8*B ≤ (k:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have hNatLog : ∀ᶠ k : ℕ in atTop,1 ≤ Real.log (k:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨K₁,hK₁⟩ := eventually_atTop.mp (hNatB.and hNatLog)
  refine ⟨R,hR,max K₀ K₁,hK₀.trans (le_max_left _ _),?_⟩
  intro k hk m hkm hPoly L hL hLn hAspect Dheight hDheight scale x y hx hy
    hEndpoints hTop τ hτ hτ' hTimeLower hTimeUpper hVar
  have hk₀ : K₀ ≤ k := (le_max_left _ _).trans hk
  have hk₁ : K₁ ≤ k := (le_max_right _ _).trans hk
  have hkP : 0 < k := by omega
  have hkR : (0:ℝ) < k := Nat.cast_pos.mpr hkP
  have hKN : (k:ℝ) ≤ ((m+2:ℕ):ℝ) := by exact_mod_cast hkm
  have hN : 2 ≤ criticalCount (m+1) := by
    simp only [criticalCount]
    have hm : (2:ℕ) ≤ m+2 := by omega
    exact_mod_cast hm
  have hEq : criticalCount (m+1)=((m+2:ℕ):ℝ) := by
    simp only [criticalCount,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring
  have hBN : 4*(2*B) ≤ criticalCount (m+1) := by
    rw [hEq]
    have h := (hK₁ k hk₁).1.trans hKN
    linarith only [h]
  have hLog : 1 ≤ Real.log (criticalCount (m+1)) := by
    rw [hEq]
    exact (hK₁ k hk₁).2.trans (Real.log_le_log hkR hKN)
  have hVariance := paperBridgeTime_variance_bounds (by linarith only [hB] : 2 ≤ B)
    (show (τ:ℝ) ∈ Icc B⁻¹ (1-B⁻¹) from ⟨hTimeLower,hTimeUpper⟩)
  apply hProfile k hk₀ m hkm hPoly L hL hLn hAspect Dheight hDheight
    hx hy hEndpoints hTop τ hτ hτ' hTimeLower hTimeUpper
  · intro v hv s
    have h := abs_freeBridge_profile_countMean_le_log_sq hkP hkm
      (by linarith only [hB] : 1 ≤ 2*B) hN hBN (by simpa only [hEq] using hLn)
      (mul_pos hτ (sub_pos.mpr hτ')) hVariance.1 hVariance.2 hLog v hv s
    have hBound : 8192*Real.log (criticalCount (m+1))^2 ≤
        Cmoment*Real.log (criticalCount (m+1))^2 :=
      mul_le_mul_of_nonneg_right hCmoment (sq_nonneg _)
    simpa only [hEq] using h.trans hBound
  · exact hVar

end
end AggarwalHuang
