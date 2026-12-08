import AggarwalHuang.FreeBridgeProposition112LogEightVariance
import AggarwalHuang.FreeBridgePolynomialMeanControl

/-! # Proposition 11.2 reduced to the remaining general variance estimate -/
namespace AggarwalHuang
open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal
noncomputable section

set_option maxHeartbeats 1500000

theorem exists_freeBridgeProposition112_of_logEight_count_variance
    {Dpoly B Cmoment : ℝ} (hDpoly : 0 < Dpoly) (hB : 5 ≤ B) (hCmoment : 8192 ≤ Cmoment) :
    ∃ R : ℝ,2 ≤ R ∧ ∃ (K : ℕ) (hK : 4 ≤ K),∃ F c : ℝ,0 < F ∧ 0 < c ∧
      ∀ (k : ℕ) (hk : K ≤ k),∀ m : ℕ,k ≤ m+2 → ((m+2:ℕ):ℝ) ≤ (k:ℝ)^Dpoly →
      ∀ L : ℝ,1 ≤ L → L ≤ ((m+2:ℕ):ℝ) → ((m+2:ℕ):ℝ)/(k:ℝ)=L^(3/2:ℝ) →
      ∀ Dheight : ℝ,3 ≤ Dheight →
      let scale := (k:ℝ)^(-(1/2:ℝ))
      ∀ {x y : Fin (m+2) → ℝ},StrictAnti x → StrictAnti y →
      (∀ i,scale*x i ∈ Icc
          (-B-B*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)) (B-(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)/B) ∧
        scale*y i ∈ Icc
          (-B-B*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)) (B-(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)/B)) →
      (∀ i,scale*x i ∈ Icc (-4*B*L) 0 ∧ scale*y i ∈ Icc (-4*B*L) 0) →
      ∀ (τ : UnitTime) (hτ : 0 < (τ:ℝ)) (hτ' : (τ:ℝ) < 1),
      B⁻¹ ≤ (τ:ℝ)*(1-(τ:ℝ)) → (τ:ℝ)*(1-(τ:ℝ)) ≤ B →
      let hMass : 0 < ((m+2:ℕ):ℝ)/(k:ℝ) :=
        div_pos (by positivity) (by exact_mod_cast (show 0 < k by omega))
      let hTime := mul_pos hτ (sub_pos.mpr hτ')
      (∀ v : closedChamber (m+2),(∀ i,v.val i ∈ Icc (-4*B*L) 0) → ∀ s : ℝ,
        closedDysonCountVariance ((k:ℝ)⁻¹*((τ:ℝ)*(1-(τ:ℝ)))) v s ≤
          Cmoment*Real.log ((m+2:ℕ):ℝ)^8) →
      ∃ (A : Block (m+1) → Fin (m+2) → ℝ) (G : Set (Block (m+1))),
        Measurable A ∧ MeasurableSet G ∧ (∀ p,Monotone (A p)) ∧
        let ν (p : Block (m+1)) := semicircleFreeConvolutionMeasure
          ((((m+2:ℕ):ℝ)/(k:ℝ)).toNNReal • (dysonEmpiricalLaw (A p) : Measure ℝ))
          (smul_dysonEmpiricalLaw_ne_zero (A p) hMass) hTime
        let ρ := randomEmpiricalConvolutionProfile A hMass hTime
        let padding := ⌊Real.log ((m+2:ℕ):ℝ)^6⌋₊
        let δ := ((m+2:ℕ):ℝ)^(-Dheight)
        Measurable ν ∧ Measurable (Function.uncurry ρ) ∧
        (∀ p,Integrable (ρ p) volume ∧ ν p=volume.withDensity (fun q => ENNReal.ofReal (ρ p q)) ∧
          IsFiniteMeasure (ν p) ∧ (ν p).real univ=((m+2:ℕ):ℝ)/(k:ℝ) ∧ ∀ q,0 ≤ ρ p q) ∧
        (∀ p ∈ G,∀ i,A p i ∈ Icc (-4*B*L) 0) ∧
        (∀ p ∈ G,∀ i : Fin (m+2),
          finiteClassicalLocation (ν p) (m+2) ((i.val:ℤ)+1+(padding:ℤ))-(δ:EReal) ≤
            ((scale*p i τ:ℝ):EReal) ∧
          ((scale*p i τ:ℝ):EReal) ≤
            finiteClassicalLocation (ν p) (m+2) ((i.val:ℤ)+1-(padding:ℤ))+(δ:EReal)) ∧
        (∀ p ∈ G,
          (∀ j : ℤ,(padding:ℤ)+1 ≤ j → j ≤ m+2 → finiteClassicalLocation (ν p) (m+2) j ∈
            Icc ((-R*((j:ℝ)/(k:ℝ))^(2/3:ℝ)-R:ℝ):EReal)
              ((R-R⁻¹*((j:ℝ)/(k:ℝ))^(2/3:ℝ):ℝ):EReal)) ∧
          (∀ q,ρ p q ≤ R*(max 1 (-q))^(3/4:ℝ)) ∧
          (∀ q ∉ Icc (-R*L) (R*L^(3/4:ℝ)),ρ p q=0) ∧
          (∀ q : ℝ,q ≤ -1 → (ν p).real (Ici q) ≤ R*|q|^(3/2:ℝ)) ∧
          (ν p).real (Ici R) ≤ R/(k:ℝ)*Real.log ((m+2:ℕ):ℝ)^6) ∧
        freeOrderedBridgeMeasure x y Gᶜ ≤ ENNReal.ofReal (F*Real.exp (-c*Real.log ((m+2:ℕ):ℝ)^2)) := by
  obtain ⟨R,hR,K₀,hK₀,F,c,hF,hc,hProfile⟩ :=
    exists_freeBridgeProposition112_of_count_moments_logEight_variance hDpoly hB
      (by linarith only [hCmoment] : 0 ≤ Cmoment)
  have hNatB : ∀ᶠ k : ℕ in atTop,4*B ≤ (k:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have hNatLog : ∀ᶠ k : ℕ in atTop,1 ≤ Real.log (k:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨K₁,hK₁⟩ := eventually_atTop.mp (hNatB.and hNatLog)
  refine ⟨R,hR,max K₀ K₁,hK₀.trans (le_max_left _ _),F,c,hF,hc,?_⟩
  intro k hk m hkm hPoly L hL hLn hAspect Dheight hDheight scale x y hx hy
    hEndpoints hSourceEndpoints τ hτ hτ' hτLower hτUpper hMass hTime hVar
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
  have hBN : 4*B ≤ criticalCount (m+1) := by rw [hEq]; exact (hK₁ k hk₁).1.trans hKN
  have hLog : 1 ≤ Real.log (criticalCount (m+1)) := by
    rw [hEq]
    exact (hK₁ k hk₁).2.trans (Real.log_le_log hkR hKN)
  apply hProfile k hk₀ m hkm hPoly L hL hLn hAspect Dheight hDheight
    hx hy hEndpoints hSourceEndpoints τ hτ hτ' hτLower hτUpper
  · intro v hv s
    have h := abs_freeBridge_profile_countMean_le_log_sq hkP hkm
      (by linarith only [hB] : 1 ≤ B) hN hBN (by simpa only [hEq] using hLn)
      hTime hτLower hτUpper hLog v hv s
    have hBound : 8192*Real.log (criticalCount (m+1))^2 ≤
        Cmoment*Real.log (criticalCount (m+1))^2 :=
      mul_le_mul_of_nonneg_right hCmoment (sq_nonneg _)
    have h' := h.trans hBound
    simpa only [hEq] using h'
  · exact hVar

end
end AggarwalHuang
