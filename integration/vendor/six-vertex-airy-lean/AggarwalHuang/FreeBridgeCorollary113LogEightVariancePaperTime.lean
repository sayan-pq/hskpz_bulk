import AggarwalHuang.FreeBridgePaperTimeNormalization
import AggarwalHuang.FreeBridgeCorollary113LogEightVariance

/-!
# Corollary 11.3 at the paper's original interior times

Enlarging the fixed profile constant from `B` to `2*B` converts the
original interior-time condition to the variance condition in the
constructed random-source reduction.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal

noncomputable section

theorem exists_freeBridgeCorollary113_of_count_moments_logEight_variance_at_paper_times
    {Dpoly C B Cmoment : ℝ} (hDpoly : 0 < Dpoly) (hC : 0 < C)
    (hB : 5 ≤ B) (_hCmoment : 0 ≤ Cmoment) :
    ∃ R : ℝ,2 ≤ R ∧ ∃ (K : ℕ) (hK : 4 ≤ K),
      ∀ (k : ℕ) (hk : K ≤ k),∀ m : ℕ,k ≤ m+2 → ((m+2:ℕ):ℝ) ≤ (k:ℝ)^Dpoly →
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
      ∀ (τ : UnitTime) (hτ : 0 < (τ:ℝ)) (hτ' : (τ:ℝ) < 1),
      B⁻¹ ≤ (τ:ℝ) → (τ:ℝ) ≤ 1-B⁻¹ →
      let hMassPos : 0 < ((m+2:ℕ):ℝ)/(k:ℝ) :=
        div_pos (by positivity) (by exact_mod_cast (show 0 < k by omega))
      let μ (v : closedChamber (m+2)) := semicircleFreeConvolutionMeasure
        ((((m+2:ℕ):ℝ)/(k:ℝ)).toNNReal • (dysonEmpiricalLaw v.val : Measure ℝ))
        (smul_dysonEmpiricalLaw_ne_zero v.val hMassPos) (mul_pos hτ (sub_pos.mpr hτ'))
      (∀ v : closedChamber (m+2),(∀ i,v.val i ∈ Icc (-4*(2*B)*L) 0) → ∀ s : ℝ,
        |closedDysonCountMean ((k:ℝ)⁻¹*((τ:ℝ)*(1-(τ:ℝ)))) v s-(k:ℝ)*(μ v).real (Ici s)| ≤
          Cmoment*Real.log ((m+2:ℕ):ℝ)^2) →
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
  have hBPos : 0 < B := by linarith only [hB]
  have hBTwo : 5 ≤ 2*B := by linarith only [hB]
  obtain ⟨R,hR,K,hK,hMain⟩ :=
    exists_freeBridgeCorollary113_of_count_moments_logEight_variance_and_endpoint_top
      hDpoly hC hBTwo _hCmoment
  refine ⟨R,hR,K,hK,?_⟩
  intro k hk m hkm hPoly L hL hLn hAspect Dheight hDheight scale x y hx hy
    hEndpoints hTop τ hτ hτ' hTimeLower hTimeUpper hMassPos μ hMean hVar
  have hBB : B ≤ 2*B := by linarith only [hB]
  have hWiden (i : Fin (m+2)) :
      scale*x i ∈ Icc
          (-(2*B)-(2*B)*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ))
          ((2*B)-(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)/(2*B)) ∧
        scale*y i ∈ Icc
          (-(2*B)-(2*B)*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ))
          ((2*B)-(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ)/(2*B)) := by
    have hPower : 0 ≤ (((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ) := Real.rpow_nonneg (by positivity) _
    exact ⟨bridgeEndpointProfile_interval_mono hBPos hBB hPower (hEndpoints i).1,
      bridgeEndpointProfile_interval_mono hBPos hBB hPower (hEndpoints i).2⟩
  have hVariance := paperBridgeTime_variance_bounds (by linarith only [hB] : 2 ≤ B)
    (show (τ:ℝ) ∈ Icc B⁻¹ (1-B⁻¹) from ⟨hTimeLower,hTimeUpper⟩)
  exact hMain k hk m hkm hPoly L hL hLn hAspect Dheight hDheight hx hy hWiden hTop
    τ hτ hτ' hVariance.1 hVariance.2 hMean hVar

end
end AggarwalHuang
