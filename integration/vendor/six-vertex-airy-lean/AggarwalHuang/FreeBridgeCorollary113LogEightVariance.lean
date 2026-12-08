import AggarwalHuang.FreeBridgeCorollary113SourceRigidity
import AggarwalHuang.FreeBridgeParameterizedRandomProfileCountReduction
import AggarwalHuang.FreeBridgePaperCoarsePosition
import AggarwalHuang.DysonLogEightQuantileLogSixBudget
import AggarwalHuang.FreeBridgeEndpointSourceInterval

/-!
# Corollary 11.3 from actual source-uniform count moments

The auxiliary random source, full-path coupling, measurable good event,
coarse positions, and logarithmic-sixth classical-location brackets are
constructed.  The remaining analytic hypotheses concern only the true
Dyson count mean and variance on the prescribed source interval.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal

noncomputable section

set_option maxHeartbeats 1000000

theorem exists_freeBridgeCorollary113_of_count_moments_logEight_variance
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
      (∀ i,scale*x i ∈ Icc (-4*B*L) 0 ∧ scale*y i ∈ Icc (-4*B*L) 0) →
      ∀ (τ : UnitTime) (hτ : 0 < (τ:ℝ)) (hτ' : (τ:ℝ) < 1),
      B⁻¹ ≤ (τ:ℝ)*(1-(τ:ℝ)) → (τ:ℝ)*(1-(τ:ℝ)) ≤ B →
      let hMassPos : 0 < ((m+2:ℕ):ℝ)/(k:ℝ) :=
        div_pos (by positivity) (by exact_mod_cast (show 0 < k by omega))
      let μ (v : closedChamber (m+2)) := semicircleFreeConvolutionMeasure
        ((((m+2:ℕ):ℝ)/(k:ℝ)).toNNReal • (dysonEmpiricalLaw v.val : Measure ℝ))
        (smul_dysonEmpiricalLaw_ne_zero v.val hMassPos) (mul_pos hτ (sub_pos.mpr hτ'))
      (∀ v : closedChamber (m+2),(∀ i,v.val i ∈ Icc (-4*B*L) 0) → ∀ s : ℝ,
        |closedDysonCountMean ((k:ℝ)⁻¹*((τ:ℝ)*(1-(τ:ℝ)))) v s-(k:ℝ)*(μ v).real (Ici s)| ≤
          Cmoment*Real.log ((m+2:ℕ):ℝ)^2) →
      (∀ v : closedChamber (m+2),(∀ i,v.val i ∈ Icc (-4*B*L) 0) → ∀ s : ℝ,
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
  obtain ⟨Kpath,hKpath,Cpath,cpath,hCpath,hcpath,hPath⟩ :=
    exists_freeBridgePaperCoarsePosition_cutoff hB hDpoly
  let F := Cpath+1
  let c := min cpath 1
  have hF : 0 < F := by dsimp only [F]; positivity
  have hc : 0 < c := lt_min hcpath (by norm_num)
  obtain ⟨R,hR,Kmain,hKmain,hMain⟩ :=
    exists_freeBridgeCorollary113_of_source_and_rank_rigidity hDpoly hC
      (by linarith only [hB] : 1 ≤ B) (freeBridgePaperCoarsePositionConstant_ge hB) hF hc
  obtain ⟨Krank,hKrank⟩ := eventually_atTop.mp (eventually_dyson_logSix_rank_failure_le_of_logEight_variance _hCmoment)
  let K := max Kpath (max Kmain Krank)
  refine ⟨R,hR,K,hKpath.trans (le_max_left _ _),?_⟩
  intro k hk m hkm hPoly L hL hLn hAspect Dheight hDheight scale x y hx hy
    hEndpoints hSourceEndpoints τ hτ hτ' hτLower hτUpper hMassPos μ hMean hVar
  have hkPath : Kpath ≤ k := (le_max_left _ _).trans hk
  have hkMain : Kmain ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hkRank : Krank ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  have hkP : 0 < k := by omega
  have hkReal : 0 < (k:ℝ) := Nat.cast_pos.mpr hkP
  have hScale : 0 < scale := Real.rpow_pos_of_pos hkReal _
  have hScaleSq : scale^2=(k:ℝ)⁻¹ := by
    dsimp only [scale]
    rw [← Real.rpow_natCast,← Real.rpow_mul hkReal.le]
    norm_num [Real.rpow_neg_one]
  have hτprofile : 0 < (τ:ℝ)*(1-(τ:ℝ)) := mul_pos hτ (sub_pos.mpr hτ')
  let P := freeBridgeNormalizedCoarsePositionBand B (freeBridgeNormalizedCoarseUpperConstant B) k m
  let ℓ := Real.log ((m+2:ℕ):ℝ)
  let E := Cmoment*ℓ^2
  let V := Cmoment*ℓ^8
  let θ := (ℓ^3)⁻¹
  let padding := ⌊ℓ^6⌋₊
  let δ := ((m+2:ℕ):ℝ)^(-Dheight)
  have hP : MeasurableSet P := (isClosed_freeBridgeNormalizedCoarsePositionBand _ _ _ _).measurableSet
  have hPathBound := hPath k hkPath m hkm hPoly hx hy hEndpoints
  have hMean' : ∀ v : closedChamber (m+2),(∀ i,v.val i ∈ Icc (-4*B*L) 0) → ∀ s : ℝ,
      |closedDysonCountMean (scale^2*((τ:ℝ)*(1-(τ:ℝ)))) v s-(k:ℝ)*(μ v).real (Ici s)| ≤ E := by
    simpa only [hScaleSq,E,ℓ] using hMean
  have hVar' : ∀ v : closedChamber (m+2),(∀ i,v.val i ∈ Icc (-4*B*L) 0) → ∀ s : ℝ,
      closedDysonCountVariance (scale^2*((τ:ℝ)*(1-(τ:ℝ)))) v s ≤ V := by
    simpa only [hScaleSq,V,ℓ] using hVar
  have hRankData := hKrank (m+2) (hkRank.trans hkm)
  have hθ : θ ∈ Icc (0:ℝ) 1 := by simpa only [θ,ℓ] using hRankData.1
  obtain ⟨Q,G,hG,hLaw,hSource,hGoodPosition,hBand,hBad⟩ :=
    exists_freeOrderedBridge_randomProfile_goodEvent_of_count_control_parameter
      (m:=m+1) (δ:=δ) (E:=E) (V:=V) (by omega) hkP hx hy hτ hτ' hScale hτprofile
      (fun i => (hSourceEndpoints i).1) (fun i => (hSourceEndpoints i).2)
      hP hPathBound padding hθ (Real.rpow_nonneg (by positivity) _)
      (by simpa only [Nat.add_assoc] using hMean') (by simpa only [Nat.add_assoc] using hVar')
  have hRank : 2*((m+2:ℕ):ℝ)*Real.exp (θ^2*V-θ*((padding:ℝ)+1/2-E)) ≤ Real.exp (-ℓ^2) := by
    simpa only [θ,ℓ,padding,V,E] using hRankData.2
  have hPathExp : Cpath*Real.exp (-cpath*ℓ^2) ≤ Cpath*Real.exp (-c*ℓ^2) := by
    apply mul_le_mul_of_nonneg_left _ hCpath.le
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right (min_le_left cpath 1) (sq_nonneg ℓ)]
  have hRankExp : Real.exp (-ℓ^2) ≤ Real.exp (-c*ℓ^2) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right (min_le_right cpath 1) (sq_nonneg ℓ)]
  have hSumExp : Cpath*Real.exp (-cpath*ℓ^2)+2*((m+2:ℕ):ℝ)*Real.exp (θ^2*V-θ*((padding:ℝ)+1/2-E)) ≤
      F*Real.exp (-c*ℓ^2) := by
    dsimp only [F]
    nlinarith only [hPathExp,hRank.trans hRankExp]
  have hBadENN : (Q : Measure (closedChamber (m+2) × Block (m+1))) Gᶜ ≤
      ENNReal.ofReal (F*Real.exp (-c*ℓ^2)) := by
    apply hBad.trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Nat.add_assoc,ℓ] using hSumExp)
  have hBadReal : (Q : Measure (closedChamber (m+2) × Block (m+1))).real Gᶜ ≤
      F*Real.exp (-c*ℓ^2) := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hBadENN).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hPosition : ∀ ω ∈ G,∀ i : Fin (m+2),
      -freeBridgeNormalizedCoarseUpperConstant B-2*B*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ) ≤ scale*ω.2 i τ ∧
      scale*ω.2 i τ ≤ freeBridgeNormalizedCoarseUpperConstant B-B⁻¹*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ) := by
    intro ω hω i
    exact hGoodPosition ω hω i τ
  have hResult := hMain k hkMain (m+1) (by omega) (by simpa only [Nat.add_assoc] using hPoly)
    L hL hLn hAspect Dheight hDheight hx hy τ hτ hτ' scale hScale
    (Q : Measure (closedChamber (m+2) × Block (m+1))) Prod.snd measurable_snd hLaw hG
    dysonPathSource (measurable_dysonPathSource _ _) ((τ:ℝ)*(1-(τ:ℝ))) hτprofile hτLower hτUpper
    hSource hPosition hBand hBadReal
  simpa only [Nat.add_assoc, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc, one_add_one_eq_two] using hResult

/-- Nonpositive top endpoints and the original lower endpoint profile
supply the full source interval, so no separate source-interval premise remains. -/
theorem exists_freeBridgeCorollary113_of_count_moments_logEight_variance_and_endpoint_top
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
      B⁻¹ ≤ (τ:ℝ)*(1-(τ:ℝ)) → (τ:ℝ)*(1-(τ:ℝ)) ≤ B →
      let hMassPos : 0 < ((m+2:ℕ):ℝ)/(k:ℝ) :=
        div_pos (by positivity) (by exact_mod_cast (show 0 < k by omega))
      let μ (v : closedChamber (m+2)) := semicircleFreeConvolutionMeasure
        ((((m+2:ℕ):ℝ)/(k:ℝ)).toNNReal • (dysonEmpiricalLaw v.val : Measure ℝ))
        (smul_dysonEmpiricalLaw_ne_zero v.val hMassPos) (mul_pos hτ (sub_pos.mpr hτ'))
      (∀ v : closedChamber (m+2),(∀ i,v.val i ∈ Icc (-4*B*L) 0) → ∀ s : ℝ,
        |closedDysonCountMean ((k:ℝ)⁻¹*((τ:ℝ)*(1-(τ:ℝ)))) v s-(k:ℝ)*(μ v).real (Ici s)| ≤
          Cmoment*Real.log ((m+2:ℕ):ℝ)^2) →
      (∀ v : closedChamber (m+2),(∀ i,v.val i ∈ Icc (-4*B*L) 0) → ∀ s : ℝ,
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
  obtain ⟨R,hR,K,hK,hMain⟩ :=
    exists_freeBridgeCorollary113_of_count_moments_logEight_variance hDpoly hC hB _hCmoment
  refine ⟨R,hR,K,hK,?_⟩
  intro k hk m hkm hPoly L hL hLn hAspect Dheight hDheight scale x y hx hy
    hEndpoints hTop τ hτ hτ' hτLower hτUpper hMassPos μ hMean hVar
  have hkP : 0 < k := by omega
  have hScale : 0 ≤ scale := Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hX := normalized_bridgeEndpoint_mem_source_interval (m:=m+1) hkP
    (by linarith only [hB] : 0 ≤ B) hL hScale hAspect x hx.antitone
    (fun i => (hEndpoints i).1.1) hTop.1
  have hY := normalized_bridgeEndpoint_mem_source_interval (m:=m+1) hkP
    (by linarith only [hB] : 0 ≤ B) hL hScale hAspect y hy.antitone
    (fun i => (hEndpoints i).2.1) hTop.2
  exact hMain k hk m hkm hPoly L hL hLn hAspect Dheight hDheight hx hy
    hEndpoints (fun i => ⟨hX i,hY i⟩) τ hτ hτ' hτLower hτUpper hMean hVar

end
end AggarwalHuang
