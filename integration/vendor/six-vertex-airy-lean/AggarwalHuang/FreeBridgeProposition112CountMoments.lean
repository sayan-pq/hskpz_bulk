import AggarwalHuang.ProfileDerandomizationCountProfile
import AggarwalHuang.RandomSourceProfileClassicalReduction
import AggarwalHuang.FreeBridgePaperCoarsePosition
import AggarwalHuang.FreeBridgeEndpointSourceInterval
import AggarwalHuang.DysonQuantileLogSixBudget

/-!
# The path-measurable random profiles from actual count moments

The source is selected measurably from the bridge path. Its actual
semicircle convolution gives the mass, support, density, depth, and tail
fields of Proposition 11.2 on one measurable good event. Only the true
source-uniform count mean and variance estimates remain as analytic inputs.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal

noncomputable section

set_option maxHeartbeats 1500000

theorem measurable_randomSourceConvolutionMeasure
    {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (A : Ω → Fin (m+1) → ℝ) (hA : Measurable A)
    {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) :
    Measurable (fun p => semicircleFreeConvolutionMeasure
      (M.toNNReal • (dysonEmpiricalLaw (A p) : Measure ℝ))
      (smul_dysonEmpiricalLaw_ne_zero (A p) hM) hτ) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have hInt := (measurable_randomEmpiricalConvolutionProfile A hA hM hτ).ennreal_ofReal.lintegral_prod_right'
    (ν:=volume.restrict S)
  have hEq : (fun p => (semicircleFreeConvolutionMeasure
      (M.toNNReal • (dysonEmpiricalLaw (A p) : Measure ℝ))
      (smul_dysonEmpiricalLaw_ne_zero (A p) hM) hτ) S)=
      (fun p => ∫⁻ q in S,ENNReal.ofReal (randomEmpiricalConvolutionProfile A hM hτ p q)) := by
    funext p
    rw [← randomEmpiricalConvolutionProfile_measure_eq A hM hτ p,withDensity_apply _ hS]
  rw [hEq]
  exact hInt

theorem exists_freeBridgeProposition112_of_count_moments
    {Dpoly B Cmoment : ℝ} (hDpoly : 0 < Dpoly) (hB : 5 ≤ B) (_hCmoment : 0 ≤ Cmoment) :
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
      let μ (v : closedChamber (m+2)) := semicircleFreeConvolutionMeasure
        ((((m+2:ℕ):ℝ)/(k:ℝ)).toNNReal • (dysonEmpiricalLaw v.val : Measure ℝ))
        (smul_dysonEmpiricalLaw_ne_zero v.val hMass) hTime
      (∀ v : closedChamber (m+2),(∀ i,v.val i ∈ Icc (-4*B*L) 0) → ∀ s : ℝ,
        |closedDysonCountMean ((k:ℝ)⁻¹*((τ:ℝ)*(1-(τ:ℝ)))) v s-(k:ℝ)*(μ v).real (Ici s)| ≤
          Cmoment*Real.log ((m+2:ℕ):ℝ)^2) →
      (∀ v : closedChamber (m+2),(∀ i,v.val i ∈ Icc (-4*B*L) 0) → ∀ s : ℝ,
        closedDysonCountVariance ((k:ℝ)⁻¹*((τ:ℝ)*(1-(τ:ℝ)))) v s ≤
          Cmoment*Real.log ((m+2:ℕ):ℝ)^2) →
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
  obtain ⟨R,hR,hProfile⟩ := exists_randomSourceProfile_bounds_of_classical_rank_brackets
    (by linarith only [hB] : 1 ≤ B) (freeBridgePaperCoarsePositionConstant_ge hB)
  obtain ⟨Kpath,hKpath,Cpath,cpath,hCpath,hcpath,hPath⟩ :=
    exists_freeBridgePaperCoarsePosition_cutoff hB hDpoly
  obtain ⟨Krank,hKrank⟩ := eventually_atTop.mp (eventually_dyson_logSix_rank_failure_le (2*Cmoment))
  have hLogAt : Tendsto (fun k : ℕ => Real.log (k:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨Kshift,hKshift⟩ := eventually_atTop.mp
    ((eventually_two_mul_profileRankShift_le hDpoly).and
      ((eventually_logSixthRankCost_le_one hDpoly).and (hLogAt.eventually_ge_atTop 1)))
  let K := max Kpath (max Krank Kshift)
  let F := Cpath+1
  let c := min cpath 1
  refine ⟨R,hR,K,hKpath.trans (le_max_left _ _),F,c,by dsimp only [F]; positivity,
    lt_min hcpath (by norm_num),?_⟩
  intro k hk m hkm hPoly L hL hLn hAspect Dheight hDheight scale x y hx hy
    hEndpoints hSourceEndpoints τ hτ hτ' hτLower hτUpper hMass hTime μ hMean hVar
  have hkPath : Kpath ≤ k := (le_max_left _ _).trans hk
  have hkRank : Krank ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hkShift : Kshift ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  have hkP : 0 < k := by omega
  have hkReal : 0 < (k:ℝ) := Nat.cast_pos.mpr hkP
  have hScale : 0 < scale := Real.rpow_pos_of_pos hkReal _
  have hScaleSq : scale^2=(k:ℝ)⁻¹ := by
    dsimp only [scale]
    rw [← Real.rpow_natCast,← Real.rpow_mul hkReal.le]
    norm_num [Real.rpow_neg_one]
  let ℓ := Real.log ((m+2:ℕ):ℝ)
  let E := Cmoment*ℓ^2
  let padding := ⌊ℓ^6⌋₊
  let δ := ((m+2:ℕ):ℝ)^(-Dheight)
  let P := freeBridgeNormalizedCoarsePositionBand B (freeBridgeNormalizedCoarseUpperConstant B) k m
  have hPathBound := hPath k hkPath m hkm hPoly hx hy hEndpoints
  obtain ⟨A,G,hA,hG,hMono,hSource,hPosition,hBand,hBad⟩ :=
    exists_freeOrderedBridge_path_profile_goodEvent_of_count_control
      (m:=m+1) (δ:=δ) (E:=E) (V:=E) (by omega) hkP hx hy hτ hτ' hScale hTime
      (fun i => (hSourceEndpoints i).1) (fun i => (hSourceEndpoints i).2)
      (isClosed_freeBridgeNormalizedCoarsePositionBand _ _ _ _).measurableSet hPathBound padding
      (Real.rpow_nonneg (by positivity) _)
      (by simpa only [Nat.add_assoc,hScaleSq,E,ℓ] using hMean)
      (by simpa only [Nat.add_assoc,hScaleSq,E,ℓ] using hVar)
  let ν (p : Block (m+1)) := semicircleFreeConvolutionMeasure
    ((((m+2:ℕ):ℝ)/(k:ℝ)).toNNReal • (dysonEmpiricalLaw (A p) : Measure ℝ))
    (smul_dysonEmpiricalLaw_ne_zero (A p) hMass) hTime
  let ρ := randomEmpiricalConvolutionProfile A hMass hTime
  have hShift := hKshift k hkShift
  have hPK : 2*padding ≤ k := hShift.1.2 (m+2) hkm hPoly
  have hPN : 2*padding ≤ m+2 := hPK.trans hkm
  have hRankCost : ((padding:ℝ)+2)/(k:ℝ) ≤ 1 := hShift.2.1.2 (m+2) hkm hPoly
  have hLog : 1 ≤ ℓ := hShift.2.2.trans (Real.log_le_log hkReal (by exact_mod_cast hkm))
  have hδ : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ m+2 by omega))
    (by linarith only [hDheight])
  have hPositions : ∀ p ∈ G,∀ i : Fin (m+2),
      -freeBridgeNormalizedCoarseUpperConstant B-2*B*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ) ≤ scale*p i τ ∧
      scale*p i τ ≤ freeBridgeNormalizedCoarseUpperConstant B-B⁻¹*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ) :=
    fun p hp i => hPosition p hp i τ
  have hFields := hProfile (by omega : 0 < m+2) hkP (by omega) hPN A hMass hTime
    hL hτLower hτUpper hδ rfl hAspect hRankCost G (fun p i => scale*p i τ)
    hSource hPositions hBand
  have hRank : 2*((m+2:ℕ):ℝ)*Real.exp (E+E-(padding:ℝ)-1/2) ≤ Real.exp (-ℓ^2) := by
    have h := hKrank (m+2) (hkRank.trans hkm)
    have hSum : E+E=2*Cmoment*ℓ^2 := by dsimp only [E]; ring
    simpa only [hSum,ℓ,padding] using h
  have hPathExp : Cpath*Real.exp (-cpath*ℓ^2) ≤ Cpath*Real.exp (-c*ℓ^2) := by
    apply mul_le_mul_of_nonneg_left _ hCpath.le
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right (min_le_left cpath 1) (sq_nonneg ℓ)]
  have hRankExp : Real.exp (-ℓ^2) ≤ Real.exp (-c*ℓ^2) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right (min_le_right cpath 1) (sq_nonneg ℓ)]
  have hSumExp : Cpath*Real.exp (-cpath*ℓ^2)+2*((m+2:ℕ):ℝ)*Real.exp (E+E-(padding:ℝ)-1/2) ≤
      F*Real.exp (-c*ℓ^2) := by
    dsimp only [F]
    nlinarith only [hPathExp,hRank.trans hRankExp]
  have hBad' : freeOrderedBridgeMeasure x y Gᶜ ≤ ENNReal.ofReal (F*Real.exp (-c*ℓ^2)) := by
    apply hBad.trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Nat.add_assoc,ℓ] using hSumExp)
  refine ⟨A,G,hA,hG,hMono,measurable_randomSourceConvolutionMeasure A hA hMass hTime,
    measurable_randomEmpiricalConvolutionProfile A hA hMass hTime,?_,hSource,hBand,?_,hBad'⟩
  · intro p
    have hI := integrable_randomEmpiricalConvolutionProfile A hMass hTime p
    have hEq : ν p=volume.withDensity (fun q => ENNReal.ofReal (ρ p q)) :=
      (randomEmpiricalConvolutionProfile_measure_eq A hMass hTime p).symm
    have hFinite : IsFiniteMeasure (ν p) := by
      rw [hEq]
      exact isFiniteMeasure_withDensity_ofReal hI.hasFiniteIntegral
    refine ⟨hI,hEq,hFinite,?_,randomEmpiricalConvolutionProfile_nonneg A hMass hTime p⟩
    have hUniv : ν p univ=ENNReal.ofReal (((m+2:ℕ):ℝ)/(k:ℝ)) := by
      rw [hEq]
      exact randomEmpiricalConvolutionProfile_measure_univ A hMass hTime p
    change (ν p univ).toReal=((m+2:ℕ):ℝ)/(k:ℝ)
    rw [hUniv,ENNReal.toReal_ofReal hMass.le]
  · intro p hp
    have h := hFields p hp
    refine ⟨h.1,fun q => (h.2.2.1 q).2,h.2.2.2.1,?_,?_⟩
    · intro q hq
      rw [randomSourceConvolution_tail_eq_profile_integral A hMass hTime]
      exact h.2.2.2.2.1 q hq
    · rw [randomSourceConvolution_tail_eq_profile_integral A hMass hTime]
      have hFloor : (padding:ℝ) ≤ ℓ^6 := Nat.floor_le (by positivity)
      have hPow : 1 ≤ ℓ^6 := one_le_pow₀ hLog
      have hNumerator : (padding:ℝ)+1/2 ≤ R*ℓ^6 := by
        have hScaled := mul_le_mul_of_nonneg_right hR (pow_nonneg (zero_le_one.trans hLog) 6)
        linarith only [hFloor,hPow,hScaled]
      exact h.2.2.2.2.2.trans (by
        simpa only [div_mul_eq_mul_div] using div_le_div_of_nonneg_right hNumerator hkReal.le)

/-- The paper's nonpositive top endpoints and original lower endpoint
profile imply the source interval; no separate support premise is needed. -/
theorem exists_freeBridgeProposition112_of_count_moments_and_endpoint_top
    {Dpoly B Cmoment : ℝ} (hDpoly : 0 < Dpoly) (hB : 5 ≤ B) (_hCmoment : 0 ≤ Cmoment) :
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
      (scale*x 0 ≤ 0 ∧ scale*y 0 ≤ 0) →
      ∀ (τ : UnitTime) (hτ : 0 < (τ:ℝ)) (hτ' : (τ:ℝ) < 1),
      B⁻¹ ≤ (τ:ℝ)*(1-(τ:ℝ)) → (τ:ℝ)*(1-(τ:ℝ)) ≤ B →
      let hMass : 0 < ((m+2:ℕ):ℝ)/(k:ℝ) :=
        div_pos (by positivity) (by exact_mod_cast (show 0 < k by omega))
      let hTime := mul_pos hτ (sub_pos.mpr hτ')
      let μ (v : closedChamber (m+2)) := semicircleFreeConvolutionMeasure
        ((((m+2:ℕ):ℝ)/(k:ℝ)).toNNReal • (dysonEmpiricalLaw v.val : Measure ℝ))
        (smul_dysonEmpiricalLaw_ne_zero v.val hMass) hTime
      (∀ v : closedChamber (m+2),(∀ i,v.val i ∈ Icc (-4*B*L) 0) → ∀ s : ℝ,
        |closedDysonCountMean ((k:ℝ)⁻¹*((τ:ℝ)*(1-(τ:ℝ)))) v s-(k:ℝ)*(μ v).real (Ici s)| ≤
          Cmoment*Real.log ((m+2:ℕ):ℝ)^2) →
      (∀ v : closedChamber (m+2),(∀ i,v.val i ∈ Icc (-4*B*L) 0) → ∀ s : ℝ,
        closedDysonCountVariance ((k:ℝ)⁻¹*((τ:ℝ)*(1-(τ:ℝ)))) v s ≤
          Cmoment*Real.log ((m+2:ℕ):ℝ)^2) →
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
  obtain ⟨R,hR,K,hK,F,c,hF,hc,hMain⟩ :=
    exists_freeBridgeProposition112_of_count_moments hDpoly hB _hCmoment
  refine ⟨R,hR,K,hK,F,c,hF,hc,?_⟩
  intro k hk m hkm hPoly L hL hLn hAspect Dheight hDheight scale x y hx hy
    hEndpoints hTop τ hτ hτ' hτLower hτUpper hMass hTime μ hMean hVar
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
