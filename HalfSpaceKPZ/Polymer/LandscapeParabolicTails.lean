module

public import HalfSpaceKPZ.Polymer.LandscapeParabolicShear
public import HalfSpaceKPZ.Polymer.LandscapeCompactBoxModulus

/-! # Uniform parabolic-height tails on compact endpoint boxes -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The parabolically corrected point-height tails depend on an upper
bound on duration and are uniform in both spatial endpoints and location
of the time interval. -/
theorem exists_landscapeParabolicSHEHeight_point_exp_tail_of_crossoverLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) (hLaw : FullSHEAiryCrossoverLaw Z) {d₀ : ℝ}
    (hd₀ : 0 < d₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {T : ℝ} (hT : 0 < T) (e : SHEEndpointDomain univ),
      let d := e.val.2.2-e.val.1.2
      d ≤ d₀ → 4 ≤ (T*d/2)^(1/3:ℝ) → ∀ R : ℝ, 0 ≤ R →
      whiteNoiseLaw {ω | R < |landscapeParabolicSHEHeight Z hT e ω|} ≤
        ENNReal.ofReal (C*exp (-c*R)) := by
  obtain ⟨C,c,hC,hc,hTail⟩ := exists_fullSHE_origin_height_exp_tails_of_crossoverLaw Z mZ hLaw
  let γ := (2:ℝ)^(1/3:ℝ)
  let V := γ*d₀^(1/3:ℝ)
  have hV : 0 < V := by unfold V γ; positivity
  refine ⟨C,c/V,hC,div_pos hc hV,?_⟩
  intro T hT e d hd₁ hκ R hR
  rcases e with ⟨⟨⟨x,s⟩,⟨y,t⟩⟩,hx,hy,hst⟩
  let e : SHEEndpointDomain univ := ⟨((x,s),(y,t)),hx,hy,hst⟩
  let e₀ : SHEEndpointDomain univ := ⟨((0,s),(0,t)),mem_univ _,mem_univ _,hst⟩
  let v := (y-x)/d
  let r := x-v*s
  let D := T*d
  let S := D^(1/3:ℝ)
  let β := landscapeSHEInverseTemperature T
  let L := S/β
  have hd : 0 < d := sub_pos.mpr hst
  have hD : 0 < D := mul_pos hT hd
  have hL : 0 < L := div_pos (rpow_pos_of_pos hD _) (landscapeSHEInverseTemperature_pos hT)
  have hLV : L ≤ V := by
    have hE : L = γ*d^(1/3:ℝ) := by
      unfold L S D
      rw [mul_rpow hT.le hd.le]
      change _/(T^(1/3:ℝ)/γ) = _
      field_simp [(rpow_pos_of_pos hT (1/3:ℝ)).ne']
    rw [hE]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow hd.le hd₁ (by norm_num))
      (rpow_nonneg (by norm_num) _)
  obtain ⟨η,hη,hηE⟩ := exists_measurePreserving_landscapeParabolicSHEHeight_shear Z hT v r
  obtain ⟨ψ,hψ,hψE⟩ := exists_measurePreserving_landscapeSHE_spatial_recenter Z hT 0 s t hst
  have hE : spatialAffineSHEEndpoint 1 v r e₀ = e := by
    have hx' : v*s+r = x := by unfold r; ring
    have hy' : v*t+r = y := by unfold r v d; field_simp [(sub_pos.mpr hst).ne']; ring
    apply Subtype.ext
    simp [e₀,e,spatialAffineSHEEndpoint,spatialAffineOnTime,hx',hy']
  let H := fullSHEFixedTimeSpatialHeight hD Z
  have hEq : ∀ᵐ ω ∂whiteNoiseLaw,
      landscapeParabolicSHEHeight Z hT e (η (ψ ω)) = L*H 0 ω := by
    filter_upwards [hψ.quasiMeasurePreserving.ae hηE,hψE] with ω hω hω'
    have h := hω e₀
    rw [hE] at h
    have he : landscapeParabolicCost e₀ = 0 := by simp [landscapeParabolicCost,e₀]
    rw [h,landscapeParabolicSHEHeight,he,add_zero]
    simpa only [mul_zero,zero_div,zero_add] using hω' 0
  let A := {ω | R < |landscapeParabolicSHEHeight Z hT e ω|}
  have mA : MeasurableSet A := by
    have hm : Measurable (landscapeSHEHeight Z hT e) := by
      unfold landscapeSHEHeight
      exact (((mZ.comp (measurable_const.prodMk measurable_id)).log).add_const _).div_const _
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (hm.add_const _))
  have hInc : ∀ᵐ ω ∂whiteNoiseLaw, ω ∈ (η ∘ ψ) ⁻¹' A → R/V < |H 0 ω| := by
    filter_upwards [hEq] with ω hω hIn
    change R < |landscapeParabolicSHEHeight Z hT e (η (ψ ω))| at hIn
    rw [hω,abs_mul,abs_of_pos hL] at hIn
    exact (div_lt_iff₀ hV).2 (hIn.trans_le (mul_le_mul_of_nonneg_right hLV (abs_nonneg _))
      |>.trans_eq (mul_comm _ _))
  have hOrigin := hTail D hD hκ (R/V) (div_nonneg hR hV.le)
  change whiteNoiseLaw A ≤ _
  rw [← (hη.comp hψ).measure_preimage mA.nullMeasurableSet]
  refine (measure_mono_ae (t := {ω | R/V < |H 0 ω|}) hInc).trans ?_
  refine (show whiteNoiseLaw {ω | R/V < |H 0 ω|} ≤ ENNReal.ofReal (C*exp (-c*(R/V))) by
    simpa only [H,fullSHEFixedTimeSpatialHeight,mul_zero] using hOrigin).trans_eq ?_
  rw [show -c*(R/V) = -(c/V)*R by ring]


/-- A compact time-separated box has exponential tails for its whole
parabolically corrected height, uniformly in sufficiently large scales. -/
theorem exists_landscapeParabolicSHEHeight_box_exp_tail_of_crossoverLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) (hLaw : FullSHEAiryCrossoverLaw Z)
    (a w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hsep : a 1+w 1 < a 3) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ᶠ n : ℕ in atTop, ∀ {T : ℝ} (hT : 0 < T), 1 ≤ T →
      4 ≤ (T*(a 3-(a 1+w 1))/2)^(1/3:ℝ) →
      whiteNoiseLaw {ω | ∃ u : UnitCube (Fin 4), B*((n:ℝ)+1) <
        |landscapeParabolicSHEHeight Z hT (landscapeEndpointBox a w hw hsep u) ω|} ≤
        C*(1/2:ℝ≥0∞)^n := by
  let P := landscapeEndpointBox a w hw hsep
  let dlo := a 3-(a 1+w 1)
  let dhi := a 3+w 3-a 1
  have hlo : 0 < dlo := sub_pos.mpr hsep
  have hhi : 0 < dhi := by unfold dhi dlo at *; linarith [(hw 1).1,(hw 3).1]
  obtain ⟨C,c,hC,hc,hPoint⟩ := exists_landscapeParabolicSHEHeight_point_exp_tail_of_crossoverLaw
    Z mZ hLaw hhi
  obtain ⟨M,hM,D,hD,hMod⟩ := exists_landscapeSHE_compactBox_modulus_of_crossoverLaw Z mZ hLaw a w hw hsep
  have hP : Continuous P := by
    let F (i : Fin 4) (u : UnitCube (Fin 4)) := a i+w i*(u i:ℝ)
    have h (i : Fin 4) : Continuous (F i) :=
      continuous_const.add (continuous_const.mul (continuous_subtypeVal.comp (continuous_apply i)))
    exact ((h 0).prodMk (h 1) |>.prodMk ((h 2).prodMk (h 3))).subtype_mk _
  obtain ⟨K,hK⟩ : BddAbove (range (fun u => |landscapeParabolicCost (P u)|)) :=
    (isCompact_range (continuous_landscapeParabolicCost.comp hP).abs).bddAbove
  have hK₀ : 0 ≤ K := by
    let u₀ : UnitCube (Fin 4) := fun _ => ⟨0,by simp⟩
    exact (abs_nonneg (landscapeParabolicCost (P u₀))).trans (hK (mem_range_self u₀))
  let B := 32/c+1+2*K
  let E := ENNReal.ofReal (16*C)
  refine ⟨B,by unfold B; positivity,D+E,ENNReal.add_ne_top.mpr ⟨hD,ENNReal.ofReal_ne_top⟩,?_⟩
  have hLim : Tendsto (fun n : ℕ => M/(((2:ℝ)^n)^(1/16:ℝ))) atTop (𝓝 0) := by
    have hA : Tendsto (fun n : ℕ => ((2:ℝ)^n)^(1/16:ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16)).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hA).const_mul M
  filter_upwards [hMod,hLim.eventually_lt_const zero_lt_one] with n hn hN
  intro T hT hT₁ hκ
  let H (u : UnitCube (Fin 4)) := landscapeSHEHeight Z hT (P u)
  let F (u : UnitCube (Fin 4)) := landscapeParabolicSHEHeight Z hT (P u)
  let A := {ω | ∃ u v : UnitCube (Fin 4), (∀ j, |(u j:ℝ)-(v j:ℝ)| ≤ 1/(2:ℝ)^n) ∧
    M/(((2:ℝ)^n)^(1/16:ℝ)) < |H u ω-H v ω|}
  let R := (32/c)*(n:ℝ)
  let G (i : DyadicCubeGrid (Fin 4) n) := {ω | R < |F (dyadicCubePoint n i) ω|}
  have hA : whiteNoiseLaw A ≤ D*(1/2:ℝ≥0∞)^n := hn hT hT₁ hκ
  have hG (i : DyadicCubeGrid (Fin 4) n) : whiteNoiseLaw (G i) ≤ ENNReal.ofReal (C*(1/32:ℝ)^n) := by
    let u := dyadicCubePoint n i
    let d := (P u).val.2.2-(P u).val.1.2
    have hd₁ : dlo ≤ d := by
      have h₁ := mul_le_mul_of_nonneg_left (u 1).property.2 (hw 1).1
      have h₃ := mul_nonneg (hw 3).1 (u 3).property.1
      change a 3-(a 1+w 1) ≤ a 3+w 3*(u 3:ℝ)-(a 1+w 1*(u 1:ℝ))
      linarith
    have hd₂ : d ≤ dhi := by
      have h₁ := mul_nonneg (hw 1).1 (u 1).property.1
      have h₃ := mul_le_mul_of_nonneg_left (u 3).property.2 (hw 3).1
      change a 3+w 3*(u 3:ℝ)-(a 1+w 1*(u 1:ℝ)) ≤ a 3+w 3-a 1
      linarith
    have hκ' : 4 ≤ (T*d/2)^(1/3:ℝ) := hκ.trans
      (rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd₁ hT.le) (by norm_num))
        (by norm_num))
    refine (hPoint hT (P u) hd₂ hκ' R (by unfold R; positivity)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have he : -c*R = (n:ℝ)*(-32) := by unfold R; field_simp [hc.ne']
    rw [he,exp_natCast_mul]
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply pow_le_pow_left₀ (exp_nonneg _)
    rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
    norm_num
    linarith [add_one_le_exp (32:ℝ)]
  have hUB : whiteNoiseLaw {ω | ∃ u : UnitCube (Fin 4), B*((n:ℝ)+1) < |F u ω|} ≤
      whiteNoiseLaw (A ∪ ⋃ i, G i) := by
    apply measure_mono
    rintro ω ⟨u,hu⟩
    by_contra hn
    obtain ⟨i,hi⟩ := exists_dyadicCubePoint_close n u
    let v := dyadicCubePoint n i
    have hA' : |H u ω-H v ω| ≤ M/(((2:ℝ)^n)^(1/16:ℝ)) :=
      le_of_not_gt fun h => hn (Or.inl ⟨u,v,hi,h⟩)
    have hG' : |F v ω| ≤ R := le_of_not_gt fun h => hn (Or.inr (mem_iUnion.mpr ⟨i,h⟩))
    have ht : |F u ω-F v ω| ≤ 1+2*K := by
      change |H u ω+landscapeParabolicCost (P u)-(H v ω+landscapeParabolicCost (P v))| ≤ _
      rw [add_sub_add_comm]
      have hCost := (abs_sub _ _).trans (add_le_add
        (hK (mem_range_self u)) (hK (mem_range_self v)))
      exact (abs_add_le _ _).trans ((add_le_add (hA'.trans hN.le) hCost).trans_eq (by ring))
    have hu' := (abs_sub_le (F u ω) (F v ω) 0).trans (by
      simp only [sub_zero]; exact add_le_add ht hG')
    simp only [sub_zero] at hu'
    change B*((n:ℝ)+1) < |F u ω| at hu
    dsimp only [B,R] at hu hu'
    have hnn : (0:ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith [mul_nonneg hK₀ hnn,div_nonneg (show (0:ℝ)≤32 by norm_num) hc.le]
  have hGrid : whiteNoiseLaw (⋃ i, G i) ≤ E*(1/2:ℝ≥0∞)^n := by
    refine (measure_iUnion_le G).trans ((tsum_le_tsum hG).trans ?_)
    have hCrd : Fintype.card (DyadicCubeGrid (Fin 4) n) ≤ 16*2^(4*n) := by
      change Fintype.card (Fin 4 → Fin (2^n+1)) ≤ _
      simp only [Fintype.card_fun,Fintype.card_fin]
      have h : 2^n+1 ≤ 2*2^n := by
        have h' : 0 < (2:ℕ)^n := by positivity
        omega
      calc
        _ ≤ (2*2^n)^4 := Nat.pow_le_pow_left h _
        _ = _ := by rw [mul_pow,← pow_mul,Nat.mul_comm n 4]; norm_num
    rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hCard : (Fintype.card (DyadicCubeGrid (Fin 4) n):ℝ≥0∞) ≤ 16*2^(4*n) := by
      exact_mod_cast hCrd
    refine (mul_le_mul hCard le_rfl bot_le bot_le).trans_eq ?_
    unfold E
    rw [ENNReal.ofReal_mul (show (0:ℝ) ≤ 16 by norm_num),ENNReal.ofReal_ofNat,
      ENNReal.ofReal_mul hC.le,ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤1/32),
      ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat,pow_mul]
    have he : (2:ℝ≥0∞)^4*(1/32) = 1/2 := by
      calc
        _ = ENNReal.ofReal ((2:ℝ)^4*(1/32)) := by
          rw [ENNReal.ofReal_mul (by positivity : (0:ℝ)≤2^4),ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2),
            ENNReal.ofReal_ofNat,ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
        _ = _ := by
          rw [show (2:ℝ)^4*(1/32) = 1/2 by norm_num,ENNReal.ofReal_div_of_pos (by norm_num),
            ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
    calc
      _ = (16*ENNReal.ofReal C)*(((2:ℝ≥0∞)^4)*(1/32))^n := by rw [mul_pow]; ac_rfl
      _ = _ := by rw [he]
  exact (hUB.trans (measure_union_le _ _)).trans ((add_le_add hA hGrid).trans_eq (add_mul _ _ _).symm)

end HalfSpaceKPZ.Polymer
