module

public import HalfSpaceKPZ.Polymer.LandscapeCutTightness
public import HalfSpaceKPZ.Polymer.LandscapeSHEComposition

/-! # Quantitative concentration at a short terminal cut -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Uniform centered diagonal kernel tails at large positive durations. -/
theorem exists_diagonal_endpoint_exp_tails
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) (hLaw : FullSHEAiryCrossoverLaw Z) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (x s t : ℝ) (_hst : s < t),
      4 ≤ ((t-s)/2)^(1/3:ℝ) → ∀ z : ℝ, 0 ≤ z →
      let Q (ω : NoiseTests → ℝ) := quenchedSpaceTimeKernel Z ω (x,s) (x,t)
      whiteNoiseLaw {ω | Q ω < ENNReal.ofReal (exp (-(t-s)/24-z*(t-s)^(1/3:ℝ)))} +
        whiteNoiseLaw {ω | ENNReal.ofReal (exp (-(t-s)/24+z*(t-s)^(1/3:ℝ))) < Q ω} ≤
          ENNReal.ofReal (C*exp (-c*z)) := by
  obtain ⟨C,c,hC,hc,hTail⟩ := exists_fullSHE_origin_height_exp_tails_of_crossoverLaw Z mZ hLaw
  refine ⟨2*C,c,by positivity,hc,?_⟩
  intro x s t hst hκ z hz Q
  let D := t-s
  let S := D^(1/3:ℝ)
  let e : SHEEndpointDomain univ := ⟨((x,s),(x,t)),mem_univ _,mem_univ _,hst⟩
  let e₀ : SHEEndpointDomain univ := ⟨((0,0),(0,D)),mem_univ _,mem_univ _,sub_pos.mpr hst⟩
  let X (ω : NoiseTests → ℝ) := Z.kernel e₀ ω
  let J (ω : NoiseTests → ℝ) := ENNReal.ofReal (X ω)
  have hS : 0 < S := Real.rpow_pos_of_pos (sub_pos.mpr hst) _
  have hQ : Q = ENNReal.ofReal ∘ Z.kernel e := by
    funext ω
    simp [Q,e,quenchedSpaceTimeKernel,hst]
  have mK (a : SHEEndpointDomain univ) : Measurable (Z.kernel a) :=
    mZ.comp (measurable_const.prodMk measurable_id)
  have mQ : Measurable Q := hQ ▸ ENNReal.measurable_ofReal.comp (mK e)
  have mJ : Measurable J := (mK e₀).ennreal_ofReal
  have hMap : whiteNoiseLaw.map Q = whiteNoiseLaw.map J := by
    rw [hQ,show J = ENNReal.ofReal ∘ Z.kernel e₀ from rfl,← Measure.map_map ENNReal.measurable_ofReal (mK e),
      ← Measure.map_map ENNReal.measurable_ofReal (mK e₀),
      map_full_diagonal_eq_origin_duration Z mZ x hst]
  have hset (A : Set ℝ≥0∞) (hA : MeasurableSet A) :
      whiteNoiseLaw (Q ⁻¹' A) = whiteNoiseLaw (J ⁻¹' A) := by
    rw [← Measure.map_apply mQ hA,hMap,Measure.map_apply mJ hA]
  let E := {ω | z < |(Real.log (X ω)+D/24)/S|}
  let L := ENNReal.ofReal (exp (-D/24-z*S))
  let U := ENNReal.ofReal (exp (-D/24+z*S))
  have hL : whiteNoiseLaw (J ⁻¹' Iio L) ≤ whiteNoiseLaw E := by
    apply measure_mono_ae
    filter_upwards [Z.ae_pos_full] with ω hp hω
    have hx : 0 < X ω := hp e₀
    change ENNReal.ofReal (X ω) < ENNReal.ofReal (exp (-D/24-z*S)) at hω
    rw [ENNReal.ofReal_lt_ofReal_iff (exp_pos _),← Real.log_lt_log_iff hx (exp_pos _),Real.log_exp] at hω
    change z < |(Real.log (X ω)+D/24)/S|
    apply lt_abs.mpr
    right
    rw [lt_neg,div_lt_iff₀ hS]
    linarith
  have hU : whiteNoiseLaw (J ⁻¹' Ioi U) ≤ whiteNoiseLaw E := by
    apply measure_mono_ae
    filter_upwards [Z.ae_pos_full] with ω hp hω
    have hx : 0 < X ω := hp e₀
    change ENNReal.ofReal (exp (-D/24+z*S)) < ENNReal.ofReal (X ω) at hω
    rw [ENNReal.ofReal_lt_ofReal_iff hx,← Real.log_lt_log_iff (exp_pos _) hx,Real.log_exp] at hω
    change z < |(Real.log (X ω)+D/24)/S|
    apply lt_abs.mpr
    left
    rw [lt_div_iff₀ hS]
    linarith
  change whiteNoiseLaw (Q ⁻¹' Iio L)+whiteNoiseLaw (Q ⁻¹' Ioi U) ≤ _
  rw [hset _ measurableSet_Iio,hset _ measurableSet_Ioi]
  have hE := hTail D (sub_pos.mpr hst) hκ z hz
  refine (add_le_add (hL.trans hE) (hU.trans hE)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ C*exp (-c*z)) (by positivity)]
  congr 1
  ring

private theorem ae_quenchedBridge_terminal
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) {a b : SpaceTime} (hab : a.2 < b.2)
    (P : Kernel (NoiseTests → ℝ) C(Icc a.2 b.2,ℝ))
    (hP : (bridgeWeightedNoise Z a b).bind P =
      heatBridgeSpaceTimeKernel a b • brownianClosedBridgeLaw a b) :
    ∀ᵐ f ∂whiteNoiseLaw.bind P, f ⟨b.2,hab.le,le_rfl⟩ = b.1 := by
  let t : Icc a.2 b.2 := ⟨b.2,hab.le,le_rfl⟩
  have hm : MeasurableSet {f : C(Icc a.2 b.2,ℝ) | f t = b.1} :=
    measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const
  have hb : ∀ᵐ f ∂brownianClosedBridgeLaw a b, f t = b.1 := by
    rw [brownianClosedBridgeLaw,ae_map_iff (measurable_brownianClosedBridge a b).aemeasurable hm]
    apply ae_of_all
    intro p
    change brownianBridgePath (b.2-a.2).toNNReal a.1 b.1 p (b.2-a.2).toNNReal = b.1
    have h : ((b.2-a.2).toNNReal : ℝ) ≠ 0 := by
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr hab.le)]
      exact (sub_pos.mpr hab).ne'
    simp only [brownianBridgePath,ContinuousMap.coe_mk,bridge,centeredBridge,div_self h,
      one_mul,sub_self,zero_add,add_sub_cancel]
  have hw : ∀ᵐ f ∂(bridgeWeightedNoise Z a b).bind P, f t = b.1 := by
    rw [hP]
    exact Measure.ae_smul_measure hb _
  have ha : ∀ᵐ ω ∂whiteNoiseLaw, ∀ᵐ f ∂P ω, f t = b.1 :=
    (ae_bridgeWeightedNoise_iff Z mZ hab _).mp (Measure.ae_ae_of_ae_bind P.aemeasurable hw)
  rw [ae_iff]
  change (whiteNoiseLaw.bind P) {f | f t = b.1}ᶜ = 0
  rw [Measure.bind_apply hm.compl P.aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  exact ha.mono fun ω hω => ae_iff.mp hω

private theorem twoCut_skeleton
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (x s t : ℝ)
    (P : Kernel (NoiseTests → ℝ) C(Icc s t,ℝ))
    (hP : ∀ {n : ℕ} (τ : Fin n → Ioo s t), StrictMono τ → ∀ᵐ ω ∂whiteNoiseLaw,
      (P ω).map (fun f i ↦ f (bridgeInteriorTime (τ i))) =
        quenchedBridgeSkeletonLaw Z ω (x,s) (x,t) (Subtype.val ∘ τ))
    (a b : Ioo s t) (hab : a < b) : ∀ᵐ ω ∂whiteNoiseLaw,
      (P ω).map (fun f i ↦ f (bridgeInteriorTime ((![a,b] : Fin 2 → Ioo s t) i))) =
        quenchedBridgeSkeletonLaw Z ω (x,s) (x,t) ![a.val,b.val] := by
  let τ : Fin 2 → Ioo s t := ![a,b]
  have hτ : StrictMono τ := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact hab
  have he : Subtype.val ∘ τ = ![a.val,b.val] := by
    funext i
    fin_cases i <;> rfl
  simpa only [he,τ] using hP τ hτ

private theorem measure_diagonalCutMassRatio_lt_one_sub_of_exp_tails
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (x s r t : ℝ) (hsr : s < r) (hrt : r < t) {C c R η : ℝ} (hC : 0 < C) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hR : 0 < R) (hS : 1 ≤ (t-s)^(1/3:ℝ))
    (hTail : ∀ z : ℝ, 0 ≤ z →
      let Q (ω : NoiseTests → ℝ) := quenchedSpaceTimeKernel Z ω (x,s) (x,t)
      whiteNoiseLaw {ω | Q ω < ENNReal.ofReal (exp (-(t-s)/24-z*(t-s)^(1/3:ℝ)))} +
        whiteNoiseLaw {ω | ENNReal.ofReal (exp (-(t-s)/24+z*(t-s)^(1/3:ℝ))) < Q ω} ≤
          ENNReal.ofReal (C*exp (-c*z))) :
    whiteNoiseLaw {ω | fullSHECutMassRatio Z (x,s) (x,t) r hsr hrt (Icc (x-R) (x+R)) ω < 1-η} ≤
      ENNReal.ofReal (2*(C+1)*exp (-(min (c/8) (1/4))*(R^2/((t-r)*(t-s)^(1/3:ℝ))))/η) := by
  have hst := hsr.trans hrt
  obtain ⟨P,hPmarkov,hWeighted,hSkel⟩ := exists_quenchedContinuousBridge Z mZ (x,s) (x,t) hst
  let _ := hPmarkov
  let τ : Ioo s t := ⟨r,hsr,hrt⟩
  let u := bridgeInteriorTime τ
  let v : Icc s t := ⟨t,hst.le,le_rfl⟩
  let W := Icc (x-R) (x+R)
  let B : Set C(Icc s t,ℝ) := {f | f u ∈ W}
  have mB : MeasurableSet B := measurableSet_Icc.preimage (ContinuousMap.measurable_eval _)
  have hP₁ : ∀ᵐ ω ∂whiteNoiseLaw, (P ω).map (fun f (_ : Fin 1) => f u) =
      quenchedBridgeSkeletonLaw Z ω (x,s) (x,t) (fun _ : Fin 1 => r) := by
    apply hSkel (fun _ : Fin 1 => τ)
    intro i j hij
    rw [Subsingleton.elim j i] at hij
    exact (lt_irrefl _ hij).elim
  have hMass := ae_quenchedContinuousBridge_oneCut_massRatio Z τ P hP₁ (S := W) measurableSet_Icc
  let q : ℝ≥0∞ := ENNReal.ofReal η
  have hq : q ≠ 0 := (ENNReal.ofReal_pos.mpr hη).ne'
  have hq' : ENNReal.ofReal (1-η) = 1-q := by
    unfold q
    rw [ENNReal.ofReal_sub 1 hη.le,ENNReal.ofReal_one]
  have hBad : whiteNoiseLaw {ω | fullSHECutMassRatio Z (x,s) (x,t) r hsr hrt W ω < 1-η} ≤
      (whiteNoiseLaw.bind P) Bᶜ / q := by
    calc
      _ ≤ whiteNoiseLaw {ω | q ≤ P ω Bᶜ} := by
        apply measure_mono_ae
        filter_upwards [hMass] with ω hω hbad
        have hGood : P ω B ≤ 1-q := (hω.trans_le (ENNReal.ofReal_le_ofReal hbad.le)).trans_eq hq'
        change q ≤ P ω Bᶜ
        rw [prob_compl_eq_one_sub mB]
        calc
          q = ENNReal.ofReal (1-(1-η)) := by unfold q; congr 1; ring
          _ = 1-(1-q) := by rw [ENNReal.ofReal_sub 1 (sub_nonneg.mpr hη₁),ENNReal.ofReal_one,hq']
          _ ≤ 1-P ω B := tsub_le_tsub_left hGood _
      _ ≤ _ := by
        rw [Measure.bind_apply mB.compl P.aemeasurable]
        exact meas_ge_le_lintegral_div (P.measurable_coe mB.compl).aemeasurable hq ENNReal.ofReal_ne_top
  have hTerm := ae_quenchedBridge_terminal Z mZ (a := (x,s)) (b := (x,t)) hst P hWeighted
  have hB : (whiteNoiseLaw.bind P) Bᶜ ≤ (whiteNoiseLaw.bind P) {f | R < |f v-f u|} := by
    apply measure_mono_ae
    filter_upwards [hTerm] with f hf hNot
    change f v = x at hf
    change R < |f v-f u|
    rw [hf,abs_sub_comm]
    by_contra! h
    exact hNot ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩
  let d := t-r
  let S := (t-s)^(1/3:ℝ)
  let K := R^2/(d*S)
  let γ := R/d
  let z := K/8
  let m := min (c/8) (1/4)
  have hd : 0 < d := sub_pos.mpr hrt
  have hS₀ : 0 < S := zero_lt_one.trans_le hS
  have hK : 0 < K := by unfold K; positivity
  have hγ : 0 ≤ γ := div_nonneg hR.le hd.le
  have hz : 0 ≤ z := by unfold z; positivity
  let L := ENNReal.ofReal (exp (-(t-s)/24-z*S))
  let U := ENNReal.ofReal (exp (-(t-s)/24+z*S))
  have huv : u < v := hrt
  have hRatio : ENNReal.ofReal (exp (γ^2*d/2-γ*R))*U/L = ENNReal.ofReal (exp (-S*K/4)) := by
    unfold L U
    rw [← ENNReal.ofReal_mul (exp_nonneg _),← ENNReal.ofReal_div_of_pos (exp_pos _),
      ← exp_add,← exp_sub]
    congr 2
    unfold γ z K
    field_simp [hd.ne',hS₀.ne']
    ring
  have hSign (ε : ℝ) (hε : ε^2 = 1) :
      (whiteNoiseLaw.bind P) {f | R < ε*(f v-f u)} ≤ ENNReal.ofReal ((C+1)*exp (-m*K)) := by
    have hI := annealed_quenchedBridge_increment_le Z mZ x P u v huv
      (twoCut_skeleton Z x s t P hSkel) (R := R) hε hγ L U
    change _ ≤ _ + _ + ENNReal.ofReal (exp (γ^2*d/2-γ*R))*U/L at hI
    rw [hRatio] at hI
    refine hI.trans ((add_le_add (hTail z hz) (le_refl _)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ C*exp (-c*z)) (exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hm₁ : -c*z ≤ -m*K := by
      unfold z
      have hm : m ≤ c/8 := min_le_left _ _
      nlinarith [mul_le_mul_of_nonneg_right hm hK.le]
    have hm₂ : -S*K/4 ≤ -m*K := by
      have hm : m ≤ S/4 := (min_le_right _ _).trans (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hm hK.le]
    rw [add_mul,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hm₁) hC.le) (exp_le_exp.mpr hm₂)
  have hSplit : {f : C(Icc s t,ℝ) | R < |f v-f u|} =
      {f | R < (1:ℝ)*(f v-f u)} ∪ {f | R < (-1:ℝ)*(f v-f u)} := by
    ext f
    simp only [mem_ofPred_eq,mem_union,one_mul,neg_one_mul,lt_abs,lt_neg]
  have hFinal : (whiteNoiseLaw.bind P) Bᶜ ≤ ENNReal.ofReal (2*((C+1)*exp (-m*K))) := by
    refine hB.trans ?_
    rw [hSplit]
    refine (measure_union_le _ _).trans ((add_le_add (hSign 1 (by norm_num))
      (hSign (-1) (by norm_num))).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ (C+1)*exp (-m*K)) (by positivity)]
    congr 1
    ring
  refine hBad.trans ((ENNReal.div_le_div hFinal le_rfl).trans_eq ?_)
  rw [← ENNReal.ofReal_div_of_pos hη]
  congr 1
  ring

/-- The failure to retain a mass fraction of at least `1-η` is exponentially small in the squared cut radius divided
by the time to the terminal endpoint times the cube root of the full duration. The interval
is centered at the straight chord at the cut. -/
theorem exists_fullSHECutMassRatio_lt_one_sub_exp_bound_of_crossoverLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (x y s r t R η : ℝ) (hsr : s < r) (hrt : r < t),
      4 ≤ ((t-s)/2)^(1/3:ℝ) → 0 < R → 0 < η → η ≤ 1 →
      let d := x+(y-x)/(t-s)*(r-s)
      whiteNoiseLaw {ω | fullSHECutMassRatio Z (x,s) (y,t) r hsr hrt (Icc (d-R) (d+R)) ω < 1-η} ≤
        ENNReal.ofReal (C*exp (-c*(R^2/((t-r)*(t-s)^(1/3:ℝ))))/η) := by
  obtain ⟨C,c,hC,hc,hTail⟩ := exists_diagonal_endpoint_exp_tails Z mZ hLaw
  refine ⟨2*(C+1),min (c/8) (1/4),by positivity,lt_min (by positivity) (by norm_num),?_⟩
  intro x y s r t R η hsr hrt hκ hR hη hη₁ d
  have hD : 0 ≤ t-s := (sub_pos.mpr (hsr.trans hrt)).le
  have hS := Real.rpow_le_rpow (show 0 ≤ (t-s)/2 by positivity) (show (t-s)/2 ≤ t-s by linarith)
    (show 0 ≤ (1/3:ℝ) by norm_num)
  rw [measure_fullSHECutMassRatio_lt_eq_chord Z mZ x y s r t R (1-η) hsr hrt]
  exact measure_diagonalCutMassRatio_lt_one_sub_of_exp_tails Z mZ x s r t hsr hrt hC hη hη₁ hR
    (by linarith) (hTail x s t (hsr.trans hrt) hκ)


/-- The half-mass retention failure is exponentially small in the squared cut radius divided
by the time to the terminal endpoint times the cube root of the full duration. The interval
is centered at the straight chord at the cut. -/
theorem exists_fullSHECutMassRatio_lt_half_exp_bound_of_crossoverLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (x y s r t R : ℝ) (hsr : s < r) (hrt : r < t),
      4 ≤ ((t-s)/2)^(1/3:ℝ) → 0 < R →
      let d := x+(y-x)/(t-s)*(r-s)
      whiteNoiseLaw {ω | fullSHECutMassRatio Z (x,s) (y,t) r hsr hrt (Icc (d-R) (d+R)) ω < 1/2} ≤
        ENNReal.ofReal (C*exp (-c*(R^2/((t-r)*(t-s)^(1/3:ℝ))))) := by
  obtain ⟨C,c,hC,hc,hTail⟩ := exists_fullSHECutMassRatio_lt_one_sub_exp_bound_of_crossoverLaw Z mZ hLaw
  refine ⟨2*C,c,by positivity,hc,?_⟩
  intro x y s r t R hsr hrt hκ hR d
  have h := hTail x y s r t R (1/2) hsr hrt hκ hR (by norm_num) (by norm_num)
  simp only [show (1:ℝ)-1/2 = 1/2 by norm_num] at h
  refine h.trans_eq ?_
  congr 1
  ring

/-- In macroscopic coordinates the retention bound has no scale dependence apart from the
minimum full duration. In particular a radius `w` has exponent proportional to
`w² / ((t-r)*(t-s)^(1/3))`. -/
theorem exists_landscapeSHECutMassRatio_lt_one_sub_exp_bound_of_crossoverLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {T : ℝ} (hT : 0 < T) (x y s r t w η : ℝ)
      (hsr : s < r) (hrt : r < t), 4 ≤ (T*(t-s)/2)^(1/3:ℝ) → 0 < w → 0 < η → η ≤ 1 →
      let σ := landscapeSHESpatialScale T
      let d := x+(y-x)/(t-s)*(r-s)
      whiteNoiseLaw {ω | fullSHECutMassRatio Z (σ*x,T*s) (σ*y,T*t) (T*r)
        (mul_lt_mul_of_pos_left hsr hT) (mul_lt_mul_of_pos_left hrt hT)
        (Icc (σ*(d-w)) (σ*(d+w))) ω < 1-η} ≤
        ENNReal.ofReal (C*exp (-c*(w^2/((t-r)*(t-s)^(1/3:ℝ))))/η) := by
  obtain ⟨C,c,hC,hc,hTail⟩ := exists_fullSHECutMassRatio_lt_one_sub_exp_bound_of_crossoverLaw Z mZ hLaw
  let a : ℝ := 2^(1/3:ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos two_pos _
  refine ⟨C,c*a^2,hC,by positivity,?_⟩
  intro T hT x y s r t w η hsr hrt hκ hw hη hη₁ σ d
  have hσ : 0 < σ := landscapeSHESpatialScale_pos hT
  have hD : 0 < t-s := sub_pos.mpr (hsr.trans hrt)
  have hr : 0 < t-r := sub_pos.mpr hrt
  have hDur : T*t-T*s = T*(t-s) := by ring
  have hShort : T*t-T*r = T*(t-r) := by ring
  have hChord : σ*x+(σ*y-σ*x)/(T*t-T*s)*(T*r-T*s) = σ*d := by
    rw [hDur,show T*r-T*s = T*(r-s) by ring]
    unfold d
    field_simp [hT.ne',hD.ne']
  have hWindow : Icc (σ*d-σ*w) (σ*d+σ*w) = Icc (σ*(d-w)) (σ*(d+w)) := by
    rw [mul_add σ d w,mul_sub σ d w]
  have hRatio : (σ*w)^2/((T*t-T*r)*(T*t-T*s)^(1/3:ℝ)) =
      a^2*(w^2/((t-r)*(t-s)^(1/3:ℝ))) := by
    have hσsq : σ^2 = a^2*(T*T^(1/3:ℝ)) := by
      unfold σ landscapeSHESpatialScale a
      rw [mul_pow,← Real.rpow_mul_natCast hT.le,
        show (2/3:ℝ)*↑(2:ℕ) = 1+1/3 by norm_num,Real.rpow_add hT,Real.rpow_one]
    rw [hDur,hShort,Real.mul_rpow hT.le hD.le,mul_pow,hσsq]
    field_simp [hT.ne',hr.ne',(Real.rpow_pos_of_pos hT (1/3:ℝ)).ne',
      (Real.rpow_pos_of_pos hD (1/3:ℝ)).ne']
  have h := hTail (σ*x) (σ*y) (T*s) (T*r) (T*t) (σ*w) η
    (mul_lt_mul_of_pos_left hsr hT) (mul_lt_mul_of_pos_left hrt hT)
    (by simpa only [hDur] using hκ) (mul_pos hσ hw) hη hη₁
  dsimp only at h
  rw [hChord,hWindow,hRatio] at h
  simpa only [neg_mul,mul_assoc] using h

/-- In macroscopic coordinates the retention bound has no scale dependence apart from the
minimum full duration. In particular a radius `w` has exponent proportional to
`w² / ((t-r)*(t-s)^(1/3))`. -/
theorem exists_landscapeSHECutMassRatio_lt_half_exp_bound_of_crossoverLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {T : ℝ} (hT : 0 < T) (x y s r t w : ℝ)
      (hsr : s < r) (hrt : r < t), 4 ≤ (T*(t-s)/2)^(1/3:ℝ) → 0 < w →
      let σ := landscapeSHESpatialScale T
      let d := x+(y-x)/(t-s)*(r-s)
      whiteNoiseLaw {ω | fullSHECutMassRatio Z (σ*x,T*s) (σ*y,T*t) (T*r)
        (mul_lt_mul_of_pos_left hsr hT) (mul_lt_mul_of_pos_left hrt hT)
        (Icc (σ*(d-w)) (σ*(d+w))) ω < 1/2} ≤
        ENNReal.ofReal (C*exp (-c*(w^2/((t-r)*(t-s)^(1/3:ℝ))))) := by
  obtain ⟨C,c,hC,hc,hTail⟩ := exists_landscapeSHECutMassRatio_lt_one_sub_exp_bound_of_crossoverLaw Z mZ hLaw
  refine ⟨2*C,c,by positivity,hc,?_⟩
  intro T hT x y s r t w hsr hrt hκ hw σ d
  have h := hTail hT x y s r t w (1/2) hsr hrt hκ hw (by norm_num) (by norm_num)
  simp only [show (1:ℝ)-1/2 = 1/2 by norm_num] at h
  refine h.trans_eq ?_
  congr 1
  ring

end HalfSpaceKPZ.Polymer
