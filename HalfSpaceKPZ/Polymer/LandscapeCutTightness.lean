module

public import HalfSpaceKPZ.Polymer.LandscapeCutMass
public import HalfSpaceKPZ.Polymer.QuenchedConfinementFromCrossover

/-! # Uniform retention of the compact composition mass -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The cut window retains half of the composition mass with uniformly high probability
as the radius increases in the bridge spatial scale. -/
theorem tendsto_sup_measure_fullSHECutMassRatio_lt_half_of_crossoverLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z) (x s t r : ℕ → ℝ)
    (hsr : ∀ N, s N < r N) (hrt : ∀ N, r N < t N)
    (hT : Tendsto (fun N => t N-s N) atTop atTop) :
    Tendsto (fun M : ℝ => ⨆ N : ℕ, whiteNoiseLaw {ω |
      fullSHECutMassRatio Z (x N,s N) (x N,t N) (r N) (hsr N) (hrt N)
          (Icc (x N-M*(t N-s N)^(2/3:ℝ)) (x N+M*(t N-s N)^(2/3:ℝ))) ω < 1/2})
      atTop (𝓝 0) := by
  let a (N : ℕ) : SpaceTime := (x N,s N)
  let b (N : ℕ) : SpaceTime := (x N,t N)
  let σ (N : ℕ) := (t N-s N)^(2/3:ℝ)
  let S (M : ℝ) (N : ℕ) := Icc (x N-M*σ N) (x N+M*σ N)
  let τ (N : ℕ) : Ioo (s N) (t N) := ⟨r N,hsr N,hrt N⟩
  have hst (N : ℕ) : s N < t N := (hsr N).trans (hrt N)
  have hσ (N : ℕ) : 0 < σ N := Real.rpow_pos_of_pos (sub_pos.mpr (hst N)) _
  choose P hMarkov hP hSkel using fun N =>
    exists_quenchedContinuousBridge Z mZ (a N) (b N) (hst N)
  let _ (N : ℕ) := hMarkov N
  let d (N : ℕ) := bridgeSupDisplacement (a N) (b N) (x N) (σ N)
  have md (N : ℕ) : Measurable (d N) := by
    apply Continuous.measurable
    unfold d bridgeSupDisplacement
    fun_prop
  let ν (N : ℕ) := (whiteNoiseLaw.bind (P N)).map (d N)
  have ht : IsTightMeasureSet (range ν) :=
    isTightMeasureSet_bridgeSupDisplacement_of_crossoverLaw Z mZ hLaw x s t hst hT P hP hSkel
  have hlim := tendsto_measure_norm_gt_of_isTightMeasureSet ht
  let c : ℝ≥0∞ := ENNReal.ofReal (1/2)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hlim' := ENNReal.Tendsto.div_const (b := c) hlim (Or.inr hc)
  rw [show (0 : ℝ≥0∞)/c = 0 by simp [div_eq_mul_inv]] at hlim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards with M
  apply iSup_le
  intro N
  let A : Set C(Icc (s N) (t N),ℝ) := {f | f (bridgeInteriorTime (τ N)) ∈ S M N}
  have mA : MeasurableSet A := measurableSet_Icc.preimage (ContinuousMap.measurable_eval _)
  have hP₁ : ∀ᵐ ω ∂whiteNoiseLaw,
      (P N ω).map (fun f (_ : Fin 1) => f (bridgeInteriorTime (τ N))) =
        quenchedBridgeSkeletonLaw Z ω (a N) (b N) (fun _ : Fin 1 => r N) := by
    apply hSkel N (fun _ : Fin 1 => τ N)
    intro i j hij
    rw [Subsingleton.elim j i] at hij
    exact (lt_irrefl _ hij).elim
  have hA := ae_quenchedContinuousBridge_oneCut_massRatio Z (τ N) (P N) hP₁
    (S := S M N) measurableSet_Icc
  have hbad : (whiteNoiseLaw.bind (P N)) Aᶜ ≤ ν N {z | M < ‖z‖} := by
    rw [show ν N = _ from rfl, Measure.map_apply (md N) (measurableSet_lt measurable_const continuous_norm.measurable)]
    apply measure_mono
    intro f hf
    have hnorm := ContinuousMap.norm_coe_le_norm (f-ContinuousMap.const _ (x N)) (bridgeInteriorTime (τ N))
    have h : M*σ N < |f (bridgeInteriorTime (τ N))-x N| := by
      by_contra! hb
      apply hf
      show f (bridgeInteriorTime (τ N)) ∈ Icc _ _
      exact ⟨by linarith [(abs_le.mp hb).1],by linarith [(abs_le.mp hb).2]⟩
    change M < ‖d N f‖
    apply lt_of_lt_of_le _ (Real.le_norm_self _)
    apply (lt_div_iff₀ (hσ N)).mpr
    exact h.trans_le hnorm
  calc
    _ ≤ whiteNoiseLaw {ω | c ≤ P N ω Aᶜ} := by
      apply measure_mono_ae
      filter_upwards [hA] with ω hAω hω
      have hgood : P N ω A < c := by
        change fullSHECutMassRatio Z (a N) (b N) (r N) (hsr N) (hrt N) (S M N) ω < 1/2 at hω
        exact hAω.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hω)
      change c ≤ P N ω Aᶜ
      rw [prob_compl_eq_one_sub mA]
      have hhalf : c = 1-c := by
        unfold c
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num : 0 ≤ (1:ℝ)/2)]
        norm_num
      simpa only [← hhalf] using tsub_le_tsub_left hgood.le (1:ℝ≥0∞)
    _ ≤ (whiteNoiseLaw.bind (P N)) Aᶜ / c := by
      rw [Measure.bind_apply mA.compl (P N).aemeasurable]
      exact meas_ge_le_lintegral_div ((P N).measurable_coe mA.compl).aemeasurable hc ENNReal.ofReal_ne_top
    _ ≤ ν N {z | M < ‖z‖} / c := by gcongr
    _ ≤ (⨆ (ν' : Measure ℝ) (_ : ν' ∈ range ν), ν' {z | M < ‖z‖}) / c := by
      gcongr
      exact le_iSup₂_of_le (ν N) ⟨N,rfl⟩ le_rfl

private theorem measurable_fullSHECutMassRatio (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) (a b : SpaceTime) (r : ℝ)
    (har : a.2 < r) (hrb : r < b.2) (S : Set ℝ) :
    Measurable (fullSHECutMassRatio Z a b r har hrb S) := by
  let L (z : ℝ) : SHEEndpointDomain univ := ⟨(a,(z,r)),mem_univ _,mem_univ _,har⟩
  let R (z : ℝ) : SHEEndpointDomain univ := ⟨((z,r),b),mem_univ _,mem_univ _,hrb⟩
  have ml : Measurable L := (measurable_const.prodMk (measurable_id.prodMk measurable_const)).subtype_mk
  have mr : Measurable R := ((measurable_id.prodMk measurable_const).prodMk measurable_const).subtype_mk
  have mg : Measurable (fun p : (NoiseTests → ℝ) × ℝ => Z.kernel (L p.2) p.1*Z.kernel (R p.2) p.1) :=
    (mZ.comp ((ml.comp measurable_snd).prodMk measurable_fst)).mul
      (mZ.comp ((mr.comp measurable_snd).prodMk measurable_fst))
  exact (mg.stronglyMeasurable.integral_prod_right' (ν := volume.restrict S)).measurable.div
    (mZ.comp (measurable_const.prodMk measurable_id))

/-- The mass-retention probability is invariant when the bridge and the cut interval are
translated by the affine chord between the endpoints. -/
theorem measure_fullSHECutMassRatio_lt_eq_chord (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) (x y s r t W q : ℝ) (hsr : s < r) (hrt : r < t) :
    let d := x + (y-x)/(t-s)*(r-s)
    whiteNoiseLaw {ω | fullSHECutMassRatio Z (x,s) (y,t) r hsr hrt (Icc (d-W) (d+W)) ω < q} =
      whiteNoiseLaw {ω | fullSHECutMassRatio Z (x,s) (x,t) r hsr hrt (Icc (x-W) (x+W)) ω < q} := by
  intro d
  let v := (y-x)/(t-s)
  let c := -v*s
  let F := spatialAffineOnTime 1 v c
  let p := measurePreserving_spatialAffineOnTime (by norm_num : (1:ℝ)^2 = 1) v c
  let η := reindexWhiteNoise p
  have hη : MeasurePreserving η whiteNoiseLaw whiteNoiseLaw := measurePreserving_reindexWhiteNoise p
  have hs : F (x,s) = (x,s) := by
    apply Prod.ext
    · simp [F,spatialAffineOnTime,c]
    · rfl
  have ht : F (x,t) = (y,t) := by
    apply Prod.ext
    · change 1*x+v*t+-v*s = y
      unfold v
      field_simp [(sub_pos.mpr (hsr.trans hrt)).ne']
      ring
    · rfl
  have hd : x+(v*r+c) = d := by unfold v c d; ring
  have hS : (fun z : ℝ => z+(v*r+c)) '' Icc (x-W) (x+W) = Icc (d-W) (d+W) := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      change w+(v*r+c) ∈ Icc (d-W) (d+W)
      exact ⟨by linarith [hw.1],by linarith [hw.2]⟩
    · intro hz
      refine ⟨z-(v*r+c),⟨by linarith [hz.1],by linarith [hz.2]⟩,by ring⟩
  let B := {ω | fullSHECutMassRatio Z (x,s) (y,t) r hsr hrt (Icc (d-W) (d+W)) ω < q}
  have mB : MeasurableSet B := measurableSet_lt
    (measurable_fullSHECutMassRatio Z mZ _ _ _ hsr hrt _) measurable_const
  change whiteNoiseLaw B = _
  rw [← hη.measure_preimage mB.nullMeasurableSet]
  apply measure_congr
  filter_upwards [ae_fullSHECutMassRatio_spatialShear Z v c] with ω hω
  have h := hω (x,s) (x,t) r hsr hrt (Icc (x-W) (x+W))
  change fullSHECutMassRatio Z (F (x,s)) (F (x,t)) r hsr hrt
    ((fun z => z+(v*r+c)) '' Icc (x-W) (x+W)) (η ω) = _ at h
  rw [hS] at h
  have hEq (a' b' : SpaceTime) (ha' : a' = (x,s)) (hb' : b' = (y,t))
      (har' : a'.2 < r) (hrb' : r < b'.2) :
      fullSHECutMassRatio Z a' b' r har' hrb' (Icc (d-W) (d+W)) (η ω) =
        fullSHECutMassRatio Z (x,s) (y,t) r hsr hrt (Icc (d-W) (d+W)) (η ω) := by
    subst a'
    subst b'
    rfl
  have h' : fullSHECutMassRatio Z (x,s) (y,t) r hsr hrt (Icc (d-W) (d+W)) (η ω) =
    fullSHECutMassRatio Z (x,s) (x,t) r hsr hrt (Icc (x-W) (x+W)) ω :=
    (hEq _ _ hs ht hsr hrt).symm.trans h
  change (fullSHECutMassRatio Z (x,s) (y,t) r hsr hrt (Icc (d-W) (d+W)) (η ω) < q) ↔ _
  rw [h']

/-- The mass-retention probability is invariant when the bridge and the cut interval are
translated by the affine chord between the endpoints. -/
theorem measure_fullSHECutMassRatio_lt_half_eq_chord (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) (x y s r t W : ℝ) (hsr : s < r) (hrt : r < t) :
    let d := x + (y-x)/(t-s)*(r-s)
    whiteNoiseLaw {ω | fullSHECutMassRatio Z (x,s) (y,t) r hsr hrt (Icc (d-W) (d+W)) ω < 1/2} =
      whiteNoiseLaw {ω | fullSHECutMassRatio Z (x,s) (x,t) r hsr hrt (Icc (x-W) (x+W)) ω < 1/2} :=
  measure_fullSHECutMassRatio_lt_eq_chord Z mZ x y s r t W (1/2) hsr hrt

/-- At arbitrary endpoints, the same uniform retention holds for windows centered at the
linear interpolation of the two endpoints at the cut. -/
theorem tendsto_sup_measure_fullSHECutMassRatio_lt_half_chord_of_crossoverLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z) (x y s t r : ℕ → ℝ)
    (hsr : ∀ N, s N < r N) (hrt : ∀ N, r N < t N)
    (hT : Tendsto (fun N => t N-s N) atTop atTop) :
    Tendsto (fun M : ℝ => ⨆ N : ℕ,
      let d := x N+(y N-x N)/(t N-s N)*(r N-s N)
      let W := M*(t N-s N)^(2/3:ℝ)
      whiteNoiseLaw {ω | fullSHECutMassRatio Z (x N,s N) (y N,t N) (r N) (hsr N) (hrt N)
          (Icc (d-W) (d+W)) ω < 1/2}) atTop (𝓝 0) := by
  simp_rw [measure_fullSHECutMassRatio_lt_half_eq_chord Z mZ]
  exact tendsto_sup_measure_fullSHECutMassRatio_lt_half_of_crossoverLaw Z mZ hLaw x s t r hsr hrt hT

end HalfSpaceKPZ.Polymer
