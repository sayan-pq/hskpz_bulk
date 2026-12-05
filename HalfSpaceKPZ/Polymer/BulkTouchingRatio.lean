module

public import HalfSpaceKPZ.Polymer.BulkReferenceFromCrossover
public import HalfSpaceKPZ.Polymer.PolymerShiftProcess

/-! # The bulk reference touching ratio -/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem tendstoInMeasure_ratio_of_exp_tails {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X Y : ℕ → Ω → ℝ} {c s p : ℕ → ℝ}
    (hX : ∀ N, ∀ᵐ ω ∂μ, 0 ≤ X N ω) (hs : ∀ᶠ N in atTop, 1 ≤ s N)
    (hp : Tendsto p atTop atTop)
    (hUpper : ∀ δ : ℝ≥0∞, 0 < δ → ∃ M : ℝ, ∀ᶠ N in atTop,
      μ {ω | exp (c N + (M-p N)*s N) < X N ω} ≤ δ)
    (hLower : ∀ δ : ℝ≥0∞, 0 < δ → ∃ M : ℝ, ∀ᶠ N in atTop,
      μ {ω | Y N ω < exp (c N - M*s N)} ≤ δ) :
    TendstoInMeasure μ (fun N ω ↦ X N ω/Y N ω) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [tendsto_order]
  refine ⟨fun δ hδ ↦ (not_lt_of_ge bot_le hδ).elim,?_⟩
  intro δ hδ
  obtain ⟨δ',hδ'₀,hδ'⟩ := exists_between hδ
  have hhalf : 0 < δ'/2 := ENNReal.div_pos hδ'₀.ne' (by norm_num)
  obtain ⟨M,hM⟩ := hUpper (δ'/2) hhalf
  obtain ⟨L,hL⟩ := hLower (δ'/2) hhalf
  let q := min (log ε-1) 0
  have hq : exp q < ε := by
    rw [← exp_log hε,exp_lt_exp]
    exact (min_le_left _ _).trans_lt (by linarith)
  filter_upwards [hM,hL,hs,hp.eventually_ge_atTop (M+L-q)] with N hm hl hsN hpn
  let A : Set Ω := {ω | exp (c N+(M-p N)*s N) < X N ω}
  let B : Set Ω := {ω | Y N ω < exp (c N-L*s N)}
  refine ((measure_mono_ae (t := A ∪ B) ?_).trans (measure_union_le A B)).trans_lt ?_
  · filter_upwards [hX N] with ω hx hω
    by_contra hbad
    simp only [A,B,mem_union,mem_ofPred_eq,not_or,not_lt] at hbad
    have hy : 0 < Y N ω := (exp_pos _).trans_le hbad.2
    have hgap : (M+L-p N)*s N ≤ q := by
      calc
        (M+L-p N)*s N ≤ q*s N := mul_le_mul_of_nonneg_right (by dsimp [q] at hpn ⊢; linarith) (by linarith)
        _ ≤ q := by simpa only [mul_one] using mul_le_mul_of_nonpos_left hsN (min_le_right _ _)
    have hratio : X N ω/Y N ω ≤ exp ((M+L-p N)*s N) := by
      calc
        X N ω/Y N ω ≤ exp (c N+(M-p N)*s N)/exp (c N-L*s N) :=
          div_le_div₀ (exp_pos _).le hbad.1 (exp_pos _) hbad.2
        _ = _ := by rw [← exp_sub]; congr 1; ring
    have hω' : ε ≤ X N ω/Y N ω := by
      change ε ≤ ‖X N ω/Y N ω-(0:ℝ)‖ at hω
      rwa [sub_zero,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hx hy.le)] at hω
    exact (not_lt_of_ge hω') ((hratio.trans (exp_le_exp.mpr hgap)).trans_lt hq)
  · exact ((add_le_add hm hl).trans_eq (ENNReal.add_halves δ')).trans_lt hδ'

/-- Translate the wall-start result of the scalar shift law to start time zero. -/
theorem map_continuous_touching_eq_wall_duration_of_fullTower {α : ℝ} {s t : ℝ}
    (hst : s < t) (r : Ici (0 : ℝ))
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel))
    (htower : ∀ᶠ N : ℕ in atTop, FullTowerAnchoredJoint
      (shiftTimeIndex N s) (shiftTimeSpan N s t) (latticeTheta N) (fun _ : Unit ↦ shiftSpaceIndex N r.val)) :
    let a : SHEEndpointDomain (Ici (0 : ℝ)) := ⟨((r,s),(r,t)),r.property,r.property,hst⟩
    let w : SHEEndpointDomain (Ici (0 : ℝ)) :=
      ⟨((0,0),(2*r,t-s)),le_rfl,mul_nonneg two_pos.le r.property,sub_pos.mpr hst⟩
    whiteNoiseLaw.map (R.kernel a-D.kernel a) = whiteNoiseLaw.map (R.kernel w) := by
  intro a w
  let y : ℝ≥0 := ⟨2*r,mul_nonneg two_pos.le r.property⟩
  let r' : ℝ≥0 := ⟨r,r.property⟩
  let b : SHEEndpointDomain (Ici (0 : ℝ)) := ⟨((0,s),(y,t)),le_rfl,y.property,hst⟩
  have hD : (fun ω ↦ dirichletSHEKernel s t r' r' hst ω) =ᵐ[whiteNoiseLaw] D.kernel a := D.ae_eq a
  have hR : (fun ω ↦ robinSHEKernel α s t r' r' hst ω) =ᵐ[whiteNoiseLaw] R.kernel a := R.ae_eq a
  have hb : (fun ω ↦ robinSHEKernel α s t 0 y hst ω) =ᵐ[whiteNoiseLaw] R.kernel b := R.ae_eq b
  let ν := measurePreserving_shiftTime s
  let η := reindexWhiteNoise ν
  have hη : MeasurePreserving η whiteNoiseLaw whiteNoiseLaw := measurePreserving_reindexWhiteNoise ν
  have hshift : shiftSHEEndpointTime s w = b := by
    apply Subtype.ext
    simp [shiftSHEEndpointTime,shiftTime,w,b,y]
    rfl
  have hae : R.kernel b ∘ η =ᵐ[whiteNoiseLaw] R.kernel w := by
    filter_upwards [R.ae_shiftTime s] with ω hω
    simpa only [Function.comp_apply,η,ν,← hshift] using hω w
  have mb : Measurable (R.kernel b) := mR.comp (measurable_const.prodMk measurable_id)
  calc
    _ = whiteNoiseLaw.map (R.kernel b) := by
      rw [← Measure.map_congr (hR.sub hD),← Measure.map_congr hb]
      exact map_robin_sub_dirichlet_shift_point_of_fullTower α hst r htower
    _ = whiteNoiseLaw.map (R.kernel b ∘ η) := by rw [← Measure.map_map mb hη.measurable,hη.map_eq]
    _ = _ := Measure.map_congr hae

/-- Sequence formulation of the upper-tail conclusion of Proposition 3.2. -/
@[expose] def RobinWallUpperTightness : Prop :=
  ∀ (u x a : ℕ → ℝ) (hu : ∀ N, 0 < u N) (hx : ∀ N, 0 < x N),
    Tendsto u atTop atTop → (∀ N, a N ≤ 0) →
    Tendsto (fun N ↦ x N/(u N)^(2/3:ℝ)) atTop atTop →
    (∃ C < 1, ∀ᶠ N in atTop, |a N*u N/x N| ≤ C) →
    ∀ (W : ∀ N, ContinuousSHEVersion (robinSHEKernelBound (a N)) (Ici 0)),
      (∀ N, Measurable (Function.uncurry (W N).kernel)) →
      ∀ δ : ℝ≥0∞, 0 < δ → ∃ M : ℝ, ∀ᶠ N in atTop,
        let e : SHEEndpointDomain (Ici (0 : ℝ)) := ⟨((0,0),(x N,u N)),le_rfl,(hx N).le,hu N⟩
        whiteNoiseLaw {ω | exp (-(u N)/24+M*(u N)^(1/3:ℝ)-(x N)^2/(2*u N)) < (W N).kernel e ω} ≤ δ

/-- At the exact comparison endpoints the touching ratio tends to zero by
(5.10)–(5.12), conditional on the scalar tower and one-point inputs. -/
theorem tendstoInMeasure_bulk_touchingRatio_of_fullTower_and_upper
    (T β μ : ℕ → ℝ) {B : ℝ} (hB : 1 < B) (hT₀ : ∀ N, 0 < T N) (hT : Tendsto T atTop atTop)
    (hβ₀ : ∀ N, 0 < β N) (hβ : Tendsto β atTop atTop)
    (hμ : Tendsto (fun N ↦ max (-μ N) 0/β N) atTop (𝓝 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (mD : Measurable (Function.uncurry D.kernel))
    (hLaw : FullSHEAiryCrossoverLaw F) (hUpper : RobinWallUpperTightness) :
    let α (N : ℕ) := μ N*(T N)^(-(1/3):ℝ)
    let a (N : ℕ) := bulkReferenceStart (T N) (β N) B
    let b (N : ℕ) := bulkReferenceEnd (T N) (β N) B
    ∀ (R : ∀ N, ContinuousSHEVersion (robinSHEKernelBound (α N)) (Ici 0)),
      (∀ᶠ N in atTop, ∀ᶠ n : ℕ in atTop, FullTowerAnchoredJoint
        (shiftTimeIndex n (a N).2) (shiftTimeSpan n (a N).2 (b N).2) (latticeTheta n)
        (fun _ : Unit ↦ shiftSpaceIndex n (a N).1)) →
      TendstoInMeasure whiteNoiseLaw (fun N ω ↦
        let ha := (bulkReference_space_pos B (hT₀ N) (hβ₀ N)).le
        let e : SHEEndpointDomain (Ici (0 : ℝ)) := ⟨(a N,b N),ha,ha,bulkReference_time_lt (β N) (hT₀ N) hB⟩
        ((R N).kernel e ω-D.kernel e ω)/F.kernel (fullSHEEndpointOfHalfLine e) ω) atTop 0 := by
  intro α a b R hTower
  let k := 2*(B+1)
  have hk : 0 < k := by dsimp [k]; linarith
  let u (N : ℕ) := (b N).2-(a N).2
  let x (N : ℕ) := 2*(a N).1
  let p (N : ℕ) := (β N)^2/(2*k)
  let α₀ (N : ℕ) := min (α N) 0
  have ha N : 0 < (a N).1 := bulkReference_space_pos B (hT₀ N) (hβ₀ N)
  have hab N : (a N).2 < (b N).2 := bulkReference_time_lt (β N) (hT₀ N) hB
  have hu N : 0 < u N := sub_pos.mpr (hab N)
  have hx N : 0 < x N := mul_pos two_pos (ha N)
  have hU N : u N = k*T N := by unfold u k a b bulkReferenceStart bulkReferenceEnd; dsimp only; ring
  have hX N : x N = β N*(T N)^(2/3:ℝ) := by unfold x a bulkReferenceStart; dsimp only; ring
  have hUL : Tendsto u atTop atTop := by rw [funext hU]; exact hT.const_mul_atTop hk
  have hA N : α₀ N = min (μ N) 0*(T N)^(-(1/3):ℝ) := by
    have hp := rpow_nonneg (hT₀ N).le (-(1/3):ℝ)
    unfold α₀ α
    rw [min_mul_of_nonneg _ _ hp,zero_mul]
  have hxL : Tendsto (fun N ↦ x N/(u N)^(2/3:ℝ)) atTop atTop := by
    have he N : x N/(u N)^(2/3:ℝ) = β N/k^(2/3:ℝ) := by
      rw [hX,hU,mul_rpow hk.le (hT₀ N).le,mul_div_mul_right _ _ (rpow_pos_of_pos (hT₀ N) _).ne']
    simpa only [he] using hβ.atTop_div_const (rpow_pos_of_pos hk _)
  have hc : ∃ C < 1, ∀ᶠ N in atTop, |α₀ N*u N/x N| ≤ C := by
    have hind N : |α₀ N*u N/x N| = k*(max (-μ N) 0/β N) := by
      have hpow : (T N)^(-(1/3):ℝ)*T N = (T N)^(2/3:ℝ) := by
        simpa only [rpow_one, show -(1/3:ℝ)+1 = 2/3 by norm_num] using
          (rpow_add (hT₀ N) (-(1/3):ℝ) 1).symm
      have he : α₀ N*u N/x N = k*(min (μ N) 0/β N) := by
        rw [hA,hU,hX,show min (μ N) 0*(T N)^(-(1/3):ℝ)*(k*T N) =
          k*min (μ N) 0*((T N)^(-(1/3):ℝ)*T N) by ring,hpow,
          mul_div_mul_right _ _ (rpow_pos_of_pos (hT₀ N) _).ne',mul_div_assoc]
      rw [he,abs_mul,abs_of_pos hk,abs_div,abs_of_pos (hβ₀ N)]
      rcases le_total (μ N) 0 with h | h
      · rw [min_eq_left h,abs_of_nonpos h,max_eq_left (neg_nonneg.mpr h)]
      · rw [min_eq_right h,abs_zero,max_eq_right (neg_nonpos.mpr h)]
    have hlim : Tendsto (fun N ↦ |α₀ N*u N/x N|) atTop (𝓝 0) := by
      simpa only [hind,mul_zero] using hμ.const_mul k
    exact ⟨1/2,by norm_num,hlim.eventually_le_const (by norm_num)⟩
  have hPar N : (x N)^2/(2*u N) = p N*(T N)^(1/3:ℝ) := by
    rw [hX,hU,mul_pow,← rpow_mul_natCast (hT₀ N).le]
    have hpow : (T N)^(2/3*(↑(2:ℕ):ℝ)) = (T N)^(1/3:ℝ)*T N := by
      simpa only [rpow_one,show (1/3:ℝ)+1 = 2/3*(↑(2:ℕ):ℝ) by norm_num] using
        (rpow_add (hT₀ N) (1/3:ℝ) 1)
    rw [hpow]
    unfold p
    field_simp [hk.ne', (hT₀ N).ne']
  have hs : Tendsto (fun N ↦ (T N)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp hT
  have hp : Tendsto p atTop atTop := by
    simpa only [p,pow_two] using (hβ.atTop_mul_atTop₀ hβ).atTop_div_const (mul_pos two_pos hk)
  choose W mW using fun N ↦ (nonempty_continuousSHEVersion_robin (α₀ N)).some.exists_jointlyMeasurable
  let e (N : ℕ) : SHEEndpointDomain (Ici (0 : ℝ)) := ⟨(a N,b N),(ha N).le,(ha N).le,hab N⟩
  let w (N : ℕ) : SHEEndpointDomain (Ici (0 : ℝ)) := ⟨((0,0),(x N,u N)),le_rfl,(hx N).le,hu N⟩
  let Q (N : ℕ) := F.kernel (fullSHEEndpointOfHalfLine (e N))
  let H (N : ℕ) := (R N).kernel (e N)-D.kernel (e N)
  let H₀ (N : ℕ) := (W N).kernel (e N)-D.kernel (e N)
  have hO N := ae_continuousSHEVersion_order (min_le_left (α N) 0) D F (W N) (R N)
  have hPos N : ∀ᵐ ω ∂whiteNoiseLaw, 0 ≤ H N ω := (hO N).mono fun ω h ↦ sub_nonneg.mpr (h (e N)).2.2.1
  change TendstoInMeasure whiteNoiseLaw (fun N ω ↦ H N ω/Q N ω) atTop 0
  refine tendstoInMeasure_ratio_of_exp_tails whiteNoiseLaw (c := fun N ↦ -(u N)/24)
    (s := fun N ↦ (T N)^(1/3:ℝ)) hPos (hs.eventually_ge_atTop 1) hp ?_ ?_
  · intro δ hδ
    obtain ⟨M,hM⟩ := hUpper u x α₀ hu hx hUL (fun _ ↦ min_le_right _ _) hxL hc W (fun N ↦ (mW N).1) δ hδ
    refine ⟨M*k^(1/3:ℝ),?_⟩
    filter_upwards [hM,hTower] with N hm hTowerN
    let r : Ici (0:ℝ) := ⟨(a N).1,(ha N).le⟩
    have hMap : whiteNoiseLaw.map (H₀ N) = whiteNoiseLaw.map ((W N).kernel (w N)) :=
      map_continuous_touching_eq_wall_duration_of_fullTower (hab N) r D (W N) (mW N).1 hTowerN
    let L := exp (-(u N)/24+(M*k^(1/3:ℝ)-p N)*(T N)^(1/3:ℝ))
    have hL : L = exp (-(u N)/24+M*(u N)^(1/3:ℝ)-(x N)^2/(2*u N)) := by
      unfold L
      rw [hPar N,hU N,mul_rpow hk.le (hT₀ N).le]
      congr 1
      ring
    change whiteNoiseLaw {ω | L < H N ω} ≤ δ
    calc
      _ ≤ whiteNoiseLaw {ω | L < H₀ N ω} := by
        apply measure_mono_ae
        filter_upwards [hO N] with ω h hω
        exact hω.trans_le (sub_le_sub_right (h (e N)).2.2.2 _)
      _ = whiteNoiseLaw {ω | L < (W N).kernel (w N) ω} := by
        have mH₀ : Measurable (H₀ N) :=
          ((mW N).1.comp (measurable_const.prodMk measurable_id)).sub (mD.comp (measurable_const.prodMk measurable_id))
        have mw : Measurable ((W N).kernel (w N)) := (mW N).1.comp (measurable_const.prodMk measurable_id)
        change whiteNoiseLaw (H₀ N ⁻¹' Ioi L) = whiteNoiseLaw ((W N).kernel (w N) ⁻¹' Ioi L)
        rw [← Measure.map_apply mH₀ measurableSet_Ioi,← Measure.map_apply mw measurableSet_Ioi,hMap]
      _ ≤ δ := hL ▸ hm
  · intro δ hδ
    obtain ⟨C,hC,hTail⟩ := exists_fullSHE_endpoint_height_tails_of_crossoverLaw F mF hLaw
    have hlim : Tendsto (fun z : ℝ ↦ ENNReal.ofReal (C/z^2)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero,pow_two,id_eq] using ENNReal.tendsto_ofReal
        (((tendsto_id.atTop_mul_atTop₀ tendsto_id).const_div_atTop C) : Tendsto (fun z : ℝ ↦ C/(z*z)) atTop (𝓝 0))
    obtain ⟨z,hz,hzδ⟩ := ((eventually_gt_atTop (0:ℝ)).and (hlim.eventually_le_const hδ)).exists
    have hκ : ∀ᶠ N in atTop, 4 ≤ (u N/2)^(1/3:ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp (hUL.atTop_div_const two_pos)).eventually_ge_atTop 4
    refine ⟨z*k^(1/3:ℝ),hκ.mono ?_⟩
    intro N hκN
    have hTailN := hTail (a N).1 (a N).2 (b N).2 (hab N) hκN z hz
    have hQ : (fun ω ↦ quenchedSpaceTimeKernel F ω (a N) (b N)) = fun ω ↦ ENNReal.ofReal (Q N ω) := by
      funext ω
      rw [quenchedSpaceTimeKernel,dite_eq_left (hab N)]
      rfl
    have hL : -(u N)/24-(z*k^(1/3:ℝ))*(T N)^(1/3:ℝ) = -(u N)/24-z*(u N)^(1/3:ℝ) := by
      have huScale : (u N)^(1/3:ℝ) = k^(1/3:ℝ)*(T N)^(1/3:ℝ) := by
        rw [hU N,mul_rpow hk.le (hT₀ N).le]
      rw [huScale]
      ring
    rw [hL]
    have hevent : {ω | Q N ω < exp (-(u N)/24-z*(u N)^(1/3:ℝ))} =
        {ω | quenchedSpaceTimeKernel F ω (a N) (b N) < ENNReal.ofReal (exp (-(u N)/24-z*(u N)^(1/3:ℝ)))} := by
      ext ω
      change Q N ω < _ ↔ quenchedSpaceTimeKernel F ω (a N) (b N) < _
      rw [congrFun hQ ω]
      exact (ENNReal.ofReal_lt_ofReal_iff (exp_pos _)).symm
    rw [hevent]
    have h₁ := (le_add_right le_rfl).trans hTailN
    exact h₁.trans hzδ

end HalfSpaceKPZ.Polymer
