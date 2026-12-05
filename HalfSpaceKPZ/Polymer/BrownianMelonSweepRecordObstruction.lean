module

public import HalfSpaceKPZ.Polymer.BrownianMelonSweepCrossing
public import HalfSpaceKPZ.Polymer.BrownianMelonDysonLaw
import HalfSpaceKPZ.Polymer.BrownianRectangleSheetTightness
import HalfSpaceKPZ.Probability.GaussianMoment
import HalfSpaceKPZ.Polymer.LineEnsemblePitmanTransformedGapChain

/-! # The first-sweep record condition requires retention in the raw rectangle -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem lineEnsembleLastPassage_retain_start_of_sweepRecords
    (f : ℕ → C(ℝ,ℝ)) (k p : ℕ) (hp : p ≤ k)
    {a s : ℝ} (has : a ≤ s) (X : ℕ → ℝ) (hX : Monotone X) (hStart : s ≤ X 0)
    (hRecord : ∀ j < p,
      let g := lineEnsembleTropicalPitmanSequence f a (lineEnsembleTropicalSweepOrder (k-j) j)
      let r := k-(j+1)
      let d := g (r+1)-g r
      pitmanRunningMaximum d a (X j) < pitmanRunningMaximum d a (X (j+1))) :
    ∀ {t : ℝ}, X p ≤ t →
      lineEnsembleLastPassage f (k-p) p a t =
        (f k s-f k a)+lineEnsembleLastPassage f (k-p) p s t := by
  have hSX (j : ℕ) : s ≤ X j := hStart.trans (hX (Nat.zero_le _))
  induction p with
  | zero =>
    intro t ht
    have hst := hStart.trans ht
    rw [Nat.sub_zero,lineEnsembleLastPassage_zero f k (has.trans hst),lineEnsembleLastPassage_zero f k hst]
    ring
  | succ p ih =>
    intro t ht
    let r := k-(p+1)
    let g := lineEnsembleTropicalPitmanSequence f a (lineEnsembleTropicalSweepOrder (k-p) p)
    let d := g (r+1)-g r
    have hr : r+1 = k-p := by unfold r; omega
    have hrk : r+(p+1) = k := by unfold r; omega
    have hst := (hSX _).trans ht
    have hat := has.trans hst
    have hForm (v : ℝ) (hv : a ≤ v) :
        d v = lineEnsembleLastPassage f (r+1) p a v+f k a-f r v := by
      have hUnchanged : g r = f r := by
        apply lineEnsembleTropicalPitmanSequence_off_above
        intro b hb
        have hb₀ := (mem_lineEnsembleTropicalSweepOrder (k-p) p b hb).1
        omega
      have hg : g (r+1) v = lineEnsembleLastPassage f (r+1) p a v+f k a := by
        have h := lineEnsembleTropicalSweep_top f (k-p) p hv
        rw [show k-p+p = k by omega] at h
        change g (k-p) v = _ at h
        rwa [← hr] at h
      change g (r+1) v-g r v = _
      rw [hg,hUnchanged]
    obtain ⟨⟨v,hv,hvMax⟩,hMax⟩ := exists_pitmanRunningMaximum_eq d hat
    have hRecord' : pitmanRunningMaximum d a (X p) < pitmanRunningMaximum d a (X (p+1)) :=
      hRecord p (Nat.lt_succ_self _)
    have hvX : X p < v := by
      by_contra! hvX
      have hvB := (exists_pitmanRunningMaximum_eq d (has.trans (hSX p))).2 v ⟨hv.1,hvX⟩
      exact hRecord'.not_ge ((pitmanRunningMaximum_mono d (has.trans (hSX _)) ht).trans
        (hvMax ▸ hvB))
    have hCut (u : ℝ) (hu : u ∈ Icc a t) :
        lineEnsembleLastPassage f (r+1) p a u + lineEnsembleLastPassage f r 0 u t = d u+f r t-f k a := by
      rw [hForm u hu.1,lineEnsembleLastPassage_zero f r hu.2]
      ring
    have hOpt : lineEnsembleLastPassage f r (p+1) a t =
        lineEnsembleLastPassage f (r+1) p a v+lineEnsembleLastPassage f r 0 v t := by
      obtain ⟨w,hw,hW⟩ := (lineEnsembleLastPassage_lineCut f r 0 p hat).1
      simp only [Nat.zero_add,Nat.add_comm 1 p] at hW
      refine le_antisymm ?_ (by
        simpa only [Nat.zero_add,Nat.add_comm 1 p] using
          (lineEnsembleLastPassage_lineCut f r 0 p hat).2 v hv)
      have hWV : d w ≤ d v := (hMax w hw).trans_eq hvMax.symm
      rw [hW,hCut w hw,hCut v hv]
      linarith only [hWV]
    have hRetain := ih (by omega) (fun j hj ↦ hRecord j (hj.trans (Nat.lt_succ_self _))) hvX.le
    rw [← hr] at hRetain
    change lineEnsembleLastPassage f r (p+1) a t =
      (f k s-f k a)+lineEnsembleLastPassage f r (p+1) s t
    apply le_antisymm
    · rw [hOpt,hRetain]
      have hUpper := (lineEnsembleLastPassage_lineCut f r 0 p hst).2 v
        ⟨(hSX p).trans hvX.le,hv.2⟩
      simp only [Nat.zero_add,Nat.add_comm 1 p] at hUpper
      linarith only [hUpper]
    · have h := lineEnsembleLastPassage_through_point_le f r (p+1) 0 has hst
      simpa only [Nat.add_zero,hrk,lineEnsembleLastPassage_zero f k has] using h

/-- A strict-record chain in the first sweep forces the raw passage on its
active suffix to be unchanged by requiring it to stay on its starting line
through the source time. -/
theorem brownianMelonSweepRecords_retain_raw_start
    (k p : ℕ) (hp : p ≤ k) (w : ℕ → C(ℝ≥0,ℝ)) {s t : ℝ} (hs : 0 ≤ s)
    (X : ℕ → ℝ) (hX : Monotone X) (hStart : s ≤ X 0) (hEnd : X p ≤ t)
    (hRecord : brownianMelonSweepRecords k p X w) :
    lineEnsembleLastPassage (brownianMelonDriverLines w) (k-p) p 0 t =
      (w k s.toNNReal-w k 0)+lineEnsembleLastPassage (brownianMelonDriverLines w) (k-p) p s t := by
  simpa only [brownianMelonDriverLines,ContinuousMap.coe_mk,Real.toNNReal_zero] using
    (lineEnsembleLastPassage_retain_start_of_sweepRecords (brownianMelonDriverLines w) k p hp
      hs X hX hStart hRecord hEnd)

theorem lineEnsembleLastPassage_reindex_rank (f : ℕ → C(ℝ,ℝ))
    (b k : ℕ) {s t : ℝ} (hst : s ≤ t) :
    lineEnsembleLastPassage f b k s t =
      lineEnsembleLastPassage (fun i ↦ f (b+i)) 0 k s t := by
  have hW (q : Fin (k+2) → ℝ) : lineEnsemblePathWeight f b k q =
      lineEnsemblePathWeight (fun i ↦ f (b+i)) 0 k q := by
    simp only [lineEnsemblePathWeight,Nat.zero_add]
  obtain ⟨u,hu,hU,_⟩ := exists_lineEnsembleLastPassage_maximizer f b k hst
  obtain ⟨v,hv,hV,_⟩ := exists_lineEnsembleLastPassage_maximizer (fun i ↦ f (b+i)) 0 k hst
  refine le_antisymm ?_ ?_
  · rw [hU,hW]
    exact lineEnsemblePathWeight_le_lastPassage _ 0 k hu
  · rw [hV,← hW]
    exact lineEnsemblePathWeight_le_lastPassage _ b k hv

theorem map_brownianMelonDriverLaw_shiftRank (b : ℕ) :
    brownianMelonDriverLaw.map (fun p i ↦ p (b+i)) = brownianMelonDriverLaw := by
  let I := Ici b
  let e : ℕ ≃ I :=
    ⟨fun i ↦ ⟨b+i,Nat.le_add_right ..⟩,fun j ↦ j.val-b,
      fun i ↦ by change b+i-b = i; omega,fun j ↦ Subtype.ext (by
        change b+(j.val-b) = j.val
        have h : b ≤ j.val := j.property
        omega)⟩
  let F := MeasurableEquiv.piCongrLeft (fun _ : ℕ ↦ C(ℝ≥0,ℝ)) e.symm
  have hF : (fun (p : ℕ → C(ℝ≥0,ℝ)) i ↦ p (b+i)) = F ∘ I.domRestrict := by
    funext p i
    have h := MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : ℕ ↦ C(ℝ≥0,ℝ)) e.symm (I.domRestrict p) (e i)
    have he : (I.domRestrict p) (e i) = p (b+i) := rfl
    simpa only [Function.comp_apply,F,Equiv.symm_apply_apply,he] using h.symm
  rw [hF,← Measure.map_map F.measurable (Measurable.of_eval fun i ↦ measurable_pi_apply i.val)]
  unfold brownianMelonDriverLaw
  rw [Measure.infinitePi_map_restrict']
  exact Measure.infinitePi_map_piCongrLeft (fun _ : ℕ ↦ brownianPathLaw) e.symm

private theorem map_standardRawRectangle_value (d : ℕ) (y : ℝ) (q : ℝ≥0)
    (hy : 0 ≤ standardBrownianEdgeTime d y) :
    brownianMelonDriverLaw.map (fun p ↦ standardBrownianEdgeValue d y
        (lineEnsembleLastPassage (brownianMelonDriverLines p) 0 d q (q+standardBrownianEdgeTime d y))) =
      (standardAiryEdgeBrownianMelonLaw d).toMeasure.map (fun f ↦ f 0 y) := by
  let N : ℝ := (d:ℝ)+1
  let τ := 2*N^(2/3:ℝ)
  let V (z : ℝ) := standardBrownianEdgeValue d y z
  have mV : Measurable V := (measurable_id.const_mul _).sub_const _ |>.sub_const _
  change brownianMelonDriverLaw.map (V ∘ fun p ↦ lineEnsembleLastPassage
    (brownianMelonDriverLines p) 0 d q (q+standardBrownianEdgeTime d y)) = _
  rw [← Measure.map_map mV (measurable_brownianMelonDriverLastPassage ..),
    map_brownianMelonDriverLastPassage_eq_of_shift d q (le_add_of_nonneg_right hy)]
  rw [show (q:ℝ)+standardBrownianEdgeTime d y-q = standardBrownianEdgeTime d y by ring,
    Measure.map_map mV (measurable_brownianMelonDriverLastPassage ..)]
  change _ = (brownianMelonDriverLaw.map
    (brownianMelonRescaledPaths d N τ (N^(-(1/3):ℝ)) (-2*N^(1/3:ℝ)) (-2*N^(2/3:ℝ)))).map
      (fun f ↦ f 0 y)
  have mE : Measurable (fun f : ℕ → C(ℝ,ℝ) ↦ f 0 y) :=
    (ContinuousMap.measurable_eval y).comp (measurable_pi_apply (0:ℕ))
  rw [Measure.map_map mE (measurable_brownianMelonRescaledPaths ..)]
  apply Measure.map_congr
  have h := ae_brownianMelonRescaledPaths_top d N τ (N^(-(1/3):ℝ)) (-2*N^(1/3:ℝ)) (-2*N^(2/3:ℝ))
    y hy
  filter_upwards [h] with p hp
  simp only [Function.comp_apply]
  change standardBrownianEdgeValue d y _ = _
  rw [hp]
  simp only [standardBrownianEdgeValue, standardBrownianEdgeTime, N, τ]
  ring

theorem exists_eventually_rawRectangleValue_tail (y : ℝ) (q : ℕ → ℝ≥0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ A : ℝ, ∀ᶠ d : ℕ in atTop, brownianMelonDriverLaw {p |
      A ≤ |standardBrownianEdgeValue d y (lineEnsembleLastPassage
        (brownianMelonDriverLines p) 0 d (q d) ((q d:ℝ)+standardBrownianEdgeTime d y))|} ≤ ε := by
  let E (f : ℕ → C(ℝ,ℝ)) := f 0 y
  have cE : Continuous E := (continuous_eval_const _).comp (continuous_apply _)
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    tendsto_standardAiryEdgeBrownianMelonLaw cE
  obtain ⟨j,hj⟩ := exists_eventually_measure_abs_ge_le_of_weakLimit h hε
  refine ⟨j,?_⟩
  have hTime : ∀ᶠ d in atTop, 0 ≤ standardBrownianEdgeTime d y := by
    have h := (tendsto_standardAiryEdgeBrownianSource 0).eventually_le_atBot y
    filter_upwards [h] with d hd
    let N : ℝ := (d:ℝ)+1
    let τ := 2*N^(2/3:ℝ)
    have hτ : 0 < τ := by unfold τ N; positivity
    change 0-N/τ ≤ y at hd
    have hh := mul_le_mul_of_nonneg_left hd hτ.le
    rw [zero_sub,mul_neg,mul_div_cancel₀ _ hτ.ne'] at hh
    change 0 ≤ N+τ*y
    linarith only [hh]
  filter_upwards [hj,hTime] with d hd hT
  have hEq := map_standardRawRectangle_value d y (q d) hT
  rw [ProbabilityMeasure.toMeasure_map,← hEq] at hd
  have mV : Measurable (fun z ↦ standardBrownianEdgeValue d y z) :=
    (measurable_id.const_mul _).sub_const _ |>.sub_const _
  have mP : Measurable (fun p ↦ standardBrownianEdgeValue d y (lineEnsembleLastPassage
      (brownianMelonDriverLines p) 0 d (q d) ((q d:ℝ)+standardBrownianEdgeTime d y))) :=
    mV.comp (measurable_brownianMelonDriverLastPassage ..)
  rw [Measure.map_apply mP (isClosed_le continuous_const continuous_abs).measurableSet] at hd
  exact hd

/-- A raw path forced to retain its initial line up to a fixed positive
Airy source loses at least `x·(d+1)^(2/3)` with probability tending to one. -/
theorem tendsto_measure_brownianRawRectangle_retentionDeficit_le_zero
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun d : ℕ ↦
      let s := 2*((d:ℝ)+1)^(2/3:ℝ)*x
      let t := (d:ℝ)+1
      brownianMelonDriverLaw {p |
        lineEnsembleLastPassage (brownianMelonDriverLines p) 0 d 0 t ≤
          (p d s.toNNReal-p d 0)+lineEnsembleLastPassage (brownianMelonDriverLines p) 0 d s t+
            x*((d:ℝ)+1)^(2/3:ℝ)})
      atTop (𝓝 0) := by
  let N (d : ℕ) : ℝ := (d:ℝ)+1
  let s (d : ℕ) := 2*(N d)^(2/3:ℝ)*x
  let σ (d : ℕ) := (N d)^(-(1/3):ℝ)
  let μ := brownianMelonDriverLaw
  let C (d : ℕ) (p : ℕ → C(ℝ≥0,ℝ)) := σ d*p d (s d).toNNReal
  have hN (d : ℕ) : 0 < N d := by unfold N; positivity
  have hs (d : ℕ) : 0 ≤ s d := by unfold s; positivity
  have hS (d : ℕ) : (((s d).toNNReal):ℝ) = s d := Real.coe_toNNReal _ (hs d)
  have hQ (d : ℕ) : ((σ d)^2)*s d = 2*x := by
    unfold σ s
    rw [pow_two,← Real.rpow_add (hN d),show -(1/3:ℝ)+ -(1/3) = -(2/3) by norm_num]
    rw [show (N d)^(-(2/3):ℝ)*(2*(N d)^(2/3:ℝ)*x) =
      2*((N d)^(-(2/3):ℝ)*(N d)^(2/3:ℝ))*x by ring,
      ← Real.rpow_add (hN d),show -(2/3:ℝ)+2/3 = 0 by norm_num,Real.rpow_zero,mul_one]
  have hLawC (d : ℕ) : HasLaw (C d) (gaussianReal 0 (2*x).toNNReal) μ := by
    have hi : HasLaw (fun p : ℕ → C(ℝ≥0,ℝ) ↦ p d) brownianPathLaw μ :=
      ⟨(measurable_pi_apply d).aemeasurable,Measure.infinitePi_map_eval (fun _ : ℕ ↦ brownianPathLaw) d⟩
    have hE := (isBrownianReal_eval_brownianPathLaw.hasLaw_eval (s d).toNNReal).comp hi
    have h := gaussianReal_const_mul hE (σ d)
    have hV : NNReal.mk ((σ d)^2) (sq_nonneg _) * (s d).toNNReal = (2*x).toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_mul,hS,Real.coe_toNNReal _ (by positivity)]
      exact hQ d
    rwa [mul_zero,hV] at h
  have hZ (d : ℕ) : ∀ᵐ p ∂μ, p d 0 = 0 := by
    have hMap : μ.map (fun p ↦ p d) = brownianPathLaw :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ brownianPathLaw) d
    have h := isBrownianReal_eval_brownianPathLaw.eval_zero_ae_eq_zero
    rw [← hMap] at h
    exact ae_of_ae_map (measurable_pi_apply d).aemeasurable h
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  let η := ε/2/2
  have hη : 0 < η := ENNReal.half_pos (ENNReal.half_pos hε.ne').ne'
  obtain ⟨A,hA⟩ := exists_eventually_rawRectangleValue_tail 0 (fun _ ↦ 0) hη
  obtain ⟨B,hB⟩ := exists_eventually_rawRectangleValue_tail (-x) (fun d ↦ (s d).toNNReal) hη
  obtain ⟨K,hK⟩ := exists_eventually_measure_abs_ge_le_of_weakLimit
    (tendsto_const_nhds (x := (gaussianReal 0 (2*x).toNNReal).toProbabilityMeasure)) hη
  have hK' (d : ℕ) : μ {p | (K:ℝ) ≤ |C d p|} ≤ η := by
    have h := hK.exists.choose_spec
    change (gaussianReal 0 (2*x).toNNReal) {z : ℝ | (K:ℝ) ≤ |z|} ≤ η at h
    rw [← (hLawC d).map_eq,Measure.map_apply_of_aemeasurable (hLawC d).aemeasurable
      (isClosed_le continuous_const continuous_abs).measurableSet] at h
    exact h
  have hDiv : Tendsto (fun d : ℕ ↦ (N d)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [hA,hB,hDiv.eventually_gt_atTop ((A+B+K)/x)] with d hAd hBd hd
  let D := {p : ℕ → C(ℝ≥0,ℝ) | lineEnsembleLastPassage (brownianMelonDriverLines p) 0 d 0 (N d) ≤
    (p d (s d).toNNReal-p d 0)+lineEnsembleLastPassage (brownianMelonDriverLines p) 0 d (s d) (N d)+
      x*(N d)^(2/3:ℝ)}
  let U (p : ℕ → C(ℝ≥0,ℝ)) := standardBrownianEdgeValue d 0
    (lineEnsembleLastPassage (brownianMelonDriverLines p) 0 d 0 (N d))
  let V (p : ℕ → C(ℝ≥0,ℝ)) := standardBrownianEdgeValue d (-x)
    (lineEnsembleLastPassage (brownianMelonDriverLines p) 0 d (s d) (N d))
  let F := {p | A ≤ |U p|}
  let G := {p | B ≤ |V p|}
  let H := {p | (K:ℝ) ≤ |C d p|}
  have hAd' : μ F ≤ η := by
    simpa only [F,U,standardBrownianEdgeTime,mul_zero,add_zero,NNReal.coe_zero,zero_add,N] using hAd
  have hBd' : μ G ≤ η := by
    have hsT : (s d)+standardBrownianEdgeTime d (-x) = N d := by
      simp only [standardBrownianEdgeTime,s,N]; ring
    rw [hS,hsT] at hBd
    exact hBd
  have hD : ∀ᵐ p ∂μ, p ∈ D → p ∈ (F∪G)∪H := by
    filter_upwards [hZ d] with p hp h
    by_contra hn
    simp only [mem_union,not_or] at hn
    have hU : |U p| < A := lt_of_not_ge hn.1.1
    have hV : |V p| < B := lt_of_not_ge hn.1.2
    have hC : |C d p| < K := lt_of_not_ge hn.2
    have hScale : σ d*(N d)^(2/3:ℝ) = (N d)^(1/3:ℝ) := by
      unfold σ
      rw [← Real.rpow_add (hN d), show -(1/3:ℝ)+2/3 = 1/3 by norm_num]
    have hR : U p-V p ≤ C d p-x*(N d)^(1/3:ℝ) := by
      change lineEnsembleLastPassage _ _ _ _ _ ≤ _ at h
      have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ σ d from Real.rpow_nonneg (hN d).le _)
      rw [hp,sub_zero,mul_add,mul_add,show σ d*(x*(N d)^(2/3:ℝ)) = x*(σ d*(N d)^(2/3:ℝ)) by ring,
        hScale] at h'
      unfold U V C standardBrownianEdgeValue σ N at *
      linarith only [h']
    have hbig : A+B+K < x*(N d)^(1/3:ℝ) :=
      ((div_lt_iff₀ hx).mp hd).trans_eq (mul_comm _ _)
    linarith only [(abs_lt.mp hU).1,(abs_lt.mp hV).2,(abs_lt.mp hC).2,hR,hbig]
  have hμ : μ D ≤ η+η+η := ((measure_mono_ae hD).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))).trans
      (add_le_add (add_le_add hAd' hBd') (hK' d))
  have hη' : η+η+η ≤ ε := by
    calc
      _ ≤ (η+η)+(η+η) := add_le_add le_rfl le_self_add
      _ = ε := by simp only [η,ENNReal.add_halves]
  exact hμ.trans hη'

/-- Exact retention of the initial raw line is correspondingly rare. -/
theorem tendsto_measure_brownianRawRectangle_retained_start_zero
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun d : ℕ ↦
      let s := 2*((d:ℝ)+1)^(2/3:ℝ)*x
      let t := (d:ℝ)+1
      brownianMelonDriverLaw {p |
        lineEnsembleLastPassage (brownianMelonDriverLines p) 0 d 0 t =
          (p d s.toNNReal-p d 0)+lineEnsembleLastPassage (brownianMelonDriverLines p) 0 d s t})
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measure_brownianRawRectangle_retentionDeficit_le_zero hx) (fun _ ↦ zero_le) ?_
  intro d
  apply measure_mono
  intro p hp
  exact hp.le.trans (le_add_of_nonneg_right (by positivity))

/-- For a fixed remaining rank and a positive Airy source, a chain of
first-sweep records ending at the proposed coarse cutoff has probability
tending to zero as the dimension of the Brownian melon goes to infinity. -/
theorem tendsto_measure_brownianMelonSweepRecordChain_zero
    (n : ℕ) {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦ brownianMelonDriverLaw {w |
        ∃ X : ℕ → ℝ, Monotone X ∧
          (2*((k:ℝ)+1)^(2/3:ℝ))*x ≤ X 0 ∧
          X (k-n) ≤ standardBrownianEdgeTime k (-c*Real.sqrt (((n+1:ℕ):ℝ)/x)) ∧
          brownianMelonSweepRecords k (k-n) X w}) atTop (𝓝 0) := by
  let τ (k : ℕ) : ℝ := 2*((k:ℝ)+1)^(2/3:ℝ)
  let a := c*Real.sqrt (((n+1:ℕ):ℝ)/x)
  have ha : 0 < a := mul_pos hc (Real.sqrt_pos.mpr (by positivity))
  have hAt : Tendsto τ atTop atTop := by
    exact ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).const_mul_atTop (by norm_num)
  have hGap : ∀ᶠ k in atTop, (n:ℝ) ≤ τ k*a := (hAt.atTop_mul_const ha).eventually_ge_atTop n
  have hSub : Tendsto (fun k : ℕ ↦ k-n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro d
    filter_upwards [eventually_ge_atTop (d+n)] with k hk
    omega
  have hRetain := (tendsto_measure_brownianRawRectangle_retained_start_zero hx).comp hSub
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRetain
    (Eventually.of_forall fun _ ↦ zero_le)
  filter_upwards [hGap,eventually_ge_atTop n] with k hG hk
  let d := k-n
  let s := τ d*x
  let t : ℝ := (d:ℝ)+1
  let Q (w : ℕ → C(ℝ≥0,ℝ)) i := w (n+i)
  let D : Set (ℕ → C(ℝ≥0,ℝ)) := {w |
    lineEnsembleLastPassage (brownianMelonDriverLines w) 0 d 0 t =
      (w d s.toNNReal-w d 0)+lineEnsembleLastPassage (brownianMelonDriverLines w) 0 d s t}
  have mD : MeasurableSet D := measurableSet_eq_fun (measurable_brownianMelonDriverLastPassage ..)
    ((((ContinuousMap.measurable_eval s.toNNReal).comp (measurable_pi_apply d)).sub
      ((ContinuousMap.measurable_eval 0).comp (measurable_pi_apply d))).add
      (measurable_brownianMelonDriverLastPassage ..))
  have hQ : brownianMelonDriverLaw (Q ⁻¹' D) = brownianMelonDriverLaw D := by
    rw [← Measure.map_apply (Measurable.of_eval fun i ↦ measurable_pi_apply (n+i)) mD,
      map_brownianMelonDriverLaw_shiftRank n]
  change _ ≤ brownianMelonDriverLaw D
  rw [← hQ]
  apply measure_mono
  rintro w ⟨X,hX,hStart,hEnd,hR⟩
  have hdk : d ≤ k := Nat.sub_le ..
  have hS : 0 ≤ s := by unfold s τ; positivity
  have hS' : s ≤ τ k*x := by
    unfold s τ
    gcongr
  have hK : standardBrownianEdgeTime k (-a) ≤ t := by
    have hD : (d:ℝ) = k-n := by unfold d; exact Nat.cast_sub hk
    change (k:ℝ)+1 + τ k*(-a) ≤ (d:ℝ)+1
    rw [hD,mul_neg]
    linarith only [hG]
  have hXT : X d ≤ t := hEnd.trans (by simpa only [a,neg_mul] using hK)
  have hST : s ≤ t := (hS'.trans hStart).trans ((hX (Nat.zero_le d)).trans hXT)
  have h := brownianMelonSweepRecords_retain_raw_start k d hdk w hS X hX (hS'.trans hStart) hXT hR
  have hBase : k-d = n := by dsimp [d]; omega
  have hLine : n+d = k := Nat.add_sub_of_le hk
  rw [hBase,lineEnsembleLastPassage_reindex_rank _ n d (hS.trans hST),
    lineEnsembleLastPassage_reindex_rank _ n d hST] at h
  change Q w ∈ D
  change lineEnsembleLastPassage (fun i ↦ brownianMelonDriverLines w (n+i)) 0 d 0 t =
    (w (n+d) s.toNNReal-w (n+d) 0)+
      lineEnsembleLastPassage (fun i ↦ brownianMelonDriverLines w (n+i)) 0 d s t
  rw [hLine]
  exact h

/-- The complement of the strict record-chain event has probability
bounded away from zero at every fixed remaining rank. -/
theorem eventually_measure_brownianMelonSweepNoRecordChain_ge_threeQuarters
    (n : ℕ) {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, (3/4:ℝ≥0∞) ≤ brownianMelonDriverLaw {w |
      ¬ ∃ X : ℕ → ℝ, Monotone X ∧
        (2*((k:ℝ)+1)^(2/3:ℝ))*x ≤ X 0 ∧
        X (k-n) ≤ standardBrownianEdgeTime k (-c*Real.sqrt (((n+1:ℕ):ℝ)/x)) ∧
        brownianMelonSweepRecords k (k-n) X w} := by
  let A (k : ℕ) : Set (ℕ → C(ℝ≥0,ℝ)) := {w |
    ∃ X : ℕ → ℝ, Monotone X ∧
      (2*((k:ℝ)+1)^(2/3:ℝ))*x ≤ X 0 ∧
      X (k-n) ≤ standardBrownianEdgeTime k (-c*Real.sqrt (((n+1:ℕ):ℝ)/x)) ∧
      brownianMelonSweepRecords k (k-n) X w}
  have h : Tendsto (fun k ↦ brownianMelonDriverLaw (A k)) atTop (𝓝 0) :=
    tendsto_measure_brownianMelonSweepRecordChain_zero n hx hc
  filter_upwards [h.eventually_lt_const (show (0:ℝ≥0∞) < 1/4 by norm_num)] with k hk
  have hU := measure_union_le (μ := brownianMelonDriverLaw) (A k) (A k)ᶜ
  rw [union_compl_self,measure_univ] at hU
  have hB := hU.trans (add_le_add hk.le (le_refl (brownianMelonDriverLaw (A k)ᶜ)))
  change (3/4:ℝ≥0∞) ≤ brownianMelonDriverLaw (A k)ᶜ
  apply (ENNReal.add_le_add_iff_left (by norm_num : (1/4:ℝ≥0∞) ≠ ∞)).mp
  calc
    _ = 1 := by
      have h : (1/4:ℝ≥0)+3/4 = 1 := by norm_num
      have he := congrArg (fun a : ℝ≥0 ↦ (a:ℝ≥0∞)) h
      simpa only [ENNReal.coe_add,ENNReal.coe_div (by norm_num : (4:ℝ≥0) ≠ 0),
        ENNReal.coe_one,ENNReal.coe_ofNat] using he
    _ ≤ _ := hB

end HalfSpaceKPZ.Polymer
