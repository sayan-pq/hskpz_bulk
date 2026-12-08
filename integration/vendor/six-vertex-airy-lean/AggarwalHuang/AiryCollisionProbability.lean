import AggarwalHuang.AiryCollisionDensity
import AggarwalHuang.AiryWeakLimit

/-!
# The cubic adjacent-gap bound on compact height ranges
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open SixVertexJams Airy LineEnsemble
open scoped ENNReal Topology

noncomputable section

def spatialBand (B δ : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc (-B) B ∧ z.2 ∈ Icc (-B) B ∧ |z.2-z.1| ≤ δ}

private theorem measurableSet_spatialBand (B δ : ℝ) : MeasurableSet (spatialBand B δ) :=
  (measurable_fst measurableSet_Icc).inter ((measurable_snd measurableSet_Icc).inter
    (measurableSet_le (measurable_snd.sub measurable_fst).abs measurable_const))

private theorem volume_prod_spatialBand_le {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) :
    ((volume : Measure ℝ).prod volume) (spatialBand B δ) ≤ ENNReal.ofReal (4*B*δ) := by
  let D : Set (ℝ × ℝ) := {z | z.1 ∈ Icc (-B) B ∧ z.2 ∈ Icc (z.1-δ) (z.1+δ)}
  have hMeas : MeasurableSet D := (measurable_fst measurableSet_Icc).inter
    ((measurableSet_le (measurable_fst.sub_const _) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.add_const _)))
  have hSub : spatialBand B δ ⊆ D := fun z hz =>
    ⟨hz.1,by
      have h := abs_le.mp hz.2.2
      exact ⟨by linarith only [h.1],by linarith only [h.2]⟩⟩
  refine (measure_mono hSub).trans_eq ?_
  rw [Measure.prod_apply hMeas]
  have hSec (x : ℝ) : (volume : Measure ℝ) ((Prod.mk x) ⁻¹' D) =
      (Icc (-B) B).indicator (fun _ => ENNReal.ofReal (2*δ)) x := by
    by_cases hx : x ∈ Icc (-B) B
    · have he : (Prod.mk x) ⁻¹' D = Icc (x-δ) (x+δ) := by
        ext z
        change (x ∈ Icc (-B) B ∧ z ∈ Icc (x-δ) (x+δ)) ↔ z ∈ Icc (x-δ) (x+δ)
        exact and_iff_right hx
      rw [indicator_of_mem hx,he,Real.volume_Icc]
      congr 1
      ring
    · have he : (Prod.mk x) ⁻¹' D = ∅ := by
        ext z
        change (x ∈ Icc (-B) B ∧ z ∈ Icc (x-δ) (x+δ)) ↔ False
        exact ⟨fun h => hx h.1,False.elim⟩
      rw [indicator_of_notMem hx,he,measure_empty]
  simp_rw [hSec,lintegral_indicator measurableSet_Icc,lintegral_const,Measure.restrict_apply_univ]
  rw [Real.volume_Icc,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private theorem map_oneTimePair (t : ℝ) :
    (Measure.pi (fun _ : Fin 2 => finiteTimeIntensity ({t} : Finset ℝ))).map
      (fun z => ((z 0).2,(z 1).2)) = (volume : Measure ℝ).prod volume := by
  let T : Finset ℝ := {t}
  let I := finiteTimeIntensity T
  letI : SigmaFinite I := by unfold I finiteTimeIntensity; infer_instance
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => T × ℝ)
  let F := Prod.map (Prod.snd : T × ℝ → ℝ) (Prod.snd : T × ℝ → ℝ)
  have hF : Measurable F := measurable_snd.prodMap measurable_snd
  change (Measure.pi (fun _ : Fin 2 => I)).map (F ∘ e) = _
  rw [← Measure.map_map hF e.measurable,(measurePreserving_piFinTwo (fun _ : Fin 2 => I)).map_eq,
    ← Measure.map_prod_map I I measurable_snd measurable_snd]
  simp only [I,T,map_finiteTimeIntensity_singleton]

private theorem oneTimePair_density_le {t : ℝ} {C B : ℝ}
    (h : ∀ x ≥ -B, ∀ y ≥ -B, airyKernel x x*airyKernel y y-(airyKernel x y)^2 ≤ C*(y-x)^2)
    {z : Fin 2 → ({t} : Finset ℝ) × ℝ} {δ : ℝ} (hC : 0 ≤ C)
    (hz : ((z 0).2,(z 1).2) ∈ spatialBand B δ) :
    correlationDensity ({t} : Finset ℝ) 2 z ≤ C*δ^2 := by
  have hT (i : Fin 2) : (z i).1.val = t := Finset.mem_singleton.mp (z i).1.property
  unfold correlationDensity
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply,hT,extendedKernel_same_time]
  rw [airyKernel_symm (z 1).2 (z 0).2,← pow_two]
  have hGap : ((z 1).2-(z 0).2)^2 ≤ δ^2 := by
    rw [← sq_abs ((z 1).2-(z 0).2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hz.2.2 2
  exact (h (z 0).2 hz.1.1 (z 1).2 hz.2.1.1).trans (mul_le_mul_of_nonneg_left hGap hC)

/-- The first two particles in any ordered adjacent pair obey the same
cubic bound, uniformly over its rank and the observation time. -/
theorem exists_adjacentGap_cubic_band_bound_of_weakSoftEdge {A : ProbabilityMeasure Ensemble}
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hWeak : Tendsto (softEdgeEnsembleLaw ∘ φ) atTop (𝓝 A))
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ D ≥ 0, ∀ (j : ℕ) (t δ : ℝ), 0 ≤ δ →
      (A : Measure Ensemble) {L | (L j t,L (j+1) t) ∈ spatialBand B δ} ≤ ENNReal.ofReal (D*δ^3) := by
  obtain ⟨C,hC,hDensity⟩ := exists_airyTwoPointDensity_quadratic_bound (-B)
  refine ⟨4*B*C,by positivity,fun j t δ hδ => ?_⟩
  let T : Finset ℝ := {t}
  let t₀ : T := ⟨t,Finset.mem_singleton_self t⟩
  let ν := Measure.pi (fun _ : Fin 2 => finiteTimeIntensity T)
  let R (z : Fin 2 → T × ℝ) := ((z 0).2,(z 1).2)
  let W := R ⁻¹' spatialBand B δ
  have hR : Measurable R := (measurable_snd.comp (measurable_pi_apply _)).prodMk
    (measurable_snd.comp (measurable_pi_apply _))
  have hW : MeasurableSet W := hR (measurableSet_spatialBand _ _)
  let f := W.indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hW
  let E : Set Ensemble := {L | (L j t,L (j+1) t) ∈ spatialBand B δ}
  have hE : MeasurableSet E :=
    ((measurable_eval j t).prodMk (measurable_eval (j+1) t)) (measurableSet_spatialBand _ _)
  have hLE (L : Ensemble) : E.indicator (fun _ => (1:ℝ≥0∞)) L ≤ sumDistinctPoints T 2 L f := by
    by_cases h : L ∈ E
    · rw [indicator_of_mem h,sumDistinctPoints]
      let z : Fin 2 → T × ℕ := ![(t₀,j),(t₀,j+1)]
      have hz : Function.Injective z := by
        intro i l hil
        fin_cases i <;> fin_cases l <;> simp_all [z]
      have hZW : (fun i : Fin 2 => ((z i).1,L (z i).2 (z i).1.val)) ∈ W := h
      exact (show 1 = (if Function.Injective z then
        f (fun i => ((z i).1,L (z i).2 (z i).1.val)) else 0) by
        simp only [f,if_pos hz,indicator_of_mem hZW]).le.trans (ENNReal.le_tsum (f := fun z : Fin 2 → T × ℕ =>
          if Function.Injective z then f (fun i => ((z i).1,L (z i).2 (z i).1.val)) else 0) z)
    · rw [indicator_of_notMem h]
      exact zero_le
  have hLower := lintegral_mono (μ := (A : Measure Ensemble)) hLE
  rw [lintegral_indicator hE,setLIntegral_one,(extendedAiryDeterminantal_of_weakSoftEdge hφ hWeak T 2).2 f hf] at hLower
  have hBound : ∀ z : Fin 2 → T × ℝ,
      f z*ENNReal.ofReal (correlationDensity T 2 z) ≤
        W.indicator (fun _ => ENNReal.ofReal (C*δ^2)) z := by
    intro z
    by_cases hz : z ∈ W
    · simp only [f,indicator_of_mem hz,one_mul]
      exact ENNReal.ofReal_le_ofReal (oneTimePair_density_le hDensity hC hz)
    · simp only [f,indicator_of_notMem hz,zero_mul,le_rfl]
  refine hLower.trans ((lintegral_mono hBound).trans ?_)
  rw [lintegral_indicator hW,lintegral_const,Measure.restrict_apply_univ]
  have hMass : ν W ≤ ENNReal.ofReal (4*B*δ) := by
    change ν (R ⁻¹' spatialBand B δ) ≤ _
    rw [← Measure.map_apply hR (measurableSet_spatialBand _ _),
      show ν.map R = volume.prod volume from map_oneTimePair t]
    exact volume_prod_spatialBand_le hB hδ
  refine (mul_le_mul_right hMass _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end

end AggarwalHuang
