import SixVertexJams.AiryFredholmGap

/-!
# The one-point GUE Tracy–Widom law

The singleton-time Fredholm series is written with the standard Airy
kernel on a real half-line. It determines every one-point top marginal.
-/

namespace SixVertexJams.Airy

open MeasureTheory Set LineEnsemble
open scoped ENNReal

noncomputable section

def airyKernel (x y : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), ai (x + u) * ai (y + u)

@[simp] theorem extendedKernel_same_time (t x y : ℝ) : extendedKernel t x t y = airyKernel x y := by
  simp [extendedKernel, airyKernel]

def airyDeterminant (n : ℕ) (z : Fin n → ℝ) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin n => airyKernel (z i) (z j))

def tracyWidomGUECDF (s : ℝ) : ℝ :=
  ∑' n : ℕ, (-1 : ℝ) ^ n *
    ((∫ z : Fin n → ℝ in univ.pi (fun _ : Fin n => Ioi s),
      airyDeterminant n z ∂(Measure.pi (fun _ : Fin n => (volume : Measure ℝ)))) /
      (n.factorial : ℝ))

open Classical in
theorem map_finiteTimeIntensity_singleton (t : ℝ) :
    (finiteTimeIntensity ({t} : Finset ℝ)).map Prod.snd = (volume : Measure ℝ) := by
  let t₀ : ({t} : Finset ℝ) := ⟨t, Finset.mem_singleton_self t⟩
  have he : (univ : Set ({t} : Finset ℝ)) = {t₀} := by
    ext x
    have hx : x.val = t := Finset.mem_singleton.mp x.prop
    simp only [mem_univ, mem_singleton_iff, true_iff]
    exact Subtype.ext hx
  rw [finiteTimeIntensity, Measure.map_snd_prod, he, Measure.count_singleton, one_smul]

open Classical in
theorem regionCorrelationIntegral_singleton (t s : ℝ) (n : ℕ) :
    regionCorrelationIntegral ({t} : Finset ℝ) (upperRegion ({t} : Finset ℝ) (fun _ => s)) n =
      ∫ z : Fin n → ℝ in univ.pi (fun _ : Fin n => Ioi s),
        airyDeterminant n z ∂(Measure.pi (fun _ : Fin n => (volume : Measure ℝ))) := by
  let T := ({t} : Finset ℝ)
  let q := Measure.pi (fun _ : Fin n => finiteTimeIntensity T)
  let v := Measure.pi (fun _ : Fin n => (volume : Measure ℝ))
  let E (z : Fin n → T × ℝ) (i : Fin n) := (z i).2
  let J := univ.pi (fun _ : Fin n => Ioi s)
  let I := univ.pi (fun _ : Fin n => upperRegion T (fun _ => s))
  have hE : Measurable E := Measurable.of_eval fun _ => measurable_snd.comp (measurable_pi_apply _)
  have hJ : MeasurableSet J := MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  have hPre : E ⁻¹' J = I := by
    ext z
    simp [I, J, E, upperRegion]
  have hFinite : ∀ _ : Fin n, SigmaFinite ((finiteTimeIntensity T).map (Prod.snd : T × ℝ → ℝ)) := fun _ => by
    rw [map_finiteTimeIntensity_singleton t]
    infer_instance
  have hMap : q.map E = v := by
    have h := Measure.pi_map_pi (μ := fun _ : Fin n => finiteTimeIntensity T) (hμ := hFinite)
      (f := fun _ => (Prod.snd : T × ℝ → ℝ)) (fun _ => measurable_snd.aemeasurable)
    have hS : (finiteTimeIntensity T).map (Prod.snd : T × ℝ → ℝ) = volume :=
      map_finiteTimeIntensity_singleton t
    change q.map E = Measure.pi (fun _ : Fin n => (finiteTimeIntensity T).map
      (Prod.snd : T × ℝ → ℝ)) at h
    rw [hS] at h
    exact h
  have hMapRes : (q.restrict I).map E = v.restrict J := by
    rw [← hPre, ← Measure.restrict_map hE hJ, hMap]
  let lift (z : Fin n → ℝ) (i : Fin n) : T × ℝ :=
    (⟨t, Finset.mem_singleton_self t⟩, z i)
  have hLift : Measurable lift := Measurable.of_eval fun _ => measurable_const.prodMk (measurable_pi_apply _)
  have hD : Measurable (airyDeterminant n) := by
    have h := (measurable_correlationDensity T n).comp hLift
    unfold airyDeterminant
    simpa only [Function.comp_def, correlationDensity, lift, extendedKernel_same_time] using h
  change (∫ z, correlationDensity T n z ∂q.restrict I) = ∫ z, airyDeterminant n z ∂v.restrict J
  rw [← hMapRes, integral_map hE.aemeasurable hD.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with z
  unfold correlationDensity airyDeterminant E
  congr 1
  funext i j
  have hTime (i : Fin n) : (z i).1.val = t := Finset.mem_singleton.mp (z i).1.prop
  simp only [Matrix.of_apply, hTime i, hTime j, extendedKernel_same_time]

/-- The Airy top curve has the GUE Tracy–Widom distribution at every time. -/
theorem probability_top_le_eq_tracyWidomGUECDF {μ : Measure Ensemble}
    (hμ : IsStationaryAiryLaw μ) (t s : ℝ) :
    μ.real {L | L 0 t ≤ s} = tracyWidomGUECDF s := by
  classical
  have h := airy_top_jointCDF_hasSum hμ ({t} : Finset ℝ) (fun _ => s)
  simp_rw [regionCorrelationIntegral_singleton t s] at h
  have he : {L : Ensemble | ∀ z : ({t} : Finset ℝ), L 0 z.val ≤ s} = {L | L 0 t ≤ s} := by
    ext L
    constructor
    · intro hL
      exact hL (⟨t, Finset.mem_singleton_self t⟩ : ({t} : Finset ℝ))
    · intro hL z
      have hz : z.val = t := Finset.mem_singleton.mp z.prop
      exact hz.symm ▸ (show L 0 t ≤ s from hL)
  rw [he] at h
  exact h.tsum_eq.symm

end

end SixVertexJams.Airy
