module

public import HalfSpaceKPZ.Polymer.BrownianQueueGrid
public import HalfSpaceKPZ.Polymer.BrownianPitmanContinuousLaw
import HalfSpaceKPZ.Probability.MarkedPathLaws
import Mathlib.Data.Finset.Sort

/-! # Continuous Brownian queue output and the terminal workload -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- Continuous reflected Brownian queue output on the variance-one clock. -/
@[expose] def brownianQueueOutput (b : ℝ) (x : ℝ × C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
  ⟨fun t ↦ (brownianQueueStep b t x).2,by
    let P := addBrownianLinearDrift b x.2
    have hL : Continuous (fun t ↦ max 0 (brownianRunningMaximum t P-x.1)) :=
      continuous_const.max ((continuous_brownianRunningMaximum P).sub continuous_const)
    exact (hL.const_mul 2).sub P.continuous⟩

theorem measurable_brownianQueueOutput (b : ℝ) : Measurable (brownianQueueOutput b) :=
  ContinuousMap.measurable_iff_eval.mpr fun t ↦ measurable_snd.comp (measurable_brownianQueueStep b t)

private theorem ae_nonnegative_expWorkload (b : ℝ) : ∀ᵐ q ∂expMeasure (2*b), 0 ≤ q := by
  rw [ae_iff]
  change volume.withDensity (exponentialPDF (2*b)) {q | ¬0 ≤ q} = 0
  rw [show {q : ℝ | ¬ 0 ≤ q} = Iio 0 by ext; simp,withDensity_apply _ measurableSet_Iio]
  exact lintegral_exponentialPDF_of_nonpos le_rfl

/-- Scalar Brownian Burke law on the full compact window. The terminal
workload is independent of the entire output path up to that terminal,
and the output is Brownian with the same drift parameter as the input. -/
theorem map_brownianQueueOutput_workload_prod {b : ℝ} (hb : 0 < b) {T : ℝ≥0} (hT : 0 < T) :
    ((expMeasure (2*b)).prod brownianPathLaw).map (fun x : ℝ × C(ℝ≥0,ℝ) ↦
      ((brownianQueueOutput b x).restrict (Iic T),(brownianQueueStep b T x).1)) =
      (brownianPathLaw.map (fun p ↦ (addBrownianLinearDrift b p).restrict (Iic T))).prod (expMeasure (2*b)) := by
  classical
  let D := Iic T
  let z₀ : D := ⟨0,hT.le⟩
  let R : C(ℝ≥0,ℝ) → C(D,ℝ) := ContinuousMap.restrict (Iic T)
  let Q := (expMeasure (2*b)).prod brownianPathLaw
  let F (x : ℝ × C(ℝ≥0,ℝ)) := (R (brownianQueueOutput b x),(brownianQueueStep b T x).1)
  let G (p : C(ℝ≥0,ℝ)) := R (addBrownianLinearDrift b p)
  let μ := Q.map F
  let η := brownianPathLaw.map G
  let ν := η.prod (expMeasure (2*b))
  have hExp : IsProbabilityMeasure (expMeasure (2*b)) := isProbabilityMeasure_expMeasure (by positivity)
  have mR : Measurable R := (ContinuousMap.continuous_restrict _).measurable
  have mF : Measurable F := (mR.comp (measurable_brownianQueueOutput b)).prodMk
    (measurable_fst.comp (measurable_brownianQueueStep b T))
  have mG : Measurable G := mR.comp (measurable_addBrownianLinearDrift b)
  have m0 : MeasurableSet {z : C(D,ℝ) × ℝ | z.1 z₀ = 0} :=
    measurableSet_eq_fun ((ContinuousMap.measurable_eval z₀).comp measurable_fst) measurable_const
  have hZeroμ : ∀ᵐ z ∂μ, z.1 z₀ = 0 := by
    rw [ae_map_iff mF.aemeasurable m0]
    have hB : ∀ᵐ p ∂brownianPathLaw, p 0 = 0 := isBrownianReal_eval_brownianPathLaw.eval_zero_ae_eq_zero
    have hQ₁ : ∀ᵐ x ∂Q, 0 ≤ x.1 := Measure.quasiMeasurePreserving_fst.ae (ae_nonnegative_expWorkload b)
    have hQ₂ : ∀ᵐ x ∂Q, x.2 0 = 0 := Measure.quasiMeasurePreserving_snd.ae hB
    filter_upwards [hQ₁,hQ₂] with x h₁ h₂
    change (brownianQueueStep b 0 x).2 = 0
    have hP : addBrownianLinearDrift b x.2 0 = 0 := by simpa [addBrownianLinearDrift] using h₂
    simp only [brownianQueueStep,brownianRunningMaximum,Icc_self,image_singleton,csSup_singleton,hP,
      zero_sub,max_eq_left (neg_nonpos.mpr h₁),mul_zero,sub_zero]
  have hZeroη : ∀ᵐ p ∂η, p z₀ = 0 := by
    rw [ae_map_iff mG.aemeasurable (measurableSet_eq_fun (ContinuousMap.measurable_eval z₀) measurable_const)]
    have hB : ∀ᵐ p ∂brownianPathLaw, p 0 = 0 := isBrownianReal_eval_brownianPathLaw.eval_zero_ae_eq_zero
    filter_upwards [hB] with p hp
    change addBrownianLinearDrift b p 0 = 0
    simpa [addBrownianLinearDrift] using hp
  have hZeroν : ∀ᵐ z ∂ν, z.1 z₀ = 0 := Measure.quasiMeasurePreserving_fst.ae hZeroη
  have hμ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map ..
  have : LocallyCompactSpace D := isClosed_Iic.locallyCompactSpace
  change μ = ν
  apply HalfSpaceKPZ.measure_eq_of_map_finset_eval_mark_eq
  intro s
  let K := insert T ((s.image Subtype.val).erase 0)
  have hKT : T ∈ K := Finset.mem_insert_self _ _
  have hKpos (u : K) : 0 < u.val := by
    rcases Finset.mem_insert.mp u.property with hu|hu
    · exact hu.symm ▸ hT
    · exact pos_iff_ne_zero.mpr (Finset.mem_erase.mp hu).1
  have hKle (u : K) : u.val ≤ T := by
    rcases Finset.mem_insert.mp u.property with hu|hu
    · exact hu.symm ▸ le_rfl
    · obtain ⟨x,_,hx⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hu).2
      exact hx ▸ x.property
  let n := K.card-1
  have hp : 0 < K.card := Finset.card_pos.mpr ⟨T,hKT⟩
  have hn : K.card = n+1 := by dsimp [n]; omega
  let e := K.orderIsoOfFin hn
  let t (i : Fin (n+1)) : D := ⟨(e i).val,hKle (e i)⟩
  have ht : StrictMono t := fun _ _ hij ↦ e.strictMono hij
  have ht₀ : 0 < (t 0).val := hKpos (e 0)
  have htT : (t (Fin.last n)).val = T := by
    apply le_antisymm (hKle _)
    have h := ht.monotone (Fin.le_last (e.symm (⟨T,hKT⟩ : K)))
    change (e (e.symm (⟨T,hKT⟩ : K))).val ≤ _ at h
    simpa only [e.apply_symm_apply] using h
  have hRead (i : s) (hi : i.val.val ≠ 0) : i.val.val ∈ K :=
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨hi,Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩⟩)
  let E (p : C(D,ℝ)) (i : Fin (n+1)) := p (t i)
  let P (q : (Fin (n+1) → ℝ) × ℝ) : (s → ℝ) × ℝ :=
    (fun i ↦ if hi : i.val.val = 0 then 0 else q.1 (e.symm ⟨i.val.val,hRead i hi⟩),q.2)
  have mE : Measurable E := Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (t i)
  have mP : Measurable P := by
    apply Measurable.prodMk _ measurable_snd
    apply Measurable.of_eval
    intro i
    by_cases hi : i.val.val = 0
    · simpa only [P,dite_eq_left hi] using (measurable_const : Measurable (fun _ : (Fin (n+1) → ℝ) × ℝ ↦ (0:ℝ)))
    · have mI : Measurable (fun q : (Fin (n+1) → ℝ) × ℝ ↦
          q.1 (e.symm ⟨i.val.val,hRead i hi⟩)) := (measurable_pi_apply _).comp measurable_fst
      simpa only [P,dite_eq_right hi] using mI
  let A (z : C(D,ℝ) × ℝ) := (s.restrict (⇑z.1),z.2)
  let H := Prod.map E (id : ℝ → ℝ)
  have mH : Measurable H := mE.prodMap measurable_id
  have he (z : C(D,ℝ) × ℝ) (hz : z.1 z₀ = 0) : A z = (P ∘ H) z := by
    refine Prod.ext ?_ rfl
    funext i
    change z.1 i.val = if hi : i.val.val = 0 then 0 else z.1 (t (e.symm ⟨i.val.val,hRead i hi⟩))
    by_cases hi : i.val.val = 0
    · rw [dite_eq_left hi,show i.val = z₀ from Subtype.ext hi,hz]
    · rw [dite_eq_right hi]
      congr 1
      apply Subtype.ext
      show i.val.val = (e (e.symm ⟨i.val.val,hRead i hi⟩)).val
      rw [e.apply_symm_apply]
  have hGrid : μ.map H = ν.map H := by
    unfold μ ν H η
    rw [Measure.map_map (mE.prodMap measurable_id) mF,← Measure.map_prod_map _ _ mE measurable_id,
      Measure.map_id,Measure.map_map mE mG]
    have h := map_brownianQueueGrid_eq_prod hb (fun i ↦ (t i).val) ht ht₀
    simp only [htT] at h
    exact h
  change μ.map A = ν.map A
  rw [Measure.map_congr (hZeroμ.mono he),Measure.map_congr (hZeroν.mono he),
    ← Measure.map_map mP mH,← Measure.map_map mP mH,hGrid]

end HalfSpaceKPZ.Polymer
