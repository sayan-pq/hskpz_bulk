module

public import HalfSpaceKPZ.Polymer.TropicalMarkedReadoutLimit
public import HalfSpaceKPZ.Polymer.BrownianMelonDysonLaw
public import HalfSpaceKPZ.Probability.WeakConvergenceVaryingMap

/-! # The arbitrary-width Brownian terminal fiber on an observed grid -/

noncomputable section
public section

open Filter MeasureTheory Set HalfSpaceKPZ
open scoped NNReal Topology BoundedContinuousFunction

namespace HalfSpaceKPZ.Polymer

/-- Average over the real hidden array in the fiber of a visible increasing
row. Lebesgue measure uses the unshifted descending shape coordinates. -/
@[expose] def tropicalBrownianTerminalFiberMean {m : ℕ}
    (F : (TropicalHiddenIndex m → ℝ) → ℝ) (y : Fin m → ℝ) : ℝ :=
  let S := tropicalHiddenFiber (fun i ↦ y i.rev)
  (∫ z in S, F z) / volume.real S

theorem measurable_tropicalBrownianTerminalFiberMean {m : ℕ}
    (F : (TropicalHiddenIndex m → ℝ) →ᵇ ℝ) :
    Measurable (tropicalBrownianTerminalFiberMean F) := by
  let Y := Fin m → ℝ
  let X := TropicalHiddenIndex m → ℝ
  let S : Set (Y × X) := {z | z.2 ∈ tropicalHiddenFiber (fun i ↦ z.1 i.rev)}
  have hS : MeasurableSet S := ((isClosed_tropicalHiddenInterlaces_joint m).preimage
    ((continuous_pi fun i ↦ (continuous_apply i.rev).comp continuous_fst).prodMk continuous_snd)).measurableSet
  have hInt (J : X →ᵇ ℝ) : Measurable (fun y : Y ↦ ∫ z in tropicalHiddenFiber (fun i ↦ y i.rev), J z) := by
    simp_rw [← integral_indicator (isClosed_tropicalHiddenFiber _).measurableSet]
    exact ((J.measurable.comp measurable_snd).indicator hS).stronglyMeasurable.integral_prod_right'.measurable
  unfold tropicalBrownianTerminalFiberMean
  apply (hInt F).div
  have he : (fun y : Y ↦ ∫ z in tropicalHiddenFiber (fun i ↦ y i.rev), (1 : X →ᵇ ℝ) z) =
      (fun y ↦ volume.real (tropicalHiddenFiber (fun i ↦ y i.rev))) := by
    funext y
    change (∫ z in tropicalHiddenFiber (fun i ↦ y i.rev), (1:ℝ)) = _
    rw [setIntegral_const,smul_eq_mul,mul_one]
  rw [← he]
  exact hInt 1

theorem tropicalBrownianTerminalFiberMean_unit {m : ℕ}
    (F : (TropicalHiddenIndex m → ℝ) →ᵇ ℝ) (hF : ∀ z, F z ∈ Icc (0:ℝ) 1)
    (y : Fin m → ℝ) : tropicalBrownianTerminalFiberMean F y ∈ Icc (0:ℝ) 1 := by
  let S := tropicalHiddenFiber (fun i ↦ y i.rev)
  let D : Set (TropicalHiddenIndex m → ℝ) := univ.pi (fun _ ↦ Icc (-‖y‖) ‖y‖)
  have hDc : IsCompact D := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hSub : S ⊆ D := tropicalHiddenFiber_subset_box fun i ↦ abs_le.mp (norm_le_pi_norm y i.rev)
  have hVol : volume S < ⊤ := (measure_mono hSub).trans_lt hDc.measure_lt_top
  have : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hVol⟩
  refine ⟨div_nonneg (integral_nonneg (fun z ↦ (hF z).1)) ENNReal.toReal_nonneg,?_⟩
  by_cases hS : volume.real S = 0
  · simp only [tropicalBrownianTerminalFiberMean,S,hS,div_zero,zero_le_one]
  · apply (div_le_one (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hS))).mpr
    have h := integral_mono (F.integrable (μ := volume.restrict S)) (integrable_const (1:ℝ))
      (fun z ↦ (hF z).2)
    simpa only [integral_const,Measure.restrict_apply_univ,smul_eq_mul,mul_one,measureReal_def] using h

/-- The visible part of the native marked grid is the exact Dyson grid. -/
theorem map_brownianMarkedReadout_fst_eq_dysonGrid (d r : ℕ)
    (t : Fin (r+1) → ℝ≥0) (ht : StrictMono t) (hPos : ∀ j, 0 < t j) :
    (brownianRankedDriverLaw d).toMeasure.map (fun f ↦ (tropicalBrownianMarkedReadout t (t (Fin.last r)) f).1) =
      brownianDysonPositiveGridMeasure (fun j ↦ (t j:ℝ)) := by
  let G (f : C(Fin (d+1) × ℝ,ℝ)) (j : Fin (r+1)) (i : Fin (d+1)) := f (i.rev,(t j:ℝ))
  have mG : Measurable G := Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦
    ContinuousMap.measurable_eval _
  change (brownianRankedDriverLaw d).toMeasure.map (G ∘ tropicalNativeMelonPath d) = _
  rw [← Measure.map_map mG (continuous_tropicalNativeMelonPath d).measurable,
    ← ProbabilityMeasure.toMeasure_map,← tropicalBrownianMelonLaw,
    ← map_brownianMelonDriverLaw_grid_eq_tropicalBrownianMelonLaw d (fun j ↦ (t j:ℝ))]
  exact brownianMelonDysonGridIdentity d r _ (fun _ _ hij ↦ NNReal.coe_lt_coe.mpr (ht hij))
    (fun i ↦ NNReal.coe_pos.mpr (hPos i))

theorem brownianMarkedReadout_terminal_strict (d r : ℕ)
    (t : Fin (r+1) → ℝ≥0) (ht : StrictMono t) (hPos : ∀ j, 0 < t j) :
    ∀ᵐ z ∂((brownianRankedDriverLaw d).toMeasure.map (fun f ↦
      (tropicalBrownianMarkedReadout t (t (Fin.last r)) f).1)), StrictMono (z (Fin.last r)) := by
  rw [map_brownianMarkedReadout_fst_eq_dysonGrid d r t ht hPos,brownianDysonPositiveGridMeasure]
  have h := ae_restrict_mem (μ := volume) (measurableSet_strictOUGridChamber (J := Fin (r+1)) (n := d+1))
  exact (h.filter_mono (withDensity_absolutelyContinuous _ _).ae_le).mono
    fun z hz ↦ hz (Fin.last r)

private theorem tropicalDysonPhysicalTerminal_append {d : ℕ}
    (p q : TropicalDysonPhysicalGrid d) (s : ℝ≥0) :
    tropicalDysonPhysicalTerminal (p++q) s =
      tropicalDysonPhysicalTerminal q (tropicalDysonPhysicalTerminal p s) := by
  induction p generalizing s with
  | nil => rfl
  | cons p ps ih => exact ih p.1

/-- Conditional terminal fiber identity for the actual arbitrary-width
Brownian melon on its whole finite visible grid, tested by bounded
continuous visible and hidden observables. -/
theorem integral_tropicalBrownianMarkedReadout_terminalFiber (d r : ℕ)
    (t : Fin (r+1) → ℝ≥0) (ht : StrictMono t) (hPos : ∀ j, 0 < t j)
    (G : (j : Fin (r+1)) → ((Fin (d+1) → ℝ) →ᵇ ℝ))
    (hG : ∀ j y, G j y ∈ Icc (0:ℝ) 1)
    (F : (TropicalHiddenIndex (d+1) → ℝ) →ᵇ ℝ) (hF : ∀ z, F z ∈ Icc (0:ℝ) 1) :
    (∫ z, (∏ j, G j (z.1 j))*F z.2
      ∂((brownianRankedDriverLaw d).map (tropicalBrownianMarkedReadout t (t (Fin.last r)))).toMeasure) =
    ∫ y, (∏ j, G j (y j))*tropicalBrownianTerminalFiberMean F (y (Fin.last r))
      ∂brownianDysonPositiveGridMeasure (fun j ↦ (t j:ℝ)) := by
  let T := t (Fin.last r)
  let V := Fin (r+1) → Fin (d+1) → ℝ
  let Z := TropicalHiddenIndex (d+1) → ℝ
  let E := C(Fin (d+1) × ℝ,ℝ)
  let νN (N : ℕ) := (tropicalPoissonClockLaw d).map
    (fun ω j ↦ tropicalChronologicalDysonReadout N (t j) ω)
  let ν := (brownianRankedDriverLaw d).map (fun f ↦ (tropicalBrownianMarkedReadout t T f).1)
  let μN (N : ℕ) := (tropicalPoissonClockLaw d).map (tropicalChronologicalMarkedReadout N t T)
  let μ := (brownianRankedDriverLaw d).map (tropicalBrownianMarkedReadout t T)
  let U : V →ᵇ ℝ := ∏ j, (G j).compContinuous ⟨fun x ↦ x j,continuous_apply j⟩
  let J : (V × Z) →ᵇ ℝ := U.compContinuous ⟨Prod.fst,continuous_fst⟩ *
    F.compContinuous ⟨Prod.snd,continuous_snd⟩
  have hU (y : V) : U y = ∏ j, G j (y j) := by simp [U]
  have hJ (z : V × Z) : J z = U z.1*F z.2 := rfl
  have hUnit (y : V) : U y ∈ Icc (0:ℝ) 1 := by
    rw [hU]
    exact ⟨Finset.prod_nonneg fun j _ ↦ (hG j _).1,
      Finset.prod_le_one₀ (fun j _ ↦ (hG j _).1) (fun j _ ↦ (hG j _).2)⟩
  have hMarked := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_tropicalChronologicalMarkedReadout d t T) J
  have mνN (N : ℕ) : Measurable (fun (ω : ℕ → TropicalWord d) (j : Fin (r+1)) ↦
      tropicalChronologicalDysonReadout N (t j) ω) :=
    Measurable.of_eval fun j ↦ measurable_tropicalChronologicalDysonReadout N (t j)
  let m (N : ℕ) := N*N
  have hm (R : ℕ) : ∀ᶠ N : ℕ in atTop, N*R<m N := by
    filter_upwards [eventually_gt_atTop R] with N hN
    exact Nat.mul_lt_mul_of_pos_left hN (Nat.zero_lt_of_lt hN)
  have hν : Tendsto νN atTop (𝓝 ν) := by
    have h := tendsto_tropicalChronologicalDysonReadout d hm t
    let P (f : E) (j : Fin (r+1)) (i : Fin (d+1)) := f (i.rev,(t j:ℝ))
    have mP : Measurable P := Measurable.of_eval fun j ↦
      Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval _
    have hMap : (tropicalBrownianMelonLaw d).map P = ν := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [tropicalBrownianMelonLaw,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
        ProbabilityMeasure.toMeasure_map,Measure.map_map mP (continuous_tropicalNativeMelonPath d).measurable]
      rfl
    exact hMap ▸ h
  let A (N : ℕ) (y : V) := U y*tropicalPoissonTerminalFiberMean N (T:ℝ) F (y (Fin.last r))
  let B (y : V) := U y*tropicalBrownianTerminalFiberMean F (y (Fin.last r))
  have mA (N : ℕ) : Measurable (A N) := U.measurable.mul
    ((measurable_tropicalPoissonTerminalFiberMean N (T:ℝ) F).comp (measurable_pi_apply _))
  have mB : Measurable B := U.measurable.mul
    ((measurable_tropicalBrownianTerminalFiberMean F).comp (measurable_pi_apply _))
  have hBdyson : ν.toMeasure = brownianDysonPositiveGridMeasure (fun j ↦ (t j:ℝ)) := by
    change ((brownianRankedDriverLaw d).map
      (fun f ↦ (tropicalBrownianMarkedReadout t T f).1)).toMeasure = _
    rw [ProbabilityMeasure.toMeasure_map,map_brownianMarkedReadout_fst_eq_dysonGrid d r t ht hPos]
  have hStrict : ∀ᵐ y ∂ν.toMeasure, StrictMono (y (Fin.last r)) := by
    change ∀ᵐ y ∂((brownianRankedDriverLaw d).map
      (fun f ↦ (tropicalBrownianMarkedReadout t T f).1)).toMeasure, StrictMono (y (Fin.last r))
    rw [ProbabilityMeasure.toMeasure_map]
    exact brownianMarkedReadout_terminal_strict d r t ht hPos
  have hPoint : ∀ᵐ y ∂ν.toMeasure,
      Tendsto (fun p : ℕ × V ↦ A p.1 p.2) (atTop ×ˢ 𝓝 y) (𝓝 (B y)) := by
    filter_upwards [hStrict] with y hy
    apply tendsto_iff_seq_tendsto.mpr
    intro w hw
    exact (U.continuous.continuousAt.tendsto.comp (tendsto_snd.comp hw)).mul
      (tendsto_tropicalPoissonTerminalFiberMean (tendsto_fst.comp hw) (T:ℝ)
        ((continuous_apply _).continuousAt.tendsto.comp (tendsto_snd.comp hw))
        hy F.continuous (norm_nonneg _) F.norm_coe_le_norm)
  have norm_mul_unit {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
      ‖a*b‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (mul_nonneg ha.1 hb.1)]
    exact (mul_le_of_le_one_right ha.1 hb.2).trans ha.2
  have hFib := tendsto_integral_of_ae_varying_continuous hν A B mA mB hPoint zero_le_one
    (fun N y ↦ norm_mul_unit (hUnit _) (tropicalPoissonTerminalFiberMean_unit N (T:ℝ) F hF _))
    (fun y ↦ norm_mul_unit (hUnit _) (tropicalBrownianTerminalFiberMean_unit F hF _))
  let grid : TropicalDysonPhysicalGrid d := List.ofFn fun j ↦ (t j,G j)
  have hGrid : grid.Pairwise (fun p q ↦ p.1 ≤ q.1) := by
    rw [show grid = List.ofFn (fun j ↦ (t j,G j)) from rfl,List.pairwise_iff_get]
    intro i j hij
    simp only [List.get_ofFn]
    exact ht.monotone (show Fin.cast List.length_ofFn i ≤ Fin.cast List.length_ofFn j from hij.le)
  have hGood : ∀ p ∈ grid, ∀ y, p.2 y ∈ Icc (0:ℝ) 1 := by
    intro p hp y
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
    exact hG j y
  have hT : tropicalDysonPhysicalTerminal grid 0 = T := by
    rw [show grid = List.ofFn (fun j ↦ (t j,G j)) from rfl,List.ofFn_succ_last,
      tropicalDysonPhysicalTerminal_append]
    rfl
  have hEq : ∀ᶠ N : ℕ in atTop,
      (∫ z, J z ∂(μN N).toMeasure) = ∫ y, A N y ∂(νN N).toMeasure := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have mMark : Measurable (tropicalChronologicalMarkedReadout (d := d) N t T) := by
      let k := poissonDriverVertex N T
      let Y (w : TropicalWord d) :=
        affineLatticePoint (rankThreeMesh N) (-((N:ℝ)*(T:ℝ))*rankThreeMesh N)
          ((IntegralTropicalTriangle.zero (d+1)).insertWord (List.ofFn w.letters)).hiddenCoordinates
      have mY : Measurable Y := Measurable.of_discrete
      apply Measurable.prodMk (mνN N)
      have he : (fun ω ↦ (tropicalChronologicalMarkedReadout (d := d) N t T ω).2) =
          Y ∘ tropicalPoissonBlockWord 0 k := by
        funext ω
        have h := tropicalChronologicalLetters_add ω 0 k
        simp only [zero_add,tropicalChronologicalLetters,List.nil_append] at h
        simp only [Function.comp_apply,Y,← h,k]
        rfl
      change Measurable (fun ω ↦ (tropicalChronologicalMarkedReadout (d := d) N t T ω).2)
      rw [he]
      exact mY.comp (measurable_tropicalPoissonBlockWord 0 k)
    change (∫ z, J z ∂((tropicalPoissonClockLaw d).map
      (tropicalChronologicalMarkedReadout N t T)).toMeasure) =
      ∫ y, A N y ∂((tropicalPoissonClockLaw d).map
        (fun ω j ↦ tropicalChronologicalDysonReadout N (t j) ω)).toMeasure
    have mJ : Measurable (fun z : V × Z ↦ J z) := J.measurable
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
      integral_map mMark.aemeasurable mJ.aestronglyMeasurable,
      integral_map (mνN N).aemeasurable (mA N).aestronglyMeasurable]
    simp only [hJ,hU]
    have he := integral_tropicalChronological_terminalFiber hN grid T hT hGrid hGood F hF
    simpa only [A,hU,T,grid,List.map_ofFn,List.prod_ofFn,Function.comp_apply,
      tropicalChronologicalMarkedReadout] using he
  have h := tendsto_nhds_unique (hMarked.congr' hEq) hFib
  simpa only [B,hBdyson,hJ,hU] using h

end HalfSpaceKPZ.Polymer
