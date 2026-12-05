module

public import HalfSpaceKPZ.Polymer.TropicalChronologicalMelon
import HalfSpaceKPZ.Probability.WeakConvergenceVaryingMap

/-! # Physical floor-time Dyson readout of the chronological native melon -/

noncomputable section
public section

open Filter MeasureTheory Real
open scoped Classical NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Read the increasing row, add its staircase, and center by the
physical observation time instead of the preceding microscopic edge. -/
@[expose] def tropicalMelonFloorReadout {d : ℕ} (N : ℕ) (t : ℝ≥0)
    (f : C(Fin (d+1) × ℝ,ℝ)) (i : Fin (d+1)) : ℝ :=
  f (i.rev,tropicalMicroEdge N (poissonDriverVertex N t))+
    ((i.val:ℝ)+(poissonDriverVertex N t:ℝ)-(N:ℝ)*(t:ℝ))/Real.sqrt N

theorem measurable_tropicalMelonFloorReadout {d : ℕ} (N : ℕ) (t : ℝ≥0) :
    Measurable (tropicalMelonFloorReadout (d := d) N t) :=
  Measurable.of_eval fun _ ↦ (ContinuousMap.measurable_eval _).add_const _

/-- Read the actual integral insertion and scale its increasing Dyson
row at the physical observation time. -/
@[expose] def tropicalChronologicalDysonReadout {d : ℕ} (N : ℕ) (t : ℝ≥0)
    (ω : ℕ → TropicalWord d) (i : Fin (d+1)) : ℝ :=
  (((IntegralTropicalTriangle.zero (d+1)).insertWord
    (tropicalChronologicalLetters ω (poissonDriverVertex N t))).dysonUpperLevels i-(N:ℝ)*(t:ℝ))/Real.sqrt N

theorem measurable_tropicalChronologicalDysonReadout {d : ℕ} (N : ℕ) (t : ℝ≥0) :
    Measurable (tropicalChronologicalDysonReadout (d:=d) N t) := by
  let k := poissonDriverVertex N t
  let F (w : TropicalWord d) (i : Fin (d+1)) : ℝ :=
    (((IntegralTropicalTriangle.zero (d+1)).insertWord
        (List.ofFn w.letters)).dysonUpperLevels i-(N:ℝ)*(t:ℝ))/Real.sqrt N
  have hMeas : Measurable F := Measurable.of_discrete
  have he : tropicalChronologicalDysonReadout (d:=d) N t = F ∘ tropicalPoissonBlockWord 0 k := by
    funext ω
    have h := tropicalChronologicalLetters_add ω 0 k
    simp only [zero_add,tropicalChronologicalLetters,List.nil_append] at h
    simp only [Function.comp_apply,F,← h,k]
    rfl
  rw [he]
  exact hMeas.comp (measurable_tropicalPoissonBlockWord 0 k)

private theorem IntegralTropicalTriangle.upper_le_insertWord {d : ℕ} (x : IntegralTropicalTriangle (d+1))
    (w : List (Fin (d+1))) (i : ℕ) : x.upper i ≤ (x.insertWord w).upper i := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons j w ih =>
    have h : x.upper i ≤ (x.insert j).1.upper i := by
      rw [IntegralTropicalTriangle.upper_insert]
      unfold integralRowModify
      split <;> omega
    exact h.trans (ih (x.insert j).1)

/-- The microscopic correction gives exact equality with the shifted
integer Dyson coordinates at every completed bin edge. -/
theorem tropicalMelonFloorReadout_chronological {d N m : ℕ} (hN : 0<N) (t : ℝ≥0)
    (hm : poissonDriverVertex N t≤m) (ω : ℕ → TropicalWord d) :
    tropicalMelonFloorReadout N t (tropicalNativeMelonPath d (tropicalCenteredChronologicalDriver N m ω)) =
      tropicalChronologicalDysonReadout N t ω := by
  let k : Fin (m+1) := ⟨poissonDriverVertex N t,Nat.lt_succ_of_le hm⟩
  let A := (IntegralTropicalTriangle.zero (d+1)).insertWord (tropicalChronologicalLetters ω k.val)
  have hPos (i : Fin (d+1)) : 0≤A.upper i.val := by
    have h := IntegralTropicalTriangle.upper_le_insertWord (IntegralTropicalTriangle.zero (d+1))
      (tropicalChronologicalLetters ω k.val) i.val
    simpa only [IntegralTropicalTriangle.upper_zero] using h
  funext i
  have hDyson : ((A.dysonUpperLevels i:ℕ):ℝ) = (A.upper i.rev.val:ℝ)+i.val := by
    unfold IntegralTropicalTriangle.dysonUpperLevels
    exact_mod_cast Int.toNat_of_nonneg (add_nonneg (hPos i.rev) (Int.natCast_nonneg _))
  change tropicalNativeMelonPath d (tropicalCenteredChronologicalDriver N m ω) (i.rev,tropicalMicroEdge N k.val)+
    ((i.val:ℝ)+(k.val:ℝ)-(N:ℝ)*(t:ℝ))/Real.sqrt N =
      (((A.dysonUpperLevels i:ℕ):ℝ)-(N:ℝ)*(t:ℝ))/Real.sqrt N
  rw [tropicalNativeMelonPath_chronological_edge hN,hDyson]
  ring

private theorem tendsto_tropicalMelonFloorCorrection (t : ℝ≥0) (i : ℕ) :
    Tendsto (fun N : ℕ ↦ ((i:ℝ)+(poissonDriverVertex N t:ℝ)-(N:ℝ)*(t:ℝ))/Real.sqrt N)
      atTop (𝓝 0) := by
  have hInv := tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hh := hInv.const_mul ((i:ℝ)+1)
  rw [mul_zero] at hh
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hh
  exact Eventually.of_forall fun N ↦ by
    have he : (poissonDriverVertex N t:ℝ) = (⌊(N:ℝ)*(t:ℝ)⌋:ℤ) := by
      unfold poissonDriverVertex
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sqrt_nonneg _),he]
    change _ ≤ ((i:ℝ)+1)*(Real.sqrt (N:ℝ))⁻¹
    rw [← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    apply abs_le.mpr
    have h₀ := Int.floor_le ((N:ℝ)*(t:ℝ))
    have h₁ := Int.lt_floor_add_one ((N:ℝ)*(t:ℝ))
    exact ⟨by linarith only [h₁,Nat.cast_nonneg (α := ℝ) i],by linarith only [h₀]⟩

/-- Finite physical-time readouts of convergent compact-open native melon
laws converge with the staircase and clock corrections removed in the limit. -/
theorem tendsto_tropicalMelonLaw_floorReadout {d : ℕ} {J : Type*} [Fintype J]
    {ρ : ℕ → ProbabilityMeasure C(Fin (d+1) × ℝ,ℝ)} {ν : ProbabilityMeasure C(Fin (d+1) × ℝ,ℝ)}
    (hρ : Tendsto ρ atTop (𝓝 ν)) (t : J → ℝ≥0) :
    Tendsto (fun N ↦ (ρ N).map (fun f j ↦ tropicalMelonFloorReadout N (t j) f)) atTop
      (𝓝 (ν.map (fun f (j : J) (i : Fin (d+1)) ↦ f (i.rev,(t j:ℝ))))) := by
  let E := C(Fin (d+1) × ℝ,ℝ)
  let F (N : ℕ) (f : E) (j : J) := tropicalMelonFloorReadout N (t j) f
  let G (f : E) (j : J) (i : Fin (d+1)) := f (i.rev,(t j:ℝ))
  have mF (N) : Measurable (F N) := Measurable.of_eval fun j ↦ measurable_tropicalMelonFloorReadout N (t j)
  have mG : Measurable G := Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval _
  apply HalfSpaceKPZ.tendsto_probabilityMeasure_map_of_ae_varying_continuous hρ F G mF mG
  apply ae_of_all
  intro f
  refine tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mpr fun i ↦ ?_
  have ht : Tendsto (fun N : ℕ ↦ tropicalMicroEdge N (poissonDriverVertex N (t j))) atTop (𝓝 (t j:ℝ)) :=
    tendsto_poissonGrid_floor_div (t j:ℝ) (t j).2
  have hEval : Tendsto (fun p : ℕ × E ↦ p.2 (i.rev,tropicalMicroEdge p.1 (poissonDriverVertex p.1 (t j))))
      (atTop ×ˢ 𝓝 f) (𝓝 (f (i.rev,(t j:ℝ)))) :=
    continuous_eval.continuousAt.tendsto.comp
      (tendsto_snd.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (ht.comp tendsto_fst)))
  have hCorr := (tendsto_tropicalMelonFloorCorrection (t j) i.val).comp
    (tendsto_fst : Tendsto (Prod.fst : ℕ × E → ℕ) (atTop ×ˢ 𝓝 f) atTop)
  simpa only [F,G,Function.comp_apply,tropicalMelonFloorReadout,add_zero] using hEval.add hCorr

/-- The physical floor-time evaluation of the actual chronological
upper row converges to evaluations of the native Brownian melon. -/
theorem tendsto_tropicalChronologicalMelonLaw_floorReadout (d : ℕ) {m : ℕ → ℕ}
    (hm : ∀ R : ℕ, ∀ᶠ N : ℕ in atTop, N*R<m N) {J : Type*} [Fintype J] (t : J → ℝ≥0) :
    Tendsto (fun N ↦ (tropicalChronologicalMelonLaw d N (m N)).map
      (fun f j ↦ tropicalMelonFloorReadout N (t j) f)) atTop
      (𝓝 ((tropicalBrownianMelonLaw d).map (fun f (j : J) (i : Fin (d+1)) ↦ f (i.rev,(t j:ℝ))))) :=
  tendsto_tropicalMelonLaw_floorReadout (tendsto_tropicalChronologicalMelonLaw d hm) t

/-- The actual Poissonized lattice Dyson row on any finite set of
physical queries has the Brownian native melon grid limit. -/
theorem tendsto_tropicalChronologicalDysonReadout (d : ℕ) {m : ℕ → ℕ}
    (hm : ∀ R : ℕ, ∀ᶠ N : ℕ in atTop, N*R<m N) {J : Type*} [Fintype J] (t : J → ℝ≥0) :
    Tendsto (fun N ↦ (tropicalPoissonClockLaw d).map
      (fun ω j ↦ tropicalChronologicalDysonReadout N (t j) ω)) atTop
      (𝓝 ((tropicalBrownianMelonLaw d).map (fun f (j : J) (i : Fin (d+1)) ↦ f (i.rev,(t j:ℝ))))) := by
  apply (tendsto_tropicalChronologicalMelonLaw_floorReadout d hm t).congr'
  have hT (j : J) : ∀ᶠ N in atTop, poissonDriverVertex N (t j)≤m N := by
    let R : ℕ := ⌈(t j:ℝ)⌉₊
    filter_upwards [hm R] with N hN
    have hR : (t j:ℝ)≤(R:ℝ) := Nat.le_ceil _
    have hI : ⌊(N:ℝ)*(t j:ℝ)⌋ ≤ (N*R:ℕ) := by
      rw [Int.floor_le_iff]
      push_cast
      linarith only [mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg N)]
    exact (by simpa only [poissonDriverVertex,Int.toNat_natCast] using Int.toNat_le_toNat hI :
      poissonDriverVertex N (t j)≤N*R).trans hN.le
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_all.mpr hT] with N hN hBounds
  let X := tropicalCenteredChronologicalDriver (d := d) N (m N)
  let Y := tropicalNativeMelonPath d
  let G (f : C(Fin (d+1) × ℝ,ℝ)) (j : J) := tropicalMelonFloorReadout N (t j) f
  have mX : Measurable X := measurable_tropicalCenteredChronologicalDriver _ _
  have mY : Measurable Y := (continuous_tropicalNativeMelonPath d).measurable
  have mG : Measurable G := Measurable.of_eval fun j ↦ measurable_tropicalMelonFloorReadout N (t j)
  apply ProbabilityMeasure.toMeasure_injective
  change ((((tropicalPoissonClockLaw d).map X).map Y).map G : Measure (J → Fin (d+1) → ℝ)) =
    ((tropicalPoissonClockLaw d).map (fun ω j ↦ tropicalChronologicalDysonReadout N (t j) ω) : Measure (J → Fin (d+1) → ℝ))
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map,Measure.map_map mG mY,Measure.map_map (mG.comp mY) mX]
  congr 1
  funext ω j
  exact tropicalMelonFloorReadout_chronological hN (t j) (hBounds j) ω

end HalfSpaceKPZ.Polymer
