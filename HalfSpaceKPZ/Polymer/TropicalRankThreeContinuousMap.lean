module

public import HalfSpaceKPZ.Polymer.TropicalRankThreeMemory

/-! # The finite-start tropical sweep as a continuous compact-open map -/

noncomputable section
public section

open Set

namespace HalfSpaceKPZ.Polymer

/-- The upper, middle and bottom coordinates in the usual product topology. -/
abbrev TropicalRankThreeCoordinates := (Fin 3 → ℝ) × (Fin 2 → ℝ) × ℝ

@[expose] def TropicalRankThreeState.coordinates (x : TropicalRankThreeState) : TropicalRankThreeCoordinates :=
  (x.upper,x.middle,x.bottom)

@[expose] def TropicalRankThreeState.ofCoordinates (x : TropicalRankThreeCoordinates) : TropicalRankThreeState :=
  ⟨x.1,x.2.1,x.2.2⟩

/-- Joint compact-open continuity of the running maximum in its path and end time. -/
theorem continuous_pitmanRunningMaximum_uncurry (a : ℝ) :
    Continuous (fun p : C(ℝ,ℝ) × ℝ ↦ pitmanRunningMaximum p.1 a p.2) := by
  unfold pitmanRunningMaximum
  apply isCompact_Icc.continuous_sSup
  exact continuous_eval.comp
    ((continuous_fst.comp continuous_fst).prodMk
      (by fun_prop : Continuous (fun p : (C(ℝ,ℝ) × ℝ) × ℝ ↦ a+(max a p.1.2-a)*p.2)))

private theorem continuous_finiteStartPair (i : ℕ) :
    Continuous (fun p : (ℕ → C(ℝ,ℝ)) × ℝ ↦ tropicalPitmanPairFromMaximum p.1 i p.2) := by
  apply continuous_pi
  intro j
  apply ContinuousMap.continuous_of_continuous_uncurry
  let P := ((ℕ → C(ℝ,ℝ)) × ℝ) × ℝ
  have hF (k : ℕ) : Continuous (fun p : P ↦ p.1.1 k) :=
    (continuous_apply k).comp (continuous_fst.comp continuous_fst)
  have hE : Continuous (fun p : P ↦ p.1.1 j p.2) :=
    continuous_eval.comp ((hF j).prodMk continuous_snd)
  have hMax : Continuous (fun p : P ↦
      max p.1.2 (pitmanRunningMaximum (p.1.1 (i+1)-p.1.1 i) 0 p.2)) :=
    (continuous_snd.comp continuous_fst).max ((continuous_pitmanRunningMaximum_uncurry 0).comp
      (((hF (i+1)).sub (hF i)).prodMk continuous_snd))
  change Continuous (fun p : P ↦ p.1.1 j p.2+
    (if j=i then max p.1.2 (pitmanRunningMaximum (p.1.1 (i+1)-p.1.1 i) 0 p.2)
      else if j=i+1 then -(max p.1.2 (pitmanRunningMaximum (p.1.1 (i+1)-p.1.1 i) 0 p.2)) else 0))
  split_ifs
  · exact hE.add hMax
  · exact hE.add hMax.neg
  · exact hE.add continuous_const

private theorem continuous_rankThreeInputHeight_coordinates (j : ℕ) :
    Continuous (fun x : TropicalRankThreeCoordinates ↦ tropicalRankThreeInputHeight (.ofCoordinates x) j) := by
  unfold tropicalRankThreeInputHeight TropicalRankThreeState.ofCoordinates
  split_ifs <;> fun_prop

private theorem continuous_rankThreeMaxima_coordinates :
    Continuous (fun x : TropicalRankThreeCoordinates ↦ tropicalRankThreeMaxima (.ofCoordinates x)) := by
  unfold tropicalRankThreeMaxima TropicalRankThreeState.ofCoordinates
  fun_prop

/-- Evaluate the whole rank-three state using only its three active drivers. -/
@[expose] def tropicalRankThreePathValue
    (p : TropicalRankThreeCoordinates × (Fin 3 → C(ℝ,ℝ))) (t : ℝ) : TropicalRankThreeCoordinates :=
  (tropicalRankThreeUpdate (.ofCoordinates p.1)
    (fun j ↦ p.2 ⟨j%3,Nat.mod_lt _ (by decide)⟩) t).coordinates

private theorem continuous_tropicalRankThreePathValue_uncurry :
    Continuous (fun p : (TropicalRankThreeCoordinates × (Fin 3 → C(ℝ,ℝ))) × ℝ ↦
      tropicalRankThreePathValue p.1 p.2) := by
  let U := TropicalRankThreeCoordinates × (Fin 3 → C(ℝ,ℝ))
  let f₀ (p : U) (j : ℕ) := p.2 ⟨j%3,Nat.mod_lt _ (by decide)⟩ +
    ContinuousMap.const ℝ (tropicalRankThreeInputHeight (.ofCoordinates p.1) j)
  let m (p : U) := tropicalRankThreeMaxima (.ofCoordinates p.1)
  let f₁ (p : U) := tropicalPitmanPairFromMaximum (f₀ p) 1 (m p).1
  let f₂ (p : U) := tropicalPitmanPairFromMaximum (f₁ p) 0 (m p).2.1
  let f₃ (p : U) := tropicalPitmanPairFromMaximum (f₂ p) 1 (m p).2.2
  have h₀ : Continuous f₀ := by
    apply continuous_pi
    intro j
    exact ((continuous_apply _).comp continuous_snd).add
      ((ContinuousMap.continuous_const').comp ((continuous_rankThreeInputHeight_coordinates j).comp continuous_fst))
  have hm : Continuous m := continuous_rankThreeMaxima_coordinates.comp continuous_fst
  have h₁ : Continuous f₁ := (continuous_finiteStartPair 1).comp (h₀.prodMk hm.fst)
  have h₂ : Continuous f₂ := (continuous_finiteStartPair 0).comp (h₁.prodMk hm.snd.fst)
  have h₃ : Continuous f₃ := (continuous_finiteStartPair 1).comp (h₂.prodMk hm.snd.snd)
  have he (f : U → ℕ → C(ℝ,ℝ)) (hf : Continuous f) (i : ℕ) :
      Continuous (fun p : U × ℝ ↦ f p.1 i p.2) :=
    continuous_eval.comp
      ((((continuous_apply i).comp hf).comp continuous_fst).prodMk continuous_snd)
  change Continuous (fun p : U × ℝ ↦ (![f₃ p.1 0 p.2,f₃ p.1 1 p.2,f₃ p.1 2 p.2],
    ![f₁ p.1 1 p.2,f₁ p.1 2 p.2],f₀ p.1 2 p.2))
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    fin_cases i
    · exact he f₃ h₃ 0
    · exact he f₃ h₃ 1
    · exact he f₃ h₃ 2
  · apply Continuous.prodMk
    · apply continuous_pi
      intro i
      fin_cases i
      · exact he f₁ h₁ 1
      · exact he f₁ h₁ 2
    · exact he f₀ h₀ 2

/-- The exact tropical sweep on continuous input paths, using the
compact-open topology for both the drivers and the full output path. -/
def tropicalRankThreePath : C(TropicalRankThreeCoordinates × (Fin 3 → C(ℝ,ℝ)),
    C(ℝ,TropicalRankThreeCoordinates)) :=
  (⟨fun p ↦ tropicalRankThreePathValue p.1 p.2,
      continuous_tropicalRankThreePathValue_uncurry⟩ : C((TropicalRankThreeCoordinates ×
        (Fin 3 → C(ℝ,ℝ))) × ℝ,TropicalRankThreeCoordinates)).curry

theorem tropicalRankThreePath_apply (p : TropicalRankThreeCoordinates × (Fin 3 → C(ℝ,ℝ))) (t : ℝ) :
    tropicalRankThreePath p t = tropicalRankThreePathValue p t := by
  unfold tropicalRankThreePath
  rw [ContinuousMap.curry_apply]
  rfl

/-- Continuous mapping for arbitrary finite initial states and their
three compact-open driver paths. -/
theorem continuous_tropicalRankThreePath : Continuous tropicalRankThreePath := tropicalRankThreePath.continuous

/-- Read the three slices of a path whose domain contains the label
and the time. -/
@[expose] def tropicalRankThreeDriverSlices (f : C(Fin 3 × ℝ,ℝ)) (i : Fin 3) : C(ℝ,ℝ) :=
  f.comp ⟨(fun t ↦ (i,t)),continuous_const.prodMk continuous_id⟩

theorem continuous_tropicalRankThreeDriverSlices : Continuous tropicalRankThreeDriverSlices :=
  continuous_pi (fun i ↦ ContinuousMap.continuous_precomp ⟨(fun t ↦ (i,t)),continuous_const.prodMk continuous_id⟩)

/-- The continuous finite-start sweep on the spatially ranked driver
carrier used by the Poisson and Brownian path laws. -/
@[expose] def tropicalRankThreePackedPath (p : TropicalRankThreeCoordinates × C(Fin 3 × ℝ,ℝ)) :
    C(ℝ,TropicalRankThreeCoordinates) :=
  tropicalRankThreePath (p.1,tropicalRankThreeDriverSlices p.2)

theorem continuous_tropicalRankThreePackedPath : Continuous tropicalRankThreePackedPath :=
  continuous_tropicalRankThreePath.comp (continuous_fst.prodMk
    (continuous_tropicalRankThreeDriverSlices.comp continuous_snd))

end HalfSpaceKPZ.Polymer
