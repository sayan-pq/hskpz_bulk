module

public import HalfSpaceKPZ.Polymer.HalfSpaceGibbsTopIntervalCoordinates

/-! # The finite top-line law on an interior log-gamma bridge interval -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

theorem triangularLogLineValue_split_eq_exterior (T a m d k : ℕ)
    (h : 0 < k ∨ d ≤ a ∨ a+m+1 ≤ d)
    (u : {q : GRSKTrapezoidLowerIndex (T:ℤ) 0 // HalfSpaceTopIntervalExterior T a m q} → ℝ)
    (v w : {q : GRSKTrapezoidLowerIndex (T:ℤ) 0 // ¬ HalfSpaceTopIntervalExterior T a m q} → ℝ) :
    triangularLogLineValue T ((halfSpaceTopIntervalSplit T a m).symm (u,v)) d k =
      triangularLogLineValue T ((halfSpaceTopIntervalSplit T a m).symm (u,w)) d k := by
  by_cases hZ : d+2*k ≤ 2*T
  · let z : HalfSpaceZigzagIndex T := ⟨(d,k),hZ⟩
    let q := halfSpaceZigzagEquiv T z
    have hP : HalfSpaceTopIntervalExterior T a m q := (halfSpaceTopIntervalExterior_iff z).mpr h
    rw [triangularLogLineValue,dite_eq_left hZ,triangularLogLineValue,dite_eq_left hZ]
    change (Equiv.piEquivPiSubtypeProd (HalfSpaceTopIntervalExterior T a m) (fun _ ↦ ℝ)).symm (u,v) q =
      (Equiv.piEquivPiSubtypeProd (HalfSpaceTopIntervalExterior T a m) (fun _ ↦ ℝ)).symm (u,w) q
    simp only [Equiv.piEquivPiSubtypeProd_symm_apply,dite_eq_left hP]
  · simp only [triangularLogLineValue,dite_eq_right hZ]

set_option maxHeartbeats 750000 in
/-- On every interior interval with fixed endpoints, the actual finite
top-line conditional law is the normalized alternating log-gamma bridge
tilted by the exact lower-neighbor coefficients. -/
theorem exists_halfSpaceGibbsArray_intervalResampling {T a m : ℕ} (hT : a+m+1 ≤ 2*T) {θ α : ℝ}
    (hθ : 0 < θ) (hα : 0 < θ+α) :
    let I := GRSKTrapezoidLowerIndex (T:ℤ) 0
    let P := HalfSpaceTopIntervalExterior T a m
    let E := {q : I // P q} → ℝ
    let V := {q : I // ¬ P q} → ℝ
    let e := halfSpaceTopIntervalSplit T a m
    let ϕ := halfSpaceTopIntervalCoordinates hT
    let ρ := (environmentLaw θ).map (e ∘ halfSpaceGibbsArray T θ α)
    ∃ κ : Kernel E V, IsMarkovKernel κ ∧ ρ = ρ.fst.compProd κ ∧
      ∀ᵐ u ∂ρ.fst, let z := e.symm (u,(0:V))
        let c (j : Fin m) := halfSpaceTopNeighborCoefficient T z (a+j.val+1)
        (κ u).map ϕ = (zigzagPinnedSoftLaw hθ (triangularLogLineValue T z a 0)
          (triangularLogLineValue T z (a+m+1) 0) a m c
            (fun _ ↦ halfSpaceTopNeighborCoefficient_nonneg T z _) : Measure (Fin m → ℝ)) := by
  intro I P E V e ϕ ρ
  have hT₀ : 0 < T := by omega
  have hP : ∀ z : HalfSpaceZigzagIndex T, 0 < z.val.2 ∨ z.val.1 = 0 ∨ z.val.1 = 2*T →
      P (halfSpaceZigzagEquiv T z) := by
    intro z hz
    apply (halfSpaceTopIntervalExterior_iff z).mpr
    omega
  obtain ⟨κ,hκ,hρ,hLaw⟩ := exists_halfSpaceGibbsArray_topResampling T hT₀ hθ hα P hP
  refine ⟨κ,hκ,hρ,?_⟩
  filter_upwards [hLaw] with u hu
  let z := e.symm (u,(0:V))
  let H (j : ℕ) := triangularLogLineValue T z j 0
  let c (j : Fin m) := halfSpaceTopNeighborCoefficient T z (a+j.val+1)
  let hc (j : Fin m) : 0 ≤ c j := halfSpaceTopNeighborCoefficient_nonneg T z _
  let w := zigzagLowerTilt c hc
  let D (v : Fin m → ℝ) := zigzagPinnedEdgeDensity θ (H a) (H (a+m+1)) a m v*ENNReal.ofReal (w v)
  let F (v : V) := halfSpaceTopSoftDensity T θ (e.symm (u,v))
  let C := F 0 / D (ϕ 0)
  have mD : Measurable D := (measurable_zigzagPinnedEdgeDensity hθ (H a) (H (a+m+1)) a m).mul w.measurable.ennreal_ofReal
  have hD0 (v : Fin m → ℝ) : D v ≠ 0 := mul_ne_zero (zigzagPinnedEdgeDensity_pos hθ _ _ _ _ v).ne'
    (ENNReal.ofReal_pos.mpr (show 0 < w v from Real.exp_pos _)).ne'
  have hDTop (v : Fin m → ℝ) : D v ≠ ∞ := ENNReal.mul_ne_top (zigzagPinnedEdgeDensity_ne_top hθ _ _ _ _ v) ENNReal.ofReal_ne_top
  have hC0 : C ≠ 0 := (ENNReal.div_pos (halfSpaceTopSoftDensity_pos T hθ z).ne' (hDTop (ϕ 0))).ne'
  have hCTop : C ≠ ∞ := ENNReal.div_ne_top (halfSpaceTopSoftDensity_ne_top T hθ z) (hD0 (ϕ 0))
  have hF (v : V) : F v = C*D (ϕ v) := by
    let z' := e.symm (u,v)
    have hL (d : ℕ) : triangularLogLineValue T z' d 1 = triangularLogLineValue T z d 1 :=
      triangularLogLineValue_split_eq_exterior T a m d 1 (Or.inl Nat.one_pos) u v 0
    have hO (d : ℕ) (hd : d ≤ a ∨ a+m+1 ≤ d) : triangularLogLineValue T z' d 0 = H d :=
      triangularLogLineValue_split_eq_exterior T a m d 0 (Or.inr hd) u v 0
    have hLocal (v' : V) : halfSpaceTopIntervalDensity T a m θ (e.symm (u,v')) = D (ϕ v') := by
      let z'' := e.symm (u,v')
      have hCurve (d : ℕ) : triangularLogLineValue T z'' d 1 = triangularLogLineValue T z d 1 :=
        triangularLogLineValue_split_eq_exterior T a m d 1 (Or.inl Nat.one_pos) u v' 0
      have hStart : triangularLogLineValue T z'' a 0 = H a :=
        triangularLogLineValue_split_eq_exterior T a m a 0 (Or.inr (Or.inl le_rfl)) u v' 0
      have hEnd : triangularLogLineValue T z'' (a+m+1) 0 = H (a+m+1) :=
        triangularLogLineValue_split_eq_exterior T a m (a+m+1) 0 (Or.inr (Or.inr le_rfl)) u v' 0
      have hPath : halfSpaceTopIntervalPath T a m z'' = ϕ v' := halfSpaceTopIntervalPath_split hT (u,v')
      unfold halfSpaceTopIntervalDensity D w
      simp only [show e.symm (u,v') = z'' from rfl,hStart,hEnd,hPath,zigzagLowerTilt_apply,c,
        halfSpaceTopNeighborCoefficient,hCurve]
    obtain ⟨C',_,_,hFx,hFz⟩ := halfSpaceTopSoftDensity_factors_interval hT hθ z' z hL hO
    change F v = C*D (ϕ v)
    have hX : F v = C'*D (ϕ v) := hFx.trans (congrArg (C'*·) (hLocal v))
    have hZ : F 0 = C'*D (ϕ 0) := hFz.trans (congrArg (C'*·) (hLocal 0))
    have hC : C = C' := by unfold C; rw [hZ,ENNReal.mul_div_cancel_right (hD0 (ϕ 0)) (hDTop (ϕ 0))]
    rwa [hC]
  have hMP := measurePreserving_halfSpaceTopIntervalCoordinates hT
  have hMap : (∫⁻ v, D (ϕ v) ∂(volume : Measure V)) = ∫⁻ v, D v := hMP.lintegral_comp mD
  have hLaw' : κ u = (volume : Measure V).withDensity (fun v ↦ (∫⁻ x, F x)⁻¹*F v) := hu
  rw [hLaw',withDensity_normalized_eq_of_proportional _ hC0 hCTop hF,hMap]
  let nD (v : Fin m → ℝ) := (∫⁻ x, D x)⁻¹*D v
  change ((volume : Measure V).withDensity (nD ∘ ϕ)).map ϕ = _
  rw [map_withDensity_of_comp hMP nD (measurable_const.mul mD)]
  exact (coe_zigzagPinnedSoftLaw_eq_normalizedDensity hθ (H a) (H (a+m+1)) a m c hc).symm

/-- On every measurable exterior event, the conditional probability of
an upper event on the actual top line is at least its free pinned bridge
probability with the same endpoints. -/
theorem lintegral_halfSpaceGibbsArray_freeBridge_le_intervalEvent {T a m : ℕ}
    (hT : a+m+1 ≤ 2*T) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < θ+α)
    {S : Set ({q : GRSKTrapezoidLowerIndex (T:ℤ) 0 // HalfSpaceTopIntervalExterior T a m q} → ℝ)}
    (mS : MeasurableSet S) {A : Set (Fin m → ℝ)} (mA : MeasurableSet A) (hA : IsUpperSet A) :
    let V := {q : GRSKTrapezoidLowerIndex (T:ℤ) 0 // ¬ HalfSpaceTopIntervalExterior T a m q} → ℝ
    let e := halfSpaceTopIntervalSplit T a m
    let ϕ := halfSpaceTopIntervalCoordinates hT
    let ρ := (environmentLaw θ).map (e ∘ halfSpaceGibbsArray T θ α)
    (∫⁻ u in S, let z := e.symm (u,(0:V))
      zigzagPinnedPrefixLaw θ (triangularLogLineValue T z a 0)
        (triangularLogLineValue T z (a+m+1) 0) a m 0 A ∂ρ.fst) ≤
      ρ (S ×ˢ (ϕ ⁻¹' A)) := by
  intro V e ϕ ρ
  obtain ⟨κ,hκ,hρ,hLaw⟩ := exists_halfSpaceGibbsArray_intervalResampling hT hθ hα
  let : IsProbabilityMeasure (environmentLaw θ) := isProbabilityMeasure_environmentLaw hθ
  have : IsFiniteMeasure ρ := by dsimp only [ρ]; infer_instance
  have hEval : ρ (S ×ˢ (ϕ ⁻¹' A)) = ∫⁻ u in S, κ u (ϕ ⁻¹' A) ∂ρ.fst := by
    calc
      _ = (ρ.fst.compProd κ) (S ×ˢ (ϕ ⁻¹' A)) := congrArg (fun μ ↦ μ (S ×ˢ (ϕ ⁻¹' A))) hρ
      _ = _ := Measure.compProd_apply_prod mS (ϕ.measurable mA)
  rw [hEval]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (s := S) hLaw] with u hu
  let z := e.symm (u,(0:V))
  let c (j : Fin m) := halfSpaceTopNeighborCoefficient T z (a+j.val+1)
  have hFree := zigzagPinnedPrefixLaw_le_softLaw hθ (triangularLogLineValue T z a 0)
    (triangularLogLineValue T z (a+m+1) 0) a m c (fun _ ↦ halfSpaceTopNeighborCoefficient_nonneg T z _) mA hA
  have h := congrArg (fun μ : Measure (Fin m → ℝ) ↦ μ A) hu
  change (κ u).map ϕ A = _ at h
  rw [Measure.map_apply ϕ.measurable mA] at h
  exact hFree.trans_eq h.symm

end HalfSpaceKPZ.Polymer
