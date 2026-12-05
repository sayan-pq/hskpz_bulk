module

public import HalfSpaceKPZ.Polymer.OConnellYorMovingRankedPaths
public import HalfSpaceKPZ.Probability.PrefixProductLaws

/-! # Exact finite Toda resampling on the diffusive spatial chart -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

abbrev OYSpatialOutsideTime (a : ℝ) (T : ℝ≥0) := (Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ)

abbrev OYSpatialOutside (n : ℕ) (a : ℝ) (T : ℝ≥0) := Fin (n+1) → C(OYSpatialOutsideTime a T,ℝ)

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYRankedOutsideTime a T) := by
  let : LocallyCompactSpace (Ioi (0:ℝ)) := isOpen_Ioi.locallyCompactSpace
  exact ((isClosed_le continuous_subtypeVal continuous_const).union
    (isClosed_le continuous_const continuous_subtypeVal)).locallyCompactSpace

/-- Read the finite spatial paths outside the open resampling interval. -/
@[expose] def oySpatialOutside (n : ℕ) (a : ℝ) (T : ℝ≥0) (f : Fin (n+1) → C(ℝ,ℝ)) :
    OYSpatialOutside n a T := fun i ↦ (f i).restrict _

/-- Read the closed window in coordinates rooted at its left endpoint. -/
@[expose] def oySpatialWindow (n : ℕ) (a : ℝ) (T : ℝ≥0) (f : Fin (n+1) → C(ℝ,ℝ)) :
    Fin (n+1) → C(Iic T,ℝ) := fun i ↦ (f i).comp ⟨fun s ↦ a+(s.val:ℝ),by fun_prop⟩

theorem continuous_oySpatialOutside (n : ℕ) (a : ℝ) (T : ℝ≥0) :
    Continuous (oySpatialOutside n a T) := continuous_pi fun i ↦
  (ContinuousMap.continuous_precomp ⟨Subtype.val,continuous_subtypeVal⟩).comp (continuous_apply i)

theorem continuous_oySpatialWindow (n : ℕ) (a : ℝ) (T : ℝ≥0) :
    Continuous (oySpatialWindow n a T) := continuous_pi fun i ↦
  (ContinuousMap.continuous_precomp _).comp (continuous_apply i)

/-- The endpoint vectors of finite spatial paths are read from their exterior. -/
@[expose] def oySpatialWindowEndpoints (n : ℕ) (a : ℝ) (T : ℝ≥0)
    (f : OYSpatialOutside n a T) : BrownianBridgeEndpointPair (n+1) :=
  (fun i ↦ f i ⟨a,Or.inl le_rfl⟩,fun i ↦ f i ⟨a+(T:ℝ),Or.inr le_rfl⟩)

theorem continuous_oySpatialWindowEndpoints (n : ℕ) (a : ℝ) (T : ℝ≥0) :
    Continuous (oySpatialWindowEndpoints n a T) :=
  (continuous_pi fun i ↦ (continuous_eval_const _).comp (continuous_apply i)).prodMk
    (continuous_pi fun i ↦ (continuous_eval_const _).comp (continuous_apply i))

theorem monotone_oyMovingUnitTime {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 < t) :
    Monotone (fun x : ℝ ↦ ((oyMovingUnitTime hN ht x : Ioi (0:ℝ)):ℝ)) := by
  intro x y hxy
  exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (add_le_add_right
    (div_le_div_of_nonneg_right hxy (sqrt_nonneg _)) t)) (sqrt_nonneg _)

theorem oyMovingUnitTime_apply_of_ge {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 < t) {x : ℝ}
    (hx : t/2 ≤ t+x/√(N:ℝ)) : ((oyMovingUnitTime hN ht x : Ioi (0:ℝ)):ℝ) = √(N:ℝ)*t+x := by
  change √(N:ℝ)*max (t/2) (t+x/√(N:ℝ)) = _
  rw [max_eq_right hx,mul_add,mul_div_cancel₀ _ (sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne']

/-- The actual centered Brownian paths have the top-block Toda resampling
identity on any physical window where the spatial chart has unit speed. -/
theorem oyMovingCenteredRankedPath_topBlockSoftGibbs_of_todaBridge
    (hToda : ActualOYRankedTodaBridgeLaw) (m l : ℕ) {N : ℕ} (hN : 0 < N)
    {t : ℝ} (ht : 0 < t) (a : ℝ) (ha : t/2 ≤ t+a/√(N:ℝ))
    {T : ℝ≥0} (hT : 0 < T) :
    let n := (m+1)+l
    let μ := whiteNoiseLaw.map (fun ω (i : Fin (n+1)) ↦ oyMovingCenteredRankedPath i.val n N ht ω)
    let O := oySpatialOutside n a T
    let W := oySpatialWindow n a T
    let X := fun f ↦ (O f,fun i : Fin (l+1) ↦ W f (Fin.natAdd (m+1) i))
    let Y := fun f (i : Fin (m+1)) ↦ W f (Fin.castAdd (l+1) i)
    let r := oySpatialWindowEndpoints n a T
    let K := brownianSoftTopBlockCompactKernel m l 1 hT oyTodaHamiltonian r
      (continuous_oySpatialWindowEndpoints n a T).measurable
    μ.map (fun f ↦ (X f,Y f)) = (μ.map X).compProd K := by
  let n := (m+1)+l
  let d : ℝ := ((n:ℝ)+1)/2*log N
  let e : ℝ := -(√(N:ℝ)+1/2)
  let ν := (oyRankedPathLaw n 1).map (oyRankedAffineShift n d e)
  let C := oyMovingUnitRankedPath hN n ht
  let μ := ν.map C
  let b := √(N:ℝ)*t+a
  have hA : ((oyMovingUnitTime hN ht a : Ioi (0:ℝ)):ℝ) = b :=
    oyMovingUnitTime_apply_of_ge hN ht ha
  have hb : 0 < b := hA ▸ (oyMovingUnitTime hN ht a).property
  have hClock (s : ℝ) (hs : 0 ≤ s) :
      ((oyMovingUnitTime hN ht (a+s) : Ioi (0:ℝ)):ℝ) = b+s := by
    have hNear : t/2 ≤ t+(a+s)/√(N:ℝ) := ha.trans (add_le_add_right
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right hs) (sqrt_nonneg _)) t)
    rw [oyMovingUnitTime_apply_of_ge hN ht hNear]
    unfold b
    ring
  let cO (x : OYSpatialOutsideTime a T) : OYRankedOutsideTime b T :=
    ⟨oyMovingUnitTime hN ht x.val,by
      rcases x.property with h | h
      · exact Or.inl ((monotone_oyMovingUnitTime hN ht h).trans_eq hA)
      · exact Or.inr ((hClock (T:ℝ) T.property).symm.trans_le (monotone_oyMovingUnitTime hN ht h))⟩
  let U (f : OYRankedOutside n b T) : OYSpatialOutside n a T :=
    fun i ↦ (f i).comp ⟨cO,by unfold cO; fun_prop⟩
  have hU : Measurable U := Measurable.of_eval fun i ↦
    (ContinuousMap.continuous_precomp _).measurable.comp (measurable_pi_apply i)
  let O := oySpatialOutside n a T
  let W := oySpatialWindow n a T
  let O₀ := oyRankedOutside n b T
  let W₀ := oyRankedWindow n hb T
  let r := oySpatialWindowEndpoints n a T
  let r₀ := oyRankedWindowEndpoints n hb T
  have hO : O ∘ C = U ∘ O₀ := rfl
  have hW : W ∘ C = W₀ := by
    funext f i
    apply ContinuousMap.ext
    intro s
    exact congrArg (f i) (Subtype.ext (hClock (s.val:ℝ) s.val.property))
  have hr : r ∘ U = r₀ := by
    funext f
    apply Prod.ext
    · funext i
      exact congrArg (f i) (Subtype.ext (Subtype.ext hA))
    · funext i
      exact congrArg (f i) (Subtype.ext (Subtype.ext (hClock (T:ℝ) T.property)))
  let L := Fin (l+1) → C(Iic T,ℝ)
  let fExt : OYRankedOutside n b T × L → OYSpatialOutside n a T × L := Prod.map U id
  have hExt : Measurable fExt := hU.prodMap measurable_id
  let X := fun f ↦ (O f,fun i : Fin (l+1) ↦ W f (Fin.natAdd (m+1) i))
  let Y := fun f (i : Fin (m+1)) ↦ W f (Fin.castAdd (l+1) i)
  let X₀ := fun f ↦ (O₀ f,fun i : Fin (l+1) ↦ W₀ f (Fin.natAdd (m+1) i))
  let Y₀ := fun f (i : Fin (m+1)) ↦ W₀ f (Fin.castAdd (l+1) i)
  let K := brownianSoftTopBlockCompactKernel m l 1 hT oyTodaHamiltonian r
    (continuous_oySpatialWindowEndpoints n a T).measurable
  let K₀ := brownianSoftTopBlockCompactKernel m l 1 hT oyTodaHamiltonian r₀
    (measurable_oyRankedWindowEndpoints n hb T)
  let _ : IsMarkovKernel K := isMarkovKernel_brownianSoftTopBlockCompactKernel m l 1 hT _
    (fun v ↦ (exp_pos v).le) r _
  let _ : IsMarkovKernel K₀ := isMarkovKernel_brownianSoftTopBlockCompactKernel m l 1 hT _
    (fun v ↦ (exp_pos v).le) r₀ _
  have hK (p : OYRankedOutside n b T × L) : K₀ p = K (fExt p) := by
    simp only [K₀,K,brownianSoftTopBlockCompactKernel_apply]
    change _ = (brownianSoftTopBlockStateKernel m l 1 hT oyTodaHamiltonian
      (r (U p.1),brownianBridgeWindowExtend T p.2)).map (brownianBridgeWindowRestrict T)
    have h := congrFun hr p.1
    change r (U p.1) = r₀ p.1 at h
    rw [h]
  have mX₀ : Measurable X₀ := (measurable_oyRankedOutside n b T).prodMk
    (Measurable.of_eval fun i ↦ (measurable_pi_apply (Fin.natAdd (m+1) i)).comp (measurable_oyRankedWindow n hb T))
  have mY₀ : Measurable Y₀ := Measurable.of_eval fun i ↦ (measurable_pi_apply (Fin.castAdd (l+1) i)).comp
    (measurable_oyRankedWindow n hb T)
  have mX : Measurable X := (continuous_oySpatialOutside n a T).measurable.prodMk
    (Measurable.of_eval fun i ↦ (measurable_pi_apply (Fin.natAdd (m+1) i)).comp (continuous_oySpatialWindow n a T).measurable)
  have mY : Measurable Y := Measurable.of_eval fun i ↦ (measurable_pi_apply (Fin.castAdd (l+1) i)).comp
    (continuous_oySpatialWindow n a T).measurable
  have mC : Measurable C := Measurable.of_eval fun i ↦
    (ContinuousMap.continuous_precomp (oyMovingUnitTime hN ht)).measurable.comp (measurable_pi_apply i)
  have hfX (p) : X (C p) = fExt (X₀ p) :=
    Prod.ext (congrFun hO p) (funext fun i ↦ congrFun (congrFun hW p) (Fin.natAdd (m+1) i))
  have hfY (p) : Y (C p) = Y₀ p := funext fun i ↦ congrFun (congrFun hW p) (Fin.castAdd (l+1) i)
  have hToda' := oyRankedPathLaw_affine_topBlockSoftGibbs_of_todaBridge hToda m l d e hb hT
  change ν.map (fun f ↦ (X₀ f,Y₀ f)) = (ν.map X₀).compProd K₀ at hToda'
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (oyRankedAffineShift n d e).measurable.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure (ν.map X₀) :=
    (Measure.isProbabilityMeasure_map_iff mX₀.aemeasurable).2 inferInstance
  have hMove := map_compProd_keep_interior_of_factor (ν.map X₀) hExt K₀ K hK
  have hLaw := (hasLaw_oyMovingCenteredRankedPath_unitTemperature hN n ht).map_eq
  change (_ : Measure (Fin (n+1) → C(ℝ,ℝ))).map _ = _
  rw [hLaw]
  change μ.map (fun f ↦ (X f,Y f)) = (μ.map X).compProd K
  unfold μ
  rw [Measure.map_map (mX.prodMk mY) mC,Measure.map_map mX mC]
  have hPair : (fun f ↦ (X f,Y f)) ∘ C = (fun q ↦ (fExt q.1,q.2)) ∘ (fun f ↦ (X₀ f,Y₀ f)) :=
    funext fun p ↦ Prod.ext (hfX p) (hfY p)
  have hExtComp : X ∘ C = fExt ∘ X₀ := funext hfX
  have mJoin : Measurable (fun p : (OYRankedOutside n b T × L) × (Fin (m+1) → C(Iic T,ℝ)) ↦
      (fExt p.1,p.2)) := (hExt.comp measurable_fst).prodMk measurable_snd
  rw [hPair,hExtComp,← Measure.map_map mJoin (mX₀.prodMk mY₀),← Measure.map_map hExt mX₀,hToda']
  exact hMove

end HalfSpaceKPZ.Polymer
