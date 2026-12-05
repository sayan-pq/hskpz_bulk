module

public import HalfSpaceKPZ.Polymer.KPZScaledGibbsAcceptanceCriterion
public import HalfSpaceKPZ.Probability.BrownianSoftBlockMidpointLowWallScaled

/-! # An entrance to finite height for the curve below a tight prefix -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private abbrev Paths := ℕ → C(ℝ,ℝ)
private abbrev Params (m : ℕ) (T : ℝ≥0) := BrownianCompactOneLowerParameters m T
private abbrev Window (m : ℕ) (T : ℝ≥0) := Fin (m+1) → C(Iic T,ℝ)

/-- The empirical height of a finite KPZ prefix with its common parabola restored. -/
@[expose] def kpzScaledPrefixParabolicMean (m : ℕ) (f : ℕ → C(ℝ,ℝ)) (x : ℝ) : ℝ :=
  gaussianVectorMean m (fun i ↦ f i.val x)+x^2

private def pinMean {m : ℕ} {T : ℝ≥0} (p : Params m T) : ℝ :=
  (gaussianVectorMean m p.1.1+gaussianVectorMean m p.1.2)/2

private theorem continuous_pinMean {m : ℕ} {T : ℝ≥0} : Continuous (pinMean (m := m) (T := T)) := by
  unfold pinMean
  let _ := continuous_gaussianVectorMean m
  fun_prop

private def windowCap {m : ℕ} {T : ℝ≥0} (B : ℝ) : Set (Window m T) :=
  {q | ∀ i s, |q i s| ≤ B}

private theorem isClosed_windowCap {m : ℕ} {T : ℝ≥0} (B : ℝ) :
    IsClosed (windowCap (m := m) (T := T) B) := by
  rw [show windowCap B = ⋂ i : Fin (m+1), ⋂ s : Iic T, {q : Window m T | |q i s| ≤ B} by
    ext q
    simp [windowCap]]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun s ↦ isClosed_le
    ((((continuous_eval_const s).comp (continuous_apply i)).abs)) continuous_const

/-- The wall-depth threshold in the common Gaussian midpoint comparison. -/
def kpzScaledBlockLowWallHeight (m : ℕ) (T : ℝ≥0) (B : ℝ) :=
  3*B+√2*√(((T/4)/((m:ℝ≥0)+1):ℝ≥0):ℝ)+1

private theorem measure_blockCommonMidpointRise_le (μ : ProbabilityMeasure Paths)
    (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0) (B : ℝ)
    (hGibbs : let E := oySpatialTopBlockPrefixExterior m 0 a T
      let I := oySpatialTopBlockWindow m a T
      μ.toMeasure.map (fun f ↦ (E f,I f)) =
        (μ.toMeasure.map E).compProd (kpzScaledSoftPrefixKernel m 0 a hT c))
    (hK : ∀ p : Params m T, |pinMean p| ≤ B →
      (∀ s, p.2 s ≤ -kpzScaledBlockLowWallHeight m T B) →
      ∀ {S : Set (Window m T)}, MeasurableSet S → S ⊆ windowCap B →
      (∀ q ∈ S, pinMean p+(T:ℝ)^2/8 ≤
        gaussianVectorMean m (fun i ↦ q i ⟨T/2,(div_lt_self hT (by norm_num)).le⟩)) →
      brownianSoftNearestLowerCompactKernel m (√2) hT
        (scaledPrefactorExponentialBridgeHamiltonian 2 c) p S ≤ scaledBlockLowWallTail T) :
    let P := kpzScaledGibbsAcceptanceParameters m a T
    let I := oySpatialTopBlockWindow m a T
    let s : Iic T := ⟨T/2,(div_lt_self hT (by norm_num)).le⟩
    μ.toMeasure {f | (∀ t, (P f).2 t ≤ -kpzScaledBlockLowWallHeight m T B) ∧ |pinMean (P f)| ≤ B ∧
      I f ∈ windowCap B ∧ pinMean (P f)+(T:ℝ)^2/8 ≤ gaussianVectorMean m (fun i ↦ I f i s)} ≤
      scaledBlockLowWallTail T := by
  intro P I s
  let H := scaledPrefactorExponentialBridgeHamiltonian 2 c
  let K := brownianSoftNearestLowerCompactKernel m (√2) hT H
  let S : Set (Params m T × Window m T) := {z |
    (∀ t, z.1.2 t ≤ -kpzScaledBlockLowWallHeight m T B) ∧ |pinMean z.1| ≤ B ∧
      z.2 ∈ windowCap B ∧ pinMean z.1+(T:ℝ)^2/8 ≤ gaussianVectorMean m (fun i ↦ z.2 i s)}
  have hH : ∀ x, 0 ≤ H x := scaledPrefactorExponentialBridgeHamiltonian_nonneg (by norm_num) _
  let _ : IsMarkovKernel K := isMarkovKernel_brownianSoftNearestLowerCompactKernel m (√2) hT H hH
  have hEval : Continuous (fun z : Params m T × Window m T ↦ gaussianVectorMean m (fun i ↦ z.2 i s)) :=
    (continuous_gaussianVectorMean m).comp (continuous_pi fun i ↦
      (continuous_eval_const s).comp ((continuous_apply i).comp continuous_snd))
  have hPin := continuous_pinMean (m := m) (T := T) |>.comp
    (continuous_fst : Continuous (Prod.fst : Params m T × Window m T → Params m T))
  have hWall : IsClosed {z : Params m T × Window m T | ∀ t, z.1.2 t ≤ -kpzScaledBlockLowWallHeight m T B} := by
    rw [show {z : Params m T × Window m T | ∀ t, z.1.2 t ≤ -kpzScaledBlockLowWallHeight m T B} =
      ⋂ t : Iic T, {z : Params m T × Window m T | z.1.2 t ≤ -kpzScaledBlockLowWallHeight m T B} by ext z; simp]
    exact isClosed_iInter fun t ↦ isClosed_le ((continuous_eval_const t).comp
      (continuous_snd.comp continuous_fst)) continuous_const
  have mS : MeasurableSet S := (hWall.inter ((isClosed_le hPin.abs continuous_const).inter
    ((isClosed_windowCap B |>.preimage continuous_snd).inter
      (isClosed_le (hPin.add_const _) hEval)))).measurableSet
  have mP : Measurable P := (continuous_kpzScaledGibbsAcceptanceParameters _ _ _).measurable
  have mI : Measurable I := (continuous_oySpatialTopBlockWindow _ _ _).measurable
  have hLaw : μ.toMeasure.map (fun f ↦ (P f,I f)) = (μ.toMeasure.map P).compProd K :=
    map_kpzScaledGibbsAcceptanceParameters_window_eq_softNearestLower_of_prefix m a hT c hGibbs
  change μ.toMeasure ((fun f ↦ (P f,I f)) ⁻¹' S) ≤ _
  rw [← Measure.map_apply (mP.prodMk mI) mS,hLaw,Measure.compProd_apply mS]
  have hSlice (p : Params m T) : K p (Prod.mk p ⁻¹' S) ≤ scaledBlockLowWallTail T := by
    by_cases hp : (∀ t, p.2 t ≤ -kpzScaledBlockLowWallHeight m T B) ∧ |pinMean p| ≤ B
    · exact hK p hp.2 hp.1 (measurable_prodMk_left mS) (fun _ h ↦ h.2.2.1)
        (fun _ h ↦ h.2.2.2)
    · have hE : Prod.mk p ⁻¹' S = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h ↦ hp ⟨h.1,h.2.1⟩
      rw [hE,measure_empty]
      exact zero_le
  let _ : IsProbabilityMeasure (μ.toMeasure.map P) := (Measure.isProbabilityMeasure_map_iff mP.aemeasurable).2 inferInstance
  exact (lintegral_mono hSlice).trans_eq (by rw [lintegral_const,measure_univ,mul_one])

/-- A uniformly low next line is unlikely when the finite prefix is
compactly bounded and its parabolic empirical mean is controlled at
the two endpoints and the midpoint. -/
theorem measure_kpzScaledNextRank_lowWindow_le (m : ℕ) {T : ℝ≥0} (hT : 0 < T) (a : ℝ)
    {M B : ℝ} (hB : 0 ≤ B) (hGap : 2*M < (T:ℝ)^2/8) :
    ∀ᶠ c : ℝ≥0 in atTop, ∀ μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ)),
      (let E := oySpatialTopBlockPrefixExterior m 0 a T
       let I := oySpatialTopBlockWindow m a T
       μ.toMeasure.map (fun f ↦ (E f,I f)) =
         (μ.toMeasure.map E).compProd (kpzScaledSoftPrefixKernel m 0 a hT c)) →
      μ.toMeasure {f | ∀ x ∈ Icc a (a+(T:ℝ)), f (m+1) x ≤ -kpzScaledBlockLowWallHeight m T B} ≤
        (μ.toMeasure {f | ∃ (i : Fin (m+1)) (x : ℝ), x ∈ Icc a (a+(T:ℝ)) ∧ B < |f i.val x|} +
        μ.toMeasure {f | M < |kpzScaledPrefixParabolicMean m f a|} +
        μ.toMeasure {f | M < |kpzScaledPrefixParabolicMean m f (a+(T:ℝ)/2)|} +
        μ.toMeasure {f | M < |kpzScaledPrefixParabolicMean m f (a+(T:ℝ))|}) +
        scaledBlockLowWallTail T := by
  filter_upwards [eventually_brownianSoftNearestLowerCompactKernel_blockCommonMidpointRise_le
    m hT hB] with c hK
  intro μ hGibbs
  let P := kpzScaledGibbsAcceptanceParameters m a T
  let I := oySpatialTopBlockWindow m a T
  let s : Iic T := ⟨T/2,(div_lt_self hT (by norm_num)).le⟩
  let A : Set Paths := {f | ∃ (i : Fin (m+1)) (x : ℝ), x ∈ Icc a (a+(T:ℝ)) ∧ B < |f i.val x|}
  let D (x : ℝ) : Set Paths := {f | M < |kpzScaledPrefixParabolicMean m f x|}
  let G : Set Paths := {f | (∀ t, (P f).2 t ≤ -kpzScaledBlockLowWallHeight m T B) ∧ |pinMean (P f)| ≤ B ∧
      I f ∈ windowCap B ∧ pinMean (P f)+(T:ℝ)^2/8 ≤ gaussianVectorMean m (fun i ↦ I f i s)}
  have hBound : μ.toMeasure G ≤ scaledBlockLowWallTail T :=
    measure_blockCommonMidpointRise_le μ m a hT c B hGibbs hK
  have hSub : {f : Paths | ∀ x ∈ Icc a (a+(T:ℝ)), f (m+1) x ≤ -kpzScaledBlockLowWallHeight m T B} ⊆
      (A ∪ D a ∪ D (a+(T:ℝ)/2) ∪ D (a+(T:ℝ))) ∪ G := by
    intro f hf
    by_cases hh : f ∈ A ∪ D a ∪ D (a+(T:ℝ)/2) ∪ D (a+(T:ℝ))
    · exact Or.inl hh
    have hCap (i : Fin (m+1)) (x : ℝ) (hx : x ∈ Icc a (a+(T:ℝ))) : |f i.val x| ≤ B :=
      le_of_not_gt fun h ↦ hh (Or.inl (Or.inl (Or.inl ⟨i,x,hx,h⟩)))
    have hLoc (t : Iic T) : a+(t.val:ℝ) ∈ Icc a (a+(T:ℝ)) := ⟨by simp,add_le_add_right t.property a⟩
    have hA : a ∈ Icc a (a+(T:ℝ)) := ⟨le_rfl,by simp⟩
    have hZ : a+(T:ℝ) ∈ Icc a (a+(T:ℝ)) := ⟨hA.2,le_rfl⟩
    have hPinA : |gaussianVectorMean m (P f).1.1| ≤ B :=
      abs_gaussianVectorMean_le m _ (fun i ↦ hCap i _ hA)
    have hPinZ : |gaussianVectorMean m (P f).1.2| ≤ B :=
      abs_gaussianVectorMean_le m _ (fun i ↦ hCap i _ hZ)
    have hPin : |pinMean (P f)| ≤ B := by
      unfold pinMean
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).2
      exact (abs_add_le ..).trans (by linarith only [hPinA,hPinZ])
    refine Or.inr ⟨fun t ↦ hf _ (hLoc t),hPin,fun i t ↦ hCap i _ (hLoc t),?_⟩
    have ha : |kpzScaledPrefixParabolicMean m f a| ≤ M :=
      le_of_not_gt fun h ↦ hh (Or.inl (Or.inl (Or.inr h)))
    have hm : |kpzScaledPrefixParabolicMean m f (a+(T:ℝ)/2)| ≤ M :=
      le_of_not_gt fun h ↦ hh (Or.inl (Or.inr h))
    have hz : |kpzScaledPrefixParabolicMean m f (a+(T:ℝ))| ≤ M :=
      le_of_not_gt fun h ↦ hh (Or.inr h)
    change (gaussianVectorMean m (fun i : Fin (m+1) ↦ f i.val a) +
      gaussianVectorMean m (fun i : Fin (m+1) ↦ f i.val (a+(T:ℝ))))/2 + (T:ℝ)^2/8 ≤
        gaussianVectorMean m (fun i : Fin (m+1) ↦ f i.val (a+((T/2:ℝ≥0):ℝ)))
    rw [NNReal.coe_div,NNReal.coe_ofNat]
    unfold kpzScaledPrefixParabolicMean at ha hm hz
    have hPar : (a+(T:ℝ)/2)^2 = (a^2+(a+(T:ℝ))^2)/2-(T:ℝ)^2/4 := by ring
    linarith only [(abs_le.mp ha).2,(abs_le.mp hz).2,(abs_le.mp hm).1,hPar,hGap]
  exact (measure_mono hSub).trans ((measure_union_le ..).trans (add_le_add
    ((measure_union_le ..).trans (add_le_add ((measure_union_le ..).trans
      (add_le_add (measure_union_le ..) le_rfl)) le_rfl)) hBound))


/-- At a sufficiently large fixed window length, the line below the
controlled prefix reaches a finite height with arbitrarily high probability. -/
theorem exists_windowLength_eventually_kpzScaledNextRank_reaches
    (μ : ℕ → ProbabilityMeasure (ℕ → C(ℝ,ℝ))) (m : ℕ) {c : ℕ → ℝ≥0} (hc : Tendsto c atTop atTop)
    (hM : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ x : ℝ, ∀ᶠ n in atTop,
      (μ n).toMeasure {f | M < |kpzScaledPrefixParabolicMean m f x|} ≤ ENNReal.ofReal ε)
    (hCap : ∀ (a b : ℝ) (ε : ℝ), 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      (μ n).toMeasure {f | ∃ (i : Fin (m+1)) (x : ℝ), x ∈ Icc a b ∧ B < |f i.val x|} ≤
        ENNReal.ofReal ε)
    (hGibbs : ∀ (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockPrefixExterior m 0 a T
      let I := oySpatialTopBlockWindow m a T
      ∀ᶠ n in atTop, (μ n).toMeasure.map (fun f ↦ (E f,I f)) =
        ((μ n).toMeasure.map E).compProd (kpzScaledSoftPrefixKernel m 0 a hT (c n)))
    {η : ℝ} (hη : 0 < η) :
    ∃ T : ℝ≥0, 0 < T ∧ ∀ a : ℝ, ∃ B : ℝ, ∀ᶠ n in atTop,
      (μ n).toMeasure {f | ∀ x ∈ Icc a (a+(T:ℝ)), f (m+1) x ≤ -B} ≤ ENNReal.ofReal η := by
  let ε := η/5
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  obtain ⟨M,hM⟩ := hM ε hε
  have hGrow : Tendsto (fun t : ℝ≥0 ↦ (t:ℝ)^2/8) atTop atTop := by
    have hCoe : Tendsto (fun t : ℝ≥0 ↦ (t:ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
    have hPow : Tendsto (fun t : ℝ ↦ t^2) atTop atTop := tendsto_pow_atTop (by norm_num)
    simpa only [div_eq_mul_inv, Function.comp_def] using
      (hPow.comp hCoe).atTop_mul_const (by norm_num : 0 < (8:ℝ)⁻¹)
  have hLengths : ∀ᶠ T : ℝ≥0 in atTop, 1 ≤ T ∧ 2*M < (T:ℝ)^2/8 ∧
      scaledBlockLowWallTail T ≤ ENNReal.ofReal ε := by
    filter_upwards [eventually_ge_atTop (1:ℝ≥0),hGrow.eventually_gt_atTop (2*M),
      tendsto_scaledBlockLowWallTail.eventually_le_const hε'] with T h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨T,hT₁,hGap,hTail⟩ := hLengths.exists
  have hT : 0 < T := zero_lt_one.trans_le hT₁
  refine ⟨T,hT,fun a ↦ ?_⟩
  obtain ⟨B,hB,hCap⟩ := hCap a (a+(T:ℝ)) ε hε
  refine ⟨kpzScaledBlockLowWallHeight m T B,?_⟩
  filter_upwards [hCap,hM a,hM (a+(T:ℝ)/2),hM (a+(T:ℝ)),hGibbs a T hT,
    hc.eventually (measure_kpzScaledNextRank_lowWindow_le m hT a hB hGap)] with n hC hA hI hZ hg hk
  refine (hk (μ n) hg).trans ?_
  calc
    _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ε + ENNReal.ofReal ε + ENNReal.ofReal ε + ENNReal.ofReal ε :=
      add_le_add (add_le_add (add_le_add (add_le_add hC hA) hI) hZ) hTail
    _ = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add hε.le hε.le,← ENNReal.ofReal_add (by positivity) hε.le,
        ← ENNReal.ofReal_add (by positivity) hε.le,← ENNReal.ofReal_add (by positivity) hε.le]
      congr 1
      unfold ε
      ring

end HalfSpaceKPZ.Polymer
