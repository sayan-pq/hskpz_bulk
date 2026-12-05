module

public import HalfSpaceKPZ.Polymer.KPZScaledGibbsAcceptanceCriterion
public import HalfSpaceKPZ.Probability.BrownianSoftBridgeLowWall

/-! # A parabolic top curve forces the second curve to reach a finite height -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private abbrev Paths := ℕ → C(ℝ,ℝ)
private abbrev Params (T : ℝ≥0) := BrownianCompactOneLowerParameters 0 T
private abbrev Window (T : ℝ≥0) := Fin 1 → C(Iic T,ℝ)

private def chord {T : ℝ≥0} (p : Params T) (s : Iic T) :=
  brownianBridgeAffineCenter T (p.1.1 0) (p.1.2 0) s.val

private theorem continuous_chord {T : ℝ≥0} (s : Iic T) : Continuous (fun p : Params T ↦ chord p s) := by
  unfold chord brownianBridgeAffineCenter
  fun_prop

private def wallBelowChord {T : ℝ≥0} (K : ℝ) (p : Params T) : Prop :=
  ∀ s : Iic T, p.2 s + K + 1 ≤ chord p s

private theorem measurableSet_wallBelowChord {T : ℝ≥0} (K : ℝ) :
    MeasurableSet {p : Params T | wallBelowChord K p} := by
  have hEq : {p : Params T | wallBelowChord K p} =
      ⋂ s : Iic T, {p : Params T | p.2 s + K + 1 ≤ chord p s} := by ext p; simp [wallBelowChord]
  rw [hEq]
  apply (isClosed_iInter fun s ↦ isClosed_le (((continuous_eval_const s).comp continuous_snd).add_const K |>.add_const 1)
    (continuous_chord s)).measurableSet

private theorem chord_ge_of_endpoints {T : ℝ≥0} (hT : 0 < T) {p : Params T} {z : ℝ}
    (h₀ : z ≤ p.1.1 0) (h₁ : z ≤ p.1.2 0) (s : Iic T) :
    z ≤ chord p s := by
  let u := (s.val:ℝ)/(T:ℝ)
  have hu₀ : 0 ≤ u := div_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  have hu₁ : u ≤ 1 := (div_le_one (show (0:ℝ) < T from hT)).2 s.property
  have h := add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hu₁)) (mul_le_mul_of_nonneg_left h₁ hu₀)
  change (1-u)*z+u*z ≤ chord p s at h
  convert h using 1
  ring

private theorem chord_midpoint {T : ℝ≥0} (hT : 0 < T) (p : Params T)
    (hHalf : T/2 ≤ T) :
    chord p ⟨T/2,hHalf⟩ = (p.1.1 0+p.1.2 0)/2 := by
  change (1-((T/2:ℝ≥0):ℝ)/(T:ℝ))*p.1.1 0+((T/2:ℝ≥0):ℝ)/(T:ℝ)*p.1.2 0 = _
  rw [NNReal.coe_div,NNReal.coe_ofNat]
  field_simp [show (T:ℝ) ≠ 0 from NNReal.coe_ne_zero.mpr hT.ne']
  ring

private theorem measure_wallBelowChord_chordRise_le (μ : ProbabilityMeasure Paths)
    (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0) (K : ℝ) {q : ℝ} (hq : 0 < q)
    {δ : ℝ≥0∞}
    (hGibbs : let E := oySpatialTopBlockPrefixExterior 0 0 a T
      let I := oySpatialTopBlockWindow 0 a T
      μ.toMeasure.map (fun f ↦ (E f,I f)) =
        (μ.toMeasure.map E).compProd (kpzScaledSoftPrefixKernel 0 0 a hT c))
    (hδ : ∀ p : Params T, wallBelowChord K p →
      δ ≤ brownianSoftNearestLowerAcceptance 0 (√2) hT (scaledPrefactorExponentialBridgeHamiltonian 2 c) p)
    (s : Iic T) :
    μ.toMeasure {f | wallBelowChord K (kpzScaledGibbsAcceptanceParameters 0 a T f) ∧
      chord (kpzScaledGibbsAcceptanceParameters 0 a T f) s+q < oySpatialTopBlockWindow 0 a T f 0 s} ≤
      δ⁻¹*ENNReal.ofReal (exp (-q^2/(T:ℝ))) := by
  let P := kpzScaledGibbsAcceptanceParameters 0 a T
  let I := oySpatialTopBlockWindow 0 a T
  let H := scaledPrefactorExponentialBridgeHamiltonian 2 c
  let B := brownianSoftNearestLowerCompactKernel 0 (√2) hT H
  let S : Set (Params T × Window T) := {z | wallBelowChord K z.1 ∧ chord z.1 s+q < z.2 0 s}
  have hH : ∀ x, 0 ≤ H x := scaledPrefactorExponentialBridgeHamiltonian_nonneg (by norm_num) _
  let _ : IsMarkovKernel B := isMarkovKernel_brownianSoftNearestLowerCompactKernel 0 (√2) hT H hH
  have mEval : Measurable (fun z : Params T × Window T ↦ z.2 0 s) :=
    (ContinuousMap.measurable_eval s).comp ((measurable_pi_apply (0:Fin 1)).comp measurable_snd)
  have mS : MeasurableSet S := (measurable_fst (measurableSet_wallBelowChord K)).inter
    (measurableSet_lt (((continuous_chord s).measurable.comp measurable_fst).add_const q) mEval)
  have mP : Measurable P := (continuous_kpzScaledGibbsAcceptanceParameters _ _ _).measurable
  have mI : Measurable I := (continuous_oySpatialTopBlockWindow _ _ _).measurable
  have hLaw : μ.toMeasure.map (fun f ↦ (P f,I f)) = (μ.toMeasure.map P).compProd B :=
    map_kpzScaledGibbsAcceptanceParameters_window_eq_softNearestLower_of_prefix 0 a hT c hGibbs
  change μ.toMeasure ((fun f ↦ (P f,I f)) ⁻¹' S) ≤ _
  rw [← Measure.map_apply (mP.prodMk mI) mS,hLaw,Measure.compProd_apply mS]
  have hP (p : Params T) : B p (Prod.mk p ⁻¹' S) ≤ δ⁻¹*ENNReal.ofReal (exp (-q^2/(T:ℝ))) := by
    by_cases hp : wallBelowChord K p
    · have hE : Prod.mk p ⁻¹' S = {f : Window T | chord p s+q < f 0 s} := by
        ext f
        exact ⟨fun h ↦ h.2,fun h ↦ ⟨hp,h⟩⟩
      rw [hE]
      have h := brownianSoftNearestLowerCompactKernel_chordRise_le (sqrt_pos.mpr two_pos) hT H hH p
        (hδ p hp) (s := s) hq
      have hExp : -2*q^2/((√2)^2*(T:ℝ)) = -q^2/(T:ℝ) := by
        rw [sq_sqrt two_pos.le]
        ring
      simpa only [hExp,B,chord] using h
    · have hE : Prod.mk p ⁻¹' S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun _ h ↦ hp h.1
      rw [hE,measure_empty]
      exact zero_le
  have hProb : IsProbabilityMeasure (μ.toMeasure.map P) := (Measure.isProbabilityMeasure_map_iff mP.aemeasurable).2 inferInstance
  exact (lintegral_mono hP).trans_eq (by rw [lintegral_const,measure_univ,mul_one])

/-- For a length-(T) window, parabolic control of three deterministic
top coordinates and a uniformly low second curve would force a
size-(T^2/8) rise above the pinned chord. The exact scalar soft Gibbs
law makes that event exponentially small in (T^3). -/
theorem measure_kpzScaledSecondRank_lowWindow_le {T : ℝ≥0} (hT : 0 < T) (a : ℝ)
    {M : ℝ} (_hM : 0 ≤ M) (hGap : 2*M < (T:ℝ)^2/8) :
    ∀ᶠ c : ℝ≥0 in atTop, ∀ μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ)),
      (let E := oySpatialTopBlockPrefixExterior 0 0 a T
       let I := oySpatialTopBlockWindow 0 a T
       μ.toMeasure.map (fun f ↦ (E f,I f)) =
         (μ.toMeasure.map E).compProd (kpzScaledSoftPrefixKernel 0 0 a hT c)) →
      μ.toMeasure {f | ∀ x ∈ Icc a (a+(T:ℝ)),
        f 1 x ≤ -(M+max (a^2) ((a+(T:ℝ))^2)+(T:ℝ)+1)} ≤
        (μ.toMeasure {f | M < |f 0 a+a^2|} +
        μ.toMeasure {f | M < |f 0 (a+(T:ℝ)/2)+(a+(T:ℝ)/2)^2|} +
        μ.toMeasure {f | M < |f 0 (a+(T:ℝ))+(a+(T:ℝ))^2|}) +
        (ENNReal.ofReal (exp (-1)) * (1-ENNReal.ofReal (exp (-(T:ℝ)))))⁻¹ *
          ENNReal.ofReal (exp (-(T:ℝ)^3/64)) := by
  let δ : ℝ≥0∞ := ENNReal.ofReal (exp (-1)) * (1-ENNReal.ofReal (exp (-(T:ℝ))))
  have hσ : 0 < (√2:ℝ) := sqrt_pos.mpr two_pos
  have hT' : (0:ℝ) < T := hT
  filter_upwards [eventually_brownianSoftNearestLowerAcceptance_ge_of_lowWall
    hσ (by norm_num : 0 ≤ (2:ℝ)) hT' hT] with c hLow
  intro μ hGibbs
  let P := kpzScaledGibbsAcceptanceParameters 0 a T
  let I := oySpatialTopBlockWindow 0 a T
  let s : Iic T := ⟨T/2,(div_lt_self hT (by norm_num)).le⟩
  let q := (T:ℝ)^2/8
  have hq : 0 < q := by dsimp [q]; positivity
  have hs : (s.val:ℝ) = (T:ℝ)/2 := rfl
  have hEq₁ : -2*(T:ℝ)^2/((√2)^2*(T:ℝ)) = -(T:ℝ) := by
    rw [sq_sqrt two_pos.le]
    field_simp
  have hZ (p : Params T) (hp : wallBelowChord (T:ℝ) p) :
      δ ≤ brownianSoftNearestLowerAcceptance 0 (√2) hT (scaledPrefactorExponentialBridgeHamiltonian 2 c) p := by
    simpa only [δ,hEq₁] using hLow p hp
  have hBound := measure_wallBelowChord_chordRise_le μ a hT c (T:ℝ) hq hGibbs hZ s
  have hEq₂ : -q^2/(T:ℝ) = -(T:ℝ)^3/64 := by unfold q; field_simp; ring
  rw [hEq₂] at hBound
  let L := M+max (a^2) ((a+(T:ℝ))^2)+(T:ℝ)+1
  let B (x : ℝ) : Set Paths := {f | M < |f 0 x+x^2|}
  let C : Set Paths := {f | wallBelowChord (T:ℝ) (P f) ∧ chord (P f) s+q < I f 0 s}
  have hSub : {f : Paths | ∀ x ∈ Icc a (a+(T:ℝ)), f 1 x ≤ -L} ⊆
      (B a ∪ B (a+(T:ℝ)/2) ∪ B (a+(T:ℝ))) ∪ C := by
    intro f hf
    by_cases h : f ∈ B a ∪ B (a+(T:ℝ)/2) ∪ B (a+(T:ℝ))
    · exact Or.inl h
    have hA : |f 0 a+a^2| ≤ M := le_of_not_gt fun ha ↦ h (Or.inl (Or.inl ha))
    have hM' : |f 0 (a+(T:ℝ)/2)+(a+(T:ℝ)/2)^2| ≤ M :=
      le_of_not_gt fun hm ↦ h (Or.inl (Or.inr hm))
    have hB : |f 0 (a+(T:ℝ))+(a+(T:ℝ))^2| ≤ M := le_of_not_gt fun hb ↦ h (Or.inr hb)
    have hp₀ : (P f).1.1 0 = f 0 a := rfl
    have hp₁ : (P f).1.2 0 = f 0 (a+(T:ℝ)) := rfl
    refine Or.inr ⟨fun t ↦ ?_,?_⟩
    · have hLoc : a+(t.val:ℝ) ∈ Icc a (a+(T:ℝ)) := ⟨by simp,add_le_add_right t.property a⟩
      have hW : (P f).2 t ≤ -L := hf _ hLoc
      have hMin := chord_ge_of_endpoints hT (p := P f) (z := -M-max (a^2) ((a+(T:ℝ))^2))
        (by rw [hp₀]; linarith only [(abs_le.mp hA).1,le_max_left (a^2) ((a+(T:ℝ))^2)])
        (by rw [hp₁]; linarith only [(abs_le.mp hB).1,le_max_right (a^2) ((a+(T:ℝ))^2)]) t
      linarith only [hW,hMin,show L = _ from rfl]
    · change chord (P f) s+q < f 0 (a+(s.val:ℝ))
      rw [chord_midpoint hT (P f),hp₀,hp₁,hs]
      have hPar : (a+(T:ℝ)/2)^2 = (a^2+(a+(T:ℝ))^2)/2-(T:ℝ)^2/4 := by ring
      linarith only [(abs_le.mp hA).2,(abs_le.mp hB).2,(abs_le.mp hM').1,hPar,hGap,show q = (T:ℝ)^2/8 from rfl]
  change μ.toMeasure {f : Paths | ∀ x ∈ Icc a (a+(T:ℝ)), f 1 x ≤ -L} ≤ _
  exact (measure_mono hSub).trans ((measure_union_le ..).trans (add_le_add
    ((measure_union_le ..).trans (add_le_add (measure_union_le ..) le_rfl)) hBound))

/-- A parabolically controlled top curve forces the second rank to reach
a finite height on a sufficiently long deterministic window. The length
can be chosen simultaneously for every deterministic window location. -/
theorem exists_windowLength_eventually_kpzScaledSecondRank_reaches
    (μ : ℕ → ProbabilityMeasure (ℕ → C(ℝ,ℝ))) {c : ℕ → ℝ≥0} (hc : Tendsto c atTop atTop)
    (hTop : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧
      ∀ n x, (μ n).toMeasure {f | M < |f 0 x+x^2|} ≤ ENNReal.ofReal ε)
    (hGibbs : ∀ (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockPrefixExterior 0 0 a T
      let I := oySpatialTopBlockWindow 0 a T
      ∀ᶠ n in atTop, (μ n).toMeasure.map (fun f ↦ (E f,I f)) =
        ((μ n).toMeasure.map E).compProd (kpzScaledSoftPrefixKernel 0 0 a hT (c n)))
    {η : ℝ} (hη : 0 < η) :
    ∃ T : ℝ≥0, 0 < T ∧ ∀ a : ℝ, ∃ M : ℝ, ∀ᶠ n in atTop,
      (μ n).toMeasure {f | ∀ x ∈ Icc a (a+(T:ℝ)), f 1 x ≤ -M} ≤ ENNReal.ofReal η := by
  let ε := η/4
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨M,hM,hTail⟩ := hTop ε hε
  let δ₁ : ℝ≥0∞ := ENNReal.ofReal (exp (-1))*(1-ENNReal.ofReal (exp (-1)))
  have hNeg : ENNReal.ofReal (exp (-1)) < 1 := ENNReal.ofReal_lt_one.mpr
    (exp_lt_one_iff.mpr (by norm_num))
  have hδ₁ : 0 < δ₁ := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
    (pos_iff_ne_zero.mp (tsub_pos_of_lt hNeg))
  have hDecay : Tendsto (fun t : ℝ ↦ exp (-t^3/64)) atTop (𝓝 0) := by
    have hPow : Tendsto (fun t : ℝ ↦ t^3) atTop atTop := tendsto_pow_atTop (by norm_num)
    have hN := hPow.atTop_mul_const_of_neg (by norm_num : (-1/64:ℝ) < 0)
    apply tendsto_exp_atBot.comp
    convert hN using 1
    ext t
    ring
  have hLin := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hDecay)
  have hLim : Tendsto (fun t : ℝ ↦ δ₁⁻¹*ENNReal.ofReal (exp (-t^3/64))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero,mul_zero,Function.comp_def] using
      ENNReal.Tendsto.const_mul (a := δ₁⁻¹) hLin (Or.inr (ENNReal.inv_ne_top.mpr hδ₁.ne'))
  have hGrow : Tendsto (fun t : ℝ ↦ t^2/8) atTop atTop := by
    simpa only [div_eq_mul_inv] using (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0) :
      Tendsto (fun t : ℝ ↦ t^2) atTop atTop).atTop_mul_const (by norm_num : 0 < (8:ℝ)⁻¹)
  have ht : ∀ᶠ t : ℝ in atTop, 1 ≤ t ∧ 2*M < t^2/8 ∧ δ₁⁻¹*ENNReal.ofReal (exp (-t^3/64)) ≤
      ENNReal.ofReal ε := by
    filter_upwards [eventually_ge_atTop (1:ℝ),hGrow.eventually_gt_atTop (2*M),
      hLim.eventually_le_const (ENNReal.ofReal_pos.mpr hε)] with t h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨t,ht₁,ht₂,ht₃⟩ := ht.exists
  let T := t.toNNReal
  have ht₀ : 0 < t := zero_lt_one.trans_le ht₁
  have hT : 0 < T := Real.toNNReal_pos.mpr ht₀
  have hTt : (T:ℝ) = t := Real.coe_toNNReal _ ht₀.le
  refine ⟨T,hT,fun a ↦ ?_⟩
  refine ⟨M+max (a^2) ((a+(T:ℝ))^2)+(T:ℝ)+1,?_⟩
  have hWin := hc.eventually (measure_kpzScaledSecondRank_lowWindow_le (T := T) hT a hM
    (by rwa [hTt]))
  filter_upwards [hWin,hGibbs a T hT] with n hn hg
  have hNeg₁ : ENNReal.ofReal (exp (-(T:ℝ))) ≤ ENNReal.ofReal (exp (-1)) :=
    ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg (hTt ▸ ht₁)))
  have hδ : δ₁ ≤ ENNReal.ofReal (exp (-1))*(1-ENNReal.ofReal (exp (-(T:ℝ)))) :=
    mul_le_mul' le_rfl (tsub_le_tsub_left hNeg₁ 1)
  have hTerm : _ * ENNReal.ofReal (exp (-(T:ℝ)^3/64)) ≤ ENNReal.ofReal ε :=
    (mul_le_mul' (ENNReal.inv_le_inv.mpr hδ) le_rfl).trans (by rwa [hTt])
  refine (hn (μ n) hg).trans ?_
  calc
    _ ≤ (ENNReal.ofReal ε + ENNReal.ofReal ε + ENNReal.ofReal ε) + ENNReal.ofReal ε :=
      add_le_add (add_le_add (add_le_add (hTail n a) (hTail n (a+(T:ℝ)/2))) (hTail n (a+(T:ℝ)))) hTerm
    _ = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add hε.le hε.le,← ENNReal.ofReal_add (add_nonneg hε.le hε.le) hε.le,
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg hε.le hε.le) hε.le) hε.le]
      congr 1
      unfold ε
      ring

end HalfSpaceKPZ.Polymer
