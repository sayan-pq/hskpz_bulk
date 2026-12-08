import AggarwalHuang.FreeBridgeBottomRoof
import AggarwalHuang.FreeBridgeLowerEnvelope

/-!
# The free bottom curve stays near its endpoint chord
-/

namespace AggarwalHuang

open Set Filter MeasureTheory SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

private theorem brownianUnitBridgeFromTo_zero :
    brownianUnitBridgeFromTo 0 0 = brownianUnitBridgeMeasure := by
  unfold brownianUnitBridgeFromTo
  have h : unitChord 0 0 = 0 := by ext t; simp [unitChord_apply]
  rw [h]
  simp only [add_zero]
  change brownianUnitBridgeMeasure.map id = brownianUnitBridgeMeasure
  exact Measure.map_id

private theorem singleBridge_positiveSup_le {R : ℝ} :
    independentUnitBridges (0 : Fin 1 → ℝ) 0 {p | ∃ t : UnitTime, R < p 0 t} ≤
      brownianUnitBridgeMeasure {f | R < ‖f‖} := by
  let J : Set UnitPath := {f | R < ‖f‖}
  let eval (p : BridgeFamily 1) := p 0
  have hEval : Measurable eval := measurable_pi_apply _
  have hJ : MeasurableSet J := measurableSet_lt measurable_const continuous_norm.measurable
  let μ (i : Fin 1) := brownianUnitBridgeFromTo 0 0
  have hMap : (independentUnitBridges (0 : Fin 1 → ℝ) 0).map eval =
      brownianUnitBridgeMeasure := by
    change (Measure.pi μ).map (fun p => p 0) = _
    exact (measurePreserving_eval μ 0).map_eq.trans brownianUnitBridgeFromTo_zero
  change _ ≤ brownianUnitBridgeMeasure J
  rw [← hMap,Measure.map_apply hEval hJ]
  apply measure_mono
  rintro p ⟨t,ht⟩
  change R < ‖p 0‖
  exact ht.trans_le ((le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (p 0) t))

private theorem freeOrderedBridgeMeasure_bottom_upperTail {m : ℕ}
    {x y : Fin (m+1) → ℝ} (hx : StrictAnti x) (hy : StrictAnti y)
    (hX : x (Fin.last m)=0) (hY : y (Fin.last m)=0) (R : ℝ) :
    freeOrderedBridgeMeasure x y {p | ∃ t : UnitTime, R < p (Fin.last m) t} ≤
      brownianUnitBridgeMeasure {f | R < ‖f‖} := by
  cases m with
  | zero =>
    have h₀ : Fin.last 0=(0:Fin 1) := Fin.ext rfl
    have hx' : x=0 := by funext i; have hi : i=Fin.last 0 := Fin.ext (by have := i.isLt; omega); rw [hi,hX]; rfl
    have hy' : y=0 := by funext i; have hi : i=Fin.last 0 := Fin.ext (by have := i.isLt; omega); rw [hi,hY]; rfl
    rw [hx',hy',freeOrderedBridgeMeasure_fin_one,h₀]
    exact singleBridge_positiveSup_le
  | succ m =>
    let G : Set (Block 0) := {p | ∃ t : UnitTime, R < p 0 t}
    have hG : MeasurableSet G := by
      have h : G = ⋃ t : UnitTime, {p : Block 0 | R < p 0 t} := by ext p; simp [G]
      rw [h]
      exact (isOpen_iUnion fun t => isOpen_lt continuous_const
        ((continuous_eval_const t).comp (continuous_apply 0))).measurableSet
    have hI : ∀ ⦃p q : Block 0⦄, (∀ t : UnitTime, p 0 t ≤ q 0 t) → p ∈ G → q ∈ G := by
      rintro p q h ⟨t,ht⟩
      exact ⟨t,ht.trans_le (h t)⟩
    have h := freeOrderedBridgeMeasure_bottom_increasing_le_single hx hy hG hI
    rw [hX,hY] at h
    exact h.trans singleBridge_positiveSup_le

/-- The uniform probability in (13.2) follows from a quantitative
bound on the free bottom curve, centered at its own chord. -/
theorem exists_freeOrderedBridgeMeasure_bottom_chordTail :
    ∃ C > 0, ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ {x y : Fin (m+1) → ℝ},
      StrictAnti x → StrictAnti y →
      freeOrderedBridgeMeasure x y {p | ∃ t : UnitTime,
        6*Real.sqrt ((m+1:ℕ):ℝ) <
          |p (Fin.last m) t-unitChord (x (Fin.last m)) (y (Fin.last m)) t|} ≤
        ENNReal.ofReal (C*Real.exp (-(1/5)*((m+1:ℕ):ℝ))) := by
  obtain ⟨C₁,hC₁,hHermite⟩ := exists_hermitianBridgeEigenMeasure_sharpSpectrumTail_explicit
  obtain ⟨C₂,hC₂,hScalar⟩ := exists_brownianUnitBridgeMeasure_nearSharpTail
    (η := 1/2) (by norm_num) (by norm_num)
  have hSmall := (Real.tendsto_exp_atBot.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (by norm_num : -(1/5:ℝ)<0))).const_mul C₁
  rw [mul_zero] at hSmall
  have hSmall' : ∀ᶠ n : ℕ in atTop, C₁*Real.exp (-(1/5)*(n:ℝ)) < 1/4 := by
    exact hSmall.eventually_lt_const (by norm_num : (0:ℝ)<1/4)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hSmall'
  refine ⟨2*C₁+C₂,by positivity,M,?_⟩
  intro m hm x y hx hy
  let z₀ := x (Fin.last m)
  let z₁ := y (Fin.last m)
  let x' (i : Fin (m+1)) := x i-z₀
  let y' (i : Fin (m+1)) := y i-z₁
  let S := unitBlockChordShift (n := m+1) (unitChord (-z₀) (-z₁))
  let r := Real.sqrt ((m+1:ℕ):ℝ)
  let ε := C₁*Real.exp (-(1/5)*((m+1:ℕ):ℝ))
  have hr : 1 ≤ r := Real.one_le_sqrt.mpr (by exact_mod_cast (Nat.succ_pos m))
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hε : 0 < ε := mul_pos hC₁ (Real.exp_pos _)
  have hε' : ε < 1/4 := hM (m+1) (hm.trans (Nat.le_succ m))
  have hx' : StrictAnti x' := fun i j h => sub_lt_sub_right (hx h) z₀
  have hy' : StrictAnti y' := fun i j h => sub_lt_sub_right (hy h) z₁
  have hx₀ : x' (Fin.last m)=0 := sub_self _
  have hy₀ : y' (Fin.last m)=0 := sub_self _
  have hLow := freeBridge_lowerEnvelope_tail hx' hy' (M := 0) (r := 3*r) (R := 4*r)
    (fun i => by rw [neg_zero,← hx₀]; exact hx'.antitone (Fin.le_last i))
    (fun i => by rw [neg_zero,← hy₀]; exact hy'.antitone (Fin.le_last i))
    (by linarith only [hr₀]) hε hε' (hHermite (m+1))
  have hLow' : freeOrderedBridgeMeasure x' y' {p | ∃ t : UnitTime, p (Fin.last m) t < -6*r}
      ≤ ENNReal.ofReal (2*ε) := by
    refine (measure_mono ?_).trans hLow
    rintro p ⟨t,ht⟩
    exact ⟨t,ht.trans_le (by linarith only [hr])⟩
  have hUp := (freeOrderedBridgeMeasure_bottom_upperTail hx' hy' hx₀ hy₀ (6*r)).trans
    (hScalar (6*r) (by positivity))
  have hUp' : freeOrderedBridgeMeasure x' y' {p | ∃ t : UnitTime, 6*r < p (Fin.last m) t}
      ≤ ENNReal.ofReal (C₂*Real.exp (-(1/5)*((m+1:ℕ):ℝ))) := by
    refine hUp.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₂.le))
    have hN : 0 ≤ ((m+1:ℕ):ℝ) := Nat.cast_nonneg _
    have hSq : r^2 = ((m+1:ℕ):ℝ) := Real.sq_sqrt hN
    nlinarith only [hSq,hN]
  let E : Set (Block m) := {p | ∃ t : UnitTime, 6*r < |p (Fin.last m) t|}
  have hE : MeasurableSet E := by
    have h : E = ⋃ t : UnitTime, {p : Block m | 6*r < |p (Fin.last m) t|} := by ext p; simp [E]
    rw [h]
    exact (isOpen_iUnion fun t => isOpen_lt continuous_const
      ((continuous_eval_const t).comp (continuous_apply (Fin.last m))).abs).measurableSet
  have hSub : E ⊆ {p | ∃ t : UnitTime, p (Fin.last m) t < -6*r} ∪
      {p | ∃ t : UnitTime, 6*r < p (Fin.last m) t} := by
    rintro p ⟨t,ht⟩
    by_cases h : p (Fin.last m) t < -6*r
    · exact Or.inl ⟨t,h⟩
    · right
      exact ⟨t,lt_of_not_ge (fun h' => ht.not_ge (abs_le.mpr ⟨by linarith only [le_of_not_gt h],h'⟩))⟩
  have hMap : (freeOrderedBridgeMeasure x y).map S = freeOrderedBridgeMeasure x' y' :=
    freeOrderedBridgeMeasure_map_chordShift x y (-z₀) (-z₁)
  have hPre : S ⁻¹' E = {p | ∃ t : UnitTime, 6*r <
        |p (Fin.last m) t-unitChord z₀ z₁ t|} := by
    ext p
    simp only [mem_preimage,E,mem_setOf_eq,S,unitBlockChordShift,ContinuousMap.add_apply]
    apply exists_congr
    intro t
    rw [show unitChord (-z₀) (-z₁) t = -unitChord z₀ z₁ t by simp only [unitChord_apply]; ring]
    rw [← sub_eq_add_neg]
  change freeOrderedBridgeMeasure x y {p | ∃ t : UnitTime, 6*r <
    |p (Fin.last m) t-unitChord z₀ z₁ t|} ≤ _
  rw [← hPre,← Measure.map_apply (continuous_unitBlockChordShift _).measurable hE,hMap]
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ((add_le_add hLow' hUp').trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  dsimp only [ε]
  ring

end
end AggarwalHuang
