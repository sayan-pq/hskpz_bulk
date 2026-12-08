import AggarwalHuang.UnitBridgeHeightCoupling
import SixVertexJams.BrownianTube

/-!
# Positive acceptance for a finite continuous lower wall
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal ProbabilityTheory Topology

noncomputable section

/-- An open tube around a path with the prescribed endpoints has positive bridge mass. -/
theorem brownianUnitBridgeFromTo_tube_pos {a b : ℝ} (p : UnitPath)
    (h₀ : p unitTimeZero = a) (h₁ : p unitTimeOne = b) {ε : ℝ} (hε : 0 < ε) :
    0 < brownianUnitBridgeFromTo a b (Metric.ball p ε) := by
  let q := p-unitChord a b
  have hq₀ : q unitTimeZero = 0 := by
    rw [show q unitTimeZero = p unitTimeZero-unitChord a b unitTimeZero from rfl,h₀]
    simp [unitChord_apply,unitTimeZero]
  have hq₁ : q unitTimeOne = 0 := by
    rw [show q unitTimeOne = p unitTimeOne-unitChord a b unitTimeOne from rfl,h₁]
    simp [unitChord_apply,unitTimeOne]
  have hAdd : Measurable (fun z : UnitPath => z+unitChord a b) :=
    (continuous_id.add continuous_const).measurable
  rw [brownianUnitBridgeFromTo,Measure.map_apply hAdd Metric.isOpen_ball.measurableSet]
  refine (brownianUnitBridgeMeasure_tube_pos q hq₀ hq₁ hε).trans_le (measure_mono ?_)
  intro z hz
  change dist (z+unitChord a b) p < ε
  rw [dist_eq_norm,show z+unitChord a b-p = z-q by dsimp [q]; abel]
  simpa only [Metric.mem_ball,dist_eq_norm] using hz

theorem independentUnitBridges_tube_pos {n : ℕ} (x y : Fin n → ℝ) (p : BridgeFamily n)
    (h₀ : ∀ i, p i unitTimeZero = x i) (h₁ : ∀ i, p i unitTimeOne = y i)
    {ε : ℝ} (hε : 0 < ε) :
    0 < independentUnitBridges x y (Metric.ball p ε) := by
  rw [independentUnitBridges,Measure.pi_ball _ _ hε]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
    (brownianUnitBridgeFromTo_tube_pos (p i) (h₀ i) (h₁ i) hε).ne')

theorem isOpen_positiveUnitPaths : IsOpen {p : UnitPath | ∀ t : UnitTime, 0 < p t} := by
  apply Metric.isOpen_iff.mpr
  intro p hp
  obtain ⟨t,hT,hmin⟩ := isCompact_univ.exists_isMinOn
    (⟨unitTimeZero,mem_univ _⟩) p.continuous.continuousOn
  refine ⟨p t,hp t,?_⟩
  intro q hq u
  have h := (ContinuousMap.dist_apply_le_dist (f := q) (g := p) u).trans_lt (Metric.mem_ball.mp hq)
  rw [Real.dist_eq] at h
  have hpmin : p t ≤ p u := hmin (mem_univ u)
  linarith only [(abs_lt.mp h).1,hpmin]

theorem unitBridgeAvoidanceEvent_lowerWall_eq {n : ℕ} (f : UnitPath) :
    unitBridgeAvoidanceEvent (n := n+1) (fun t => (f t : EReal)) (fun _ => ⊤) =
      freeBlockOrdered n ∩ (fun p : Block n => p (Fin.last n)-f) ⁻¹'
        {p : UnitPath | ∀ t : UnitTime, 0 < p t} := by
  ext p
  constructor
  · intro hp
    apply And.intro
    · exact mem_freeBlockOrdered.mpr fun i t => (hp t).1 _ _ (Fin.castSucc_lt_succ (i := i))
    · intro t
      exact sub_pos.mpr (EReal.coe_lt_coe_iff.mp ((hp t).2 (Fin.last n)).1)
  · rintro ⟨hO,hL⟩ t
    have h : StrictAnti (fun i => p i t) :=
      Fin.strictAnti_iff_succ_lt.mpr fun i => mem_freeBlockOrdered.mp hO i t
    refine ⟨fun _ _ hij => h hij,fun i => ⟨?_,EReal.coe_lt_top _⟩⟩
    exact EReal.coe_lt_coe_iff.mpr
      ((sub_pos.mp (hL t)).trans_le (h.antitone (Fin.le_last i)))

theorem isOpen_unitBridgeAvoidanceEvent_lowerWall {n : ℕ} (f : UnitPath) :
    IsOpen (unitBridgeAvoidanceEvent (n := n+1) (fun t => (f t : EReal)) (fun _ => ⊤)) := by
  rw [unitBridgeAvoidanceEvent_lowerWall_eq]
  exact (isOpen_freeBlockOrdered _).inter (isOpen_positiveUnitPaths.preimage
    ((continuous_apply (Fin.last n)).sub continuous_const))

/-- Strictly ordered endpoints strictly above a continuous lower wall imply positive acceptance. -/
theorem unitBridgeAvoidance_pos_of_strictEndpoints {n : ℕ} {x y : Fin (n+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) (f : UnitPath)
    (h₀ : f unitTimeZero < x (Fin.last n)) (h₁ : f unitTimeOne < y (Fin.last n)) :
    0 < independentUnitBridges x y (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)) := by
  let C (i : Fin (n+1)) := unitChord (x i) (y i)
  let k := Fin.last n
  let ε := min (x k-f unitTimeZero) (y k-f unitTimeOne)/2
  have hε : 0 < ε := half_pos (lt_min (sub_pos.mpr h₀) (sub_pos.mpr h₁))
  let b : UnitPath := ⟨fun t => max (C k t) (f t+ε),
    (C k).continuous.max (f.continuous.add continuous_const)⟩
  let p (i : Fin (n+1)) := C i+(b-C k)
  have hC₀ (i : Fin (n+1)) : C i unitTimeZero = x i := by simp [C,unitChord_apply,unitTimeZero]
  have hC₁ (i : Fin (n+1)) : C i unitTimeOne = y i := by simp [C,unitChord_apply,unitTimeOne]
  have hB₀ : b unitTimeZero = x k := by
    change max (C k unitTimeZero) (f unitTimeZero+ε) = x k
    rw [hC₀,max_eq_left]
    have h := min_le_left (x k-f unitTimeZero) (y k-f unitTimeOne)
    dsimp only [ε] at hε ⊢
    linarith
  have hB₁ : b unitTimeOne = y k := by
    change max (C k unitTimeOne) (f unitTimeOne+ε) = y k
    rw [hC₁,max_eq_left]
    have h := min_le_right (x k-f unitTimeZero) (y k-f unitTimeOne)
    dsimp only [ε] at hε ⊢
    linarith
  have hp₀ (i : Fin (n+1)) : p i unitTimeZero = x i := by
    simp only [p,ContinuousMap.add_apply,ContinuousMap.sub_apply,hC₀,hB₀,sub_self,add_zero]
  have hp₁ (i : Fin (n+1)) : p i unitTimeOne = y i := by
    simp only [p,ContinuousMap.add_apply,ContinuousMap.sub_apply,hC₁,hB₁,sub_self,add_zero]
  have hOrder : p ∈ freeBlockOrdered n := by
    apply mem_freeBlockOrdered.mpr
    intro i t
    have hX := hx (Fin.castSucc_lt_succ (i := i))
    have hY := hy (Fin.castSucc_lt_succ (i := i))
    have ht := t.property
    simp only [p,ContinuousMap.add_apply,add_lt_add_iff_right,C,unitChord_apply]
    by_cases h : (t:ℝ) = 0
    · simp [h,hX]
    · have hPos := lt_of_le_of_ne ht.1 (Ne.symm h)
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hX.le),
        mul_pos hPos (sub_pos.mpr hY)]
  have hAccepted : p ∈ unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤) := by
    rw [unitBridgeAvoidanceEvent_lowerWall_eq]
    refine ⟨hOrder,fun t => ?_⟩
    have ht := le_max_right (C k t) (f t+ε)
    change 0 < C k t+(max (C k t) (f t+ε)-C k t)-f t
    linarith
  obtain ⟨r,hr,hSub⟩ := Metric.isOpen_iff.mp (isOpen_unitBridgeAvoidanceEvent_lowerWall f) p hAccepted
  exact (independentUnitBridges_tube_pos x y p hp₀ hp₁ hr).trans_le (measure_mono hSub)

end
end AggarwalHuang
