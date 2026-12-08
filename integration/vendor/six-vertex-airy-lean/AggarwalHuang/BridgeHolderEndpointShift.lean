import AggarwalHuang.BridgeHolderTail
import AggarwalHuang.BridgeUnitTransforms

/-!
# The bridge Hölder estimate with arbitrary endpoints
-/

namespace AggarwalHuang

open MeasureTheory Set
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

def rankInteriorHolderFailure {m : ℕ} (i : Fin (m+1)) (κ H : ℝ) : Set (Block m) :=
  {p | ∃ s t : UnitTime, κ ≤ (s:ℝ) ∧ (s:ℝ) < t ∧ (t:ℝ) ≤ 1-κ ∧
    H*((t:ℝ)-(s:ℝ))^(1/3:ℝ) < |p i t-p i s|}

theorem isOpen_rankInteriorHolderFailure {m : ℕ} (i : Fin (m+1)) (κ H : ℝ) :
    IsOpen (rankInteriorHolderFailure i κ H) := by
  have h : rankInteriorHolderFailure i κ H =
      ⋃ s : UnitTime, ⋃ t : UnitTime, ⋃ (_ : κ ≤ (s:ℝ) ∧ (s:ℝ) < t ∧ (t:ℝ) ≤ 1-κ),
        {p : Block m | H*((t:ℝ)-(s:ℝ))^(1/3:ℝ) < |p i t-p i s|} := by
    ext p
    simp only [rankInteriorHolderFailure,mem_setOf_eq,mem_iUnion]
    constructor
    · rintro ⟨s,t,hs,hst,ht,h⟩
      exact ⟨s,t,⟨hs,hst,ht⟩,h⟩
    · rintro ⟨s,t,⟨hs,hst,ht⟩,h⟩
      exact ⟨s,t,hs,hst,ht,h⟩
  rw [h]
  refine isOpen_iUnion fun s => isOpen_iUnion fun t => isOpen_iUnion fun _ => ?_
  exact isOpen_lt continuous_const
    (((continuous_eval_const t).comp (continuous_apply i)).sub
      ((continuous_eval_const s).comp (continuous_apply i))).abs

private theorem unitChord_diff_le {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M)
    {s t : UnitTime} (hst : (s:ℝ) ≤ t) :
    |unitChord a b t-unitChord a b s| ≤ 2*M*((t:ℝ)-(s:ℝ))^(1/3:ℝ) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans ha
  let h := (t:ℝ)-(s:ℝ)
  have h₀ : 0 ≤ h := sub_nonneg.mpr hst
  have h₁ : h ≤ 1 := by dsimp only [h]; linarith [s.property.1,t.property.2]
  have hp : h ≤ h^(1/3:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' h₀ h₁
      (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (1/3:ℝ) ≤ 1)
  have he : unitChord a b t-unitChord a b s = (b-a)*h := by
    simp only [unitChord_apply,h]
    ring
  rw [he,abs_mul,abs_of_nonneg h₀]
  exact (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith)) h₀).trans
    (mul_le_mul_of_nonneg_left hp (by positivity))

theorem exists_avoidingUnitBridge_bottom_holder_shifted :
    ∃ Q₀ ≥ (1:ℝ), ∃ C > (0:ℝ), ∀ (m : ℕ) (x y : Fin (m+1) → ℝ)
    (f : UnitPath) (κ M F : ℝ), 0 < κ → κ < 1/2 → 0 ≤ M → 0 ≤ F →
    |x (Fin.last m)| ≤ M → |y (Fin.last m)| ≤ M → (∀ u, f u ≤ F) →
    0 < independentUnitBridges x y
      (unitBridgeAvoidanceEvent (fun u => (f u:EReal)) (fun _ => ⊤)) →
    ∀ Q ≥ Q₀,
      normalizedRestriction (independentUnitBridges x y)
        (unitBridgeAvoidanceEvent (fun u => (f u:EReal)) (fun _ => ⊤))
        (rankInteriorHolderFailure (Fin.last m) κ (18*(Q+(F+M+2*Q)/κ)+2*M)) ≤
        ENNReal.ofReal (C*Real.exp (5*((m+1:ℕ):ℝ)-Q^2/16)) := by
  obtain ⟨Q₀,hQ₀,C,hC,hHolder⟩ := exists_avoidingUnitBridge_bottom_holder
  refine ⟨Q₀,hQ₀,C,hC,?_⟩
  intro m x y f κ M F hκ hκ' hM hF hx hy hf hP Q hQ
  let a := x (Fin.last m)
  let b := y (Fin.last m)
  let d := unitChord (-a) (-b)
  let S := unitBlockChordShift (n := m+1) d
  let x' (i : Fin (m+1)) := x i+(-a)
  let y' (i : Fin (m+1)) := y i+(-b)
  let E (g : UnitPath) := unitBridgeAvoidanceEvent (n := m+1) (fun u => (g u:EReal)) (fun _ => ⊤)
  let U := rankInteriorHolderFailure (Fin.last m) κ (18*(Q+(F+M+2*Q)/κ)+2*M)
  let V := rankInteriorHolderFailure (Fin.last m) κ (18*(Q+(F+M+2*Q)/κ))
  have hS : Measurable S := (continuous_unitBlockChordShift d).measurable
  have hE : MeasurableSet (E (f+d)) := measurableSet_unitBridgeAvoidanceEvent
    (continuous_coe_real_ereal.comp (f+d).continuous) continuous_const
  have hPre : S ⁻¹' E (f+d) = E f := by
    ext p
    simp only [S,E,mem_preimage,unitBridgeAvoidanceEvent,unitBlockChordShift,mem_setOf_eq,
      ContinuousMap.add_apply,EReal.coe_lt_coe_iff,EReal.coe_lt_top,and_true,add_lt_add_iff_right]
  have hMap : (independentUnitBridges x y).map S = independentUnitBridges x' y' :=
    independentUnitBridges_map_chordShift x y (-a) (-b)
  have hP' : 0 < independentUnitBridges x' y' (E (f+d)) := by
    rw [← hMap,Measure.map_apply hS hE,hPre]
    exact hP
  have hd (u : UnitTime) : d u ≤ M := by
    have hA := (abs_le.mp hx).1
    have hB := (abs_le.mp hy).1
    change -M ≤ a at hA
    change -M ≤ b at hB
    change unitChord (-a) (-b) u ≤ M
    rw [unitChord_apply,show -a+(-b-(-a))*(u:ℝ) =
      (1-(u:ℝ))*(-a)+(u:ℝ)*(-b) by ring]
    calc
      _ ≤ (1-(u:ℝ))*M+(u:ℝ)*M := add_le_add
        (mul_le_mul_of_nonneg_left (show -a ≤ M by linarith) (sub_nonneg.mpr u.property.2))
        (mul_le_mul_of_nonneg_left (show -b ≤ M by linarith) u.property.1)
      _ = _ := by ring
  have hF' (u : UnitTime) : (f+d) u ≤ F+M := add_le_add (hf u) (hd u)
  have hX : x' (Fin.last m) = 0 := add_neg_cancel a
  have hY : y' (Fin.last m) = 0 := add_neg_cancel b
  have hBound := hHolder m x' y' (f+d) hX hY κ (F+M) hκ hκ' (add_nonneg hF hM)
    hF' hP' Q hQ
  change normalizedRestriction (independentUnitBridges x' y') (E (f+d)) V ≤ _ at hBound
  have hCond : (normalizedRestriction (independentUnitBridges x y) (E f)).map S =
      normalizedRestriction (independentUnitBridges x' y') (E (f+d)) :=
    avoidingUnitBridge_map_chordShift x y f (-a) (-b)
  rw [← hCond,Measure.map_apply hS (isOpen_rankInteriorHolderFailure _ _ _).measurableSet] at hBound
  refine (measure_mono (show U ⊆ S ⁻¹' V from ?_)).trans hBound
  intro p hp
  obtain ⟨s,t,h₀,h₁,h₂,hp⟩ := hp
  refine ⟨s,t,h₀,h₁,h₂,?_⟩
  have hDrift := unitChord_diff_le (a := -a) (b := -b)
    (by simpa only [abs_neg] using hx) (by simpa only [abs_neg] using hy) h₁.le
  have hTri : |p (Fin.last m) t-p (Fin.last m) s| ≤
      |S p (Fin.last m) t-S p (Fin.last m) s|+|d t-d s| := by
    rw [show p (Fin.last m) t-p (Fin.last m) s =
        (S p (Fin.last m) t-S p (Fin.last m) s)-(d t-d s) by
      simp only [S,unitBlockChordShift,ContinuousMap.add_apply]; ring]
    exact abs_sub _ _
  rw [add_mul] at hp
  linarith only [hp,hTri,hDrift]

end

end AggarwalHuang
