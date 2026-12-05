module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoWhittakerTransition
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankSemigroup

/-! # The geometric insertion written in the two-line carrier coordinates -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Interval

namespace HalfSpaceKPZ.Polymer

/-- A one-line path started from a specified position and extended
constantly to negative times. -/
@[expose] def oyRankOneFiniteDriver (a : ℝ) (p : C(ℝ≥0,ℝ)) : Fin 1 → C(ℝ,ℝ) :=
  fun _ ↦ ⟨fun t ↦ a+p t.toNNReal,continuous_const.add (p.continuous.comp continuous_real_toNNReal)⟩

theorem measurable_oyRankOneFiniteDriver :
    Measurable (fun q : ℝ × C(ℝ≥0,ℝ) ↦ oyRankOneFiniteDriver q.1 q.2) :=
  Measurable.of_eval fun _ ↦ ContinuousMap.measurable_iff_eval.mpr fun t ↦
    measurable_fst.add ((ContinuousMap.measurable_eval t.toNNReal).comp measurable_snd)

private theorem rotate_twoDrivers_half (p q : C(ℝ≥0,ℝ)) (t : ℝ≥0) :
    (√2)⁻¹*normalizedBrownianCenter (p,q) t = (p t+q t)/2 ∧
      (normalizedBrownianDifference (p,q) t)/√2 = (q t-p t)/2 := by
  have hs : (√(2:ℝ)) ≠ 0 := sqrt_ne_zero'.mpr two_pos
  have hSq : (√(2:ℝ))^2 = 2 := sq_sqrt (by norm_num)
  simp only [normalizedBrownianCenter,normalizedBrownianDifference,smul_apply,smul_eq_mul,add_apply,sub_apply]
  constructor <;> field_simp [hs] <;> rw [hSq] <;> ring

/-- Two-line finite-start geometric insertion of a fresh Brownian
input has exactly the rank-two centre and carrier readout. -/
theorem oyGiventalFiniteInsertionEndpoint_rankTwo {T : ℝ≥0} (c x v : ℝ)
    (p q : C(ℝ≥0,ℝ)) (hp : p 0 = 0) (hq : q 0 = 0) :
    oyGiventalFiniteInsertionEndpoint 0 T (oyRankTwoRow c x) (oyRankOneFiniteDriver (c+v) q,p) =
      oyRankTwoWhittakerStep T c x (normalizedBrownianCenter (p,q),v,normalizedBrownianDifference (p,q)) := by
  let R := oyRankTwoRow c x
  let Y := oyRankOneFiniteDriver (c+v) q
  let W := p.comp ⟨Real.toNNReal,continuous_real_toNNReal⟩
  let D := normalizedBrownianDifference (p,q)
  let A := ∫ s in (0:ℝ)..T, exp (v-x+q s.toNNReal-p s.toNNReal)
  let L := log (1+A)
  let X := oyRankTwoCarrierStep T x v D
  have hW (t : ℝ) : W t = p t.toNNReal := rfl
  have hY (t : ℝ) : Y 0 t = c+v+q t.toNNReal := rfl
  have hY₀ : Y 0 0 = c+v := by simp [hY,hq]
  have hW₀ : W 0 = 0 := by simp [hW,hp]
  have hL : log (1+∫ s in (0:ℝ)..T, exp (Y 0 s-(R 0+W s-W 0))) = L := by
    unfold L A
    congr 2
    apply intervalIntegral.integral_congr
    intro s _
    change exp (Y 0 s-(R 0+W s-W 0)) = exp (v-x+q s.toNNReal-p s.toNNReal)
    rw [hY,hW₀,hW]
    change exp (c+v+q s.toNNReal-(c+x+p s.toNNReal-0)) = _
    congr 1
    ring
  have hI : (∫ s in (0:ℝ)..T, exp (2*(v+D s.toNNReal/√2))) = exp (x+v)*A := by
    unfold A
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    change exp (2*(v+normalizedBrownianDifference (p,q) s.toNNReal/√2)) =
      exp (x+v)*exp (v-x+q s.toNNReal-p s.toNNReal)
    rw [(rotate_twoDrivers_half p q s.toNNReal).2,←exp_add]
    congr 1
    ring
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg T.coe_nonneg fun _ _ ↦ exp_nonneg _
  have hNew : X = (x+(p T-q T)/2+L,v+(q T-p T)/2) := by
    change (log (exp (x+v)+(∫ s in (0:ℝ)..T, exp (2*(v+D s.toNNReal/√2))))-
      (v+D (T:ℝ).toNNReal/√2),v+D (T:ℝ).toNNReal/√2) = _
    rw [hI,Real.toNNReal_coe,(rotate_twoDrivers_half p q T).2,←mul_one_add,log_mul
      (exp_pos _).ne' (by linarith),log_exp]
    exact Prod.ext (by unfold L; ring) rfl
  have hV := oyGiventalFiniteInsertion_rankTwo (t := (T:ℝ)) T.coe_nonneg R Y W
  dsimp only at hV
  rw [hL,hY₀,hW₀,sub_zero] at hV
  have hYT : Y 0 T = c+v+q T := by rw [hY,Real.toNNReal_coe]
  have hWT : W T = p T := by rw [hW,Real.toNNReal_coe]
  rw [hYT,hWT] at hV
  change (fun i ↦ oyGiventalFiniteInsertion 1 R Y W i T,fun i ↦ Y i T) =
    (oyRankTwoRow (c+(√2)⁻¹*normalizedBrownianCenter (p,q) T) X.1,
      fun _ ↦ c+(√2)⁻¹*normalizedBrownianCenter (p,q) T+X.2)
  rw [hNew,(rotate_twoDrivers_half p q T).1]
  apply Prod.ext
  · funext i
    fin_cases i
    · change oyGiventalFiniteInsertion 1 R Y W 0 T =
        c+(p T+q T)/2+(x+(p T-q T)/2+L)
      rw [hV.1]
      change c+x+p T+L = _
      ring
    · change oyGiventalFiniteInsertion 1 R Y W 1 T =
        c+(p T+q T)/2-(x+(p T-q T)/2+L)
      rw [hV.2]
      change c-x+(c+v+q T)-(c+v)-L = _
      ring
  · funext i
    have hi : i = 0 := Fin.eq_zero _
    subst i
    change Y 0 T = c+(p T+q T)/2+(v+(q T-p T)/2)
    rw [hYT]
    ring

end HalfSpaceKPZ.Polymer
