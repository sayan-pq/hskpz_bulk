import AggarwalHuang.BridgePointTail
import AggarwalHuang.DyadicHolder
import AggarwalHuang.BridgeDyadicApproximation

/-!
# Gaussian dyadic increments of the unit Brownian bridge
-/

namespace AggarwalHuang

open Filter Set MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian
open scoped ENNReal NNReal Topology

noncomputable section

/-- A Brownian bridge increment of length h is normal with variance h(1-h). -/
theorem brownianUnitBridgeMeasure_map_increment {s t : UnitTime} (hst : (s : ℝ) ≤ (t : ℝ)) :
    brownianUnitBridgeMeasure.map (fun p => p t-p s) =
      gaussianReal 0 (((t:ℝ)-(s:ℝ))*(1-((t:ℝ)-(s:ℝ)))).toNNReal := by
  have h := brownianUnitBridgeMeasure_linearCombination_gaussian
    (fun i : Fin 2 => if i = 0 then t else s) (fun i : Fin 2 => if i = 0 then 1 else -1)
  simp only [Fin.sum_univ_two] at h
  norm_num [min_eq_left hst,min_eq_right hst] at h
  have hF : (fun p : UnitPath => p t + -p s) = fun p => p t-p s := by
    funext p
    ring
  rw [hF] at h
  convert h using 3
  ring

/-- The Gaussian tail for a bridge increment, with the square root of
the time difference used as an upper bound on its standard deviation. -/
theorem brownianUnitBridgeMeasure_increment_tail {s t : UnitTime} (hst : (s : ℝ) ≤ (t : ℝ))
    {R : ℝ} (hR : 0 ≤ R) :
    brownianUnitBridgeMeasure {p | Real.sqrt ((t:ℝ)-(s:ℝ))*R < |p t-p s|} ≤
      ENNReal.ofReal (2*Real.exp (-R^2/2)) := by
  let h := (t:ℝ)-(s:ℝ)
  let σ := Real.sqrt (h*(1-h))
  have hh : 0 ≤ h := sub_nonneg.mpr hst
  have hh₁ : h ≤ 1 := by dsimp [h]; linarith [s.property.1,t.property.2]
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hv : 0 ≤ h*(1-h) := mul_nonneg hh (sub_nonneg.mpr hh₁)
  have hσ₂ : σ^2 = h*(1-h) := Real.sq_sqrt hv
  have hS : σ ≤ Real.sqrt h := Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg h])
  let E : Set ℝ := {x | Real.sqrt h*R < |x|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const measurable_id.abs
  have hMeas : Measurable (fun p : UnitPath => p t-p s) :=
    (continuous_eval_const t).measurable.sub (continuous_eval_const s).measurable
  have hScale : (gaussianReal 0 1).map (fun x : ℝ => σ*x) =
      gaussianReal 0 (h*(1-h)).toNNReal := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    apply congrArg (gaussianReal 0)
    apply NNReal.eq
    exact hσ₂.trans (Real.coe_toNNReal _ hv).symm
  change brownianUnitBridgeMeasure ((fun p : UnitPath => p t-p s) ⁻¹' E) ≤ _
  have hMul : Measurable (fun x : ℝ => σ*x) := measurable_const.mul measurable_id
  rw [← Measure.map_apply hMeas hE,brownianUnitBridgeMeasure_map_increment hst,
    ← hScale,Measure.map_apply hMul hE]
  have hp : (fun x : ℝ => σ*x) ⁻¹' E ⊆ {x : ℝ | R < |x|} := by
    intro x hx
    change Real.sqrt h*R < |σ*x| at hx
    rw [abs_mul,abs_of_nonneg hσ] at hx
    exact lt_of_mul_lt_mul_left ((mul_le_mul_of_nonneg_right hS hR).trans_lt hx) hσ
  have hTail := gaussianReal_standard_abs_tail R R hR
  rw [show R^2/2-R*R = -R^2/2 by ring] at hTail
  exact (measure_mono hp).trans hTail

private def dyadicIncrementRadius (k : ℕ) : ℝ := (2:ℝ)^((k:ℝ)/6)

private theorem dyadicIncrementRadius_sq_ge (k : ℕ) : 1+(k:ℝ)/5 ≤ dyadicIncrementRadius k^2 := by
  have he : dyadicIncrementRadius k^2 = (2^(1/3:ℝ))^k := by
    rw [dyadicIncrementRadius,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  rw [he]
  have hComp : (6/5:ℝ) ≤ 2^(1/3:ℝ) := by
    rw [← pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 6/5)
      (Real.rpow_nonneg (by norm_num) _) (by decide : 3 ≠ 0),
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hComp k)
  convert one_add_mul_sub_le_pow (show (-1:ℝ) ≤ 6/5 by norm_num) k using 1
  ring

private theorem dyadicIncrementRadius_scale (k : ℕ) :
    Real.sqrt (((2:ℝ)^k)⁻¹)*dyadicIncrementRadius k = (((2:ℝ)^k)⁻¹)^(1/3:ℝ) := by
  rw [Real.sqrt_eq_rpow,dyadicIncrementRadius,Real.inv_rpow (by positivity),
    Real.inv_rpow (by positivity),← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  rw [← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  congr 1
  ring

/-- The standard bridge has a one-third Hölder modulus with a Gaussian tail. -/
theorem brownianUnitBridgeMeasure_holder_oneThird_tail {Q : ℝ} (hQ : 5 ≤ Q) :
    brownianUnitBridgeMeasure {p | ∃ s t : UnitTime,
      18*Q*|(t:ℝ)-(s:ℝ)|^(1/3:ℝ) < |p t-p s|} ≤ ENNReal.ofReal (8*Real.exp (-Q^2/2)) := by
  let B (k : ℕ) (j : Fin (2^k)) : Set UnitPath := {p |
    Q*(((2:ℝ)^k)⁻¹)^(1/3:ℝ) <
      |p (dyadicBridgeNode k j.succ)-p (dyadicBridgeNode k j.castSucc)|}
  have hQ₀ : 0 ≤ Q := by linarith
  have hPoint (k : ℕ) (j : Fin (2^k)) : brownianUnitBridgeMeasure (B k j) ≤
      ENNReal.ofReal (2*Real.exp (-(Q*dyadicIncrementRadius k)^2/2)) := by
    let s := dyadicBridgeNode k j.castSucc
    let t := dyadicBridgeNode k j.succ
    have he : (t:ℝ)-(s:ℝ) = ((2:ℝ)^k)⁻¹ := by
      change ((j.succ.val:ℝ)/(2:ℝ)^k)-((j.castSucc.val:ℝ)/(2:ℝ)^k) = ((2:ℝ)^k)⁻¹
      simp only [Fin.val_succ,Fin.coe_castSucc,Nat.cast_succ]
      rw [← sub_div]
      ring
    have hst : (s:ℝ) ≤ t := sub_nonneg.mp (he ▸ (by positivity : 0 ≤ ((2:ℝ)^k)⁻¹))
    have hTail := brownianUnitBridgeMeasure_increment_tail hst (R := Q*dyadicIncrementRadius k)
      (mul_nonneg hQ₀ (Real.rpow_nonneg (by norm_num) _))
    change brownianUnitBridgeMeasure {p | Real.sqrt ((t:ℝ)-(s:ℝ))*(Q*dyadicIncrementRadius k) <
      |p t-p s|} ≤ _ at hTail
    rw [he,show Real.sqrt (((2:ℝ)^k)⁻¹)*(Q*dyadicIncrementRadius k) =
      Q*(Real.sqrt (((2:ℝ)^k)⁻¹)*dyadicIncrementRadius k) by ring,dyadicIncrementRadius_scale] at hTail
    exact hTail
  have hSub : {p : UnitPath | ∃ s t : UnitTime, 18*Q*|(t:ℝ)-(s:ℝ)|^(1/3:ℝ) < |p t-p s|} ⊆
      ⋃ k, ⋃ j, B k j := by
    rintro p ⟨s,t,hst⟩
    by_contra! h
    have hGood (k : ℕ) (j : Fin (2^k)) : p ∉ B k j :=
      fun hp => h (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨j,hp⟩⟩)
    let cl (u : ℝ) : UnitTime := ⟨min 1 (max 0 u),
      le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
    have hCl : Continuous cl :=
      (continuous_const.min (continuous_const.max continuous_id)).subtype_mk _
    have hClEval {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : (cl u:ℝ) = u := by
      dsimp only [cl]
      rw [max_eq_right hu.1,min_eq_right hu.2]
    let g (u : ℝ) := p (cl u)
    have hg : Continuous g := p.continuous.comp hCl
    have hGrid (k j : ℕ) (hj : j < 2^k) :
        |g ((j:ℝ)/(2:ℝ)^k)-g (((j:ℝ)+1)/(2:ℝ)^k)| ≤
          Q*(((2:ℝ)^k)⁻¹)^(1/3:ℝ) := by
      let a : Fin (2^k) := ⟨j,hj⟩
      have hPow : 0 < (2:ℝ)^k := by positivity
      have hNode (i : ℕ) (hi : i ≤ 2^k) : (i:ℝ)/(2:ℝ)^k ∈ Icc (0:ℝ) 1 :=
        ⟨by positivity,(div_le_one hPow).mpr (by exact_mod_cast hi)⟩
      have hS : cl ((j:ℝ)/(2:ℝ)^k) = dyadicBridgeNode k a.castSucc :=
        Subtype.ext (hClEval (hNode j hj.le))
      have hT : cl (((j:ℝ)+1)/(2:ℝ)^k) = dyadicBridgeNode k a.succ := by
        rw [← Nat.cast_one,← Nat.cast_add]
        exact Subtype.ext (hClEval (hNode (j+1) hj))
      dsimp only [g]
      rw [hS,hT,abs_sub_comm]
      exact le_of_not_gt (hGood k a)
    have h := holder_oneThird_of_dyadic hg hQ₀ hGrid s.property t.property
    have hS : cl s = s := Subtype.ext (hClEval s.property)
    have hT : cl t = t := Subtype.ext (hClEval t.property)
    dsimp only [g] at h
    rw [hS,hT] at h
    exact (not_lt_of_ge h) hst
  have hSQ : (25:ℝ) ≤ Q^2 := by
    simpa only [show (5:ℝ)^2 = 25 by norm_num] using
      pow_le_pow_left₀ (show (0:ℝ) ≤ 5 by norm_num) hQ 2
  have hLevel (k : ℕ) : brownianUnitBridgeMeasure (⋃ j, B k j) ≤
      ENNReal.ofReal (2*Real.exp (-Q^2/2)*(3/4:ℝ)^k) := by
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun j _ => hPoint k j).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    have hExp : -(Q*dyadicIncrementRadius k)^2/2 ≤ -Q^2/2-(k:ℝ) := by
      rw [mul_pow]
      have h := mul_le_mul_of_nonneg_left (dyadicIncrementRadius_sq_ge k) (sq_nonneg Q)
      have h' := mul_le_mul_of_nonneg_right hSQ (Nat.cast_nonneg (α := ℝ) k)
      nlinarith only [h,h']
    have hBase : 2*Real.exp (-1) ≤ (3/4:ℝ) := by
      rw [Real.exp_neg,← div_eq_mul_inv]
      apply (div_le_iff₀ (Real.exp_pos 1)).mpr
      have hh := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (1:ℝ)) 5
      simp_rw [Finset.sum_range_succ,Nat.factorial_succ] at hh
      norm_num at hh
      linarith only [hh]
    calc
      _ ≤ (2:ℝ)^k * (2*Real.exp (-Q^2/2-(k:ℝ))) := by gcongr
      _ = 2*Real.exp (-Q^2/2)*(2*Real.exp (-1))^k := by
        rw [show -Q^2/2-(k:ℝ) = -Q^2/2+(-1)*(k:ℝ) by ring,
          Real.exp_add,Real.exp_mul,Real.rpow_natCast,mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hBase _)
        (by positivity)
  refine (measure_mono hSub).trans ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hLevel).trans_eq ?_))
  have hS := summable_geometric_of_lt_one (show 0 ≤ (3/4:ℝ) by norm_num)
    (show (3/4:ℝ) < 1 by norm_num)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hS.mul_left _),
    tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  congr 1
  ring

end
end AggarwalHuang
