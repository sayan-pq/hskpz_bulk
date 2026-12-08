import AggarwalHuang.DysonSquareRootEdgeScale
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Quantitative edge-scale asymptotics

The two finite-cutoff integrals give the estimate of Lemma 19.4.
Their error bounds retain the cutoff throughout the calculation.
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

def dysonSquareRootScale (t z : ℝ) : ℝ :=
  (t^3 * dysonSquareRootPrefactor * squareRootEdgeIntegral dysonSquareRootCutoff z 3) ^ (-(1/3:ℝ))

private theorem ptwo : Real.sqrt 2 = (2:ℝ)^(1/2:ℝ) := Real.sqrt_eq_rpow _

private theorem edgeAmplitude_eq :
    dysonSquareRootPrefactor*(Real.pi/2) = (2:ℝ)^(-(1/4:ℝ)) := by
  have hπ := Real.pi_pos
  unfold dysonSquareRootPrefactor
  rw [show (2:ℝ)^(3/4:ℝ)/Real.pi*(Real.pi/2)=(2:ℝ)^(3/4:ℝ)/2 by field_simp]
  conv_lhs =>
    arg 2
    rw [← Real.rpow_one (2:ℝ)]
  rw [← Real.rpow_sub (by norm_num : (0:ℝ) < 2)]
  norm_num

theorem squareRootEdge_radius_linear_bounds {t z : ℝ} (ht : 0 < t) (hz : 0 < z)
    (hEdge : dysonSquareRootPrefactor*squareRootEdgeIntegral dysonSquareRootCutoff z 2 = t⁻¹) :
    let a := dysonSquareRootPrefactor
    let C := dysonSquareRootCutoff
    let A := a*(Real.pi/2)
    let K := 2*a*A/Real.sqrt C
    0 ≤ A*t-Real.sqrt z ∧ A*t-Real.sqrt z ≤ K*t^2 := by
  intro a C A K
  let w := dysonEdgeRadius C z
  have hC := dysonSquareRootCutoff_pos
  have ha := dysonSquareRootPrefactor_pos
  have hA : 0 < A := mul_pos ha (div_pos Real.pi_pos (by norm_num))
  have hw : 0 < w := Real.sqrt_pos.mpr (div_pos hC hz)
  have hZ : Real.sqrt z = a*t*rationalEdgePrimitive2 w := by
    have h := squareRootEdgeIntegral_two hC.le hz
    change Real.sqrt z*squareRootEdgeIntegral C z 2 = rationalEdgePrimitive2 w at h
    have he : Real.sqrt z = (t*(a*squareRootEdgeIntegral C z 2))*Real.sqrt z := by
      rw [show a*squareRootEdgeIntegral C z 2 = t⁻¹ from hEdge,
        mul_inv_cancel₀ ht.ne', one_mul]
    rw [← h]
    linear_combination he
  have hB := rationalEdgePrimitive2_bounds hw
  have hUp : Real.sqrt z ≤ A*t := by
    rw [hZ]
    exact (mul_le_mul_of_nonneg_left hB.2.1 (mul_nonneg ha.le ht.le)).trans_eq
      (by dsimp only [A]; ring)
  have hW : 2/w = 2*Real.sqrt z/Real.sqrt C := by
    dsimp only [w,dysonEdgeRadius]
    rw [Real.sqrt_div hC.le]
    have hZp := Real.sqrt_pos.mpr hz
    have hCp := Real.sqrt_pos.mpr hC
    dsimp only [C] at *
    field_simp [hZp.ne',hCp.ne']
  have hEr : Real.pi/2-rationalEdgePrimitive2 w ≤ 2*A*t/Real.sqrt C := by
    refine hB.2.2.trans ?_
    rw [hW]
    exact div_le_div_of_nonneg_right (by linarith only [hUp]) (Real.sqrt_nonneg _)
  refine ⟨sub_nonneg.mpr hUp,?_⟩
  rw [hZ]
  have h := mul_le_mul_of_nonneg_left hEr (mul_nonneg ha.le ht.le)
  change a*t*(Real.pi/2-rationalEdgePrimitive2 w) ≤ a*t*(2*A*t/Real.sqrt C) at h
  dsimp only [A,K] at h ⊢
  simp only [div_eq_mul_inv] at h ⊢
  nlinarith only [h]

private theorem edgeScale_expression {t z : ℝ} (ht : 0 < t) (hz : 0 < z) :
    dysonSquareRootScale t z =
      (Real.sqrt z/t) *
        (dysonSquareRootPrefactor*rationalEdgePrimitive3 (dysonEdgeRadius dysonSquareRootCutoff z)) ^ (-(1/3:ℝ)) := by
  let w := dysonEdgeRadius dysonSquareRootCutoff z
  let a := dysonSquareRootPrefactor
  have hC := dysonSquareRootCutoff_pos
  have ha := dysonSquareRootPrefactor_pos
  have hS : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  have hR := (rationalEdgePrimitive3_bounds (Real.sqrt_pos.mpr (div_pos hC hz))).1
  let B := a*rationalEdgePrimitive3 w
  have hB : 0 < B := mul_pos ha hR
  have hI := squareRootEdgeIntegral_three hC.le hz
  have hDen : z*Real.sqrt z = (Real.sqrt z)^3 := by
    rw [pow_succ' _ 2, Real.sq_sqrt hz.le, mul_comm]
  have hI' : squareRootEdgeIntegral dysonSquareRootCutoff z 3 =
      rationalEdgePrimitive3 w/(Real.sqrt z)^3 := by
    apply (eq_div_iff (pow_ne_zero _ hS.ne')).mpr
    rw [← hDen, mul_comm]
    exact hI
  have hEq : t^3*a*squareRootEdgeIntegral dysonSquareRootCutoff z 3 =
      (t/Real.sqrt z)^3*B := by
    rw [hI',div_pow]
    dsimp only [B,a]
    ring
  rw [dysonSquareRootScale,hEq,Real.mul_rpow (by positivity) hB.le,
    ← Real.rpow_natCast_mul (by positivity)]
  norm_num
  rw [Real.rpow_neg_one,inv_div]

/-- The small-time statement of Lemma 19.4 with a uniform interval
away from zero for the scaled third reciprocal moment. -/
theorem exists_dysonSquareRootScale_linear_near_zero :
    ∃ C > 0, ∃ t₀ > 0, ∀ t ∈ Ioo (0:ℝ) t₀, ∀ z > 0,
      dysonSquareRootPrefactor*squareRootEdgeIntegral dysonSquareRootCutoff z 2 = t⁻¹ →
      |dysonSquareRootScale t z-Real.sqrt 2| ≤ C*t := by
  let a := dysonSquareRootPrefactor
  let C₀ := dysonSquareRootCutoff
  let A := a*(Real.pi/2)
  let B := a*(Real.pi/8)
  let K := 2*a*A/Real.sqrt C₀
  let D := a*A/Real.sqrt C₀
  let φ (r : ℝ) := r ^ (-(1/3:ℝ))
  have ha := dysonSquareRootPrefactor_pos
  have hC := dysonSquareRootCutoff_pos
  have hA : 0 < A := mul_pos ha (div_pos Real.pi_pos (by norm_num))
  have hB : 0 < B := mul_pos ha (div_pos Real.pi_pos (by norm_num))
  have hD : 0 < D := div_pos (mul_pos ha hA) (Real.sqrt_pos.mpr hC)
  have hK : 0 < K := div_pos (mul_pos (mul_pos (by norm_num) ha) hA) (Real.sqrt_pos.mpr hC)
  let t₀ := B/(2*D)
  let M := (1/3:ℝ)*(B/2)^(-(4/3:ℝ))
  have ht₀ : 0 < t₀ := div_pos hB (mul_pos (by norm_num) hD)
  have hM : 0 < M := mul_pos (by norm_num) (Real.rpow_pos_of_pos (half_pos hB) _)
  let E := K*(B/2)^(-(1/3:ℝ))+A*M*D
  have hE : 0 < E := add_pos (mul_pos hK (Real.rpow_pos_of_pos (half_pos hB) _))
    (mul_pos (mul_pos hA hM) hD)
  refine ⟨E,hE,t₀,ht₀,?_⟩
  intro t ht z hz hEdge
  let r := Real.sqrt z/t
  let w := dysonEdgeRadius C₀ z
  let b := a*rationalEdgePrimitive3 w
  have hw : 0 < w := Real.sqrt_pos.mpr (div_pos hC hz)
  have h₀ := squareRootEdge_radius_linear_bounds ht.1 hz hEdge
  have hUp : Real.sqrt z ≤ A*t := sub_nonneg.mp h₀.1
  have hr : 0 ≤ A-r ∧ A-r ≤ K*t := by
    have hh : (A-r)*t = A*t-Real.sqrt z := by dsimp only [r]; field_simp [ht.1.ne']
    constructor
    · apply sub_nonneg.mpr
      exact (div_le_iff₀ ht.1).mpr hUp
    · apply (mul_le_mul_iff_left₀ ht.1).mp
      change (A-r)*t ≤ (K*t)*t
      rw [hh, show K*t*t = K*t^2 by ring]
      exact h₀.2
  have hb : 0 ≤ B-b ∧ B-b ≤ D*t := by
    have hPrim := rationalEdgePrimitive3_bounds hw
    have h1 : 1/w = Real.sqrt z/Real.sqrt C₀ := by
      dsimp only [w,dysonEdgeRadius]
      rw [Real.sqrt_div hC.le]
      dsimp only [C₀]
      field_simp [(Real.sqrt_pos.mpr hz).ne',(Real.sqrt_pos.mpr hC).ne']
    refine ⟨sub_nonneg.mpr (mul_le_mul_of_nonneg_left hPrim.2.1 ha.le),?_⟩
    have hZ := (div_le_div_of_nonneg_right hUp (Real.sqrt_nonneg C₀))
    have hB' := hPrim.2.2
    rw [h1] at hB'
    have h := mul_le_mul_of_nonneg_left (hB'.trans hZ) ha.le
    change a*(Real.pi/8-rationalEdgePrimitive3 w) ≤ a*(A*t/Real.sqrt C₀) at h
    dsimp only [B,b,D]
    simp only [div_eq_mul_inv] at h ⊢
    nlinarith only [h]
  have hbt : B/2 ≤ b := by
    have h := (lt_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hD)).mp ht.2
    nlinarith only [h,hb.2]
  have hbB : b ≤ B := sub_nonneg.mp hb.1
  have hDer (x : ℝ) (hx : x ∈ Icc b B) :
      HasDerivAt φ ((-(1/3:ℝ))*x^(-(4/3:ℝ))) x := by
    have hx' : 0 < x := (half_pos hB).trans_le (hbt.trans hx.1)
    have h := Real.hasDerivAt_rpow_const (p := (-(1/3:ℝ))) (Or.inl hx'.ne')
    simpa only [φ,id_eq,one_mul,
      show -(1/3:ℝ)-1 = -(4/3:ℝ) by norm_num] using h
  have hDerBound (x : ℝ) (hx : x ∈ Icc b B) :
      ‖(-(1/3:ℝ))*x^(-(4/3:ℝ))‖ ≤ M := by
    rw [norm_mul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/3),
      Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (by linarith only [hB,hbt,hx.1]) _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (half_pos hB) (hbt.trans hx.1) (by norm_num)) (by norm_num)
  have hLip := (convex_Icc b B).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := φ) (f' := fun x => (-(1/3:ℝ))*x^(-(4/3:ℝ)))
    (fun x hx => (hDer x hx).hasDerivWithinAt) hDerBound
    (show b ∈ Icc b B from ⟨le_rfl,hbB⟩) (show B ∈ Icc b B from ⟨hbB,le_rfl⟩)
  have hφ : |φ b-φ B| ≤ M*(B-b) := by
    simpa only [Real.norm_eq_abs,abs_sub_comm (φ B) (φ b),abs_of_nonneg hb.1] using hLip
  have hφr : 0 ≤ φ b := Real.rpow_nonneg (by linarith only [hB,hbt]) _
  have hφBnd : φ b ≤ (B/2)^(-(1/3:ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (half_pos hB) hbt (by norm_num)
  have hEq := edgeScale_expression ht.1 hz
  change dysonSquareRootScale t z = r*φ b at hEq
  have hNorm : A*φ B = Real.sqrt 2 := by
    have hAA : A = (2:ℝ)^(-(1/4:ℝ)) := edgeAmplitude_eq
    have hBB : B = A/4 := by dsimp only [A,B]; ring
    rw [show φ B = B^(-(1/3:ℝ)) by rfl,hBB,hAA]
    have h4 : (4:ℝ) = (2:ℝ)^(2:ℝ) := by norm_num
    rw [h4, ← Real.rpow_sub (by norm_num : (0:ℝ) < 2),
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0:ℝ) < 2),ptwo]
    norm_num
  rw [hEq, ← hNorm, show r*φ b-A*φ B = (r-A)*φ b+A*(φ b-φ B) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hφr,abs_of_pos hA,abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp hr.1))]
  have h1 := mul_le_mul hr.2 hφBnd hφr (mul_nonneg hK.le ht.1.le)
  have h2 := mul_le_mul_of_nonneg_left (hφ.trans (mul_le_mul_of_nonneg_left hb.2 hM.le)) hA.le
  dsimp only [E]
  linarith only [h1,h2]

/-- Lemma 19.4 for the full range of times in the paper. -/
theorem exists_dysonSquareRootScale_linear :
    ∃ C > 1, ∀ t ∈ Ioo (0:ℝ) 1, ∀ z > 0,
      dysonSquareRootPrefactor*squareRootEdgeIntegral dysonSquareRootCutoff z 2 = t⁻¹ →
      |dysonSquareRootScale t z-Real.sqrt 2| ≤ C*t := by
  obtain ⟨L,hL,t₀,ht₀,hLocal⟩ := exists_dysonSquareRootScale_linear_near_zero
  let a := dysonSquareRootPrefactor
  let A := a*(Real.pi/2)
  let C₀ := dysonSquareRootCutoff
  let w₀ := Real.sqrt C₀/A
  let B₀ := a*rationalEdgePrimitive3 w₀
  have ha := dysonSquareRootPrefactor_pos
  have hA : 0 < A := mul_pos ha (div_pos Real.pi_pos (by norm_num))
  have hw₀ : 0 < w₀ := div_pos (Real.sqrt_pos.mpr dysonSquareRootCutoff_pos) hA
  have hB₀ : 0 < B₀ := mul_pos ha (rationalEdgePrimitive3_bounds hw₀).1
  let M := A*B₀^(-(1/3:ℝ)) + Real.sqrt 2
  have hM : 0 < M := add_pos_of_nonneg_of_pos (by positivity) (Real.sqrt_pos.mpr (by norm_num))
  let C := 1+L+M/t₀
  have hC : 1 < C := by
    have h := div_pos hM ht₀
    dsimp only [C]
    linarith only [hL,h]
  refine ⟨C,hC,?_⟩
  intro t ht z hz hEdge
  by_cases ht' : t < t₀
  · refine (hLocal t ⟨ht.1,ht'⟩ z hz hEdge).trans (mul_le_mul_of_nonneg_right ?_ ht.1.le)
    have h := div_nonneg hM.le ht₀.le
    dsimp only [C]
    linarith only [h]
  · have ht₀' : t₀ ≤ t := le_of_not_gt ht'
    let w := dysonEdgeRadius C₀ z
    have hRad := squareRootEdge_radius_linear_bounds ht.1 hz hEdge
    have hUp : Real.sqrt z ≤ A*t := sub_nonneg.mp hRad.1
    have hR : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
    have hW : w₀ ≤ w := by
      dsimp only [w₀,w,dysonEdgeRadius]
      rw [Real.sqrt_div dysonSquareRootCutoff_pos.le]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg C₀) hR
        (hUp.trans (mul_le_of_le_one_right hA.le ht.2.le))
    have hB : B₀ ≤ a*rationalEdgePrimitive3 w :=
      mul_le_mul_of_nonneg_left (rationalEdgePrimitive3_monotoneOn hw₀.le (hw₀.le.trans hW) hW) ha.le
    have hScale : 0 ≤ dysonSquareRootScale t z := by
      rw [edgeScale_expression ht.1 hz]
      exact mul_nonneg (div_nonneg hR.le ht.1.le)
        (Real.rpow_nonneg (hB₀.le.trans hB) _)
    have hScale' : dysonSquareRootScale t z ≤ A*B₀^(-(1/3:ℝ)) := by
      rw [edgeScale_expression ht.1 hz]
      exact mul_le_mul ((div_le_iff₀ ht.1).mpr hUp)
        (Real.rpow_le_rpow_of_nonpos hB₀ hB (by norm_num))
        (Real.rpow_nonneg (hB₀.le.trans hB) _) hA.le
    have hDiff : |dysonSquareRootScale t z-Real.sqrt 2| ≤ M := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg hScale,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact add_le_add_left hScale' _
    refine hDiff.trans ?_
    have hT : M/t₀ ≤ C := by dsimp only [C]; linarith only [hL]
    have hM' : M ≤ (M/t₀)*t := by
      refine (le_of_eq (div_mul_cancel₀ _ ht₀.ne').symm).trans ?_
      exact mul_le_mul_of_nonneg_left ht₀' (div_nonneg hM.le ht₀.le)
    exact hM'.trans (mul_le_mul_of_nonneg_right hT ht.1.le)

end

end AggarwalHuang
