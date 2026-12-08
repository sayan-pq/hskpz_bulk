import AggarwalHuang.AiryTimeIncrements
import AggarwalHuang.DyadicGrid

/-!
# Airy increment estimates on refining dyadic grids
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

def airyInitialMesh (i : ℕ) : ℕ := (i+1)^4

theorem airyInitialMesh_pos (i : ℕ) : 0 < airyInitialMesh i := by
  unfold airyInitialMesh
  positivity

theorem dyadicMeshSize_cast_airyInitialMesh (i k : ℕ) :
    (dyadicMeshSize (airyInitialMesh i) (k+1):ℝ) =
      2*((i:ℝ)+1)^4*(2:ℝ)^k := by
  simp only [dyadicMeshSize,airyInitialMesh,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_add,Nat.cast_one,pow_succ]
  ring

set_option maxHeartbeats 1000000 in
theorem airyDyadicIncrement_le
    {A : Measure Ensemble}
    [IsProbabilityMeasure (A.map scaledParabolicAiry)]
    (hG : HasBrownianGibbs 1 (A.map scaledParabolicAiry))
    {B C c : ℝ} (hC : 0 ≤ C)
    (hTail : ∀ (i : ℕ) (t u : ℝ), B*Real.log ((i : ℝ)+2) ≤ u →
        (A.map scaledParabolicAiry) {L | u*airyRankScale i ≤ |airyReferenceResidual i t L|} ≤
          ENNReal.ofReal (C*Real.exp (-c*u)))
    (i k j : ℕ) (a : ℝ) {u : ℝ} (hu : 1000 ≤ u) (hcu : 8 ≤ c*u)
    (hBu : 2*B*Real.log ((i : ℝ)+2) ≤ u) :
    (A.map scaledParabolicAiry) {L | u*airyRankScale i*(3/4:ℝ)^k <
        |airyReferenceResidual i (dyadicMeshPoint a (airyInitialMesh i) (k+1) j) L -
          airyReferenceResidual i (dyadicMeshPoint a (airyInitialMesh i) (k+1) (j+1)) L|} ≤
      ENNReal.ofReal (4*C*Real.exp (-(c*u/2)-2*(k:ℝ)) +
        8*Real.exp (-2*u-2*(k:ℝ))) := by
  let N := (i:ℝ)+1
  let r := airyRankScale i
  let D := (dyadicMeshSize (airyInitialMesh i) (k+1):ℝ)
  let h := 1/D
  let w := u*r*(3/4:ℝ)^k
  let H := (u/2)*(1+(k:ℝ)/2)
  let P := C*Real.exp (-c*H)
  have hU : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hN : 1 ≤ N := by dsimp only [N]; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hN2 : 1 ≤ N^2 := one_le_pow₀ hN
  have hN4 : 1 ≤ N^4 := one_le_pow₀ hN
  have hNk : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have hD : D = 2*N^4*(2:ℝ)^k := dyadicMeshSize_cast_airyInitialMesh i k
  have hD1 : 1 < D := by
    rw [hD]
    calc
      (1:ℝ) < 2*1*1 := by norm_num
      _ ≤ 2*N^4*(2:ℝ)^k := by gcongr
  have hD0 : 0 < D := zero_lt_one.trans hD1
  have hh : h ∈ Ioo (0:ℝ) 1 := ⟨one_div_pos.mpr hD0, (div_lt_iff₀ hD0).mpr (by simpa using hD1)⟩
  have hr : 0 < r := airyRankScale_pos i
  have hrN : 1 ≤ r*N := by
    have hp := inv_rank_le_airyRankScale i
    have hN' : 0 < N := zero_lt_one.trans_le hN
    have hh := mul_le_mul_of_nonneg_right hp hN0
    simpa only [N,inv_mul_cancel₀ hN'.ne'] using hh
  have hw : 0 < w := mul_pos (mul_pos hU hr) (pow_pos (by norm_num) _)
  have hK : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hRat : 1+(k:ℝ)/2 ≤ (3/2:ℝ)^k := by
    have h := one_add_mul_sub_le_pow (show (-1:ℝ) ≤ 3/2 by norm_num) k
    convert h using 1
    ring
  have hRat1 : 1 ≤ (3/2:ℝ)^k := one_le_pow₀ (by norm_num)
  have hPow : (3/4:ℝ)^k*(2:ℝ)^k = (3/2:ℝ)^k := by rw [← mul_pow]; norm_num
  have hwD : w*D = 2*u*r*N^4*(3/2:ℝ)^k := by
    rw [hD,← hPow]
    dsimp only [w]
    ring
  have hDrift : 4*h ≤ w := by
    change 4*(1/D) ≤ w
    rw [← mul_div_assoc, mul_one,div_le_iff₀ hD0,hwD]
    have hD' : 2*u*r*N^4*(3/2:ℝ)^k = 2*u*(r*N)*N^3*(3/2:ℝ)^k := by ring
    rw [hD']
    have hN3 : 1 ≤ N^3 := one_le_pow₀ hN
    calc
      (4:ℝ) ≤ 2*1000*1*1*1 := by norm_num
      _ ≤ 2*u*(r*N)*N^3*(3/2:ℝ)^k := by gcongr
  have hLevel : H*r*(4*h) ≤ w := by
    change H*r*(4*(1/D)) ≤ w
    rw [← mul_div_assoc,mul_one,← mul_div_assoc,div_le_iff₀ hD0,hwD]
    calc
      H*r*4 = (2*u*r)*(1+(k:ℝ)/2) := by dsimp only [H]; ring
      _ ≤ (2*u*r)*(N^4*(3/2:ℝ)^k) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hRat.trans (le_mul_of_one_le_left (by positivity) hN4)
      _ = 2*u*r*N^4*(3/2:ℝ)^k := by ring
  have hBH : B*Real.log ((i:ℝ)+2) ≤ H := by
    have hl : B*Real.log ((i:ℝ)+2) ≤ u/2 := by linarith only [hBu]
    exact hl.trans (le_mul_of_one_le_right (by positivity) (by linarith only [hK]))
  have hP : 0 ≤ P := mul_nonneg hC (Real.exp_nonneg _)
  have hE1 : c*u/2+2*(k:ℝ) ≤ c*H := by
    have h := mul_le_mul_of_nonneg_right hcu hK
    dsimp only [H]
    nlinarith only [h]
  have hV : (w/(4*Real.sqrt h))^2 = (u^2/8)*(r*N)^2*N^2*(9/8:ℝ)^k := by
    rw [div_pow,show (4*Real.sqrt h)^2 = 4^2*h by rw [mul_pow,Real.sq_sqrt hh.1.le]]
    have hSquare : ((3/4:ℝ)^k)^2*(2:ℝ)^k = (9/8:ℝ)^k := by
      rw [pow_two,← mul_pow,← mul_pow]
      norm_num
    have hL : w^2*D = 2*u^2*(r*N)^2*N^2*(9/8:ℝ)^k := by
      rw [hD,← hSquare]
      dsimp only [w]
      ring
    rw [show h=1/D from rfl]
    calc
      w^2/(4^2*(1/D)) = w^2*D/16 := by field_simp [hD0.ne']; ring
      _ = (u^2/8)*(r*N)^2*N^2*(9/8:ℝ)^k := by rw [hL]; ring
  have hCoef : 5+2*u+16 ≤ (9/1600:ℝ)*u^2 := by
    nlinarith only [mul_nonneg hU.le (sub_nonneg.mpr hu),hu]
  have hBer : 1+(k:ℝ)/8 ≤ (9/8:ℝ)^k := by
    have h := one_add_mul_sub_le_pow (show (-1:ℝ) ≤ 9/8 by norm_num) k
    convert h using 1
    ring
  have hN_le_sq : N ≤ N^2 := by
    nlinarith only [mul_nonneg hN0 (sub_nonneg.mpr hN)]
  have hrN2 : 1 ≤ (r*N)^2 := one_le_pow₀ hrN
  have hCoef0 : 0 ≤ 5+2*u+16 := by positivity
  have hG1 : 5*N+2*u ≤ (5+2*u+16)*N^2 := by
    have h1 : 5*N ≤ 5*N^2 := by gcongr
    have h2 : 2*u ≤ 2*u*N^2 := le_mul_of_one_le_right (by positivity) hN2
    have h3 : 0 ≤ 16*N^2 := by positivity
    nlinarith only [h1,h2,h3]
  have hG2 : 2*(k:ℝ) ≤ (5+2*u+16)*N^2*((k:ℝ)/8) := by
    have h1 : 16 ≤ (5+2*u+16)*N^2 := by
      calc
        (16:ℝ) ≤ 5+2*u+16 := by linarith only [hu]
        _ ≤ (5+2*u+16)*N^2 := le_mul_of_one_le_right hCoef0 hN2
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (k:ℝ)/8 by positivity)
    nlinarith only [h2]
  have hE2 : 5*N+2*u+2*(k:ℝ) ≤ (9/200)*(w/(4*Real.sqrt h))^2 := by
    calc
      _ ≤ (5+2*u+16)*N^2*(1+(k:ℝ)/8) := by nlinarith only [hG1,hG2]
      _ = (5+2*u+16)*1*N^2*(1+(k:ℝ)/8) := by ring
      _ ≤ ((9/1600:ℝ)*u^2)*(r*N)^2*N^2*(9/8:ℝ)^k := by gcongr
      _ = (9/200)*(w/(4*Real.sqrt h))^2 := by rw [hV]; ring
  let s := dyadicMeshPoint a (airyInitialMesh i) (k+1) j
  let t := dyadicMeshPoint a (airyInitialMesh i) (k+1) (j+1)
  have hGap : t-s = h := dyadicMeshPoint_gap _ _ _ _
  have hIncr := airyReferenceIncrement_le hG i (a := s) (b := t)
    (hGap ▸ hh) hP (fun t => hTail i t H hBH) hw
    (hGap ▸ hDrift) (hGap ▸ hLevel)
  rw [hGap] at hIncr
  refine hIncr.trans (ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_))
  · dsimp only [P]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (by linarith only [hE1])
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    push_cast
    change 5*N-(9/200)*(w/(4*Real.sqrt h))^2 ≤ -2*u-2*(k:ℝ)
    linarith only [hE2]

end

end AggarwalHuang
