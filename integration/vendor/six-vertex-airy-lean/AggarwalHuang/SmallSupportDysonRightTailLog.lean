import AggarwalHuang.SmallSupportDysonRightTail
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The logarithmic right-edge tail at the paper's displacement scale
-/

namespace AggarwalHuang

open Set Filter
open SixVertexJams.Dyson
open scoped Topology

noncomputable section

private theorem onScaleTime_cube_eq_criticalCount (m : ℕ) :
    onScaleTime (m+1)^3=criticalCount m := by
  have hN : 0 ≤ ((m+1:ℕ):ℝ) := Nat.cast_nonneg _
  unfold onScaleTime
  rw [← Real.rpow_mul_natCast hN,show (1/3:ℝ)*(3:ℕ)=1 by norm_num,Real.rpow_one]
  simp [criticalCount]

/-- Uniformly over all small initial data, a normalized displacement
of `log⁴(n) / n^(2/3)` past the right edge makes the expected count
at most `exp(-log²(n))`. -/
theorem eventually_smallSupport_dysonCountMean_right_edge_tail :
    ∀ᶠ m : ℕ in atTop, ∀ x : strictChamber (m+1), (∀ i, |x.val i| ≤ (1/100:ℝ)) →
    ∀ b : ℝ, b ∈ Icc (99/100:ℝ) (101/100:ℝ) →
      finiteDysonReciprocalMoment x.val b 2=criticalCount m →
    ∀ d : ℝ, (Real.log (criticalCount m))^4/onScaleTime (m+1)^2 ≤ d →
      let t := (criticalCount m)⁻¹
      deformedDysonCountMean t x.val (dysonGraphEdge t x.val b 0+d) ≤
        Real.exp (-(Real.log (criticalCount m))^2) := by
  have hNInfinity : Tendsto criticalCount atTop atTop := by
    unfold criticalCount
    simpa [Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hLInfinity := Real.tendsto_log_atTop.comp hNInfinity
  filter_upwards [hNInfinity.eventually_ge_atTop (64:ℝ),hLInfinity.eventually_ge_atTop (4:ℝ)] with m hm hLog
  intro x hx b hb hMass d hd
  let N := criticalCount m
  let L := Real.log N
  let S := onScaleTime (m+1)
  let h := 1/(4*S)
  let t := N⁻¹
  let E := dysonGraphEdge t x.val b 0
  have hN : 0 < N := criticalCount_pos m
  have hS : 0 < S := onScaleTime_pos (by omega)
  have hCube : S^3=N := onScaleTime_cube_eq_criticalCount m
  have hS₄ : (4:ℝ) ≤ S := by
    by_contra! he
    have h := pow_lt_pow_left₀ he hS.le (show (3:ℕ) ≠ 0 by decide)
    rw [hCube] at h
    norm_num at h
    exact (not_lt_of_ge hm) h
  have hSN : S ≤ N := by
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1)
      (show (1:ℝ) ≤ S by linarith only [hS₄]) 2) hS.le
    rw [one_pow,one_mul,← pow_succ,hCube] at hh
    exact hh
  have hL₀ : 0 < L := (by norm_num : (0:ℝ)<4).trans_le hLog
  change 4 ≤ L at hLog
  have hL₄ : (1:ℝ) ≤ L^4 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1)
      (show (1:ℝ) ≤ L by linarith only [hLog]) 4
  have hδ : 0 < d := (div_pos (pow_pos hL₀ _) (sq_pos_of_pos hS)).trans_le hd
  have hh : 0 < h := by unfold h; positivity
  have hh₁ : h ≤ 1/10 := by
    unfold h
    apply (div_le_iff₀ (by positivity : 0 < 4*S)).2
    linarith only [hS₄]
  have hh₂ : h^2 ≤ d/4 := by
    have h0 : h^2 = 1/(16*S^2) := by unfold h; field_simp [hS.ne']; ring
    rw [h0]
    have hLδ := mul_le_mul_of_nonneg_right hd (show (0:ℝ)≤1/4 by norm_num)
    have hR : 1/(16*S^2) ≤ (L^4/S^2)*(1/4) := by
      rw [show (1/(16*S^2):ℝ)=(1/16)/S^2 by ring,
        show (L^4/S^2)*(1/4)=(L^4/4)/S^2 by ring]
      exact (div_le_div_iff_of_pos_right (show 0 < S^2 by positivity)).mpr (by linarith only [hL₄])
    exact hR.trans (hLδ.trans_eq (by ring))
  have hNh : N*h = S^2/4 := by
    unfold h
    rw [← hCube]
    field_simp [hS.ne']
  have hNh₁ : 1 ≤ N*h/4 := by
    rw [hNh]
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) hS₄ 2
    linarith only [hh]
  have hNh₀ : 0 < N*h := mul_pos hN hh
  have hExpo : L^4/4 ≤ N*d*h := by
    have hLbound := mul_le_mul_of_nonneg_left hd hNh₀.le
    change (N*h)*(L^4/S^2) ≤ (N*h)*d at hLbound
    have hEq : (N*h)*(L^4/S^2)=L^4/4 := by rw [hNh]; field_simp [hS.ne']
    rw [hEq] at hLbound
    exact hLbound.trans_eq (by ring)
  have hNorm := smallSupport_dysonCountMean_right_edge_tail hx hb hMass hδ hh hh₁ hh₂
  let B := ((Real.sqrt (2*Real.pi*t))⁻¹)^2
  let C := (b-h)/(2*h)
  let D := Real.sqrt (Real.pi/(N*h/4))
  have hB : B ≤ N := by
    unfold B
    rw [inv_pow,Real.sq_sqrt (by unfold t; positivity),show 2*Real.pi*t=(2*Real.pi)/N by
      unfold t; rw [div_eq_mul_inv],inv_div]
    exact (div_le_iff₀ Real.two_pi_pos).2
      (by have h := mul_le_mul_of_nonneg_left (by linarith [Real.pi_gt_three] : (1:ℝ)≤2*Real.pi) hN.le
          simpa only [mul_one] using h)
  have hBR : 0 ≤ B := sq_nonneg _
  have hCr : 0 ≤ C := by unfold C; exact div_nonneg (by linarith [hb.1]) (by positivity)
  have hC : C ≤ 4*S := by
    unfold C
    rw [div_le_iff₀ (by positivity : (0:ℝ)<2*h)]
    have hF : 4*S*(2*h)=2 := by unfold h; field_simp [hS.ne']
    rw [hF]
    linarith [hb.2]
  have hD : D ≤ 2 := by
    unfold D
    have hR : Real.pi/(N*h/4) ≤ 4 :=
      (div_le_iff₀ (by positivity : (0:ℝ)<N*h/4)).mpr (by linarith only [Real.pi_lt_d2,hNh₁])
    exact (Real.sqrt_le_sqrt hR).trans_eq (by
      have h := Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)
      norm_num at h
      exact h)
  have hDR : 0 ≤ D := Real.sqrt_nonneg _
  have hPref : B*C*D/(N*h) ≤ N^3 := by
    have hBC := mul_le_mul hB hC hCr hN.le
    have hBCD := mul_le_mul hBC hD hDR (show 0 ≤ N*(4*S) by positivity)
    have hN₂ := mul_le_mul_of_nonneg_left hSN (by positivity : (0:ℝ)≤8*N)
    have hN₃ := mul_le_mul_of_nonneg_right (show (8:ℝ) ≤ N by linarith only [hm]) (sq_nonneg N)
    have hBase : B*C*D ≤ N^3 := by nlinarith only [hBCD,hN₂,hN₃]
    exact (div_le_iff₀ hNh₀).mpr (hBase.trans
      (by have h := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ N*h by linarith only [hNh₁]) (pow_nonneg hN.le 3)
          simpa only [mul_one] using h))
  change deformedDysonCountMean t x.val (E+d) ≤ _
  refine hNorm.trans ?_
  change B*C*D/(N*h)*Real.exp (-N*d*h) ≤ _
  refine (mul_le_mul_of_nonneg_right hPref (Real.exp_nonneg _)).trans ?_
  have hExp₃ : N^3 = Real.exp (3*L) := by
    have h := Real.exp_nat_mul 3 L
    norm_num only [Nat.cast_ofNat] at h
    rw [show Real.exp L=N from Real.exp_log hN] at h
    exact h.symm
  rw [hExp₃]
  have hExpo' : -N*d*h ≤ -(L^4/4) := by linarith only [hExpo]
  have hL₂ : (16:ℝ) ≤ L^2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) hLog 2
    norm_num at h
    exact h
  have hLL : L ≤ L^2 := by nlinarith only [mul_nonneg hL₀.le (show (0:ℝ)≤L-1 by linarith only [hLog])]
  have hQuartic : 4*L^2 ≤ L^4/4 := by
    have h := mul_le_mul_of_nonneg_right hL₂ (sq_nonneg L)
    nlinarith only [h]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change 3*L + -N*d*h ≤ -(L^2)
  linarith only [hExpo',hLL,hQuartic]

end
end AggarwalHuang
