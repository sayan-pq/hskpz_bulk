import AggarwalHuang.DysonGlobalMorsePatch
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Uniform metric control of the actual global Morse contour patches
-/

namespace AggarwalHuang

open Complex Set Metric
open scoped NNReal

noncomputable section

theorem lipschitzWith_piecewise_identity_of_compact (S : Set ℂ) [DecidablePred (· ∈ S)] (hS : IsCompact S)
    (f : ℂ → ℂ) {K : ℝ≥0} (hLip : LipschitzOnWith K f S)
    (hBoundary : ∀ z ∈ frontier S,f z=z) :
    LipschitzWith (K+2) (S.piecewise f id) := by
  classical
  have hCross (w : ℂ) (hw : w ∈ S) (z : ℂ) (hz : z ∉ S) :
      ‖f w-z‖ ≤ ((K:ℝ)+2)*‖w-z‖ := by
    obtain ⟨b,hb,hInf⟩ := hS.exists_mem_frontier_infDist_compl_eq_dist hw
    have hbS : b ∈ S := hS.isClosed.closure_subset (frontier_subset_closure hb)
    have hDist : ‖w-b‖ ≤ ‖w-z‖ := by
      rw [←dist_eq_norm,←dist_eq_norm,←hInf]
      exact infDist_le_dist_of_mem hz
    have hLocal : ‖f w-b‖ ≤ (K:ℝ)*‖w-b‖ := by
      have h := hLip.dist_le_mul w hw b hbS
      rw [hBoundary b hb,dist_eq_norm,dist_eq_norm] at h
      exact h
    calc
      _ ≤ ‖f w-b‖+‖b-z‖ := by simpa only [dist_eq_norm] using dist_triangle (f w) b z
      _ ≤ (K:ℝ)*‖w-b‖+(‖b-w‖+‖w-z‖) := add_le_add hLocal
        (by simpa only [dist_eq_norm] using dist_triangle b w z)
      _ = ((K:ℝ)+1)*‖w-b‖+‖w-z‖ := by rw [norm_sub_rev b w]; ring
      _ ≤ ((K:ℝ)+1)*‖w-z‖+‖w-z‖ :=
        add_le_add_right (mul_le_mul_of_nonneg_left hDist (by positivity)) _
      _ = _ := by ring
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro w z
  simp only [NNReal.coe_add,NNReal.coe_ofNat]
  by_cases hw : w ∈ S
  · by_cases hz : z ∈ S
    · simp only [piecewise_eq_of_mem S f id hw,piecewise_eq_of_mem S f id hz]
      exact (hLip.norm_sub_le hw hz).trans (by nlinarith only [norm_nonneg (w-z)])
    · simp only [piecewise_eq_of_mem S f id hw,piecewise_eq_of_notMem S f id hz,id_eq]
      exact hCross w hw z hz
  · by_cases hz : z ∈ S
    · simp only [piecewise_eq_of_notMem S f id hw,piecewise_eq_of_mem S f id hz,id_eq]
      have h := hCross z hz w hw
      rwa [norm_sub_rev (f z) w,norm_sub_rev z w] at h
    · simp only [piecewise_eq_of_notMem S f id hw,piecewise_eq_of_notMem S f id hz,id_eq]
      have hK : (1:ℝ) ≤ (K:ℝ)+2 := (by norm_num : (1:ℝ) ≤ 2).trans (le_add_of_nonneg_left K.property)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (norm_nonneg (w-z))

theorem abs_sub_dysonMorsePatchCutoff_le {s w z : ℂ} {v : ℝ} (hv : 0 < v) :
    |dysonMorsePatchCutoff s v w-dysonMorsePatchCutoff s v z| ≤ (8000/v)*‖w-z‖ := by
  have hMin := abs_min_sub_min_le_max (1:ℝ) (max 0 (8000*‖w-s‖/v-1))
    1 (max 0 (8000*‖z-s‖/v-1))
  have hMax := abs_max_sub_max_le_max (0:ℝ) (8000*‖w-s‖/v-1)
    0 (8000*‖z-s‖/v-1)
  simp only [sub_self,abs_zero] at hMin hMax
  have hMin' := hMin.trans (max_le (abs_nonneg _) le_rfl)
  have hMax' := hMax.trans (max_le (abs_nonneg _) le_rfl)
  change |dysonMorsePatchCutoff s v w-dysonMorsePatchCutoff s v z| ≤ _
  apply (hMin'.trans hMax').trans
  have hEq : (8000*‖w-s‖/v-1)-(8000*‖z-s‖/v-1)=
      (8000/v)*(‖w-s‖-‖z-s‖) := by ring
  rw [hEq,abs_mul,abs_of_nonneg (div_nonneg (by norm_num) hv.le)]
  have hNorm := abs_norm_sub_norm_le (w-s) (z-s)
  rw [show (w-s)-(z-s)=w-z by ring] at hNorm
  exact mul_le_mul_of_nonneg_left hNorm (by positivity)

theorem quadraticDescentCompression_sub_norm_le {θ η : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1)
    (z w : ℂ) :
    ‖quadraticDescentCompression θ z-quadraticDescentCompression η w‖ ≤
      ‖z-w‖+|θ-η| * ‖w‖ := by
  have hEq : quadraticDescentCompression θ z-quadraticDescentCompression η w =
      quadraticDescentCompression θ (z-w)+(((θ-η)*w.re:ℝ):ℂ) := by
    apply Complex.ext <;> simp only [quadraticDescentCompression,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im] <;> ring
  rw [hEq]
  apply (norm_add_le _ _).trans
  apply add_le_add (quadraticDescentCompression_norm_le hθ (z-w))
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm w) (abs_nonneg _)

theorem quadraticAscentCompression_sub_norm_le {θ η : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1)
    (z w : ℂ) :
    ‖quadraticAscentCompression θ z-quadraticAscentCompression η w‖ ≤
      ‖z-w‖+|θ-η| * ‖w‖ := by
  have hEq : quadraticAscentCompression θ z-quadraticAscentCompression η w =
      quadraticAscentCompression θ (z-w)+((((θ-η)*w.im:ℝ):ℂ)*I) := by
    apply Complex.ext <;> simp only [quadraticAscentCompression,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,
      Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,add_zero]
    all_goals ring
  rw [hEq]
  apply (norm_add_le _ _).trans
  apply add_le_add (quadraticAscentCompression_norm_le hθ (z-w))
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm w) (abs_nonneg _)

theorem lipschitzWith_dysonGlobalMorsePatch {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖=1) (p : ℝ → ℂ → ℂ)
    (hNorm : ∀ θ ∈ Icc (0:ℝ) 1,∀ z : ℂ,‖p θ z‖ ≤ ‖z‖)
    (hOne : ∀ z : ℂ,p 1 z=z)
    (hSub : ∀ θ ∈ Icc (0:ℝ) 1,∀ (η : ℝ) (z w : ℂ),
      ‖p θ z-p η w‖ ≤ ‖z-w‖+|θ-η| * ‖w‖) :
    LipschitzWith 16 (dysonGlobalMorsePatch x t u v G c p) := by
  classical
  let s := (u:ℂ)+(v:ℂ)*I
  let C := dysonSaddleMorseCoordinate x t u v
  let S := Metric.closedBall s (v/4000)
  let ζ (w : ℂ) := c*p (dysonMorsePatchCutoff s v w) (C w/c)
  let f (w : ℂ) := G.symm (ζ w)
  have hcNZ : c ≠ 0 := norm_pos_iff.mp (by rw [hc]; norm_num)
  have hCore (w : ℂ) (hw : w ∈ S) :
      w ∈ G.source ∧ ‖C w‖ ≤ v/1600 ∧ G.symm (C w)=w :=
    dysonMorseCoordinate_core_bounds x ht hv hMass G hG hSrc (Metric.mem_closedBall.mp hw)
  have hArg (w : ℂ) (hw : w ∈ S) : ζ w ∈ G.target := by
    apply hTarget
    rw [Metric.mem_closedBall,dist_zero_right]
    change ‖c*p (dysonMorsePatchCutoff s v w) (C w/c)‖ ≤ v/1600
    rw [norm_mul,hc,one_mul]
    apply (hNorm _ (dysonMorsePatchCutoff_mem s v w) _).trans
    rw [norm_div,hc,div_one]
    exact (hCore w hw).2.1
  have hInverse (a b : ℂ) (ha : a ∈ G.target) (hb : b ∈ G.target) :
      ‖G.symm a-G.symm b‖ ≤ 2*‖a-b‖ := by
    have ha' : G.symm a ∈ Metric.ball s (v/400) := hSrc ▸ G.map_target ha
    have hb' : G.symm b ∈ Metric.ball s (v/400) := hSrc ▸ G.map_target hb
    have h := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hb' ha').2
    rw [←hG,G.right_inv ha,G.right_inv hb] at h
    exact h
  have hLocal : LipschitzOnWith 14 f S := by
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    intro w hw z hz
    have hw' : w ∈ Metric.ball s (v/400) := hSrc ▸ (hCore w hw).1
    have hz' : z ∈ Metric.ball s (v/400) := hSrc ▸ (hCore z hz).1
    have hCoordinate : ‖C w-C z‖ ≤ (9/8:ℝ)*‖w-z‖ :=
      (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hz' hw').1
    have hCompression := hSub _ (dysonMorsePatchCutoff_mem s v w)
      (dysonMorsePatchCutoff s v z) (C w/c) (C z/c)
    rw [←sub_div,norm_div,hc,div_one,norm_div,hc,div_one] at hCompression
    have hCut := abs_sub_dysonMorsePatchCutoff_le (s:=s) (w:=w) (z:=z) hv
    have hProduct := mul_le_mul hCut (hCore z hz).2.1 (norm_nonneg _) (by positivity)
    have hCancel : ((8000/v)*‖w-z‖)*(v/1600)=5*‖w-z‖ := by field_simp; ring
    rw [hCancel] at hProduct
    have hζ : ‖ζ w-ζ z‖ ≤ (49/8:ℝ)*‖w-z‖ := by
      change ‖c*p (dysonMorsePatchCutoff s v w) (C w/c)-
        c*p (dysonMorsePatchCutoff s v z) (C z/c)‖ ≤ _
      rw [←mul_sub,norm_mul,hc,one_mul]
      exact hCompression.trans (by linarith only [hCoordinate,hProduct])
    have hF := hInverse (ζ w) (ζ z) (hArg w hw) (hArg z hz)
    change ‖G.symm (ζ w)-G.symm (ζ z)‖ ≤ (14:ℝ)*‖w-z‖
    nlinarith only [hF,hζ,norm_nonneg (w-z)]
  have hBoundary (w : ℂ) (hw : w ∈ frontier S) : f w=w := by
    have hSphere := Metric.frontier_closedBall_subset_sphere hw
    have hDist : ‖w-s‖=v/4000 := by simpa only [Metric.mem_sphere,dist_eq_norm] using hSphere
    have hwS : w ∈ S := hDist.le
    change G.symm (c*p (dysonMorsePatchCutoff s v w) (C w/c))=w
    rw [dysonMorsePatchCutoff_eq_one hv hDist,hOne,mul_div_cancel₀ _ hcNZ]
    exact (hCore w hwS).2.2
  have hGlobal := lipschitzWith_piecewise_identity_of_compact S (isCompact_closedBall s (v/4000))
    f hLocal hBoundary
  change LipschitzWith 16 (S.piecewise f id)
  simpa only [show (14:ℝ≥0)+2=16 by norm_num] using hGlobal

theorem lipschitzWith_dysonGlobalMorse_descent {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) (c : ℂ) (hc : ‖c‖=1) :
    LipschitzWith 16 (dysonGlobalMorsePatch x t u v G c quadraticDescentCompression) :=
  lipschitzWith_dysonGlobalMorsePatch x ht hv hMass G hG hSrc hTarget c hc quadraticDescentCompression
    (fun _ hθ z => quadraticDescentCompression_norm_le hθ z) quadraticDescentCompression_one
    (fun _ hθ _ z w => quadraticDescentCompression_sub_norm_le hθ z w)

theorem lipschitzWith_dysonGlobalMorse_ascent {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) (c : ℂ) (hc : ‖c‖=1) :
    LipschitzWith 16 (dysonGlobalMorsePatch x t u v G c quadraticAscentCompression) :=
  lipschitzWith_dysonGlobalMorsePatch x ht hv hMass G hG hSrc hTarget c hc quadraticAscentCompression
    (fun _ hθ z => quadraticAscentCompression_norm_le hθ z) quadraticAscentCompression_one
    (fun _ hθ _ z w => quadraticAscentCompression_sub_norm_le hθ z w)

end
end AggarwalHuang
