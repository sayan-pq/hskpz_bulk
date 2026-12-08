import AggarwalHuang.DysonMorsePatchAvoidance
import Mathlib.Topology.Piecewise

/-!
# A compactly supported global straightening map for the actual contours
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

def dysonMorsePatchCutoff (s : ℂ) (v : ℝ) (w : ℂ) : ℝ :=
  min 1 (max 0 (8000*‖w-s‖/v-1))

theorem dysonMorsePatchCutoff_mem (s : ℂ) (v : ℝ) (w : ℂ) :
    dysonMorsePatchCutoff s v w ∈ Icc (0:ℝ) 1 := by
  exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

theorem continuous_dysonMorsePatchCutoff (s : ℂ) (v : ℝ) :
    Continuous (dysonMorsePatchCutoff s v) := by unfold dysonMorsePatchCutoff; fun_prop

theorem dysonMorsePatchCutoff_eq_one {s w : ℂ} {v : ℝ} (hv : 0 < v)
    (hw : ‖w-s‖ = v/4000) : dysonMorsePatchCutoff s v w = 1 := by
  have he : 8000*‖w-s‖/v-1 = 1 := by rw [hw]; field_simp; ring
  simp only [dysonMorsePatchCutoff,he,max_eq_right (by norm_num : (0:ℝ) ≤ 1),min_self]

theorem dysonMorsePatchCutoff_eq_zero {s w : ℂ} {v : ℝ} (hv : 0 < v)
    (hw : ‖w-s‖ ≤ v/8000) : dysonMorsePatchCutoff s v w = 0 := by
  have he : 8000*‖w-s‖/v-1 ≤ 0 := by
    have h := (le_div_iff₀ (by norm_num : (0:ℝ) < 8000)).mp hw
    apply sub_nonpos.mpr
    exact (div_le_iff₀ hv).mpr (by nlinarith only [h])
  simp only [dysonMorsePatchCutoff,max_eq_left he,min_eq_right (by norm_num : (0:ℝ) ≤ 1)]

def dysonGlobalMorsePatch {n : ℕ} (x : Fin n → ℝ) (t u v : ℝ)
    (G : OpenPartialHomeomorph ℂ ℂ) (c : ℂ) (p : ℝ → ℂ → ℂ) (w : ℂ) : ℂ := by
  classical
  let s := (u:ℂ)+(v:ℂ)*I
  exact (Metric.closedBall s (v/4000)).piecewise
    (fun z => G.symm (c*p (dysonMorsePatchCutoff s v z) (dysonSaddleMorseCoordinate x t u v z/c)))
    id w

theorem dysonGlobalMorsePatch_properties {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source = Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖ = 1)
    (hAsc : dysonSaddleHessian x u v*c^2 = (‖dysonSaddleHessian x u v‖:ℂ))
    (p : ℝ → ℂ → ℂ) (hCont : Continuous (fun a : ℝ × ℂ => p a.1 a.2))
    (hNorm : ∀ θ ∈ Icc (0:ℝ) 1, ∀ z : ℂ, ‖p θ z‖ ≤ ‖z‖)
    (hOne : ∀ z : ℂ, p 1 z = z)
    (σ : ℝ) (hPhase : ∀ θ ∈ Icc (0:ℝ) 1, ∀ z : ℂ, σ*((p θ z)^2).re ≤ σ*(z^2).re) :
    let F := dysonGlobalMorsePatch x t u v G c p
    let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
    Continuous F ∧ (∀ w : ℂ, σ*((P (F w)).re-(P w).re) ≤ 0) ∧
      ∀ w : ℂ, v/4000 < ‖w-((u:ℂ)+(v:ℂ)*I)‖ → F w = w := by
  classical
  intro F P
  let s := (u:ℂ)+(v:ℂ)*I
  let C := dysonSaddleMorseCoordinate x t u v
  let S := Metric.closedBall s (v/4000)
  let f := fun z : ℂ => G.symm (c*p (dysonMorsePatchCutoff s v z) (C z/c))
  have hcNZ : c ≠ 0 := by intro he; rw [he,norm_zero] at hc; norm_num at hc
  have hCore (w : ℂ) (hw : w ∈ S) :
      w ∈ G.source ∧ ‖C w‖ ≤ v/1600 ∧ G.symm (C w) = w :=
    dysonMorseCoordinate_core_bounds x ht hv hMass G hG hSrc (Metric.mem_closedBall.mp hw)
  have hArg (w : ℂ) (hw : w ∈ S) : c*p (dysonMorsePatchCutoff s v w) (C w/c) ∈ G.target := by
    apply hTarget
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,hc,one_mul]
    apply (hNorm _ (dysonMorsePatchCutoff_mem s v w) _).trans
    rw [norm_div,hc,div_one]
    exact (hCore w hw).2.1
  have hCDiff := (dysonSaddleMorseCoordinate_properties x ht hv hMass).1
  have hCC : ContinuousOn C S := by
    intro w hw
    have hDist : ‖w-s‖ ≤ v/4000 := Metric.mem_closedBall.mp hw
    have hw' : w ∈ Metric.ball s (v/100) := by
      rw [Metric.mem_ball,dist_eq_norm]
      linarith only [hDist,hv]
    exact (hCDiff.differentiableAt (Metric.isOpen_ball.mem_nhds hw')).continuousAt.continuousWithinAt
  have hPair : ContinuousOn (fun w : ℂ => (dysonMorsePatchCutoff s v w,C w/c)) S :=
    (continuous_dysonMorsePatchCutoff s v).continuousOn.prodMk (hCC.div_const c)
  have hInput : ContinuousOn (fun w : ℂ => c*p (dysonMorsePatchCutoff s v w) (C w/c)) S :=
    continuousOn_const.mul (hCont.comp_continuousOn hPair)
  have hF : ContinuousOn f S := G.continuousOn_symm.comp hInput hArg
  have hFront (w : ℂ) (hw : w ∈ frontier S) : f w = w := by
    have hSphere := Metric.frontier_closedBall_subset_sphere hw
    have hDist : ‖w-s‖ = v/4000 := by simpa only [Metric.mem_sphere,dist_eq_norm] using hSphere
    have hwS : w ∈ S := Metric.mem_closedBall.mpr (by rw [dist_eq_norm,hDist])
    dsimp only [f]
    rw [dysonMorsePatchCutoff_eq_one hv hDist,hOne]
    have hId : c*(C w/c) = C w := by field_simp
    rw [hId]
    exact (hCore w hwS).2.2
  have hGlobal : Continuous F := by
    change Continuous (S.piecewise f id)
    apply continuous_piecewise hFront
    · simpa only [S,Metric.isClosed_closedBall.closure_eq] using hF
    · exact continuous_id.continuousOn
  refine ⟨hGlobal,?_,?_⟩
  · intro w
    by_cases hw : w ∈ S
    · have hζ := (hCore w hw).2.1
      have hPC := dysonMorse_compression_phase x ht hv hMass G hG hSrc hTarget c hc hAsc p
        (fun z => hCont.comp (continuous_id.prodMk continuous_const)) hNorm σ hPhase (C w) hζ
      have h := (hPC.2 _ (dysonMorsePatchCutoff_mem s v w)).2
      change σ*((P (f w)).re-(P (G.symm (C w))).re) ≤ 0 at h
      rw [(hCore w hw).2.2] at h
      change σ*((P (S.piecewise f id w)).re-(P w).re) ≤ 0
      rw [Set.piecewise_eq_of_mem S f id hw]
      exact h
    · change σ*((P (S.piecewise f id w)).re-(P w).re) ≤ 0
      rw [Set.piecewise_eq_of_notMem S f id hw]
      simp only [id_eq,sub_self,mul_zero,le_refl]
  · intro w hw
    change S.piecewise f id w = w
    exact Set.piecewise_eq_of_notMem S f id (by
      intro hS
      have h := Metric.mem_closedBall.mp hS
      exact hw.not_ge h)

theorem dysonGlobalMorsePatch_eq_axis_on_core {n : ℕ} (x : Fin n → ℝ)
    {t u v : ℝ} (hv : 0 < v) (G : OpenPartialHomeomorph ℂ ℂ)
    (c : ℂ) (p : ℝ → ℂ → ℂ) {w : ℂ}
    (hw : ‖w-((u:ℂ)+(v:ℂ)*I)‖ ≤ v/8000) :
    dysonGlobalMorsePatch x t u v G c p w =
      G.symm (c*p 0 (dysonSaddleMorseCoordinate x t u v w/c)) := by
  classical
  let s := (u:ℂ)+(v:ℂ)*I
  have hMem : w ∈ Metric.closedBall s (v/4000) := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    linarith only [hw,hv]
  dsimp only [dysonGlobalMorsePatch]
  rw [Set.piecewise_eq_of_mem _ _ _ hMem,dysonMorsePatchCutoff_eq_zero hv hw]

theorem continuous_quadraticDescentCompression_joint :
    Continuous (fun a : ℝ × ℂ => quadraticDescentCompression a.1 a.2) := by
  have hEq (a : ℝ × ℂ) : quadraticDescentCompression a.1 a.2 =
      ((a.1*a.2.re:ℝ):ℂ)+(a.2.im:ℂ)*I := by
    apply Complex.ext <;> simp [quadraticDescentCompression]
  simp_rw [hEq]
  fun_prop

theorem continuous_quadraticAscentCompression_joint :
    Continuous (fun a : ℝ × ℂ => quadraticAscentCompression a.1 a.2) := by
  have hEq (a : ℝ × ℂ) : quadraticAscentCompression a.1 a.2 =
      (a.2.re:ℂ)+((a.1*a.2.im:ℝ):ℂ)*I := by
    apply Complex.ext <;> simp [quadraticAscentCompression]
  simp_rw [hEq]
  fun_prop

theorem dysonGlobalMorse_descent_properties {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source = Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖ = 1)
    (hAsc : dysonSaddleHessian x u v*c^2 = (‖dysonSaddleHessian x u v‖:ℂ)) :
    let D := dysonGlobalMorsePatch x t u v G c quadraticDescentCompression
    let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
    Continuous D ∧ (∀ w : ℂ, (P (D w)).re ≤ (P w).re) ∧
      ∀ w : ℂ, v/4000 < ‖w-((u:ℂ)+(v:ℂ)*I)‖ → D w = w := by
  intro D P
  obtain ⟨hC,hB,hOut⟩ := dysonGlobalMorsePatch_properties x ht hv hMass G hG hSrc hTarget c hc hAsc
    quadraticDescentCompression continuous_quadraticDescentCompression_joint
    (fun θ hθ z => quadraticDescentCompression_norm_le hθ z) quadraticDescentCompression_one 1
    (by intro θ hθ z; simpa only [one_mul] using quadraticDescentCompression_re_sq_le hθ z)
  exact ⟨hC,fun w => by simpa only [one_mul,sub_nonpos] using hB w,hOut⟩

theorem dysonGlobalMorse_ascent_properties {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source = Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖ = 1)
    (hAsc : dysonSaddleHessian x u v*c^2 = (‖dysonSaddleHessian x u v‖:ℂ)) :
    let A := dysonGlobalMorsePatch x t u v G c quadraticAscentCompression
    let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
    Continuous A ∧ (∀ w : ℂ, (P w).re ≤ (P (A w)).re) ∧
      ∀ w : ℂ, v/4000 < ‖w-((u:ℂ)+(v:ℂ)*I)‖ → A w = w := by
  intro A P
  obtain ⟨hC,hB,hOut⟩ := dysonGlobalMorsePatch_properties x ht hv hMass G hG hSrc hTarget c hc hAsc
    quadraticAscentCompression continuous_quadraticAscentCompression_joint
    (fun θ hθ z => quadraticAscentCompression_norm_le hθ z) quadraticAscentCompression_one (-1)
    (by intro θ hθ z; simpa only [neg_one_mul,neg_le_neg_iff] using quadraticAscentCompression_re_sq_ge hθ z)
  exact ⟨hC,fun w => by simpa only [neg_one_mul,neg_nonpos,sub_nonneg] using hB w,hOut⟩

/-- The compactly supported global patches of the actual upper vertical contour
and the whole characteristic boundary stay separate away from their saddle. -/
theorem dysonGlobalMorse_actual_contours_ne {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source = Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖ = 1)
    (hAsc : dysonSaddleHessian x u v*c^2 = (‖dysonSaddleHessian x u v‖:ℂ))
    {q : ℝ} (hq : 0 < q) (hne : q ≠ v) (a : ℝ) :
    let D := dysonGlobalMorsePatch x t u v G c quadraticDescentCompression
    let A := dysonGlobalMorsePatch x t u v G c quadraticAscentCompression
    D ((u:ℂ)+(q:ℂ)*I) ≠ A (stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) (a:ℂ)) := by
  intro D A
  let W := (u:ℂ)+(q:ℂ)*I
  let Z := stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
    (mul_pos ht (criticalCount_pos m)) (a:ℂ)
  let s := (u:ℂ)+(v:ℂ)*I
  let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
  have hD := (dysonGlobalMorse_descent_properties x ht hv hMass G hG hSrc hTarget c hc hAsc).2.1 W
  have hA := (dysonGlobalMorse_ascent_properties x ht hv hMass G hG hSrc hTarget c hc hAsc).2.1 Z
  have hVert := re_finiteDysonPhase_vertical_gaussian_le x (E := dysonGraphEdge t x u v) ht hv hMass hq
  have hStrict : -(v^2*dysonHeightMassSq x u v/64)*(q-v)^2 < 0 := by
    have hJ := dysonHeightMassSq_pos x u hv
    have hQ := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hQ
  have hPV : (P W).re < (P s).re := by
    have h := hVert.trans_lt hStrict
    have he : (P W).re-(P s).re < 0 := by simpa only [P,W,s,mul_comm] using h
    linarith only [he]
  have hAscent := re_finiteDysonPhase_boundary_subordination_min_at x ht (dysonGraphEdge t x u v) a
  dsimp only at hAscent
  rw [stieltjesSubordination_at_dysonSaddle x ht hv hMass] at hAscent
  have hPA : (P s).re ≤ (P Z).re := by simpa only [P,s,Z,stieltjesSpectralPoint,mul_comm] using hAscent
  change (P (D W)).re ≤ (P W).re at hD
  change (P Z).re ≤ (P (A Z)).re at hA
  intro he
  change D W = A Z at he
  rw [he] at hD
  linarith only [hD,hA,hPV,hPA]

end
end AggarwalHuang
