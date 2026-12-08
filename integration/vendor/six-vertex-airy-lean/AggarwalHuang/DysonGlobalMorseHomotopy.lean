import AggarwalHuang.DysonGlobalMorsePatchLipschitz

/-!
# A controlled homotopy for the actual global Morse contour patches

The homotopy starts at the compactly supported straightening map and ends at
the identity. Its spatial Lipschitz constant is uniform, and its parameter
speed is bounded by the saddle height. Phase ordering and avoidance can
therefore be retained throughout a contour deformation.
-/

namespace AggarwalHuang

open Complex Set Metric MeasureTheory
open scoped NNReal

noncomputable section

/-- A neighborhood strictly larger than the support of the global patch remains
inside the inverse chart's controlled target disk. -/
theorem dysonMorseCoordinate_enlarged_core_bounds {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    {w : ℂ} (hw : ‖w-((u:ℂ)+(v:ℂ)*I)‖ ≤ v/2000) :
    let C := dysonSaddleMorseCoordinate x t u v
    w ∈ G.source ∧ ‖C w‖ ≤ v/1600 ∧ G.symm (C w)=w := by
  intro C
  let s := (u:ℂ)+(v:ℂ)*I
  have hW : w ∈ Metric.ball s (v/400) := by
    rw [Metric.mem_ball,dist_eq_norm]
    linarith only [hw,hv]
  have hS : s ∈ Metric.ball s (v/400) := by
    rw [Metric.mem_ball,dist_self]
    positivity
  have hZero : C s=0 := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1
  have hBound := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hS hW).1
  change ‖C w-C s‖ ≤ (9/8:ℝ)*‖w-s‖ at hBound
  rw [hZero,sub_zero] at hBound
  have hWsrc : w ∈ G.source := hSrc ▸ hW
  change ‖w-s‖ ≤ v/2000 at hw
  refine ⟨hWsrc,by linarith only [hBound,hw,hv],?_⟩
  dsimp only [C]
  rw [←hG]
  exact G.left_inv hWsrc

theorem dysonMorsePatchCutoff_eq_one_of_le {s w : ℂ} {v : ℝ} (hv : 0 < v)
    (hw : v/4000 ≤ ‖w-s‖) : dysonMorsePatchCutoff s v w=1 := by
  have hBase : v ≤ 4000*‖w-s‖ := by
    simpa only [mul_comm] using (div_le_iff₀ (by norm_num : (0:ℝ)<4000)).mp hw
  have hRatio : 2 ≤ 8000*‖w-s‖/v := (le_div_iff₀ hv).mpr (by linarith only [hBase])
  have hOne : 1 ≤ max 0 (8000*‖w-s‖/v-1) :=
    (by linarith only [hRatio] : 1 ≤ 8000*‖w-s‖/v-1).trans (le_max_right _ _)
  exact min_eq_left hOne

/-- Near the support boundary the piecewise global patch is a single chart
formula. This permits direct one-sided differentiation at cutoff corners. -/
theorem dysonGlobalMorsePatch_eq_chart_on_enlarged_core {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (c : ℂ) (hc : ‖c‖=1) (p : ℝ → ℂ → ℂ) (hOne : ∀ z : ℂ,p 1 z=z)
    {w : ℂ} (hw : ‖w-((u:ℂ)+(v:ℂ)*I)‖ ≤ v/2000) :
    dysonGlobalMorsePatch x t u v G c p w =
      G.symm (c*p (dysonMorsePatchCutoff ((u:ℂ)+(v:ℂ)*I) v w)
        (dysonSaddleMorseCoordinate x t u v w/c)) := by
  classical
  let s := (u:ℂ)+(v:ℂ)*I
  let S := Metric.closedBall s (v/4000)
  have hcNZ : c ≠ 0 := norm_pos_iff.mp (by rw [hc]; norm_num)
  dsimp only [dysonGlobalMorsePatch]
  by_cases hW : w ∈ S
  · exact Set.piecewise_eq_of_mem _ _ _ hW
  · change S.piecewise _ id w = _
    rw [Set.piecewise_eq_of_notMem _ _ _ hW]
    have hDist : v/4000 ≤ ‖w-s‖ := le_of_lt (lt_of_not_ge hW)
    rw [dysonMorsePatchCutoff_eq_one_of_le hv hDist,hOne,mul_div_cancel₀ _ hcNZ]
    exact (dysonMorseCoordinate_enlarged_core_bounds x ht hv hMass G hG hSrc hw).2.2.symm

theorem dysonGlobalMorsePatch_chartArgument_mem {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖=1) (p : ℝ → ℂ → ℂ)
    (hNorm : ∀ θ ∈ Icc (0:ℝ) 1,∀ z : ℂ,‖p θ z‖ ≤ ‖z‖)
    {w : ℂ} (hw : ‖w-((u:ℂ)+(v:ℂ)*I)‖ ≤ v/2000) :
    c*p (dysonMorsePatchCutoff ((u:ℂ)+(v:ℂ)*I) v w)
      (dysonSaddleMorseCoordinate x t u v w/c) ∈ G.target := by
  apply hTarget
  rw [Metric.mem_closedBall,dist_zero_right,norm_mul,hc,one_mul]
  apply (hNorm _ (dysonMorsePatchCutoff_mem _ _ _) _).trans
  rw [norm_div,hc,div_one]
  exact (dysonMorseCoordinate_enlarged_core_bounds x ht hv hMass G hG hSrc hw).2.1

def dysonMorseHomotopyParameter (α θ : ℝ) : ℝ := α+(1-α)*θ

theorem dysonMorseHomotopyParameter_mem {α θ : ℝ}
    (hα : α ∈ Icc (0:ℝ) 1) (hθ : θ ∈ Icc (0:ℝ) 1) :
    dysonMorseHomotopyParameter α θ ∈ Icc (0:ℝ) 1 := by
  dsimp only [dysonMorseHomotopyParameter]
  constructor <;> nlinarith only [hα.1,hα.2,hθ.1,hθ.2,
    mul_nonneg (sub_nonneg.mpr hα.2) hθ.1,
    mul_nonneg (sub_nonneg.mpr hα.2) (sub_nonneg.mpr hθ.2)]

theorem abs_sub_dysonMorseHomotopyParameter_left_le {α β θ : ℝ}
    (hθ : θ ∈ Icc (0:ℝ) 1) :
    |dysonMorseHomotopyParameter α θ-dysonMorseHomotopyParameter β θ| ≤ |α-β| := by
  rw [show dysonMorseHomotopyParameter α θ-dysonMorseHomotopyParameter β θ =
    (α-β)*(1-θ) by dsimp only [dysonMorseHomotopyParameter]; ring,abs_mul,
    abs_of_nonneg (sub_nonneg.mpr hθ.2)]
  nlinarith only [abs_nonneg (α-β),hθ.1,hθ.2]

theorem abs_sub_dysonMorseHomotopyParameter_right_le {α θ η : ℝ}
    (hα : α ∈ Icc (0:ℝ) 1) :
    |dysonMorseHomotopyParameter α θ-dysonMorseHomotopyParameter α η| ≤ |θ-η| := by
  rw [show dysonMorseHomotopyParameter α θ-dysonMorseHomotopyParameter α η =
    (1-α)*(θ-η) by dsimp only [dysonMorseHomotopyParameter]; ring,abs_mul,
    abs_of_nonneg (sub_nonneg.mpr hα.2)]
  nlinarith only [abs_nonneg (θ-η),hα.1,hα.2]

def dysonGlobalMorseHomotopy {n : ℕ} (x : Fin n → ℝ) (t u v : ℝ)
    (G : OpenPartialHomeomorph ℂ ℂ) (c : ℂ) (p : ℝ → ℂ → ℂ) (α : ℝ) : ℂ → ℂ :=
  dysonGlobalMorsePatch x t u v G c (fun θ z => p (dysonMorseHomotopyParameter α θ) z)

theorem dysonGlobalMorseHomotopy_zero {n : ℕ} (x : Fin n → ℝ) (t u v : ℝ)
    (G : OpenPartialHomeomorph ℂ ℂ) (c : ℂ) (p : ℝ → ℂ → ℂ) :
    dysonGlobalMorseHomotopy x t u v G c p 0 = dysonGlobalMorsePatch x t u v G c p := by
  simp only [dysonGlobalMorseHomotopy,dysonMorseHomotopyParameter,sub_zero,zero_add,one_mul]

theorem dysonGlobalMorseHomotopy_one {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (c : ℂ) (hc : ‖c‖=1) (p : ℝ → ℂ → ℂ) (hOne : ∀ z : ℂ,p 1 z=z) :
    dysonGlobalMorseHomotopy x t u v G c p 1 = id := by
  classical
  funext w
  let s := (u:ℂ)+(v:ℂ)*I
  let S := Metric.closedBall s (v/4000)
  have hcNZ : c ≠ 0 := norm_pos_iff.mp (by rw [hc]; norm_num)
  dsimp only [dysonGlobalMorseHomotopy,dysonGlobalMorsePatch]
  by_cases hw : w ∈ S
  · rw [Set.piecewise_eq_of_mem _ _ _ hw]
    simp only [dysonMorseHomotopyParameter,sub_self,zero_mul,add_zero,hOne,
      mul_div_cancel₀ _ hcNZ]
    exact (dysonMorseCoordinate_core_bounds x ht hv hMass G hG hSrc (Metric.mem_closedBall.mp hw)).2.2
  · exact Set.piecewise_eq_of_notMem _ _ _ hw

theorem lipschitzWith_dysonGlobalMorseHomotopy {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖=1) (p : ℝ → ℂ → ℂ)
    (hNorm : ∀ θ ∈ Icc (0:ℝ) 1,∀ z : ℂ,‖p θ z‖ ≤ ‖z‖)
    (hOne : ∀ z : ℂ,p 1 z=z)
    (hSub : ∀ θ ∈ Icc (0:ℝ) 1,∀ (η : ℝ) (z w : ℂ),
      ‖p θ z-p η w‖ ≤ ‖z-w‖+|θ-η| *‖w‖)
    {α : ℝ} (hα : α ∈ Icc (0:ℝ) 1) :
    LipschitzWith 16 (dysonGlobalMorseHomotopy x t u v G c p α) := by
  apply lipschitzWith_dysonGlobalMorsePatch x ht hv hMass G hG hSrc hTarget c hc
    (fun θ z => p (dysonMorseHomotopyParameter α θ) z)
  · exact fun θ hθ z => hNorm _ (dysonMorseHomotopyParameter_mem hα hθ) z
  · intro z
    simpa only [dysonMorseHomotopyParameter,mul_one,add_sub_cancel] using hOne z
  · intro θ hθ η z w
    exact (hSub _ (dysonMorseHomotopyParameter_mem hα hθ) _ z w).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right
        (abs_sub_dysonMorseHomotopyParameter_right_le hα) (norm_nonneg w)) _)

theorem norm_sub_dysonGlobalMorseHomotopy_parameter_le {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖=1) (p : ℝ → ℂ → ℂ)
    (hNorm : ∀ θ ∈ Icc (0:ℝ) 1,∀ z : ℂ,‖p θ z‖ ≤ ‖z‖)
    (hSub : ∀ θ ∈ Icc (0:ℝ) 1,∀ (η : ℝ) (z w : ℂ),
      ‖p θ z-p η w‖ ≤ ‖z-w‖+|θ-η| *‖w‖)
    {α β : ℝ} (hα : α ∈ Icc (0:ℝ) 1) (hβ : β ∈ Icc (0:ℝ) 1) (w : ℂ) :
    ‖dysonGlobalMorseHomotopy x t u v G c p α w-
      dysonGlobalMorseHomotopy x t u v G c p β w‖ ≤ (v/800)*|α-β| := by
  classical
  let s := (u:ℂ)+(v:ℂ)*I
  let S := Metric.closedBall s (v/4000)
  let C := dysonSaddleMorseCoordinate x t u v
  by_cases hw : w ∈ S
  · have hCore := dysonMorseCoordinate_core_bounds x ht hv hMass G hG hSrc (Metric.mem_closedBall.mp hw)
    let R := C w/c
    let θ := dysonMorsePatchCutoff s v w
    have hθ : θ ∈ Icc (0:ℝ) 1 := dysonMorsePatchCutoff_mem s v w
    have hR : ‖R‖ ≤ v/1600 := by rw [norm_div,hc,div_one]; exact hCore.2.1
    have hArg (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
        c*p (dysonMorseHomotopyParameter a θ) R ∈ G.target := by
      apply hTarget
      rw [Metric.mem_closedBall,dist_zero_right,norm_mul,hc,one_mul]
      exact (hNorm _ (dysonMorseHomotopyParameter_mem ha hθ) _).trans hR
    let A := c*p (dysonMorseHomotopyParameter α θ) R
    let B := c*p (dysonMorseHomotopyParameter β θ) R
    have hA : A ∈ G.target := hArg α hα
    have hB : B ∈ G.target := hArg β hβ
    have hA' : G.symm A ∈ Metric.ball s (v/400) := hSrc ▸ G.map_target hA
    have hB' : G.symm B ∈ Metric.ball s (v/400) := hSrc ▸ G.map_target hB
    have hInv := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hB' hA').2
    rw [←hG,G.right_inv hA,G.right_inv hB] at hInv
    have hComp := hSub _ (dysonMorseHomotopyParameter_mem hα hθ)
      (dysonMorseHomotopyParameter β θ) R R
    simp only [sub_self,norm_zero,zero_add] at hComp
    have hComp' : ‖A-B‖ ≤ |α-β| *(v/1600) := by
      change ‖c*p (dysonMorseHomotopyParameter α θ) R-
        c*p (dysonMorseHomotopyParameter β θ) R‖ ≤ _
      rw [←mul_sub,norm_mul,hc,one_mul]
      exact hComp.trans (mul_le_mul (abs_sub_dysonMorseHomotopyParameter_left_le hθ) hR
        (norm_nonneg _) (abs_nonneg _))
    change ‖S.piecewise _ id w-S.piecewise _ id w‖ ≤ _
    rw [Set.piecewise_eq_of_mem _ _ _ hw,Set.piecewise_eq_of_mem _ _ _ hw]
    change ‖G.symm A-G.symm B‖ ≤ _
    nlinarith only [hInv,hComp']
  · change ‖S.piecewise _ id w-S.piecewise _ id w‖ ≤ _
    rw [Set.piecewise_eq_of_notMem _ _ _ hw,Set.piecewise_eq_of_notMem _ _ _ hw,
      sub_self,norm_zero]
    positivity

theorem lipschitzOnWith_dysonGlobalMorseHomotopy_joint {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖=1) (p : ℝ → ℂ → ℂ)
    (hNorm : ∀ θ ∈ Icc (0:ℝ) 1,∀ z : ℂ,‖p θ z‖ ≤ ‖z‖)
    (hOne : ∀ z : ℂ,p 1 z=z)
    (hSub : ∀ θ ∈ Icc (0:ℝ) 1,∀ (η : ℝ) (z w : ℂ),
      ‖p θ z-p η w‖ ≤ ‖z-w‖+|θ-η| *‖w‖) :
    LipschitzOnWith (16+⟨v/800,by positivity⟩)
      (fun a : ℝ × ℂ => dysonGlobalMorseHomotopy x t u v G c p a.1 a.2)
      ((Icc (0:ℝ) 1) ×ˢ univ) := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro a ha b hb
  have hL := lipschitzWith_dysonGlobalMorseHomotopy x ht hv hMass G hG hSrc hTarget c hc p
    hNorm hOne hSub ha.1
  have hP := norm_sub_dysonGlobalMorseHomotopy_parameter_le x ht hv hMass G hG hSrc hTarget
    c hc p hNorm hSub ha.1 hb.1 b.2
  rw [←dist_eq_norm,←Real.dist_eq] at hP
  have hF : dist a.1 b.1 ≤ dist a b := le_max_left _ _
  have hS : dist a.2 b.2 ≤ dist a b := le_max_right _ _
  simp only [NNReal.coe_add,NNReal.coe_ofNat,NNReal.coe_mk]
  calc
    _ ≤ dist (dysonGlobalMorseHomotopy x t u v G c p a.1 a.2)
        (dysonGlobalMorseHomotopy x t u v G c p a.1 b.2)+
      dist (dysonGlobalMorseHomotopy x t u v G c p a.1 b.2)
        (dysonGlobalMorseHomotopy x t u v G c p b.1 b.2) := dist_triangle _ _ _
    _ ≤ 16*dist a.2 b.2+(v/800)*dist a.1 b.1 := add_le_add (hL.dist_le_mul _ _) hP
    _ ≤ 16*dist a b+(v/800)*dist a b := add_le_add
      (mul_le_mul_of_nonneg_left hS (by norm_num))
      (mul_le_mul_of_nonneg_left hF (by positivity))
    _ = _ := by ring

theorem dysonGlobalMorseHomotopy_phase_properties {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖=1)
    (hAsc : dysonSaddleHessian x u v*c^2 = (‖dysonSaddleHessian x u v‖:ℂ))
    (p : ℝ → ℂ → ℂ) (hCont : Continuous (fun a : ℝ × ℂ => p a.1 a.2))
    (hNorm : ∀ θ ∈ Icc (0:ℝ) 1,∀ z : ℂ,‖p θ z‖ ≤ ‖z‖)
    (hOne : ∀ z : ℂ,p 1 z=z)
    (σ : ℝ) (hPhase : ∀ θ ∈ Icc (0:ℝ) 1,∀ z : ℂ,
      σ*((p θ z)^2).re ≤ σ*(z^2).re)
    {α : ℝ} (hα : α ∈ Icc (0:ℝ) 1) :
    let F := dysonGlobalMorseHomotopy x t u v G c p α
    let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
    Continuous F ∧ (∀ w : ℂ,σ*((P (F w)).re-(P w).re) ≤ 0) ∧
      ∀ w : ℂ,v/4000 < ‖w-((u:ℂ)+(v:ℂ)*I)‖ → F w=w := by
  have hJoint : Continuous (fun a : ℝ × ℂ =>
      p (dysonMorseHomotopyParameter α a.1) a.2) := by
    exact hCont.comp ((by unfold dysonMorseHomotopyParameter; fun_prop : Continuous (fun a : ℝ × ℂ =>
      dysonMorseHomotopyParameter α a.1)).prodMk continuous_snd)
  apply dysonGlobalMorsePatch_properties x ht hv hMass G hG hSrc hTarget c hc hAsc
    (fun θ z => p (dysonMorseHomotopyParameter α θ) z) hJoint
  · exact fun θ hθ z => hNorm _ (dysonMorseHomotopyParameter_mem hα hθ) z
  · intro z
    simpa only [dysonMorseHomotopyParameter,mul_one,add_sub_cancel] using hOne z
  · exact fun θ hθ z => hPhase _ (dysonMorseHomotopyParameter_mem hα hθ) z

theorem dysonGlobalMorseHomotopy_descent_properties {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖=1)
    (hAsc : dysonSaddleHessian x u v*c^2 = (‖dysonSaddleHessian x u v‖:ℂ))
    {α : ℝ} (hα : α ∈ Icc (0:ℝ) 1) :
    let D := dysonGlobalMorseHomotopy x t u v G c quadraticDescentCompression α
    let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
    Continuous D ∧ (∀ w : ℂ,(P (D w)).re ≤ (P w).re) ∧
      ∀ w : ℂ,v/4000 < ‖w-((u:ℂ)+(v:ℂ)*I)‖ → D w=w := by
  intro D P
  obtain ⟨hC,hB,hOut⟩ := dysonGlobalMorseHomotopy_phase_properties x ht hv hMass G hG hSrc hTarget
    c hc hAsc quadraticDescentCompression continuous_quadraticDescentCompression_joint
    (fun θ hθ z => quadraticDescentCompression_norm_le hθ z) quadraticDescentCompression_one 1
    (by intro θ hθ z; simpa only [one_mul] using quadraticDescentCompression_re_sq_le hθ z) hα
  exact ⟨hC,fun w => by simpa only [one_mul,sub_nonpos] using hB w,hOut⟩

theorem dysonGlobalMorseHomotopy_ascent_properties {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖=1)
    (hAsc : dysonSaddleHessian x u v*c^2 = (‖dysonSaddleHessian x u v‖:ℂ))
    {α : ℝ} (hα : α ∈ Icc (0:ℝ) 1) :
    let A := dysonGlobalMorseHomotopy x t u v G c quadraticAscentCompression α
    let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
    Continuous A ∧ (∀ w : ℂ,(P w).re ≤ (P (A w)).re) ∧
      ∀ w : ℂ,v/4000 < ‖w-((u:ℂ)+(v:ℂ)*I)‖ → A w=w := by
  intro A P
  obtain ⟨hC,hB,hOut⟩ := dysonGlobalMorseHomotopy_phase_properties x ht hv hMass G hG hSrc hTarget
    c hc hAsc quadraticAscentCompression continuous_quadraticAscentCompression_joint
    (fun θ hθ z => quadraticAscentCompression_norm_le hθ z) quadraticAscentCompression_one (-1)
    (by intro θ hθ z; simpa only [neg_one_mul,neg_le_neg_iff] using quadraticAscentCompression_re_sq_ge hθ z) hα
  exact ⟨hC,fun w => by simpa only [neg_one_mul,neg_nonpos,sub_nonneg] using hB w,hOut⟩

/-- At any two (possibly different) homotopy times the actual upper vertical
contour and the actual characteristic boundary stay disjoint off the saddle. -/
theorem dysonGlobalMorseHomotopy_actual_contours_ne {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖=1)
    (hAsc : dysonSaddleHessian x u v*c^2 = (‖dysonSaddleHessian x u v‖:ℂ))
    {α β : ℝ} (hα : α ∈ Icc (0:ℝ) 1) (hβ : β ∈ Icc (0:ℝ) 1)
    {q : ℝ} (hq : 0 < q) (hne : q ≠ v) (a : ℝ) :
    let D := dysonGlobalMorseHomotopy x t u v G c quadraticDescentCompression α
    let A := dysonGlobalMorseHomotopy x t u v G c quadraticAscentCompression β
    D ((u:ℂ)+(q:ℂ)*I) ≠ A (stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) (mul_pos ht (criticalCount_pos m)) (a:ℂ)) := by
  intro D A
  let W := (u:ℂ)+(q:ℂ)*I
  let Z := stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
    (mul_pos ht (criticalCount_pos m)) (a:ℂ)
  let s := (u:ℂ)+(v:ℂ)*I
  let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
  have hD := (dysonGlobalMorseHomotopy_descent_properties x ht hv hMass G hG hSrc hTarget c hc hAsc hα).2.1 W
  have hA := (dysonGlobalMorseHomotopy_ascent_properties x ht hv hMass G hG hSrc hTarget c hc hAsc hβ).2.1 Z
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

/-- The patch either fixes a point or moves it into a controlled disk strictly
above the real line. This keeps the source poles outside every patched arc. -/
theorem dysonGlobalMorsePatch_eq_or_image_near_saddle {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖=1) (p : ℝ → ℂ → ℂ)
    (hNorm : ∀ θ ∈ Icc (0:ℝ) 1,∀ z : ℂ,‖p θ z‖ ≤ ‖z‖) (w : ℂ) :
    dysonGlobalMorsePatch x t u v G c p w=w ∨
      ‖dysonGlobalMorsePatch x t u v G c p w-((u:ℂ)+(v:ℂ)*I)‖ < v/400 := by
  classical
  let s := (u:ℂ)+(v:ℂ)*I
  let S := Metric.closedBall s (v/4000)
  by_cases hw : w ∈ S
  · right
    have hDist : ‖w-s‖ ≤ v/2000 := by
      have h := Metric.mem_closedBall.mp hw
      change ‖w-s‖ ≤ v/4000 at h
      linarith only [h,hv]
    have hArg := dysonGlobalMorsePatch_chartArgument_mem x ht hv hMass G hG hSrc hTarget c hc p hNorm hDist
    have hImg := G.map_target hArg
    rw [hSrc] at hImg
    dsimp only [dysonGlobalMorsePatch]
    rw [Set.piecewise_eq_of_mem _ _ _ hw]
    exact Metric.mem_ball.mp hImg
  · left
    dsimp only [dysonGlobalMorsePatch]
    exact Set.piecewise_eq_of_notMem _ _ _ hw

theorem dysonGlobalMorsePatch_im_pos {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖=1) (p : ℝ → ℂ → ℂ)
    (hNorm : ∀ θ ∈ Icc (0:ℝ) 1,∀ z : ℂ,‖p θ z‖ ≤ ‖z‖)
    {w : ℂ} (hw : 0 < w.im) : 0 < (dysonGlobalMorsePatch x t u v G c p w).im := by
  rcases dysonGlobalMorsePatch_eq_or_image_near_saddle x ht hv hMass G hG hSrc hTarget c hc p hNorm w with hFix | hImg
  · rwa [hFix]
  · have h := Complex.abs_im_le_norm (dysonGlobalMorsePatch x t u v G c p w-((u:ℂ)+(v:ℂ)*I))
    simp only [Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.ofReal_im,
      Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,zero_mul,zero_add] at h
    linarith only [(abs_le.mp h).1,hImg,hv]

theorem dysonGlobalMorsePatch_ofReal {n : ℕ} (x : Fin n → ℝ) (t u : ℝ) {v : ℝ}
    (hv : 0 < v) (G : OpenPartialHomeomorph ℂ ℂ) (c : ℂ) (p : ℝ → ℂ → ℂ) (a : ℝ) :
    dysonGlobalMorsePatch x t u v G c p (a:ℂ)=(a:ℂ) := by
  classical
  let s := (u:ℂ)+(v:ℂ)*I
  have hDist : v ≤ ‖(a:ℂ)-s‖ := by
    have h := Complex.abs_im_le_norm ((a:ℂ)-s)
    have he : ((a:ℂ)-s).im = -v := by simp [s]
    rwa [he,abs_neg,abs_of_pos hv] at h
  have hOut : (a:ℂ) ∉ Metric.closedBall s (v/4000) := by
    intro h
    have h' := Metric.mem_closedBall.mp h
    change ‖(a:ℂ)-s‖ ≤ v/4000 at h'
    linarith only [hDist,h',hv]
  dsimp only [dysonGlobalMorsePatch]
  exact Set.piecewise_eq_of_notMem _ _ _ hOut

end
end AggarwalHuang
