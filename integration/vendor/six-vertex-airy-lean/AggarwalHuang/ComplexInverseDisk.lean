import AggarwalHuang.ContinuumCauchyTaylor
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# A quantitative disk for a local holomorphic inverse
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology NNReal

noncomputable section

theorem exists_holomorphic_inverse_on_disk
    {F F' : ℂ → ℂ} {z A : ℂ} {r : ℝ} (hr : 0 < r) (hA : A ≠ 0)
    (hF : ∀ u ∈ Metric.ball z r, HasDerivAt F (F' u) u)
    (hBound : ∀ u ∈ Metric.ball z r, ‖F' u-A‖ ≤ ‖A‖/2) :
    ∃ G : OpenPartialHomeomorph ℂ ℂ,
      (G : ℂ → ℂ) = F ∧ G.source = Metric.ball z r ∧
      Metric.closedBall (F z) (‖A‖*r/4) ⊆ G.target ∧
      DifferentiableOn ℂ G.symm G.target := by
  let s := Metric.ball z r
  let c : ℝ≥0 := ‖A‖₊/2
  let L := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 A hA)
  have hc : (c:ℝ) = ‖A‖/2 := by simp [c]
  have hLin (u : ℂ) : L u = u*A := rfl
  have hLInv : (L.symm : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.toSpanSingleton ℂ A⁻¹ := by
    apply ContinuousLinearMap.ext
    intro u
    simp only [ContinuousLinearEquiv.coe_coe, L, ContinuousLinearEquiv.unitsEquivAut_apply_symm,
      Units.val_inv_eq_inv_val,Units.val_mk0,ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul]
  have hN : ‖(L.symm : ℂ →L[ℂ] ℂ)‖₊⁻¹ = ‖A‖₊ := by
    apply Subtype.ext
    change ((‖(L.symm : ℂ →L[ℂ] ℂ)‖₊⁻¹:ℝ≥0):ℝ) = ‖A‖
    rw [NNReal.coe_inv,coe_nnnorm,hLInv,ContinuousLinearMap.norm_toSpanSingleton,norm_inv,inv_inv]
  have hC : Subsingleton ℂ ∨ c < ‖(L.symm : ℂ →L[ℂ] ℂ)‖₊⁻¹ := by
    right
    rw [hN]
    change (c:ℝ) < ‖A‖
    rw [hc]
    exact half_lt_self (norm_pos_iff.mpr hA)
  have hLip : LipschitzOnWith c (F - (L:ℂ→ℂ)) s := by
    apply (convex_ball z r).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fun u => ContinuousLinearMap.toSpanSingleton ℂ (F' u-A))
    · intro u hu
      have h' := (hF u hu).sub ((hasDerivAt_id u).mul_const A)
      convert h'.hasFDerivAt.hasFDerivWithinAt using 1
      · funext w
        exact congrArg (fun x => F w - x) (hLin w)
      · simp
    · intro u hu
      change ‖ContinuousLinearMap.toSpanSingleton ℂ (F' u-A)‖ ≤ (c:ℝ)
      rw [ContinuousLinearMap.norm_toSpanSingleton,hc]
      exact hBound u hu
  have hApprox : ApproximatesLinearOn F (L : ℂ →L[ℂ] ℂ) s c :=
    hLip.approximatesLinearOn
  let G := hApprox.toOpenPartialHomeomorph F s hC Metric.isOpen_ball
  refine ⟨G,rfl,rfl,?_,?_⟩
  · have hSmall : Metric.closedBall z (r/2) ⊆ s :=
      Metric.closedBall_subset_ball (half_lt_self hr)
    have h := hApprox.closedBall_subset_target hC Metric.isOpen_ball (half_pos hr).le hSmall
    rw [hN] at h
    norm_cast at h
    have he : (‖A‖-c)*(r/2) = ‖A‖*r/4 := by rw [hc]; ring
    rwa [he] at h
  · intro u hu
    have hSrc : G.symm u ∈ s := G.map_target hu
    have hNZ : F' (G.symm u) ≠ 0 := by
      intro hZ
      have h := hBound (G.symm u) hSrc
      rw [hZ,zero_sub,norm_neg] at h
      exact (half_lt_self (norm_pos_iff.mpr hA)).not_ge h
    exact (G.hasDerivAt_symm hu hNZ (hF _ hSrc)).differentiableAt.differentiableWithinAt

/-- Cauchy's estimate applied to the inverse after recentering its value. -/
theorem norm_iteratedDeriv_inverse_on_disk_le
    {F : ℂ → ℂ} {z : ℂ} {r S : ℝ} (hS : 0 < S) {G : OpenPartialHomeomorph ℂ ℂ}
    (hSrc : G.source = Metric.ball z r)
    (hTarget : Metric.closedBall (F z) S ⊆ G.target)
    (hInv : DifferentiableOn ℂ G.symm G.target) (k : ℕ) :
    ‖iteratedDeriv k (fun y => G.symm y-z) (F z)‖ ≤ (k.factorial:ℝ)*r*S⁻¹^k := by
  let R : ℝ≥0 := ⟨S,hS.le⟩
  have hR : 0 < R := hS
  have hDiff := (hInv.mono hTarget).sub_const z
  have hBound (u : ℂ) (hu : u ∈ Metric.closedBall (F z) S) :
      ‖G.symm u-z‖ ≤ r := by
    have h := G.map_target (hTarget hu)
    rw [hSrc,Metric.mem_ball,dist_eq_norm] at h
    exact h.le
  exact characteristicCauchy_iteratedDeriv_bound hR hDiff hBound k

end

end AggarwalHuang
