import AggarwalHuang.CurvatureLocalGluing

/-!
# Gluing a finite mesh of curvature approximations
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

def curvatureCutoff (a η : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (3*(t-(a+(j:ℝ)*η))/η-1)

theorem contDiff_curvatureCutoff (a η : ℝ) (j : ℕ) :
    ContDiff ℝ 2 (curvatureCutoff a η j) := by
  unfold curvatureCutoff
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

theorem curvatureCutoff_eq_zero {a η t : ℝ} (hη : 0 < η) (j : ℕ)
    (ht : t ≤ a+(j:ℝ)*η+η/3) : curvatureCutoff a η j t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rw [sub_nonpos,div_le_iff₀ hη]
  linarith only [ht]

theorem curvatureCutoff_eq_one {a η t : ℝ} (hη : 0 < η) (j : ℕ)
    (ht : a+(j:ℝ)*η+2*η/3 ≤ t) : curvatureCutoff a η j t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le,le_div_iff₀ hη]
  linarith only [ht]

def curvatureMeshGlue (a η : ℝ) : (n : ℕ) → (Fin (n+1) → ℝ → ℝ) → ℝ → ℝ
  | 0,F => F 0
  | n+1,F => localCurvatureBlend (fun t => 1-curvatureCutoff a η n t)
      (curvatureMeshGlue a η n (fun i => F i.castSucc)) (F (Fin.last (n+1)))

theorem contDiff_curvatureMeshGlue (a η : ℝ) (n : ℕ) (F : Fin (n+1) → ℝ → ℝ)
    (hF : ∀ i, ContDiff ℝ 2 (F i)) : ContDiff ℝ 2 (curvatureMeshGlue a η n F) := by
  induction n with
  | zero => exact hF 0
  | succ n ih =>
    unfold curvatureMeshGlue localCurvatureBlend
    exact ((contDiff_const.sub (contDiff_curvatureCutoff a η n)).mul
      (ih _ fun i => hF i.castSucc)).add
      ((contDiff_const.sub (contDiff_const.sub (contDiff_curvatureCutoff a η n))).mul (hF _))

theorem curvatureMeshGlue_eq_last {a η t : ℝ} (hη : 0 < η)
    (n : ℕ) (F : Fin (n+1) → ℝ → ℝ)
    (ht : a+(n:ℝ)*η-η/3 ≤ t) : curvatureMeshGlue a η n F t = F (Fin.last n) t := by
  cases n with
  | zero => rfl
  | succ n =>
    have h : a+(n:ℝ)*η+2*η/3 ≤ t := by
      rw [Nat.cast_add,Nat.cast_one] at ht
      linarith only [ht]
    simp only [curvatureMeshGlue,localCurvatureBlend,curvatureCutoff_eq_one hη n h,sub_self,
      zero_mul,sub_zero,one_mul,zero_add]

theorem curvatureMeshGlue_eq_local {a η t : ℝ} (hη : 0 < η)
    (n : ℕ) (F : Fin (n+1) → ℝ → ℝ) (j : Fin n)
    (ht : t ∈ Icc (a+(j.val:ℝ)*η-η/3) (a+((j.val:ℝ)+1)*η+η/3)) :
    curvatureMeshGlue a η n F t =
      localCurvatureBlend (fun t => 1-curvatureCutoff a η j.val t)
        (F j.castSucc) (F j.succ) t := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    by_cases hj : j.val = n
    · have he : j = Fin.last n := Fin.ext hj
      subst j
      unfold curvatureMeshGlue localCurvatureBlend
      rw [curvatureMeshGlue_eq_last hη n (fun i => F i.castSucc) ht.1]
      rfl
    · have hj' : j.val < n := by have := j.isLt; omega
      let j' : Fin n := ⟨j.val,hj'⟩
      have hZero : curvatureCutoff a η n t = 0 := by
        apply curvatureCutoff_eq_zero hη n
        have hJ : ((j.val:ℝ)+1) ≤ (n:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj'
        linarith only [ht.2,mul_le_mul_of_nonneg_right hJ hη.le]
      simp only [curvatureMeshGlue,localCurvatureBlend,hZero,sub_zero,one_mul,sub_self,zero_mul,add_zero]
      have H := ih (fun i => F i.castSucc) j' ht
      exact H

theorem curvatureMeshGlue_eventuallyEq_local {a η t : ℝ} (hη : 0 < η)
    (n : ℕ) (F : Fin (n+1) → ℝ → ℝ) (j : Fin n)
    (ht : t ∈ Icc (a+(j.val:ℝ)*η) (a+((j.val:ℝ)+1)*η)) :
    curvatureMeshGlue a η n F =ᶠ[𝓝 t]
      localCurvatureBlend (fun t => 1-curvatureCutoff a η j.val t)
        (F j.castSucc) (F j.succ) := by
  have hNear : ∀ᶠ s in 𝓝 t,
      s ∈ Ioo (a+(j.val:ℝ)*η-η/3) (a+((j.val:ℝ)+1)*η+η/3) :=
    Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  exact hNear.mono fun s hs => curvatureMeshGlue_eq_local hη n F j ⟨hs.1.le,hs.2.le⟩

theorem exists_curvatureMesh_cell {a η t : ℝ} (hη : 0 < η) {n : ℕ} (hn : 0 < n)
    (ht : t ∈ Icc a (a+(n:ℝ)*η)) :
    ∃ j : Fin n, t ∈ Icc (a+(j.val:ℝ)*η) (a+((j.val:ℝ)+1)*η) := by
  by_cases hLast : t = a+(n:ℝ)*η
  · refine ⟨⟨n-1,by omega⟩,?_⟩
    rw [hLast]
    have hN : ((n-1:ℕ):ℝ)+1 = n := by exact_mod_cast Nat.sub_add_cancel hn
    constructor <;> nlinarith only [hN,hη.le]
  · have hS : (t-a)/η < n := (div_lt_iff₀ hη).mpr (by linarith [ht.2,lt_of_le_of_ne ht.2 hLast])
    have hS₀ : 0 ≤ (t-a)/η := div_nonneg (sub_nonneg.mpr ht.1) hη.le
    let j := ⌊(t-a)/η⌋₊
    have hj : j < n := by
      apply (Nat.cast_lt (α := ℝ)).mp
      exact (Nat.floor_le hS₀).trans_lt hS
    refine ⟨⟨j,hj⟩,?_⟩
    have hLow := (le_div_iff₀ hη).mp (Nat.floor_le hS₀)
    have hUp := (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one ((t-a)/η))
    exact ⟨by linarith only [hLow],by linarith only [hUp]⟩

theorem curvatureMeshGlue_global_bounds {a η ε θ κ D₁ D₂ : ℝ} (hη : 0 < η)
    {n : ℕ} (hn : 0 < n) (F : Fin (n+1) → ℝ → ℝ) (X : ℝ → ℝ)
    (hF : ∀ i, ContDiff ℝ 2 (F i))
    (hValue : ∀ j : Fin n, ∀ t ∈ Icc (a+(j.val:ℝ)*η) (a+((j.val:ℝ)+1)*η),
      |F j.castSucc t-X t| ≤ ε ∧ |F j.succ t-X t| ≤ ε)
    (hCurv : ∀ j : Fin n, ∀ t ∈ Icc (a+(j.val:ℝ)*η) (a+((j.val:ℝ)+1)*η),
      |deriv (deriv (F j.castSucc)) t+κ| ≤ θ ∧
      |deriv (deriv (F j.succ)) t+κ| ≤ θ)
    (hCut : ∀ j : Fin n, ∀ t ∈ Icc (a+(j.val:ℝ)*η) (a+((j.val:ℝ)+1)*η),
      |deriv (curvatureCutoff a η j.val) t| ≤ D₁ ∧
      |deriv (deriv (curvatureCutoff a η j.val)) t| ≤ D₂) :
    ∀ t ∈ Icc a (a+(n:ℝ)*η),
      |curvatureMeshGlue a η n F t-X t| ≤ ε ∧
      |deriv (deriv (curvatureMeshGlue a η n F)) t+κ| ≤
        D₂*(2*ε)+2*D₁*(4*ε/η+2*θ*η)+θ := by
  intro t ht
  obtain ⟨j,hj⟩ := exists_curvatureMesh_cell hη hn ht
  let ψ := fun t => 1-curvatureCutoff a η j.val t
  have hψ : ContDiff ℝ 2 ψ := contDiff_const.sub (contDiff_curvatureCutoff a η j.val)
  have hψ₀ : 0 ≤ ψ t := sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have hψ₁ : ψ t ≤ 1 := sub_le_self _ (Real.smoothTransition.nonneg _)
  have hLocal := curvatureMeshGlue_eventuallyEq_local hη n F j hj
  have hDer := hLocal.deriv.deriv_eq
  have hEq := hLocal.eq_of_nhds
  refine ⟨?_,?_⟩
  · rw [hEq]
    exact localCurvatureBlend_error hψ₀ hψ₁ (hValue j t hj).1 (hValue j t hj).2
  · rw [hDer]
    have hD1 : |deriv ψ t| ≤ D₁ := by
      have h := ((contDiff_curvatureCutoff a η j.val).differentiable (by norm_num) t).hasDerivAt.const_sub 1
      rw [show deriv ψ t = -deriv (curvatureCutoff a η j.val) t from h.deriv,abs_neg]
      exact (hCut j t hj).1
    have hD2 : |deriv (deriv ψ) t| ≤ D₂ := by
      have hψ' : deriv ψ = fun s => -deriv (curvatureCutoff a η j.val) s := by
        funext s
        exact (((contDiff_curvatureCutoff a η j.val).differentiable (by norm_num) s).hasDerivAt.const_sub 1).deriv
      rw [hψ']
      have hNeg := (((contDiff_curvatureCutoff a η j.val).differentiable_deriv_two t).hasDerivAt.neg).deriv
      exact (congrArg abs hNeg).le.trans (by simpa only [abs_neg] using (hCut j t hj).2)
    have hDiff (s : ℝ) (hs : s ∈ Icc (a+(j.val:ℝ)*η) (a+((j.val:ℝ)+1)*η)) :
        |F j.castSucc s-F j.succ s| ≤ 2*ε := by
      have H := (abs_sub (F j.castSucc s-X s) (F j.succ s-X s)).trans
        (add_le_add (hValue j s hs).1 (hValue j s hs).2)
      simpa only [sub_sub_sub_cancel_right,two_mul] using H
    have H := localCurvatureBlend_curvature_error hψ (hF j.castSucc) (hF j.succ)
      (show a+(j.val:ℝ)*η < a+((j.val:ℝ)+1)*η by linarith) hj
      hψ₀ hψ₁ hD1 hD2 hDiff (fun s hs => (hCurv j s hs).1) (fun s hs => (hCurv j s hs).2)
    have hWidth : a+((j.val:ℝ)+1)*η-(a+(j.val:ℝ)*η) = η := by ring
    simpa only [hWidth,show (2:ℝ)*(2*ε) = 4*ε by ring] using H

theorem curvatureMeshGlue_error_lt {a η ε : ℝ} (hη : 0 < η)
    {n : ℕ} (hn : 0 < n) (F : Fin (n+1) → ℝ → ℝ) (X : ℝ → ℝ)
    (hValue : ∀ j : Fin n, ∀ t ∈ Icc (a+(j.val:ℝ)*η) (a+((j.val:ℝ)+1)*η),
      |F j.castSucc t-X t| < ε ∧ |F j.succ t-X t| < ε) :
    ∀ t ∈ Icc a (a+(n:ℝ)*η), |curvatureMeshGlue a η n F t-X t| < ε := by
  intro t ht
  obtain ⟨j,hj⟩ := exists_curvatureMesh_cell hη hn ht
  rw [(curvatureMeshGlue_eventuallyEq_local hη n F j hj).eq_of_nhds]
  exact localCurvatureBlend_error_lt (sub_nonneg.mpr (Real.smoothTransition.le_one _))
    (sub_le_self _ (Real.smoothTransition.nonneg _)) (hValue j t hj).1 (hValue j t hj).2

end

end AggarwalHuang
