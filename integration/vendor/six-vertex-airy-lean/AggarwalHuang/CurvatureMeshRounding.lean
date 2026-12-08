import AggarwalHuang.CurvatureGluingBudgets

/-!
# Fitting the local curvature mesh to the observation interval
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

theorem curvatureMeshScale_pos (n : ℕ) : 0 < curvatureMeshScale n := Real.exp_pos _

theorem tendsto_curvatureMeshScale :
    Tendsto curvatureMeshScale atTop (𝓝 0) := by
  have H := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hS : Tendsto (fun n : ℕ => Real.sqrt (Real.log (n:ℝ))) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_def] using H
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hS)

def curvatureMeshCount (A : ℝ) (n : ℕ) : ℕ := ⌈A/curvatureMeshScale n⌉₊

def curvatureMeshWidth (A : ℝ) (n : ℕ) : ℝ := A/(curvatureMeshCount A n:ℝ)

theorem curvatureMeshWidth_bounds {A : ℝ} (hA : 0 < A) (n : ℕ)
    (hSmall : curvatureMeshScale n ≤ A) :
    0 < curvatureMeshCount A n ∧
      curvatureMeshScale n/2 ≤ curvatureMeshWidth A n ∧
      curvatureMeshWidth A n ≤ curvatureMeshScale n := by
  let η := curvatureMeshScale n
  let M := curvatureMeshCount A n
  have hη : 0 < η := curvatureMeshScale_pos n
  have hRatio : 1 ≤ A/η := (le_div_iff₀ hη).mpr (by simpa using hSmall)
  have hM : 0 < M := by
    have H : 0 < (M:ℝ) := (zero_lt_one.trans_le hRatio).trans_le (Nat.le_ceil _)
    exact_mod_cast H
  have hM₀ : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  have hCeil : (M:ℝ) ≤ A/η+1 := (Nat.ceil_lt_add_one (div_nonneg hA.le hη.le)).le
  have hUpper : A/η ≤ (M:ℝ) := Nat.le_ceil _
  refine ⟨hM,?_,?_⟩
  · change η/2 ≤ A/(M:ℝ)
    apply (le_div_iff₀ hM₀).mpr
    have hTwice : (M:ℝ) ≤ 2*(A/η) := by linarith only [hCeil,hRatio]
    have hProd := mul_le_mul_of_nonneg_left hTwice hη.le
    rw [show η*(2*(A/η)) = 2*A by field_simp [hη.ne']] at hProd
    nlinarith only [hProd]
  · change A/(M:ℝ) ≤ η
    apply (div_le_iff₀ hM₀).mpr
    simpa only [mul_comm] using (div_le_iff₀ hη).mp hUpper

theorem curvatureMeshWidth_pos {A : ℝ} (hA : 0 < A) (n : ℕ) :
    0 < curvatureMeshWidth A n := by
  have hRatio : 0 < A/curvatureMeshScale n := div_pos hA (curvatureMeshScale_pos n)
  have hM : 0 < (curvatureMeshCount A n:ℝ) := hRatio.trans_le (Nat.le_ceil _)
  exact div_pos hA hM

theorem curvatureMeshWidth_total {A : ℝ} (hA : 0 < A) (n : ℕ) :
    (curvatureMeshCount A n:ℝ)*curvatureMeshWidth A n = A := by
  have hRatio : 0 < A/curvatureMeshScale n := div_pos hA (curvatureMeshScale_pos n)
  have hM : 0 < (curvatureMeshCount A n:ℝ) := hRatio.trans_le (Nat.le_ceil _)
  exact mul_div_cancel₀ A hM.ne'

theorem curvatureMeshCenter_mem {A : ℝ} (hA : 0 < A) (n : ℕ)
    (i : Fin (curvatureMeshCount A n+1)) :
    -A/2+(i.val:ℝ)*curvatureMeshWidth A n ∈ Icc (-A/2) (A/2) := by
  have hPos := curvatureMeshWidth_pos hA n
  have hI : (i.val:ℝ) ≤ (curvatureMeshCount A n:ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  have hMult := mul_le_mul_of_nonneg_right hI hPos.le
  rw [curvatureMeshWidth_total hA n] at hMult
  exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hPos.le),by linarith only [hMult]⟩

theorem exists_global_curvatureApproximation_of_mesh :
    ∃ δ₀ > 0, ∀ A > 0, ∀ δ ∈ Ioo (0:ℝ) δ₀, ∀ᶠ n : ℕ in atTop,
      ∀ X : ℝ → ℝ,
        (∀ i : Fin (curvatureMeshCount A n+1), ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧
          (∀ s ∈ Icc (-A/2) (A/2),
            |s-(-A/2+(i.val:ℝ)*curvatureMeshWidth A n)| ≤ curvatureMeshScale n →
            |f s-X s| < (n:ℝ)^(-(13/15:ℝ)) ∧
            |deriv (deriv f) s+Real.sqrt 2| ≤
              δ^(1/6:ℝ)+(Real.log (n:ℝ))^(-(1/3:ℝ)))) →
        ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧
          ∀ s ∈ Icc (-A/2) (A/2),
            |g s-X s| < (n:ℝ)^(-(13/15:ℝ)) ∧
            |deriv (deriv g) s+Real.sqrt 2| ≤
              δ^(1/8:ℝ)+(Real.log (n:ℝ))^(-(1/4:ℝ)) := by
  classical
  obtain ⟨C,hC,hGlue⟩ := exists_curvatureMeshGlue_uniform_constant
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨δ₀,hδ₀,hBudget⟩ := exists_curvatureGluing_budget (mul_pos (by norm_num : (0:ℝ)<4) hC₀)
  refine ⟨δ₀,hδ₀,fun A hA δ hδ => ?_⟩
  filter_upwards [(tendsto_curvatureMeshScale.eventually_lt_const hA),hBudget δ hδ,
    eventually_ge_atTop 1] with n hn hB hnOne
  intro X hLocal
  let M := curvatureMeshCount A n
  let Δ := curvatureMeshWidth A n
  have hBounds := curvatureMeshWidth_bounds hA n hn.le
  have hM : 0 < M := hBounds.1
  have hΔ : 0 < Δ := curvatureMeshWidth_pos hA n
  let s₀ (i : Fin (M+1)) := -A/2+(i.val:ℝ)*Δ
  choose F hF hApprox using hLocal
  have hInterval : -A/2+(M:ℝ)*Δ = A/2 := by rw [curvatureMeshWidth_total hA n]; ring
  have hCell (j : Fin M) (s : ℝ)
      (hs : s ∈ Icc (-A/2+(j.val:ℝ)*Δ) (-A/2+((j.val:ℝ)+1)*Δ)) :
      s ∈ Icc (-A/2) (A/2) ∧
        |s-s₀ j.castSucc| ≤ curvatureMeshScale n ∧
        |s-s₀ j.succ| ≤ curvatureMeshScale n := by
    have hRank : (j.val:ℝ)+1 ≤ (M:ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    have hTop := mul_le_mul_of_nonneg_right hRank hΔ.le
    have hTime : s ∈ Icc (-A/2) (A/2) := by
      constructor
      · exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hΔ.le)).trans hs.1
      · rw [← hInterval]
        linarith only [hs.2,hTop]
    refine ⟨hTime,?_,?_⟩
    · change |s-(-A/2+(j.val:ℝ)*Δ)| ≤ _
      rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith only [hs.2,hBounds.2.2]
    · change |s-(-A/2+((j.val+1:ℕ):ℝ)*Δ)| ≤ _
      rw [Nat.cast_add,Nat.cast_one,abs_of_nonpos (sub_nonpos.mpr hs.2)]
      linarith only [hs.1,hBounds.2.2]
  let ε := (n:ℝ)^(-(13/15:ℝ))
  let θ := δ^(1/6:ℝ)+(Real.log (n:ℝ))^(-(1/3:ℝ))
  have hValues (j : Fin M) (s : ℝ)
      (hs : s ∈ Icc (-A/2+(j.val:ℝ)*Δ) (-A/2+((j.val:ℝ)+1)*Δ)) :
      |F j.castSucc s-X s| < ε ∧ |F j.succ s-X s| < ε := by
    have H := hCell j s hs
    exact ⟨(hApprox _ s H.1 H.2.1).1,(hApprox _ s H.1 H.2.2).1⟩
  have hCurv (j : Fin M) (s : ℝ)
      (hs : s ∈ Icc (-A/2+(j.val:ℝ)*Δ) (-A/2+((j.val:ℝ)+1)*Δ)) :
      |deriv (deriv (F j.castSucc)) s+Real.sqrt 2| ≤ θ ∧
      |deriv (deriv (F j.succ)) s+Real.sqrt 2| ≤ θ := by
    have H := hCell j s hs
    exact ⟨(hApprox _ s H.1 H.2.1).2,(hApprox _ s H.1 H.2.2).2⟩
  let g := curvatureMeshGlue (-A/2) Δ M F
  refine ⟨g,contDiff_curvatureMeshGlue _ _ _ _ hF,fun s hs => ?_⟩
  have hTime : s ∈ Icc (-A/2) (-A/2+(M:ℝ)*Δ) := by rwa [hInterval]
  refine ⟨curvatureMeshGlue_error_lt hΔ hM F X hValues s hTime,?_⟩
  have H := (hGlue (-A/2) Δ ε θ (Real.sqrt 2) hΔ M hM F X hF
    (fun j s hs => ⟨(hValues j s hs).1.le,(hValues j s hs).2.le⟩) hCurv s hTime).2
  have hEps : ε/Δ^2 ≤ 4*(ε/curvatureMeshScale n^2) := by
    have hSq : curvatureMeshScale n^2 ≤ 4*Δ^2 := by
      nlinarith only [hBounds.2.1,sq_nonneg (curvatureMeshScale n/2),
        sq_nonneg Δ,curvatureMeshScale_pos n,hΔ]
    apply (div_le_iff₀ (sq_pos_of_pos hΔ)).mpr
    have H := mul_le_mul_of_nonneg_left hSq
      (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (-(13/15:ℝ))) (sq_nonneg (curvatureMeshScale n)))
    have hE : ε/curvatureMeshScale n^2*curvatureMeshScale n^2 = ε :=
      div_mul_cancel₀ _ (pow_ne_zero 2 (curvatureMeshScale_pos n).ne')
    rw [hE] at H
    nlinarith only [H]
  have hθ : 0 ≤ θ := add_nonneg (Real.rpow_nonneg hδ.1.le _)
    (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hnOne)) _)
  refine H.trans ((mul_le_mul_of_nonneg_left (add_le_add hEps le_rfl) hC₀.le).trans ?_)
  have hB' : (4*C)*(ε/curvatureMeshScale n^2+θ) ≤
      δ^(1/8:ℝ)+(Real.log (n:ℝ))^(-(1/4:ℝ)) := hB
  nlinarith only [hB',mul_nonneg hC₀.le hθ]

end

end AggarwalHuang
