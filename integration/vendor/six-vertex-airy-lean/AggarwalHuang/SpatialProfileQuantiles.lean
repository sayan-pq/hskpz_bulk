import AggarwalHuang.SpatialProfileMesh
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Passing from approximate classical locations to a smooth spatial profile

A bound on the first derivative converts rank shifts in the rigidity
estimate to height errors. All fifty derivatives of the recentered
quantile are preserved under translation of the mass variable.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams Brownian Dyson LineEnsemble
open scoped Topology

noncomputable section

theorem spatialProfileClass_of_shifted_quantile {B : ℝ} {γ : ℝ → ℝ}
    (hγ : ContDiffOn ℝ (50 : ℕ∞) γ (Ioo (1/3:ℝ) 3))
    (hDeriv : ∀ k : ℕ, k ≤ 50 → ∀ x ∈ Icc (1:ℝ) 2,
      |iteratedDeriv k (fun y => γ y - γ 1) x| ≤ B) :
    spatialProfileClass B (fun u => γ (u+1)) := by
  let f (x : ℝ) := γ x - γ 1
  let D := Icc (0:ℝ) 1
  have hShift : MapsTo (fun u : ℝ => u+1) D (Ioo (1/3:ℝ) 3) := by
    intro u hu
    exact ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
  have hA : ContDiff ℝ (50:ℕ∞) (fun u : ℝ => u+1) :=
    contDiff_id.add contDiff_const
  have hSmooth : ContDiffOn ℝ (50:ℕ∞) (fun u => γ (u+1)) D :=
    hγ.comp hA.contDiffOn hShift
  refine ⟨hSmooth,?_⟩
  intro k hk u hu
  have hu' : u+1 ∈ Icc (1:ℝ) 2 := ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
  have hAt : ContDiffAt ℝ (50:ℕ∞) γ (u+1) := hγ.contDiffAt (isOpen_Ioo.mem_nhds (hShift hu))
  have hAt' : ContDiffAt ℝ (k:ℕ∞) (fun x => f (x+1)) u :=
    ((hAt.sub contDiffAt_const).comp u hA.contDiffAt).of_le (by exact_mod_cast hk)
  simp only [zero_add]
  change |iteratedDerivWithin k (fun x => f (x+1)) D u| ≤ B
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hAt' hu,
    iteratedDeriv_comp_add_const]
  exact hDeriv k hk _ hu'

theorem spatialProfileEvent_of_bracketed_quantiles {m : ℕ} {B w e δ : ℝ}
    {x y : Fin (m+1) → ℝ} {γ : ℝ → ℝ}
    (hγ : ContDiffOn ℝ (50 : ℕ∞) γ (Ioo (1/3:ℝ) 3))
    (hDeriv : ∀ k : ℕ, k ≤ 50 → ∀ z ∈ Icc (1:ℝ) 2,
      |iteratedDeriv k (fun r => γ r - γ 1) z| ≤ B)
    (hFirst : ∀ z ∈ Icc (1/2:ℝ) (5/2), |deriv γ z| ≤ B)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1/2)
    (hCouple : ∀ i, |x i-y i| ≤ δ)
    (hLeft : ∀ i, γ (1+((i.val:ℝ)+1)/((m:ℝ)+1)+w)-e ≤ y i)
    (hRight : ∀ i, y i ≤ γ (1+((i.val:ℝ)+1)/((m:ℝ)+1)-w)+e) :
    x ∈ spatialProfileEvent m B (B*w+e+δ) := by
  apply spatialProfileEvent_of_witness (spatialProfileClass_of_shifted_quantile hγ hDeriv)
  intro i
  let r := 1+((i.val:ℝ)+1)/((m:ℝ)+1)
  have hr₀ : 1 ≤ r := le_add_of_nonneg_right (by positivity)
  have hm : 0 < (m:ℝ)+1 := by positivity
  have hi : (i.val:ℝ)+1 ≤ (m:ℝ)+1 := by exact_mod_cast i.isLt
  have hr₁ : r ≤ 2 := by
    have h := (div_le_one hm).mpr hi
    dsimp only [r]
    linarith only [h]
  let I := Icc (1/2:ℝ) (5/2)
  have hI (z : ℝ) (hz : z ∈ I) : DifferentiableAt ℝ γ z := by
    have ho : z ∈ Ioo (1/3:ℝ) 3 := ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
    exact (hγ.contDiffAt (isOpen_Ioo.mem_nhds ho)).differentiableAt (by norm_num)
  have hr : r ∈ I := ⟨by linarith only [hr₀],by linarith only [hr₁]⟩
  have hrp : r+w ∈ I := ⟨by linarith only [hr₀,hw₀],by linarith only [hr₁,hw₁]⟩
  have hrm : r-w ∈ I := ⟨by linarith only [hr₀,hw₁],by linarith only [hr₁,hw₀]⟩
  have hLip (z : ℝ) (hz : z ∈ I) : |γ z-γ r| ≤ B*|z-r| := by
    simpa only [Real.norm_eq_abs] using (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
      hI (fun z hz => by simpa only [Real.norm_eq_abs] using hFirst z hz) hr hz
  have hp := hLip (r+w) hrp
  have hq := hLip (r-w) hrm
  rw [show r+w-r = w by ring,abs_of_nonneg hw₀] at hp
  rw [show r-w-r = -w by ring,abs_neg,abs_of_nonneg hw₀] at hq
  have hh := abs_le.mp (hCouple i)
  have h₁ : γ (r+w)-e ≤ y i := hLeft i
  have h₂ : y i ≤ γ (r-w)+e := hRight i
  have hEval : (((i.val:ℝ)+1)/((m:ℝ)+1))+1 = r := by dsimp only [r]; ring
  rw [hEval,abs_le]
  exact ⟨by linarith only [(abs_le.mp hp).1,hh.1,h₁],by linarith only [(abs_le.mp hq).2,hh.2,h₂]⟩

theorem eventually_rankBracket_error_le_spatialTolerance (B H D : ℝ) :
    ∀ᶠ m : ℕ in atTop,
      B*((H*Real.log ((m:ℝ)+1))^6/((m:ℝ)+1)) + D/((m:ℝ)+1)^2 ≤
        spatialProfileTolerance (m+1)/2 := by
  have hN : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hL := (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop (max 1 (4*B*H^6))
  filter_upwards [hN.eventually_ge_atTop (4*D),hL] with m hm hL
  let n := (m:ℝ)+1
  have hn : 0 < n := by dsimp only [n]; positivity
  have hl₁ : 1 ≤ Real.log n := (le_max_left _ _).trans hL
  have hl₂ : 4*B*H^6 ≤ Real.log n := (le_max_right _ _).trans hL
  have hPower : 1 ≤ Real.log n ^ 7 := one_le_pow₀ hl₁
  have hFirst : B*((H*Real.log n)^6/n) ≤ (Real.log n)^7/(4*n) := by
    rw [mul_pow]
    apply (le_div_iff₀ (by positivity : 0 < 4*n)).mpr
    calc
      _ = (4*B*H^6)*Real.log n^6 := by field_simp [hn.ne']
      _ ≤ Real.log n*Real.log n^6 := mul_le_mul_of_nonneg_right hl₂ (by positivity)
      _ = _ := by ring
  have hSecond : D/n^2 ≤ (Real.log n)^7/(4*n) := by
    apply (le_div_iff₀ (by positivity : 0 < 4*n)).mpr
    calc
      _ = 4*D/n := by field_simp [hn.ne']
      _ ≤ 1 := (div_le_one hn).mpr hm
      _ ≤ _ := hPower
  have he : ((Real.log n)^7/(4*n)) + ((Real.log n)^7/(4*n)) = n⁻¹*Real.log n^7/2 := by
    field_simp [hn.ne']
    <;> ring
  simpa only [spatialProfileTolerance,Nat.cast_add,Nat.cast_one,n] using
    (add_le_add hFirst hSecond).trans_eq he

end

end AggarwalHuang
