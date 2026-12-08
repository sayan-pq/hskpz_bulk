import AggarwalHuang.CircleVerticalGaussianIntegrals

/-!
# The full Gaussian pole integral for two separated positive saddles
-/

namespace AggarwalHuang

open Set Complex MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000

theorem integrable_circleVerticalGaussianPole_and_integral_le
    {N v c r α g : ℝ} (hN : 0<N) (hv : 0<v) (hr : (1/2:ℝ)≤r) (hrHi : r≤(3/2:ℝ))
    (hc : |c|≤2) (hα : α∈Ioo 0 Real.pi) (hg : 0<g) (hGap : g≤|c-r*Real.cos α|) :
    let μ := (volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)
    Integrable (circleVerticalGaussianPole N v c r α) (μ.prod volume) ∧
      (∫ p : ℝ×ℝ, circleVerticalGaussianPole N v c r α p ∂μ.prod volume)≤
        4096/(g*v*(r*Real.sin α))+432*N*Real.exp (-(N*g^2/8))+
          256*Real.pi*N*Real.exp (-(N*g^2/8))/(Real.sqrt N*v) := by
  intro μ
  let ν := (volume : Measure ℝ).restrict (Ioc (-2:ℝ) 2)
  let νc := (volume : Measure ℝ).restrict (Ioc (-2:ℝ) 2)ᶜ
  let A : Set (ℝ×ℝ) := {p | |r*Real.cos p.1-r*Real.cos α|≤g/2}
  let B : Set (ℝ×ℝ) := {p | g/2 < |r*Real.cos p.1-r*Real.cos α|}
  let F := A.indicator (circleVerticalGaussianPole N v c r α)
  let H := B.indicator (circleVerticalGaussianPole N v c r α)
  have hrP : 0<r := by linarith only [hr]
  have hrTwo : r≤2 := by linarith only [hrHi]
  obtain ⟨hFI,hFB⟩ := integrable_circleVerticalGaussianPole_near_and_integral_le hN hv hrP hrTwo hα hg hGap
  obtain ⟨hHCI,hHCB⟩ := integrable_circleVerticalGaussianPole_far_compact_and_integral_le hN.le hr hrTwo hc hg
  obtain ⟨hHTI,hHTB⟩ := integrable_circleVerticalGaussianPole_far_tail_and_integral_le hN hv hrP.le hrHi hg
  have hMeasure : μ.prod volume=μ.prod ν+μ.prod νc := by
    dsimp only [ν,νc]
    rw [←Measure.prod_add,Measure.restrict_add_restrict_compl measurableSet_Ioc]
  have hHI : Integrable H (μ.prod volume) := by
    rw [hMeasure]
    exact hHCI.add_measure hHTI
  have hHB : (∫ p : ℝ×ℝ, H p ∂μ.prod volume)≤432*N*Real.exp (-(N*g^2/8))+
      256*Real.pi*N*Real.exp (-(N*g^2/8))/(Real.sqrt N*v) := by
    rw [hMeasure,integral_add_measure hHCI hHTI]
    exact add_le_add hHCB hHTB
  have hSplit (p : ℝ×ℝ) : circleVerticalGaussianPole N v c r α p=F p+H p := by
    by_cases hp : |r*Real.cos p.1-r*Real.cos α|≤g/2
    · simp [F,H,A,B,hp,not_lt_of_ge hp]
    · simp [F,H,A,B,hp,lt_of_not_ge hp]
  have hJI : Integrable (circleVerticalGaussianPole N v c r α) (μ.prod volume) :=
    (hFI.add hHI).congr (ae_of_all _ fun p => (hSplit p).symm)
  refine ⟨hJI,?_⟩
  rw [integral_congr_ae (ae_of_all _ hSplit),integral_add hFI hHI]
  exact (add_le_add hFB hHB).trans_eq (by ring)

theorem mul_exp_neg_le_one (x : ℝ) : x*Real.exp (-x)≤1 := by
  have h : x≤Real.exp x := (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)).trans (Real.add_one_le_exp x)
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-x))
  rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at h'
  exact h'

theorem integral_circleVerticalGaussianPole_uniform_le
    {N v c r α g : ℝ} (hN : 1≤N) (hv : 0<v) (hvHi : v≤2)
    (hr : (1/2:ℝ)≤r) (hrHi : r≤(3/2:ℝ)) (hc : |c|≤2)
    (hα : α∈Ioo 0 Real.pi) (hg : 0<g) (hGap : g≤|c-r*Real.cos α|) :
    let μ := (volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)
    (∫ p : ℝ×ℝ, circleVerticalGaussianPole N v c r α p ∂μ.prod volume)≤
      (4096/g+30208/g^2)/(v*(r*Real.sin α)) := by
  intro μ
  have hNPos : 0<N := by linarith only [hN]
  have hB := (integrable_circleVerticalGaussianPole_and_integral_le hNPos hv hr hrHi hc hα hg hGap).2
  have hS : 0<Real.sqrt N := Real.sqrt_pos.mpr hNPos
  have hRoot : Real.sqrt N≤N := (Real.sqrt_le_iff).2 ⟨hNPos.le,by nlinarith only [hN]⟩
  have hExp : N*Real.exp (-(N*g^2/8))≤8/g^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hg)).2
    have h := mul_exp_neg_le_one (N*g^2/8)
    nlinarith only [h]
  have hRootExp : Real.sqrt N*Real.exp (-(N*g^2/8))≤8/g^2 :=
    (mul_le_mul_of_nonneg_right hRoot (Real.exp_nonneg _)).trans hExp
  have hw : 0<r*Real.sin α := mul_pos (by linarith only [hr]) (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2)
  have hwHi : r*Real.sin α≤2 := by
    have h := mul_le_mul_of_nonneg_left (Real.sin_le_one α) (show 0≤r by linarith only [hr])
    linarith only [h,hrHi]
  have hVProd : v*(r*Real.sin α)≤4 := (mul_le_mul hvHi hwHi hw.le (by norm_num)).trans_eq (by norm_num)
  have hCompact : 432*N*Real.exp (-(N*g^2/8))≤13824/(g^2*v*(r*Real.sin α)) := by
    calc
      _ ≤ 432*(8/g^2) := by nlinarith only [hExp]
      _ = 3456/g^2 := by ring
      _ ≤ _ := by
        apply (div_le_div_iff₀ (sq_pos_of_pos hg) (mul_pos (mul_pos (sq_pos_of_pos hg) hv) hw)).2
        have h := mul_le_mul_of_nonneg_left hVProd (show 0≤3456*g^2 by positivity)
        nlinarith only [h]
  have hTail : 256*Real.pi*N*Real.exp (-(N*g^2/8))/(Real.sqrt N*v)≤
      16384/(g^2*v*(r*Real.sin α)) := by
    have hNDiv : N/Real.sqrt N=Real.sqrt N :=
      (div_eq_iff hS.ne').2 (by nlinarith only [Real.sq_sqrt hNPos.le])
    calc
      _ = (256*Real.pi)*(N/Real.sqrt N)*Real.exp (-(N*g^2/8))/v := by ring
      _ = (256*Real.pi)*(Real.sqrt N*Real.exp (-(N*g^2/8)))/v := by rw [hNDiv]; ring
      _ ≤ (256*4)*(8/g^2)/v := by gcongr; exact Real.pi_lt_four.le
      _ = 8192/(g^2*v) := by ring
      _ ≤ _ := by
        apply (div_le_div_iff₀ (mul_pos (sq_pos_of_pos hg) hv)
          (mul_pos (mul_pos (sq_pos_of_pos hg) hv) hw)).2
        have h := mul_le_mul_of_nonneg_left hwHi (show 0≤8192*g^2*v by positivity)
        nlinarith only [h]
  apply hB.trans
  refine (add_le_add (add_le_add_right hCompact _) hTail).trans_eq ?_
  ring

end
end AggarwalHuang
