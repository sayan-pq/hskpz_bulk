import AggarwalHuang.SmallSupportDysonDensityBounds
import AggarwalHuang.SquareRootQuantileGaps
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.ProjIcc

/-!
# The upper-half density associated to the finite Dyson height graph
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped Interval

noncomputable section

/-- The variance-one finite Dyson height graph defines a continuous
observation density. On the part of the graph above `-3/4`, it has
two-sided square-root bounds and contains more than half the mass. -/
theorem exists_smallSupport_dysonDensity_of_heightGraph {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i| ≤ (1/100:ℝ)) {a b : ℝ} {v : ℝ → ℝ}
    (ha : a ≤ -(99/100:ℝ)) (hb : b ∈ Icc (99/100:ℝ) (101/100:ℝ))
    (hv : Continuous v) (hvb : v b=0)
    (hMid : ∀ u ∈ Ioo a b, 0 < v u ∧ dysonHeightMass x u (v u) = criticalCount m)
    (hB : dysonHeightMass x b 0=criticalCount m) :
    let ξ (u : ℝ) := dysonGraphEdge (criticalCount m)⁻¹ x u (v u)
    let L := ξ (-(3/4:ℝ))
    let E := ξ b
    ∃ f : ℝ → ℝ, Continuous f ∧
      (∀ u ∈ Icc (-(3/4:ℝ)) b, f (ξ u) = v u/Real.pi) ∧
      (∀ y ∈ Icc L E, 1/(Real.sqrt 30*Real.pi)*Real.sqrt (E-y) ≤ f y ∧
        f y ≤ (Real.sqrt 3/Real.pi)*Real.sqrt (E-y)) ∧
      1/2 < ∫ y in L..E, f y := by
  classical
  intro ξ L E
  let l : ℝ := -(3/4:ℝ)
  let J := Icc l b
  have hlb : l < b := by unfold l; linarith [hb.1]
  have hX (u : ℝ) (hu : u ∈ J) : |u| ≤ 2 :=
    abs_le.mpr ⟨by have := hu.1; unfold l at this; linarith,by linarith [hu.2,hb.2]⟩
  have hGraph (u : ℝ) (hu : u ∈ J) :
      0 ≤ v u ∧ dysonHeightMass x u (v u) = criticalCount m ∧
        ∀ i, 0 < dysonDistanceSq (u-x i) (v u) := by
    rcases hu.2.eq_or_lt with rfl | h
    · simp only [hvb,le_refl,hB,true_and]
      intro i
      have hp : 0 < u-x i := by linarith [hb.1,(abs_le.mp (hx i)).2]
      exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hp) (sq_nonneg _)
    · have hu' : u ∈ Ioo a b := ⟨by have := hu.1; unfold l at this; linarith,h⟩
      obtain ⟨hP,hM⟩ := hMid u hu'
      exact ⟨hP.le,hM,fun i => add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hP)⟩
  have hDiff {u w : ℝ} (hu : u ∈ J) (hw : w ∈ J) (huw : u ≤ w) :
      (19/10:ℝ)*(w-u) ≤ ξ w-ξ u ∧ ξ w-ξ u ≤ (21/10:ℝ)*(w-u) :=
    smallSupport_dysonGraphEdge_sub_bounds hx (hX u hu) (hX w hw) huw (hGraph u hu).2.2
      (hGraph w hw).2.2 (hGraph u hu).2.1 (hGraph w hw).2.1
  have hMono : StrictMonoOn ξ J := by
    intro u hu w hw huw
    have h := (hDiff hu hw huw.le).1
    exact sub_pos.mp ((mul_pos (by norm_num : (0:ℝ) < 19/10) (sub_pos.mpr huw)).trans_le h)
  have hCont : ContinuousOn ξ J := by
    unfold ξ dysonGraphEdge dysonHeightFirst
    apply continuousOn_id.add
    apply continuousOn_const.mul
    refine continuousOn_finsetSum Finset.univ (f := fun i u =>
      (u - x i) / dysonDistanceSq (u - x i) (v u)) ?_
    intro i _
    refine (continuousOn_id.sub continuousOn_const).div ?_ (fun u hu => ((hGraph u hu).2.2 i).ne')
    exact (((continuousOn_id.sub continuousOn_const).pow 2).add (hv.continuousOn.pow 2))
  have hlJ : l ∈ J := ⟨le_rfl,hlb.le⟩
  have hbJ : b ∈ J := ⟨hlb.le,le_rfl⟩
  have hLE : L ≤ E := (hMono hlJ hbJ hlb).le
  have hSurj (y : ℝ) (hy : y ∈ Icc L E) : ∃ u ∈ J, ξ u=y :=
    intermediate_value_Icc hlb.le hCont hy
  let g (y : Icc L E) := (hSurj y y.property).choose
  have hg (y : Icc L E) : g y ∈ J ∧ ξ (g y)=y := (hSurj y y.property).choose_spec
  have hLipschitz : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun y z => by
    change dist (g y) (g z) ≤ (1:ℝ)*dist (y:ℝ) (z:ℝ)
    rw [Real.dist_eq,Real.dist_eq,one_mul,← (hg y).2,← (hg z).2]
    rcases le_total (g y) (g z) with hyz | hzy
    · rw [abs_sub_comm (g y),abs_sub_comm (ξ (g y)),abs_of_nonneg (sub_nonneg.mpr hyz),
        abs_of_nonneg (sub_nonneg.mpr (hMono.monotoneOn (hg y).1 (hg z).1 hyz))]
      linarith only [(hDiff (hg y).1 (hg z).1 hyz).1,hyz]
    · rw [abs_of_nonneg (sub_nonneg.mpr hzy),
        abs_of_nonneg (sub_nonneg.mpr (hMono.monotoneOn (hg z).1 (hg y).1 hzy))]
      linarith only [(hDiff (hg z).1 (hg y).1 hzy).1,hzy]
  let f (y : ℝ) := v (g (Set.projIcc L E hLE y))/Real.pi
  have hf : Continuous f := (hv.comp (hLipschitz.continuous.comp continuous_projIcc)).div_const _
  have hMap {u : ℝ} (hu : u ∈ J) : ξ u ∈ Icc L E :=
    ⟨hMono.monotoneOn hlJ hu hu.1,hMono.monotoneOn hu hbJ hu.2⟩
  have hF (u : ℝ) (hu : u ∈ J) : f (ξ u) = v u/Real.pi := by
    have hEq : g ⟨ξ u,hMap hu⟩ = u :=
      hMono.injOn (hg ⟨ξ u,hMap hu⟩).1 hu (hg ⟨ξ u,hMap hu⟩).2
    unfold f
    rw [Set.projIcc_of_mem hLE (hMap hu),hEq]
  refine ⟨f,hf,hF,?_ ,?_⟩
  · intro y hy
    obtain ⟨u,hu,rfl⟩ := hSurj y hy
    have hSq := smallSupport_dysonHeightSq_bounds hx hb hu (hGraph u hu).2.2 (hGraph u hu).2.1 hB
    change (dysonGraphEdge (criticalCount m)⁻¹ x b 0-ξ u)/30 ≤ (v u)^2 ∧
      (v u)^2 ≤ 3*(dysonGraphEdge (criticalCount m)⁻¹ x b 0-ξ u) at hSq
    have hE : E = dysonGraphEdge (criticalCount m)⁻¹ x b 0 := by dsimp [E,ξ]; rw [hvb]
    rw [← hE] at hSq
    have hNon : 0 ≤ v u := (hGraph u hu).1
    have hGap : 0 ≤ E-ξ u := sub_nonneg.mpr (hMap hu).2
    have hLo := Real.sqrt_le_sqrt hSq.1
    have hHi := Real.sqrt_le_sqrt hSq.2
    rw [Real.sqrt_div hGap,Real.sqrt_sq hNon] at hLo
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_sq hNon] at hHi
    rw [hF u hu]
    refine ⟨(div_le_div_of_nonneg_right hLo Real.pi_pos.le).trans_eq' ?_,
      (div_le_div_of_nonneg_right hHi Real.pi_pos.le).trans_eq ?_⟩
    · have hS : Real.sqrt 30 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hS,Real.pi_ne_zero]
    · ring
  · let p : ℝ := -(7/10:ℝ)
    let q : ℝ := 7/10
    have hp : p ∈ J := ⟨by norm_num [p,l],by unfold p; linarith [hb.1]⟩
    have hq : q ∈ J := ⟨by norm_num [q,l],by unfold q; linarith [hb.1]⟩
    have hpq : p < q := by norm_num [p,q]
    have hPQ : ξ p ≤ ξ q := (hMono hp hq hpq).le
    have hWidth : (133/50:ℝ) ≤ ξ q-ξ p := by
      have h := (hDiff hp hq hpq.le).1
      dsimp only [p,q] at h
      linarith only [h]
    have hDensity (y : ℝ) (hy : y ∈ Icc (ξ p) (ξ q)) : (3/5:ℝ)/Real.pi ≤ f y := by
      have hy' : y ∈ Icc L E := ⟨(hMap hp).1.trans hy.1,hy.2.trans (hMap hq).2⟩
      obtain ⟨u,hu,rfl⟩ := hSurj y hy'
      have hPU : p ≤ u := by
        by_contra! h
        exact hy.1.not_gt (hMono hu hp h)
      have hUQ : u ≤ q := by
        by_contra! h
        exact hy.2.not_gt (hMono hq hu h)
      have hUX : |u-x 0| ≤ (71/100:ℝ) := (abs_sub _ _).trans (by
        have hU : |u| ≤ (7/10:ℝ) := abs_le.mpr ⟨hPU,hUQ⟩
        linarith only [hU,hx 0])
      have hSq : (u-x 0)^2 ≤ (71/100:ℝ)^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hUX 2
      have hD := (smallSupport_dysonDistanceSq_bounds hx (hX u hu) (hGraph u hu).2.2
        (hGraph u hu).2.1 0).1
      change (9/10:ℝ) ≤ (u-x 0)^2+(v u)^2 at hD
      have hV : (3/5:ℝ) ≤ v u := by
        have hS := Real.sqrt_le_sqrt (show (3/5:ℝ)^2 ≤ (v u)^2 by linarith only [hSq,hD])
        rwa [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3/5),Real.sqrt_sq (hGraph u hu).1] at hS
      rw [hF u hu]
      exact div_le_div_of_nonneg_right hV Real.pi_pos.le
    have hSub : (ξ q-ξ p)*((3/5:ℝ)/Real.pi) ≤ ∫ y in ξ p..ξ q, f y := by
      have h := intervalIntegral.integral_mono_on hPQ
        (continuous_const.intervalIntegrable (μ := volume) (ξ p) (ξ q))
        (hf.intervalIntegrable (μ := volume) (ξ p) (ξ q)) (fun y hy => hDensity y hy)
      rw [intervalIntegral.integral_const,smul_eq_mul] at h
      exact h
    have hNon (y : ℝ) (hy : y ∈ Icc L E) : 0 ≤ f y := by
      obtain ⟨u,hu,rfl⟩ := hSurj y hy
      rw [hF u hu]
      exact div_nonneg (hGraph u hu).1 Real.pi_pos.le
    have hAll := intervalIntegral.integral_mono_interval (μ := volume) (hMap hp).1 hPQ (hMap hq).2
      (by
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := L) (b := E))] with y hy
        exact hNon y ⟨hy.1.le,hy.2⟩)
      (hf.intervalIntegrable (μ := volume) L E)
    have hMass : (1/2:ℝ) < (ξ q-ξ p)*((3/5:ℝ)/Real.pi) := by
      rw [← mul_div_assoc,lt_div_iff₀ Real.pi_pos]
      linarith only [Real.pi_lt_d2,hWidth]
    exact hMass.trans_le (hSub.trans hAll)

end
end AggarwalHuang
