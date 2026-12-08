import AggarwalHuang.DysonPhaseAscentEnds
import Mathlib.Order.Interval.Set.Infinite

/-!
# Endpoints of bounded continuous curves whose image tends to zero

For a continuous function with finitely many zeros, a bounded continuous
curve whose image tends to zero converges to one zero. A small sphere
around a cluster point has positive image norm. Connected parameter
intervals prevent the curve from crossing that sphere on a late tail.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem exists_tendsto_zero_of_bounded_curve_image_zero
    (F : ℂ → ℂ) (hF : Continuous F) (hFinite : {z : ℂ | F z=0}.Finite)
    (W : C(Ioi (0:ℝ),ℂ)) (hBound : Bornology.IsBounded (Set.range W))
    (hImage : Tendsto (fun q => F (W q)) atTop (𝓝 0)) :
    ∃ z : ℂ,F z=0 ∧ Tendsto W atTop (𝓝 z) := by
  obtain ⟨R,hR⟩ := hBound.exists_norm_le
  have hIn : ∀ q,W q ∈ Metric.closedBall (0:ℂ) R := by
    intro q
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hR (W q) (mem_range_self q)
  have hMap : Filter.map W (atTop : Filter (Ioi (0:ℝ))) ≤ 𝓟 (Metric.closedBall (0:ℂ) R) := by
    rw [le_principal_iff]
    change ∀ᶠ q in (atTop : Filter (Ioi (0:ℝ))),W q ∈ Metric.closedBall (0:ℂ) R
    exact Eventually.of_forall hIn
  obtain ⟨z,-,hCluster⟩ := (isCompact_closedBall (0:ℂ) R).exists_mapClusterPt hMap
  have hZero : F z=0 := by
    haveI : NeBot (𝓝 z ⊓ Filter.map W atTop) := hCluster
    have hMapped : Tendsto F (Filter.map W atTop) (𝓝 0) := by
      change Filter.map F (Filter.map W atTop) ≤ 𝓝 0
      rw [Filter.map_map]
      exact hImage
    exact tendsto_nhds_unique (l := 𝓝 z ⊓ Filter.map W atTop)
      (hF.continuousAt.tendsto.mono_left inf_le_left) (hMapped.mono_left inf_le_right)
  refine ⟨z,hZero,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have hD : ((fun a : ℂ => dist a z) '' {a : ℂ | F a=0}).Finite := hFinite.image _
  obtain ⟨r,hr,hNo⟩ := (Set.Ioo_infinite hε).exists_notMem_finite hD
  have hPositive (a : ℂ) (ha : a ∈ Metric.sphere z r) : 0 < ‖F a‖ := by
    apply norm_pos_iff.mpr
    intro hFa
    exact hNo ⟨a,hFa,Metric.mem_sphere.mp ha⟩
  obtain ⟨δ,hδ,hLower⟩ := (isCompact_sphere z r).exists_forall_le'
    hF.norm.continuousOn hPositive
  have hSmall : ∀ᶠ q in atTop,‖F (W q)‖ < δ := by
    simpa only [dist_zero_right] using Metric.tendsto_nhds.mp hImage δ hδ
  obtain ⟨A,hA⟩ := eventually_atTop.mp hSmall
  obtain ⟨q₀,hNear,hqA⟩ := ((hCluster.frequently (Metric.ball_mem_nhds z hr.1)).and_eventually
    (eventually_ge_atTop A)).exists
  have hStart : dist (W q₀) z < r := Metric.mem_ball.mp hNear
  let g := fun a : ℝ => if ha : 0 < a then dist (W ⟨a,ha⟩) z else 0
  have hG (q : Ioi (0:ℝ)) : g q.val=dist (W q) z := dif_pos q.prop
  have hGCont : ContinuousOn g (Ioi (0:ℝ)) := by
    rw [continuousOn_iff_continuous_restrict]
    change Continuous (fun q : Ioi (0:ℝ) => g q.val)
    exact (W.continuous.dist continuous_const).congr (fun q => (hG q).symm)
  have hInside (q : Ioi (0:ℝ)) (hq : q₀ ≤ q) : dist (W q) z < r := by
    by_contra hNot
    have hCont : ContinuousOn g (Icc q₀.val q.val) :=
      hGCont.mono (fun {_} ha => mem_Ioi.mpr (q₀.prop.trans_le ha.1))
    obtain ⟨a,ha,hAt⟩ := intermediate_value_Icc (show q₀.val ≤ q.val from hq) hCont
      (show r ∈ Icc (g q₀.val) (g q.val) from by rw [hG,hG]; exact ⟨hStart.le,le_of_not_gt hNot⟩)
    let a' : Ioi (0:ℝ) := ⟨a,mem_Ioi.mpr (q₀.prop.trans_le ha.1)⟩
    have hSphere : W a' ∈ Metric.sphere z r := by
      rw [Metric.mem_sphere,←hG a']
      exact hAt
    exact (not_le_of_gt (hA a' (hqA.trans ha.1))) (hLower (W a') hSphere)
  exact (eventually_ge_atTop q₀).mono fun q hq => (hInside q hq).trans hr.2

end
end AggarwalHuang
