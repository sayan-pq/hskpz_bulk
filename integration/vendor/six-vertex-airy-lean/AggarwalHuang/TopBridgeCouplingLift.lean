import AggarwalHuang.TopBridgeICEKernel

/-!
# Reattaching coupled top bridges to their respective exteriors
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

def finiteBridgeNearOrder (n r : ℕ) (e : ℝ) : Set (BridgeFamily n × BridgeFamily n) :=
  {p | ∀ i : Fin n, i.val < r → ∀ t : UnitTime, p.1 i t-e ≤ p.2 i t}

theorem isClosed_finiteBridgeNearOrder (n r : ℕ) (e : ℝ) :
    IsClosed (finiteBridgeNearOrder n r e) := by
  unfold finiteBridgeNearOrder
  simp only [setOf_forall]
  repeat' apply isClosed_iInter; intro _
  exact isClosed_le (by fun_prop) (by fun_prop)

theorem finiteBridgeNearOrder_mono {n r r' : ℕ} {e e' : ℝ}
    (hr : r ≤ r') (he : e' ≤ e) :
    finiteBridgeNearOrder n r' e' ⊆ finiteBridgeNearOrder n r e := by
  intro p hp i hi t
  exact (sub_le_sub_left he _).trans (hp i (hi.trans_le hr) t)

theorem finiteBridgeNearOrder_of_full_rank {n r : ℕ} (hr : n ≤ r) (e : ℝ) :
    finiteBridgeNearOrder n r e = finiteBridgeNearOrder n n e := by
  ext p
  constructor
  · intro hp i hi t
    exact hp i (i.isLt.trans_le hr) t
  · intro hp i hi t
    exact hp i i.isLt t

/-- The discrepancy relation on a retained top prefix depends only on
the resampled curves. -/
theorem reattachTopBridge_nearOrder_iff {m n r : ℕ} (h : m+1 < n) (hr : r ≤ m+1)
    (p q : BridgeFamily n) (z w : Block m) (e : ℝ) :
    (replaceBridgeSubset (topBridgePick h) p z,replaceBridgeSubset (topBridgePick h) q w) ∈
      finiteBridgeNearOrder n r e ↔ (z,w) ∈ finiteBridgeNearOrder (m+1) r e := by
  constructor
  · intro hz i hi t
    have h' := hz (topBridgePick h i) hi t
    simpa only [replaceBridgeSubset_at_pick] using h'
  · intro hz i hi t
    have hi' : i.val < m+1 := hi.trans_le hr
    let j : Fin (m+1) := ⟨i.val,hi'⟩
    have hEq : i=topBridgePick h j := Fin.ext rfl
    simpa only [hEq,replaceBridgeSubset_at_pick] using hz j hi t

/-- Attach the respective fixed exterior to each member of a coupling.
The marginal laws and the entire probability of the retained-prefix
discrepancy event are preserved. -/
theorem exists_reattachedTopBridge_coupling {m n r : ℕ} (h : m+1 < n) (hr : r ≤ m+1)
    (p q : BridgeFamily n) (e : ℝ)
    (ξ : ProbabilityMeasure (Block m × Block m))
    {μ ν : Measure (Block m)} (hL : ξ.toMeasure.fst=μ) (hR : ξ.toMeasure.snd=ν) :
    ∃ π : ProbabilityMeasure (BridgeFamily n × BridgeFamily n),
      π.toMeasure.fst=μ.map (replaceBridgeSubset (topBridgePick h) p) ∧
      π.toMeasure.snd=ν.map (replaceBridgeSubset (topBridgePick h) q) ∧
      π.toMeasure (finiteBridgeNearOrder n r e)ᶜ =
        ξ.toMeasure (finiteBridgeNearOrder (m+1) r e)ᶜ := by
  let f := replaceBridgeSubset (topBridgePick h) p
  let g := replaceBridgeSubset (topBridgePick h) q
  have hf : Measurable f := (measurable_replaceBridgeSubset _).comp (measurable_const.prodMk measurable_id)
  have hg : Measurable g := (measurable_replaceBridgeSubset _).comp (measurable_const.prodMk measurable_id)
  let π := ξ.map (Prod.map f g)
  refine ⟨π,?_,?_,?_⟩
  · change (ξ.toMeasure.map (Prod.map f g)).map Prod.fst=μ.map f
    rw [Measure.map_map measurable_fst (hf.prodMap hg)]
    change ξ.toMeasure.map (f ∘ Prod.fst)=μ.map f
    rw [← Measure.map_map hf measurable_fst,← Measure.fst,hL]
  · change (ξ.toMeasure.map (Prod.map f g)).map Prod.snd=ν.map g
    rw [Measure.map_map measurable_snd (hf.prodMap hg)]
    change ξ.toMeasure.map (g ∘ Prod.snd)=ν.map g
    rw [← Measure.map_map hg measurable_snd,← Measure.snd,hR]
  · change ξ.toMeasure.map (Prod.map f g) (finiteBridgeNearOrder n r e)ᶜ=_
    rw [Measure.map_apply (hf.prodMap hg) (isClosed_finiteBridgeNearOrder ..).measurableSet.compl]
    congr 1
    ext z
    exact not_congr (reattachTopBridge_nearOrder_iff h hr p q z.1 z.2 e)

end
end AggarwalHuang
