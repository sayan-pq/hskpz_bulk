import AHPortCompat
import AggarwalHuang.OneWallMidpoint
import AggarwalHuang.MidpointHeightBands

/-!
# Monotone coupling of whole Gaussian midpoint vectors
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

theorem isClosed_coordinatewiseOrder {n : ℕ} :
    IsClosed {p : (Fin n → ℝ) × (Fin n → ℝ) | p.1 ≤ p.2} := by
  have he : {p : (Fin n → ℝ) × (Fin n → ℝ) | p.1 ≤ p.2} =
      ⋂ i : Fin n, {p : (Fin n → ℝ) × (Fin n → ℝ) | p.1 i ≤ p.2 i} := by
    ext p
    simp only [mem_setOf_eq,mem_iInter,Pi.le_def]
  rw [he]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)

private def heightPairKernel {n : ℕ} (m m' : Fin (n+1) → ℝ) (v : NNReal) (u u' : ℝ) :
    Kernel (ℝ×ℝ) (ℝ×ℝ) :=
  quantileCouplingKernel
    (Kernel.comap (variableLowerWallBottomHeightKernel m v u) Prod.fst measurable_fst)
    (Kernel.comap (variableLowerWallBottomHeightKernel m' v u') Prod.snd measurable_snd)

private instance heightPairKernel_isMarkov {n : ℕ} (m m' : Fin (n+1) → ℝ) (v : NNReal) (u u' : ℝ) :
    IsMarkovKernel (heightPairKernel m m' v u u') := by
  unfold heightPairKernel
  infer_instance

private theorem heightPairKernel_fst {n : ℕ} (m m' : Fin (n+1) → ℝ)
    (v : NNReal) (u u' : ℝ) (w : ℝ×ℝ) :
    (heightPairKernel m m' v u u' w).fst = variableLowerWallBottomHeightKernel m v u w.1 := by
  rw [heightPairKernel,quantileCouplingKernel_fst,Kernel.comap_apply]

private theorem heightPairKernel_snd {n : ℕ} (m m' : Fin (n+1) → ℝ)
    (v : NNReal) (u u' : ℝ) (w : ℝ×ℝ) :
    (heightPairKernel m m' v u u' w).snd = variableLowerWallBottomHeightKernel m' v u' w.2 := by
  rw [heightPairKernel,quantileCouplingKernel_snd,Kernel.comap_apply]

set_option maxHeartbeats 650000 in
private theorem ae_heightPairKernel_order {n : ℕ} {m m' : Fin (n+1) → ℝ} (hm : m ≤ m')
    {v : NNReal} (hv : v ≠ 0) {l l' u u' : ℝ}
    (hl : l ≤ l') (hu : u ≤ u') (hL : l < u) (hR : l' < u') :
    ∀ᵐ p ∂heightPairKernel m m' v u u' (l,l'), p.1 ≤ p.2 := by
  let B := variableLowerWallBottomHeightKernel m v u
  let B' := variableLowerWallBottomHeightKernel m' v u'
  let C : Kernel (ℝ×ℝ) ℝ := Kernel.comap B Prod.fst measurable_fst
  let D : Kernel (ℝ×ℝ) ℝ := Kernel.comap B' Prod.snd measurable_snd
  let w := (l,l')
  have hOrder (r : ℝ) : cdf (D w) r ≤ cdf (C w) r := by
    change cdf (B' l') r ≤ cdf (B l) r
    rw [show B' l' = ((orderedMidpointLaw m' v l' u').map (bottomMidpointSplit _)).fst from
      variableLowerWallBottomHeightKernel_apply _ hv hR,
      show B l = ((orderedMidpointLaw m v l u).map (bottomMidpointSplit _)).fst from
        variableLowerWallBottomHeightKernel_apply _ hv hL]
    simp only [Measure.fst,Measure.map_map measurable_fst (bottomMidpointSplit _).measurable,
      Function.comp_def,bottomMidpointSplit_fst]
    exact orderedMidpointBottom_cdf_mono hm hv hl hu hL hR r
  exact ae_quantileCouplingKernel_le_of_cdf C D w hOrder

private theorem ae_heightPairKernel_mem {n : ℕ} (m m' : Fin (n+1) → ℝ)
    {v : NNReal} (hv : v ≠ 0) {l l' u u' : ℝ} (hL : l < u) (hR : l' < u') :
    ∀ᵐ p ∂heightPairKernel m m' v u u' (l,l'), p.1 ∈ Ioo l u ∧ p.2 ∈ Ioo l' u' := by
  let π := heightPairKernel m m' v u u' (l,l')
  have h₁ : ∀ᵐ p ∂π, p.1 ∈ Ioo l u :=
    ae_of_ae_map measurable_fst.aemeasurable (by
      change ∀ᵐ x ∂π.fst, x ∈ Ioo l u
      rw [heightPairKernel_fst]
      exact ae_variableLowerWallBottomHeightKernel_mem m hv hL)
  have h₂ : ∀ᵐ p ∂π, p.2 ∈ Ioo l' u' :=
    ae_of_ae_map measurable_snd.aemeasurable (by
      change ∀ᵐ x ∂π.snd, x ∈ Ioo l' u'
      rw [heightPairKernel_snd]
      exact ae_variableLowerWallBottomHeightKernel_mem m' hv hR)
  exact h₁.and h₂

private def repeatPair (p : ℝ×ℝ) : (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
  (fun _ => p.1,fun _ => p.2)

private theorem measurable_repeatPair : Measurable repeatPair :=
  (Measurable.of_eval fun _ => measurable_fst).prodMk
    (Measurable.of_eval fun _ => measurable_snd)

private theorem measurable_repeatHeight : Measurable (fun x : ℝ => fun _ : Fin 1 => x) :=
  Measurable.of_eval fun _ => measurable_id

private theorem map_eval_last_fin_one (μ : Measure (Fin 1 → ℝ)) :
    (μ.map (fun z => z (Fin.last 0))).map (fun x (_ : Fin 1) => x) = μ := by
  rw [Measure.map_map measurable_repeatHeight (measurable_pi_apply (Fin.last 0))]
  have h : (fun x : ℝ => fun _ : Fin 1 => x) ∘ (fun z : Fin 1 → ℝ => z (Fin.last 0)) = id := by
    funext z i
    exact congrArg z (Subsingleton.elim _ _)
  rw [h,Measure.map_id]

/-- Quantile coupling at the bottom rank followed by the coupled upper conditional laws. -/
theorem exists_orderedMidpointHeightCouplingKernel {n : ℕ} (m m' : Fin (n+1) → ℝ) (hm : m ≤ m')
    {v : NNReal} (hv : v ≠ 0) (u u' : ℝ) (hu : u ≤ u') :
    ∃ κ : Kernel (ℝ × ℝ) ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)),
      IsMarkovKernel κ ∧ ∀ {l l' : ℝ}, l ≤ l' → l < u → l' < u' →
      (κ (l,l')).fst = orderedMidpointLaw m v l u ∧
      (κ (l,l')).snd = orderedMidpointLaw m' v l' u' ∧
      ∀ᵐ p ∂κ (l,l'), p.1 ≤ p.2 := by
  induction n with
  | zero =>
    let C := heightPairKernel m m' v u u'
    let κ := C.map repeatPair
    have hκ (w : ℝ×ℝ) : κ w = (C w).map repeatPair :=
      Kernel.map_apply C measurable_repeatPair w
    have hMarkov : IsMarkovKernel κ := ⟨fun w => by
      rw [hκ]
      exact Measure.isProbabilityMeasure_map measurable_repeatPair.aemeasurable⟩
    refine ⟨κ,hMarkov,?_⟩
    intro l l' hl hL hR
    let w := (l,l')
    refine ⟨?_,?_,?_⟩
    · change (κ w).map Prod.fst = _
      rw [hκ,Measure.map_map measurable_fst measurable_repeatPair]
      change (C w).map ((fun x (_ : Fin 1) => x) ∘ Prod.fst) = _
      rw [← Measure.map_map measurable_repeatHeight measurable_fst]
      change (C w).fst.map _ = _
      rw [heightPairKernel_fst,variableLowerWallBottomHeightKernel,Kernel.map_apply _
        (measurable_pi_apply (Fin.last 0)),variableLowerWallMidpointKernel_apply m hv hL]
      exact map_eval_last_fin_one _
    · change (κ w).map Prod.snd = _
      rw [hκ,Measure.map_map measurable_snd measurable_repeatPair]
      change (C w).map ((fun x (_ : Fin 1) => x) ∘ Prod.snd) = _
      rw [← Measure.map_map measurable_repeatHeight measurable_snd]
      change (C w).snd.map _ = _
      rw [heightPairKernel_snd,variableLowerWallBottomHeightKernel,Kernel.map_apply _
        (measurable_pi_apply (Fin.last 0)),variableLowerWallMidpointKernel_apply m' hv hR]
      exact map_eval_last_fin_one _
    · change ∀ᵐ _ ∂κ w, _
      rw [hκ]
      apply (ae_map_iff measurable_repeatPair.aemeasurable
        (isClosed_coordinatewiseOrder (n := 1)).measurableSet).mpr
      exact (ae_heightPairKernel_order hm hv hl hu hL hR).mono fun p hp _ => hp
  | succ n ih =>
    let m₁ (i : Fin (n+1)) := m i.castSucc
    let m₂ (i : Fin (n+1)) := m' i.castSucc
    obtain ⟨η,hη,hCompare⟩ := ih m₁ m₂ (fun i => hm i.castSucc)
    letI : IsMarkovKernel η := hη
    let C := heightPairKernel m m' v u u'
    let D : Kernel ((ℝ × ℝ) × (ℝ × ℝ)) _ := Kernel.comap η Prod.snd measurable_snd
    let κ := (C ⊗ₖ D).map (midpointPairRebuild (n+1))
    have hκ (w : ℝ × ℝ) : κ w = (C w ⊗ₘ η).map (midpointPairRebuild (n+1)) := by
      change ((C ⊗ₖ D).map (midpointPairRebuild (n+1))) w = _
      rw [Kernel.map_apply _ (measurable_midpointPairRebuild _),
        Kernel.compProd_apply_eq_compProd_sectR]
      have hSect : D.sectR w = η := by
        ext p s hs
        rw [Kernel.sectR_apply]
        change (Kernel.comap η Prod.snd measurable_snd) (w,p) s = _
        rw [Kernel.comap_apply]
      rw [hSect]
    have hMarkov : IsMarkovKernel κ := ⟨fun w => by
      rw [hκ]
      exact Measure.isProbabilityMeasure_map (measurable_midpointPairRebuild _).aemeasurable⟩
    refine ⟨κ,hMarkov,?_⟩
    intro l l' hl hL hR
    let w := (l,l')
    let π := C w
    have hPL : π.fst = ((orderedMidpointLaw m v l u).map (bottomMidpointSplit (n+1))).fst := by
      rw [heightPairKernel_fst,variableLowerWallBottomHeightKernel_apply m hv hL]
    have hPR : π.snd = ((orderedMidpointLaw m' v l' u').map (bottomMidpointSplit (n+1))).fst := by
      rw [heightPairKernel_snd,variableLowerWallBottomHeightKernel_apply m' hv hR]
    have hOrder := ae_heightPairKernel_order hm hv hl hu hL hR
    have hBounds := ae_heightPairKernel_mem m m' hv hL hR
    have hUpper : ∀ᵐ p ∂π,
        (η p).fst = orderedMidpointBottomKernel m₁ v l u p.1 ∧
        (η p).snd = orderedMidpointBottomKernel m₂ v l' u' p.2 ∧
        ∀ᵐ q ∂η p, q.1 ≤ q.2 := by
      filter_upwards [hOrder,hBounds] with p hp hB
      obtain ⟨hLeft,hRight,hGap⟩ := hCompare hp hB.1.2 hB.2.2
      rw [orderedMidpointBottomKernel_apply m₁ v hB.1
            (independentMidpointLaw_orderedMidpointRegion_pos _ hv hB.1.2).ne',
          orderedMidpointBottomKernel_apply m₂ v hB.2
            (independentMidpointLaw_orderedMidpointRegion_pos _ hv hB.2.2).ne']
      exact ⟨hLeft,hRight,hGap⟩
    change (κ w).fst = _ ∧ (κ w).snd = _ ∧ ∀ᵐ _ ∂κ w, _
    rw [hκ]
    obtain ⟨h₁,h₂⟩ := midpoint_coupling_marginals_of_bottom hPL hPR
      (hUpper.mono fun _ hp => hp.1) (hUpper.mono fun _ hp => hp.2.1)
    refine ⟨h₁,h₂,?_⟩
    let S := bottomMidpointSplit (n+1)
    let R := midpointPairRebuild (n+1)
    have hRm : Measurable R := measurable_midpointPairRebuild (n+1)
    have hM := (isClosed_coordinatewiseOrder (n := n+2)).measurableSet
    apply (ae_map_iff hRm.aemeasurable hM).mpr
    apply (Measure.ae_compProd_iff (hRm hM)).mpr
    filter_upwards [hOrder,hUpper] with p hp hRest
    filter_upwards [hRest.2.2] with q hq
    change S.symm (p.1,q.1) ≤ S.symm (p.2,q.2)
    intro i
    have hA := S.apply_symm_apply (p.1,q.1)
    have hB := S.apply_symm_apply (p.2,q.2)
    cases i using Fin.lastCases with
    | last =>
      have h₁ := (bottomMidpointSplit_fst (S.symm (p.1,q.1))).symm.trans (congrArg Prod.fst hA)
      have h₂ := (bottomMidpointSplit_fst (S.symm (p.2,q.2))).symm.trans (congrArg Prod.fst hB)
      rw [h₁,h₂]
      exact hp
    | cast i =>
      have h₁ := (bottomMidpointSplit_snd (S.symm (p.1,q.1)) i).symm.trans
        (congrFun (congrArg Prod.snd hA) i)
      have h₂ := (bottomMidpointSplit_snd (S.symm (p.2,q.2)) i).symm.trans
        (congrFun (congrArg Prod.snd hB) i)
      rw [h₁,h₂]
      exact hq i

private theorem tendsto_orderedMidpointLaw_cap {n : ℕ} (m : Fin (n+1) → ℝ)
    {v : NNReal} (hv : v ≠ 0) (l u : ℝ) (hl : l < u) :
    Tendsto (fun k : ℕ => (⟨orderedMidpointLaw m v l (u+k),
      orderedMidpointLaw_isProbability m hv (hl.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg k)))⟩ :
        ProbabilityMeasure (Fin (n+1) → ℝ))) atTop
      (nhds (X := ProbabilityMeasure (Fin (n+1) → ℝ))
        ⟨lowerMidpointLaw m v (some l),lowerMidpointLaw_isProbability m hv (some l)⟩) := by
  let A (k : ℕ) := orderedMidpointRegion (n := n+1) l (u+k)
  have hMono : Monotone A := by
    intro i j hij z hz
    have h : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact ⟨hz.1,fun r => ⟨(hz.2 r).1,(hz.2 r).2.trans_le (by linarith)⟩⟩
  have hA : (⋃ k, A k) = lowerMidpointRegion (some l) := by
    ext z
    constructor
    · intro hz
      obtain ⟨k,hk⟩ := mem_iUnion.mp hz
      refine ⟨hk.1,?_⟩
      intro a ha r
      have he : l = a := by simpa using ha
      exact he ▸ (hk.2 r).1
    · intro hz
      have hZ (i : Fin (n+1)) : ∀ᶠ k : ℕ in atTop, z i < u+k := by
        have hT : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
        exact (hT.eventually_gt_atTop (z i-u)).mono fun k hk => by linarith
      obtain ⟨k,hk⟩ := (eventually_all.mpr hZ).exists
      exact mem_iUnion.mpr ⟨k,hz.1,fun i => ⟨hz.2 l (by simp) i,hk i⟩⟩
  have h := tendsto_probCond_of_monotone (μ := independentMidpointLaw m v)
    (fun k => measurableSet_orderedMidpointRegion l (u+k)) hMono
    (fun k => independentMidpointLaw_orderedMidpointRegion_pos m hv
      (hl.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg k))))
  have hUnionPos : 0 < independentMidpointLaw m v (⋃ k, A k) := by
    rw [hA]
    exact (independentMidpointLaw_orderedMidpointRegion_pos m hv hl).trans_le
      (measure_mono (by
        rw [← hA]
        exact (show orderedMidpointRegion l u ⊆ A 0 by simp [A]).trans (subset_iUnion A 0)))
  have hEq : (⟨lowerMidpointLaw m v (some l), lowerMidpointLaw_isProbability m hv (some l)⟩ :
      ProbabilityMeasure (Fin (n + 1) → ℝ)) =
      ⟨(independentMidpointLaw m v)[|⋃ k, A k], cond_isProbabilityMeasure hUnionPos.ne'⟩ := by
    apply Subtype.ext
    change ((independentMidpointLaw m v)[|lowerMidpointRegion (some l)]) =
      (independentMidpointLaw m v)[|⋃ k, A k]
    rw [hA]
  rw [hEq]
  exact h

/-- The coordinatewise monotone coupling persists when the upper cap is sent to infinity. -/
theorem exists_lowerMidpoint_heightCoupling {n : ℕ} {m m' : Fin (n+1) → ℝ} (hm : m ≤ m')
    {v : NNReal} (hv : v ≠ 0) {l l' : ℝ} (hl : l ≤ l') :
    ∃ π : ProbabilityMeasure ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)),
      π.toMeasure.fst = lowerMidpointLaw m v (some l) ∧
      π.toMeasure.snd = lowerMidpointLaw m' v (some l') ∧
      ∀ᵐ p ∂π.toMeasure, p.1 ≤ p.2 := by
  let u := l'+1
  have hLu : l < u := hl.trans_lt (lt_add_one _)
  have hRu : l' < u := lt_add_one _
  have hStep (k : ℕ) : ∃ π : ProbabilityMeasure ((Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)),
      π.toMeasure.fst = orderedMidpointLaw m v l (u+k) ∧
      π.toMeasure.snd = orderedMidpointLaw m' v l' (u+k) ∧
      ∀ᵐ p ∂π.toMeasure, p.1 ≤ p.2 := by
    obtain ⟨κ,hκ,hComp⟩ := exists_orderedMidpointHeightCouplingKernel m m' hm hv (u+k) (u+k) le_rfl
    letI := hκ
    obtain ⟨hL,hR,hG⟩ := hComp hl (hLu.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg k)))
      (hRu.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg k)))
    exact ⟨⟨κ (l,l'),inferInstance⟩,hL,hR,hG⟩
  choose π hπ₁ hπ₂ hπ using hStep
  have hL := tendsto_orderedMidpointLaw_cap m hv l u hLu
  have hR := tendsto_orderedMidpointLaw_cap m' hv l' u hRu
  have hL' : Tendsto (fun j => (π j).map Prod.fst) atTop
      (nhds (X := ProbabilityMeasure (Fin (n+1) → ℝ))
        ⟨lowerMidpointLaw m v (some l),lowerMidpointLaw_isProbability m hv (some l)⟩) :=
    hL.congr fun j => Subtype.ext (hπ₁ j).symm
  have hR' : Tendsto (fun j => (π j).map Prod.snd) atTop
      (nhds (X := ProbabilityMeasure (Fin (n+1) → ℝ))
        ⟨lowerMidpointLaw m' v (some l'),lowerMidpointLaw_isProbability m' hv (some l')⟩) :=
    hR.congr fun j => Subtype.ext (hπ₂ j).symm
  obtain ⟨ρ,hρL,hρR,hρ⟩ := exists_coupling_of_weak_marginals π hL' hR'
    (fun _ : Unit => {p | p.1 ≤ p.2}) (fun _ => isClosed_coordinatewiseOrder)
    (fun _ => Eventually.of_forall hπ)
  exact ⟨ρ,congrArg Subtype.val hρL,congrArg Subtype.val hρR,hρ ()⟩

end
end AggarwalHuang
