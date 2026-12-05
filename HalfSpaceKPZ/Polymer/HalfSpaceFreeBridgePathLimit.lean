module

public import HalfSpaceKPZ.Polymer.HalfSpaceFreeBridgeVertexLimit
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Compact-path invariance for pinned free gamma bridges -/

noncomputable section

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The Brownian bridge, with duration retained in the variance and normalized
unit parameter for the sampling times. -/
@[expose] def unitBrownianBridgeLaw (T : ℝ≥0) (a b : ℝ) : ProbabilityMeasure UnitIntervalRealPath :=
  brownianPathLaw.toProbabilityMeasure.map (scaledUnitBrownianPath T ∘ brownianBridgePath T a b)

/-- Exact path-law reversal of the finite pinned bridge. -/
theorem map_pinnedFreeGammaPathLaw_reverse (N q : ℕ) (hq : 0 < q) (initial : Bool) (a b : ℝ) :
    (pinnedFreeGammaPathLaw N q hq initial a b).map (fun f => f.comp freeBridgeReverseClock) =
      pinnedFreeGammaPathLaw N q hq (freeLogGammaOrientation initial (q+1)) b a := by
  apply Subtype.ext
  let θ := freeLogGammaShape N
  let Z := ENNReal.ofReal (freeLogGammaBlockDensity θ ((q+1)/2) ((q+1)%2!=0) initial (b-a))
  let Z' := ENNReal.ofReal (freeLogGammaBlockDensity θ ((q+1)/2) ((q+1)%2!=0)
    (freeLogGammaOrientation initial (q+1)) (a-b))
  let U := pinnedFreeGammaPositionLaw θ q initial a b Z
  let V := pinnedFreeGammaPositionLaw θ q (freeLogGammaOrientation initial (q+1)) b a Z'
  let h (f : UnitIntervalRealPath) := f.comp freeBridgeReverseClock
  let rev (z : Fin q → ℝ) := z ∘ Fin.rev
  have mh : Measurable h := (ContinuousMap.continuous_precomp _).measurable
  have mr : Measurable rev := Measurable.of_eval fun i => measurable_pi_apply i.rev
  have he : Z=Z' := freeLogGammaBlockDensity_reverse (freeLogGammaShape_pos N) hq initial a b
  have hLaw : U.map rev = V := by
    change (pinnedFreeGammaPositionLaw θ q initial a b Z).map rev =
      pinnedFreeGammaPositionLaw θ q (freeLogGammaOrientation initial (q+1)) b a Z'
    rw [←he]
    exact map_reverse_pinnedFreeGammaPositionLaw θ q initial a b Z
  change (U.map (freeGammaPositionPath q a b)).map h = V.map (freeGammaPositionPath q b a)
  rw [←hLaw,Measure.map_map mh (measurable_freeGammaPositionPath _ _ _),
    Measure.map_map (measurable_freeGammaPositionPath _ _ _) mr]
  exact congrArg (fun f => U.map f) (funext (freeGammaPositionPath_reverse q a b))

/-- Left fixed-prefix convergence, using a slightly later lattice cut to
avoid evaluating beyond the cut at any finite mesh. -/
theorem tendsto_pinnedFreeGammaPathLaw_leftPrefix
    (initial : ℕ → Bool) (q : ℕ → ℕ) (hq : ∀ N, 0 < q N) (T : ℝ≥0) (hT : 0 < T)
    (ht : Tendsto (fun N => freeLogGammaMesh N*(q N+1:ℕ)) atTop (𝓝 (T:ℝ)))
    (a b : ℕ → ℝ) (a₀ b₀ : ℝ) (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (s : Set.Icc (0:ℝ) 1) (hs : s.val < 1) :
    Tendsto (fun N => (pinnedFreeGammaPathLaw N (q N) (hq N) (initial N) (a N) (b N)).map
      (unitPathLeftPrefix s)) atTop (𝓝 ((unitBrownianBridgeLaw T a₀ b₀).map (unitPathLeftPrefix s))) := by
  let r : ℝ := (s.val+1)/2
  have hr₀ : 0 < r := by dsimp [r]; linarith [s.property.1]
  have hr₁ : r < 1 := by dsimp [r]; linarith
  have hsr : s.val < r := by dsimp [r]; linarith
  let m (N : ℕ) := freeGammaLeftCutCount r (q N)
  let n (N : ℕ) := q N-m N
  have hqn (N : ℕ) : m N ≤ q N-1 := min_le_right _ _
  have hn (N : ℕ) : 0 < n N := by dsimp [n]; have := hqn N; have := hq N; omega
  have hsum (N : ℕ) : m N+n N=q N := by dsimp [n]; have := hqn N; omega
  let L : ℝ≥0 := ⟨r*T,mul_nonneg hr₀.le T.property⟩
  let R : ℝ≥0 := ⟨(1-r)*T,mul_nonneg (sub_nonneg.mpr hr₁.le) T.property⟩
  have hTotal : L+R=T := by apply NNReal.eq; change r*(T:ℝ)+(1-r)*(T:ℝ)=T; ring
  have hL : 0 < L := mul_pos hr₀ hT
  have hR : 0 < R := mul_pos (sub_pos.mpr hr₁) hT
  have hm : Tendsto (fun N => freeLogGammaMesh N*m N) atTop (𝓝 (L:ℝ)) :=
    tendsto_freeGammaLeftCutCount_duration hq hT ht hr₀ hr₁
  have hrem : Tendsto (fun N => freeLogGammaMesh N*(n N+1:ℕ)) atTop (𝓝 (R:ℝ)) := by
    have H := ht.sub hm
    have hT' : (T:ℝ)-(L:ℝ)=R := by change (T:ℝ)-r*(T:ℝ)=(1-r)*(T:ℝ); ring
    rw [hT'] at H
    apply H.congr
    intro N
    have he : (n N+1:ℕ)+m N=q N+1 := by have := hsum N; omega
    rw [←he,Nat.cast_add,mul_add,add_sub_cancel_right]
  let cut (N : ℕ) := freeGammaPrefixRatio (m N) (n N+1)
  have hcut : Tendsto (fun N => (cut N).val) atTop (𝓝 r) := by
    have hTz : (T:ℝ)≠0 := (show (0:ℝ)<(T:ℝ) from hT).ne'
    have h := hm.div ht hTz
    have hLTr : (L:ℝ)/(T:ℝ)=r := by change r*(T:ℝ)/(T:ℝ)=r; field_simp [hTz]
    rw [hLTr] at h
    apply h.congr
    intro N
    change (freeLogGammaMesh N*(m N:ℝ))/(freeLogGammaMesh N*↑(q N+1:ℕ)) =
      (m N:ℝ)/↑(m N+(n N+1):ℕ)
    rw [←Nat.add_assoc,hsum]
    have hδ : freeLogGammaMesh N ≠ 0 := by unfold freeLogGammaMesh; positivity
    field_simp
  let cN (N : ℕ) : Set.Icc (0:ℝ) 1 := ⟨min 1 (s.val/(cut N).val),
    le_min zero_le_one (div_nonneg s.property.1 (cut N).property.1),min_le_left _ _⟩
  let c : Set.Icc (0:ℝ) 1 := ⟨s.val/r,div_nonneg s.property.1 hr₀.le,(div_le_one hr₀).2 hsr.le⟩
  have hc : Tendsto cN atTop (𝓝 c) := by
    apply tendsto_subtype_rng.2
    have h := (tendsto_const_nhds (x := s.val) (f := (atTop : Filter ℕ))).div hcut hr₀.ne'
    have hv := (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))).min
      (show Tendsto (fun N => s.val/(cut N).val) atTop (𝓝 (s.val/r)) from h)
    rw [min_eq_right ((div_le_one hr₀).2 hsr.le)] at hv
    exact hv
  let P (N : ℕ) := pinnedFreeGammaPrefixPathLaw N (m N) (n N) (hn N) (initial N) (b N-a N)
  let Q := (brownianPathLaw.toProbabilityMeasure.map (scaledUnitBrownianPath L ∘ brownianBridgePath T 0 (b₀-a₀)))
  have hP : Tendsto P atTop (𝓝 Q) := by
    unfold Q
    rw [←hTotal]
    exact tendsto_pinnedFreeGammaPrefixPathLaw initial m n hn L R hL hR hm hrem
      (fun N => b N-a N) (b₀-a₀) (hb.sub ha)
  let G (z : UnitIntervalRealPath × ℝ) : UnitIntervalRealPath := z.1+ContinuousMap.const _ z.2
  have hG : Continuous G := continuous_fst.add (ContinuousMap.continuous_const'.comp continuous_snd)
  let A (N : ℕ) := (P N).map (fun f => G (f,a N))
  let B := Q.map (fun f => G (f,a₀))
  have hA : Tendsto A atTop (𝓝 B) := tendsto_probabilityMeasure_map_param hP ha G hG
  have hD : TendstoInDistribution (fun (_ : ℕ) (f : UnitIntervalRealPath) => f) atTop id
      (fun N => (A N : Measure UnitIntervalRealPath)) (B : Measure UnitIntervalRealPath) := by
    refine ⟨fun _ => measurable_id.aemeasurable,measurable_id.aemeasurable,?_⟩
    simpa only [show (fun f : UnitIntervalRealPath => f)=id from rfl,Measure.map_id,
      ProbabilityMeasure.toProbabilityMeasure_coe] using hA
  have hM := (tendstoInDistribution_unitPathLeftPrefix hD (fun _ => measurable_id) hc).tendsto
  change Tendsto (fun N => (A N).map (unitPathLeftPrefix (cN N))) atTop (𝓝 (B.map (unitPathLeftPrefix c))) at hM
  have hChange : (B.map (unitPathLeftPrefix c)) = (unitBrownianBridgeLaw T a₀ b₀).map (unitPathLeftPrefix s) := by
    apply Subtype.ext
    have mF (t : ℝ≥0) (x y : ℝ) : Measurable (scaledUnitBrownianPath t ∘ brownianBridgePath T x y) :=
      (ContinuousMap.continuous_precomp _).measurable.comp (measurable_brownianBridgePath _ _ _)
    have mG : Measurable (fun f => G (f,a₀)) := (hG.comp (continuous_id.prodMk continuous_const)).measurable
    change (((brownianPathLaw.map (scaledUnitBrownianPath L ∘ brownianBridgePath T 0 (b₀-a₀))).map
      (fun f => G (f,a₀))).map (unitPathLeftPrefix c)) =
      (brownianPathLaw.map (scaledUnitBrownianPath T ∘ brownianBridgePath T a₀ b₀)).map (unitPathLeftPrefix s)
    rw [Measure.map_map (continuous_unitPathLeftPrefix c).measurable mG,
      Measure.map_map ((continuous_unitPathLeftPrefix c).measurable.comp mG) (mF L 0 (b₀-a₀)),
      Measure.map_map (continuous_unitPathLeftPrefix s).measurable (mF T a₀ b₀)]
    congr 1
    funext p
    ext u
    have hClock : L*(c.val*u.val).toNNReal = T*(s.val*u.val).toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_mul,NNReal.coe_mul,Real.coe_toNNReal _ (mul_nonneg c.property.1 u.property.1),
        Real.coe_toNNReal _ (mul_nonneg s.property.1 u.property.1)]
      change (r*(T:ℝ))*(s.val/r*u.val)=(T:ℝ)*(s.val*u.val)
      field_simp [hr₀.ne']
    change brownianBridgePath T 0 (b₀-a₀) p (L*(c.val*u.val).toNNReal)+a₀ =
      brownianBridgePath T a₀ b₀ p (T*(s.val*u.val).toNNReal)
    rw [hClock]
    simp only [brownianBridgePath,ContinuousMap.coe_mk,bridge,zero_add,sub_zero]
    ring
  rw [hChange] at hM
  apply hM.congr'
  filter_upwards [hcut.eventually_const_lt hsr] with N hN
  let U := pinnedFreeGammaPathLaw N (q N) (hq N) (initial N) (a N) (b N)
  have hSplit : U.map (unitPathLeftPrefix (cut N)) = A N := by
    simpa only [U,A,P,G,cut,hsum N] using
      map_pinnedFreeGammaPathLaw_prefix N (m N) (n N) (hn N) (initial N) (a N) (b N)
  apply Subtype.ext
  change ((A N : Measure UnitIntervalRealPath).map (unitPathLeftPrefix (cN N))) =
    (U : Measure UnitIntervalRealPath).map (unitPathLeftPrefix s)
  rw [←show ((U : Measure UnitIntervalRealPath).map (unitPathLeftPrefix (cut N))) = (A N : Measure UnitIntervalRealPath) from
    congrArg (fun p : ProbabilityMeasure UnitIntervalRealPath => (p : Measure UnitIntervalRealPath)) hSplit,
    Measure.map_map (continuous_unitPathLeftPrefix _).measurable (continuous_unitPathLeftPrefix _).measurable]
  congr 1
  funext f
  ext u
  change f (unitPathLeftClock (cut N) (unitPathLeftClock (cN N) u)) = f (unitPathLeftClock s u)
  congr 1
  apply Subtype.ext
  change (cut N).val*(min 1 (s.val/(cut N).val)*u.val)=s.val*u.val
  have hpos : 0 < (cut N).val := s.property.1.trans_lt hN
  rw [min_eq_right ((div_le_one hpos).2 hN.le)]
  field_simp

private theorem isTightMeasureSet_range_of_weak_limit
    {P : ℕ → ProbabilityMeasure UnitIntervalRealPath} {Q : ProbabilityMeasure UnitIntervalRealPath}
    (h : Tendsto P atTop (𝓝 Q)) : IsTightMeasureSet (range fun n => (P n : Measure UnitIntervalRealPath)) := by
  have hC : IsCompact (closure (range P)) := h.isCompact_insert_range.of_isClosed_subset isClosed_closure
    (closure_minimal (subset_insert _ _) h.isCompact_insert_range.isClosed)
  have hT := isTightMeasureSet_of_isCompact_closure hC
  have he : {((p : ProbabilityMeasure UnitIntervalRealPath) : Measure UnitIntervalRealPath) | p ∈ range P} =
      range (fun n => (P n : Measure UnitIntervalRealPath)) := by
    ext μ
    constructor
    · rintro ⟨p,⟨n,rfl⟩,rfl⟩
      exact mem_range_self n
    · rintro ⟨n,rfl⟩
      exact ⟨P n,mem_range_self n,rfl⟩
  exact he ▸ hT

private theorem freeGammaPositionPath_endpoint (q : ℕ) (a b : ℝ) (z : Fin q → ℝ) :
    freeGammaPositionPath q a b z ⟨1,zero_le_one,le_rfl⟩ = b := by
  have h := freeGammaPositionPath_apply_vertex q a b z (Fin.last (q+1))
  have hd : freeGammaBridgeVertexFraction q (Fin.last (q+1)) = ⟨1,zero_le_one,le_rfl⟩ := by
    apply Subtype.ext
    change ((q+1:ℕ):ℝ)/((q+1:ℕ):ℝ)=1
    exact div_self (by positivity)
  simpa [hd,freeGammaBridgeVertices] using h

private theorem ae_pinnedFreeGammaPathLaw_endpoint (N q : ℕ) (hq : 0 < q) (initial : Bool) (a b : ℝ) :
    ∀ᵐ f ∂(pinnedFreeGammaPathLaw N q hq initial a b : Measure UnitIntervalRealPath), f ⟨1,zero_le_one,le_rfl⟩ = b := by
  unfold pinnedFreeGammaPathLaw
  change ∀ᵐ f ∂(pinnedFreeGammaPositionLaw _ _ _ _ _ _).map (freeGammaPositionPath q a b),
    f ⟨1,zero_le_one,le_rfl⟩ = b
  apply (ae_map_iff (measurable_freeGammaPositionPath _ _ _).aemeasurable
    (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const)).2
  exact Eventually.of_forall (freeGammaPositionPath_endpoint q a b)

private theorem tendsto_pinnedFreeGammaPathLaw_all_positions
    (initial : ℕ → Bool) (q : ℕ → ℕ) (hq : ∀ N, 0 < q N) (T : ℝ≥0) (hT : 0 < T)
    (ht : Tendsto (fun N => freeLogGammaMesh N*(q N+1:ℕ)) atTop (𝓝 (T:ℝ)))
    (a b : ℕ → ℝ) (a₀ b₀ : ℝ) (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (S : Finset (Set.Icc (0:ℝ) 1)) :
    Tendsto (fun N => (pinnedFreeGammaPathLaw N (q N) (hq N) (initial N) (a N) (b N)).map
      (fun f => S.restrict (⇑f))) atTop (𝓝 ((unitBrownianBridgeLaw T a₀ b₀).map (fun f => S.restrict (⇑f)))) := by
  classical
  let P (N : ℕ) := pinnedFreeGammaPathLaw N (q N) (hq N) (initial N) (a N) (b N)
  let Q := unitBrownianBridgeLaw T a₀ b₀
  let u₁ : Set.Icc (0:ℝ) 1 := ⟨1,zero_le_one,le_rfl⟩
  let I := S.filter fun u => u.val < 1
  let D (p : UnitIntervalRealPath) (u : I) := p u.val
  let F (p : UnitIntervalRealPath) (u : S) := p u.val
  let G (z : (I → ℝ) × ℝ) (u : S) := if h : u.val.val < 1 then z.1 ⟨u.val,Finset.mem_filter.mpr ⟨u.property,h⟩⟩ else z.2
  have mD : Measurable D := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  have hG : Continuous G := by
    apply continuous_pi
    intro u
    dsimp only [G]
    split
    · exact (continuous_apply _).comp continuous_fst
    · exact continuous_snd
  have mG (d : ℝ) : Measurable (fun z => G (z,d)) :=
    (hG.comp (continuous_id.prodMk continuous_const)).measurable
  have hF := tendsto_pinnedFreeGammaPathLaw_positions initial q hq T hT ht a b a₀ b₀ ha hb
    (fun _ (i : I) => i.val) (fun i => i.val) (fun _ => tendsto_const_nhds)
      (fun i => (Finset.mem_filter.mp i.property).2)
  have hDQ : Q.map D = brownianPathLaw.toProbabilityMeasure.map
      (fun p (i : I) => brownianBridgePath T a₀ b₀ p (T*i.val.val.toNNReal)) := by
    apply Subtype.ext
    have mQ : Measurable (scaledUnitBrownianPath T ∘ brownianBridgePath T a₀ b₀) :=
      (ContinuousMap.continuous_precomp _).measurable.comp (measurable_brownianBridgePath _ _ _)
    change (brownianPathLaw.map (scaledUnitBrownianPath T ∘ brownianBridgePath T a₀ b₀)).map D =
      brownianPathLaw.map (fun p (i : I) => brownianBridgePath T a₀ b₀ p (T*i.val.val.toNNReal))
    rw [Measure.map_map mD mQ]
    rfl
  rw [←hDQ] at hF
  have h := tendsto_probabilityMeasure_map_param hF hb G hG
  have hDecode (f : UnitIntervalRealPath) (d : ℝ) (h₁ : f u₁=d) : (fun u => G (D f,d) u) = F f := by
    funext u
    dsimp only [G,F]
    split
    · rfl
    · rename_i hu
      have hEq : u.val = u₁ := Subtype.ext (le_antisymm u.val.property.2 (le_of_not_gt hu))
      rw [hEq,h₁]
  have hP' (N : ℕ) : ((P N).map D).map (fun z => G (z,b N)) = (P N).map F := by
    apply Subtype.ext
    change ((P N : Measure UnitIntervalRealPath).map D).map (fun z => G (z,b N)) = (P N : Measure UnitIntervalRealPath).map F
    rw [Measure.map_map (mG _) mD]
    apply Measure.map_congr
    exact (ae_pinnedFreeGammaPathLaw_endpoint N (q N) (hq N) (initial N) (a N) (b N)).mono
      (fun f hf => hDecode f (b N) hf)
  have hQ' : (Q.map D).map (fun z => G (z,b₀)) = Q.map F := by
    apply Subtype.ext
    change ((Q : Measure UnitIntervalRealPath).map D).map (fun z => G (z,b₀)) = (Q : Measure UnitIntervalRealPath).map F
    rw [Measure.map_map (mG _) mD]
    apply Measure.map_congr
    have mQ : Measurable (scaledUnitBrownianPath T ∘ brownianBridgePath T a₀ b₀) :=
      (ContinuousMap.continuous_precomp _).measurable.comp (measurable_brownianBridgePath _ _ _)
    have mF : Measurable F := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
    change ∀ᵐ f ∂brownianPathLaw.map (scaledUnitBrownianPath T ∘ brownianBridgePath T a₀ b₀),
      G (D f,b₀) = F f
    apply (ae_map_iff mQ.aemeasurable (measurableSet_eq_fun ((mG b₀).comp mD) mF)).2
    exact Eventually.of_forall fun p => hDecode _ _ (by
      change brownianBridgePath T a₀ b₀ p (T*u₁.val.toNNReal)=b₀
      have hT' : (T:ℝ)≠0 := (show (0:ℝ)<(T:ℝ) from hT).ne'
      simp [u₁,brownianBridgePath,bridge,centeredBridge,div_self hT'] )
  rw [hQ'] at h
  exact h.congr hP'

/-- Functional invariance for the full free alternating log-gamma bridge,
including tightness at the final pinned endpoint. The physical duration and
the two deterministic endpoint heights may move. -/
theorem tendsto_pinnedFreeGammaPathLaw
    (initial : ℕ → Bool) (q : ℕ → ℕ) (hq : ∀ N, 0 < q N) (T : ℝ≥0) (hT : 0 < T)
    (ht : Tendsto (fun N => freeLogGammaMesh N*(q N+1:ℕ)) atTop (𝓝 (T:ℝ)))
    (a b : ℕ → ℝ) (a₀ b₀ : ℝ) (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) :
    Tendsto (fun N => pinnedFreeGammaPathLaw N (q N) (hq N) (initial N) (a N) (b N)) atTop
      (𝓝 (unitBrownianBridgeLaw T a₀ b₀)) := by
  classical
  let P (N : ℕ) := pinnedFreeGammaPathLaw N (q N) (hq N) (initial N) (a N) (b N)
  let Q := unitBrownianBridgeLaw T a₀ b₀
  let s : Set.Icc (0:ℝ) 1 := ⟨1/2,by norm_num,by norm_num⟩
  have hs₀ : 0 < s.val := by norm_num [s]
  have hs₁ : s.val < 1 := by norm_num [s]
  have htL := tendsto_pinnedFreeGammaPathLaw_leftPrefix initial q hq T hT ht a b a₀ b₀ ha hb s hs₁
  let initial' (N : ℕ) := freeLogGammaOrientation (initial N) (q N+1)
  have htR := tendsto_pinnedFreeGammaPathLaw_leftPrefix initial' q hq T hT ht b a b₀ a₀ hb ha s hs₁
  let Rev (f : UnitIntervalRealPath) := f.comp freeBridgeReverseClock
  have mR : Measurable Rev := (ContinuousMap.continuous_precomp _).measurable
  have hR (N : ℕ) : (pinnedFreeGammaPathLaw N (q N) (hq N) (initial' N) (b N) (a N)).map (unitPathLeftPrefix s) =
      (P N).map (unitPathRightPrefix s) := by
    rw [←show (P N).map Rev = _ from map_pinnedFreeGammaPathLaw_reverse N (q N) (hq N) (initial N) (a N) (b N)]
    apply Subtype.ext
    change ((P N : Measure UnitIntervalRealPath).map Rev).map (unitPathLeftPrefix s) =
      (P N : Measure UnitIntervalRealPath).map (unitPathRightPrefix s)
    rw [Measure.map_map (continuous_unitPathLeftPrefix s).measurable mR]
    congr 1
    funext f
    ext u
    change f (freeBridgeReverseClock (unitPathLeftClock s u)) = f (unitPathRightClock s u)
    congr 1
    apply Subtype.ext
    rw [freeBridgeReverseClock_apply]
    change 1-(1/2:ℝ)*u.val = 1-(1-1/2)*u.val
    ring
  have htR' : Tendsto (fun N => (P N).map (unitPathRightPrefix s)) atTop
      (𝓝 ((unitBrownianBridgeLaw T b₀ a₀).map (unitPathLeftPrefix s))) := htR.congr hR
  have hT₁ := isTightMeasureSet_range_of_weak_limit htL
  have hT₂ := isTightMeasureSet_range_of_weak_limit htR'
  exact tendsto_unitPathLaw_of_prefix_tightness P Q hs₀ hs₁ hT₁ hT₂
    (tendsto_pinnedFreeGammaPathLaw_all_positions initial q hq T hT ht a b a₀ b₀ ha hb)

end HalfSpaceKPZ.Polymer
