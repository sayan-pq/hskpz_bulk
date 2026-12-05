module

public import HalfSpaceKPZ.Polymer.HalfSpaceFreeBridgePathGeometry
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Fixed interior marginals of finite pinned free gamma bridges -/

noncomputable section

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The full interpolated finite bridge with its exact endpoint normalization. -/
@[expose] def pinnedFreeGammaPathLaw (N m : ℕ) (hm : 0 < m) (initial : Bool) (a b : ℝ) :
    ProbabilityMeasure UnitIntervalRealPath := by
  let θ := freeLogGammaShape N
  let z := ENNReal.ofReal (freeLogGammaBlockDensity θ ((m+1)/2) ((m+1)%2!=0) initial (b-a))
  let μ := pinnedFreeGammaPositionLaw θ m initial a b z
  let f := freeGammaBridgeIncrements (m := m) a
  have hF := (measurePreserving_freeGammaBridgeIncrements m a).measurable
  have hμ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).1 (by
    rw [show μ.map f = _ from map_freeGammaBridgeIncrements_pinnedFreeGammaPositionLaw θ m initial a b z]
    exact pinnedFreeGammaIncrementLaw_isProbabilityMeasure (freeLogGammaShape_pos N) hm initial (b-a))
  exact ⟨μ.map (freeGammaPositionPath m a b),
    (Measure.isProbabilityMeasure_map_iff (measurable_freeGammaPositionPath _ _ _).aemeasurable).2 hμ⟩

private theorem pinnedFreeGammaPathLaw_prefix_apply (m n : ℕ) (a b : ℝ) (z : Fin (m+n) → ℝ) :
    unitPathLeftPrefix (freeGammaPrefixRatio m (n+1)) (freeGammaPositionPath (m+n) a b z) =
      freeGammaFinitePath m (fun i => freeGammaBridgeIncrements a z (Fin.castAdd n i)) + ContinuousMap.const _ a := by
  let q (i : Fin (m+n+1)) := freeGammaBridgeVertices a b z i.succ-freeGammaBridgeVertices a b z i.castSucc
  have h := unitPathLeftPrefix_freeGammaFinitePath m (n+1) (by omega) q
  have he (i : Fin m) : q (Fin.castAdd (n+1) i) = freeGammaBridgeIncrements a z (Fin.castAdd n i) := by
    have hIn : (Fin.castAdd (n+1) i : Fin (m+n+1)) = (Fin.castAdd n i).castSucc := rfl
    rw [hIn]
    unfold q
    rw [←Fin.castSucc_succ,freeGammaBridgeVertices_castSucc,freeGammaBridgeVertices_castSucc]
    rfl
  ext u
  change freeGammaFinitePath (m+n+1) q (unitPathLeftClock (freeGammaPrefixRatio m (n+1)) u)+a = _
  refine (congrArg (fun p : UnitIntervalRealPath => p u+a) h).trans ?_
  rw [show (fun i => q (Fin.castAdd (n+1) i)) = _ from funext he]
  rfl

/-- The law of the actual interpolated left prefix at its lattice cut is the
relative pinned-prefix law translated by the deterministic starting height. -/
theorem map_pinnedFreeGammaPathLaw_prefix (N m n : ℕ) (hn : 0 < n) (initial : Bool) (a b : ℝ) :
    (pinnedFreeGammaPathLaw N (m+n) (by omega) initial a b).map
      (unitPathLeftPrefix (freeGammaPrefixRatio m (n+1))) =
    (pinnedFreeGammaPrefixPathLaw N m n hn initial (b-a)).map
      (fun p => p+ContinuousMap.const _ a) := by
  apply Subtype.ext
  let θ := freeLogGammaShape N
  let Z := ENNReal.ofReal (freeLogGammaBlockDensity θ ((m+n+1)/2) ((m+n+1)%2!=0) initial (b-a))
  let μ := pinnedFreeGammaPositionLaw θ (m+n) initial a b Z
  let ν := pinnedFreeGammaIncrementLaw θ (m+n) initial (b-a) Z
  let H (p : UnitIntervalRealPath) := p+ContinuousMap.const _ a
  let F (x : Fin (m+n) → ℝ) := freeGammaFinitePath m (fun i => x (Fin.castAdd n i))
  have mH : Measurable H := (continuous_id.add continuous_const).measurable
  have mF : Measurable F := (measurable_freeGammaFinitePath _).comp
    (Measurable.of_eval fun i => measurable_pi_apply (Fin.castAdd n i))
  have mK : Measurable (freeGammaBridgeIncrements (m := m+n) a) :=
    (measurePreserving_freeGammaBridgeIncrements _ _).measurable
  let r := freeGammaPrefixRatio m (n+1)
  change (μ.map (freeGammaPositionPath _ a b)).map (unitPathLeftPrefix r) = (ν.map F).map H
  rw [Measure.map_map (continuous_unitPathLeftPrefix r).measurable (measurable_freeGammaPositionPath _ _ _),
    ←show μ.map (freeGammaBridgeIncrements a) = ν from
      map_freeGammaBridgeIncrements_pinnedFreeGammaPositionLaw θ (m+n) initial a b Z,
    Measure.map_map mF mK,Measure.map_map mH (mF.comp mK)]
  congr 1
  funext z
  exact pinnedFreeGammaPathLaw_prefix_apply m n a b z

/-- Continuous mapping with a convergent deterministic parameter, for varying
path measures. -/
theorem tendsto_probabilityMeasure_map_param {S E F : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    [Nonempty S] [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    {P : ℕ → ProbabilityMeasure S} {Q : ProbabilityMeasure S} (hP : Tendsto P atTop (𝓝 Q))
    {e : ℕ → E} {e₀ : E} (he : Tendsto e atTop (𝓝 e₀)) (g : S × E → F) (hg : Continuous g) :
    Tendsto (fun N => (P N).map (fun s => g (s,e N))) atTop (𝓝 (Q.map (fun s => g (s,e₀)))) := by
  let μ (N : ℕ) := (P N : Measure S)
  let ν := (Q : Measure S)
  let _ : Nonempty E := ⟨e₀⟩
  let (N : ℕ) : IsProbabilityMeasure (μ N) := (P N).prop
  let _ : IsProbabilityMeasure ν := Q.prop
  let f (s : S) := (s,e₀)
  have mf : Measurable f := measurable_id.prodMk measurable_const
  have hF : TendstoInDistribution (fun _ => f) atTop f μ ν := by
    refine ⟨fun _ => mf.aemeasurable,mf.aemeasurable,?_⟩
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P Q hP (continuous_id.prodMk continuous_const)
  have hF' : TendstoInDistribution (fun N s => (s,e N)) atTop f μ ν := by
    apply tendstoInDistribution_of_coupled_dist hF (fun _ => mf) (fun _ => measurable_id.prodMk measurable_const)
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(Metric.tendsto_nhds.mp he) ε hε] with N hN
    have heq : {s | ε ≤ dist (f s) (s,e N)} = ∅ := by
      ext s
      rw [mem_ofPred_eq,show dist (f s) (s,e N) = dist (e N) e₀ by
        simp [f,Prod.dist_eq,dist_comm e₀]]
      simp [(not_le.mpr hN)]
    change 0 = (μ N).real {s | ε ≤ dist (f s) (s,e N)}
    rw [heq,measureReal_empty]
  exact (hF'.continuous_comp hg).tendsto

/-- Interior finite-dimensional convergence at a moving lattice cut. Sample
fractions may vary with the bridge length. The limiting observations lie
strictly before the continuum cut. -/
theorem tendsto_pinnedFreeGammaPathLaw_positions_of_cut {J : Type*} [Fintype J]
    (initial : ℕ → Bool) (m n : ℕ → ℕ) (hn : ∀ N, 0 < n N)
    (L R : ℝ≥0) (hL : 0 < L) (hR : 0 < R)
    (hm : Tendsto (fun N => freeLogGammaMesh N*m N) atTop (𝓝 (L:ℝ)))
    (hrem : Tendsto (fun N => freeLogGammaMesh N*(n N+1:ℕ)) atTop (𝓝 (R:ℝ)))
    (a b : ℕ → ℝ) (a₀ b₀ : ℝ) (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (u : ℕ → J → Set.Icc (0:ℝ) 1) (u₀ : J → Set.Icc (0:ℝ) 1) (hu : ∀ j, Tendsto (fun N => u N j) atTop (𝓝 (u₀ j)))
    (hInterior : ∀ j, (u₀ j).val < (L:ℝ)/((L:ℝ)+R)) :
    Tendsto (fun N => (pinnedFreeGammaPathLaw N (m N+n N) (by have := hn N; omega) (initial N) (a N) (b N)).map
      (fun f j => f (u N j))) atTop
      (𝓝 (brownianPathLaw.toProbabilityMeasure.map (fun p j =>
        brownianBridgePath (L+R) a₀ b₀ p ((L+R)*(u₀ j).val.toNNReal)))) := by
  let T := L+R
  let r (N : ℕ) := freeGammaPrefixRatio (m N) (n N+1)
  let r₀ : ℝ := (L:ℝ)/((L:ℝ)+R)
  have hr₀ : 0 < r₀ := div_pos hL (by positivity)
  have hr : Tendsto (fun N => (r N).val) atTop (𝓝 r₀) := by
    have ht := hm.div (hm.add hrem) (show (L:ℝ)+R ≠ 0 by positivity)
    apply ht.congr'
    exact Eventually.of_forall fun N => by
      have hδ : freeLogGammaMesh N ≠ 0 := by unfold freeLogGammaMesh; positivity
      have hT : ((m N+(n N+1):ℕ):ℝ) ≠ 0 := by exact_mod_cast (show 0 < m N+(n N+1) by omega).ne'
      change (freeLogGammaMesh N*(m N:ℝ))/(freeLogGammaMesh N*m N+freeLogGammaMesh N*(↑(n N+1):ℝ)) = _
      rw [←mul_add,←Nat.cast_add]
      change _ = (m N:ℝ)/(↑(m N+(n N+1):ℕ):ℝ)
      field_simp
  let c (N : ℕ) (j : J) : Set.Icc (0:ℝ) 1 :=
    ⟨min 1 ((u N j).val/(r N).val),le_min zero_le_one (div_nonneg (u N j).property.1 (r N).property.1),min_le_left _ _⟩
  let c₀ (j : J) : Set.Icc (0:ℝ) 1 :=
    ⟨(u₀ j).val/r₀,div_nonneg (u₀ j).property.1 hr₀.le,(div_le_one hr₀).2 (hInterior j).le⟩
  have hc : Tendsto c atTop (𝓝 c₀) := by
    rw [tendsto_pi_nhds]
    intro j
    apply tendsto_subtype_rng.2
    have hj := tendsto_subtype_rng.1 (hu j)
    have hdiv := hj.div hr hr₀.ne'
    have hv := (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))).min hdiv
    change Tendsto (fun N => min 1 ((u N j).val/(r N).val)) atTop (𝓝 ((u₀ j).val/r₀))
    have hj' : (u₀ j).val/r₀ ≤ 1 := (c₀ j).property.2
    rw [min_eq_right hj'] at hv
    exact hv
  let P (N : ℕ) := pinnedFreeGammaPrefixPathLaw N (m N) (n N) (hn N) (initial N) (b N-a N)
  let B := brownianPathLaw.toProbabilityMeasure.map (scaledUnitBrownianPath L ∘ brownianBridgePath T 0 (b₀-a₀))
  have hP : Tendsto P atTop (𝓝 B) := tendsto_pinnedFreeGammaPrefixPathLaw initial m n hn L R hL hR hm hrem
    (fun N => b N-a N) (b₀-a₀) (hb.sub ha)
  let g (v : UnitIntervalRealPath × ((J → Set.Icc (0:ℝ) 1) × ℝ)) (j : J) := v.1 (v.2.1 j)+v.2.2
  have hg : Continuous g := continuous_pi fun j =>
    (continuous_eval.comp (continuous_fst.prodMk ((continuous_apply j).comp (continuous_fst.comp continuous_snd)))).add
      (continuous_snd.comp continuous_snd)
  have h := tendsto_probabilityMeasure_map_param hP (hc.prodMk_nhds ha) g hg
  have he : ∀ᶠ N in atTop, ∀ j, (u N j).val ≤ (r N).val :=
    Filter.eventually_all.2 fun j => ((tendsto_subtype_rng.1 (hu j)).eventually_lt hr (hInterior j)).mono
      (fun _ hN => hN.le)
  have hEvent : ∀ᶠ N in atTop, 0 < (r N).val := hr.eventually_const_lt hr₀
  have hLimit : brownianPathLaw.toProbabilityMeasure.map (fun p j =>
      brownianBridgePath (L+R) a₀ b₀ p ((L+R)*(u₀ j).val.toNNReal)) = B.map (fun s => g (s,(c₀,a₀))) := by
    apply Subtype.ext
    change brownianPathLaw.map (fun p : C(ℝ≥0,ℝ) => fun j =>
      brownianBridgePath T a₀ b₀ p (T*(u₀ j).val.toNNReal)) =
      (brownianPathLaw.map (scaledUnitBrownianPath L ∘ brownianBridgePath T 0 (b₀-a₀))).map (fun s => g (s,(c₀,a₀)))
    have hG : Measurable (fun s => g (s,(c₀,a₀))) := (hg.comp (continuous_id.prodMk continuous_const)).measurable
    have hB : Measurable (scaledUnitBrownianPath L ∘ brownianBridgePath T 0 (b₀-a₀)) :=
      (ContinuousMap.continuous_precomp _).measurable.comp (measurable_brownianBridgePath _ _ _)
    rw [Measure.map_map hG hB]
    congr 1
    funext p j
    have hTime : L*(c₀ j).val.toNNReal = T*(u₀ j).val.toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_mul,NNReal.coe_mul,Real.coe_toNNReal _ (c₀ j).property.1,Real.coe_toNNReal _ (u₀ j).property.1]
      change (L:ℝ)*((u₀ j).val/((L:ℝ)/((L:ℝ)+R))) = ((L:ℝ)+R)*(u₀ j).val
      field_simp
    change brownianBridgePath T a₀ b₀ p (T*(u₀ j).val.toNNReal) =
      brownianBridgePath T 0 (b₀-a₀) p (L*(c₀ j).val.toNNReal)+a₀
    rw [hTime]
    simp only [brownianBridgePath,ContinuousMap.coe_mk,bridge,zero_add,sub_zero]
    ring
  rw [hLimit]
  apply h.congr'
  filter_upwards [he,hEvent] with N hN hpos
  let W (f : UnitIntervalRealPath) := fun j => f (c N j)
  let H (f : UnitIntervalRealPath) := f+ContinuousMap.const _ (a N)
  let S := pinnedFreeGammaPathLaw N (m N+n N) (by have := hn N; omega) (initial N) (a N) (b N)
  have mW : Measurable W := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  have mH : Measurable H := (continuous_id.add continuous_const).measurable
  have hW (f : UnitIntervalRealPath) (j : J) : W (unitPathLeftPrefix (r N) f) j = f (u N j) := by
    change f (unitPathLeftClock (r N) (c N j)) = f (u N j)
    congr 1
    apply Subtype.ext
    change (r N).val*min 1 ((u N j).val/(r N).val) = (u N j).val
    rw [min_eq_right ((div_le_one hpos).2 (hN j))]
    field_simp
  have hSplit : S.map (unitPathLeftPrefix (r N)) = (P N).map H :=
    map_pinnedFreeGammaPathLaw_prefix N (m N) (n N) (hn N) (initial N) (a N) (b N)
  apply Subtype.ext
  change (P N : Measure UnitIntervalRealPath).map (fun s => g (s,(c N,a N))) =
    (S : Measure UnitIntervalRealPath).map (fun f j => f (u N j))
  calc
    _ = ((P N : Measure _).map H).map W := (Measure.map_map mW mH).symm
    _ = _ := by
      rw [show ((P N : Measure _).map H) = (S : Measure _).map (unitPathLeftPrefix (r N)) from
        congrArg (fun p : ProbabilityMeasure UnitIntervalRealPath => (p : Measure UnitIntervalRealPath)) hSplit.symm]
      rw [Measure.map_map mW (continuous_unitPathLeftPrefix _).measurable]
      congr 1
      funext f j
      exact hW f j

end HalfSpaceKPZ.Polymer
