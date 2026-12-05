module

public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaMovingWindow
public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGaussianPrefix

/-! # Continuous moving-window limits for pinned free gamma prefixes -/

noncomputable section

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

private def extendGammaIncrements {m : ℕ} (i : ℕ) (x : Fin m → ℝ) : ℝ :=
  if h : i < m then x ⟨i,h⟩ else 0

/-- Interpolate `m` free increments, using the unit interval for the time
parameter. Starts from zero. -/
@[expose] def freeGammaFinitePath (m : ℕ) (x : Fin m → ℝ) : UnitIntervalRealPath :=
  scaledUnitFreePath m (polygonalFreeWalk (fun i x => if h : i<m then x ⟨i,h⟩ else 0)
    m 1 0 x)

theorem measurable_freeGammaFinitePath (m : ℕ) : Measurable (freeGammaFinitePath m) := by
  have hm (i : ℕ) : Measurable (extendGammaIncrements (m := m) i) := by
    unfold extendGammaIncrements
    split
    · exact measurable_pi_apply _
    · exact measurable_const
  exact (ContinuousMap.continuous_precomp _).measurable.comp (measurable_polygonalFreeWalk _ hm _ _ _)

theorem freeGammaFinitePath_endpoint (m : ℕ) (x : Fin m → ℝ) :
    freeGammaFinitePath m x ⟨1,zero_le_one,le_rfl⟩ = ∑ i,x i := by
  let X := extendGammaIncrements (m := m)
  have h := polygonalFreeWalk_apply_floor X m one_pos 0 x (t := m) (Nat.cast_nonneg _) (by simp)
  change polygonalFreeWalk X m 1 0 x ((m:ℝ)*1) = _
  rw [mul_one]
  have he : polygonalFreeWalk X m 1 0 x m = ∑ i ∈ range m, X i x := by
    simpa using h
  rw [he,←Fin.sum_univ_eq_sum_range (fun i : ℕ => X i x)]
  apply Finset.sum_congr rfl
  intro i hi
  simp [X,extendGammaIncrements]

/-- The shape used by the free half-space Gibbs block, with a harmless positive
finite-row extension. -/
@[expose] def freeLogGammaShape (N : ℕ) : ℝ := max 1 (√(N:ℝ)+1/2)

theorem freeLogGammaShape_pos (N : ℕ) : 0 < freeLogGammaShape N :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem tendsto_freeLogGammaShape : Tendsto freeLogGammaShape atTop atTop :=
  tendsto_atTop_mono (fun _ => le_max_right _ _) (tendsto_atTop_add_const_right _ _
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))

private theorem tendsto_freeLogGammaShape_mul_mesh :
    Tendsto (fun N => freeLogGammaShape N*freeLogGammaMesh N) atTop (𝓝 1) := by
  have hs : Tendsto (fun N : ℕ => √(N:ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hf := ((tendsto_pos_div_offset_atTop (1/2)).comp hs).inv₀ (by norm_num)
  rw [inv_one] at hf
  apply hf.congr'
  filter_upwards [hs.eventually_ge_atTop 1] with N hN
  have hh : 1 ≤ √(N:ℝ)+1/2 := by linarith
  change (√(N:ℝ)/(√(N:ℝ)+1/2))⁻¹ = freeLogGammaShape N*freeLogGammaMesh N
  rw [freeLogGammaShape,freeLogGammaMesh,max_eq_right hN,max_eq_right hh,inv_div,div_eq_mul_inv]

/-- The half-step parity correction contributes at most one half-step to the
physical duration of a remainder block. -/
theorem tendsto_freeLogGammaPairs_per_shape {k : ℕ → ℕ} {d : ℝ}
    (hk : Tendsto (fun N => freeLogGammaMesh N*k N) atTop (𝓝 d)) :
    Tendsto (fun N => (↑(k N/2):ℝ)/freeLogGammaShape N) atTop (𝓝 (d/2)) := by
  let δ := freeLogGammaMesh
  have hδ (N : ℕ) : 0 < δ N := by unfold δ freeLogGammaMesh; positivity
  have hinv : Tendsto δ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_mono (fun _ => le_max_right _ _) (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  have hRem : Tendsto (fun N => δ N*(↑(k N%2):ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero (fun N => mul_nonneg (hδ N).le (Nat.cast_nonneg _)) _ hinv
    intro N
    have hk' : (↑(k N%2):ℝ) ≤ 1 := by exact_mod_cast (show k N%2 ≤ 1 by omega)
    exact mul_le_of_le_one_right (hδ N).le hk'
  have hh := ((hk.sub hRem).div_const 2).div tendsto_freeLogGammaShape_mul_mesh (by norm_num)
  simp only [sub_zero,div_one] at hh
  apply hh.congr'
  exact Eventually.of_forall fun N => by
    have hNat : (k N:ℝ) = 2*(↑(k N/2):ℝ)+(↑(k N%2):ℝ) := by exact_mod_cast (show k N=2*(k N/2)+k N%2 by omega)
    change (((δ N*(k N:ℝ)-δ N*(↑(k N%2):ℝ))/2)/(freeLogGammaShape N*δ N)) = _
    rw [hNat]
    field_simp [(hδ N).ne',(freeLogGammaShape_pos N).ne']
    ring

/-- Free path law on the finite increment coordinates used in the pinned
bridge density. -/
@[expose] def freeGammaFinitePathLaw (N m : ℕ) (initial : Bool) : ProbabilityMeasure UnitIntervalRealPath :=
  ⟨(freeGammaIncrementProduct (freeLogGammaShape N) initial m).map (freeGammaFinitePath m),
    (Measure.isProbabilityMeasure_map_iff (measurable_freeGammaFinitePath m).aemeasurable).2
      (freeGammaIncrementProduct_isProbabilityMeasure (freeLogGammaShape_pos N) initial m)⟩

theorem tendsto_freeGammaFinitePathLaw (initial : ℕ → Bool) (m : ℕ → ℕ) (L : ℝ≥0)
    (hm : Tendsto (fun N => freeLogGammaMesh N*m N) atTop (𝓝 (L:ℝ))) :
    Tendsto (fun N => freeGammaFinitePathLaw N (m N) (initial N)) atTop
      (𝓝 (brownianPathLaw.toProbabilityMeasure.map (scaledUnitBrownianPath L))) := by
  have h := tendstoInDistribution_freeLogGammaWalk_movingWindow initial m L hm
  apply h.tendsto.congr'
  filter_upwards with N
  apply Subtype.ext
  let F (ω : ℕ → ℝ) (i : Fin (m N)) := freeLogGammaWalkStep N (initial N) i.val ω
  have mF : Measurable F := Measurable.of_eval fun i => by unfold F freeLogGammaWalkStep; fun_prop
  change (gammaRowLaw (1/2) N).map _ = (freeGammaIncrementProduct (freeLogGammaShape N) (initial N) (m N)).map _
  rw [freeLogGammaShape,←map_freeLogGammaWalkStep_vector N (m N) (initial N),
    Measure.map_map (measurable_freeGammaFinitePath _) mF]
  congr 1
  funext ω
  ext u
  change (0+∑ i ∈ range (m N), stepFraction ((freeLogGammaMesh N*(m N:ℝ))*u.val/freeLogGammaMesh N) i*
      freeLogGammaWalkStep N (initial N) i ω) =
    0+∑ i ∈ range (m N), stepFraction (((m N:ℝ)*u.val)/1) i*extendGammaIncrements i (F ω)
  have hδ : freeLogGammaMesh N ≠ 0 := by unfold freeLogGammaMesh; positivity
  rw [show (freeLogGammaMesh N*(m N:ℝ))*u.val/freeLogGammaMesh N = ((m N:ℝ)*u.val)/1 by field_simp]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp [extendGammaIncrements,F,mem_range.mp hi]

/-- The path of the first `m` free steps of the pinned bridge, with `n+1`
steps left to the final endpoint. The final total normalizer is exact. -/
@[expose] def pinnedFreeGammaPrefixPathLaw (N m n : ℕ) (hn : 0 < n) (initial : Bool) (d : ℝ) :
    ProbabilityMeasure UnitIntervalRealPath := by
  let θ := freeLogGammaShape N
  let Z := ENNReal.ofReal (freeLogGammaBlockDensity θ ((m+n+1)/2) ((m+n+1)%2!=0) initial d)
  let μ := pinnedFreeGammaIncrementLaw θ (m+n) initial d Z
  let I (x : Fin (m+n) → ℝ) := freeGammaFinitePath m (fun i => x (Fin.castAdd n i))
  have hI : Measurable I := (measurable_freeGammaFinitePath m).comp
    (Measurable.of_eval fun i => measurable_pi_apply (Fin.castAdd n i))
  exact ⟨μ.map I,(Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2
    (pinnedFreeGammaIncrementLaw_isProbabilityMeasure (freeLogGammaShape_pos N) (by omega) initial d)⟩

/-- Weak convergence of the actual continuous pinned prefix under moving
physical cut and moving endpoint displacement. Both lattice parities may vary. -/
theorem tendsto_pinnedFreeGammaPrefixPathLaw (initial : ℕ → Bool) (m n : ℕ → ℕ) (hn : ∀ N, 0 < n N)
    (L R : ℝ≥0) (hL : 0 < L) (hR : 0 < R)
    (hm : Tendsto (fun N => freeLogGammaMesh N*m N) atTop (𝓝 (L:ℝ)))
    (hrem : Tendsto (fun N => freeLogGammaMesh N*(n N+1:ℕ)) atTop (𝓝 (R:ℝ)))
    (d : ℕ → ℝ) (d₀ : ℝ) (hd : Tendsto d atTop (𝓝 d₀)) :
    Tendsto (fun N => pinnedFreeGammaPrefixPathLaw N (m N) (n N) (hn N) (initial N) (d N)) atTop
      (𝓝 (brownianPathLaw.toProbabilityMeasure.map (scaledUnitBrownianPath L ∘ brownianBridgePath (L+R) 0 d₀))) := by
  let u₁ : Set.Icc (0:ℝ) 1 := ⟨1,zero_le_one,le_rfl⟩
  let endpoint : C(UnitIntervalRealPath,ℝ) := ⟨fun p => p u₁,continuous_eval_const u₁⟩
  let μ (N : ℕ) := freeGammaFinitePathLaw N (m N) (initial N)
  let μ₀ := brownianPathLaw.toProbabilityMeasure.map (scaledUnitBrownianPath L)
  have hμ : Tendsto μ atTop (𝓝 μ₀) := tendsto_freeGammaFinitePathLaw initial m L hm
  have hpair := tendsto_freeLogGammaPairs_per_shape hrem
  have h := tendsto_freeLogGammaBridge_prefix_tilt hμ endpoint freeLogGammaShape freeLogGammaShape_pos
    tendsto_freeLogGammaShape (fun N => (n N+1)/2) (fun N => (n N+1)%2!=0)
    (fun N => freeLogGammaOrientation (initial N) (m N)) (show (0:ℝ)<(R:ℝ) from hR) hpair d d₀ hd
  convert h using 2
  · rename_i N
    apply Subtype.ext
    exact map_pinnedFreeGammaPrefix_eq_probabilityTilt (freeLogGammaShape_pos N) (m N) (n N) (hn N)
      (initial N) (d N) (freeGammaFinitePath (m N)) (measurable_freeGammaFinitePath _) endpoint
      (freeGammaFinitePath_endpoint _)
  · apply Subtype.ext
    have hLT : L<L+R := lt_add_of_pos_right _ hR
    have hG := map_brownianBridge_unitPrefix_eq_probabilityTilt (L+R) L hL hLT d₀
    change brownianPathLaw.map (scaledUnitBrownianPath L ∘ brownianBridgePath (L+R) 0 d₀) = _
    have hCov (s : ℝ≥0) (hs : 0 < (s:ℝ)) (he : s=R) :
        probabilityTilt μ₀ (gaussianBridgeEndpointWeight endpoint s hs d₀)
          (gaussianBridgeEndpointWeight_pos endpoint s hs d₀) =
        probabilityTilt μ₀ (gaussianBridgeEndpointWeight endpoint R (show (0:ℝ)<(R:ℝ) from hR) d₀)
          (gaussianBridgeEndpointWeight_pos endpoint R (show (0:ℝ)<(R:ℝ) from hR) d₀) := by
      subst s
      rfl
    dsimp only at hG
    exact hG.trans (congrArg (fun P : ProbabilityMeasure UnitIntervalRealPath => (P : Measure UnitIntervalRealPath))
      (hCov (L+R-L) _ (add_tsub_cancel_left L R)))

end HalfSpaceKPZ.Polymer
