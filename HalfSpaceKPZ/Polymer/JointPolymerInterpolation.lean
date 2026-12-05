module

public import HalfSpaceKPZ.Polymer.PolymerOrder
public import HalfSpaceKPZ.Probability.WeakConvergenceVaryingMap
public import HalfSpaceKPZ.Probability.MultiLinearInterpolationMoments

/-! # Finite-dimensional limits for interpolated lattice partitions -/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators Topology

namespace HalfSpaceKPZ.Polymer

/-- Interpolation at finitely many endpoints preserves the mixed limit.
Each evaluation is a convex combination of finitely many nearby mesh
values. The weights and the choice of vertices can vary with the mesh. -/
theorem tendstoInDistribution_jointLogGammaPolymer_convexCorners
    {I J : Type*} [Fintype I] [Fintype J] [Nonempty J] (d : I → WalkLimitInput)
    (p q : I → J → ℕ → EvenSite)
    (hp : ∀ i j, Tendsto (fun N ↦ scaledWalkSite N (p i j N)) atTop (𝓝 (d i).a))
    (hq : ∀ i j, Tendsto (fun N ↦ scaledWalkSite N (q i j N)) atTop (𝓝 (d i).b))
    (hDom : ∀ i j, ∀ᶠ N in atTop,
      walkSpatialDomain (d i).kind (position (p i j N)) ∧
      walkSpatialDomain (d i).kind (position (q i j N)))
    (w : ℕ → I → J → ℝ) (hw : ∀ N i j, 0 ≤ w N i j)
    (hSum : ∀ N i, ∑ j, w N i j = 1) :
    TendstoInDistribution
      (fun N ω i ↦ ∑ j, w N i j *
        normalizedLogGammaPartition N (d i).kind (d i).alpha (p i j N) (q i j N) ω)
      atTop (fun ω i ↦ (d i).she ω)
      (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw := by
  classical
  let e (ij : I × J) : WalkLimitInput := {d ij.1 with
    p := p ij.1 ij.2
    q := q ij.1 ij.2
    start_limit := hp ij.1 ij.2
    end_limit := hq ij.1 ij.2
    lattice_domain := hDom ij.1 ij.2}
  have hCorner := (tendstoInDistribution_jointLogGammaPolymer e).continuous_comp
    (PiLp.continuous_ofLp 2 (fun _ : I × J ↦ ℝ))
  let X (N : ℕ) (ω : Environment) (ij : I × J) :=
    normalizedLogGammaPartition N (d ij.1).kind (d ij.1).alpha (p ij.1 ij.2 N) (q ij.1 ij.2 N) ω
  let Z (ω : NoiseTests → ℝ) (ij : I × J) := (d ij.1).she ω
  let Y (ω : NoiseTests → ℝ) (i : I) := (d i).she ω
  change TendstoInDistribution X atTop Z (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw at hCorner
  let g (N : ℕ) (x : I × J → ℝ) (i : I) := ∑ j, w N i j * x (i,j)
  have mg (N : ℕ) : Measurable (g N) := by unfold g; fun_prop
  let j₀ : J := Classical.choice inferInstance
  let f (x : I × J → ℝ) (i : I) := x (i,j₀)
  have mf : Measurable f := Measurable.of_eval fun i ↦ measurable_pi_apply (i,j₀)
  let ρ (N : ℕ) := ((environmentLaw (latticeTheta N)).map (X N)).toProbabilityMeasure
  let ρ₀ := (whiteNoiseLaw.map Z).toProbabilityMeasure
  have hdiag : ∀ᵐ x ∂ρ₀.toMeasure, ∀ i j, x (i,j) = f x i := by
    rw [show ρ₀.toMeasure = whiteNoiseLaw.map Z from Measure.coe_toProbabilityMeasure _]
    apply (ae_map_iff hCorner.aemeasurable_limit ?_).2 (ae_of_all _ fun _ _ _ ↦ rfl)
    have h : MeasurableSet (⋂ i : I, ⋂ j : J, {x | x (i,j) = f x i}) :=
      MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        measurableSet_eq_fun (measurable_pi_apply (i,j)) ((measurable_pi_apply i).comp mf)
    convert h using 1
    ext x
    simp
  have hVary : ∀ᵐ x ∂ρ₀.toMeasure,
      Tendsto (fun u : ℕ × (I × J → ℝ) ↦ g u.1 u.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) := by
    filter_upwards [hdiag] with x hx
    apply tendsto_pi_nhds.mpr
    intro i
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    refine eventually_prod_iff.mpr ⟨fun _ ↦ True,by simp,fun y ↦ ∀ j, dist (y (i,j)) (x (i,j)) < ε/2,?_,?_⟩
    · refine eventually_all.mpr fun j ↦ ?_
      exact (Metric.tendsto_nhds.mp ((continuous_apply (i,j)).continuousAt.tendsto (x := x))) _ (half_pos hε)
    · intro N _ y hy
      have hEq : g N y i-f x i = ∑ j, w N i j*(y (i,j)-x (i,j)) := by
        simp only [g,mul_sub,Finset.sum_sub_distrib,hx]
        rw [← Finset.sum_mul,hSum,one_mul]
      rw [Real.dist_eq,hEq]
      calc
        _ ≤ ∑ j, |w N i j*(y (i,j)-x (i,j))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, w N i j*(ε/2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul,abs_of_nonneg (hw N i j),← Real.dist_eq]
          exact mul_le_mul_of_nonneg_left (hy j).le (hw N i j)
        _ = ε/2 := by rw [← Finset.sum_mul,hSum,one_mul]
        _ < ε := half_lt_self hε
  have hMap := tendsto_probabilityMeasure_map_of_ae_varying_continuous
    (μs := ρ) (μ := ρ₀) hCorner.tendsto g f mg mf hVary
  have hmY : AEMeasurable Y whiteNoiseLaw :=
    mf.comp_aemeasurable hCorner.aemeasurable_limit
  refine ⟨fun N ↦ (mg N).comp_aemeasurable (hCorner.forall_aemeasurable N),hmY,?_⟩
  convert hMap using 2
  · rename_i N
    apply Subtype.ext
    change (environmentLaw (latticeTheta N)).map (g N ∘ X N) =
      ((environmentLaw (latticeTheta N)).map (X N)).map (g N)
    exact (AEMeasurable.map_map_of_aemeasurable (mg N).aemeasurable
      (hCorner.forall_aemeasurable N)).symm
  · congr 1
    change whiteNoiseLaw.map (f ∘ Z) = (whiteNoiseLaw.map Z).map f
    exact (AEMeasurable.map_map_of_aemeasurable mf.aemeasurable hCorner.aemeasurable_limit).symm

abbrev PolymerMeshCorner := Fin 2 × Fin 2

/-- The two bits choose the spatial and temporal upper vertices of the
even space-time mesh cell containing the endpoint. -/
@[expose] noncomputable def polymerMeshVertex (N : ℕ) (a : ℝ × ℝ) (j : PolymerMeshCorner) :
    EvenSite :=
  let x : ℤ := ⌊a.1 * sqrt (N : ℝ) / 2⌋ + j.1.val
  let t : ℤ := ⌊a.2 * (N : ℝ) / 2⌋ + j.2.val
  ⟨(t+x,t-x),⟨x,by simp only [position]; ring⟩⟩

private theorem position_polymerMeshVertex (N : ℕ) (a : ℝ × ℝ) (j : PolymerMeshCorner) :
    position (polymerMeshVertex N a j) = position (approximateEvenSite N a)+2*(j.1.val:ℤ) := by
  rw [position_approximateEvenSite]
  simp only [polymerMeshVertex,position]
  ring

private theorem time_polymerMeshVertex (N : ℕ) (a : ℝ × ℝ) (j : PolymerMeshCorner) :
    time (polymerMeshVertex N a j) = time (approximateEvenSite N a)+2*(j.2.val:ℤ) := by
  rw [time_approximateEvenSite]
  simp only [polymerMeshVertex,time]
  ring

theorem tendsto_scaled_polymerMeshVertex (a : ℝ × ℝ) (j : PolymerMeshCorner) :
    Tendsto (fun N ↦ scaledWalkSite N (polymerMeshVertex N a j)) atTop (𝓝 a) := by
  have hA := tendsto_scaled_approximateEvenSite a
  have hs : Tendsto (fun N : ℕ ↦ (2*(j.1.val:ℝ))/sqrt (N:ℝ)) atTop (𝓝 0) :=
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
  have ht : Tendsto (fun N : ℕ ↦ (2*(j.2.val:ℝ))/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have how := hA.add (hs.prodMk_nhds ht)
  simp only [show ((0:ℝ),(0:ℝ)) = (0:ℝ × ℝ) by rfl,add_zero] at how
  convert how using 1
  ext N <;> simp only [scaledWalkSite,position_polymerMeshVertex,time_polymerMeshVertex,
    Prod.fst_add,Prod.snd_add,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,
    add_div]

private theorem polymerMeshVertex_in_domain {kind : WalkKind} (N : ℕ)
    {a : ℝ × ℝ} (ha : walkSpatialDomain kind a.1) (j : PolymerMeshCorner) :
    walkSpatialDomain kind (position (polymerMeshVertex N a j)) := by
  rcases ha with he|ha
  · exact Or.inl he
  · rw [position_polymerMeshVertex]
    exact Or.inr (add_nonneg (position_approximateEvenSite_nonneg N ha) (by positivity))

@[expose] noncomputable def meshAxisWeight (x : ℝ) (j : Fin 2) : ℝ :=
  ![1-Int.fract x,Int.fract x] j

private theorem meshAxisWeight_nonneg (x : ℝ) (j : Fin 2) : 0 ≤ meshAxisWeight x j := by
  fin_cases j
  · exact sub_nonneg.mpr (Int.fract_lt_one _).le
  · exact Int.fract_nonneg _

private theorem meshAxisWeight_sum (x : ℝ) : ∑ j, meshAxisWeight x j = 1 := by
  simp [Fin.sum_univ_two,meshAxisWeight]

@[expose] noncomputable def meshWeight (N : ℕ) (a : ℝ × ℝ) (j : PolymerMeshCorner) : ℝ :=
  meshAxisWeight (a.1 * sqrt (N : ℝ) / 2) j.1 * meshAxisWeight (a.2 * (N : ℝ) / 2) j.2

private theorem meshWeight_nonneg (N : ℕ) (a : ℝ × ℝ) (j : PolymerMeshCorner) :
    0 ≤ meshWeight N a j := mul_nonneg (meshAxisWeight_nonneg _ _) (meshAxisWeight_nonneg _ _)

private theorem meshWeight_sum (N : ℕ) (a : ℝ × ℝ) : ∑ j, meshWeight N a j = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [meshWeight,← Finset.mul_sum,meshAxisWeight_sum,mul_one]

/-- The four-coordinate multilinear interpolation on the physical mesh
of (2.6), evaluated at the two requested endpoints. -/
@[expose] noncomputable def interpolatedLogGammaPartition
    (N : ℕ) (kind : WalkKind) (α : ℝ) (a b : ℝ × ℝ) (ω : Environment) : ℝ :=
  ∑ j : PolymerMeshCorner × PolymerMeshCorner,
    (meshWeight N a j.1 * meshWeight N b j.2) *
      normalizedLogGammaPartition N kind α (polymerMeshVertex N a j.1) (polymerMeshVertex N b j.2) ω

@[expose] noncomputable def evenPolymerGridSite (x t : ℤ) : EvenSite :=
  ⟨(t+x,t-x),⟨x,by simp only [position]; ring⟩⟩

@[simp] theorem position_evenPolymerGridSite (x t : ℤ) :
    position (evenPolymerGridSite x t) = 2*x := by
  simp only [evenPolymerGridSite,position]
  ring

@[simp] theorem time_evenPolymerGridSite (x t : ℤ) :
    time (evenPolymerGridSite x t) = 2*t := by
  simp only [evenPolymerGridSite,time]
  ring

private theorem scaledWalkSite_gridCoordinates {N : ℕ} (hN : 0 < N) (p : EvenSite)
    {x t : ℤ} (hx : position p = x+x) (ht : time p = t+t) :
    (scaledWalkSite N p).1*sqrt (N:ℝ)/2 = (x:ℝ) ∧ (scaledWalkSite N p).2*(N:ℝ)/2 = (t:ℝ) := by
  constructor
  ·
    change ((position p:ℝ)/sqrt (N:ℝ))*sqrt (N:ℝ)/2 = _
    rw [div_mul_cancel₀ _ (sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne',hx]
    push_cast
    ring
  ·
    change ((time p:ℝ)/(N:ℝ))*(N:ℝ)/2 = _
    rw [div_mul_cancel₀ _ (Nat.cast_pos.mpr hN).ne',ht]
    push_cast
    ring

private theorem meshWeight_at_grid {N : ℕ} (hN : 0 < N) (p : EvenSite)
    (j : PolymerMeshCorner) :
    meshWeight N (scaledWalkSite N p) j = if j = (0,0) then 1 else 0 := by
  obtain ⟨x,hx⟩ := p.property
  obtain ⟨t,ht⟩ := (even_time_iff_even_position p).mpr p.property
  obtain ⟨hx',ht'⟩ := scaledWalkSite_gridCoordinates hN p hx ht
  rw [meshWeight,hx',ht']
  rcases j with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [meshAxisWeight]

private theorem polymerMeshVertex_at_grid {N : ℕ} (hN : 0 < N) (p : EvenSite) :
    polymerMeshVertex N (scaledWalkSite N p) (0,0) = p := by
  obtain ⟨x,hx⟩ := p.property
  obtain ⟨t,ht⟩ := (even_time_iff_even_position p).mpr p.property
  obtain ⟨hx',ht'⟩ := scaledWalkSite_gridCoordinates hN p hx ht
  apply Subtype.ext
  simp only [polymerMeshVertex,hx',ht',Int.floor_intCast,Fin.val_zero,Nat.cast_zero,add_zero]
  unfold position at hx
  unfold time at ht
  apply Prod.ext <;> omega

/-- On the exact physical mesh the continuous interpolant takes the
original normalized partition value. -/
theorem interpolatedLogGammaPartition_eq_at_evenSites {N : ℕ} (hN : 0 < N)
    (kind : WalkKind) (α : ℝ) (p q : EvenSite) (ω : Environment) :
    interpolatedLogGammaPartition N kind α (scaledWalkSite N p) (scaledWalkSite N q) ω =
      normalizedLogGammaPartition N kind α p q ω := by
  unfold interpolatedLogGammaPartition
  rw [Finset.sum_eq_single ((0,0),(0,0))]
  · simp only [meshWeight_at_grid hN,ite_true,mul_one,one_mul,polymerMeshVertex_at_grid hN]
  · intro j hj hn
    by_cases hJ : j.1 = (0,0)
    · have h₂ : j.2 ≠ (0,0) := fun h₂ ↦ hn (Prod.ext hJ h₂)
      simp only [meshWeight_at_grid hN,h₂,ite_false,mul_zero,zero_mul]
    · simp only [meshWeight_at_grid hN,hJ,ite_false,zero_mul]
  · simp

private noncomputable def linearInterpolatePair (f : ℤ → ℤ → ℝ) (x : ℝ × ℝ) : ℝ :=
  linearInterpolate (fun i ↦ linearInterpolate (f i) x.2) x.1

private theorem continuous_linearInterpolatePair_parameter {E : Type*} [TopologicalSpace E]
    (f : ℤ → ℤ → E → ℝ) (hf : ∀ i j, Continuous (f i j)) :
    Continuous (fun p : (ℝ × ℝ) × E ↦ linearInterpolatePair (fun i j ↦ f i j p.2) p.1) := by
  have h (i : ℤ) := continuous_linearInterpolate_parameter (f i) (hf i)
  exact (continuous_linearInterpolate_parameter _ h).comp
    (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))

private theorem linearInterpolate_eq_sum (f : ℤ → ℝ) (x : ℝ) :
    linearInterpolate f x = ∑ j : Fin 2, meshAxisWeight x j * f (⌊x⌋ + j.val) := by
  rw [Fin.sum_univ_two,linearInterpolate]
  change f ⌊x⌋ + (x-(⌊x⌋:ℝ))*(f (⌊x⌋+1)-f ⌊x⌋) =
    (1-Int.fract x)*f (⌊x⌋+0)+Int.fract x*f (⌊x⌋+1)
  rw [add_zero,Int.fract]
  ring

private theorem linearInterpolatePair_eq_sum (f : ℤ → ℤ → ℝ) (x : ℝ × ℝ) :
    linearInterpolatePair f x = ∑ j : PolymerMeshCorner,
      meshAxisWeight x.1 j.1 * meshAxisWeight x.2 j.2 * f (⌊x.1⌋+j.1.val) (⌊x.2⌋+j.2.val) := by
  rw [linearInterpolatePair,linearInterpolate_eq_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [linearInterpolate_eq_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem linearInterpolatePair_iterated_eq_partition
    (N : ℕ) (kind : WalkKind) (α : ℝ) (ω : Environment) (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    let u (a : ℝ × ℝ) := (a.1*sqrt (N:ℝ)/2,a.2*(N:ℝ)/2)
    let f (i j k l : ℤ) := normalizedLogGammaPartition N kind α
      (evenPolymerGridSite i j) (evenPolymerGridSite k l) ω
    linearInterpolatePair (fun i j ↦ linearInterpolatePair (f i j) (u p.2)) (u p.1) =
      interpolatedLogGammaPartition N kind α p.1 p.2 ω := by
  dsimp only
  rw [linearInterpolatePair_eq_sum]
  conv_rhs => rw [interpolatedLogGammaPartition,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [linearInterpolatePair_eq_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  change meshWeight N p.1 j*(meshWeight N p.2 l*_) = (meshWeight N p.1 j*meshWeight N p.2 l)*_
  rw [mul_assoc]
  rfl

/-- The explicit corner average is iterated one-dimensional interpolation. -/
theorem interpolatedLogGammaPartition_eq_multilinear
    (N : ℕ) (kind : WalkKind) (α : ℝ) (a b : ℝ × ℝ) (ω : Environment) :
    interpolatedLogGammaPartition N kind α a b ω =
      multilinearInterpolate 4 (fun z ↦ normalizedLogGammaPartition N kind α
        (evenPolymerGridSite (z 0) (z 1)) (evenPolymerGridSite (z 2) (z 3)) ω)
        ![a.1*sqrt (N:ℝ)/2,a.2*(N:ℝ)/2,b.1*sqrt (N:ℝ)/2,b.2*(N:ℝ)/2] := by
  rw [← linearInterpolatePair_iterated_eq_partition N kind α ω (a,b)]
  rfl

/-- The actual lattice interpolants are continuous across cell boundaries. -/
theorem continuous_interpolatedLogGammaPartition
    (N : ℕ) (kind : WalkKind) (α : ℝ) (ω : Environment) :
    Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ interpolatedLogGammaPartition N kind α p.1 p.2 ω) := by
  let u (a : ℝ × ℝ) := (a.1*sqrt (N:ℝ)/2,a.2*(N:ℝ)/2)
  let f (i j k l : ℤ) := normalizedLogGammaPartition N kind α (evenPolymerGridSite i j) (evenPolymerGridSite k l) ω
  have hF (i j : ℤ) : Continuous (linearInterpolatePair (f i j)) :=
    continuous_linearInterpolate_parameter (fun k ↦ linearInterpolate (f i j k))
      (fun k ↦ continuous_linearInterpolate (f i j k))
  have hu : Continuous u := by unfold u; fun_prop
  have hF' := (continuous_linearInterpolatePair_parameter (E := ℝ × ℝ)
    (fun i j ↦ linearInterpolatePair (f i j)) hF).comp ((hu.comp continuous_fst).prodMk (hu.comp continuous_snd))
  exact hF'.congr (linearInterpolatePair_iterated_eq_partition N kind α ω)

set_option maxHeartbeats 800000 in
/-- Joint finite-dimensional convergence of the interpolated sheets in
Theorem 2.1. Each component may use a different boundary condition. -/
theorem tendstoInDistribution_jointInterpolatedLogGammaPolymer {I : Type*} [Fintype I]
    (d : I → WalkLimitInput) :
    TendstoInDistribution
      (fun N ω i ↦ interpolatedLogGammaPartition N (d i).kind (d i).alpha (d i).a (d i).b ω)
      atTop (fun ω i ↦ (d i).she ω)
      (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw := by
  apply tendstoInDistribution_jointLogGammaPolymer_convexCorners (J := PolymerMeshCorner × PolymerMeshCorner) d
    (p := fun i j N ↦ polymerMeshVertex N (d i).a j.1)
    (q := fun i j N ↦ polymerMeshVertex N (d i).b j.2)
    (w := fun N i j ↦ meshWeight N (d i).a j.1 * meshWeight N (d i).b j.2)
  · exact fun i j ↦ tendsto_scaled_polymerMeshVertex (d i).a j.1
  · exact fun i j ↦ tendsto_scaled_polymerMeshVertex (d i).b j.2
  · exact fun i j ↦ Eventually.of_forall fun N ↦
      ⟨polymerMeshVertex_in_domain N (d i).start_domain j.1,
        polymerMeshVertex_in_domain N (d i).end_domain j.2⟩
  · exact fun N i j ↦ mul_nonneg (meshWeight_nonneg N (d i).a j.1) (meshWeight_nonneg N (d i).b j.2)
  · intro N i
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,meshWeight_sum,mul_one]

end HalfSpaceKPZ.Polymer
