module

public import HalfSpaceKPZ.Polymer.LandscapeSHEComposition
public import HalfSpaceKPZ.Polymer.CompactOpenDistribution
public import HalfSpaceKPZ.Probability.SHEContinuousIndependence
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Independence of time-slab sheets in a compact-open subsequential limit -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Joint weak convergence preserves independence of a finite family of components. -/
theorem iIndepFun_of_joint_tendstoInDistribution {ι J Ω Ω' : Type*} [Fintype J]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {E : J → Type*}
    [∀ j, MetricSpace (E j)] [∀ j, SecondCountableTopology (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    {μ : ι → Measure Ω} {ν : Measure Ω'} [∀ i, IsProbabilityMeasure (μ i)]
    [IsProbabilityMeasure ν] {l : Filter ι} [l.NeBot]
    {X : ι → Ω → Π j, E j} {Y : Ω' → Π j, E j}
    (h : TendstoInDistribution X l Y μ ν)
    (hi : ∀ᶠ i in l, iIndepFun (fun j ω => X i ω j) (μ i)) :
    iIndepFun (fun j ω => Y ω j) ν := by
  let A (i : ι) (j : J) : ProbabilityMeasure (E j) :=
    ⟨(μ i).map (fun ω => X i ω j), (Measure.isProbabilityMeasure_map_iff
      ((h.forall_aemeasurable i).eval j)).mpr inferInstance⟩
  let B (j : J) : ProbabilityMeasure (E j) :=
    ⟨ν.map (fun ω => Y ω j), (Measure.isProbabilityMeasure_map_iff
      (h.aemeasurable_limit.eval j)).mpr inferInstance⟩
  have hs (j : J) : Tendsto (fun i => A i j) l (𝓝 (B j)) :=
    (h.continuous_comp (g := fun x : Π j, E j => x j) (continuous_apply j)).tendsto
  have hProd := ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hs)
  have hJoint : Tendsto (fun i => ProbabilityMeasure.pi (A i)) l
      (𝓝 (⟨ν.map Y,(Measure.isProbabilityMeasure_map_iff h.aemeasurable_limit).mpr inferInstance⟩ :
        ProbabilityMeasure (Π j, E j))) := by
    apply h.tendsto.congr'
    filter_upwards [hi] with i hi'
    apply Subtype.ext
    exact hi'.map_fun_eq_pi_map (fun j => (h.forall_aemeasurable i).eval j)
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun j => h.aemeasurable_limit.eval j)).mpr
  exact congrArg (fun P : ProbabilityMeasure (Π j, E j) => (P : Measure (Π j, E j)))
    (tendsto_nhds_unique hJoint hProd)

/-- Extract the two-spatial-endpoint sheet at a fixed time interval. -/
@[expose] def landscapeTimeSheet {s t : ℝ} (hst : s < t) (L : C(SHEEndpointDomain univ, ℝ)) :
    C(ℝ × ℝ,ℝ) :=
  L.comp ⟨(fun w => ⟨((w.1,s),(w.2,t)),mem_univ _,mem_univ _,hst⟩),
    (by apply Continuous.subtype_mk; fun_prop)⟩

theorem continuous_landscapeTimeSheet {s t : ℝ} (hst : s < t) :
    Continuous (landscapeTimeSheet hst) :=
  ContinuousMap.continuous_precomp _

private theorem iIndepFun_landscapeTimeSheet_prelimit {J : Type*}
    (s t : J → ℝ) (hst : ∀ j, s j < t j)
    (hd : Pairwise (fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j))))
    {T : ℝ} (hT : 0 < T) (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (X : (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ))
    (hX : ∀ᵐ ω ∂whiteNoiseLaw, ∀ e, X ω e = landscapeSHEHeight Z hT e ω) :
    iIndepFun (fun j ω => landscapeTimeSheet (hst j) (X ω)) whiteNoiseLaw := by
  let S (j : J) := T*s j
  let U (j : J) := T*t j
  have hD : Pairwise (fun i j => Disjoint (Ioo (S i) (U i)) (Ioo (S j) (U j))) := by
    intro i j hij
    refine disjoint_left.mpr fun z hi hj => ?_
    have hmem (k : J) (hk : z ∈ Ioo (S k) (U k)) : z/T ∈ Ioo (s k) (t k) := by
      exact ⟨(lt_div_iff₀ hT).mpr (by simpa [S,mul_comm] using hk.1),
        (div_lt_iff₀ hT).mpr (by simpa [U,mul_comm] using hk.2)⟩
    exact (disjoint_left.mp (hd hij)) (hmem i hi) (hmem j hj)
  let D (j : J) := {e : SHEEndpointDomain univ // Ioo e.val.1.2 e.val.2.2 ⊆ Ioo (S j) (U j)}
  let E (j : J) (w : ℝ × ℝ) : D j :=
    ⟨bulkRescaledEndpoints hT 0 ⟨((w.1,s j),(w.2,t j)),mem_univ _,mem_univ _,hst j⟩,subset_rfl⟩
  let F (j : J) (f : D j → ℝ) (w : ℝ × ℝ) :=
    (Real.log (f (E j w)) + T*(t j-s j)/24) / landscapeSHEInverseTemperature T
  have hF (j : J) : Measurable (F j) := Measurable.of_eval (fun w =>
    (((measurable_pi_apply (E j w)).log).add_const _).div_const _)
  have hK := iIndepFun_continuousSHEVersion_of_disjoint_times (fun _ => Z) S U hD
  have hP := (hK.comp F hF).congr (fun j => by
    filter_upwards [hX] with ω hx
    funext w
    exact (hx _).symm)
  have hcomp (j : J) :
      (inferInstance : MeasurableSpace C(ℝ × ℝ,ℝ)).comap (fun ω => landscapeTimeSheet (hst j) (X ω)) =
        (inferInstance : MeasurableSpace ((ℝ × ℝ) → ℝ)).comap
          (fun ω w => landscapeTimeSheet (hst j) (X ω) w) := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp only [MeasurableSpace.pi,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp]
    rfl
  rw [iIndepFun_iff_iIndep] at hP ⊢
  simp_rw [hcomp]
  exact hP

/-- A compact-open subsequential limit has jointly independent spatial sheets on every
finite family of pairwise disjoint fixed time intervals. -/
theorem iIndepFun_landscapeTimeSheet_of_tendstoInDistribution
    {J Ω : Type*} [Fintype J] [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (s t : J → ℝ) (hst : ∀ j, s j < t j)
    (hd : Pairwise (fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j))))
    (T : ℕ → ℝ) (hT : ∀ N, 0 < T N) (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (X : ℕ → (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ))
    (hX : ∀ N, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e, X N ω e = landscapeSHEHeight Z (hT N) e ω)
    (L : Ω → C(SHEEndpointDomain univ,ℝ)) (hL : TendstoInDistribution X atTop L (fun _ => whiteNoiseLaw) ν) :
    iIndepFun (fun j ω => landscapeTimeSheet (hst j) (L ω)) ν := by
  let : MetricSpace C(ℝ × ℝ,ℝ) := UniformSpace.metricSpace _
  have hSheet : Continuous (fun A : C(SHEEndpointDomain univ,ℝ) => fun j => landscapeTimeSheet (hst j) A) :=
    continuous_pi fun j => continuous_landscapeTimeSheet (hst j)
  exact iIndepFun_of_joint_tendstoInDistribution (hL.continuous_comp hSheet)
    (Eventually.of_forall fun N => iIndepFun_landscapeTimeSheet_prelimit s t hst hd (hT N) Z (X N) (hX N))

end HalfSpaceKPZ.Polymer
