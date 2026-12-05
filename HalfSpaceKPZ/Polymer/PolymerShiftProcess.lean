module

public import HalfSpaceKPZ.Polymer.PolymerShiftLimit
public import HalfSpaceKPZ.Probability.SHEContinuousPositivity
public import HalfSpaceKPZ.Probability.SHEContinuousComposition
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Cylinders

/-! # The continuous process law in the shift-invariance proposition -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem map_eq_of_finite_marginals {Ω X : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (u v : Ω → X → ℝ)
    (hu : Measurable u) (hv : Measurable v)
    (h : ∀ s : Finset X, μ.map (fun ω (x : s) ↦ u ω x.val) = μ.map (fun ω (x : s) ↦ v ω x.val)) :
    μ.map u = μ.map v := by
  apply Measure.ext_of_generateFrom_of_iUnion (measurableCylinders fun _ : X ↦ ℝ)
    (fun _ : ℕ ↦ univ) generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    (by ext x; exact ⟨fun _ ↦ mem_univ _, fun _ ↦ mem_iUnion.mpr ⟨0, mem_univ _⟩⟩)
    (fun _ ↦ univ_mem_measurableCylinders _) (fun _ ↦ measure_ne_top _ _)
  intro t ht
  obtain ⟨s,S,hS,rfl⟩ := (mem_measurableCylinders t).mp ht
  have h' := congrArg (fun ρ : Measure (s → ℝ) ↦ ρ S) (h s)
  have hmu : Measurable (fun ω (x : s) ↦ u ω x.val) :=
    Measurable.of_eval fun x ↦ (measurable_pi_apply x.val).comp hu
  have hmv : Measurable (fun ω (x : s) ↦ v ω x.val) :=
    Measurable.of_eval fun x ↦ (measurable_pi_apply x.val).comp hv
  rw [Measure.map_apply hmu hS, Measure.map_apply hmv hS] at h'
  rw [Measure.map_apply hu (hS.cylinder s), Measure.map_apply hv (hS.cylinder s)]
  exact h'

private theorem map_continuousPath_eq_of_finite_marginals {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
    (μ : Measure Ω) [IsFiniteMeasure μ] (u v : Ω → C(X,ℝ))
    (hu : Measurable u) (hv : Measurable v)
    (h : ∀ s : Finset X, μ.map (fun ω (x : s) ↦ u ω x.val) = μ.map (fun ω (x : s) ↦ v ω x.val)) :
    μ.map u = μ.map v := by
  let e (f : C(X,ℝ)) : X → ℝ := f
  have he : Measurable e := Measurable.of_eval fun x ↦ ContinuousMap.measurable_eval x
  have hm : (inferInstance : MeasurableSpace C(X,ℝ)) = MeasurableSpace.comap e MeasurableSpace.pi := by
    calc
      (inferInstance : MeasurableSpace C(X,ℝ)) =
          ⨆ x : X, (inferInstance : MeasurableSpace ℝ).comap (fun f : C(X,ℝ) ↦ f x) :=
        ContinuousMap.measurableSpace_eq_iSup_comap_eval
      _ = MeasurableSpace.comap e MeasurableSpace.pi := by
        rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
        simp_rw [MeasurableSpace.comap_comp]
        rfl
  have hMap : (μ.map u).map e = (μ.map v).map e := by
    rw [Measure.map_map he hu, Measure.map_map he hv]
    exact map_eq_of_finite_marginals μ _ _ (he.comp hu) (he.comp hv) h
  apply Measure.ext
  intro s hs
  have hs' : @MeasurableSet _ (MeasurableSpace.comap e MeasurableSpace.pi) s := hm ▸ hs
  obtain ⟨t,ht,rfl⟩ := hs'
  simpa only [Measure.map_apply he ht] using congrArg (fun ρ : Measure (X → ℝ) ↦ ρ t) hMap

local instance : LocallyCompactSpace (Ici (0 : ℝ)) :=
  (isClosed_Ici : IsClosed (Ici (0 : ℝ))).locallyCompactSpace

private noncomputable def shiftLeftEndpoint (s t : ℝ) (hst : s < t) (x : Ici (0 : ℝ)) :
    SHEEndpointDomain (Ici 0) := ⟨((x.val,s),(x.val,t)), x.property, x.property, hst⟩

private noncomputable def shiftRightEndpoint (s t : ℝ) (hst : s < t) (x : Ici (0 : ℝ)) :
    SHEEndpointDomain (Ici 0) := ⟨((0,s),(2*x.val,t)), le_rfl, mul_nonneg two_pos.le x.property, hst⟩

/-- Proposition 5.1 for continuous versions, conditional on the discrete
full-space tower identity at the stated rounding. The result is an equality
of the laws on the space of continuous paths. -/
theorem exists_continuousSHE_shift_of_fullTower (α : ℝ) {s t : ℝ} (hst : s < t)
    (htower : ∀ (J : Type) [Fintype J] (r : J → Ici (0 : ℝ)), ∀ᶠ N : ℕ in atTop,
      FullTowerAnchoredJoint (shiftTimeIndex N s) (shiftTimeSpan N s t) (latticeTheta N)
        (fun j ↦ shiftSpaceIndex N (r j).val)) :
    ∃ U V : (NoiseTests → ℝ) → C(Ici (0 : ℝ),ℝ),
      Measurable U ∧ Measurable V ∧ whiteNoiseLaw.map U = whiteNoiseLaw.map V ∧
      (∀ r, (fun ω ↦ U ω r) =ᵐ[whiteNoiseLaw] fun ω ↦
        robinSHEKernel α s t r r hst ω - dirichletSHEKernel s t r r hst ω) ∧
      (∀ r, (fun ω ↦ V ω r) =ᵐ[whiteNoiseLaw] fun ω ↦
        robinSHEKernel α s t ⟨0,le_rfl⟩ ⟨2*r.val,mul_nonneg two_pos.le r.property⟩ hst ω) := by
  obtain ⟨R₀⟩ := nonempty_continuousSHEVersion_robin α
  obtain ⟨D₀⟩ := nonempty_continuousSHEVersion_dirichlet
  obtain ⟨R,hR,hRc,_⟩ := R₀.exists_jointlyMeasurable
  obtain ⟨D,hD,hDc,_⟩ := D₀.exists_jointlyMeasurable
  let u (ω : NoiseTests → ℝ) (r : Ici (0 : ℝ)) :=
    R.kernel (shiftLeftEndpoint s t hst r) ω - D.kernel (shiftLeftEndpoint s t hst r) ω
  let v (ω : NoiseTests → ℝ) (r : Ici (0 : ℝ)) :=
    R.kernel (shiftRightEndpoint s t hst r) ω
  have hu (r : Ici (0 : ℝ)) : Measurable (fun ω ↦ u ω r) :=
    (hR.comp measurable_prodMk_left).sub (hD.comp measurable_prodMk_left)
  have hv (r : Ici (0 : ℝ)) : Measurable (fun ω ↦ v ω r) :=
    hR.comp measurable_prodMk_left
  have hL : Continuous (shiftLeftEndpoint s t hst) := by
    unfold shiftLeftEndpoint
    apply Continuous.subtype_mk
    fun_prop
  have hQ : Continuous (shiftRightEndpoint s t hst) := by
    unfold shiftRightEndpoint
    apply Continuous.subtype_mk
    fun_prop
  let U (ω : NoiseTests → ℝ) : C(Ici (0 : ℝ),ℝ) :=
    ⟨u ω, ((hRc ω).comp hL).sub ((hDc ω).comp hL)⟩
  let V (ω : NoiseTests → ℝ) : C(Ici (0 : ℝ),ℝ) := ⟨v ω, (hRc ω).comp hQ⟩
  have hU : Measurable U := ContinuousMap.measurable_iff_eval.mpr hu
  have hV : Measurable V := ContinuousMap.measurable_iff_eval.mpr hv
  have huleft (r : Ici (0 : ℝ)) : (fun ω ↦ U ω r) =ᵐ[whiteNoiseLaw] fun ω ↦
      robinSHEKernel α s t r r hst ω - dirichletSHEKernel s t r r hst ω := by
    filter_upwards [R.ae_eq (shiftLeftEndpoint s t hst r),
      D.ae_eq (shiftLeftEndpoint s t hst r)] with ω hRω hDω
    change u ω r = _
    unfold u
    rw [← hRω, ← hDω]
    rfl
  have hvright (r : Ici (0 : ℝ)) : (fun ω ↦ V ω r) =ᵐ[whiteNoiseLaw] fun ω ↦
      robinSHEKernel α s t ⟨0,le_rfl⟩ ⟨2*r.val,mul_nonneg two_pos.le r.property⟩ hst ω := by
    filter_upwards [R.ae_eq (shiftRightEndpoint s t hst r)] with ω hRω
    change v ω r = _
    unfold v
    rw [← hRω]
    rfl
  refine ⟨U,V,hU,hV,?_,huleft,hvright⟩
  apply map_continuousPath_eq_of_finite_marginals whiteNoiseLaw U V hU hV
  intro F
  have hu' : (fun ω (r : F) ↦ U ω r.val) =ᵐ[whiteNoiseLaw] fun ω (r : F) ↦
      robinSHEKernel α s t r.val r.val hst ω - dirichletSHEKernel s t r.val r.val hst ω := by
    have h := Filter.eventually_all.mpr (fun r : F ↦ huleft r.val)
    exact h.mono fun _ hh ↦ funext hh
  have hv' : (fun ω (r : F) ↦ V ω r.val) =ᵐ[whiteNoiseLaw] fun ω (r : F) ↦
      robinSHEKernel α s t ⟨0,le_rfl⟩ ⟨2*r.val.val,mul_nonneg two_pos.le r.val.property⟩ hst ω := by
    have h := Filter.eventually_all.mpr (fun r : F ↦ hvright r.val)
    exact h.mono fun _ hh ↦ funext hh
  rw [Measure.map_congr hu', Measure.map_congr hv']
  exact map_robin_sub_dirichlet_shift_of_fullTower α hst (fun r : F ↦ r.val) (htower F fun r ↦ r.val)

/-- The scalar law used by the estimates for the two manuscript theorems. -/
theorem map_robin_sub_dirichlet_shift_point_of_fullTower (α : ℝ) {s t : ℝ}
    (hst : s < t) (r : Ici (0 : ℝ))
    (htower : ∀ᶠ N : ℕ in atTop, FullTowerAnchoredJoint
      (shiftTimeIndex N s) (shiftTimeSpan N s t) (latticeTheta N) (fun _ : Unit ↦ shiftSpaceIndex N r.val)) :
    whiteNoiseLaw.map (fun ω ↦ robinSHEKernel α s t r r hst ω - dirichletSHEKernel s t r r hst ω) =
    whiteNoiseLaw.map (robinSHEKernel α s t ⟨0,le_rfl⟩
      ⟨2*r.val,mul_nonneg two_pos.le r.property⟩ hst) := by
  have h := map_robin_sub_dirichlet_shift_of_fullTower α hst (fun _ : Unit ↦ r) htower
  let e (f : Unit → ℝ) := f ()
  have he : Measurable e := measurable_pi_apply ()
  have hu : AEMeasurable (fun ω (_ : Unit) ↦
      robinSHEKernel α s t r r hst ω - dirichletSHEKernel s t r r hst ω) whiteNoiseLaw :=
    AEMeasurable.of_eval fun _ ↦
      (Lp.aestronglyMeasurable (robinSHEKernel α s t r r hst)).aemeasurable.sub
        (Lp.aestronglyMeasurable (dirichletSHEKernel s t r r hst)).aemeasurable
  have hv : AEMeasurable (fun ω (_ : Unit) ↦ robinSHEKernel α s t ⟨0,le_rfl⟩
      ⟨2*r.val,mul_nonneg two_pos.le r.property⟩ hst ω) whiteNoiseLaw :=
    AEMeasurable.of_eval fun _ ↦ (Lp.aestronglyMeasurable (robinSHEKernel α s t ⟨0,le_rfl⟩
      ⟨2*r.val,mul_nonneg two_pos.le r.property⟩ hst)).aemeasurable
  have hh := congrArg (Measure.map e) h
  rw [AEMeasurable.map_map_of_aemeasurable he.aemeasurable hu,
    AEMeasurable.map_map_of_aemeasurable he.aemeasurable hv] at hh
  exact hh

/-- The touching kernel is strictly positive at each fixed endpoint pair
appearing in Proposition 5.1, provided its scalar discrete shift holds. -/
theorem ae_robin_sub_dirichlet_pos_of_fullTower (α : ℝ) {s t : ℝ}
    (hst : s < t) (r : Ici (0 : ℝ))
    (htower : ∀ᶠ N : ℕ in atTop, FullTowerAnchoredJoint
      (shiftTimeIndex N s) (shiftTimeSpan N s t) (latticeTheta N) (fun _ : Unit ↦ shiftSpaceIndex N r.val)) :
    ∀ᵐ ω ∂whiteNoiseLaw, 0 < robinSHEKernel α s t r r hst ω - dirichletSHEKernel s t r r hst ω := by
  let u (ω : NoiseTests → ℝ) := robinSHEKernel α s t r r hst ω - dirichletSHEKernel s t r r hst ω
  let v := robinSHEKernel α s t ⟨0,le_rfl⟩ ⟨2*r.val,mul_nonneg two_pos.le r.property⟩ hst
  have h : whiteNoiseLaw.map u = whiteNoiseLaw.map v :=
    map_robin_sub_dirichlet_shift_point_of_fullTower α hst r htower
  have hu : AEMeasurable u whiteNoiseLaw :=
    (Lp.aestronglyMeasurable (robinSHEKernel α s t r r hst)).aemeasurable.sub
      (Lp.aestronglyMeasurable (dirichletSHEKernel s t r r hst)).aemeasurable
  obtain ⟨R⟩ := nonempty_continuousSHEVersion_robin α
  have hv : ∀ᵐ ω ∂whiteNoiseLaw, 0 < v ω := by
    filter_upwards [R.ae_pos_robin α, R.ae_eq (shiftRightEndpoint s t hst r)] with ω hp he
    change v ω = R.kernel (shiftRightEndpoint s t hst r) ω at he
    rw [he]
    exact hp _
  apply (ae_map_iff hu measurableSet_Ioi).mp
  rw [h]
  exact (ae_map_iff (Lp.aestronglyMeasurable v).aemeasurable measurableSet_Ioi).mpr hv

end HalfSpaceKPZ.Polymer
