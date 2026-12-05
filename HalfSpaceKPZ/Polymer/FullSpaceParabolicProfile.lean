module

public import HalfSpaceKPZ.Polymer.FullSpaceSpatialModulus

/-! # Spatial stationarity after parabolic correction -/

noncomputable section

public section

open Filter MeasureTheory Real Set TopologicalSpace
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The dimensionless parabolic correction to the fixed-time height. -/
@[expose] def fullSHEParabolicSpatialHeight {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (x : ℝ) (ω : NoiseTests → ℝ) : ℝ :=
  fullSHEFixedTimeSpatialHeight ht F x ω+x^2/2

theorem measurable_fullSHEFixedTimeSpatialHeight {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (x : ℝ) :
    Measurable (fullSHEFixedTimeSpatialHeight ht F x) :=
  (((mF.comp (measurable_const.prodMk measurable_id)).log).add_const _).div_const _

theorem ae_continuous_fullSHEFixedTimeSpatialHeight {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) :
    ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun x => fullSHEFixedTimeSpatialHeight ht F x ω) := by
  let S := t^(1/3:ℝ)
  let e (u : ℝ) : SHEEndpointDomain univ := ⟨((0,0),(S^2*u,t)),mem_univ _,mem_univ _,ht⟩
  have he : Continuous e := (continuous_const.prodMk
    ((continuous_const.mul continuous_id).prodMk continuous_const)).subtype_mk _
  filter_upwards [F.ae_continuous_and_holder,F.ae_pos_full] with ω hCω hp
  exact ((((hCω.1.comp he).log (fun u => (hp (e u)).ne')).add_const _).div_const _)

/-- A deterministic shift of the parabolically corrected profile is
implemented by a measure-preserving affine shear of white noise. -/
theorem exists_measurePreserving_fullSHEParabolicSpatialHeight_shift {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (u : ℝ) :
    ∃ η : (NoiseTests → ℝ) → (NoiseTests → ℝ),
      MeasurePreserving η whiteNoiseLaw whiteNoiseLaw ∧
      ∀ᵐ ω ∂whiteNoiseLaw, ∀ x,
        fullSHEParabolicSpatialHeight ht F (x+u) (η ω) = fullSHEParabolicSpatialHeight ht F x ω := by
  let S := t^(1/3:ℝ)
  have hS : 0 < S := rpow_pos_of_pos ht _
  have hS₃ : S^3 = t := by
    unfold S
    rw [← rpow_mul_natCast ht.le,show (1/3:ℝ)*↑(3:ℕ) = 1 by norm_num,rpow_one]
  let a := u/S
  let p := measurePreserving_spatialAffineOnTime (show (1:ℝ)^2=1 by norm_num) a 0
  let η := reindexWhiteNoise p
  refine ⟨η,measurePreserving_reindexWhiteNoise p,?_⟩
  filter_upwards [F.ae_spatialAffineOnTime (show (1:ℝ)^2=1 by norm_num) a 0,F.ae_pos_full]
    with ω hK hp x
  let e (v : ℝ) : SHEEndpointDomain univ := ⟨((0,0),(S^2*v,t)),mem_univ _,mem_univ _,ht⟩
  have hA : spatialAffineSHEEndpoint 1 a 0 (e x) = e (x+u) := by
    have ha : a*t = S^2*u := by
      unfold a
      rw [← hS₃]
      field_simp [hS.ne']
    apply Subtype.ext
    simp [e,spatialAffineSHEEndpoint,spatialAffineOnTime,ha,mul_add]
  have hT := hK (e x)
  rw [hA] at hT
  have hFactor : F.kernel (e (x+u)) (η ω) =
      exp (-a*(S^2*x)-a^2*t/2)*F.kernel (e x) ω := by
    simpa only [η,p,e,Prod.fst,Prod.snd,sub_zero,neg_one_mul,one_mul] using hT
  change (log (F.kernel (e (x+u)) (η ω))+t/24)/S+(x+u)^2/2 =
    (log (F.kernel (e x) ω)+t/24)/S+x^2/2
  rw [hFactor,log_mul (exp_pos _).ne' (hp _).ne',log_exp]
  unfold a
  rw [← hS₃]
  field_simp [hS.ne']
  ring

/-- A supremum event on a nonempty interval is measurable after
completion when the process has measurable evaluations and a.s. continuous
paths. -/
theorem nullMeasurableSet_spatial_exists_gt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : ℝ → Ω → ℝ) (mH : ∀ x, Measurable (H x))
    (hC : ∀ᵐ ω ∂μ, Continuous (fun x => H x ω))
    {a b : ℝ} (hab : a ≤ b) (r : ℝ) :
    NullMeasurableSet {ω | ∃ x ∈ Icc a b, r < H x ω} μ := by
  let D := Icc a b
  let _ : Nonempty D := ⟨⟨a,le_rfl,hab⟩⟩
  obtain ⟨d,hd⟩ := exists_dense_seq D
  let E (n : ℕ) := {ω | r < H (d n) ω}
  have mE : MeasurableSet (⋃ n, E n) :=
    MeasurableSet.iUnion fun n => measurableSet_lt measurable_const (mH _)
  apply mE.nullMeasurableSet.congr
  filter_upwards [hC] with ω hc
  constructor
  · intro h
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    exact ⟨d n,(d n).property,hn⟩
  · rintro ⟨x,hx,hr⟩
    by_contra hn
    have hN (n : ℕ) : H (d n) ω ≤ r := le_of_not_gt fun h => hn (mem_iUnion.mpr ⟨n,h⟩)
    have hS : IsClosed {x : D | H x ω ≤ r} :=
      isClosed_le (hc.comp continuous_subtypeVal) continuous_const
    have h := closure_minimal (show range d ⊆ {x : D | H x ω ≤ r} from
      fun _ ⟨n,hn'⟩ => hn' ▸ hN n) hS
    exact (not_lt_of_ge (h (hd ⟨x,hx⟩))) hr

/-- Each translated unit-block maximum of the parabolic height has the
same tail probability as the block at zero. -/
theorem measure_fullSHEParabolicSpatialHeight_block_eq_origin {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (u r : ℝ) :
    whiteNoiseLaw {ω | ∃ x ∈ Icc u (u+1), r < fullSHEParabolicSpatialHeight ht F x ω} =
    whiteNoiseLaw {ω | ∃ x ∈ Icc 0 1, r < fullSHEParabolicSpatialHeight ht F x ω} := by
  let G := fullSHEParabolicSpatialHeight ht F
  obtain ⟨η,hη,hShift⟩ := exists_measurePreserving_fullSHEParabolicSpatialHeight_shift ht F u
  have hC : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun x => G x ω) := by
    filter_upwards [ae_continuous_fullSHEFixedTimeSpatialHeight ht F] with ω hω
    exact hω.add ((continuous_id.pow 2).div_const _)
  have mA := nullMeasurableSet_spatial_exists_gt whiteNoiseLaw G
    (fun x => (measurable_fullSHEFixedTimeSpatialHeight ht F mF x).add_const _)
    hC (show u ≤ u+1 by linarith) r
  rw [← hη.measure_preimage mA]
  apply measure_congr
  filter_upwards [hShift] with ω hω
  constructor
  · rintro ⟨x,hx,hx'⟩
    have he : x-u+u = x := by ring
    exact ⟨x-u,⟨by linarith [hx.1],by linarith [hx.2]⟩,by
      have h := hω (x-u)
      rw [he] at h
      rwa [← h]⟩
  · rintro ⟨x,hx,hx'⟩
    exact ⟨x+u,⟨by linarith [hx.1],by linarith [hx.2]⟩,by
      change r < fullSHEParabolicSpatialHeight ht F (x+u) (η ω)
      rw [hω x]
      exact hx'⟩

end HalfSpaceKPZ.Polymer
