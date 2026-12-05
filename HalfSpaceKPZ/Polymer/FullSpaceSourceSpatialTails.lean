module

public import HalfSpaceKPZ.Polymer.FullSpaceSpatialTails

/-! # Spatial tails in the manuscript's source-endpoint convention -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The normalized full-space profile with the terminal endpoint fixed at
the spatial origin. -/
@[expose] def fullSHEFixedTimeSourceHeight {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (u : ℝ) (ω : NoiseTests → ℝ) : ℝ :=
  (log (F.kernel ⟨((t^(2/3:ℝ)*u,0),(0,t)),mem_univ _,mem_univ _,ht⟩ ω)+t/24)/t^(1/3:ℝ)

private theorem measurable_fullSHEFixedTimeSourceHeight {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (x : ℝ) :
    Measurable (fullSHEFixedTimeSourceHeight ht F x) :=
  (((mF.comp (measurable_const.prodMk measurable_id)).log).add_const _).div_const _

private theorem ae_continuous_fullSHEFixedTimeSourceHeight {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) :
    ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun x => fullSHEFixedTimeSourceHeight ht F x ω) := by
  let e (u : ℝ) : SHEEndpointDomain univ := ⟨((t^(2/3:ℝ)*u,0),(0,t)),mem_univ _,mem_univ _,ht⟩
  have he : Continuous e := (((continuous_const.mul continuous_id).prodMk continuous_const).prodMk
    continuous_const).subtype_mk _
  filter_upwards [F.ae_continuous_and_holder,F.ae_pos_full] with ω hCω hp
  exact ((((hCω.1.comp he).log (fun u => (hp (e u)).ne')).add_const _).div_const _)

/-- Time reversal in a slab exchanges the two endpoint profiles on a
single full-probability event. -/
theorem exists_measurePreserving_fullSHEFixedTimeSourceHeight_eq_terminal {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) :
    ∃ η : (NoiseTests → ℝ) → (NoiseTests → ℝ),
      MeasurePreserving η whiteNoiseLaw whiteNoiseLaw ∧
      ∀ᵐ ω ∂whiteNoiseLaw, ∀ u : ℝ,
        fullSHEFixedTimeSourceHeight ht F u (η ω) = fullSHEFixedTimeSpatialHeight ht F u ω := by
  let A := reverseSHEEndpointTime (S := univ)
  let B := shiftSHEEndpointTime (S := univ) t
  let p := measurePreserving_reflectTime
  let q := measurePreserving_shiftTime t
  let φ := reindexWhiteNoise p
  let ψ := reindexWhiteNoise q
  have hφ := measurePreserving_reindexWhiteNoise p
  have hψ := measurePreserving_reindexWhiteNoise q
  refine ⟨ψ ∘ φ,hψ.comp hφ,?_⟩
  filter_upwards [F.ae_reverseTime fullChainKernel_symm,
    hφ.quasiMeasurePreserving.ae (F.ae_shiftTime t)] with ω ha hb u
  let S := t^(1/3:ℝ)
  let e (v : ℝ) : SHEEndpointDomain univ := ⟨((0,0),(S^2*v,t)),mem_univ _,mem_univ _,ht⟩
  let e' (v : ℝ) : SHEEndpointDomain univ := ⟨((t^(2/3:ℝ)*v,0),(0,t)),mem_univ _,mem_univ _,ht⟩
  have hS : S^2 = t^(2/3:ℝ) := by
    unfold S
    rw [← rpow_mul_natCast ht.le]
    congr 1
    norm_num
  have he : B (A (e u)) = e' u := by
    apply Subtype.ext
    simp [A,B,e,e',hS,reverseSHEEndpointTime,shiftSHEEndpointTime,shiftTime,reflectTime]
  have h1 : F.kernel (A (e u)) (φ ω) = F.kernel (e u) ω := ha (e u)
  have h2 : F.kernel (e' u) (ψ (φ ω)) = F.kernel (A (e u)) (φ ω) := by
    simpa only [B,ψ,q,he] using hb (A (e u))
  change (log (F.kernel (e' u) (ψ (φ ω)))+t/24)/S = (log (F.kernel (e u) ω)+t/24)/S
  rw [h2,h1]

/-- The source-endpoint modulus at zero tends to zero in probability
uniformly in large durations. -/
theorem fullSHEFixedTimeSourceHeight_modulus_inProbability_of_crossoverLaw
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F)
    {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {t : ℝ} (ht : 0 < t), 4 ≤ (t/2)^(1/3:ℝ) →
      whiteNoiseLaw {ω | ∃ x : ℝ, |x| ≤ δ ∧ ε <
        |fullSHEFixedTimeSourceHeight ht F x ω-fullSHEFixedTimeSourceHeight ht F 0 ω|} ≤
      ENNReal.ofReal p := by
  obtain ⟨δ,hδ,hTail⟩ := fullSHESpatialOrigin_modulus_inProbability_of_crossoverLaw F mF hLaw hε hp
  refine ⟨δ,hδ,?_⟩
  intro t ht hκ
  let U := fullSHEFixedTimeSourceHeight ht F
  let V := fullSHEFixedTimeSpatialHeight ht F
  let A := {ω | ∃ x : ℝ, |x| ≤ δ ∧ ε < |U x ω-U 0 ω|}
  let B := {ω | ∃ x : ℝ, |x| ≤ δ ∧ ε < |V x ω-V 0 ω|}
  obtain ⟨η,hη,hShift⟩ := exists_measurePreserving_fullSHEFixedTimeSourceHeight_eq_terminal ht F
  have hA : A = {ω | ∃ x ∈ Icc (-δ) δ, ε < |U x ω-U 0 ω|} := by
    ext ω
    simp only [A,mem_ofPred_eq,abs_le,mem_Icc]
  have mA : NullMeasurableSet A whiteNoiseLaw := by
    rw [hA]
    have mU (x : ℝ) : Measurable (U x) := measurable_fullSHEFixedTimeSourceHeight ht F mF x
    exact nullMeasurableSet_spatial_exists_gt _ (fun x ω => |U x ω-U 0 ω|)
      (fun x => continuous_abs.measurable.comp ((mU x).sub (mU 0)))
      ((ae_continuous_fullSHEFixedTimeSourceHeight ht F).mono fun ω hω => (hω.sub continuous_const).abs)
      (by linarith) ε
  have hB : η ⁻¹' A =ᵐ[whiteNoiseLaw] B := by
    filter_upwards [hShift] with ω hω
    change (∃ x : ℝ, |x| ≤ δ ∧ ε < |U x (η ω)-U 0 (η ω)|) ↔ _
    simp only [U,hω]
    rfl
  calc
    whiteNoiseLaw A = whiteNoiseLaw (η ⁻¹' A) := (hη.measure_preimage mA).symm
    _ = whiteNoiseLaw B := measure_congr hB
    _ ≤ _ := hTail ht hκ

/-- The upper envelope on the source half-line, including the parabolic
correction used for the half-Brownian integral. -/
theorem exists_fullSHEFixedTimeSourceHeight_parabolicHalfLine_upperTail_of_crossoverLaw
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F) :
    ∃ C c r₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < r₀ ∧
      ∀ {t : ℝ} (ht : 0 < t), 4 ≤ (t/2)^(1/3:ℝ) →
      ∀ a r : ℝ, a < 1/2 → r₀ ≤ r →
      whiteNoiseLaw {ω | ∃ x : ℝ, 0 ≤ x ∧ r < fullSHEFixedTimeSourceHeight ht F x ω+a*x^2} ≤
      ENNReal.ofReal (C/(1-exp (-c*(1/2-a)))*exp (-c*r)) := by
  obtain ⟨C,c,r₀,hC,hc,hr₀,hTail⟩ :=
    exists_fullSHESpatialHeight_parabolicHalfLine_upperTail_of_crossoverLaw F mF hLaw
  refine ⟨C,c,r₀,hC,hc,hr₀,?_⟩
  intro t ht hκ a r ha hr
  let U := fullSHEFixedTimeSourceHeight ht F
  let V := fullSHEFixedTimeSpatialHeight ht F
  let A := {ω | ∃ x : ℝ, 0 ≤ x ∧ r < U x ω+a*x^2}
  let B := {ω | ∃ x : ℝ, 0 ≤ x ∧ r < V x ω+a*x^2}
  let C (j : ℕ) := {ω | ∃ x ∈ Icc (j:ℝ) ((j:ℝ)+1), r < U x ω+a*x^2}
  obtain ⟨η,hη,hShift⟩ := exists_measurePreserving_fullSHEFixedTimeSourceHeight_eq_terminal ht F
  have hA : A = ⋃ j, C j := by
    ext ω
    constructor
    · rintro ⟨x,hx,hx'⟩
      exact mem_iUnion.mpr ⟨⌊x⌋₊,x,⟨Nat.floor_le hx,(Nat.lt_floor_add_one x).le⟩,hx'⟩
    · intro hω
      obtain ⟨j,x,hx,hx'⟩ := mem_iUnion.mp hω
      exact ⟨x,(Nat.cast_nonneg j).trans hx.1,hx'⟩
  have mA : NullMeasurableSet A whiteNoiseLaw := by
    rw [hA]
    apply NullMeasurableSet.iUnion
    intro j
    have mU (x : ℝ) : Measurable (U x) := measurable_fullSHEFixedTimeSourceHeight ht F mF x
    exact nullMeasurableSet_spatial_exists_gt _ (fun x ω => U x ω+a*x^2)
      (fun x => (mU x).add_const _)
      ((ae_continuous_fullSHEFixedTimeSourceHeight ht F).mono fun ω hω =>
        hω.add (continuous_const.mul (continuous_id.pow 2)))
      (by linarith) r
  have hB : η ⁻¹' A =ᵐ[whiteNoiseLaw] B := by
    filter_upwards [hShift] with ω hω
    change (∃ x : ℝ, 0 ≤ x ∧ r < U x (η ω)+a*x^2) ↔ _
    simp only [U,hω]
    rfl
  calc
    whiteNoiseLaw A = whiteNoiseLaw (η ⁻¹' A) := (hη.measure_preimage mA).symm
    _ = whiteNoiseLaw B := measure_congr hB
    _ ≤ _ := hTail ht hκ a r ha hr

end HalfSpaceKPZ.Polymer
