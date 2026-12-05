module

public import HalfSpaceKPZ.Polymer.LandscapeFarSourceTails
public import HalfSpaceKPZ.Polymer.LandscapeFixedCutLaw

/-! # Simultaneous composition for every intermediate time -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private def CutWindow := {w : ℕ × (Fin 6 → ℚ) //
  (w.2 1:ℝ) < w.2 2 ∧ (w.2 3:ℝ) < w.2 4 ∧
  (w.2 1:ℝ)-w.2 0 ≤ 1 ∧ (w.2 3:ℝ)-w.2 2 ≤ 1 ∧ (w.2 5:ℝ)-w.2 4 ≤ 1}

private instance : Countable CutWindow := by unfold CutWindow; infer_instance

private def CutWindow.radius (w : CutWindow) : ℝ := w.val.1

private def CutWindow.time (w : CutWindow) (i : Fin 6) : ℝ := w.val.2 i

private def CutWindow.Contains (w : CutWindow) (u : SHECutDomain univ) : Prop :=
  |u.val.1.1.1| < w.radius ∧ |u.val.1.2.1| < w.radius ∧
  u.val.1.1.2 ∈ Ioo (w.time 0) (w.time 1) ∧ u.val.2 ∈ Ioo (w.time 2) (w.time 3) ∧
  u.val.1.2.2 ∈ Ioo (w.time 4) (w.time 5)

private theorem CutWindow.eventually_contains (w : CutWindow) {u : SHECutDomain univ}
    (h : w.Contains u) : ∀ᶠ v in 𝓝 u, w.Contains v := by
  change |u.val.1.1.1| < w.radius ∧ |u.val.1.2.1| < w.radius ∧ _ at h
  have hx : Continuous (fun v : SHECutDomain univ => |v.val.1.1.1|) := by fun_prop
  have hy : Continuous (fun v : SHECutDomain univ => |v.val.1.2.1|) := by fun_prop
  have hs : Continuous (fun v : SHECutDomain univ => v.val.1.1.2) := by fun_prop
  have hr : Continuous (fun v : SHECutDomain univ => v.val.2) := by fun_prop
  have ht : Continuous (fun v : SHECutDomain univ => v.val.1.2.2) := by fun_prop
  filter_upwards [hx.continuousAt.eventually_lt continuousAt_const h.1,
    hy.continuousAt.eventually_lt continuousAt_const h.2.1,
    hs.continuousAt.preimage_mem_nhds (Ioo_mem_nhds h.2.2.1.1 h.2.2.1.2),
    hr.continuousAt.preimage_mem_nhds (Ioo_mem_nhds h.2.2.2.1.1 h.2.2.2.1.2),
    ht.continuousAt.preimage_mem_nhds (Ioo_mem_nhds h.2.2.2.2.1 h.2.2.2.2.2)] with v hx hy hs hr ht
  exact ⟨hx,hy,hs,hr,ht⟩

private theorem exists_cutWindow_contains (u : SHECutDomain univ) : ∃ w : CutWindow, w.Contains u := by
  let s := u.val.1.1.2
  let r := u.val.2
  let t := u.val.1.2.2
  have hsr : s < r := u.property.2.2.1
  have hrt : r < t := u.property.2.2.2
  let δ := min (1/4) (min ((r-s)/4) ((t-r)/4))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hδ₀ : δ ≤ 1/4 := min_le_left _ _
  have hδ₁ : δ ≤ (r-s)/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₂ : δ ≤ (t-r)/4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨a₀,ha₀,ha₀'⟩ := exists_rat_btwn (show s-δ < s by linarith)
  obtain ⟨a₁,ha₁,ha₁'⟩ := exists_rat_btwn (show s < s+δ by linarith)
  obtain ⟨a₂,ha₂,ha₂'⟩ := exists_rat_btwn (show r-δ < r by linarith)
  obtain ⟨a₃,ha₃,ha₃'⟩ := exists_rat_btwn (show r < r+δ by linarith)
  obtain ⟨a₄,ha₄,ha₄'⟩ := exists_rat_btwn (show t-δ < t by linarith)
  obtain ⟨a₅,ha₅,ha₅'⟩ := exists_rat_btwn (show t < t+δ by linarith)
  obtain ⟨R,hR⟩ := exists_nat_gt (max |u.val.1.1.1| |u.val.1.2.1|)
  let w : CutWindow := ⟨(R,![a₀,a₁,a₂,a₃,a₄,a₅]),by
    change (a₁:ℝ) < a₂ ∧ (a₃:ℝ) < a₄ ∧ (a₁:ℝ)-a₀ ≤ 1 ∧
      (a₃:ℝ)-a₂ ≤ 1 ∧ (a₅:ℝ)-a₄ ≤ 1
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩⟩
  exact ⟨w,(le_max_left _ _).trans_lt hR,(le_max_right _ _).trans_lt hR,
    ⟨ha₀',ha₁⟩,⟨ha₂',ha₃⟩,⟨ha₄',ha₅⟩⟩

private theorem cutSlice_quadratic_le (F : C(SHEEndpointDomain univ,ℝ)) (u : SHECutDomain univ)
    (z R D B C : ℝ) (hx : |u.val.1.1.1| ≤ R) (hz : 2*R ≤ |z|)
    (hd : u.val.2-u.val.1.1.2 ≤ D)
    (h₁ : landscapeParabolicField F ⟨(u.val.1.1,(z,u.val.2)),mem_univ _,mem_univ _,u.property.2.2.1⟩ ≤ B*(|z|+1))
    (h₂ : landscapeParabolicField F ⟨((z,u.val.2),u.val.1.2),mem_univ _,mem_univ _,u.property.2.2.2⟩ ≤ C*(|z|+1)) :
    landscapeCutSlice F u z ≤ (B+C)*(|z|+1)-|z|^2/(4*D) := by
  have hab := abs_add_le (z-u.val.1.1.1) u.val.1.1.1
  rw [sub_add_cancel] at hab
  have h : |z|/2 ≤ |z-u.val.1.1.1| := by linarith
  have hsq : |z|^2/4 ≤ (z-u.val.1.1.1)^2 := by
    have h' := pow_le_pow_left₀ (by positivity : 0 ≤ |z|/2) h 2
    rw [sq_abs] at h'
    linarith only [h']
  have hp : 0 < u.val.2-u.val.1.1.2 := sub_pos.mpr u.property.2.2.1
  have hc : |z|^2/(4*D) ≤ (z-u.val.1.1.1)^2/(u.val.2-u.val.1.1.2) := by
    rw [← div_div]
    exact div_le_div₀ (by positivity) hsq hp hd
  have hright : 0 ≤ (u.val.1.2.1-z)^2/(u.val.1.2.2-u.val.2) :=
    div_nonneg (sq_nonneg _) (sub_nonneg.mpr u.property.2.2.2.le)
  rw [landscapeCutSlice]
  change F _ + (z-u.val.1.1.1)^2/(u.val.2-u.val.1.1.2) ≤ _ at h₁
  change F _ + (u.val.1.2.1-z)^2/(u.val.1.2.2-u.val.2) ≤ _ at h₂
  nlinarith only [h₁,h₂,hc,hright]

/-- Exponential tails on far parabolic slabs give an almost-sure spatial
cutoff that is locally uniform in the five endpoint and cut coordinates. -/
theorem ae_landscapeCutSlice_localSpatialBound_of_tendstoInDistribution
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) (hLaw : FullSHEAiryCrossoverLaw Z)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (X : ℕ → (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ))
    (mX : ∀ n, Measurable (X n))
    (hX : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e, X n ω e = landscapeSHEHeight Z (hT n) e ω)
    (L : Ω → C(SHEEndpointDomain univ,ℝ))
    (hL : TendstoInDistribution X atTop L (fun _ => whiteNoiseLaw) ν) :
    ∀ᵐ ω ∂ν, ∀ u : SHECutDomain univ, ∃ K : Set ℝ, IsCompact K ∧ ∀ᶠ v in 𝓝 u,
      ∀ z ∉ K, landscapeCutSlice (L ω) v z ≤ L ω (SHECutDomain.endpoints v)-1 := by
  classical
  have hleft (w : CutWindow) := ae_eventually_landscapeParabolicField_far_terminal_le Z mZ hLaw T hT hScale
    X mX hX L hL (R := w.radius) (l₀ := w.time 0) (l₁ := w.time 1) (r₀ := w.time 2) (r₁ := w.time 3)
    (Nat.cast_nonneg _) w.property.1 w.property.2.2.1 w.property.2.2.2.1
  have hright (w : CutWindow) := ae_eventually_landscapeParabolicField_far_source_le Z mZ hLaw T hT hScale
    X mX hX L hL (R := w.radius) (l₀ := w.time 2) (l₁ := w.time 3) (r₀ := w.time 4) (r₁ := w.time 5)
    (Nat.cast_nonneg _) w.property.2.1 w.property.2.2.2.1 w.property.2.2.2.2
  choose B hB hleft using hleft
  choose C hC hright using hright
  filter_upwards [ae_all_iff.mpr hleft,ae_all_iff.mpr hright] with ω hl hr
  intro u
  obtain ⟨w,hw⟩ := exists_cutWindow_contains u
  obtain ⟨M₁,hM₁⟩ := hl w
  obtain ⟨M₂,hM₂⟩ := hr w
  let F := L ω
  let H (v : SHECutDomain univ) := F (SHECutDomain.endpoints v)
  have hH : Continuous H := F.continuous.comp (continuous_subtypeVal.fst.subtype_mk _)
  let R := w.radius
  let D := w.time 3-w.time 0
  have hD : 0 < D := by
    change 0 < w.time 3-w.time 0
    exact sub_pos.mpr (hw.2.2.1.1.trans (u.property.2.2.1.trans hw.2.2.2.1.2))
  have hBC : 0 < B w+C w := add_pos (hB w) (hC w)
  let M := max (max (M₁:ℝ) (M₂:ℝ)) (max (max (2*R) 1) (max (4*D*(2*(B w+C w)+1)) (|H u|+2)))
  refine ⟨Icc (-M) M,isCompact_Icc,?_⟩
  have hNear : ∀ᶠ v in 𝓝 u, H u-1 < H v :=
    hH.continuousAt.eventually_const_lt (by linarith)
  filter_upwards [w.eventually_contains hw,hNear] with v hv hHv
  intro z hz
  have hz' : M < |z| := lt_of_not_ge (fun h => hz (abs_le.mp h))
  have hm₁ : (M₁:ℝ) ≤ |z| := (le_max_left _ _).trans ((le_max_left _ _).trans hz'.le)
  have hm₂ : (M₂:ℝ) ≤ |z| := (le_max_right _ _).trans ((le_max_left _ _).trans hz'.le)
  have hmR : 2*R ≤ |z| := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hz'.le))
  have hmOne : 1 ≤ |z| := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hz'.le))
  have hmD : 4*D*(2*(B w+C w)+1) ≤ |z| :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hz'.le))
  have hmH : |H u|+2 ≤ |z| :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hz'.le))
  have hsp := cutSlice_quadratic_le F v z R D (B w) (C w) hv.1.le hmR
    (show v.val.2-v.val.1.1.2 ≤ D by dsimp [D]; linarith [hv.2.2.2.1.2,hv.2.2.1.1])
    ((le_abs_self _).trans (hM₁ ⟨(v.val.1.1,(z,v.val.2)),mem_univ _,mem_univ _,v.property.2.2.1⟩
      hv.1.le (Ioo_subset_Icc_self hv.2.2.1) (Ioo_subset_Icc_self hv.2.2.2.1) hm₁))
    ((le_abs_self _).trans (hM₂ ⟨((z,v.val.2),v.val.1.2),mem_univ _,mem_univ _,v.property.2.2.2⟩
      hv.2.1.le (Ioo_subset_Icc_self hv.2.2.2.1) (Ioo_subset_Icc_self hv.2.2.2.2) hm₂))
  have hmul₁ := mul_le_mul_of_nonneg_left (show |z|+1 ≤ 2*|z| by linarith) hBC.le
  have hdiv : 2*(B w+C w)+1 ≤ |z|/(4*D) := (le_div_iff₀ (by positivity)).2 (by linarith [hmD])
  have hmul₂ := mul_le_mul_of_nonneg_left hdiv (abs_nonneg z)
  rw [← mul_div_assoc,← pow_two] at hmul₂
  exact hsp.trans (by nlinarith only [hmH,neg_abs_le (H u),hHv,hmul₁,hmul₂])

/-- For any compact-open subsequential limit of the actual SHE fields,
max composition holds for all cuts on one probability-one event. -/
theorem ae_landscapeMaxComposition_all_cuts_of_tendstoInDistribution
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) (hLaw : FullSHEAiryCrossoverLaw Z)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (X : ℕ → (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ))
    (mX : ∀ n, Measurable (X n))
    (hX : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e, X n ω e = landscapeSHEHeight Z (hT n) e ω)
    (L : Ω → C(SHEEndpointDomain univ,ℝ))
    (hL : TendstoInDistribution X atTop L (fun _ => whiteNoiseLaw) ν) :
    ∀ᵐ ω ∂ν, ∀ u : SHECutDomain univ, BddAbove (range (landscapeCutSlice (L ω) u)) ∧
      L ω (SHECutDomain.endpoints u) = sSup (range (landscapeCutSlice (L ω) u)) := by
  obtain ⟨D,_,hd,h⟩ := exists_dense_ae_landscapeMaxComposition_of_tendstoInDistribution
    Z mZ hLaw T hT hScale X hX L hL
  filter_upwards [h,ae_landscapeCutSlice_localSpatialBound_of_tendstoInDistribution
    Z mZ hLaw T hT hScale X mX hX L hL] with ω hω hTail
  intro u
  refine ⟨⟨L ω (SHECutDomain.endpoints u),?_⟩,
    landscapeMaxComposition_of_dense_of_localSpatialBound (L ω) hd hω.1 hω.2 hTail u⟩
  rintro _ ⟨z,rfl⟩
  exact hω.2 u z

/-- The path-space characterization of Definition 1.2 relative to a
prescribed unit-time parabolic sheet law. -/
structure LandscapeMetricLaw (ν : Measure C(SHEEndpointDomain univ,ℝ))
    (σ : Measure C(ℝ × ℝ,ℝ)) : Prop where
  fixedCut : LandscapeFixedCutLaw ν σ
  composition : ∀ᵐ L ∂ν, ∀ u : SHECutDomain univ, BddAbove (range (landscapeCutSlice L u)) ∧
    L (SHECutDomain.endpoints u) = sSup (range (landscapeCutSlice L u))

/-- Conditional on the scalar crossover identity and the unit-time
sheet limit, there is a unique continuous field law with the metric
composition, independent-slab and duration-scaling properties. -/
theorem existsUnique_landscapeMetricLaw_of_unitSheetLimit
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z) (σ : ProbabilityMeasure C(ℝ × ℝ,ℝ))
    (hUnit : LandscapeUnitSheetLimit Z σ) :
    ∃! ν : ProbabilityMeasure C(SHEEndpointDomain univ,ℝ),
      LandscapeMetricLaw (ν : Measure C(SHEEndpointDomain univ,ℝ)) (σ : Measure C(ℝ × ℝ,ℝ)) := by
  let T (n : ℕ) : ℝ := (n:ℝ)+1
  have hT (n : ℕ) : 0 < T n := by unfold T; positivity
  have hScale : Tendsto T atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  choose X mX hX using fun n => exists_measurable_landscapeSHEHeight Z mZ (hT n)
  obtain ⟨ν,hν,hLim⟩ := exists_tendstoInDistribution_landscapeSHEHeight_fixedCutLaw
    Z mZ hLaw σ hUnit T hT hScale X hX mX
  have : IsProbabilityMeasure (ν : Measure C(SHEEndpointDomain univ,ℝ)) := ν.property
  refine ⟨ν,⟨hν,ae_landscapeMaxComposition_all_cuts_of_tendstoInDistribution
    Z mZ hLaw T hT hScale X mX hX id hLim⟩,?_⟩
  intro ν' hν'
  apply Subtype.ext
  exact @LandscapeFixedCutLaw.measure_eq (ν' : Measure C(SHEEndpointDomain univ,ℝ))
    (ν : Measure C(SHEEndpointDomain univ,ℝ)) ν'.property ν.property _ hν'.fixedCut hν

/-- Full-space compact-open convergence to a law satisfying all of
Definition 1.2, conditional on the actual scalar identity and unit-sheet
convergence to the prescribed parabolic Airy sheet law. -/
theorem exists_tendstoInDistribution_landscapeSHEHeight_metricLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z) (σ : ProbabilityMeasure C(ℝ × ℝ,ℝ))
    (hUnit : LandscapeUnitSheetLimit Z σ)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (X : ℕ → (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ))
    (hX : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e, X n ω e = landscapeSHEHeight Z (hT n) e ω)
    (mX : ∀ n, Measurable (X n)) :
    ∃ ν : ProbabilityMeasure C(SHEEndpointDomain univ,ℝ),
      LandscapeMetricLaw (ν : Measure C(SHEEndpointDomain univ,ℝ)) (σ : Measure C(ℝ × ℝ,ℝ)) ∧
      TendstoInDistribution X atTop id (fun _ => whiteNoiseLaw) (ν : Measure C(SHEEndpointDomain univ,ℝ)) := by
  obtain ⟨ν,hν,hLim⟩ := exists_tendstoInDistribution_landscapeSHEHeight_fixedCutLaw
    Z mZ hLaw σ hUnit T hT hScale X hX mX
  have : IsProbabilityMeasure (ν : Measure C(SHEEndpointDomain univ,ℝ)) := ν.property
  exact ⟨ν,⟨hν,ae_landscapeMaxComposition_all_cuts_of_tendstoInDistribution
    Z mZ hLaw T hT hScale X mX hX id hLim⟩,hLim⟩

end HalfSpaceKPZ.Polymer
