module

public import HalfSpaceKPZ.Probability.SHEContinuousVersions
public import HalfSpaceKPZ.Probability.SHEComposition

/-! # Chapman–Kolmogorov for continuous versions of the SHE -/

noncomputable section

public section

open MeasureTheory Set
open scoped NNReal

namespace HalfSpaceKPZ

/-- Choose a jointly measurable version of a continuous kernel, preserving
its pathwise properties and its values on a common event. -/
theorem ContinuousSHEVersion.exists_jointlyMeasurable
    {p : ℝ → ℝ → ℝ → ℝ} {H : ∀ d, GaussianKernelBound p d} {S : Set ℝ}
    (X : ContinuousSHEVersion H S) :
    ∃ Y : ContinuousSHEVersion H S, Measurable (Function.uncurry Y.kernel) ∧
      (∀ ω, Continuous (fun x ↦ Y.kernel x ω)) ∧
      ∀ᵐ ω ∂whiteNoiseLaw, ∀ x, X.kernel x ω = Y.kernel x ω := by
  have hM (x : SHEEndpointDomain S) : AEMeasurable (X.kernel x) whiteNoiseLaw :=
    (Lp.stronglyMeasurable _).measurable.aemeasurable.congr (X.ae_eq x)
  obtain ⟨Y,hY,hYC,hEq⟩ := exists_measurable_continuous_version X.kernel hM
    (X.ae_continuous_and_holder.mono fun _ h ↦ h.1)
  have hAE (x : SHEEndpointDomain S) :
      ⇑(sheChaosKernel (H (x.val.2.2-x.val.1.2)) x.property.2.2) =ᵐ[whiteNoiseLaw] Y x :=
    (X.ae_eq x).trans (hEq.mono fun _ h ↦ h x)
  have hBound : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun x ↦ Y x ω) ∧
      ∀ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, x ∈ SHEEndpointNeighborhood S n →
        y ∈ SHEEndpointNeighborhood S n → dist x y ≤ 1 →
        dist (Y x ω) (Y y ω) ≤ C*dist x y^(1/16:ℝ) := by
    filter_upwards [X.ae_continuous_and_holder,hEq] with ω h hω
    exact ⟨hYC ω,fun n ↦ by simpa only [hω] using h.2 n⟩
  exact ⟨⟨Y,hAE,hBound⟩,hY,hYC,hEq⟩

/-- The original Chapman–Kolmogorov identity holds for any continuous
full-space version, at each fixed endpoint pair and deterministic cut. -/
theorem ContinuousSHEVersion.ae_compose_at_full
    (X : ContinuousSHEVersion fullSHEKernelBound univ)
    (a b : SpaceTime) {r : ℝ} (har : a.2 < r) (hrb : r < b.2) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      X.kernel ⟨(a,b),mem_univ _,mem_univ _,har.trans hrb⟩ ω =
        ∫ w, X.kernel ⟨(a,(w,r)),mem_univ _,mem_univ _,har⟩ ω *
          X.kernel ⟨((w,r),b),mem_univ _,mem_univ _,hrb⟩ ω := by
  obtain ⟨Y,hYM,_,hEq⟩ := X.exists_jointlyMeasurable
  let e (u : DirectedEndpoints) : SHEEndpointDomain univ :=
    ⟨u.val,mem_univ _,mem_univ _,u.property⟩
  have he : Measurable e := measurable_subtypeVal.subtype_mk
  let Z (z : DirectedEndpoints × (NoiseTests → ℝ)) := Y.kernel (e z.1) z.2
  have hZ : Measurable Z := hYM.comp ((he.comp measurable_fst).prodMk measurable_snd)
  have hZ' (u : DirectedEndpoints) : (fun ω ↦ Z (u,ω)) =ᵐ[whiteNoiseLaw]
      ⇑(sheChaosKernel (fullSHEKernelBound (u.val.2.2-u.val.1.2)) u.property) :=
    (Y.ae_eq (e u)).symm
  have hC := ae_sheChaosKernel_compose_at fullSHEKernelBound a b har hrb hasHeatSemigroup_fullChainKernel hZ hZ'
  filter_upwards [hC,hEq] with ω hω hw
  simpa only [Z,e,← hw] using hω

private theorem kernelChain_halfLine_eq_zero_of_lt_zero {K : ℝ≥0 → ℝ≥0 → ℝ≥0 → ℝ}
    (n : ℕ) (a b : SpaceTime) (h : a.1 < 0 ∨ b.1 < 0) (z : Fin n → SpaceTime) :
    kernelChain (halfLineChainKernel K) n a b z = 0 := by
  induction n generalizing a with
  | zero =>
    rcases h with ha | hb
    · simp only [kernelChain, halfLineChainKernel, not_le.mpr ha, false_and, ite_false]
    · simp only [kernelChain, halfLineChainKernel, not_le.mpr hb, and_false, ite_false]
  | succ n ih =>
    rw [kernelChain]
    split
    next _ =>
      rcases h with ha | hb
      · simp only [halfLineChainKernel, not_le.mpr ha, false_and, ite_false, zero_mul]
      · rw [ih (z 0) (Or.inr hb), mul_zero]
    · rfl

/-- The zero extension of the half-line chaos kernel is zero when either
endpoint is strictly outside the half-line. -/
theorem sheChaosKernel_halfLine_eq_zero_of_lt_zero {K : ℝ≥0 → ℝ≥0 → ℝ≥0 → ℝ}
    (H : ∀ T, GaussianKernelBound (halfLineChainKernel K) T) {a b : SpaceTime}
    (hab : a.2 < b.2) (h : a.1 < 0 ∨ b.1 < 0) : sheChaosKernel (H (b.2-a.2)) hab = 0 := by
  rw [sheChaosKernel_eq_tsum]
  have hTest (n : ℕ) : kernelChainTest (H (b.2-a.2)) hab n = 0 := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [coeFn_kernelChainTest (H (b.2-a.2)) hab n,
      Lp.coeFn_zero ℝ 2 (volume : Measure (Fin n → SpaceTime))] with z hz hzero
    exact hz.trans ((kernelChain_halfLine_eq_zero_of_lt_zero n a b h z).trans hzero.symm)
  simp only [sheChaosTerm, hTest, map_zero, tsum_zero]

private def clampHalfLineSHEEndpoints (u : DirectedEndpoints) : SHEEndpointDomain (Ici 0) :=
  ⟨((max 0 u.val.1.1,u.val.1.2),(max 0 u.val.2.1,u.val.2.2)),
    le_max_left ..,le_max_left ..,u.property⟩

private theorem measurable_clampHalfLineSHEEndpoints : Measurable clampHalfLineSHEEndpoints := by
  apply Measurable.subtype_mk
  change Measurable (fun u : DirectedEndpoints ↦
    ((max 0 u.val.1.1,u.val.1.2),(max 0 u.val.2.1,u.val.2.2)))
  exact ((measurable_const.max measurable_subtypeVal.fst.fst).prodMk measurable_subtypeVal.fst.snd).prodMk
    ((measurable_const.max measurable_subtypeVal.snd.fst).prodMk measurable_subtypeVal.snd.snd)

/-- Chapman–Kolmogorov for a continuous half-line version at fixed endpoints
and cut, with the intermediate position integrated over the half-line. -/
theorem ContinuousSHEVersion.ae_compose_at_halfLine
    {K : ℝ≥0 → ℝ≥0 → ℝ≥0 → ℝ} {H : ∀ T, GaussianKernelBound (halfLineChainKernel K) T}
    (X : ContinuousSHEVersion H (Ici 0)) (hp : HasHeatSemigroup (halfLineChainKernel K))
    (a b : SpaceTime) (ha : 0 ≤ a.1) (hb : 0 ≤ b.1) {r : ℝ} (har : a.2 < r) (hrb : r < b.2) :
    ∀ᵐ ω ∂whiteNoiseLaw, X.kernel ⟨(a,b),ha,hb,har.trans hrb⟩ ω =
      ∫ w in Ioi (0:ℝ),
        X.kernel ⟨(a,(max 0 w,r)),ha,le_max_left ..,har⟩ ω *
          X.kernel ⟨((max 0 w,r),b),le_max_left ..,hb,hrb⟩ ω := by
  obtain ⟨Y,hYM,_,hEq⟩ := X.exists_jointlyMeasurable
  let Z (z : DirectedEndpoints × (NoiseTests → ℝ)) :=
    if 0 ≤ z.1.val.1.1 ∧ 0 ≤ z.1.val.2.1 then Y.kernel (clampHalfLineSHEEndpoints z.1) z.2 else 0
  have hZ : Measurable Z :=
    (hYM.comp ((measurable_clampHalfLineSHEEndpoints.comp measurable_fst).prodMk measurable_snd)).ite
      ((measurableSet_le measurable_const measurable_fst.subtypeVal.fst.fst).inter
        (measurableSet_le measurable_const measurable_fst.subtypeVal.snd.fst)) measurable_const
  have hZ' (u : DirectedEndpoints) : (fun ω ↦ Z (u,ω)) =ᵐ[whiteNoiseLaw]
      ⇑(sheChaosKernel (H (u.val.2.2-u.val.1.2)) u.property) := by
    by_cases h : 0 ≤ u.val.1.1 ∧ 0 ≤ u.val.2.1
    · rcases u with ⟨⟨⟨x,s⟩,⟨y,t⟩⟩,hst⟩
      have hx : 0 ≤ x := h.1
      have hy : 0 ≤ y := h.2
      let Q (u : DirectedEndpoints) := sheChaosKernel (H (u.val.2.2-u.val.1.2)) u.property
      have hDir : (⟨((max 0 x,s),(max 0 y,t)),hst⟩ : DirectedEndpoints) = ⟨((x,s),(y,t)),hst⟩ :=
        Subtype.ext (by rw [max_eq_right hx,max_eq_right hy])
      have hEqQ : sheChaosKernel (a := (max 0 x,s)) (b := (max 0 y,t)) (H (t-s)) hst =
          sheChaosKernel (a := (x,s)) (b := (y,t)) (H (t-s)) hst := congrArg Q hDir
      simpa only [Z, hx, hy, and_self, ite_true, clampHalfLineSHEEndpoints, hEqQ,
        max_eq_right hx, max_eq_right hy] using
        (Y.ae_eq (clampHalfLineSHEEndpoints ⟨((x,s),(y,t)),hst⟩)).symm
    · have hOut : u.val.1.1 < 0 ∨ u.val.2.1 < 0 := by
        by_cases h₁ : 0 ≤ u.val.1.1
        · exact Or.inr (lt_of_not_ge fun h₂ ↦ h ⟨h₁,h₂⟩)
        · exact Or.inl (lt_of_not_ge h₁)
      rw [sheChaosKernel_halfLine_eq_zero_of_lt_zero H u.property hOut]
      simpa only [Z, ite_eq_right h, Pi.zero_def] using (Lp.coeFn_zero ℝ 2 whiteNoiseLaw).symm
  have hC := ae_sheChaosKernel_compose_at H a b har hrb hp hZ hZ'
  filter_upwards [hC,hEq] with ω hω hw
  let F (w : ℝ) := X.kernel ⟨(a,(max 0 w,r)),ha,le_max_left ..,har⟩ ω *
      X.kernel ⟨((max 0 w,r),b),le_max_left ..,hb,hrb⟩ ω
  have hE (w : ℝ) : Z (⟨(a,(w,r)),har⟩,ω) * Z (⟨((w,r),b),hrb⟩,ω) = (Ici 0).indicator F w := by
    by_cases hw₀ : 0 ≤ w
    · simp only [Z,ha,hb,hw₀,and_self,ite_true,clampHalfLineSHEEndpoints,max_eq_right ha,max_eq_right hb,
        indicator_of_mem (show w ∈ Ici (0:ℝ) from hw₀),F,← hw]
    · simp only [Z,ha,hb,hw₀,true_and,and_true,ite_false,mul_zero,
        indicator_of_notMem (show w ∉ Ici (0:ℝ) from hw₀)]
  simp_rw [hE] at hω
  rw [integral_indicator measurableSet_Ici, ← restrict_Ioi_eq_restrict_Ici] at hω
  simpa only [Z,ha,hb,and_self,ite_true,clampHalfLineSHEEndpoints,max_eq_right ha,max_eq_right hb,← hw,F] using hω

end HalfSpaceKPZ
