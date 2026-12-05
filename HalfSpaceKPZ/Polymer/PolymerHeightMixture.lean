module

public import HalfSpaceKPZ.Polymer.PolymerOrder
public import HalfSpaceKPZ.Probability.SHEJointComposition
public import HalfSpaceKPZ.Probability.SHEContinuousPositivity

/-! # The touching and avoiding contributions to the Robin height -/

public section

open Filter MeasureTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- At interior endpoints the Robin kernel is strictly larger than the
Dirichlet kernel on the same noise. At an intermediate cut, the product
of the two Robin kernels is positive at the wall, where the Dirichlet
product vanishes. Continuity makes the integral inequality strict. -/
theorem ae_dirichlet_lt_robin_kernel (α : ℝ)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (a b : SpaceTime) (ha : 0 < a.1) (hb : 0 < b.1) (hab : a.2 < b.2) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      D.kernel ⟨(a,b),ha.le,hb.le,hab⟩ ω < R.kernel ⟨(a,b),ha.le,hb.le,hab⟩ ω := by
  let r := (a.2+b.2)/2
  have har : a.2 < r := by unfold r; linarith
  have hrb : r < b.2 := by unfold r; linarith
  let L (u : ℝ) : SHEEndpointDomain (Ici 0) := ⟨(a,(max 0 u,r)),ha.le,le_max_left ..,har⟩
  let U (u : ℝ) : SHEEndpointDomain (Ici 0) := ⟨((max 0 u,r),b),le_max_left ..,hb.le,hrb⟩
  have cL : Continuous L := (continuous_const.prodMk ((continuous_const.max continuous_id).prodMk continuous_const)).subtype_mk _
  have cU : Continuous U := (((continuous_const.max continuous_id).prodMk continuous_const).prodMk continuous_const).subtype_mk _
  have hwall : ∀ᵐ ω ∂whiteNoiseLaw, D.kernel (L 0) ω = 0 := by
    let x : ℝ≥0 := ⟨a.1,ha.le⟩
    let e₀ : SHEEndpointDomain (Ici 0) := ⟨(a,(0,r)),ha.le,le_rfl,har⟩
    have he₀ : L 0 = e₀ := Subtype.ext (by simp [L,e₀])
    rw [he₀]
    have h : D.kernel e₀ =ᵐ[whiteNoiseLaw] ⇑(dirichletSHEKernel a.2 r x 0 har) := (D.ae_eq e₀).symm
    have hz : dirichletSHEKernel a.2 r x 0 har = 0 := dirichletSHEKernel_zero_right _ _ x har
    rw [hz] at h
    exact h.trans (Lp.coeFn_zero ..)
  have hCD := D.ae_compose_at_halfLine hasHeatSemigroup_dirichletChainKernel a b ha.le hb.le har hrb
  have hCR := R.ae_compose_at_halfLine (hasHeatSemigroup_robinChainKernel α) a b ha.le hb.le har hrb
  filter_upwards [hCD,hCR,D.ae_continuous_and_holder,R.ae_continuous_and_holder,
    D.ae_pos_dirichlet,R.ae_pos_robin α,ae_continuousSHEVersion_order (le_refl α) D F R R,hwall]
      with ω hD hR cD cR pD pR hle hz
  let e : SHEEndpointDomain (Ici 0) := ⟨(a,b),ha.le,hb.le,hab⟩
  let f (u : ℝ) := R.kernel (L u) ω * R.kernel (U u) ω
  let g (u : ℝ) := D.kernel (L u) ω * D.kernel (U u) ω
  let ρ := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
  change D.kernel e ω = ∫ u, g u ∂ρ at hD
  change R.kernel e ω = ∫ u, f u ∂ρ at hR
  have hiR : Integrable f ρ := by
    by_contra h
    rw [integral_undef h] at hR
    exact (pR e).ne' hR
  have hiD : Integrable g ρ := by
    by_contra h
    rw [integral_undef h] at hD
    exact (pD e ha hb).ne' hD
  have hc : Continuous (fun u ↦ f u-g u) :=
    ((cR.1.comp cL).mul (cR.1.comp cU)).sub ((cD.1.comp cL).mul (cD.1.comp cU))
  have hfg (u : ℝ) : 0 ≤ f u-g u := by
    exact sub_nonneg.mpr (mul_le_mul (hle (L u)).2.2.1 (hle (U u)).2.2.1 (hle (U u)).1 (pR (L u)).le)
  have h0 : 0 < f 0-g 0 := by
    dsimp [g]
    rw [hz,zero_mul,sub_zero]
    exact mul_pos (pR (L 0)) (pR (U 0))
  have hev : ∀ᶠ u in 𝓝 (0:ℝ), 0 < f u-g u := continuousAt_const.eventually_lt hc.continuousAt h0
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp hev
  have hs : Ioo (0:ℝ) δ ⊆ Function.support (fun u ↦ f u-g u) := by
    intro u hu
    have hball : u ∈ Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hu.1]
      exact hu.2
    exact (hδ' hball).ne'
  have hρ : 0 < ρ (Ioo (0:ℝ) δ) := by
    rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr Ioo_subset_Ioi_self,Real.volume_Ioo,sub_zero]
    exact ENNReal.ofReal_pos.mpr hδ
  have hp := (integral_pos_iff_support_of_nonneg hfg (hiR.sub hiD)).mpr (hρ.trans_le (measure_mono hs))
  change 0 < ∫ u, f u-g u ∂ρ at hp
  rw [integral_sub hiR hiD,← hR,← hD] at hp
  exact sub_pos.mp hp

/-- The exact log-sum bound (5.17), including the common centering
and normalization. -/
theorem centered_scaled_log_add_bounds {p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 ≤ r) (c : ℝ) :
    let X := r*(log (p+q)+c)
    let A := r*(log p+c)
    let B := r*(log q+c)
    0 ≤ X-max A B ∧ X-max A B ≤ r*log 2 := by
  intro X A B
  have hmax : max A B = r*(log (max p q)+c) := by
    rcases le_total p q with h | h
    · have hAB : A ≤ B := mul_le_mul_of_nonneg_left (by linarith [log_le_log hp h]) hr
      rw [max_eq_right h,max_eq_right hAB]
    · have hBA : B ≤ A := mul_le_mul_of_nonneg_left (by linarith [log_le_log hq h]) hr
      rw [max_eq_left h,max_eq_left hBA]
  rw [hmax]
  have hm : 0 < max p q := hp.trans_le (le_max_left _ _)
  have hlo : max p q ≤ p+q := max_le (le_add_of_nonneg_right hq.le) (le_add_of_nonneg_left hp.le)
  have hhi : p+q ≤ 2*max p q := by linarith [le_max_left p q,le_max_right p q]
  have hl := log_le_log hm hlo
  have hh := log_le_log (add_pos hp hq) hhi
  rw [log_mul two_ne_zero hm.ne'] at hh
  change 0 ≤ r*(log (p+q)+c)-r*(log (max p q)+c) ∧
    r*(log (p+q)+c)-r*(log (max p q)+c) ≤ r*log 2
  rw [← mul_sub]
  exact ⟨mul_nonneg hr (by linarith),mul_le_mul_of_nonneg_left (by linarith) hr⟩

/-- The log-sum comparison for the actual Robin and Dirichlet kernels,
for any deterministic pair of interior endpoints on the common noise. -/
theorem ae_polymerHeightMixture (α : ℝ)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (a b : SpaceTime) (ha : 0 < a.1) (hb : 0 < b.1) (hab : a.2 < b.2)
    {r : ℝ} (hr : 0 ≤ r) (c : ℝ) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      let e : SHEEndpointDomain (Ici 0) := ⟨(a,b),ha.le,hb.le,hab⟩
      let X := r*(log (R.kernel e ω)+c)
      let A := r*(log (D.kernel e ω)+c)
      let B := r*(log (R.kernel e ω-D.kernel e ω)+c)
      0 ≤ X-max A B ∧ X-max A B ≤ r*log 2 := by
  filter_upwards [ae_dirichlet_lt_robin_kernel α D F R a b ha hb hab,D.ae_pos_dirichlet] with ω hlt hD
  let e : SHEEndpointDomain (Ici 0) := ⟨(a,b),ha.le,hb.le,hab⟩
  have hLT : D.kernel e ω < R.kernel e ω := hlt
  have h := centered_scaled_log_add_bounds (hD e ha hb) (sub_pos.mpr hLT) hr c
  have hsum : D.kernel e ω+(R.kernel e ω-D.kernel e ω) = R.kernel e ω := by ring
  simpa only [hsum] using h

/-- The normalized touching height decreases with the Robin parameter,
on the common noise, at each deterministic interior endpoint pair. -/
theorem ae_touchingHeight_antitone {α β : ℝ} (hαβ : α ≤ β)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (Rα : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (Rβ : ContinuousSHEVersion (robinSHEKernelBound β) (Ici 0))
    (a b : SpaceTime) (ha : 0 < a.1) (hb : 0 < b.1) (hab : a.2 < b.2)
    {r : ℝ} (hr : 0 ≤ r) (c : ℝ) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      let e : SHEEndpointDomain (Ici 0) := ⟨(a,b),ha.le,hb.le,hab⟩
      r*(log (Rβ.kernel e ω-D.kernel e ω)+c) ≤ r*(log (Rα.kernel e ω-D.kernel e ω)+c) := by
  filter_upwards [ae_dirichlet_lt_robin_kernel β D F Rβ a b ha hb hab,
    ae_continuousSHEVersion_order hαβ D F Rα Rβ] with ω h hle
  let e : SHEEndpointDomain (Ici 0) := ⟨(a,b),ha.le,hb.le,hab⟩
  have hlog := log_le_log (sub_pos.mpr h) (sub_le_sub_right (hle e).2.2.2 (D.kernel e ω))
  exact mul_le_mul_of_nonneg_left (by linarith) hr

end HalfSpaceKPZ.Polymer
