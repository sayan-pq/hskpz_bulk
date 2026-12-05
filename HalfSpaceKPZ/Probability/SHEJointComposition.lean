module

public import HalfSpaceKPZ.Probability.SHEContinuousComposition
public import HalfSpaceKPZ.Probability.SHEShellSupremum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! # A common Chapman–Kolmogorov event for the continuous SHE kernels -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace HalfSpaceKPZ

/-- Two endpoints and a strictly intermediate time. -/
@[expose] def SHECutDomain (S : Set ℝ) : Set ((SpaceTime × SpaceTime) × ℝ) :=
  {u | u.1.1.1 ∈ S ∧ u.1.2.1 ∈ S ∧ u.1.1.2 < u.2 ∧ u.2 < u.1.2.2}

/-- The endpoints associated with a cut parameter. -/
@[expose] def SHECutDomain.endpoints {S : Set ℝ} (u : SHECutDomain S) : SHEEndpointDomain S :=
  ⟨u.val.1,u.property.1,u.property.2.1,u.property.2.2.1.trans u.property.2.2.2⟩

private def cutLeft {S : Set ℝ} (u : SHECutDomain S) (w : S) : SHEEndpointDomain S :=
  ⟨(u.val.1.1,(w.val,u.val.2)),u.property.1,w.property,u.property.2.2.1⟩

private def cutRight {S : Set ℝ} (u : SHECutDomain S) (w : S) : SHEEndpointDomain S :=
  ⟨((w.val,u.val.2),u.val.1.2),w.property,u.property.2.1,u.property.2.2.2⟩

variable {p : ℝ → ℝ → ℝ → ℝ} {H : ∀ T, GaussianKernelBound p T} {S : Set ℝ}

private def cutIntegrand (Z : ContinuousSHEVersion H S) (ω : NoiseTests → ℝ)
    (u : SHECutDomain S) (w : ℝ) : ℝ := by
  classical
  exact if hw : w ∈ S then Z.kernel (cutLeft u ⟨w,hw⟩) ω * Z.kernel (cutRight u ⟨w,hw⟩) ω else 0

/-- Integrating the product of the two kernels at the intermediate
position. The exclusion of positions outside the spatial domain is
built into the integrand. -/
def sheCutComposition (Z : ContinuousSHEVersion H S) (u : SHECutDomain S) (ω : NoiseTests → ℝ) :
    ℝ := ∫ w, cutIntegrand Z ω u w

private theorem continuous_cutIntegrand_left (Z : ContinuousSHEVersion H S) (ω : NoiseTests → ℝ)
    (hC : Continuous (fun u ↦ Z.kernel u ω)) (w : ℝ) :
    Continuous (fun u ↦ cutIntegrand Z ω u w) := by
  classical
  by_cases hw : w ∈ S
  · simp only [cutIntegrand,dite_eq_left hw]
    exact (hC.comp ((continuous_subtypeVal.fst.fst.prodMk
      (continuous_const.prodMk continuous_subtypeVal.snd)).subtype_mk _)).mul
      (hC.comp (((continuous_const.prodMk continuous_subtypeVal.snd).prodMk
        continuous_subtypeVal.fst.snd).subtype_mk _))
  · simp only [cutIntegrand,dite_eq_right hw]
    exact continuous_const

private theorem measurable_cutIntegrand_right (Z : ContinuousSHEVersion H S) (ω : NoiseTests → ℝ)
    (hC : Continuous (fun u ↦ Z.kernel u ω)) (hS : MeasurableSet S) (u : SHECutDomain S) :
    Measurable (cutIntegrand Z ω u) := by
  classical
  let f (w : S) := Z.kernel (cutLeft u w) ω * Z.kernel (cutRight u w) ω
  have h : Continuous f := (hC.comp ((continuous_const.prodMk
    (continuous_subtypeVal.prodMk continuous_const)).subtype_mk _)).mul
    (hC.comp (((continuous_subtypeVal.prodMk continuous_const).prodMk
      continuous_const).subtype_mk _))
  exact h.measurable.dite (g := fun _ ↦ 0) measurable_const hS

private theorem eventually_mem_cutWindows {S : Set ℝ} (u : SHECutDomain S) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ᶠ v in 𝓝 u, ∀ w : S,
      SHEForwardWindow K (cutLeft v w) ∧ SHEBackwardWindow K (cutRight v w) := by
  let m (v : SHECutDomain S) := max ‖v.val‖
    (max (1/(v.val.2-v.val.1.1.2)) (1/(v.val.1.2.2-v.val.2)))
  have hm : Continuous m := continuous_subtypeVal.norm.max
    ((continuous_const.div (continuous_subtypeVal.snd.sub continuous_subtypeVal.fst.fst.snd)
      (fun x ↦ (sub_pos.mpr x.property.2.2.1).ne')).max
      (continuous_const.div (continuous_subtypeVal.fst.snd.snd.sub continuous_subtypeVal.snd)
        (fun x ↦ (sub_pos.mpr x.property.2.2.2).ne')))
  obtain ⟨K,hK⟩ := exists_nat_gt (max 1 (m u))
  have h1 : 1 ≤ K := by exact_mod_cast ((le_max_left _ _).trans hK.le)
  have hlt : m u < (K:ℝ) := (le_max_right _ _).trans_lt hK
  refine ⟨K,h1,((hm.continuousAt (x := u)).eventually_lt continuousAt_const hlt).mono fun v hv w ↦ ?_⟩
  have hn : ‖v.val‖ ≤ (K:ℝ) := (le_max_left _ _).trans hv.le
  have hA := (norm_fst_le v.val).trans hn
  have hR := (norm_snd_le v.val).trans hn
  have ha := (norm_fst_le v.val.1).trans hA
  have hb := (norm_snd_le v.val.1).trans hA
  have hk : 0 < (K:ℝ) := by exact_mod_cast (zero_lt_one.trans_le h1)
  have hL : 1/(K:ℝ) ≤ v.val.2-v.val.1.1.2 := by
    exact one_div_le (sub_pos.mpr v.property.2.2.1) hk |>.mp
      ((le_max_left _ _).trans ((le_max_right _ _).trans hv.le))
  have hU : 1/(K:ℝ) ≤ v.val.1.2.2-v.val.2 := by
    exact one_div_le (sub_pos.mpr v.property.2.2.2) hk |>.mp
      ((le_max_right _ _).trans ((le_max_right _ _).trans hv.le))
  exact ⟨⟨(norm_fst_le v.val.1.1).trans ha,(norm_snd_le v.val.1.1).trans ha,hR,hL⟩,
    ⟨(norm_fst_le v.val.1.2).trans hb,hR,(norm_snd_le v.val.1.2).trans hb,hU⟩⟩

private theorem ae_continuous_sheCutComposition (Z : ContinuousSHEVersion H S)
    (hsym : ∀ d x y, p d x y = p d y x) (hBounds : SHEHasIncrementBounds p S)
    (hS : IsClosed S) (h0 : 0 ∈ S)
    (hSn : ∀ y ∈ S, ∀ n : ℕ, (if y < 0 then -1 else 1)*(n:ℝ) ∈ S) :
    ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun u ↦ sheCutComposition Z u ω) := by
  have hF (n : ℕ) := Z.ae_forwardWindow_bound hsym hBounds hS h0 hSn (K := n+1) (by omega)
  have hB (n : ℕ) := Z.ae_backwardWindow_bound hsym hBounds hS h0 hSn (K := n+1) (by omega)
  filter_upwards [ae_all_iff.mpr hF,ae_all_iff.mpr hB,Z.ae_continuous_and_holder] with ω hf hb hC
  rw [continuous_iff_continuousAt]
  intro u
  obtain ⟨K,hK,hEv⟩ := eventually_mem_cutWindows u
  obtain ⟨A,hA,hA'⟩ := hf (K-1)
  obtain ⟨B,hB,hB'⟩ := hb (K-1)
  rw [Nat.sub_add_cancel hK] at hA' hB'
  let φ (w : ℝ) := A*B*(1+w^2)⁻¹
  have hφ : Integrable φ := integrable_inv_one_add_sq.const_mul _
  apply tendsto_integral_filter_of_dominated_convergence φ
  · exact .of_forall fun v ↦ (measurable_cutIntegrand_right Z ω hC.1 hS.measurableSet v).aestronglyMeasurable
  · refine hEv.mono fun v hv ↦ ae_of_all _ fun w ↦ ?_
    classical
    by_cases hw : w ∈ S
    · have ha := hA' (cutLeft v ⟨w,hw⟩) (hv ⟨w,hw⟩).1
      have hb := hB' (cutRight v ⟨w,hw⟩) (hv ⟨w,hw⟩).2
      rw [cutIntegrand,dite_eq_left hw,norm_mul]
      have hp : 0 ≤ (1+w^2)⁻¹ := by positivity
      have hp' : (1+w^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg w])
      exact (mul_le_mul ha hb (norm_nonneg _) (mul_nonneg hA hp)).trans
        (by change A*(1+w^2)⁻¹*(B*(1+w^2)⁻¹) ≤ φ w
            rw [mul_mul_mul_comm A _ B _]
            exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp hp') (mul_nonneg hA hB))
    · rw [cutIntegrand,dite_eq_right hw,norm_zero]
      exact mul_nonneg (mul_nonneg hA hB) (by positivity)
  · exact hφ
  · exact ae_of_all (volume : Measure ℝ) fun w ↦
      (continuous_cutIntegrand_left Z ω hC.1 w).continuousAt.tendsto

/-- Full-line stochastic Chapman–Kolmogorov holds at all endpoint pairs
and intermediate times on one event. -/
theorem ContinuousSHEVersion.ae_compose_full
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ u : SHECutDomain univ,
      Z.kernel (SHECutDomain.endpoints u) ω = sheCutComposition Z u ω := by
  apply ae_forall_eq_of_ae_continuous
  · exact Z.ae_continuous_and_holder.mono fun _ h ↦ h.1.comp
      (continuous_subtypeVal.fst.subtype_mk _)
  · exact ae_continuous_sheCutComposition Z fullChainKernel_symm sheHasIncrementBounds_full
      isClosed_univ (mem_univ _) (fun _ _ _ ↦ mem_univ _)
  · intro u
    have h := Z.ae_compose_at_full u.val.1.1 u.val.1.2 u.property.2.2.1 u.property.2.2.2
    filter_upwards [h] with ω hω
    change Z.kernel ⟨(u.val.1.1,u.val.1.2),mem_univ _,mem_univ _,
      u.property.2.2.1.trans u.property.2.2.2⟩ ω = _
    simpa only [sheCutComposition,cutIntegrand,cutLeft,cutRight,dite_eq_left (mem_univ _)] using hω

/-- Simultaneous full-line composition in the ordinary spatial integral form. -/
theorem ContinuousSHEVersion.ae_compose_full_apply
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ (a b : SpaceTime) (r : ℝ) (har : a.2 < r) (hrb : r < b.2),
      (∫ w, Z.kernel ⟨(a,(w,r)),mem_univ _,mem_univ _,har⟩ ω *
          Z.kernel ⟨((w,r),b),mem_univ _,mem_univ _,hrb⟩ ω) =
        Z.kernel ⟨(a,b),mem_univ _,mem_univ _,har.trans hrb⟩ ω := by
  filter_upwards [Z.ae_compose_full] with ω h a b r har hrb
  let u : SHECutDomain univ := ⟨((a,b),r),mem_univ _,mem_univ _,har,hrb⟩
  simpa only [u, sheCutComposition, SHECutDomain.endpoints, cutIntegrand, cutLeft, cutRight,
    dite_eq_left (mem_univ _)] using (h u).symm

/-- Half-line stochastic Chapman–Kolmogorov holds at all endpoint pairs
and intermediate times on one event, including boundary endpoints. -/
theorem ContinuousSHEVersion.ae_compose_halfLine
    {K : ℝ≥0 → ℝ≥0 → ℝ≥0 → ℝ} {H : ∀ T, GaussianKernelBound (halfLineChainKernel K) T}
    (Z : ContinuousSHEVersion H (Ici 0)) (hp : HasHeatSemigroup (halfLineChainKernel K))
    (hsym : ∀ d x y, halfLineChainKernel K d x y = halfLineChainKernel K d y x)
    (hBounds : SHEHasIncrementBounds (halfLineChainKernel K) (Ici 0)) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ u : SHECutDomain (Ici 0),
      Z.kernel (SHECutDomain.endpoints u) ω = sheCutComposition Z u ω := by
  apply ae_forall_eq_of_ae_continuous
  · exact Z.ae_continuous_and_holder.mono fun _ h ↦ h.1.comp
      (continuous_subtypeVal.fst.subtype_mk _)
  · exact ae_continuous_sheCutComposition Z hsym hBounds isClosed_Ici le_rfl
      (fun y hy n ↦ by rw [ite_eq_right (not_lt.mpr hy),one_mul]; exact Nat.cast_nonneg _)
  · intro u
    have h := Z.ae_compose_at_halfLine hp u.val.1.1 u.val.1.2 u.property.1 u.property.2.1
      u.property.2.2.1 u.property.2.2.2
    filter_upwards [h] with ω hω
    rw [restrict_Ioi_eq_restrict_Ici] at hω
    change Z.kernel ⟨u.val.1,u.property.1,u.property.2.1,u.property.2.2.1.trans u.property.2.2.2⟩ ω =
      sheCutComposition Z u ω
    rw [hω,sheCutComposition, ← integral_indicator measurableSet_Ici]
    apply integral_congr_ae
    refine ae_of_all _ fun w ↦ ?_
    classical
    by_cases hw : w ∈ Ici (0:ℝ)
    · simp [cutIntegrand,cutLeft,cutRight,hw,max_eq_right (show 0 ≤ w from hw)]
    · simp [cutIntegrand,hw]

/-- Simultaneous composition for the continuous Dirichlet kernel. -/
theorem ContinuousSHEVersion.ae_compose_dirichlet
    (Z : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0)) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ u : SHECutDomain (Ici 0),
      Z.kernel (SHECutDomain.endpoints u) ω = sheCutComposition Z u ω :=
  Z.ae_compose_halfLine hasHeatSemigroup_dirichletChainKernel dirichletChainKernel_symm
    sheHasIncrementBounds_dirichlet

private theorem ContinuousSHEVersion.ae_compose_interior
    {p : ℝ → ℝ → ℝ → ℝ} {H : ∀ T, GaussianKernelBound p T}
    (Z : ContinuousSHEVersion H (Ici 0))
    (hcomp : ∀ᵐ ω ∂whiteNoiseLaw, ∀ u : SHECutDomain (Ici 0),
      Z.kernel (SHECutDomain.endpoints u) ω = sheCutComposition Z u ω) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ (a b : SpaceTime) (r : ℝ) (ha : 0 < a.1) (hb : 0 < b.1)
      (har : a.2 < r) (hrb : r < b.2),
      (∫ w : ℝ, if hw : 0 < w then
        Z.kernel ⟨(a,(w,r)),ha.le,hw.le,har⟩ ω * Z.kernel ⟨((w,r),b),hw.le,hb.le,hrb⟩ ω
        else 0) = Z.kernel ⟨(a,b),ha.le,hb.le,har.trans hrb⟩ ω := by
  filter_upwards [hcomp] with ω h a b r ha hb har hrb
  let u : SHECutDomain (Ici (0 : ℝ)) := ⟨((a,b),r),ha.le,hb.le,har,hrb⟩
  have hu := (h u).symm
  change sheCutComposition Z u ω = Z.kernel ⟨(a,b),ha.le,hb.le,har.trans hrb⟩ ω at hu
  rw [← hu, sheCutComposition]
  apply integral_congr_ae
  have hNoZero : ∀ᵐ w : ℝ ∂volume, w ≠ 0 :=
    ae_iff.mpr (by simp)
  filter_upwards [hNoZero] with w hw
  rcases lt_or_gt_of_ne hw with hw | hw
  · simp [cutIntegrand, show w ∉ Ici (0:ℝ) from not_le.mpr hw, hw.not_gt]
  · simp [cutIntegrand, cutLeft, cutRight, u, show w ∈ Ici (0:ℝ) from hw.le, hw]

/-- Simultaneous Dirichlet composition over strictly positive intermediate
locations, expressed with a zero extension to the full line. -/
theorem ContinuousSHEVersion.ae_compose_dirichlet_interior
    (Z : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0)) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ (a b : SpaceTime) (r : ℝ) (ha : 0 < a.1) (hb : 0 < b.1)
      (har : a.2 < r) (hrb : r < b.2),
      (∫ w : ℝ, if hw : 0 < w then
        Z.kernel ⟨(a,(w,r)),ha.le,hw.le,har⟩ ω * Z.kernel ⟨((w,r),b),hw.le,hb.le,hrb⟩ ω
        else 0) = Z.kernel ⟨(a,b),ha.le,hb.le,har.trans hrb⟩ ω :=
  Z.ae_compose_interior Z.ae_compose_dirichlet

/-- Simultaneous composition for the continuous Robin kernel. -/
theorem ContinuousSHEVersion.ae_compose_robin (α : ℝ)
    (Z : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0)) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ u : SHECutDomain (Ici 0),
      Z.kernel (SHECutDomain.endpoints u) ω = sheCutComposition Z u ω :=
  Z.ae_compose_halfLine (hasHeatSemigroup_robinChainKernel α) (robinChainKernel_symm α)
    (sheHasIncrementBounds_robin α)

/-- Simultaneous Robin composition over strictly positive intermediate
locations, expressed with a zero extension to the full line. -/
theorem ContinuousSHEVersion.ae_compose_robin_interior (α : ℝ)
    (Z : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0)) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ (a b : SpaceTime) (r : ℝ) (ha : 0 < a.1) (hb : 0 < b.1)
      (har : a.2 < r) (hrb : r < b.2),
      (∫ w : ℝ, if hw : 0 < w then
        Z.kernel ⟨(a,(w,r)),ha.le,hw.le,har⟩ ω * Z.kernel ⟨((w,r),b),hw.le,hb.le,hrb⟩ ω
        else 0) = Z.kernel ⟨(a,b),ha.le,hb.le,har.trans hrb⟩ ω :=
  Z.ae_compose_interior (Z.ae_compose_robin α)

end HalfSpaceKPZ
