module

public import HalfSpaceKPZ.Polymer.OrnsteinUhlenbeckPathClockEquiv
public import HalfSpaceKPZ.Polymer.FiniteRankWindowLaws
import HalfSpaceKPZ.Probability.BrownianAvoidingBridgePositivity

/-! # A measurable ordered OU bridge kernel for the whole finite window -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem ouClock_positive {T : ℝ≥0} (hT : 0 < T) : 0 < ouBrownianClock T := by
  have h := ouBrownianClock_strictMono hT
  simpa only [ouBrownianClock_zero] using h

private def ouWindowBrownianParameters {n : ℕ} (T : ℝ≥0) (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    BrownianBridgeBandParameters n 0 0 :=
  (p.1,fun i ↦ Real.exp (T:ℝ)*p.2 i,Fin.elim0,Fin.elim0)

private theorem measurable_ouWindowBrownianParameters (n : ℕ) (T : ℝ≥0) :
    Measurable (ouWindowBrownianParameters (n := n) T) :=
  measurable_fst.prodMk ((Measurable.of_eval fun i ↦ ((measurable_pi_apply i).comp measurable_snd).const_mul _).prodMk
    (measurable_const.prodMk measurable_const))

/-- The full ordered finite OU bridge with endpoints read in descending order. -/
def ouOrderedBridgeWindowKernel (n : ℕ) {T : ℝ≥0} (hT : 0 < T) :
    Kernel ((Fin n → ℝ) × (Fin n → ℝ)) (BrownianBridgeFamily n) :=
  ((brownianAvoidingBridgeFamilyKernel 1 (ouClock_positive hT)).comap
      (ouWindowBrownianParameters T) (measurable_ouWindowBrownianParameters n T)).map
    (MeasurableEquiv.piCongrRight (fun _ : Fin n ↦ brownianToOUPathEquiv))

instance (n : ℕ) {T : ℝ≥0} (hT : 0 < T) : IsMarkovKernel (ouOrderedBridgeWindowKernel n hT) := by
  unfold ouOrderedBridgeWindowKernel
  exact Kernel.IsMarkovKernel.map _ (MeasurableEquiv.measurable _)

private theorem brownian_ordered_no_walls_pos {n : ℕ} {D : ℝ≥0} (hD : 0 < D)
    (p : BrownianBridgeBandParameters n 0 0) (hx : StrictAnti p.1) (hy : StrictAnti p.2.1) :
    0 < brownianBridgeFamilyReferenceKernel 1 hD p (brownianBridgeBandEvent D p.2.2.1 p.2.2.2) := by
  let θ (t : ℝ≥0) := (t:ℝ)/(D:ℝ)
  let g (i : Fin n) : C(ℝ≥0,ℝ) := ⟨fun t ↦ (1-θ t)*p.1 i+θ t*p.2.1 i,by
    have hθ : Continuous θ := NNReal.continuous_coe.div_const _
    exact ((continuous_const.sub hθ).mul continuous_const).add (hθ.mul continuous_const)⟩
  have hD' : 0 < (D:ℝ) := hD
  refine brownianBridgeFamilyReferenceKernel_band_pos_of_template zero_lt_one hD p g ?_ ?_ ?_
  · intro i
    simp [g,θ]
  · intro i
    simp [g,θ,hD'.ne']
  refine ⟨fun i j hij t ht ↦ ?_,fun _ j ↦ Fin.elim0 j,fun _ j ↦ Fin.elim0 j⟩
  have h₀ : 0 ≤ θ t := div_nonneg (NNReal.coe_nonneg _) hD'.le
  have ht' : (t:ℝ) ≤ (D:ℝ) := by exact_mod_cast ht
  have h₁ : θ t ≤ 1 := (div_le_iff₀ hD').mpr (by simpa only [one_mul] using ht')
  change (1-θ t)*p.1 j+θ t*p.2.1 j < (1-θ t)*p.1 i+θ t*p.2.1 i
  by_cases hp : θ t = 1
  · simpa only [hp,sub_self,zero_mul,one_mul,zero_add] using hy hij
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx hij) (sub_pos.mpr (lt_of_le_of_ne h₁ hp)))
      (mul_le_mul_of_nonneg_left (hy hij).le h₀)

/-- On strictly ordered endpoints the Markov kernel is exactly the
independent OU bridge product conditioned on strict nonintersection. -/
theorem ouOrderedBridgeWindowKernel_apply_of_strictAnti {n : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (x y : Fin n → ℝ) (hx : StrictAnti x) (hy : StrictAnti y) :
    let ν := ouOrderedBridgeReference T x y
    let S : Set (BrownianBridgeFamily n) := {p | ∀ t ≤ T, StrictAnti (fun i ↦ p i t)}
    ouOrderedBridgeWindowKernel n hT (x,y) = (ν S)⁻¹ • ν.restrict S := by
  intro ν S
  let hD := ouClock_positive hT
  let F := MeasurableEquiv.piCongrRight (fun _ : Fin n ↦ brownianToOUPathEquiv)
  let A := ouWindowBrownianParameters T (x,y)
  let μ := brownianBridgeFamilyReferenceKernel 1 hD A
  let V : Set (BrownianBridgeFamily n) := brownianBridgeBandEvent (ouBrownianClock T) A.2.2.1 A.2.2.2
  have hAZ : μ V ≠ 0 := (brownian_ordered_no_walls_pos hD A hx
    (fun i j hij ↦ mul_lt_mul_of_pos_left (hy hij) (Real.exp_pos _))).ne'
  have hV : V = {p | ∀ s ≤ ouBrownianClock T, StrictAnti (fun i ↦ p i s)} := by
    ext p
    constructor
    · exact fun h s hs i j hij ↦ h.1 i j hij s hs
    · exact fun h ↦ ⟨fun i j hij s hs ↦ h s hs hij,fun _ j ↦ Fin.elim0 j,fun _ j ↦ Fin.elim0 j⟩
  unfold ouOrderedBridgeWindowKernel
  rw [Kernel.map_apply _ F.measurable,Kernel.comap_apply]
  change (brownianAvoidingBridgeFamilyLaw 1 hD A).map F = _
  unfold brownianAvoidingBridgeFamilyLaw
  change (if μ V = 0 then μ else (μ V)⁻¹ • μ.restrict V).map F = _
  rw [ite_eq_right hAZ,hV]
  unfold μ
  rw [brownianBridgeFamilyReferenceKernel_apply_pi]
  exact ouOrderedBridgeWindow_eq_brownian_clock_map T x y

/-- Keep only the closed OU window, packing the ranks into a single
continuous function on rank and relative time. -/
@[expose] def compactOUWindow (n : ℕ) (T : ℝ≥0) (p : BrownianBridgeFamily n) : FiniteRankWindow n T where
  toFun q := p q.1 q.2.val
  continuous_toFun := continuous_eval.comp
    ((continuous_of_discreteTopology.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd))

theorem measurable_compactOUWindow (n : ℕ) (T : ℝ≥0) : Measurable (compactOUWindow n T) := by
  let : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace
  exact ContinuousMap.measurable_iff_eval.mpr
    (fun q ↦ (ContinuousMap.measurable_eval q.2.val).comp (measurable_pi_apply q.1))

/-- Endpoint configurations read from the outer restriction. -/
@[expose] def ouWindowEndpoints (n : ℕ) (a : ℝ) (T : ℝ≥0) (z : FiniteRankOutside n a T) :
    (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun i ↦ z (i,⟨a,Or.inl le_rfl⟩),fun i ↦ z (i,⟨a+(T:ℝ),Or.inr le_rfl⟩))

theorem measurable_ouWindowEndpoints (n : ℕ) (a : ℝ) (T : ℝ≥0) :
    Measurable (ouWindowEndpoints n a T) := by
  let : LocallyCompactSpace (Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ) :=
    (isClosed_Iic.union isClosed_Ici).locallyCompactSpace
  exact (Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _).prodMk
    (Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _)

/-- The ordered OU sampler on the whole finite rank window depends on
the continuous outer restriction through the two endpoint configurations. -/
def finiteRankOUWindowKernel (n : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    Kernel (FiniteRankOutside n a T) (FiniteRankWindow n T) :=
  ((ouOrderedBridgeWindowKernel n hT).comap (ouWindowEndpoints n a T) (measurable_ouWindowEndpoints n a T)).map
    (compactOUWindow n T)

instance (n : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) : IsMarkovKernel (finiteRankOUWindowKernel n a hT) := by
  unfold finiteRankOUWindowKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_compactOUWindow n T)

theorem finiteRankOUWindowKernel_apply (n : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (z : FiniteRankOutside n a T) :
    finiteRankOUWindowKernel n a hT z =
      (ouOrderedBridgeWindowKernel n hT (ouWindowEndpoints n a T z)).map (compactOUWindow n T) := by
  unfold finiteRankOUWindowKernel
  rw [Kernel.map_apply _ (measurable_compactOUWindow n T),Kernel.comap_apply]

end HalfSpaceKPZ.Polymer
