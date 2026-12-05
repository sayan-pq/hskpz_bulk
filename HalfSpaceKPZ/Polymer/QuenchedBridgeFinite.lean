module

public import HalfSpaceKPZ.Probability.InhomogeneousBridge
public import HalfSpaceKPZ.Probability.SHEJointComposition
public import HalfSpaceKPZ.Probability.SHEContinuousPositivity
public import HalfSpaceKPZ.Probability.SHEContinuousIndependence
import Mathlib.Probability.Independence.Integration
import Mathlib.Order.Fin.Tuple

/-! # Quenched full-space polymer bridge densities

The SHE kernel at a fixed noise gives consistent finite bridge distributions.
Integrating their partition-weighted densities over the noise recovers the
full-space heat bridge. -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ

/-- The stochastic heat kernel, extended by zero outside strictly increasing times. -/
@[expose] def quenchedSpaceTimeKernel
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (ω : NoiseTests → ℝ) (a b : SpaceTime) : ℝ≥0∞ :=
  if h : a.2 < b.2 then ENNReal.ofReal (Z.kernel ⟨(a,b),mem_univ _,mem_univ _,h⟩ ω) else 0

theorem quenchedSpaceTimeKernel_ne_top
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (ω : NoiseTests → ℝ) (a b : SpaceTime) : quenchedSpaceTimeKernel Z ω a b ≠ ⊤ := by
  unfold quenchedSpaceTimeKernel
  split <;> simp

theorem measurable_quenchedSpaceTimeKernel
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (hZ : Measurable (Function.uncurry Z.kernel)) :
    Measurable (fun q : (NoiseTests → ℝ) × (SpaceTime × SpaceTime) ↦
      quenchedSpaceTimeKernel Z q.1 q.2.1 q.2.2) := by
  let S := {q : (NoiseTests → ℝ) × (SpaceTime × SpaceTime) | q.2.1.2 < q.2.2.2}
  have hS : MeasurableSet S := measurableSet_lt measurable_snd.fst.snd measurable_snd.snd.snd
  let e (q : S) : SHEEndpointDomain univ :=
    ⟨q.val.2,mem_univ _,mem_univ _,q.property⟩
  have he : Measurable e := (measurable_snd.comp measurable_subtypeVal).subtype_mk
  exact Measurable.dite ((hZ.comp (he.prodMk (measurable_fst.comp measurable_subtypeVal))).ennreal_ofReal)
    measurable_const hS

/-- Positivity and Chapman–Kolmogorov hold on a common event for the
nonnegative form of the quenched kernel. -/
theorem ae_quenchedSpaceTimeKernel_composes
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) :
    ∀ᵐ ω ∂whiteNoiseLaw, ComposesInSpace (quenchedSpaceTimeKernel Z ω) ∧
      ∀ (a b : SpaceTime), a.2 < b.2 → quenchedSpaceTimeKernel Z ω a b ≠ 0 := by
  filter_upwards [Z.ae_compose_full_apply, Z.ae_pos_full] with ω hC hP
  refine ⟨?_, ?_⟩
  · intro a b r har hrb
    let e : SHEEndpointDomain univ := ⟨(a,b),mem_univ _,mem_univ _,har.trans hrb⟩
    let l (w : ℝ) : SHEEndpointDomain univ := ⟨(a,(w,r)),mem_univ _,mem_univ _,har⟩
    let u (w : ℝ) : SHEEndpointDomain univ := ⟨((w,r),b),mem_univ _,mem_univ _,hrb⟩
    let f (w : ℝ) := Z.kernel (l w) ω * Z.kernel (u w) ω
    have hE : (∫ w, f w) = Z.kernel e ω := hC a b r har hrb
    have hi : Integrable f := by
      by_contra h
      rw [integral_undef h] at hE
      exact (hP e).ne' hE.symm
    have hnon (w : ℝ) : 0 ≤ f w := mul_nonneg (hP (l w)).le (hP (u w)).le
    simp only [quenchedSpaceTimeKernel, dite_eq_left har, dite_eq_left hrb, dite_eq_left (har.trans hrb)]
    rw [← show (∫ w, f w) = Z.kernel e ω from hE]
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnon)]
    apply lintegral_congr
    intro w
    exact (ENNReal.ofReal_mul (hP (l w)).le).symm
  · intro a b hab
    rw [quenchedSpaceTimeKernel, dite_eq_left hab]
    exact (ENNReal.ofReal_pos.mpr (hP _)).ne'

/-- The quenched joint law of the positions at the listed intermediate times. -/
@[expose] def quenchedBridgeSkeletonLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (ω : NoiseTests → ℝ)
    {n : ℕ} (a b : SpaceTime) (τ : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  inhomogeneousBridgeSkeletonLaw (quenchedSpaceTimeKernel Z ω) a b τ

theorem measurable_quenchedBridgeSkeletonLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (hZ : Measurable (Function.uncurry Z.kernel))
    {n : ℕ} (a b : SpaceTime) (τ : Fin n → ℝ) :
    Measurable (fun ω ↦ quenchedBridgeSkeletonLaw Z ω a b τ) :=
  measurable_withDensity (μ := volume) (measurable_inhomogeneousBridgeDensity
    (measurable_quenchedSpaceTimeKernel Z hZ) a b τ)

/-- The deterministic full-space heat kernel in space-time coordinates. -/
@[expose] def heatBridgeSpaceTimeKernel (a b : SpaceTime) : ℝ≥0∞ :=
  ENNReal.ofReal (fullChainKernel (b.2-a.2) a.1 b.1)

theorem integral_quenchedSpaceTimeKernel
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (a b : SpaceTime) (hab : a.2 < b.2) :
    (∫⁻ ω, quenchedSpaceTimeKernel Z ω a b ∂whiteNoiseLaw) = heatBridgeSpaceTimeKernel a b := by
  let e : SHEEndpointDomain univ := ⟨(a,b),mem_univ _,mem_univ _,hab⟩
  let X := sheChaosKernel (fullSHEKernelBound (b.2-a.2)) hab
  have hpos : ∀ᵐ ω ∂whiteNoiseLaw, 0 ≤ X ω := by
    filter_upwards [Z.ae_eq e, Z.ae_pos_full] with ω hEq hP
    exact hEq ▸ (hP e).le
  have hInt : Integrable X whiteNoiseLaw := by
    exact (Lp.memLp X).integrable (by norm_num)
  simp only [quenchedSpaceTimeKernel, dite_eq_left hab, heatBridgeSpaceTimeKernel]
  change (∫⁻ ω, ENNReal.ofReal (Z.kernel e ω) ∂whiteNoiseLaw) = _
  have hEq : (fun ω ↦ ENNReal.ofReal (Z.kernel e ω)) =ᵐ[whiteNoiseLaw]
      (fun ω ↦ ENNReal.ofReal (X ω)) :=
    (Z.ae_eq e).symm.mono fun _ h ↦ congrArg ENNReal.ofReal h
  rw [lintegral_congr_ae hEq, ← ofReal_integral_eq_lintegral_ofReal hInt hpos]
  exact congrArg ENNReal.ofReal (integral_sheChaosKernel _ _)

private theorem bridgeChain_eq_prod (K : SpaceTime → SpaceTime → ℝ≥0∞) (n : ℕ)
    (a b : SpaceTime) (z : Fin n → SpaceTime) :
    let v : Fin (n+2) → SpaceTime := Fin.cons (α := fun _ ↦ SpaceTime) a (Fin.snoc z b)
    bridgeChain K n a b z = ∏ i : Fin (n+1), K (v i.castSucc) (v i.succ) := by
  induction n generalizing a with
  | zero =>
    simp [bridgeChain, Fin.snoc_zero]
  | succ n ih =>
    change bridgeChain K (n+1) a b z =
      ∏ i : Fin (n+2), K (Fin.cons (α := fun _ ↦ SpaceTime) a (Fin.snoc z b) i.castSucc)
        (Fin.cons (α := fun _ ↦ SpaceTime) a (Fin.snoc z b) i.succ)
    have htail : Fin.snoc z b = Fin.cons (α := fun _ ↦ SpaceTime) (z 0) (Fin.snoc (z ∘ Fin.succ) b) := by
      rw [Fin.cons_snoc_eq_snoc_cons]
      congr 1
      exact (Fin.cons_self_tail z).symm
    rw [bridgeChain, Fin.prod_univ_succ]
    simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, htail, Fin.castSucc_succ]
    exact congrArg (K a (z 0) * ·) (ih (z 0) (z ∘ Fin.succ))

private theorem strictMono_bridgeTimes {n : ℕ} (a b : SpaceTime) (hab : a.2 < b.2)
    (z : Fin n → SpaceTime) (hz : StrictMono (fun i ↦ (z i).2))
    (hbetween : ∀ i, (z i).2 ∈ Ioo a.2 b.2) :
    StrictMono (fun i ↦ (Fin.cons (α := fun _ ↦ SpaceTime) a (Fin.snoc z b) i).2) := by
  change StrictMono (Prod.snd ∘ Fin.cons (α := fun _ ↦ SpaceTime) a (Fin.snoc z b))
  rw [Fin.comp_cons, Fin.comp_snoc, Fin.strictMono_cons]
  constructor
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.snoc_last] using hab
    · simpa only [Fin.snoc_castSucc, Function.comp_apply] using (hbetween j).1
  · intro i j hij
    induction j using Fin.lastCases with
    | last =>
      have hil : i.val < n := by
        have hj : i.val < (Fin.last n).val := hij
        simpa only [Fin.val_last] using hj
      let i' := i.castLT hil
      have hi : i'.castSucc = i := Fin.castSucc_castLT _ hil
      rw [← hi, Fin.snoc_castSucc, Fin.snoc_last]
      exact (hbetween i').2
    | cast j =>
      have hj : i.val < j.val := hij
      have hil : i.val < n := hj.trans j.isLt
      let i' := i.castLT hil
      have hi : i'.castSucc = i := Fin.castSucc_castLT _ hil
      rw [← hi, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hz (show i'.val < j.val from hj)

/-- The unnormalized polymer cylinder density has the heat-chain density as its mean. -/
theorem lintegral_quenchedBridgeChain
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (hZ : Measurable (Function.uncurry Z.kernel)) {n : ℕ}
    (a b : SpaceTime) (hab : a.2 < b.2) (z : Fin n → SpaceTime)
    (hz : StrictMono (fun i ↦ (z i).2)) (hbetween : ∀ i, (z i).2 ∈ Ioo a.2 b.2) :
    (∫⁻ ω, bridgeChain (quenchedSpaceTimeKernel Z ω) n a b z ∂whiteNoiseLaw) =
      bridgeChain heatBridgeSpaceTimeKernel n a b z := by
  let v : Fin (n+2) → SpaceTime := Fin.cons (α := fun _ ↦ SpaceTime) a (Fin.snoc z b)
  have hv : StrictMono (fun i ↦ (v i).2) := strictMono_bridgeTimes a b hab z hz hbetween
  let l (i : Fin (n+1)) := v i.castSucc
  let u (i : Fin (n+1)) := v i.succ
  have hlt (i : Fin (n+1)) : (l i).2 < (u i).2 := hv Fin.castSucc_lt_succ
  have hdisj : Pairwise (fun i j ↦ Disjoint (Ioo (l i).2 (u i).2) (Ioo (l j).2 (u j).2)) := by
    have H (i j : Fin (n+1)) (hij : i < j) :
        Disjoint (Ioo (l i).2 (u i).2) (Ioo (l j).2 (u j).2) := by
      have h := hv.monotone (Fin.succ_le_castSucc_iff.mpr hij)
      exact Set.disjoint_left.mpr fun w hi hj ↦ (hi.2.trans_le h).not_gt hj.1
    intro i j hij
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact H i j hij
    · exact (H j i hij).symm
  let e (i : Fin (n+1)) : SHEEndpointDomain univ :=
    ⟨(l i,u i),mem_univ _,mem_univ _,hlt i⟩
  have hI := iIndepFun_continuousSHEVersion_of_disjoint_times (fun _ ↦ Z)
    (fun i ↦ (l i).2) (fun i ↦ (u i).2) hdisj
  have hI' : iIndepFun (fun i ω ↦ quenchedSpaceTimeKernel Z ω (l i) (u i)) whiteNoiseLaw := by
    simpa only [quenchedSpaceTimeKernel, dite_eq_left (hlt _), Function.comp_def, e] using
      hI.comp (g := fun i f ↦ ENNReal.ofReal (f ⟨e i,Subset.rfl⟩))
        (fun i ↦ (measurable_pi_apply _).ennreal_ofReal)
  have hm (i : Fin (n+1)) : Measurable (fun ω ↦ quenchedSpaceTimeKernel Z ω (l i) (u i)) :=
    (measurable_quenchedSpaceTimeKernel Z hZ).comp (measurable_id.prodMk (measurable_const (a := (l i,u i))))
  simp only [bridgeChain_eq_prod]
  change (∫⁻ ω, ∏ i, quenchedSpaceTimeKernel Z ω (l i) (u i) ∂whiteNoiseLaw) =
    ∏ i, heatBridgeSpaceTimeKernel (l i) (u i)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hI' hm]
  exact Finset.prod_congr rfl fun i _ ↦ integral_quenchedSpaceTimeKernel Z (l i) (u i) (hlt i)

private theorem bridgeChain_heatBridgeSpaceTimeKernel {n : ℕ} (a b : SpaceTime)
    (z : Fin n → SpaceTime) (hz : StrictMono (fun i ↦ (z i).2))
    (hbetween : ∀ i, (z i).2 ∈ Ioo a.2 b.2) :
    bridgeChain heatBridgeSpaceTimeKernel n a b z = ENNReal.ofReal (kernelChain fullChainKernel n a b z) := by
  induction n generalizing a with
  | zero =>
    rfl
  | succ n ih =>
    rw [bridgeChain, kernelChain, ite_eq_left (hbetween 0)]
    have h (j : Fin n) : (z j.succ).2 ∈ Ioo (z 0).2 b.2 :=
      ⟨hz (Fin.succ_pos j), (hbetween j.succ).2⟩
    rw [ih (z 0) (z ∘ Fin.succ) (hz.comp Fin.strictMono_succ) h, heatBridgeSpaceTimeKernel,
      ENNReal.ofReal_mul ((fullSHEKernelBound 0).nonneg _ _ _ (sub_pos.mpr (hbetween 0).1))]

/-- Partition-weighted quenched cylinder probabilities are the corresponding
heat bridge probabilities multiplied by the heat kernel. -/
theorem lintegral_quenchedBridgeSkeletonLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (hZ : Measurable (Function.uncurry Z.kernel)) {n : ℕ}
    (a b : SpaceTime) (hab : a.2 < b.2) (τ : Fin n → ℝ)
    (hτ : StrictMono τ) (hbetween : ∀ i, τ i ∈ Ioo a.2 b.2)
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) :
    (∫⁻ ω, quenchedSpaceTimeKernel Z ω a b * quenchedBridgeSkeletonLaw Z ω a b τ A
      ∂whiteNoiseLaw) =
      heatBridgeSpaceTimeKernel a b * bridgeSkeletonLaw (p := fullChainKernel) a b τ A := by
  let F (ω : NoiseTests → ℝ) (z : Fin n → ℝ) :=
    bridgeChain (quenchedSpaceTimeKernel Z ω) n a b (fun i ↦ (z i,τ i))
  have hF : Measurable (Function.uncurry F) :=
    (measurable_bridgeChain (measurable_quenchedSpaceTimeKernel Z hZ) n).comp
      (measurable_fst.prodMk (measurable_const.prodMk (measurable_const.prodMk
        (Measurable.of_eval fun i ↦ ((measurable_pi_apply i).comp measurable_snd).prodMk measurable_const))))
  calc
    _ = ∫⁻ ω, (∫⁻ z in A, F ω z) ∂whiteNoiseLaw := by
      apply lintegral_congr_ae
      filter_upwards [ae_quenchedSpaceTimeKernel_composes Z] with ω hω
      rw [quenchedBridgeSkeletonLaw, inhomogeneousBridgeSkeletonLaw, withDensity_apply _ hA]
      have hm : Measurable (inhomogeneousBridgeDensity (quenchedSpaceTimeKernel Z ω) a b τ) :=
        (measurable_inhomogeneousBridgeDensity (measurable_quenchedSpaceTimeKernel Z hZ) a b τ).comp
          (measurable_const.prodMk measurable_id)
      rw [← lintegral_const_mul _ hm]
      refine lintegral_congr fun z ↦ ?_
      rw [inhomogeneousBridgeDensity, mul_comm,
        ENNReal.div_mul_cancel (hω.2 a b hab) (quenchedSpaceTimeKernel_ne_top Z ω a b)]
    _ = ∫⁻ z in A, bridgeChain heatBridgeSpaceTimeKernel n a b (fun i ↦ (z i,τ i)) := by
      rw [lintegral_lintegral_swap (μ := whiteNoiseLaw) (ν := volume.restrict A) hF.aemeasurable]
      exact lintegral_congr fun z ↦ lintegral_quenchedBridgeChain Z hZ a b hab _ hτ hbetween
    _ = _ := by
      rw [bridgeSkeletonLaw, withDensity_apply _ hA]
      let c := fullChainKernel (b.2-a.2) a.1 b.1
      have hc : 0 < c := heatKernel_pos (Real.toNNReal_pos.mpr (sub_pos.mpr hab)).ne' _
      have hm : Measurable (fun z : Fin n → ℝ ↦
          ENNReal.ofReal (bridgePositionDensity fullChainKernel a b τ z / c)) :=
        (((measurable_kernelChain (fullSHEKernelBound 0).measurable n).comp
          (measurable_const.prodMk (measurable_const.prodMk (Measurable.of_eval fun i ↦
            (measurable_pi_apply i).prodMk measurable_const)))).div_const c).ennreal_ofReal
      change _ = ENNReal.ofReal c * ∫⁻ z in A, ENNReal.ofReal
        (bridgePositionDensity fullChainKernel a b τ z / c)
      rw [← lintegral_const_mul _ hm]
      refine lintegral_congr fun z ↦ ?_
      rw [bridgeChain_heatBridgeSpaceTimeKernel a b (fun i ↦ (z i,τ i)) hτ hbetween,
        ENNReal.ofReal_div_of_pos hc, mul_comm,
        ENNReal.div_mul_cancel ((ENNReal.ofReal_pos.mpr hc).ne') ENNReal.ofReal_ne_top]
      rfl

end HalfSpaceKPZ
