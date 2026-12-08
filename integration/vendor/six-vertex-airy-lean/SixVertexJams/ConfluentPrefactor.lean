import SixVertexJams.Confluent
import SixVertexJams.Izergin

open Filter Set
open scoped BigOperators Topology

namespace SixVertexJams.Inhomogeneous

open Spectral Confluent

noncomputable section

/-- The two presentations of the same spectral Vandermonde. -/
theorem vandermonde_eq_sineVandermonde {N : ℕ} (r : Regime) (u : Fin N → ℝ) :
    vandermonde r u = sineVandermonde r u := by
  unfold vandermonde sineVandermonde
  apply Finset.prod_congr rfl
  intro i _
  simp only [← Finset.prod_filter]
  rw [show Finset.univ.filter (i < ·) = Finset.Ioi i by ext j; simp]

theorem vandermonde_cons_eq_framedSineVandermonde {N : ℕ} (r : Regime) (z : ℝ)
    (u : Fin N → ℝ) :
    vandermonde r (Fin.cons z u) = framedSineVandermonde r z u := by
  rw [vandermonde_first, framedSineVandermonde, vandermonde_eq_sineVandermonde]
  simp only [Fin.cons_zero, Fin.cons_succ]

@[simp] theorem cellProduct_zero (P : Parameters) : cellProduct P 0 = P.a * P.b := rfl

theorem homogeneous_interactionProduct {N : ℕ} (P : Parameters) :
    interactionProduct (cellProduct P) (fun _ : Fin N => 0) (fun _ : Fin N => 0) =
      (P.a * P.b) ^ (N * N) := by
  simp [interactionProduct, Finset.prod_const, ← pow_mul]

theorem framed_interactionProduct {n : ℕ} (P : Parameters) (xi zeta : ℝ) :
    interactionProduct (cellProduct P)
      (framedShifts (n := n) xi fun _ => 0) (framedShifts (n := n) zeta fun _ => 0) =
        cellProduct P (xi + zeta) *
          (cellProduct P xi * cellProduct P zeta) ^ (n + 1) *
          (P.a * P.b) ^ ((n + 1) * (n + 1)) := by
  simp only [interactionProduct, Fintype.prod_sum_type, framedShifts, Sum.elim_inl, Sum.elim_inr,
    zero_add, add_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
    cellProduct_zero, Finset.prod_mul_distrib, ← pow_mul, mul_pow]
  ring

theorem framed_signs_cancel (P : Parameters) (N : ℕ) (xi zeta : ℝ) :
    (-sine P.regime xi) ^ N * (-sine P.regime zeta) ^ N =
      (sine P.regime xi * sine P.regime zeta) ^ N := by
  rw [← mul_pow, neg_mul_neg]

/-- Conversion from Taylor-coefficient determinants to the homogeneous
moment normalization of the manuscript. -/
theorem homogeneous_prefactor_confluent {n : ℕ} (P : Parameters) :
    interactionProduct (cellProduct P) (fun _ : Fin (n + 1) => 0) (fun _ : Fin (n + 1) => 0) *
      (confluentKernel (n := n) P.kernel).det =
    FramedHankel.homogeneousScale P (n + 1) * (derivativeHankel (n := n) P.kernel).det := by
  rw [homogeneous_interactionProduct, det_confluentKernel, FramedHankel.homogeneousScale]
  ring

/-- Conversion from Taylor-coefficient determinants to the bordered moment
normalization, including the signs of the two fixed leading shifts. -/
theorem framed_prefactor_confluent (P : Parameters) (n : ℕ) (xi zeta : ℝ) :
    interactionProduct (cellProduct P)
      (framedShifts (n := n) xi fun _ => 0) (framedShifts (n := n) zeta fun _ => 0) *
      ((framedConfluentKernel n P.kernel xi zeta).det /
        (-sine P.regime xi) ^ (n + 1) / (-sine P.regime zeta) ^ (n + 1)) =
    FramedHankel.homogeneousScale P (n + 1) * FramedHankel.shiftScale P (n + 1) xi zeta *
      cellProduct P (xi + zeta) * (framedDerivativeHankel n P.kernel xi zeta).det := by
  rw [framed_interactionProduct, det_framedConfluentKernel, div_div,
    framed_signs_cancel, FramedHankel.homogeneousScale,
    FramedHankel.shiftScale, div_pow]
  simp only [cellProduct, mul_assoc]
  ring

private theorem contDiff_spectralSine (r : Regime) {k : WithTop ℕ∞} :
    ContDiff ℝ k (sine r) := by
  cases r
  · exact Real.contDiff_sinh
  · exact contDiff_id
  · exact Real.contDiff_sin

theorem contDiff_cellProduct (P : Parameters) {k : WithTop ℕ∞} : ContDiff ℝ k (cellProduct P) :=
  ((contDiff_spectralSine P.regime).comp (contDiff_const.sub contDiff_id)).mul
    ((contDiff_spectralSine P.regime).comp (contDiff_const.add contDiff_id))

theorem contDiffAt_kernel (P : Parameters) {z : ℝ} (h : cellProduct P z ≠ 0)
    {k : WithTop ℕ∞} : ContDiffAt ℝ k P.kernel z :=
  contDiffAt_const.div (contDiff_cellProduct P).contDiffAt h

theorem cellProduct_ne_of_mem_strip (P : Parameters) {z : ℝ}
    (h : z ∈ Ioo (-P.gammaPlus) P.gammaMinus) : cellProduct P z ≠ 0 :=
  mul_ne_zero (ne_of_gt (P.aAt_pos h)) (ne_of_gt (P.bAt_pos h))

theorem sine_positive_shift (P : Parameters) {x : ℝ} (hx : x ∈ Ioo 0 P.gammaMinus) :
    0 < sine P.regime x := by
  rcases hp : P.regime with _ | _ | _
  · rw [sine]
    exact Real.sinh_pos_iff.mpr hx.1
  · exact hx.1
  · rw [sine]
    exact Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, P.gammaSum_lt_pi hp, P.gammaPlus_pos])

theorem corner_cellProduct_ne_of_off_freeze (P : Parameters) {xi zeta : ℝ}
    (hx : xi ∈ Ioo 0 P.gammaMinus) (hy : zeta ∈ Ioo 0 P.gammaMinus)
    (h : xi + zeta ≠ P.gammaMinus) : cellProduct P (xi + zeta) ≠ 0 := by
  have ha : P.gammaMinus - (xi + zeta) ≠ 0 := sub_ne_zero.mpr h.symm
  have hb : 0 < P.gammaPlus + (xi + zeta) := by linarith [P.gammaPlus_pos, hx.1, hy.1]
  unfold cellProduct Parameters.aAt Parameters.bAt
  apply mul_ne_zero
  · cases hp : P.regime with
    | antiferroelectric => exact Real.sinh_ne_zero.mpr ha
    | critical => exact ha
    | disordered =>
      change Real.sin (P.gammaMinus - (xi + zeta)) ≠ 0
      exact (Real.sin_eq_zero_iff_of_lt_of_lt
        (by linarith [P.gammaSum_lt_pi hp, P.gammaPlus_pos, hx.2, hy.2])
        (by linarith [P.gammaSum_lt_pi hp, P.gammaPlus_pos, hx.1, hy.1])).not.mpr ha
  · cases hp : P.regime with
    | antiferroelectric => exact ne_of_gt (Real.sinh_pos_iff.mpr hb)
    | critical => exact ne_of_gt hb
    | disordered =>
      apply ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hb _)
      have hmax := le_max_left P.gammaMinus P.gammaPlus
      linarith [P.disordered_range hp, hx.2, hy.2]

private theorem contDiffAt_iteratedDeriv_kernel (P : Parameters) {z : ℝ}
    (h : cellProduct P z ≠ 0) (i : ℕ) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (iteratedDeriv i P.kernel) z := by
  rw [iteratedDeriv_eq_equiv_comp]
  let e := (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin i) ℝ).symm
  exact e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp z
    ((contDiffAt_kernel P h (k := ⊤)).iteratedFDeriv_right (le_top : k + i ≤ ⊤))

private theorem continuous_linearShifts {κ : Type*} (c : κ → ℝ) :
    Continuous (linearShifts c) :=
  continuous_pi fun _ => continuous_id.mul continuous_const

private theorem continuous_cons_linearShifts {N : ℕ} (z : ℝ) (c : Fin N → ℝ) :
    Continuous (fun t : ℝ => Fin.cons (α := fun _ => ℝ) z (linearShifts c t)) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · change Continuous (fun _ : ℝ => z)
    exact continuous_const
  · change Continuous (fun t : ℝ => t * c i)
    exact continuous_id.mul continuous_const

private theorem eventually_sineVandermonde_ne_zero {N : ℕ} (r : Regime)
    (c : Fin N → ℝ) (hc : Function.Injective c) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, sineVandermonde r (linearShifts c t) ≠ 0 := by
  filter_upwards [(tendsto_sineVandermonde_div r c hc).eventually_ne one_ne_zero] with t h
  intro hzero
  change sineVandermonde r (fun i => t * c i) = 0 at hzero
  exact h (by rw [hzero, zero_div])

private theorem eventually_framedSineVandermonde_ne_zero {N : ℕ} (r : Regime)
    (z : ℝ) (c : Fin N → ℝ) (hc : Function.Injective c) (hz : sine r z ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, framedSineVandermonde r z (linearShifts c t) ≠ 0 := by
  have hEach : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ i, sine r (linearShifts c t i - z) ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    have hCont : Continuous (fun t : ℝ => sine r (linearShifts c t i - z)) :=
      (continuous_spectralSine r).comp ((continuous_id.mul continuous_const).sub continuous_const)
    exact (hCont.continuousAt.eventually_ne
      (by simpa only [linearShifts, zero_mul, zero_sub, sine_neg] using neg_ne_zero.mpr hz)).filter_mono
        nhdsWithin_le_nhds
  filter_upwards [eventually_sineVandermonde_ne_zero r c hc, hEach] with t hV hC
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hC i) hV

private theorem eventually_eventually_cellProduct_ne_zero {N : ℕ} (P : Parameters)
    (u v : ℝ → Fin N → ℝ) (hu : Continuous u) (hv : Continuous v)
    (h : ∀ i j, cellProduct P (u 0 i + v 0 j) ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ i j, cellProduct P (u s i + v t j) ≠ 0 := by
  have hColumn : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ i j, cellProduct P (u 0 i + v t j) ≠ 0 := by
    simp only [Filter.eventually_all]
    intro i j
    have hCont : Continuous (fun t : ℝ => cellProduct P (u 0 i + v t j)) :=
      (contDiff_cellProduct P (k := 0)).continuous.comp
        (continuous_const.add ((continuous_apply j).comp hv))
    exact (hCont.continuousAt.eventually_ne (h i j)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hColumn] with t ht
  simp only [Filter.eventually_all]
  intro i j
  have hCont : Continuous (fun s : ℝ => cellProduct P (u s i + v t j)) :=
    (contDiff_cellProduct P (k := 0)).continuous.comp
      (((continuous_apply i).comp hu).add continuous_const)
  exact (hCont.continuousAt.eventually_ne (ht i j)).filter_mono nhdsWithin_le_nhds

private def frameEquiv (n : ℕ) : Fin (n + 2) ≃ FramedIndex n where
  toFun := Fin.cases (Sum.inl 0) Sum.inr
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> rfl
  right_inv := by
    rintro (i | j)
    · have : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    · rfl

private theorem framedShifts_frameEquiv {n : ℕ} (z : ℝ) (u : Fin (n + 1) → ℝ)
    (i : Fin (n + 2)) : framedShifts z u (frameEquiv n i) =
      Fin.cons (α := fun _ => ℝ) z u i := by
  cases i using Fin.cases <;> rfl

private theorem framedShifts_comp_frameEquiv {n : ℕ} (z : ℝ) (u : Fin (n + 1) → ℝ) :
    framedShifts z u ∘ frameEquiv n = Fin.cons (α := fun _ => ℝ) z u :=
  funext (framedShifts_frameEquiv z u)

theorem framed_interactionProduct_eq_cons {n : ℕ} (P : Parameters) (xi zeta : ℝ)
    (u v : Fin (n + 1) → ℝ) :
    interactionProduct (cellProduct P) (framedShifts xi u) (framedShifts zeta v) =
      interactionProduct (cellProduct P) (Fin.cons xi u) (Fin.cons zeta v) := by
  symm
  unfold interactionProduct
  apply Fintype.prod_equiv (frameEquiv n)
  intro i
  apply Fintype.prod_equiv (frameEquiv n)
  intro j
  simp only [framedShifts_frameEquiv]

theorem framed_kernel_det_eq_cons {n : ℕ} (P : Parameters) (xi zeta : ℝ)
    (u v : Fin (n + 1) → ℝ) :
    (kernelMatrix P.kernel (framedShifts xi u) (framedShifts zeta v)).det =
      (kernelMatrix P.kernel (Fin.cons xi u) (Fin.cons zeta v)).det := by
  rw [← Matrix.det_submatrix_equiv_self (frameEquiv n)
    (kernelMatrix P.kernel (framedShifts xi u) (framedShifts zeta v))]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, kernelMatrix, framedShifts_frameEquiv]

private def indexShifts (N : ℕ) (i : Fin N) : ℝ := i.val

private theorem indexShifts_injective (N : ℕ) : Function.Injective (indexShifts N) := by
  intro i j h
  apply Fin.ext
  change (i.val : ℝ) = (j.val : ℝ) at h
  exact_mod_cast h

private theorem cellProduct_zero_ne (P : Parameters) : cellProduct P 0 ≠ 0 := by
  rw [cellProduct_zero]
  exact mul_ne_zero P.a_pos.ne' P.b_pos.ne'

private theorem continuous_partition_comp {N : ℕ} (P : Parameters) {u v : ℝ → Fin N → ℝ}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun t => partition P (u t) (v t)) := by
  let f : (Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun p => partition P p.1 p.2
  have hf : Continuous f := continuous_partition P N
  let g : ℝ → (Fin N → ℝ) × (Fin N → ℝ) := fun t => (u t, v t)
  have hg : Continuous g := hu.prodMk hv
  change Continuous (f ∘ g)
  exact hf.comp hg

private theorem partition_eq_izergin_divisions {N : ℕ} (P : Parameters) (u v : Fin N → ℝ)
    (hCells : ∀ i j, cellProduct P (u i + v j) ≠ 0)
    (hu : vandermonde P.regime u ≠ 0) (hv : vandermonde P.regime v ≠ 0) :
    partition P u v = interactionProduct (cellProduct P) u v *
      ((kernelMatrix P.kernel u v).det / vandermonde P.regime u) / vandermonde P.regime v := by
  have hD : denominator P u v ≠ 0 := mul_ne_zero hu hv
  rw [partition_eq_izergin P u v hCells hD]
  change interactionProduct (cellProduct P) u v /
      (vandermonde P.regime u * vandermonde P.regime v) * (kernelMatrix P.kernel u v).det = _
  ring

/-- The homogeneous limit of the Izergin determinant for the actual domain-wall partition. -/
theorem homogeneous_partition_confluent (P : Parameters) (n : ℕ) :
    Configuration.partition (n + 1) P.weights =
      FramedHankel.homogeneousScale P (n + 1) * (derivativeHankel (n := n) P.kernel).det := by
  let c := indexShifts (n + 1)
  have hc : Function.Injective c := indexShifts_injective _
  have hShifts := continuous_linearShifts c
  have hCells := eventually_eventually_cellProduct_ne_zero P (linearShifts c) (linearShifts c)
    hShifts hShifts (by simpa using fun (_ _ : Fin (n + 1)) => cellProduct_zero_ne P)
  have hLocal := homogeneous_of_local_determinant P.regime P.kernel (cellProduct P)
    (partition P) c c hc hc (contDiff_cellProduct P (k := 0)).continuous
    (fun _ => (continuous_partition_comp P hShifts continuous_const).continuousAt)
    (continuous_partition_comp P continuous_const hShifts).continuousAt
    (fun i => contDiffAt_iteratedDeriv_kernel P (cellProduct_zero_ne P) i.val) ?_
  · rw [← partition_homogeneous P (n + 1)]
    exact hLocal.trans (homogeneous_prefactor_confluent P)
  filter_upwards [hCells, eventually_sineVandermonde_ne_zero P.regime c hc] with t ht hVt
  constructor
  · intro j
    apply contDiffAt_kernel P
    obtain ⟨s, hs⟩ := ht.exists
    have h := hs 0 j
    have hz : linearShifts c s 0 = 0 := by simp [c, linearShifts, indexShifts]
    rwa [hz, zero_add] at h
  · filter_upwards [ht, eventually_sineVandermonde_ne_zero P.regime c hc] with s hs hVs
    simpa only [vandermonde_eq_sineVandermonde] using
      partition_eq_izergin_divisions P _ _ hs
        ((vandermonde_eq_sineVandermonde _ _).symm ▸ hVs)
        ((vandermonde_eq_sineVandermonde _ _).symm ▸ hVt)

private theorem partition_twoShift_leading {N : ℕ} (P : Parameters) (xi zeta : ℝ) :
    partition P (Fin.cons xi (fun _ : Fin N => 0)) (Fin.cons zeta (fun _ => 0)) =
      Deletion.twoShiftPartition N P xi zeta := by
  have hXi : (Fin.cons xi (fun _ : Fin N => (0 : ℝ))) = (fun i => if i = 0 then xi else 0) := by
    funext i
    cases i using Fin.cases <;> simp
  have hZeta : (Fin.snoc (fun _ : Fin N => (0 : ℝ)) zeta) =
      (fun i => if i = Fin.last N then zeta else 0) := by
    funext i
    cases i using Fin.lastCases <;> simp
  rw [← partition_twoShift P N, ← hXi, ← hZeta, Fin.snoc_eq_cons_rotate]
  symm
  exact partition_column_perm P _ _ (finRotate (N + 1))

set_option maxHeartbeats 600000 in
/-- The framed limit of the Izergin determinant, with the two shifted lines on
the physical boundaries used for path deletion. -/
theorem twoShift_partition_confluent (P : Parameters) (n : ℕ) {xi zeta : ℝ}
    (hXi : xi ∈ Ioo 0 P.gammaMinus) (hZeta : zeta ∈ Ioo 0 P.gammaMinus)
    (hOff : xi + zeta ≠ P.gammaMinus) :
    Deletion.twoShiftPartition (n + 1) P xi zeta =
      FramedHankel.homogeneousScale P (n + 1) * FramedHankel.shiftScale P (n + 1) xi zeta *
      cellProduct P (xi + zeta) * (framedDerivativeHankel n P.kernel xi zeta).det := by
  let c := indexShifts (n + 1)
  let Z (u v : FramedIndex n → ℝ) := partition P (u ∘ frameEquiv n) (v ∘ frameEquiv n)
  have hc : Function.Injective c := indexShifts_injective _
  have hSCxi := (sine_positive_shift P hXi).ne'
  have hSCzeta := (sine_positive_shift P hZeta).ne'
  have hXiCell := cellProduct_ne_of_mem_strip P ⟨by linarith [P.gammaPlus_pos, hXi.1], hXi.2⟩
  have hZetaCell := cellProduct_ne_of_mem_strip P ⟨by linarith [P.gammaPlus_pos, hZeta.1], hZeta.2⟩
  have hU := continuous_cons_linearShifts xi c
  have hV := continuous_cons_linearShifts zeta c
  have hC0 : ∀ i j : Fin (n + 2),
      cellProduct P (Fin.cons (α := fun _ => ℝ) xi (linearShifts c 0) i +
        Fin.cons (α := fun _ => ℝ) zeta (linearShifts c 0) j) ≠ 0 := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact corner_cellProduct_ne_of_off_freeze P hXi hZeta hOff
    · simpa using hXiCell
    · simpa using hZetaCell
    · simpa using cellProduct_zero_ne P
  have hCells := eventually_eventually_cellProduct_ne_zero P _ _ hU hV hC0
  have hLocal := framed_of_local_determinant P.regime P.kernel (cellProduct P) Z
    xi zeta c c hc hc hSCxi hSCzeta (contDiff_cellProduct P (k := 0)).continuous
    ?_ ?_ (contDiffAt_kernel P hXiCell)
    (fun i => contDiffAt_iteratedDeriv_kernel P (cellProduct_zero_ne P) i.val) ?_
  · rw [← partition_twoShift_leading P xi zeta]
    have h : Z (framedShifts xi 0) (framedShifts zeta 0) =
        partition P (Fin.cons xi (fun _ : Fin (n + 1) => 0)) (Fin.cons zeta (fun _ => 0)) := by
      simp only [Z, framedShifts_comp_frameEquiv, Pi.zero_def]
    rw [← h, hLocal, ← framed_prefactor_confluent P n xi zeta]
    simp only [Pi.zero_def]
    ring
  · intro v
    simpa only [Z, framedShifts_comp_frameEquiv] using
      (continuous_partition_comp P hU (v := fun _ => v ∘ frameEquiv n) continuous_const).continuousAt
  · simpa only [Z, framedShifts_comp_frameEquiv] using
      (continuous_partition_comp P
        (u := fun _ => framedShifts xi 0 ∘ frameEquiv n) continuous_const hV).continuousAt
  · filter_upwards [hCells, eventually_framedSineVandermonde_ne_zero P.regime zeta c hc hSCzeta]
      with t ht hVt
    constructor
    · rintro (j | j)
      · exact contDiffAt_kernel P hZetaCell
      · apply contDiffAt_kernel P
        obtain ⟨s, hs⟩ := ht.exists
        have h := hs (Fin.succ 0) j.succ
        simp only [Fin.cons_succ] at h
        have hz : linearShifts c s 0 = 0 := by simp [c, linearShifts, indexShifts]
        rwa [hz, zero_add] at h
    · filter_upwards [ht, eventually_framedSineVandermonde_ne_zero P.regime xi c hc hSCxi]
        with s hs hVs
      simpa only [Z, framedShifts_comp_frameEquiv,
        framed_interactionProduct_eq_cons, framed_kernel_det_eq_cons,
        vandermonde_cons_eq_framedSineVandermonde] using
        partition_eq_izergin_divisions P _ _ hs
          ((vandermonde_cons_eq_framedSineVandermonde _ _ _).symm ▸ hVs)
          ((vandermonde_cons_eq_framedSineVandermonde _ _ _).symm ▸ hVt)

theorem singleShiftedRows_eq_cons {n : ℕ} (z : ℝ) (u : Fin (n + 1) → ℝ) :
    singleShiftedRows z u = Fin.cons (α := fun _ => ℝ) z u := by
  funext i
  cases i using Fin.cases <;> simp

theorem partition_cons_zero_eq_bottomShiftPartition (P : Parameters) (n : ℕ) (xi : ℝ)
    (hXi : xi ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    partition P (Fin.cons xi (0 : Fin n → ℝ)) 0 = BoundaryTransform.bottomShiftPartition P n xi hXi := by
  unfold partition BoundaryTransform.bottomShiftPartition
  apply Finset.sum_congr rfl
  intro σ _
  unfold weight BoundaryTransform.bottomShiftWeight BoundaryTransform.rowProduct
  apply Finset.prod_congr rfl
  intro r _
  apply Finset.prod_congr rfl
  intro c _
  cases r using Fin.cases <;>
    simp only [Pi.zero_apply, add_zero, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero,
      if_true, if_false, Deletion.spectralWeight_zero, Deletion.spectralWeight_eq_shiftedWeights _ _ hXi]

/-- The one-row spectral product entering the limit with `n + 2` rows. -/
theorem single_interactionProduct (P : Parameters) (n : ℕ) (xi : ℝ) :
    interactionProduct (cellProduct P) (singleShiftedRows xi (0 : Fin (n + 1) → ℝ))
      (0 : Fin (n + 2) → ℝ) =
      cellProduct P xi ^ (n + 2) * (P.a * P.b) ^ ((n + 1) * (n + 2)) := by
  unfold interactionProduct
  rw [Fin.prod_univ_succ]
  simp [Finset.prod_const, ← pow_mul, Nat.mul_comm]

/-- The one-row confluent limit of the Izergin determinant for the actual partition. -/
theorem singleShift_partition_confluent (P : Parameters) (n : ℕ) {xi : ℝ}
    (hXi : xi ∈ Ioo 0 P.gammaMinus) :
    partition P (singleShiftedRows xi (0 : Fin (n + 1) → ℝ)) 0 =
      (cellProduct P xi ^ (n + 2) * (P.a * P.b) ^ ((n + 1) * (n + 2)) /
        (-sine P.regime xi) ^ (n + 1)) * (singleConfluentKernel n P.kernel xi).det := by
  let c := indexShifts (n + 1)
  let d := indexShifts (n + 2)
  have hc : Function.Injective c := indexShifts_injective _
  have hd : Function.Injective d := indexShifts_injective _
  have hSCxi := (sine_positive_shift P hXi).ne'
  have hXiCell := cellProduct_ne_of_mem_strip P ⟨by linarith [P.gammaPlus_pos, hXi.1], hXi.2⟩
  have hU : Continuous (fun t => singleShiftedRows xi (linearShifts c t)) := by
    simpa only [singleShiftedRows_eq_cons] using continuous_cons_linearShifts xi c
  have hV := continuous_linearShifts d
  have hC0 : ∀ i j : Fin (n + 2), cellProduct P
      (singleShiftedRows xi (linearShifts c 0) i + linearShifts d 0 j) ≠ 0 := by
    intro i j
    cases i using Fin.cases
    · simpa using hXiCell
    · simpa using cellProduct_zero_ne P
  have hCells := eventually_eventually_cellProduct_ne_zero P _ _ hU hV hC0
  have hLocal := single_of_local_determinant P.regime P.kernel (cellProduct P) (partition P)
    xi c d hc hd hSCxi (contDiff_cellProduct P (k := 0)).continuous
    (fun _ => (continuous_partition_comp P hU continuous_const).continuousAt)
    (continuous_partition_comp P continuous_const hV).continuousAt
    (contDiffAt_kernel P hXiCell)
    (fun i => contDiffAt_iteratedDeriv_kernel P (cellProduct_zero_ne P) i.val) ?_
  · rwa [single_interactionProduct] at hLocal
  filter_upwards [hCells, eventually_sineVandermonde_ne_zero P.regime d hd] with t ht hVt
  constructor
  · intro j
    apply contDiffAt_kernel P
    obtain ⟨s, hs⟩ := ht.exists
    have h := hs (Fin.succ 0) j
    rw [singleShiftedRows_succ] at h
    have hz : linearShifts c s 0 = 0 := by simp [c, linearShifts, indexShifts]
    rwa [hz, zero_add] at h
  · filter_upwards [ht, eventually_framedSineVandermonde_ne_zero P.regime xi c hc hSCxi]
      with s hs hVs
    have hVsf : sineVandermonde P.regime (singleShiftedRows xi (linearShifts c s)) ≠ 0 := by
      rwa [sineVandermonde_singleShiftedRows]
    simpa only [vandermonde_eq_sineVandermonde] using
      partition_eq_izergin_divisions P _ _ hs
        ((vandermonde_eq_sineVandermonde _ _).symm ▸ hVsf)
        ((vandermonde_eq_sineVandermonde _ _).symm ▸ hVt)

end

end SixVertexJams.Inhomogeneous
