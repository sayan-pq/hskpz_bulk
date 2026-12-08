import SixVertexJams.FiniteFredholmTuples
import SixVertexJams.FredholmConvergence

/-!
# The Fredholm series of a finite step kernel
-/

namespace SixVertexJams.Airy

open Set MeasureTheory
open scoped ENNReal

noncomputable section

/-- The matrix kernel embedded in pairwise disjoint cells of mass d. -/
def stepKernel {E ι : Type*} [Fintype ι] (K : Matrix ι ι ℝ) (cell : ι → Set E) (d : ℝ)
    (p : E × E) : ℝ := by
  classical
  exact ∑ i, ∑ j, (cell i ×ˢ cell j).indicator (fun _ => K i j / d) p

theorem measurable_stepKernel {E ι : Type*} [MeasurableSpace E] [Fintype ι]
    (K : Matrix ι ι ℝ) (cell : ι → Set E) (d : ℝ) (hcell : ∀ i, MeasurableSet (cell i)) :
    Measurable (stepKernel K cell d) := by
  unfold stepKernel
  exact Finset.measurable_fun_sum _ (fun i _ => Finset.measurable_fun_sum _
    (fun j _ => measurable_const.indicator ((hcell i).prod (hcell j))))

theorem stepKernel_eq_on_cells {E ι : Type*} [Fintype ι] (K : Matrix ι ι ℝ)
    {cell : ι → Set E} (hdis : Pairwise fun i j => Disjoint (cell i) (cell j)) (d : ℝ)
    {x y : E} {i j : ι} (hx : x ∈ cell i) (hy : y ∈ cell j) :
    stepKernel K cell d (x, y) = K i j / d := by
  classical
  unfold stepKernel
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · exact indicator_of_mem (show (x, y) ∈ cell i ×ˢ cell j from ⟨hx, hy⟩) _
  · intro j' _ hj'
    apply indicator_of_notMem
    intro hm
    exact Set.disjoint_left.mp (hdis hj') hm.2 hy
  · simp
  · intro i' _ hi'
    apply Finset.sum_eq_zero
    intro j' _
    apply indicator_of_notMem
    intro hm
    exact Set.disjoint_left.mp (hdis hi') hm.1 hx
  · simp

theorem stepKernel_eq_zero_of_outside_left {E ι : Type*} [Fintype ι] (K : Matrix ι ι ℝ)
    (cell : ι → Set E) (d : ℝ) {x y : E} (hx : ∀ i, x ∉ cell i) :
    stepKernel K cell d (x, y) = 0 := by
  classical
  unfold stepKernel
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  exact indicator_of_notMem (fun hm => hx i hm.1) _

theorem stepKernel_eq_zero_of_outside_right {E ι : Type*} [Fintype ι] (K : Matrix ι ι ℝ)
    (cell : ι → Set E) (d : ℝ) {x y : E} (hy : ∀ j, y ∉ cell j) :
    stepKernel K cell d (x,y) = 0 := by
  classical
  unfold stepKernel
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  exact indicator_of_notMem (fun hm => hy j hm.2) _

private def tupleCell {E ι : Type*} {n : ℕ} (cell : ι → Set E) (x : Fin n → ι) :
    Set (Fin n → E) :=
  Set.univ.pi (fun k => cell (x k))

theorem kernelDeterminant_stepKernel_eq_sum {E ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) {cell : ι → Set E}
    (hdis : Pairwise fun i j => Disjoint (cell i) (cell j)) (d : ℝ)
    (n : ℕ) (z : Fin n → E) :
    kernelDeterminant (stepKernel K cell d) n z =
      ∑ x : Fin n → ι, (tupleCell cell x).indicator (fun _ => d⁻¹ ^ n * (K.submatrix x x).det) z := by
  classical
  by_cases h : ∀ k, ∃ i, z k ∈ cell i
  · choose x hx using h
    rw [Finset.sum_eq_single x]
    · have hz : z ∈ tupleCell cell x := fun i _ => hx i
      rw [indicator_of_mem hz, kernelDeterminant]
      have hmat : Matrix.of (fun i j : Fin n => stepKernel K cell d (z i, z j)) =
          d⁻¹ • K.submatrix x x := by
        ext i j
        rw [Matrix.of_apply, stepKernel_eq_on_cells K hdis d (hx i) (hx j), div_eq_mul_inv,
          Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply, mul_comm]
      rw [hmat, Matrix.det_smul, Fintype.card_fin]
    · intro y _ hy
      apply indicator_of_notMem
      intro hz
      apply hy
      funext k
      by_contra hne
      exact Set.disjoint_left.mp (hdis hne) (hz k (Set.mem_univ _)) (hx k)
    · simp
  · push_neg at h
    obtain ⟨k, hk⟩ := h
    rw [show kernelDeterminant (stepKernel K cell d) n z = 0 by
      apply Matrix.det_eq_zero_of_row_eq_zero k
      intro j
      exact stepKernel_eq_zero_of_outside_left K cell d (y := z j) hk]
    symm
    apply Finset.sum_eq_zero
    intro x _
    exact indicator_of_notMem (s := tupleCell cell x)
      (fun hm => hk (x k) (hm k (Set.mem_univ _))) _

/-- Integration of each Fredholm coefficient through the step embedding
cancels the cell mesh factor exactly. -/
theorem integral_kernelDeterminant_stepKernel {E ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ] (K : Matrix ι ι ℝ)
    {cell : ι → Set E} (hcell : ∀ i, MeasurableSet (cell i))
    (hdis : Pairwise fun i j => Disjoint (cell i) (cell j))
    {d : ℝ} (hd : 0 < d) (hMass : ∀ i, μ (cell i) = ENNReal.ofReal d) (n : ℕ) :
    (∫ z, kernelDeterminant (stepKernel K cell d) n z ∂Measure.pi (fun _ : Fin n => μ)) =
      ∑ x : Fin n → ι, (K.submatrix x x).det := by
  classical
  let μn := Measure.pi (fun _ : Fin n => μ)
  have hm (x : Fin n → ι) : MeasurableSet (tupleCell cell x) :=
    MeasurableSet.univ_pi fun k => hcell (x k)
  have hProd (x : Fin n → ι) : μn (tupleCell cell x) = ENNReal.ofReal (d^n) := by
    unfold μn tupleCell
    rw [Measure.pi_pi]
    simp_rw [hMass]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hd.le]
  let c (x : Fin n → ι) := d⁻¹ ^ n * (K.submatrix x x).det
  simp_rw [kernelDeterminant_stepKernel_eq_sum K hdis]
  rw [integral_finset_sum _]
  · apply Finset.sum_congr rfl
    intro x _
    change (∫ z, (tupleCell cell x).indicator (fun _ => c x) z ∂μn) = _
    rw [integral_indicator (hm x), setIntegral_const, measureReal_def, hProd,
      ENNReal.toReal_ofReal (pow_nonneg hd.le _), smul_eq_mul]
    dsimp only [c]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hd.ne', one_pow, one_mul]
  · intro x _
    change Integrable ((tupleCell cell x).indicator (fun _ => c x)) μn
    rw [integrable_indicator_iff (hm x)]
    exact integrableOn_const (by rw [hProd]; exact ENNReal.ofReal_ne_top)

/-- The finite matrix determinant agrees with the full Fredholm series
of its equal-mass step embedding. -/
theorem fredholmSeries_stepKernel {E ι : Type*} [Fintype ι] [LinearOrder ι]
    [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ] (K : Matrix ι ι ℝ)
    {cell : ι → Set E} (hcell : ∀ i, MeasurableSet (cell i))
    (hdis : Pairwise fun i j => Disjoint (cell i) (cell j))
    {d : ℝ} (hd : 0 < d) (hMass : ∀ i, μ (cell i) = ENNReal.ofReal d) :
    fredholmSeries μ (stepKernel K cell d) = (1 - K).det := by
  classical
  unfold fredholmSeries
  simp_rw [integral_kernelDeterminant_stepKernel μ K hcell hdis hd hMass]
  rw [det_one_sub_eq_tupleFredholm]
  apply tsum_eq_sum
  intro n hn
  rw [sum_tupleDet_eq_factorial_mul_principalMinors,
    Finset.powersetCard_eq_empty.mpr (by simpa using hn)]
  simp

end

end SixVertexJams.Airy
