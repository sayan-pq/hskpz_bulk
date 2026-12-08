import AggarwalHuang.HermitianLanczos

/-!
# A lower-tail estimate for the top Gaussian Hermitian eigenvalue
-/

namespace AggarwalHuang

open Matrix MeasureTheory ProbabilityTheory Set SixVertexJams.Dyson
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

private theorem measure_prod_le_exception_add {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (α × β)} (hS : MeasurableSet S) {B : Set α} (hB : MeasurableSet B) {q : ℝ≥0∞}
    (h : ∀ x ∉ B, ν ((fun y => (x,y)) ⁻¹' S) ≤ q) :
    (μ.prod ν) S ≤ μ B + q := by
  rw [Measure.prod_apply hS]
  calc
    _ ≤ ∫⁻ x, B.indicator (fun _ => (1 : ℝ≥0∞)) x + q ∂μ := by
      apply lintegral_mono
      intro x
      change ν ((fun y => (x,y)) ⁻¹' S) ≤ B.indicator (fun _ => (1 : ℝ≥0∞)) x + q
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx]
        exact prob_le_one.trans le_self_add
      · rw [Set.indicator_of_notMem hx, zero_add]
        exact h x hx
    _ = _ := by
      rw [lintegral_add_right _ measurable_const]
      simp [lintegral_indicator_const hB]

private theorem continuous_hermitianCompressionSample {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    Continuous (fun z : HermitianCoordinate n → ℝ =>
      hermitianCompressionEntry (hermitianOfCoordinates z) v v) := by
  unfold hermitianCompressionEntry
  let L := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  have hL : Continuous L := L.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  exact Complex.continuous_re.comp (continuous_const.inner
    ((hL.comp (continuous_subtype_val.comp continuous_hermitianOfCoordinates)).clm_apply continuous_const))

private theorem gaussian_hermitianCompressionSample_lower_tail {n : ℕ}
    (v : EuclideanSpace ℂ (Fin (n + 1))) (hv : ‖v‖ = 1) {R : ℝ} (hR : 0 ≤ R) :
    standardGaussianCoordinates (HermitianCoordinate (n+1))
      {z | hermitianCompressionEntry (hermitianOfCoordinates z) v v < -R} ≤
      ENNReal.ofReal (Real.exp (-(R ^ 2) / 2)) := by
  obtain ⟨U, hU⟩ := exists_hermitianUnitaryOperator_head hv
  let μ := standardGaussianCoordinates (HermitianCoordinate (n+1))
  let C := unitaryHermitianCoordinates (star U)
  have hC : Measurable C := C.toLinearMap.continuous_of_finiteDimensional.measurable
  have hCmap : μ.map C = μ := gaussianPi_map_unitaryHermitianCoordinates (star U) 1
  let G := {z | hermitianCompressionEntry (hermitianOfCoordinates z)
    (hermitianHead n) (hermitianHead n) < -R}
  have hG : MeasurableSet G :=
    measurableSet_lt (continuous_hermitianCompressionSample _).measurable measurable_const
  have he : C ⁻¹' G = {z | hermitianCompressionEntry (hermitianOfCoordinates z) v v < -R} := by
    ext z
    simp only [Set.mem_preimage, G, Set.mem_setOf_eq]
    rw [show C z = unitaryHermitianCoordinates (star U) z from rfl,
      hermitianCompressionEntry_unitaryCoordinates, hU]
  change μ _ ≤ _
  rw [← he, ← Measure.map_apply hC hG, hCmap]
  rw [show μ = _ from map_joinHermitianCoordinates.symm,
    Measure.map_apply continuous_joinHermitianCoordinates.measurable hG]
  have hSub : joinHermitianCoordinates ⁻¹' G ⊆
      {r : HermitianFirstRowCoordinate n → ℝ | r (.inl ()) ≤ -R} ×ˢ Set.univ := by
    intro p hp
    change hermitianCompressionEntry (hermitianOfCoordinates (joinHermitianCoordinates (p.1,p.2)))
      (hermitianHead n) (hermitianHead n) < -R at hp
    rw [hermitianCompressionEntry_head_head] at hp
    exact ⟨hp.le, Set.mem_univ _⟩
  exact (measure_mono hSub).trans (by
    rw [Measure.prod_prod, measure_univ, mul_one]
    exact gaussian_firstHermitianDiagonal_lower_tail n hR)

private theorem eigenvalue_le_finiteIncreasingEigenvalues_last {n : ℕ}
    (A : HermitianMatrix (Fin (n+1))) (i : Fin (n+1)) :
    A.property.eigenvalues i ≤ finiteIncreasingEigenvalues A (Fin.last n) := by
  let b : Fin (Fintype.card (Fin (n+1))) ≃ Fin (n+1) :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let a := b.symm i
  let j := (finCongr (Fintype.card_fin (n+1))) a.rev
  have hj : finiteIncreasingEigenvalues A j = A.property.eigenvalues i := by
    simp only [finiteIncreasingEigenvalues, increasingEigenvalues, sortedEigenvalues,
      Matrix.IsHermitian.eigenvalues, j, a, b, Equiv.symm_apply_apply, Fin.rev_rev]
  rw [← hj]
  exact monotone_finiteIncreasingEigenvalues A (Fin.le_last j)

private def rowException {n : ℕ} (d e : ℝ) :
    Set (HermitianFirstRowCoordinate n → ℝ) :=
  {r | r (.inl ()) < d} ∪ {r | ‖lowerFirstHermitianColumn r‖ < e}

private theorem measurableSet_rowException (n : ℕ) (d e : ℝ) :
    MeasurableSet (rowException (n := n) d e) :=
  (measurableSet_lt (measurable_pi_apply _) measurable_const).union
    (measurableSet_lt continuous_lowerFirstHermitianColumn.norm.measurable measurable_const)

private theorem gaussian_rowException_le (n : ℕ) {R e : ℝ}
    (hR : 0 ≤ R) (heSq : e^2 ≤ (23/25 : ℝ)*n) :
    standardGaussianCoordinates (HermitianFirstRowCoordinate n) (rowException (-R) e)
      ≤ ENNReal.ofReal (Real.exp (-(R^2) / 2)) + ENNReal.ofReal (Real.exp (-(2*n : ℝ)/1000)) := by
  apply (measure_union_le _ _).trans
  refine add_le_add ((measure_mono fun r hr => (show r (.inl ()) < -R from hr).le).trans
    (gaussian_firstHermitianDiagonal_lower_tail n hR)) ?_
  refine (measure_mono (t := {r | ‖lowerFirstHermitianColumn r‖ ^ 2 ≤ (23 / 25 : ℝ) * n})
    fun r hr => ?_).trans (lowerFirstHermitianColumn_sq_lower_tail n)
  have h := (show ‖lowerFirstHermitianColumn r‖ < e from hr).le
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans heSq

/-- The lower tail follows by applying the two row estimates in independent
minor coordinates, then applying the one-dimensional Gaussian tail to the last
Rayleigh value. -/
theorem hermitianTopEigenvalue_lower_tail_of_rowThresholds (n : ℕ) {R e : ℝ}
    (hR : 0 ≤ R) (he : 0 < e) (heSq : e^2 ≤ (23/25 : ℝ)*(n+1)) :
    standardGaussianCoordinates (HermitianCoordinate (n+3))
      {z | finiteIncreasingEigenvalues (hermitianOfCoordinates z) (Fin.last (n+2)) <
        -R + Real.sqrt 2 * e} ≤
      ENNReal.ofReal (Real.exp (-(R^2) / 2)) +
        ENNReal.ofReal (Real.exp (-(2*(n+2) : ℝ)/1000)) +
        (ENNReal.ofReal (Real.exp (-(R^2) / 2)) +
          ENNReal.ofReal (Real.exp (-(2*(n+1) : ℝ)/1000)) +
          ENNReal.ofReal (Real.exp (-(R^2) / 2))) := by
  let d := -R
  let T := d + Real.sqrt 2 * e
  let S : Set (HermitianCoordinate (n+3) → ℝ) :=
    {z | finiteIncreasingEigenvalues (hermitianOfCoordinates z) (Fin.last (n+2)) < T}
  let μr := standardGaussianCoordinates (HermitianFirstRowCoordinate (n+2))
  let μz := standardGaussianCoordinates (HermitianCoordinate (n+2))
  let μs := standardGaussianCoordinates (HermitianFirstRowCoordinate (n+1))
  let μw := standardGaussianCoordinates (HermitianCoordinate (n+1))
  let qr := ENNReal.ofReal (Real.exp (-(2*(n+2) : ℝ)/1000))
  let qs := ENNReal.ofReal (Real.exp (-(2*(n+1) : ℝ)/1000))
  let qd := ENNReal.ofReal (Real.exp (-(R^2) / 2))
  have hS : MeasurableSet S := measurableSet_lt
    ((continuous_apply _).comp
      (continuous_finiteIncreasingEigenvalues.comp continuous_hermitianOfCoordinates)).measurable
    measurable_const
  change standardGaussianCoordinates _ S ≤ qd + qr + (qd + qs + qd)
  rw [← map_joinHermitianCoordinates, Measure.map_apply continuous_joinHermitianCoordinates.measurable hS]
  apply (measure_prod_le_exception_add μr μz
    (hS.preimage continuous_joinHermitianCoordinates.measurable)
    (measurableSet_rowException (n+2) d e) (q := qd+qs+qd) ?_).trans
  · apply add_le_add_left
    have hsq' : e^2 ≤ (23/25 : ℝ)*((n+2 : ℕ) : ℝ) := by
      simp only [Nat.cast_add, Nat.cast_ofNat]
      linarith
    simpa only [d, qr, qd, Nat.cast_add, Nat.cast_ofNat] using
      gaussian_rowException_le (n+2) hR hsq'
  intro r hr
  have hrd : d ≤ r (.inl ()) := le_of_not_gt fun h => hr (Or.inl h)
  have hre : e ≤ ‖lowerFirstHermitianColumn r‖ := le_of_not_gt fun h => hr (Or.inr h)
  obtain ⟨U, hU⟩ := exists_hermitianUnitaryOperator_head
    (hermitianUnitDirection_norm (he.trans_le hre))
  let C := unitaryHermitianCoordinates (star U)
  have hC : Measurable C := C.toLinearMap.continuous_of_finiteDimensional.measurable
  have hInv : Measurable C.symm := C.symm.toLinearMap.continuous_of_finiteDimensional.measurable
  have hCmap : μz.map C = μz := gaussianPi_map_unitaryHermitianCoordinates (star U) 1
  have hImap : μz.map C.symm = μz := by
    calc
      _ = (μz.map C).map C.symm := by rw [hCmap]
      _ = _ := by
        rw [Measure.map_map hInv hC,
          show (⇑C.symm ∘ ⇑C) = id from funext C.symm_apply_apply, Measure.map_id]
  let S₁ := (fun z => (r,z)) ⁻¹' (joinHermitianCoordinates ⁻¹' S)
  have hS₁ : MeasurableSet S₁ :=
    (hS.preimage continuous_joinHermitianCoordinates.measurable).preimage
      (measurable_const.prodMk measurable_id)
  change μz S₁ ≤ _
  rw [← hImap, Measure.map_apply hInv hS₁]
  nth_rw 1 [show μz = _ from map_joinHermitianCoordinates.symm]
  rw [Measure.map_apply continuous_joinHermitianCoordinates.measurable (hS₁.preimage hInv)]
  let S₂ := joinHermitianCoordinates ⁻¹' (C.symm ⁻¹' S₁)
  change (μs.prod μw) S₂ ≤ _
  have hS₂ : MeasurableSet S₂ :=
    (hS₁.preimage hInv).preimage continuous_joinHermitianCoordinates.measurable
  apply (measure_prod_le_exception_add μs μw hS₂
    (measurableSet_rowException (n+1) d e) (q := qd) ?_).trans
  · apply add_le_add_left
    simpa only [d, qs, qd, Nat.cast_add, Nat.cast_one] using
      gaussian_rowException_le (n+1) hR (by simpa only [Nat.cast_add, Nat.cast_one] using heSq)
  intro s hs
  have hsd : d ≤ s (.inl ()) := le_of_not_gt fun h => hs (Or.inl h)
  have hse : e ≤ ‖lowerFirstHermitianColumn s‖ := le_of_not_gt fun h => hs (Or.inr h)
  let v := hermitianUnitDirection (lowerFirstHermitianColumn s)
  have hv : ‖v‖ = 1 := hermitianUnitDirection_norm (he.trans_le hse)
  apply (measure_mono (t := {w | hermitianCompressionEntry (hermitianOfCoordinates w) v v < d}) ?_).trans
    (gaussian_hermitianCompressionSample_lower_tail v hv hR)
  intro w hw
  change hermitianCompressionEntry (hermitianOfCoordinates w) v v < d
  apply lt_of_not_ge
  intro hwd
  let z := C.symm (joinHermitianCoordinates (s,w))
  have hW : C z = joinHermitianCoordinates (s,w) := C.apply_symm_apply _
  obtain ⟨i, hi⟩ :=
    exists_eigenvalue_ge_of_lanczos_rows r z s w U hU hW he hrd hsd hre hse hwd
  change finiteIncreasingEigenvalues (hermitianOfCoordinates (joinHermitianCoordinates (r,z)))
    (Fin.last (n+2)) < T at hw
  exact (not_lt_of_ge (hi.trans (eigenvalue_le_finiteIncreasingEigenvalues_last _ i))) hw

/-- An explicit exponential lower-tail bound at any threshold up to
`(4/3) * √n` for the unit-variance Gaussian Hermitian matrix. -/
theorem hermitianTopEigenvalue_standard_lower_tail_explicit (n : ℕ) {a : ℝ}
    (ha : a ≤ 4/3) :
    standardGaussianCoordinates (HermitianCoordinate (n+1))
      {z | finiteIncreasingEigenvalues (hermitianOfCoordinates z) (Fin.last n) <
        a * Real.sqrt (n+1)} ≤
      ENNReal.ofReal (5 * Real.exp 1 * Real.exp (-(n+1 : ℝ)/20000)) := by
  by_cases hn : 120 ≤ n+1
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k+2 := ⟨n-2, by omega⟩
    let L := Real.sqrt ((k : ℝ)+3)
    let R : ℝ := L / 100
    let e : ℝ := (19/20) * L
    let q := Real.exp (-((k : ℝ)+3)/20000)
    have hN : (120 : ℝ) ≤ (k : ℝ)+3 := by
      exact_mod_cast hn
    have hL : 0 < L := Real.sqrt_pos.2 (by positivity)
    have hLsq : L^2 = (k : ℝ)+3 := Real.sq_sqrt (by positivity)
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have he : 0 < e := by dsimp [e]; positivity
    have heSq : e^2 ≤ (23/25 : ℝ)*(k+1) := by
      dsimp only [e]
      rw [mul_pow, hLsq]
      nlinarith only [hN]
    have h2 : (14142/10000 : ℝ) ≤ Real.sqrt 2 := by
      rw [← sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hthreshold : a * L ≤ -R + Real.sqrt 2 * e := calc
      _ ≤ (4/3 : ℝ) * L := mul_le_mul_of_nonneg_right ha hL.le
      _ ≤ -R + (14142/10000 : ℝ) * e := by dsimp [R,e]; linarith only [hL]
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right h2 he.le) _
    have hRq : Real.exp (-(R^2)/2) = q := by
      dsimp only [R, q]
      rw [div_pow, hLsq]
      congr 1
      ring
    have hqr : Real.exp (-(2*(k+2) : ℝ)/1000) ≤ q := by
      dsimp only [q]
      rw [Real.exp_le_exp]
      linarith only [hN]
    have hqs : Real.exp (-(2*(k+1) : ℝ)/1000) ≤ q := by
      dsimp only [q]
      rw [Real.exp_le_exp]
      linarith only [hN]
    have hbd := hermitianTopEigenvalue_lower_tail_of_rowThresholds k hR he heSq
    rw [hRq] at hbd
    simp only [Nat.cast_add, Nat.cast_ofNat]
    change standardGaussianCoordinates (HermitianCoordinate (k+3))
      {z | finiteIncreasingEigenvalues (hermitianOfCoordinates z) (Fin.last (k+2)) <
        a * Real.sqrt (((k : ℝ)+2)+1)} ≤
      ENNReal.ofReal (5 * Real.exp 1 * Real.exp (-(((k : ℝ)+2)+1)/20000))
    rw [show (((k : ℝ)+2)+1) = (k : ℝ)+3 by ring]
    apply (measure_mono (fun z hz => lt_of_lt_of_le hz hthreshold)).trans (hbd.trans ?_)
    calc
      _ ≤ ENNReal.ofReal q + ENNReal.ofReal q +
          (ENNReal.ofReal q + ENNReal.ofReal q + ENNReal.ofReal q) := by
        gcongr
      _ = ENNReal.ofReal (5*q) := by
        have hq : 0 ≤ q := Real.exp_nonneg _
        rw [show 5*q = q+q+(q+q+q) by ring]
        repeat rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (5 * Real.exp 1 * q) := by
        apply ENNReal.ofReal_le_ofReal
        have hExp : 1 ≤ Real.exp 1 := by
          simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (by norm_num : (0 : ℝ) ≤ 1)
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
  · have hN : (n : ℝ)+1 < 120 := by exact_mod_cast (show n+1 < 120 by omega)
    have h : 1 ≤ Real.exp (1 + -((n : ℝ)+1)/20000) := by
      have hh : (0 : ℝ) ≤ 1 + -((n : ℝ)+1)/20000 := by linarith only [hN]
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hh
    rw [mul_assoc, ← Real.exp_add]
    exact prob_le_one.trans (by
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      linarith only [h])

/-- The unit-variance top Hermitian eigenvalue is at least `(5/4) * √n`
outside an event of exponentially small probability. -/
theorem hermitianTopEigenvalue_standard_lower_tail :
    ∃ C > 0, ∃ c > 0, ∀ n : ℕ,
      standardGaussianCoordinates (HermitianCoordinate (n+1))
        {z | finiteIncreasingEigenvalues (hermitianOfCoordinates z) (Fin.last n) <
          (5/4 : ℝ) * Real.sqrt (n+1)} ≤
        ENNReal.ofReal (C * Real.exp (-c*(n+1))) := by
  refine ⟨5 * Real.exp 1, by positivity, 1/20000, by norm_num, fun n => ?_⟩
  rw [show -(1/20000 : ℝ)*((n : ℝ)+1) = -(n+1)/20000 by ring]
  exact hermitianTopEigenvalue_standard_lower_tail_explicit n (by norm_num)

end
end AggarwalHuang
