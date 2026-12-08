import AggarwalHuang.GUERankRigidity
import AggarwalHuang.GUECountKernelIntegrals

/-!
# Variance-sensitive Bernstein tails for the finite GUE counts
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

theorem gueCountVarianceProxy_nonneg (n : ℕ) (s : ℝ) : 0 ≤ gueCountVarianceProxy n s := by
  rw [gueCountVarianceProxy_eq_crossKernel]
  exact integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

theorem standardGUE_countAbove_preimage (n : ℕ) (s : ℝ) (S : Set ℕ) :
    standardGaussianCoordinates (HermitianCoordinate n)
      {z | gueCountAbove s (sortedEigenvalues (hermitianOfCoordinates z)) ∈ S} =
      dysonMotionMeasure 1 (zeroChamberPoint n) (gueCountAbove s ⁻¹' S) := by
  let G (z : HermitianCoordinate n → ℝ) := finiteIncreasingEigenvalues (hermitianOfCoordinates z)
  have hG : Measurable G := (continuous_finiteIncreasingEigenvalues.comp continuous_hermitianOfCoordinates).measurable
  have hPre : {z : HermitianCoordinate n → ℝ |
      gueCountAbove s (sortedEigenvalues (hermitianOfCoordinates z)) ∈ S} =
      G ⁻¹' (gueCountAbove s ⁻¹' S) := by
    ext z
    let e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
      (finCongr (Fintype.card_fin n)).symm.trans Fin.revPerm
    have hEq : gueCountAbove s (G z) = gueCountAbove s (sortedEigenvalues (hermitianOfCoordinates z)) :=
      gueCountAbove_reindex e s (sortedEigenvalues (hermitianOfCoordinates z))
    simp only [mem_preimage,mem_setOf_eq,hEq]
  rw [hPre,← Measure.map_apply hG ((measurable_gueCountAbove s) (MeasurableSet.of_discrete)),
    standardGUE_map_increasing]

private theorem count_chernoff_parameter {V r : ℝ} (hV : 0 ≤ V) (hr : 0 < r) :
    let θ := r/(2*(V+r))
    0 < θ ∧ θ ≤ 1 ∧ θ^2*V-θ*r ≤ -r^2/(4*(V+r)) := by
  intro θ
  have hP : 0 < V+r := by positivity
  have hD : 0 < 2*(V+r) := by positivity
  have hθ : 0 < θ := div_pos hr hD
  have hHalf : θ*V ≤ r/2 := by
    dsimp only [θ]
    rw [div_mul_eq_mul_div,div_le_iff₀ hD]
    nlinarith only [sq_nonneg r]
  refine ⟨hθ,(div_le_one hD).mpr (by linarith only [hV,hr]),?_⟩
  have h := mul_le_mul_of_nonneg_left hHalf hθ.le
  calc
    _ ≤ -(θ*r)/2 := by nlinarith only [h]
    _ = _ := by dsimp only [θ]; field_simp; ring

/-- A tunable count tail, valid for either sign of the centered count. -/
theorem dysonCountAbove_signed_deviation_bernstein (n : ℕ) (s r σ : ℝ) (hr : 0 < r)
    (hσ : σ = 1 ∨ σ = -1) :
    dysonMotionMeasure 1 (zeroChamberPoint n)
      {x | r ≤ σ*((gueCountAbove s x : ℝ)-(gueCountGram n s).trace)} ≤
      ENNReal.ofReal (Real.exp (-r^2/(4*(gueCountVarianceProxy n s+r)))) := by
  let μ := dysonMotionMeasure 1 (zeroChamberPoint n)
  let N (x : Fin n → ℝ) := (gueCountAbove s x : ℝ)-(gueCountGram n s).trace
  let V := gueCountVarianceProxy n s
  let θ := r/(2*(V+r))
  letI : IsProbabilityMeasure μ := dysonMotionMeasure_isProbability zero_lt_one _
  obtain ⟨hθ,hθ₁,hθV⟩ := count_chernoff_parameter (gueCountVarianceProxy_nonneg n s) hr
  change 0 < θ at hθ
  change θ ≤ 1 at hθ₁
  have hθσ : |θ*σ| ≤ 1 := by
    rcases hσ with rfl | rfl
    · simpa only [mul_one,abs_of_nonneg hθ.le] using hθ₁
    · simpa only [mul_neg,mul_one,abs_neg,abs_of_nonneg hθ.le] using hθ₁
  have hMoment := centered_exp_gueCountAbove_bound n s (θ*σ) hθσ
  have hMg : Integrable (fun x => Real.exp (θ*(σ*N x))) μ := by
    simpa only [mul_assoc,N,μ] using hMoment.1
  have hPow : (θ*σ)^2 = θ^2 := by rcases hσ with rfl | rfl <;> simp
  have hMgf : mgf (fun x => σ*N x) μ θ ≤ Real.exp (θ^2*V) := by
    unfold mgf
    simp only [mul_assoc] at hMoment
    rw [← hPow]
    exact hMoment.2
  have hm := measure_ge_le_exp_mul_mgf (X := fun x => σ*N x) (μ := μ) (t := θ) r hθ.le hMg
  change μ {x | r ≤ σ*N x} ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Real.exp (-θ*r)*Real.exp (θ^2*V) := hm.trans (mul_le_mul_of_nonneg_left hMgf (by positivity))
    _ = Real.exp (θ^2*V-θ*r) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr hθV

/-- The signed Bernstein bound for the standard matrix model. -/
theorem standardGUE_countAbove_signed_deviation_bernstein (n : ℕ) (s r σ : ℝ) (hr : 0 < r)
    (hσ : σ = 1 ∨ σ = -1) :
    standardGaussianCoordinates (HermitianCoordinate n)
      {z | r ≤ σ*((gueCountAbove s (sortedEigenvalues (hermitianOfCoordinates z)) : ℝ)-
        (gueCountGram n s).trace)} ≤
      ENNReal.ofReal (Real.exp (-r^2/(4*(gueCountVarianceProxy n s+r)))) := by
  let S : Set ℕ := {j | r ≤ σ*((j:ℝ)-(gueCountGram n s).trace)}
  exact (standardGUE_countAbove_preimage n s S).trans_le
    (dysonCountAbove_signed_deviation_bernstein n s r σ hr hσ)

/-- The rank tail with a separate variance-sensitive bound on each side. -/
theorem standardGUE_rank_tail_bernstein {n : ℕ} (i : Fin (Fintype.card (Fin n)))
    (γ ε rPlus rMinus : ℝ) (hrPlus : 0 < rPlus) (hrMinus : 0 < rMinus)
    (hPlus : (gueCountGram n (γ+ε)).trace+rPlus ≤ (i.val:ℝ)+1)
    (hMinus : (i.val:ℝ)+rMinus ≤ (gueCountGram n (γ-ε)).trace) :
    standardGaussianCoordinates (HermitianCoordinate n)
      {z | ε < |sortedEigenvalues (hermitianOfCoordinates z) i-γ|} ≤
      ENNReal.ofReal (Real.exp (-rPlus^2/(4*(gueCountVarianceProxy n (γ+ε)+rPlus)))) +
        ENNReal.ofReal (Real.exp (-rMinus^2/(4*(gueCountVarianceProxy n (γ-ε)+rMinus)))) := by
  let X (z : HermitianCoordinate n → ℝ) := sortedEigenvalues (hermitianOfCoordinates z)
  let E (s r σ : ℝ) : Set (HermitianCoordinate n → ℝ) :=
    {z | r ≤ σ*((gueCountAbove s (X z) : ℝ)-(gueCountGram n s).trace)}
  have hSub : {z | ε < |X z i-γ|} ⊆ E (γ+ε) rPlus 1 ∪ E (γ-ε) rMinus (-1) := by
    intro z hz
    change ε < |X z i-γ| at hz
    rw [lt_abs] at hz
    rcases hz with hz | hz
    · left
      change rPlus ≤ 1*((gueCountAbove (γ+ε) (X z) : ℝ)-(gueCountGram n (γ+ε)).trace)
      have hC := rank_succ_le_gueCountAbove (sortedEigenvalues_antitone (hermitianOfCoordinates z))
        (show γ+ε < X z i by linarith only [hz])
      have hR : (i.val:ℝ)+1 ≤ (gueCountAbove (γ+ε) (X z) : ℝ) := by exact_mod_cast hC
      linarith only [hR,hPlus]
    · right
      change rMinus ≤ -1*((gueCountAbove (γ-ε) (X z) : ℝ)-(gueCountGram n (γ-ε)).trace)
      have hC := gueCountAbove_le_rank (sortedEigenvalues_antitone (hermitianOfCoordinates z))
        (show X z i ≤ γ-ε by linarith only [hz])
      have hR : (gueCountAbove (γ-ε) (X z) : ℝ) ≤ (i.val:ℝ) := by exact_mod_cast hC
      linarith only [hR,hMinus]
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans (add_le_add
    (standardGUE_countAbove_signed_deviation_bernstein n (γ+ε) rPlus 1 hrPlus (Or.inl rfl))
    (standardGUE_countAbove_signed_deviation_bernstein n (γ-ε) rMinus (-1) hrMinus (Or.inr rfl))))

end
end AggarwalHuang
