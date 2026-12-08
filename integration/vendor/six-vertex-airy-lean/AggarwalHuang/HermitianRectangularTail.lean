import AggarwalHuang.HermitianRectangularTest
import AggarwalHuang.HermitianBridgeSharpSpectrumTail
import AggarwalHuang.RectangularOperatorNet

/-!
# Size-sensitive Gaussian bounds on rectangular submatrices
-/

namespace AggarwalHuang

open Set MeasureTheory SixVertexJams.Dyson
open scoped InnerProductSpace ENNReal

noncomputable section

private theorem rectangular_net_card_weight_le {p q : ℕ} {P Q s : ℝ}
    (hQ₀ : 0 ≤ Q)
    (hP : P ≤ 11^(2*p)) (hQ : Q ≤ 11^(2*q)) (hs : 0 ≤ s) :
    P*Q*(4*Real.exp (-(12*(Real.sqrt (p:ℝ)+Real.sqrt (q:ℝ)+s))^2/8)) ≤
      4*Real.exp (-s^2) := by
  have hPower (m : ℕ) : (11:ℝ)^(2*m) ≤ Real.exp (5*(m:ℝ)) := by
    calc
      _ ≤ Real.exp (5/2:ℝ)^(2*m) := pow_le_pow_left₀ (by norm_num) eleven_le_exp_five_halves _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  let a := Real.sqrt (p:ℝ)
  let b := Real.sqrt (q:ℝ)
  let t := -(12*(a+b+s))^2/8
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha₂ : a^2 = (p:ℝ) := Real.sq_sqrt (by positivity)
  have hb₂ : b^2 = (q:ℝ) := Real.sq_sqrt (by positivity)
  have hExp : 5*(p:ℝ)+5*(q:ℝ)+t ≤ -s^2 := by
    unfold t
    nlinarith only [ha₂,hb₂,mul_nonneg ha hb,mul_nonneg ha hs,mul_nonneg hb hs,
      sq_nonneg a,sq_nonneg b,sq_nonneg s]
  change P*Q*(4*Real.exp t) ≤ _
  calc
    _ ≤ (Real.exp (5*(p:ℝ))*Real.exp (5*(q:ℝ)))*(4*Real.exp t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (hP.trans (hPower p)) (hQ.trans (hPower q))
        hQ₀ (Real.exp_nonneg _)) (by positivity)
    _ = 4*Real.exp (5*(p:ℝ)+5*(q:ℝ)+t) := by simp only [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by norm_num)

/-- For a rectangular block of a standard Hermitian Gaussian matrix,
the norm is controlled by the sum of the square roots of the two
dimensions. The operator bound also applies when the sets overlap. -/
theorem hermitianRectangularBlock_opNorm_tail {p q n : ℕ}
    (e : Fin p ↪ Fin n) (f : Fin q ↪ Fin n) {s : ℝ} (hs : 0 ≤ s) :
    standardGaussianEuclidean (HermitianCoordinate n)
      {x | 20*(Real.sqrt (p:ℝ)+Real.sqrt (q:ℝ)+s) <
        ‖euclideanMatrixOperator (hermitianRectangularBlock e f x)‖} ≤
      ENNReal.ofReal (4*Real.exp (-s^2)) := by
  let μ := standardGaussianEuclidean (HermitianCoordinate n)
  let R := 20*(Real.sqrt (p:ℝ)+Real.sqrt (q:ℝ)+s)
  let T := 12*(Real.sqrt (p:ℝ)+Real.sqrt (q:ℝ)+s)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  obtain ⟨F,hF,hFn,hFc⟩ := exists_complex_unit_net p
  obtain ⟨G,hG,hGn,hGc⟩ := exists_complex_unit_net q
  let E (u : EuclideanSpace ℂ (Fin p)) (v : EuclideanSpace ℂ (Fin q)) :
      Set (EuclideanSpace ℝ (HermitianCoordinate n)) :=
    {x | T < ‖hermitianRectangularTest e f u v x‖}
  let N (x : EuclideanSpace ℝ (HermitianCoordinate n)) :=
    euclideanMatrixOperator (hermitianRectangularBlock e f x)
  have hSub : {x | R < ‖N x‖} ⊆ ⋃ u ∈ F, ⋃ v ∈ G, E u v := by
    intro x hx
    by_contra h
    have hTest : ∀ u ∈ F, ∀ v ∈ G, ‖⟪u,N x v⟫_ℂ‖ ≤ T := by
      intro u hu v hv
      by_contra! hlarge
      apply h
      exact mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨hu,mem_iUnion.mpr ⟨v,mem_iUnion.mpr
        ⟨hv,show x ∈ E u v from hlarge⟩⟩⟩⟩
    have hN := opNorm_le_of_two_unitNets (N x) F G (d := 1/5) (by norm_num) hT hF
      (fun u hu => by obtain ⟨v,hv,hd⟩ := hFn u hu; exact ⟨v,hv,hd.le⟩)
      (fun u hu => by obtain ⟨v,hv,hd⟩ := hGn u hu; exact ⟨v,hv,hd.le⟩) hTest
    change R < ‖N x‖ at hx
    dsimp only [R,T] at hx hN
    linarith only [hx,hN]
  have hEach (u) (hu : u ∈ F) (v) (hv : v ∈ G) :
      μ (E u v) ≤ ENNReal.ofReal (4*Real.exp (-T^2/8)) :=
    hermitianRectangularTest_tail e f u v (hF u hu) (hG v hv) hT
  change μ {x | R < ‖N x‖} ≤ _
  refine (measure_mono hSub).trans ((measure_biUnion_finset_le F _).trans ?_)
  refine (Finset.sum_le_sum (fun u hu =>
    (measure_biUnion_finset_le G (E u)).trans (Finset.sum_le_sum (hEach u hu)))).trans ?_
  simp only [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (G.card:ℝ)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (F.card:ℝ))]
  rw [← mul_assoc (F.card:ℝ) (G.card:ℝ)]
  exact ENNReal.ofReal_le_ofReal (rectangular_net_card_weight_le (Nat.cast_nonneg _) hFc hGc hs)

end
end AggarwalHuang
