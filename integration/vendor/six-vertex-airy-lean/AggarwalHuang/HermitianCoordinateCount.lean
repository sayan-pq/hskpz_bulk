import AggarwalHuang.HermitianDyadicModulus

/-!
# The coordinate count in spectral modulus bounds
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

private def hermitianCoordinateEquivPairs (n : ℕ) : HermitianCoordinate n ≃ Fin n × Fin n where
  toFun x := match x with
    | .inl i => (i,i)
    | .inr (ij,b) => if b then (ij.val.2,ij.val.1) else ij.val
  invFun x := if h : x.1 < x.2 then .inr (⟨x,h⟩,false)
    else if h' : x.2 < x.1 then .inr (⟨(x.2,x.1),h'⟩,true)
    else .inl x.1
  left_inv x := by
    rcases x with i | ⟨⟨⟨i,j⟩,h⟩,b⟩
    · simp
    · cases b <;> simp [h,not_lt.mpr h.le]
  right_inv x := by
    obtain ⟨i,j⟩ := x
    rcases lt_trichotomy i j with h | h | h
    · simp [h]
    · subst j
      simp
    · simp [h,not_lt.mpr h.le]

theorem card_hermitianCoordinate_eq_sq (n : ℕ) : Fintype.card (HermitianCoordinate n) = n^2 := by
  rw [Fintype.card_congr (hermitianCoordinateEquivPairs n),Fintype.card_prod,Fintype.card_fin,pow_two]

theorem hermitianBridgeEigenMeasure_modulus_bound_dimension {n : ℕ} (i : Fin (Fintype.card (Fin n)))
    {Q : ℝ} (hQ : 5 ≤ Q) :
    hermitianBridgeEigenMeasure n (hermitianEigenModulusFailure i (18*Q*(n:ℝ))) ≤
      ENNReal.ofReal ((n:ℝ)^2*8*Real.exp (-Q^2/2)) := by
  have h := hermitianBridgeEigenMeasure_modulus_bound i hQ
  dsimp only at h
  rw [card_hermitianCoordinate_eq_sq,Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg n)] at h
  exact h

end
end AggarwalHuang
