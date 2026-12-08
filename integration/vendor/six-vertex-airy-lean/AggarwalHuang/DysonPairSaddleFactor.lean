import AggarwalHuang.DysonCircularPhaseResidue

/-!
# Factoring the phase derivative at conjugate Dyson saddles
-/

namespace AggarwalHuang

open Complex Set

noncomputable section

/-- The two conjugate stationary points factor the logarithmic phase
derivative. The remaining denominator involves the strictly positive
squared distance to the upper saddle. -/
theorem dysonPhaseDeriv_eq_conj_pair {n : ℕ} (x : Fin n → ℝ)
    {t u v : ℝ} (ht : 0<t) (hv : 0<v)
    (hM : dysonHeightMass x u v=t⁻¹) (w : ℂ) (hn : ∀ i, w ≠ (x i:ℂ)) :
    let zPlus := (u:ℂ)+(v:ℂ)*I
    let zMinus := (u:ℂ)-(v:ℂ)*I
    let y := dysonGraphEdge t x u v
    (w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹ =
      (w-zPlus)*(w-zMinus)*∑ i, (((dysonDistanceSq (u-x i) v:ℝ):ℂ)*(w-(x i:ℂ)))⁻¹ := by
  intro zPlus zMinus y
  let D (i : Fin n) := dysonDistanceSq (u-x i) v
  have hD (i : Fin n) : 0<D i := by
    unfold D dysonDistanceSq
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv)
  have hProd (i : Fin n) : (zPlus-(x i:ℂ))*(zMinus-(x i:ℂ))=(D i:ℂ) := by
    unfold zPlus zMinus D dysonDistanceSq
    push_cast
    have hI : I^2+1=0 := by simp [Complex.I_sq]
    linear_combination (-(v:ℂ)^2)*hI
  have hP (i : Fin n) : zPlus-(x i:ℂ) ≠ 0 := by
    intro h
    have hN := hProd i
    rw [h,zero_mul] at hN
    exact (Complex.ofReal_ne_zero.mpr (hD i).ne') hN.symm
  have hC (i : Fin n) : zMinus-(x i:ℂ) ≠ 0 := by
    intro h
    have hN := hProd i
    rw [h,mul_zero] at hN
    exact (Complex.ofReal_ne_zero.mpr (hD i).ne') hN.symm
  have ht' : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hMt : ∑ i, ((D i:ℝ):ℂ)⁻¹ = (t:ℂ)⁻¹ := by
    exact_mod_cast hM
  have hStat : (zPlus-(y:ℂ))/(t:ℂ)+∑ i, (zPlus-(x i:ℂ))⁻¹=0 :=
    dysonHeightGraph_complex_stationarity ht hM
  have hEntry (i : Fin n) :
      (w-zPlus)*((D i:ℝ):ℂ)⁻¹ + (w-(x i:ℂ))⁻¹-(zPlus-(x i:ℂ))⁻¹ =
        (w-zPlus)*(w-zMinus)*(((D i:ℝ):ℂ)*(w-(x i:ℂ)))⁻¹ := by
    rw [← hProd i]
    field_simp [hP i,hC i,sub_ne_zero.mpr (hn i)]
    ring
  calc
    (w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹ =
        (w-zPlus)*(t:ℂ)⁻¹ + (∑ i, (w-(x i:ℂ))⁻¹) -
          (∑ i, (zPlus-(x i:ℂ))⁻¹) := by
      simp only [div_eq_mul_inv] at hStat ⊢
      linear_combination hStat
    _ = ∑ i, ((w-zPlus)*((D i:ℝ):ℂ)⁻¹ + (w-(x i:ℂ))⁻¹-(zPlus-(x i:ℂ))⁻¹) := by
      simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hMt]
    _ = _ := by simp_rw [hEntry,← Finset.mul_sum,D]

/-- The factorization also gives the complex derivative along any
regular real parametrization staying in the common logarithm slit plane. -/
theorem hasDerivAt_finiteDysonPhase_pairPath {n : ℕ} {x : Fin n → ℝ}
    {t u v ρ : ℝ} (ht : 0<t) (hv : 0<v)
    (hM : dysonHeightMass x u v=t⁻¹) {W : ℝ → ℂ} {W' : ℂ}
    (hW : HasDerivAt W W' ρ) (hSlit : ∀ i, W ρ-(x i:ℂ) ∈ Complex.slitPlane) :
    let zPlus := (u:ℂ)+(v:ℂ)*I
    let zMinus := (u:ℂ)-(v:ℂ)*I
    let y := dysonGraphEdge t x u v
    HasDerivAt (fun q : ℝ => finiteDysonPhase t y x (W q))
      (W'*(W ρ-zPlus)*(W ρ-zMinus)*
        ∑ i, (((dysonDistanceSq (u-x i) v:ℝ):ℂ)*(W ρ-(x i:ℂ)))⁻¹) ρ := by
  intro zPlus zMinus y
  have h := (hasDerivAt_finiteDysonPhase x ht y (W ρ) hSlit).scomp ρ hW
  have hR := dysonPhaseDeriv_eq_conj_pair x ht hv hM (W ρ)
    (fun i => sub_ne_zero.mp (Complex.slitPlane_ne_zero (hSlit i)))
  dsimp only at hR
  change (W ρ-(y:ℂ))/(t:ℂ)+∑ i, (W ρ-(x i:ℂ))⁻¹ =
    (W ρ-zPlus)*(W ρ-zMinus)*∑ i, (((dysonDistanceSq (u-x i) v:ℝ):ℂ)*(W ρ-(x i:ℂ)))⁻¹ at hR
  simp only [smul_eq_mul,hR] at h
  simpa only [Function.comp_def, mul_assoc] using h

end
end AggarwalHuang
