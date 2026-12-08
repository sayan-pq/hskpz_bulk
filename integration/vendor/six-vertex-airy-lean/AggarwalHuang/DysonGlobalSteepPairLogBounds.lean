import AggarwalHuang.DysonPhaseLogPolynomialBudget
import AggarwalHuang.DysonGlobalSteepHeight

/-!
# Logarithmic separation of the actual global steep branches
-/

namespace AggarwalHuang

open Complex Filter Set
open scoped Topology

noncomputable section

theorem dyson_global_steep_pair_log_bounds {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) (hA : 0 ≤ A) (hX : ∀ i, |x i| ≤ A)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q, 0 < (W q).im) (hZUpper : ∀ r, 0 < (Z r).im)
    (hWPhase : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hZPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u v) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(r.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u v)))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u v))) (q r : Ioi (0:ℝ)) :
    let E := dysonGraphEdge t x u v
    let c := finiteDysonPhase t E x (stieltjesSpectralPoint u v)
    let B := dysonPhasePairRadiusBase (m+1) t E A c
    let H := Real.sqrt t/4
    |Real.log ‖W q-Z r‖| ≤ max (Real.log (2*B)) (Real.log (2*B/t+((m+1:ℕ):ℝ)/H))+
        5*(q.val+r.val)+|Real.log (q.val+r.val)| ∧
      |Real.log ‖W q-star (Z r)‖| ≤ max (Real.log (2*B)) (-Real.log H)+5*(q.val+r.val) := by
  intro E c B H
  have hqPos : 0 < q.val := q.prop
  have hrPos : 0 < r.val := r.prop
  have hH : 0 < H := div_pos (Real.sqrt_pos.mpr ht) (by norm_num)
  have hWHeight := dyson_global_steep_branch_height_lower_bound x ht hv hMass k hHalf
    (σ := -1) (Or.inr rfl) W hWUpper (fun q => by
      simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,sub_eq_add_neg] using hWPhase q)
    hWEndpoint q
  have hZHeight := dyson_global_steep_branch_height_lower_bound x ht hv hMass k hHalf
    (σ := 1) (Or.inl rfl) Z hZUpper (fun r => by
      simpa only [Complex.ofReal_one,mul_one] using hZPhase r) hZEndpoint r
  have hWLower : H*Real.exp (-4*(q.val+r.val)) ≤ (W q).im := by
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hH.le).trans hWHeight
    linarith only [hrPos]
  have hZLower : H*Real.exp (-4*(q.val+r.val)) ≤ (Z r).im := by
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hH.le).trans hZHeight
    linarith only [hqPos]
  obtain ⟨hB,hE⟩ := dysonPhasePairRadiusBase_bounds ht.le hA c
  obtain ⟨hw,hz⟩ := norm_steep_pair_le_source_radius x ht hA hX q.prop.le r.prop.le (hWPhase q) (hZPhase r)
  have hSame := dyson_steep_pair_log_distance_budget x ht hB hH (by norm_num : (0:ℝ)≤4)
    hE hw hz hWLower hZLower (add_pos q.prop r.prop) (hWPhase q) (hZPhase r)
  have hCross := (dyson_cross_pair_log_distance_budget hB hH (by norm_num : (0:ℝ)≤4)
    (add_nonneg q.prop.le r.prop.le) hw hz hWLower (hZUpper r).le).2
  exact ⟨by simpa only [show (4+1:ℝ)=5 by norm_num] using hSame,
    by simpa only [show (4+1:ℝ)=5 by norm_num] using hCross⟩

end

end AggarwalHuang
