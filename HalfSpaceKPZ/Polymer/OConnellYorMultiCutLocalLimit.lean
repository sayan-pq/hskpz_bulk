module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonLocalLimit

/-! # Diffusive local limit for all fixed-time bridge count atoms -/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The mass of the bridge counts at finitely many fixed cuts converges to the
Gaussian bridge density. The normalization has one spatial Jacobian for each
interior cut. -/
theorem tendsto_oyPoissonBridgeCountMass_diffusive (m : ℕ)
    (q x : Fin (m+1) → ℝ) (hq : ∀ i, 0 < q i) (a : ℕ → Fin (m+1) → ℕ)
    (hCount : ∀ i, Tendsto (fun N : ℕ ↦ (a N i:ℝ)/N) atTop (𝓝 (q i)))
    (hShift : ∀ i, Tendsto (fun N : ℕ ↦ ((a N i:ℝ)-(N:ℝ)*q i)/√(N:ℝ)) atTop (𝓝 (x i))) :
    let t := ∑ i, q i
    let r (i : Fin (m+1)) := (q i/t).toNNReal
    Tendsto (fun N : ℕ ↦ (√(N:ℝ))^m*oyPoissonBridgeCountMass (∑ i, a N i) r (a N)) atTop
      (𝓝 ((∏ i, heatKernel (q i).toNNReal (x i))/heatKernel t.toNNReal (∑ i, x i))) := by
  intro t r
  let k (N : ℕ) := ∑ i, a N i
  have ht : 0 < t := sum_pos (fun i _ ↦ hq i) univ_nonempty
  have hR (i : Fin (m+1)) : (r i:ℝ) = q i/t :=
    Real.coe_toNNReal _ (div_nonneg (hq i).le ht.le)
  have hRsum : ∑ i, r i = 1 := by
    apply NNReal.eq
    simp only [NNReal.coe_sum,NNReal.coe_one,hR,← Finset.sum_div]
    exact div_self ht.ne'
  have htCount : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t) := by
    simpa only [k,t,Nat.cast_sum,Finset.sum_div] using
      tendsto_finsetSum Finset.univ (fun i _ ↦ hCount i)
  have htShift :
      Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 (∑ i, x i)) := by
    simpa only [k,t,Nat.cast_sum,← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum] using
      tendsto_finsetSum Finset.univ (fun i _ ↦ hShift i)
  have hDen : heatKernel t.toNNReal (∑ i, x i) ≠ 0 :=
    (heatKernel_pos (Real.toNNReal_pos.mpr ht).ne' _).ne'
  have hP := tendsto_finsetProd Finset.univ
    (fun i _ ↦ tendsto_sqrt_mul_poissonMeasure_real_singleton (hq i) (hCount i) (hShift i))
  have hD := tendsto_sqrt_mul_poissonMeasure_real_singleton ht htCount htShift
  refine (hP.div hD hDen).congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 0] with N hN
  let rate := ((N:ℝ)*t).toNNReal
  let D := (poissonMeasure rate).real {k N}
  have hRate : 0 < rate := Real.toNNReal_pos.mpr (mul_pos hN ht)
  have hDN : D ≠ 0 := (poissonMeasure_real_singleton_pos (k N) hRate).ne'
  have hS : √(N:ℝ) ≠ 0 := (sqrt_pos_of_pos hN).ne'
  have he (i : Fin (m+1)) : ((N:ℝ)*q i).toNNReal = rate*r i := by
    apply NNReal.eq
    rw [NNReal.coe_mul,hR,Real.coe_toNNReal _ (mul_nonneg hN.le (hq i).le)]
    change (N:ℝ)*q i = ↑(((N:ℝ)*t).toNNReal)*(q i/t)
    rw [Real.coe_toNNReal _ (mul_nonneg hN.le ht.le)]
    field_simp [ht.ne']
  have hMass := oyPoissonBridgeCountMass_mul_poisson (k := k N) rate r (a N) hRsum rfl
  change ((∏ i, √(N:ℝ)*(poissonMeasure ((N:ℝ)*q i).toNNReal).real {a N i})/(√(N:ℝ)*D)) =
    (√(N:ℝ))^m*oyPoissonBridgeCountMass (k N) r (a N)
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← hMass,pow_succ]
  change ((√(N:ℝ))^m*√(N:ℝ)*(oyPoissonBridgeCountMass (k N) r (a N)*D))/(√(N:ℝ)*D) = _
  field_simp [hS,hDN]

end HalfSpaceKPZ.Polymer
