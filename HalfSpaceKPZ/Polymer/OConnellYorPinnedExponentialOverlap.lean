module

public import HalfSpaceKPZ.Polymer.OConnellYorHistoryReplicaCuts
public import HalfSpaceKPZ.Polymer.OConnellYorPinnedCollisionBound
public import HalfSpaceKPZ.Polymer.OccupationSplitExponential

/-! # Exponential overlap moments of consecutive multipath bridges -/

noncomputable section

public section

open Filter Finset MeasureTheory Set Real
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

theorem oyInitialInverseSqrtGapProduct_eq_inv_sqrt {r : ℕ} {q : Fin (r+1) → ℝ} (hq : StrictMono q) (h₀ : 0 < q 0) :
    oyInitialInverseSqrtGapProduct 0 q = (√(q 0))⁻¹ *
      ∏ j : Fin r, (√(q j.succ-q j.castSucc))⁻¹ := by
  have h (d : ℝ) (hd : 0 < d) : gapPower ((1/2:ℝ)-1) d = (√d)⁻¹ := by
    rw [gapPower_eq _ hd,show (1/2:ℝ)-1 = -(1/2:ℝ) by norm_num,Real.rpow_neg hd.le,Real.sqrt_eq_rpow]
  unfold oyInitialInverseSqrtGapProduct
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_succ,Fin.castSucc_zero,Fin.cons_zero,sub_zero,
    Fin.castSucc_succ,h _ h₀]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ h _ (sub_pos.mpr (hq j.castSucc_lt_succ))

private theorem scaledCollisionGaps_eq {r : ℕ} {N : ℕ} (hN : 0 < N) {q : Fin (r+1) → ℝ}
    (hq : StrictMono q) (h₀ : 0 < q 0) (θ D : ℝ) :
    (θ*√(N:ℝ))^(r+1) * ((D/√((N:ℝ)*q 0)) *
      ∏ j : Fin r,D/√((N:ℝ)*(q j.succ-q j.castSucc))) =
      (θ*D)^(r+1)*oyInitialInverseSqrtGapProduct 0 q := by
  have hRoot : √(N:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  have hE (d : ℝ) : D/√((N:ℝ)*d) = (D/√(N:ℝ))*(√d)⁻¹ := by
    rw [Real.sqrt_mul (Nat.cast_nonneg N),div_eq_mul_inv, mul_inv]
    ring
  simp_rw [hE]
  rw [Finset.prod_mul_distrib,Fin.prod_const,oyInitialInverseSqrtGapProduct_eq_inv_sqrt hq h₀]
  have hK : (θ*√(N:ℝ))*(D/√(N:ℝ)) = θ*D := by field_simp [hRoot]
  calc
    _ = ((θ*√(N:ℝ))*(D/√(N:ℝ)))^(r+1) *
        ((√(q 0))⁻¹ * ∏ j : Fin r,(√(q j.succ-q j.castSucc))⁻¹) := by
      simp only [mul_pow,pow_succ (D/√(N:ℝ))]
      ring
    _ = _ := by rw [hK]

/-- Independent normalized consecutive histories have a uniform exponential
moment of their diffusive overlap at each fixed positive duration. -/
theorem exists_eventually_integral_exp_oyConsecutiveClockOverlap_le {m : ℕ} (hm : 0 < m)
    {t x : ℝ} {k : ℕ → ℕ} (ht : 0 < t)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x))
    (θ : ℝ) (hθ : 0 ≤ θ) :
    ∃ E : ℝ, ∀ᶠ N : ℕ in atTop,
      let a := oyConsecutiveParticleConfiguration m 0
      let b := oyConsecutiveParticleConfiguration m (k N)
      let μ := oyHistoryClockLaw a b 0 t
      (∫ p, exp (θ*√(N:ℝ)*(∫ v in Ioo 0 t,oyHistoryClockSharedOccupation (p,v))) ∂μ.prod μ) ≤ E := by
  obtain ⟨C,D,hC,hD,hBounds⟩ := eventually_oyPoissonBridgeCollisionCylinderSum_le hm ht hk hx
  let P := max 1 (C^2)
  let B := 2*θ*D
  obtain ⟨E,hExp⟩ := exists_integral_exp_le_of_initial_cut_bound (half_pos ht) P B
    (zero_le_one.trans (le_max_left _ _)) (by positivity)
  refine ⟨E,?_⟩
  filter_upwards [hBounds,eventually_gt_atTop (0:ℕ)] with N hCuts hN
  intro a b μ
  let L := k N+(m-1)
  have ha : a ∈ oyBoundedConfigurations m L := mem_oyBoundedConfigurations.mpr (fun i ↦ by
    dsimp [a,L,oyConsecutiveParticleConfiguration]; have := i.isLt; omega)
  have hb : b ∈ oyBoundedConfigurations m L := mem_oyBoundedConfigurations.mpr (fun i ↦ by
    dsimp [b,L,oyConsecutiveParticleConfiguration]; have := i.isLt; omega)
  have hab (i : Fin m) : a.level i ≤ b.level i := by dsimp [a,b,oyConsecutiveParticleConfiguration]; omega
  have : IsProbabilityMeasure μ := isProbabilityMeasure_oyHistoryClockLaw a b ht hab
  let X := OYHistoryClock a b × OYHistoryClock a b
  let A (p : X × ℝ) := (θ*√(N:ℝ))*oyHistoryClockSharedOccupation p
  let F (p : X × ℝ) := 2*A p
  let R (p : X × ℝ) := 2*A (p.1,t-p.2)
  have mA : Measurable A := measurable_oyHistoryClockSharedOccupation.const_mul _
  have mF : Measurable F := mA.const_mul _
  have mR : Measurable R := mF.comp (measurable_fst.prodMk (measurable_const.sub measurable_snd))
  have hA (p : X) (v : ℝ) : 0 ≤ A (p,v) ∧ A (p,v) ≤ (θ*√(N:ℝ))*(m:ℝ)^2 := by
    have h := oyHistoryClockSharedOccupation_nonneg_le (p,v)
    exact ⟨mul_nonneg (by positivity) h.1,mul_le_mul_of_nonneg_left h.2 (by positivity)⟩
  have hF (p : X) (v : ℝ) : 0 ≤ F (p,v) ∧ F (p,v) ≤ 2*((θ*√(N:ℝ))*(m:ℝ)^2) := by
    exact ⟨mul_nonneg (by norm_num) (hA p v).1,mul_le_mul_of_nonneg_left (hA p v).2 (by norm_num)⟩
  have hBound (flip : Bool) (n : ℕ) (q : Fin n → ℝ) (hq : q ∈ oyJumpSimplex n 0 (t/2)) :
      (∫ p, ∏ j, (if flip then R else F) (p,q j) ∂μ.prod μ) ≤
        P*B^n*oyInitialInverseSqrtGapProduct 0 q := by
    cases n with
    | zero => simpa only [Fin.prod_univ_zero,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,
        smul_eq_mul,mul_one,pow_zero,oyInitialInverseSqrtGapProduct] using (le_max_left (1:ℝ) (C^2))
    | succ r =>
      let u := if flip then oyReflectCutTimes t q else q
      have hu : StrictMono u := by
        unfold u
        cases flip <;> simp only [Bool.false_eq_true,ite_false,ite_true]
        · exact hq.1
        · intro i j hij
          exact sub_lt_sub_left (hq.1 (Fin.rev_lt_rev.mpr hij)) _
      have hu₀ : 0 ≤ u 0 := by
        cases flip
        · exact (hq.2 0).1.le
        · change 0 ≤ t-q (0 : Fin (r+1)).rev
          linarith [(hq.2 ((0 : Fin (r+1)).rev)).2]
      have huT : u (Fin.last r) ≤ t := by
        cases flip
        · exact (hq.2 _).2.le.trans (half_lt_self ht).le
        · exact sub_le_self _ (hq.2 _).1.le
      have hProduct (p : X) :
          (∏ j, (if flip then R else F) (p,q j)) =
            (2*θ*√(N:ℝ))^(r+1)*∏ j,oyHistoryClockSharedOccupation (p,u j) := by
        have hScale : ∀ v : ℝ, F (p,v) = (2*θ*√(N:ℝ))*oyHistoryClockSharedOccupation (p,v) :=
          fun _ ↦ by unfold F A; ring
        have hProd (v : Fin (r+1) → ℝ) : (∏ j,F (p,v j)) =
            (2*θ*√(N:ℝ))^(r+1)*∏ j,oyHistoryClockSharedOccupation (p,v j) := by
          simp only [hScale,Finset.prod_mul_distrib,Fin.prod_const,mul_pow]
        cases flip
        · exact hProd q
        · rw [show (∏ j,(if true then R else F) (p,q j)) = ∏ j,F (p,u j) from
            Fintype.prod_equiv Fin.revPerm _ _ (fun j ↦ by simp [R,F,u,oyReflectCutTimes])]
          exact hProd u
      simp_rw [hProduct]
      rw [integral_const_mul,integral_prod_oyHistoryClockSharedOccupation_eq_cylinderSum
        (Nat.cast_pos.mpr hN) ⟨a,ha⟩ ⟨b,hb⟩ hab u hu.monotone ht hu₀ huT]
      have hPin := hCuts ⟨a,ha⟩ ⟨b,hb⟩ rfl rfl r u hu
      have hE : oyPoissonBridgeCollisionCylinderSum (N:ℝ≥0) t u ⟨a,ha⟩ ⟨b,hb⟩ ≤
          C^2 * ((D/√((N:ℝ)*q 0))*∏ j : Fin r,D/√((N:ℝ)*(q j.succ-q j.castSucc))) := by
        cases flip
        · exact hPin.1 (hq.2 0).1 (hq.2 _).2.le
        · have hFirst : t/2 ≤ u 0 := by
            change t/2 ≤ t-q (0 : Fin (r+1)).rev
            linarith [(hq.2 ((0 : Fin (r+1)).rev)).2]
          have hLast : u (Fin.last r) < t := sub_lt_self _ (hq.2 _).1
          have h := hPin.2 hFirst hLast
          have hProd : (∏ j : Fin r,D/√((N:ℝ)*(u j.succ-u j.castSucc))) =
              ∏ j : Fin r,D/√((N:ℝ)*(q j.succ-q j.castSucc)) :=
            prod_oyReflectCutTimes_gaps t q (fun v ↦ D/√((N:ℝ)*v))
          have hEnd : t-u (Fin.last r) = q 0 := by
            change t-oyReflectCutTimes t q (Fin.last r) = q 0
            simp only [oyReflectCutTimes,Fin.rev_last,sub_sub_cancel]
          rw [hEnd,hProd] at h
          exact h
      apply (mul_le_mul_of_nonneg_left hE (by positivity)).trans
      rw [mul_left_comm,scaledCollisionGaps_eq hN hq.1 (hq.2 0).1]
      have hGap : 0 ≤ oyInitialInverseSqrtGapProduct 0 q :=
        Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
      change C^2*(B^(r+1)*oyInitialInverseSqrtGapProduct 0 q) ≤ _
      calc
        _ ≤ P*(B^(r+1)*oyInitialInverseSqrtGapProduct 0 q) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (by positivity) hGap)
        _ = _ := (mul_assoc _ _ _).symm
  have hLHS := hExp (μ.prod μ) F mF hF (hBound false)
  have hRHS := hExp (μ.prod μ) R mR (fun p v ↦ hF p (t-v)) (hBound true)
  have hAll := integral_exp_occupation_le_of_half_windows (μ.prod μ) ht A mA hA hLHS hRHS
  simp only [A,integral_const_mul,add_self_div_two] at hAll
  exact hAll

end HalfSpaceKPZ.Polymer
