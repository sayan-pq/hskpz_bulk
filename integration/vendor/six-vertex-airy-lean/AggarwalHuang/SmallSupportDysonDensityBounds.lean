import AggarwalHuang.SmallSupportDysonHeightGraph

/-!
# Square-root density estimates for the small-data Dyson height graph
-/

namespace AggarwalHuang

open Set

noncomputable section

private theorem exists_ge_of_sum_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {f g : ι → ℝ} (h : (∑ i, f i) = ∑ i, g i) : ∃ i, g i ≤ f i := by
  classical
  by_contra! h'
  exact (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h' i)).ne h

private theorem smallSupport_dysonDistanceSq_oscillation {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i| ≤ (1/100:ℝ)) {u : ℝ} (hu : |u| ≤ 2) (q : ℝ) (i j : Fin (m+1)) :
    |dysonDistanceSq (u-x i) q-dysonDistanceSq (u-x j) q| ≤ (1/10:ℝ) := by
  rw [show dysonDistanceSq (u-x i) q-dysonDistanceSq (u-x j) q =
    (x i-x j)*(x i+x j-2*u) by unfold dysonDistanceSq; ring,abs_mul]
  have h1 : |x i-x j| ≤ (1/50:ℝ) := (abs_sub _ _).trans (by linarith [hx i,hx j])
  have h2 : |x i+x j-2*u| ≤ (201/50:ℝ) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    linarith [abs_add_le (x i) (x j),hx i,hx j]
  exact (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- Each denominator stays uniformly separated from zero along the
finite small-support height graph. -/
theorem smallSupport_dysonDistanceSq_bounds {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i| ≤ (1/100:ℝ)) {u q : ℝ} (hu : |u| ≤ 2)
    (hp : ∀ i, 0 < dysonDistanceSq (u-x i) q) (hm : dysonHeightMass x u q = criticalCount m)
    (i : Fin (m+1)) :
    dysonDistanceSq (u-x i) q ∈ Icc (9/10:ℝ) (11/10:ℝ) := by
  let D (j : Fin (m+1)) := dysonDistanceSq (u-x j) q
  have h : (∑ j : Fin (m+1), (D j)⁻¹) = ∑ _ : Fin (m+1), (1:ℝ) :=
    hm.trans (by simp [criticalCount])
  obtain ⟨j,hj⟩ := exists_ge_of_sum_eq h.symm
  obtain ⟨k,hk⟩ := exists_ge_of_sum_eq h
  have hj' : 1 ≤ D j := by
    by_contra! hh
    have hg : (1:ℝ) < (D j)⁻¹ := by
      rw [← inv_one]
      exact inv_strictAnti₀ (hp j) hh
    exact (not_lt_of_ge hj) hg
  have hk' : D k ≤ 1 := by
    by_contra! hh
    have hg : (D k)⁻¹ < (1:ℝ) := by
      rw [← inv_one]
      exact inv_strictAnti₀ zero_lt_one hh
    exact (not_lt_of_ge hk) hg
  have hIJ : |D i-D j| ≤ (1/10:ℝ) := smallSupport_dysonDistanceSq_oscillation hx hu q i j
  have hIK : |D i-D k| ≤ (1/10:ℝ) := smallSupport_dysonDistanceSq_oscillation hx hu q i k
  exact ⟨by change (9/10:ℝ) ≤ D i; linarith [(abs_le.mp hIJ).1],
    by change D i ≤ (11/10:ℝ); linarith [(abs_le.mp hIK).2]⟩

/-- At any two points with the same height mass, the changes of all the
denominators are bounded by the support diameter times their horizontal
displacement. -/
theorem smallSupport_dysonDistanceSq_sub_le {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i| ≤ (1/100:ℝ)) {u v h k : ℝ}
    (hu : ∀ i, 0 < dysonDistanceSq (u-x i) h) (hv : ∀ i, 0 < dysonDistanceSq (v-x i) k)
    (hm : dysonHeightMass x u h = dysonHeightMass x v k) (i : Fin (m+1)) :
    |dysonDistanceSq (v-x i) k-dysonDistanceSq (u-x i) h| ≤ |v-u|/25 := by
  let D (z q : ℝ) (j : Fin (m+1)) := dysonDistanceSq (z-x j) q
  let d (j : Fin (m+1)) := D v k j-D u h j
  have hEq : (∑ j : Fin (m+1), (D u h j)⁻¹) = ∑ j : Fin (m+1), (D v k j)⁻¹ := hm
  obtain ⟨j,hj⟩ := exists_ge_of_sum_eq hEq
  obtain ⟨l,hl⟩ := exists_ge_of_sum_eq hEq.symm
  have hj' : 0 ≤ d j := by
    by_contra! hh
    have hw : D v k j < D u h j := sub_neg.mp hh
    exact (not_lt_of_ge hj) (inv_strictAnti₀ (hv j) hw)
  have hl' : d l ≤ 0 := by
    by_contra! hh
    have hw : D u h l < D v k l := sub_pos.mp hh
    exact (not_lt_of_ge hl) (inv_strictAnti₀ (hu l) hw)
  have hOsc (a b : Fin (m+1)) : |d a-d b| ≤ |v-u|/25 := by
    rw [show d a-d b = (-2)*(v-u)*(x a-x b) by unfold d D dysonDistanceSq; ring,
      abs_mul,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have hX : |x a-x b| ≤ (1/50:ℝ) := (abs_sub _ _).trans (by linarith [hx a,hx b])
    have hY := mul_le_mul_of_nonneg_left hX
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg (v-u)))
    linarith only [hY]
  change |d i| ≤ _
  rw [abs_le]
  exact ⟨by linarith only [hj',(abs_le.mp (hOsc i j)).1],
    by linarith only [hl',(abs_le.mp (hOsc i l)).2]⟩

theorem dysonGraphEdge_eq_weighted_offset {m : ℕ} (x : Fin (m+1) → ℝ)
    (u h : ℝ) (hm : dysonHeightMass x u h = criticalCount m) :
    dysonGraphEdge (criticalCount m)⁻¹ x u h =
      2*u-(criticalCount m)⁻¹*∑ j, x j*(dysonDistanceSq (u-x j) h)⁻¹ := by
  unfold dysonGraphEdge dysonHeightFirst
  simp only [div_eq_mul_inv,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [show (∑ j, (dysonDistanceSq (u-x j) h)⁻¹) = criticalCount m from hm]
  field_simp [(criticalCount_pos m).ne']
  ring

/-- The observation coordinate is uniformly bi-Lipschitz on the
small-support height graph, with bounds independent of the particle count. -/
theorem smallSupport_dysonGraphEdge_sub_bounds {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i| ≤ (1/100:ℝ)) {u v h k : ℝ}
    (hu₂ : |u| ≤ 2) (hv₂ : |v| ≤ 2) (huv : u ≤ v)
    (hu : ∀ i, 0 < dysonDistanceSq (u-x i) h) (hv : ∀ i, 0 < dysonDistanceSq (v-x i) k)
    (hmU : dysonHeightMass x u h = criticalCount m)
    (hmV : dysonHeightMass x v k = criticalCount m) :
    (19/10:ℝ)*(v-u) ≤ dysonGraphEdge (criticalCount m)⁻¹ x v k-dysonGraphEdge (criticalCount m)⁻¹ x u h ∧
      dysonGraphEdge (criticalCount m)⁻¹ x v k-dysonGraphEdge (criticalCount m)⁻¹ x u h ≤ (21/10:ℝ)*(v-u) := by
  let D (z q : ℝ) (j : Fin (m+1)) := dysonDistanceSq (z-x j) q
  let N := criticalCount m
  let A := ∑ j, x j*((D v k j)⁻¹-(D u h j)⁻¹)
  have hV (j : Fin (m+1)) : |(D v k j)⁻¹-(D u h j)⁻¹| ≤ (v-u)/10 := by
    have hL := (smallSupport_dysonDistanceSq_bounds hx hu₂ hu hmU j).1
    have hR := (smallSupport_dysonDistanceSq_bounds hx hv₂ hv hmV j).1
    change (9/10:ℝ) ≤ D u h j at hL
    change (9/10:ℝ) ≤ D v k j at hR
    have hPos : 0 < D v k j*D u h j := mul_pos (hv j) (hu j)
    have hProd : (1/2:ℝ) ≤ D v k j*D u h j :=
      (by norm_num : (1/2:ℝ) ≤ (9/10:ℝ)*(9/10:ℝ)).trans
        (mul_le_mul hR hL (by norm_num) (hv j).le)
    have hSub := smallSupport_dysonDistanceSq_sub_le hx hu hv (hmU.trans hmV.symm) j
    rw [abs_of_nonneg (sub_nonneg.mpr huv)] at hSub
    rw [show (D v k j)⁻¹-(D u h j)⁻¹ = -(D v k j-D u h j)/(D v k j*D u h j) by
      field_simp [(hu j).ne',(hv j).ne']; ring,abs_div,abs_neg,abs_of_pos hPos]
    apply (div_le_iff₀ hPos).2
    refine hSub.trans ?_
    have h := mul_le_mul_of_nonneg_left hProd (div_nonneg (sub_nonneg.mpr huv) (by norm_num : (0:ℝ) ≤ 10))
    linarith only [h,huv]
  have hA : |A| ≤ N*((1/100:ℝ)*((v-u)/10)) := by
    unfold A
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin (m+1), (1/100:ℝ)*((v-u)/10) := Finset.sum_le_sum (fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (hx j) (hV j) (abs_nonneg _) (by norm_num))
      _ = _ := by simp [N,criticalCount,nsmul_eq_mul]
  have hN := criticalCount_pos m
  have hC : |N⁻¹*A| ≤ (v-u)/10 := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hN)]
    refine (mul_le_mul_of_nonneg_left hA (inv_pos.mpr hN).le).trans ?_
    rw [← mul_assoc,inv_mul_cancel₀ hN.ne',one_mul]
    linarith only [huv]
  rw [dysonGraphEdge_eq_weighted_offset x v k hmV,dysonGraphEdge_eq_weighted_offset x u h hmU]
  have hE : 2*v-N⁻¹*(∑ j, x j*(D v k j)⁻¹)-(2*u-N⁻¹*(∑ j, x j*(D u h j)⁻¹)) =
      2*(v-u)-N⁻¹*A := by
    unfold A
    simp only [mul_sub,Finset.sum_sub_distrib]
    ring
  change (19/10:ℝ)*(v-u) ≤ 2*v-N⁻¹*(∑ j, x j*(D v k j)⁻¹)-(2*u-N⁻¹*(∑ j, x j*(D u h j)⁻¹)) ∧
    2*v-N⁻¹*(∑ j, x j*(D v k j)⁻¹)-(2*u-N⁻¹*(∑ j, x j*(D u h j)⁻¹)) ≤ (21/10:ℝ)*(v-u)
  rw [hE]
  exact ⟨by linarith [(abs_le.mp hC).2],by linarith [(abs_le.mp hC).1]⟩

/-- Squared graph height is proportional to distance from the right
edge, on the part of the graph that contains the upper half of the
limiting density. -/
theorem smallSupport_dysonHeightSq_bounds {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i| ≤ (1/100:ℝ)) {b u h : ℝ}
    (hb : b ∈ Icc (99/100:ℝ) (101/100:ℝ)) (hu : u ∈ Icc (-(3/4:ℝ)) b)
    (hU : ∀ i, 0 < dysonDistanceSq (u-x i) h)
    (hmU : dysonHeightMass x u h = criticalCount m)
    (hmB : dysonHeightMass x b 0 = criticalCount m) :
    (dysonGraphEdge (criticalCount m)⁻¹ x b 0-dysonGraphEdge (criticalCount m)⁻¹ x u h)/30 ≤ h^2 ∧
      h^2 ≤ 3*(dysonGraphEdge (criticalCount m)⁻¹ x b 0-dysonGraphEdge (criticalCount m)⁻¹ x u h) := by
  have hB (i : Fin (m+1)) : 0 < dysonDistanceSq (b-x i) 0 := by
    unfold dysonDistanceSq
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith [hb.1,(abs_le.mp (hx i)).2])) (sq_nonneg _)
  have hu₂ : |u| ≤ 2 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2,hb.2]⟩
  have hb₂ : |b| ≤ 2 := abs_le.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩
  have hE := smallSupport_dysonGraphEdge_sub_bounds hx hu₂ hb₂ hu.2 hU hB hmU hmB
  let i : Fin (m+1) := 0
  have hD := smallSupport_dysonDistanceSq_sub_le hx hU hB (hmU.trans hmB.symm) i
  rw [abs_of_nonneg (sub_nonneg.mpr hu.2)] at hD
  have hEq : dysonDistanceSq (b-x i) 0-dysonDistanceSq (u-x i) h =
      (b-u)*(b+u-2*x i)-h^2 := by unfold dysonDistanceSq; ring
  rw [hEq] at hD
  have hLo : (1/5:ℝ) ≤ b+u-2*x i := by linarith [hb.1,hu.1,(abs_le.mp (hx i)).2]
  have hHi : b+u-2*x i ≤ (5/2:ℝ) := by linarith [hb.2,hu.2,(abs_le.mp (hx i)).1]
  have hM₁ := mul_le_mul_of_nonneg_left hLo (sub_nonneg.mpr hu.2)
  have hM₂ := mul_le_mul_of_nonneg_left hHi (sub_nonneg.mpr hu.2)
  exact ⟨by linarith only [hE.2,hM₁,(abs_le.mp hD).2,hu.2],
    by linarith only [hE.1,hM₂,(abs_le.mp hD).1,hu.2]⟩

end
end AggarwalHuang
