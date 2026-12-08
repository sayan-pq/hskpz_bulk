import AggarwalHuang.HeatPolynomialSignChanges

/-!
# Null polynomials for the half-line Gaussian moment pencil
-/

namespace AggarwalHuang

open Set MeasureTheory Polynomial Filter
open SixVertexJams.Dyson

noncomputable section

def heatHalflinePencilWeight (s lam z : ℝ) : ℝ := (if s < z then 1 else 0)-lam

private theorem no_heatHalfline_nullPolynomial_of_le_zero {n : ℕ} {t : ℝ} (ht : 0 < t)
    {x : Fin n → ℝ} (hx : StrictMono x) {p : Polynomial ℝ} (hp : p ≠ 0)
    (hDeg : p.natDegree < n) {s lam : ℝ} (hLam : lam ≤ 0)
    (hI : ∀ i, Integrable (fun z =>
      heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*p.eval z)) volume)
    (hZero : ∀ i, (∫ z, heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*p.eval z)) = 0) :
    False := by
  let w := heatHalflinePencilWeight s lam
  have hW (z : ℝ) : 0 ≤ w z := by
    unfold w heatHalflinePencilWeight
    split <;> linarith only [hLam]
  have hP : 0 < (volume : Measure ℝ) {z | 0 < w z} := by
    have hSub : Ioi s ⊆ {z | 0 < w z} := by
      intro z hz
      change 0 < (if s < z then (1:ℝ) else 0)-lam
      rw [if_pos (mem_Ioi.mp hz)]
      linarith only [hLam]
    exact (by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top : 0 < (volume : Measure ℝ) (Ioi s)).trans_le
      (measure_mono hSub)
  exact (not_lt_of_ge ((card_oddRealRoots_ge_of_heatMoment_vanish ht hx hp w hW hP hI hZero).trans
    (oddRealRoots_card_le_natDegree p))) hDeg

private theorem no_heatHalfline_nullPolynomial_of_one_le {n : ℕ} {t : ℝ} (ht : 0 < t)
    {x : Fin n → ℝ} (hx : StrictMono x) {p : Polynomial ℝ} (hp : p ≠ 0)
    (hDeg : p.natDegree < n) {s lam : ℝ} (hLam : 1 ≤ lam)
    (hI : ∀ i, Integrable (fun z =>
      heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*p.eval z)) volume)
    (hZero : ∀ i, (∫ z, heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*p.eval z)) = 0) :
    False := by
  let w (z : ℝ) := -heatHalflinePencilWeight s lam z
  have hW (z : ℝ) : 0 ≤ w z := by
    unfold w heatHalflinePencilWeight
    split <;> linarith only [hLam]
  have hP : 0 < (volume : Measure ℝ) {z | 0 < w z} := by
    have hSub : Iio s ⊆ {z | 0 < w z} := by
      intro z hz
      change 0 < -((if s < z then (1:ℝ) else 0)-lam)
      rw [if_neg (not_lt.mpr (mem_Iio.mp hz).le)]
      linarith only [hLam]
    exact (by rw [Real.volume_Iio]; exact ENNReal.zero_lt_top : 0 < (volume : Measure ℝ) (Iio s)).trans_le
      (measure_mono hSub)
  have hFun (i : Fin n) :
      (fun z => heatDensity t (z-x i)*(w z*p.eval z)) =
      fun z => -(heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*p.eval z)) := by
    funext z
    unfold w
    ring
  have hi (i : Fin n) : Integrable (fun z => heatDensity t (z-x i)*(w z*p.eval z)) volume := by
    rw [hFun]
    exact (hI i).neg
  have hz (i : Fin n) : (∫ z, heatDensity t (z-x i)*(w z*p.eval z)) = 0 := by
    rw [hFun,integral_neg,hZero,neg_zero]
  exact (not_lt_of_ge ((card_oddRealRoots_ge_of_heatMoment_vanish ht hx hp w hW hP hi hz).trans
    (oddRealRoots_card_le_natDegree p))) hDeg

/-- Any real eigenparameter of the half-line moment pencil is interior,
and a null polynomial has full degree and simple roots off the threshold. -/
theorem heatHalflinePencil_nullPolynomial_roots {n : ℕ} {t : ℝ} (ht : 0 < t)
    {x : Fin n → ℝ} (hx : StrictMono x) {p : Polynomial ℝ} (hp : p ≠ 0)
    (hDeg : p.natDegree < n) (s lam : ℝ)
    (hI : ∀ i, Integrable (fun z =>
      heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*p.eval z)) volume)
    (hZero : ∀ i, (∫ z, heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*p.eval z)) = 0) :
    lam ∈ Ioo (0:ℝ) 1 ∧ p.natDegree+1=n ∧ p.roots.card=p.natDegree ∧
      p.roots.Nodup ∧ p.eval s ≠ 0 := by
  classical
  have hLam₀ : 0 < lam := lt_of_not_ge fun h =>
    no_heatHalfline_nullPolynomial_of_le_zero ht hx hp hDeg h hI hZero
  have hLam₁ : lam < 1 := lt_of_not_ge fun h =>
    no_heatHalfline_nullPolynomial_of_one_le ht hx hp hDeg h hI hZero
  let Q : Polynomial ℝ := (X-C s)*p
  let w (z : ℝ) := heatHalflinePencilWeight s lam z/(z-s)
  have hQ : Q ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) hp
  have hEval (z : ℝ) (hz : z ≠ s) :
      w z*Q.eval z = heatHalflinePencilWeight s lam z*p.eval z := by
    simp only [Q,w,eval_mul,eval_sub,eval_X,eval_C]
    rw [← mul_assoc,div_mul_cancel₀ _ (sub_ne_zero.mpr hz)]
  have hPos (z : ℝ) (hz : z ≠ s) : 0 < w z := by
    unfold w heatHalflinePencilWeight
    rcases lt_or_gt_of_ne hz with hLt | hGt
    · rw [if_neg (not_lt.mpr hLt.le),zero_sub]
      exact div_pos_of_neg_of_neg (neg_neg_of_pos hLam₀) (sub_neg.mpr hLt)
    · rw [if_pos hGt]
      exact div_pos (sub_pos.mpr hLam₁) (sub_pos.mpr hGt)
  have hw (z : ℝ) : 0 ≤ w z := by
    by_cases hz : z=s
    · simp [w,hz]
    · exact (hPos z hz).le
  have hw' : 0 < (volume : Measure ℝ) {z | 0 < w z} := by
    have hSub : Ioi s ⊆ {z | 0 < w z} :=
      fun z hz => hPos z (mem_Ioi.mp hz).ne'
    exact (by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top : 0 < (volume : Measure ℝ) (Ioi s)).trans_le
      (measure_mono hSub)
  have hAway : ∀ᵐ z : ℝ ∂(volume : Measure ℝ), z ≠ s := by
    rw [ae_iff]
    simpa using (measure_singleton s : (volume : Measure ℝ) {s} = 0)
  have hAe (i : Fin n) : (fun z => heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*p.eval z)) =ᵐ[volume]
      (fun z => heatDensity t (z-x i)*(w z*Q.eval z)) := by
    filter_upwards [hAway] with z hz
    rw [hEval z hz]
  have hL := card_oddRealRoots_ge_of_heatMoment_vanish ht hx hQ w hw hw'
    (fun i => (hI i).congr (hAe i))
    (fun i => (integral_congr_ae (hAe i)).symm.trans (hZero i))
  have hQDeg : Q.natDegree = p.natDegree+1 := by
    unfold Q
    rw [Polynomial.natDegree_mul (X_sub_C_ne_zero _) hp,natDegree_X_sub_C,add_comm]
  have hCard : (oddRealRoots Q).card ≤ Q.roots.toFinset.card := by
    unfold oddRealRoots
    exact Finset.card_filter_le _ _
  have hN : n ≤ Q.roots.toFinset.card := hL.trans hCard
  have hD : Q.roots.card ≤ p.natDegree+1 := Q.card_roots'.trans_eq hQDeg
  have hD' : p.natDegree+1 = n := le_antisymm hDeg
    (hN.trans (Q.roots.toFinset_card_le.trans hD))
  have hR : Q.roots.card = n := le_antisymm (hD.trans_eq hD') (hN.trans Q.roots.toFinset_card_le)
  have hR' : Q.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp
    (le_antisymm Q.roots.toFinset_card_le (hR ▸ hN))
  have hRoots : Q.roots = {s}+p.roots := by
    change ((X-C s)*p).roots = _
    rw [roots_mul hQ,roots_X_sub_C]
  rw [hRoots,Multiset.nodup_add] at hR'
  rw [hRoots,Multiset.card_add,Multiset.card_singleton] at hR
  refine ⟨⟨hLam₀,hLam₁⟩,hD',by omega,hR'.2.1,?_⟩
  intro hs
  have hm := (Polynomial.mem_roots hp).2 hs
  exact (Multiset.disjoint_left.mp hR'.2.2 (Multiset.mem_singleton.mpr rfl)) hm

end
end AggarwalHuang
