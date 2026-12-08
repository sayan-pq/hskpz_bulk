import AggarwalHuang.HeatDetSignTest
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Sort

/-!
# Polynomial sign changes forced by Gaussian moment orthogonality
-/

namespace AggarwalHuang

open Set MeasureTheory Polynomial Filter
open SixVertexJams.Dyson

noncomputable section

/-- Real roots of odd multiplicity, each listed once. -/
def oddRealRoots (p : Polynomial ℝ) : Finset ℝ := by
  classical
  exact p.roots.toFinset.filter fun r => Odd (p.roots.count r)

theorem oddRealRoots_card_le_natDegree (p : Polynomial ℝ) :
    (oddRealRoots p).card ≤ p.natDegree := by
  classical
  unfold oddRealRoots
  exact (Finset.card_filter_le _ _).trans (p.roots.toFinset_card_le.trans p.card_roots')

private theorem realPolynomial_without_roots_sign {p : Polynomial ℝ} (hp : p ≠ 0)
    (h : p.roots = 0) : ∃ c : ℝ, c ≠ 0 ∧ ∀ x, 0 < c*p.eval x := by
  have hZ (x : ℝ) : p.eval x ≠ 0 := by
    intro hx
    have hh := (Polynomial.mem_roots hp).2 hx
    rw [h] at hh
    exact Multiset.notMem_zero x hh
  have hSame (x y : ℝ) (hx : p.eval x < 0) (hy : 0 < p.eval y) : False := by
    obtain ⟨z,hz⟩ := intermediate_value_univ x y p.continuous (show (0:ℝ) ∈ Icc (p.eval x) (p.eval y)
      from ⟨hx.le,hy.le⟩)
    exact hZ z hz
  rcases lt_or_gt_of_ne (hZ 0) with hNeg | hPos
  · refine ⟨-1,by norm_num,?_⟩
    intro x
    rw [neg_one_mul]
    apply neg_pos.mpr
    exact lt_of_not_ge (fun hle => hSame 0 x hNeg (lt_of_le_of_ne hle (hZ x).symm))
  · refine ⟨1,by norm_num,?_⟩
    intro x
    rw [one_mul]
    exact lt_of_not_ge (fun hle => hSame x 0 (lt_of_le_of_ne hle (hZ x)) hPos)

/-- Removing the sign changes of a real polynomial by its odd root
factors leaves a constant sign, and is strict off its real roots. -/
theorem oddRealRoots_sign_factor {p : Polynomial ℝ} (hp : p ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x : ℝ,
      0 ≤ (∏ r ∈ oddRealRoots p, (x-r))*(c*p.eval x) ∧
        (x ∉ p.roots → 0 < (∏ r ∈ oddRealRoots p, (x-r))*(c*p.eval x)) := by
  classical
  obtain ⟨q,hq,_,hRoots⟩ := exists_prod_multiset_X_sub_C_mul p
  have hq₀ : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hp hq.symm
  obtain ⟨c,hc,hSign⟩ := realPolynomial_without_roots_sign hq₀ hRoots
  refine ⟨c,hc,?_⟩
  intro x
  let S := p.roots.toFinset
  let a (r : ℝ) := if Odd (p.roots.count r) then x-r else 1
  let b (r : ℝ) := (x-r)^(p.roots.count r)
  have pEval : p.eval x = (∏ r ∈ S, b r)*q.eval x := by
    rw [← congrArg (Polynomial.eval x) hq,eval_mul]
    congr 1
    rw [Polynomial.eval_multiset_prod,Multiset.map_map,Finset.prod_multiset_map_count]
    simp only [Function.comp_apply,eval_sub,eval_X,eval_C,S,b]
  have hOdd : (∏ r ∈ oddRealRoots p, (x-r)) = ∏ r ∈ S, a r := by
    unfold oddRealRoots
    rw [Finset.prod_filter]
  have hFactor :
      (∏ r ∈ oddRealRoots p, (x-r))*(c*p.eval x) = (∏ r ∈ S, a r*b r)*(c*q.eval x) := by
    rw [hOdd,pEval,Finset.prod_mul_distrib]
    ring
  have hPow (r : ℝ) : a r*b r = (x-r)^(p.roots.count r +
      if Odd (p.roots.count r) then 1 else 0) := by
    unfold a b
    split
    · rw [pow_succ']
    · rw [add_zero,one_mul]
  have hEven (r : ℝ) : Even (p.roots.count r + if Odd (p.roots.count r) then 1 else 0) := by
    split
    · exact Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr ‹Odd (p.roots.count r)›)
    · simpa only [add_zero] using Nat.not_odd_iff_even.mp ‹¬ Odd (p.roots.count r)›
  rw [hFactor]
  have hNon (r : ℝ) : 0 ≤ a r*b r := by rw [hPow]; exact (hEven r).pow_nonneg _
  refine ⟨mul_nonneg (Finset.prod_nonneg fun r _ => hNon r) (hSign x).le,?_⟩
  intro hx
  apply mul_pos _ (hSign x)
  apply Finset.prod_pos
  intro r hr
  have hNe : x ≠ r := fun he => hx (he.symm ▸ (Multiset.mem_toFinset.mp hr))
  refine lt_of_le_of_ne (hNon r) ?_
  rw [hPow]
  exact (pow_ne_zero _ (sub_ne_zero.mpr hNe)).symm

/-- Orthogonality to (n) strictly ordered shifted Gaussians forces at
least (n) polynomial sign changes for any positive scalar weight. -/
theorem card_oddRealRoots_ge_of_heatMoment_vanish {n : ℕ} {t : ℝ} (ht : 0 < t)
    {x : Fin n → ℝ} (hx : StrictMono x) {p : Polynomial ℝ} (hp : p ≠ 0)
    (w : ℝ → ℝ) (hw : ∀ z, 0 ≤ w z) (hw' : 0 < (volume : Measure ℝ) {z | 0 < w z})
    (hI : ∀ i, Integrable (fun z => heatDensity t (z-x i)*(w z*p.eval z)) volume)
    (hZero : ∀ i, (∫ z, heatDensity t (z-x i)*(w z*p.eval z)) = 0) :
    n ≤ (oddRealRoots p).card := by
  classical
  by_contra! hn
  let U := oddRealRoots p
  let m := U.card
  let e := U.orderIsoOfFin (show U.card = m from rfl)
  let a (i : Fin m) := (e i).val
  let k (i : Fin (m+1)) : Fin n := Fin.castLE hn i
  let X := x ∘ k
  have hX : StrictMono X := hx.comp (fun _ _ hi => hi)
  have ha : StrictMono a := fun _ _ hi => e.strictMono hi
  have ha' (z : ℝ) : (∏ i, (z-a i)) = ∏ i ∈ U, (z-i) := by
    calc
      _ = ∏ i : U, (z-i.val) := Equiv.prod_comp e.toEquiv _
      _ = _ := Finset.prod_coe_sort U (fun r => z-r)
  obtain ⟨c,_,hC⟩ := oddRealRoots_sign_factor hp
  let g (z : ℝ) := c*(w z*p.eval z)
  have hG (i : Fin (m+1)) : Integrable (fun z => heatDensity t (z-X i)*g z) volume := by
    refine ((hI (k i)).const_mul c).congr (ae_of_all _ fun z => ?_)
    unfold X g
    simp only [Function.comp_apply]
    ring
  have hSign (z : ℝ) : 0 ≤ (∏ i, (z-a i))*g z := by
    rw [ha']
    have he : (∏ r ∈ U, (z-r))*g z = w z*((∏ r ∈ U, (z-r))*(c*p.eval z)) := by unfold g; ring
    rw [he]
    exact mul_nonneg (hw z) (hC z).1
  have hAway : ∀ᵐ z : ℝ ∂(volume : Measure ℝ), z ∉ p.roots := by
    rw [ae_iff]
    have hEq : {z : ℝ | ¬ z ∉ p.roots} = (p.roots.toFinset : Set ℝ) := by ext z; simp
    rw [hEq]
    exact Finset.measure_zero _ _
  have hAE : {z | 0 < w z} ≤ᵐ[(volume : Measure ℝ)] {z | 0 < (∏ i, (z-a i))*g z} := by
    filter_upwards [hAway] with z hz'
    intro hz
    change 0 < (∏ i, (z-a i))*g z
    have h := mul_pos hz ((hC z).2 hz')
    rw [ha',show (∏ r ∈ U, (z-r))*g z = w z*((∏ r ∈ U, (z-r))*(c*p.eval z)) by unfold g; ring]
    exact h
  have hPos : 0 < (volume : Measure ℝ) {z | 0 < (∏ i, (z-a i))*g z} := by
    exact hw'.trans_le (measure_mono_ae hAE)
  obtain ⟨i,hi⟩ := exists_nonzero_heatMoment_of_sign_changes ht hX ha g hG hSign hPos
  have he : (fun z => heatDensity t (z-X i)*g z) =
      fun z => c*(heatDensity t (z-x (k i))*(w z*p.eval z)) := by
    funext z
    unfold X g
    simp only [Function.comp_apply]
    ring
  rw [he,integral_const_mul,hZero,mul_zero] at hi
  exact hi rfl

end
end AggarwalHuang
