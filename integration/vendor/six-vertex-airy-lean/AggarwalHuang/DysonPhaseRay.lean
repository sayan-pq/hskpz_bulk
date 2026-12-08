import AggarwalHuang.DysonHeightGraphPhase
import AggarwalHuang.DysonPhaseCubic

/-!
# Cubic growth on the outgoing ray at the Dyson saddle
-/

namespace AggarwalHuang

noncomputable section

def dysonRayDisplacement (r : ℝ) : ℂ := (-r:ℝ)+Complex.I*((Real.sqrt 3*r:ℝ):ℂ)

theorem norm_dysonRayDisplacement {r : ℝ} (hr : 0 ≤ r) : ‖dysonRayDisplacement r‖ = 2*r := by
  have hThree : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hSq : ‖dysonRayDisplacement r‖^2 = (2*r)^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [dysonRayDisplacement,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,one_mul,
      zero_add,add_zero,sub_zero]
    linear_combination r^2*hThree
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hr)).mp hSq

theorem dysonRayDisplacement_cube_re (r : ℝ) :
    ((dysonRayDisplacement r)^3).re = 8*r^3 := by
  have hThree : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [pow_succ,pow_zero,one_mul,dysonRayDisplacement,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_mul,one_mul,zero_add,add_zero,sub_zero]
  linear_combination 3*r^3*hThree

private theorem finiteDysonReciprocalMoment_four_le {n : ℕ} {x : Fin n → ℝ} {b d : ℝ}
    (hd : 0 < d) (hx : ∀ i, d ≤ b-x i) :
    finiteDysonReciprocalMoment x b 4 ≤ d⁻¹*finiteDysonReciprocalMoment x b 3 := by
  unfold finiteDysonReciprocalMoment
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [show (4:ℕ) = 1+3 by decide,pow_add,pow_one,mul_inv]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hd (hx i))
    (inv_nonneg.mpr (pow_nonneg (hd.le.trans (hx i)) _))

theorem dysonHeightPhase_ray_growth {n : ℕ} {x : Fin n → ℝ} {b d t r : ℝ}
    (ht : 0 < t) (hd : 0 < d) (hx : ∀ i, d ≤ b-x i)
    (hMass : finiteDysonReciprocalMoment x b 2 = t⁻¹)
    (hr : 0 ≤ r) (hSmall : 12*r ≤ d) :
    let E := b+t*finiteDysonReciprocalMoment x b 1
    dysonHeightPhase t E x (b-r) (Real.sqrt 3*r) - dysonHeightPhase t E x b 0 ≥
      2*r^3*finiteDysonReciprocalMoment x b 3 := by
  intro E
  let w := dysonRayDisplacement r
  let m₃ := finiteDysonReciprocalMoment x b 3
  let m₄ := finiteDysonReciprocalMoment x b 4
  have hN : ‖w‖ = 2*r := norm_dysonRayDisplacement hr
  have hM₃ : 0 ≤ m₃ := by
    unfold m₃ finiteDysonReciprocalMoment
    exact Finset.sum_nonneg fun i _ => inv_nonneg.mpr (pow_nonneg (hd.le.trans (hx i)) _)
  have hRe :
      dysonHeightPhase t E x (b-r) (Real.sqrt 3*r) =
        (finiteDysonPhase t E x ((b:ℂ)+w)).re := by
    rw [dysonHeightPhase_eq_phase_re]
    congr 2
    dsimp only [w,dysonRayDisplacement]
    push_cast
    ring
  have hBase : dysonHeightPhase t E x b 0 = (finiteDysonPhase t E x b).re := by
    rw [dysonHeightPhase_eq_phase_re]
    simp
  have hCube : (((m₃:ℂ)*w^3)/3).re = m₃*(8*r^3)/3 := by
    rw [show (3:ℂ) = ((3:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact congrArg (fun u => m₃*u/3) (dysonRayDisplacement_cube_re r)
  have hBound := finiteDysonPhase_cubic_remainder ht (fun i => sub_pos.mp (hd.trans_le (hx i)))
    (E := E) rfl hMass (w := w) (fun i => by rw [hN]; linarith [hx i])
  let R := finiteDysonPhase t E x ((b:ℂ)+w)-finiteDysonPhase t E x b-(m₃:ℂ)*w^3/3
  have hErr : -((2*r)^4/2*m₄) ≤ R.re := by
    have hh : ‖R‖ ≤ (2*r)^4/2*m₄ := by
      change ‖R‖ ≤ _ at hBound
      rwa [hN] at hBound
    exact (neg_le_neg hh).trans (neg_le_of_abs_le (Complex.abs_re_le_norm R))
  have hM₄ : m₄ ≤ d⁻¹*m₃ := finiteDysonReciprocalMoment_four_le hd hx
  have hFrac : r*d⁻¹ ≤ 1/12 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hd]
    linarith
  have hErr' : (2*r)^4/2*m₄ ≤ (2/3)*r^3*m₃ := calc
    _ ≤ (2*r)^4/2*(d⁻¹*m₃) := mul_le_mul_of_nonneg_left hM₄ (by positivity)
    _ = (8*r^3*m₃)*(r*d⁻¹) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hFrac (by positivity)).trans_eq (by ring)
  rw [hRe,hBase]
  dsimp only [R,Complex.sub_re] at hErr
  rw [hCube] at hErr
  linarith only [hErr,hErr']

theorem dysonHeightMass_ray_gt {n : ℕ} [Nonempty (Fin n)] {x : Fin n → ℝ}
    {b r : ℝ} (hr : 0 < r) (hDist : ∀ i, 2*r < b-x i) :
    dysonHeightMass x (b-r) (Real.sqrt 3*r) >
      finiteDysonReciprocalMoment x b 2 := by
  unfold dysonHeightMass finiteDysonReciprocalMoment dysonDistanceSq
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  apply inv_strictAnti₀
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos
      (mul_pos (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)) hr))
  · have hThree : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
    rw [mul_pow,hThree]
    nlinarith only [mul_pos (show 0 < b-x i-2*r by linarith [hDist i]) hr]

/-- The middle arc and its vertical connector both have the phase
gap already established on the outgoing ray at the point of joining. -/
theorem dysonHeightPhase_graph_tail_of_ray {n : ℕ} [Nonempty (Fin n)] {x : Fin n → ℝ}
    {a b d t r : ℝ} (ht : 0 < t) (hd : 0 < d) (hx : ∀ i, x i ∈ Set.Ioo a b)
    (hDist : ∀ i, d ≤ b-x i) (hMass : finiteDysonReciprocalMoment x b 2 = t⁻¹)
    (hr : 0 < r) (hSmall : 12*r ≤ d) (hAB : a < b-r)
    {v : ℝ → ℝ} (hv : Continuous v) (hv0 : v b = 0)
    (hV : ∀ s ∈ Set.Ioo a b, 0 < v s ∧ dysonHeightMass x s (v s) = t⁻¹) :
    let E := b+t*finiteDysonReciprocalMoment x b 1
    let c := dysonHeightPhase t E x b 0+2*r^3*finiteDysonReciprocalMoment x b 3
    Real.sqrt 3*r < v (b-r) ∧
      (∀ h ∈ Set.Icc (Real.sqrt 3*r) (v (b-r)), c ≤ dysonHeightPhase t E x (b-r) h) ∧
      ∀ s ∈ Set.Icc a (b-r), c ≤ dysonHeightPhase t E x s (v s) := by
  intro E c
  let p := b-r
  let h := Real.sqrt 3*r
  have hp : p ∈ Set.Ioo a b := ⟨hAB,sub_lt_self _ hr⟩
  have hh : 0 < h := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hr
  have hGraph : 0 < v p ∧ dysonHeightMass x p (v p) = t⁻¹ := hV p hp
  have hRay : t⁻¹ < dysonHeightMass x p h := by
    rw [← hMass]
    exact dysonHeightMass_ray_gt hr (fun i => by linarith [hDist i])
  have hHV : h < v p := by
    by_contra! hBad
    have hb := (strictAntiOn_dysonHeightMass_height x p).antitoneOn hGraph.1 hh hBad
    change dysonHeightMass x p h ≤ dysonHeightMass x p (v p) at hb
    rw [hGraph.2] at hb
    exact hRay.not_ge hb
  have hB : c ≤ dysonHeightPhase t E x p h := by
    have hG := dysonHeightPhase_ray_growth ht hd hDist hMass hr.le hSmall
    dsimp only [c,p,h,E]
    linarith only [hG]
  have hVert := monotoneOn_dysonHeightPhase_below_graph (x := x) (E := E)
    (fun i => (show x i < p by dsimp [p]; linarith [hDist i]).ne') ht hGraph.1 hGraph.2
  have hConnector (z : ℝ) (hz : z ∈ Set.Icc h (v p)) :
      c ≤ dysonHeightPhase t E x p z :=
    hB.trans (hVert ⟨hh.le,hHV.le⟩ ⟨hh.le.trans hz.1,hz.2⟩ hz.1)
  have hPhase := (strictAntiOn_dysonHeightPhase_along x ht hx hv hv0 hV).antitoneOn
  have hEdge : dysonGraphEdge t x b 0 = E :=
    dysonGraphEdge_zero_eq x t b fun i => (hx i).2.ne'
  rw [hEdge] at hPhase
  refine ⟨hHV,hConnector,fun s hs => (hConnector (v p) ⟨hHV.le,le_rfl⟩).trans ?_⟩
  exact hPhase ⟨hs.1,hs.2.trans hp.2.le⟩ ⟨hp.1.le,hp.2.le⟩ hs.2

end

end AggarwalHuang
