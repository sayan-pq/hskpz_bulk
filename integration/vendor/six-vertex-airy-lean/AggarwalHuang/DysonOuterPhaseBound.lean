import AggarwalHuang.DysonSaddlePhaseLimit

/-!
# Gaussian domination of the rescaled vertical contour
-/

namespace AggarwalHuang

open Filter
open scoped Topology

noncomputable section

theorem eventually_dysonOuterPhase_gaussian {m : ℕ → ℕ} {η : ℕ → ℝ}
    {x : ∀ j, Fin (m j+1) → ℝ} (hm : Tendsto m atTop atTop) (hη : Tendsto η atTop (𝓝 0))
    (hx : ∀ j, HasSquareRootDysonEmpirical (η j) (x j))
    {t a : ℝ} (ht : 0 < t) (ha : 0 < a) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 a))
    (hMass : ∀ j, finiteDysonReciprocalMoment (fun i => x j i/criticalCount (m j)) (s j) 2 =
      criticalCount (m j)/t) :
    ∃ C c : ℝ, 0 < c ∧ ∀ᶠ j in atTop,
      let N := criticalCount (m j)
      let T := t/N
      let h := dysonSaddleStep (m j)
      let z (i : Fin (m j+1)) := x j i/N
      let E := s j+T*finiteDysonReciprocalMoment z (s j) 1
      ∀ u v : ℝ, (finiteDysonPhase T (E+t*h^2*u) z
          ((s j:ℂ)+(h:ℂ)*(1+Complex.I*(v:ℂ)))-
        finiteDysonPhase T (E+t*h^2*u) z (s j)).re ≤ C-u-c*v^2 := by
  let N (j : ℕ) := criticalCount (m j)
  let T (j : ℕ) := t/N j
  let h (j : ℕ) := dysonSaddleStep (m j)
  let z (j : ℕ) (i : Fin (m j+1)) := x j i/N j
  let E (j : ℕ) := s j+T j*finiteDysonReciprocalMoment (z j) (s j) 1
  let A := squareRootDysonReciprocalMoment a 3
  let C := A/3+1
  let c := A/2
  have hA : 0 < A := squareRootDysonReciprocalMoment_pos ha 3
  have hC : A/3 < C := by dsimp [C]; linarith
  have hc : 0 < c := half_pos hA
  have hN (j : ℕ) : 0 < N j := criticalCount_pos _
  have hT (j : ℕ) : 0 < T j := div_pos ht (hN j)
  have hh (j : ℕ) : 0 < h j := dysonSaddleStep_pos _
  have hCube (j : ℕ) : (h j)^3 = (N j)⁻¹ := dysonSaddleStep_cube _
  have hShift : Tendsto (fun j => s j+h j) atTop (𝓝 a) := by
    simpa only [add_zero] using hs.add (tendsto_dysonSaddleStep hm)
  have hM := tendsto_finiteDysonReciprocalMoment_at_saddle hη hx ha hShift (k := 3) (by decide)
  have hM' := hM.eventually (Ioi_mem_nhds (show c < A by dsimp [c]; linarith))
  have hBaseLimit := tendsto_finiteDysonPhase_centered hm hη hx ht ha hs hMass 0 1
  have hBase : Tendsto (fun j =>
      (finiteDysonPhase (T j) (E j) (z j) ((s j+h j:ℝ):ℂ)-
        finiteDysonPhase (T j) (E j) (z j) (s j)).re) atTop (𝓝 (A/3)) := by
    have hB := Complex.continuous_re.continuousAt.tendsto.comp hBaseLimit
    simpa only [Function.comp_def,zero_mul,mul_zero,add_zero,Complex.ofReal_zero,sub_zero,mul_one,
      one_pow,← Complex.ofReal_add,show (3:ℂ) = (3:ℝ) by norm_num,Complex.div_ofReal_re,
      Complex.ofReal_re] using hB
  have hNear := eventually_squareRootDysonInitial_lt hη hx (show 0 < a/2 by positivity)
  have hS := hs.eventually (Ioi_mem_nhds (show a/2 < a by linarith))
  refine ⟨C,c,hc,?_⟩
  filter_upwards [hM',hBase.eventually_lt_const hC,hNear,hS] with j hM' hB hNear hS
  intro N' T' h' z' E' u v
  have hPos (i : Fin (m j+1)) : z j i < s j := (hNear i).trans hS
  have hEdge : finiteDysonReciprocalMoment (z j) (s j) 2 = (T j)⁻¹ := by
    dsimp only [T]
    rw [inv_div]
    exact hMass j
  let w : ℂ := (h j:ℂ)*(1+Complex.I*(v:ℂ))
  have hw : ((s j:ℂ)+w) = ((s j+h j:ℝ):ℂ)+Complex.I*((h j*v:ℝ):ℂ) := by
    dsimp only [w]
    push_cast
    ring
  have hVert := finiteDysonPhase_shifted_vertical_le (E := E j) hPos hEdge
    (u := h j) (hh j).le (h j*v)
  have hBound :
      -h j*finiteDysonReciprocalMoment (z j) (s j+h j) 3*(h j*v)^2 =
        -(finiteDysonReciprocalMoment (z j) (s j+h j) 3/N j)*v^2 := by
    calc
      _ = -(h j)^3*finiteDysonReciprocalMoment (z j) (s j+h j) 3*v^2 := by ring
      _ = _ := by rw [hCube]; ring
  rw [← hw,hBound] at hVert
  have hDrift : (((t*(h j)^2*u:ℝ):ℂ)*w/(T j:ℂ)).re = u := by
    have hW : w.re = h j := by
      simp [w,Complex.mul_re,Complex.mul_im,Complex.add_re]
    rw [Complex.div_ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,hW]
    change t*(h j)^2*u*h j/(t/N j) = u
    rw [show t*(h j)^2*u*h j = t*(h j)^3*u by ring,hCube]
    field_simp [ht.ne',(hN j).ne']
  change (finiteDysonPhase (T j) (E j+t*(h j)^2*u) (z j) ((s j:ℂ)+w)-
      finiteDysonPhase (T j) (E j+t*(h j)^2*u) (z j) (s j)).re ≤ C-u-c*v^2
  rw [finiteDysonPhase_sub_at_shifted_observation (hT j),Complex.sub_re,hDrift]
  have hA' := mul_le_mul_of_nonneg_right hM'.le (sq_nonneg v)
  simp only [Complex.sub_re] at hB ⊢
  linarith only [hB,hVert,hA']

end

end AggarwalHuang
