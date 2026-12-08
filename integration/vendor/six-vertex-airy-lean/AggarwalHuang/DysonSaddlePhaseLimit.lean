import AggarwalHuang.DysonPhaseCubic
import AggarwalHuang.DysonSaddle

/-!
# Airy-scale convergence of the finite deformed phase
-/

namespace AggarwalHuang

open Filter
open scoped Topology

noncomputable section

def dysonSaddleStep (m : ℕ) : ℝ := (criticalTimeScale m)⁻¹

theorem dysonSaddleStep_pos (m : ℕ) : 0 < dysonSaddleStep m :=
  inv_pos.mpr (criticalTimeScale_pos m)

theorem dysonSaddleStep_cube (m : ℕ) :
    dysonSaddleStep m ^ 3 = (criticalCount m)⁻¹ := by
  rw [dysonSaddleStep,inv_pow,criticalTimeScale_cube]

theorem tendsto_dysonSaddleStep {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun j => dysonSaddleStep (m j)) atTop (𝓝 0) := by
  have hN : Tendsto criticalCount atTop atTop := by
    unfold criticalCount
    simpa [Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hS := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp hN).inv_tendsto_atTop
  exact hS.comp hm

/-- Moving the observation coordinate changes a phase difference by
a linear term in the contour displacement. -/
theorem finiteDysonPhase_sub_at_shifted_observation {n : ℕ} {t a E : ℝ}
    (ht : 0 < t) (x : Fin n → ℝ) (d : ℝ) (w : ℂ) :
    finiteDysonPhase t (E+d) x ((a:ℂ)+w)-finiteDysonPhase t (E+d) x a =
      finiteDysonPhase t E x ((a:ℂ)+w)-finiteDysonPhase t E x a-(d:ℂ)*w/(t:ℂ) := by
  unfold finiteDysonPhase
  push_cast
  have ht' : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp [ht']
  ring

theorem tendsto_finiteDysonPhase_centered {m : ℕ → ℕ} {η : ℕ → ℝ}
    {x : ∀ j, Fin (m j+1) → ℝ} (hm : Tendsto m atTop atTop) (hη : Tendsto η atTop (𝓝 0))
    (hx : ∀ j, HasSquareRootDysonEmpirical (η j) (x j))
    {t a : ℝ} (ht : 0 < t) (ha : 0 < a) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 a))
    (hspec : ∀ j, finiteDysonReciprocalMoment (fun i => x j i/criticalCount (m j)) (s j) 2 =
      criticalCount (m j)/t) (u : ℝ) (ζ : ℂ) :
    Tendsto (fun j =>
      let N := criticalCount (m j)
      let v := t/N
      let step := dysonSaddleStep (m j)
      let z (i : Fin (m j+1)) := x j i/N
      let E := s j+v*finiteDysonReciprocalMoment z (s j) 1+t*step^2*u
      finiteDysonPhase v E z ((s j:ℂ)+(step:ℂ)*ζ)-finiteDysonPhase v E z (s j))
      atTop (𝓝 ((squareRootDysonReciprocalMoment a 3:ℂ)*ζ^3/3-(u:ℂ)*ζ)) := by
  let N (j : ℕ) := criticalCount (m j)
  let step (j : ℕ) := dysonSaddleStep (m j)
  let z (j : ℕ) (i : Fin (m j+1)) := x j i/N j
  let v (j : ℕ) := t/N j
  let E (j : ℕ) := s j+v j*finiteDysonReciprocalMoment (z j) (s j) 1
  let d (j : ℕ) := t*(step j)^2*u
  let D (j : ℕ) := (step j:ℂ)*ζ
  let M (k j : ℕ) := finiteDysonReciprocalMoment (z j) (s j) k / N j
  let F (j : ℕ) := finiteDysonPhase (v j) (E j) (z j) ((s j:ℂ)+D j)-
    finiteDysonPhase (v j) (E j) (z j) (s j)
  let L (j : ℕ) := (M 3 j:ℂ)*ζ^3/3
  have hN (j : ℕ) : 0 < N j := criticalCount_pos _
  have hv (j : ℕ) : 0 < v j := div_pos ht (hN j)
  have hStep (j : ℕ) : 0 < step j := dysonSaddleStep_pos _
  have hCube (j : ℕ) : (step j)^3 = (N j)⁻¹ := dysonSaddleStep_cube _
  have hstep := tendsto_dysonSaddleStep hm
  have hM₃ := tendsto_finiteDysonReciprocalMoment_at_saddle hη hx ha hs (k := 3) (by decide)
  have hM₄ := tendsto_finiteDysonReciprocalMoment_at_saddle hη hx ha hs (k := 4) (by decide)
  have hL : Tendsto L atTop (𝓝 ((squareRootDysonReciprocalMoment a 3:ℂ)*ζ^3/3)) :=
    (hM₃.ofReal.mul_const (ζ^3)).div_const 3
  have hBoundLim : Tendsto (fun j => step j*(‖ζ‖^4/2)*M 4 j) atTop (𝓝 0) := by
    simpa only [zero_mul] using (hstep.mul_const (‖ζ‖^4/2)).mul hM₄
  have hEr : Tendsto (fun j => F j-L j) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun j => step j*(‖ζ‖^4/2)*M 4 j) ?_ hBoundLim
    have hHalf : a/2 < a := by linarith
    have hQ : 0 < a/4 := by positivity
    have hE : 0 < a/8 := by positivity
    have hShift : Tendsto (fun j => step j*‖ζ‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using hstep.mul_const ‖ζ‖
    filter_upwards [hs.eventually (Ioi_mem_nhds hHalf),
      eventually_squareRootDysonInitial_lt hη hx hQ,
      hShift.eventually_lt_const hE] with j hj hPoints hShift
    have ha' (i : Fin (m j+1)) : z j i < s j := by
      have hPi := hPoints i
      change a/2 < s j at hj
      change z j i < a/4 at hPi
      linarith
    have hSmall (i : Fin (m j+1)) : ‖D j‖ ≤ (s j-z j i)/2 := by
      dsimp only [D]
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hStep j)]
      have hPi := hPoints i
      change a/2 < s j at hj
      change z j i < a/4 at hPi
      linarith
    have hcrit : finiteDysonReciprocalMoment (z j) (s j) 2 = (v j)⁻¹ := by
      dsimp only [v]
      rw [inv_div]
      exact hspec j
    have h := finiteDysonPhase_cubic_remainder (hv j) ha' rfl hcrit hSmall
    have hCubic : (finiteDysonReciprocalMoment (z j) (s j) 3:ℂ)*(D j)^3/3 = L j := by
      dsimp only [D,L,M]
      rw [mul_pow,← Complex.ofReal_pow,hCube,Complex.ofReal_inv,Complex.ofReal_div]
      ring
    have hQuartic : (‖D j‖^4/2)*finiteDysonReciprocalMoment (z j) (s j) 4 =
        step j*(‖ζ‖^4/2)*M 4 j := by
      dsimp only [D]
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hStep j),mul_pow,
        show (step j)^4 = step j*(step j)^3 by ring,hCube]
      dsimp only [M]
      ring
    rw [hCubic,hQuartic] at h
    exact h
  have hC : Tendsto F atTop (𝓝 ((squareRootDysonReciprocalMoment a 3:ℂ)*ζ^3/3)) := by
    simpa only [sub_add_cancel,zero_add] using hEr.add hL
  refine (hC.sub tendsto_const_nhds).congr (fun j => ?_)
  change F j-(u:ℂ)*ζ =
    finiteDysonPhase (v j) (E j+d j) (z j) ((s j:ℂ)+D j)-
      finiteDysonPhase (v j) (E j+d j) (z j) (s j)
  rw [finiteDysonPhase_sub_at_shifted_observation (hv j)]
  have hDrift : (d j:ℂ)*(D j)/(v j:ℂ) = (u:ℂ)*ζ := by
    dsimp only [d,D,v]
    push_cast
    have hNc : (N j:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hN j).ne'
    have htc : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hP : (step j:ℂ)^3 = (N j:ℂ)⁻¹ := by
      rw [← Complex.ofReal_pow,hCube,Complex.ofReal_inv]
    calc
      _ = (t:ℂ)*(step j:ℂ)^3*(u:ℂ)*ζ/(t/(N j:ℂ)) := by ring
      _ = (u:ℂ)*ζ := by rw [hP]; field_simp [hNc,htc]
  rw [hDrift]

end

end AggarwalHuang
