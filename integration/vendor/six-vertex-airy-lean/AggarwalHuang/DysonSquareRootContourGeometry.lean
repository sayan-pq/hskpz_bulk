import AggarwalHuang.DysonSteepContourUniform

/-!
# Uniform finite contours for square-root empirical initial data
-/

namespace AggarwalHuang

open Complex Filter MeasureTheory Set
open scoped Topology

noncomputable section

structure DysonSteepContourData {n : ℕ} (x : Fin n → ℝ)
    (T b r d W L : ℝ) where
  left : ℝ
  height : ℝ → ℝ
  contour : DysonEnclosingContour left b
  left_lt : left < b - 2 * r
  particle_inside : ∀ i, x i ∈ Ioo left b
  particle_distance : ∀ i, d ≤ b - x i
  height_continuous : Continuous height
  height_right : height b = 0
  height_mass : ∀ s ∈ Ioo left b, 0 < height s ∧ dysonHeightMass x s (height s) = T⁻¹
  width_le : b - left ≤ W
  lower_path : contour.lower.path = fun s : ℝ => (s:ℂ) - I * (dysonSteepHeight b r height s : ℂ)
  upper_path : contour.upper.path = fun s : ℝ => (s:ℂ) + I * (dysonSteepHeight b r height s : ℂ)
  lower_velocity : contour.lower.velocity = fun s : ℝ => 1 - I *
    (dysonSteepHeightVelocity b r height (dysonHeightGraphVelocity x height) s : ℂ)
  upper_velocity : contour.upper.velocity = fun s : ℝ => 1 + I *
    (dysonSteepHeightVelocity b r height (dysonHeightGraphVelocity x height) s : ℂ)
  lower_length : (∫ s in left..b, ‖contour.lower.velocity s‖) ≤ L
  upper_length : (∫ s in left..b, ‖contour.upper.velocity s‖) ≤ L

theorem eventually_nonempty_dysonSteepContourData
    {m : ℕ → ℕ} {η : ℕ → ℝ} {x : ∀ j, Fin (m j + 1) → ℝ}
    (hη : Tendsto η atTop (𝓝 0)) (hx : ∀ j, HasSquareRootDysonEmpirical (η j) (x j))
    {t a : ℝ} (ht : 0 < t) (ha : 0 < a) {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 a))
    (hSaddle : ∀ j, (∀ i, x j i / criticalCount (m j) < b j) ∧
      finiteDysonReciprocalMoment (fun i => x j i / criticalCount (m j)) (b j) 2 =
        criticalCount (m j) / t) :
    ∃ r > 0, ∃ d > 0, ∃ W > 0, ∃ L > 0, 24 * r ≤ d ∧
      ∀ᶠ j in atTop, Nonempty (DysonSteepContourData (fun i => x j i / criticalCount (m j))
        (t / criticalCount (m j)) (b j) r d W L) := by
  obtain ⟨H,hH,δ,hδ,hGraph⟩ := eventually_exists_squareRootDysonHeightGraph x hη hx ht
  let d := a/4
  let r := d/24
  have hd : 0 < d := by dsimp [d]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hrD : 24 * r ≤ d := by dsimp [r]; linarith
  obtain ⟨K,hK,hCut⟩ := exists_abs_deriv_dysonSteepCutoff_le hr
  let p := -dysonSquareRootCutoff - δ/2
  let q := δ/2
  let V := Real.sqrt t
  let W := q-p+2*V
  let M := 2*V+(q-p)^2/H
  let L := W + ((K * (V + Real.sqrt 3 * W) + Real.sqrt 3) * W + M)
  have hp : p < 0 := by dsimp [p]; linarith [dysonSquareRootCutoff_pos]
  have hpq : p < q := by dsimp [p,q]; linarith [dysonSquareRootCutoff_pos]
  have hV : 0 < V := Real.sqrt_pos.mpr ht
  have hW : 0 < W := by dsimp only [W]; linarith
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  refine ⟨r,hr,d,hd,W,hW,L,hL,hrD,?_⟩
  have hNear := eventually_squareRootDysonInitial_lt hη hx (show 0 < a/4 by positivity)
  filter_upwards [hGraph,hNear,hb.eventually (Ioi_mem_nhds (show a/2 < a by linarith))]
    with j hGraph hNear hbNear
  let N := criticalCount (m j)
  let T := t / N
  let z (i : Fin (m j + 1)) := x j i / N
  have hN : 0 < N := criticalCount_pos _
  have hT : 0 < T := div_pos ht hN
  rcases hGraph with ⟨a₀,b₀,v,hap,hqb,hz,hMassL,hMassR,hv,hva,hvb,hEq,hHeight⟩
  have hz' (i : Fin (m j + 1)) : z i ∈ Icc p q := ⟨(hz i).1.le,(hz i).2.le⟩
  have hRight : b₀ = b j := by
    apply (strictAntiOn_finiteDysonReciprocalMoment z (k := 2) (by decide)).injOn
      (fun i => (hz i).2.trans hqb) (hSaddle j).1
    change finiteDysonReciprocalMoment z b₀ 2 = finiteDysonReciprocalMoment z (b j) 2
    exact hMassR.trans ((inv_div t N).trans (hSaddle j).2.symm)
  subst b₀
  have hAB : a₀ < b j - 2*r := by
    change a/2 < b j at hbNear
    dsimp [r,d]
    linarith only [show a₀ < p from hap,hp,hbNear,ha]
  have hDist (i : Fin (m j + 1)) : d ≤ b j - z i := by
    change a/2 < b j at hbNear
    dsimp only [d,z,N]
    linarith only [hbNear,hNear i]
  have hNTime : (((m j + 1 : ℕ) : ℝ) * T) = t := by
    rw [Nat.cast_add,Nat.cast_one]
    change N * (t/N) = t
    exact mul_div_cancel₀ t hN.ne'
  have hWidth := dysonSaddles_width_le hT hap hqb hz' hMassL hMassR
  rw [hNTime] at hWidth
  have hHeights (s : ℝ) (hs : s ∈ Icc a₀ (b j)) : 0 ≤ v s ∧ v s ≤ V := by
    rcases hs.1.eq_or_lt with he | hlt
    · rw [← he,hva]
      exact ⟨le_rfl,hV.le⟩
    rcases hs.2.eq_or_lt with he | hrt
    · rw [he,hvb]
      exact ⟨le_rfl,hV.le⟩
    have hpos := (hEq s ⟨hlt,hrt⟩).1
    have hsq := dysonHeightMass_height_sq_le hT hpos (hEq s ⟨hlt,hrt⟩).2
    rw [hNTime] at hsq
    exact ⟨hpos.le,(Real.sqrt_sq hpos.le).symm.le.trans (Real.sqrt_le_sqrt hsq)⟩
  have hDerInt := intervalIntegrable_dysonHeightGraphVelocity z hap hpq.le hqb hz' hv hEq
  have hDerBound := integral_abs_dysonHeightGraphVelocity_le z hT hH hap hpq.le hqb hz' hv
    hva hvb hEq (fun s hs => (hHeight s hs).le)
  rw [hNTime] at hDerBound
  obtain ⟨Γ,hPU,hPL,hVU,hVL⟩ :=
    exists_dysonSteepContour hap hpq.le hqb hr hAB.le hz' hv hva hEq
  have hab : a₀ ≤ b j := (hap.le.trans hpq.le).trans hqb.le
  have hLU : (∫ s in a₀..b j, ‖Γ.upper.velocity s‖) ≤ L :=
    integral_norm_dysonSteepArcVelocity_le hab hWidth hK (hCut (b j)) hv hHeights
      hDerInt hDerBound Γ.upper (σ := 1) (abs_one) (by simpa only [one_mul] using hVU)
  have hLL : (∫ s in a₀..b j, ‖Γ.lower.velocity s‖) ≤ L :=
    integral_norm_dysonSteepArcVelocity_le hab hWidth hK (hCut (b j)) hv hHeights
      hDerInt hDerBound Γ.lower (σ := -1) (by norm_num)
      (by simpa only [neg_one_mul,Complex.ofReal_neg,mul_neg,← sub_eq_add_neg] using hVL)
  exact ⟨⟨a₀,v,Γ,hAB,fun i => ⟨hap.trans (hz i).1,(hz i).2.trans hqb⟩,hDist,
    hv,hvb,hEq,hWidth,hPL,hPU,hVL,hVU,hLL,hLU⟩⟩

end

end AggarwalHuang
