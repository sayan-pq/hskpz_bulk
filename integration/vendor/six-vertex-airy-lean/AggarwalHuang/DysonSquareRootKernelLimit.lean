import AggarwalHuang.DysonSquareRootContourGeometry
import AggarwalHuang.DysonContourLimit
import AggarwalHuang.DysonOuterPhaseBound

/-!
# Soft-edge kernel limit for deformed Dyson motion with square-root data
-/

namespace AggarwalHuang

open Complex Filter MeasureTheory Set SixVertexJams.Airy
open scoped Topology ComplexConjugate

noncomputable section

theorem norm_dysonContourRemainder_le_of_phase {m : ℕ} {z : Fin (m+1) → ℝ}
    {t b r d W L A : ℝ} (ht : 0 < t) (hr : 0 < r) (hd : 0 < d) (hSmall : 24*r ≤ d)
    (G : DysonSteepContourData z (t/criticalCount m) b r d W L)
    (hMass : finiteDysonReciprocalMoment z b 2 = criticalCount m/t)
    (hMoment : A ≤ finiteDysonReciprocalMoment z b 3 / criticalCount m)
    (u τ : ℝ) {u₀ : ℝ} (hu₀ : u₀ ≤ u)
    (hScale : |u₀| * W * dysonSaddleStep m ^ 2 ≤ A * r ^ 3) :
    let T := t/criticalCount m
    let h := dysonSaddleStep m
    let E := b+T*finiteDysonReciprocalMoment z b 1
    let Φ := dysonCenteredPhase z T (E+T/h*u) b h
    ‖dysonContourRemainder G.contour r h Φ (1+I*(τ:ℂ))‖ ≤
      (2*L)*(Real.exp (-(A*r^3)*criticalCount m)/h) := by
  intro T h E Φ
  let U : ℂ := 1+I*(τ:ℂ)
  have hU : U.re = 1 := by simp [U, Complex.add_re, Complex.mul_re]
  have hh : 0 < h := dysonSaddleStep_pos m
  have hA : G.left ≤ b - r := by linarith [G.left_lt]
  have hSub : Icc G.left (b-r) ⊆ Icc G.left b :=
    Icc_subset_Icc_right (sub_le_self _ hr.le)
  have hLower (s : ℝ) (hs : s ∈ Icc G.left (b-r)) :
      A*r^3*criticalCount m ≤
        (Φ ((G.contour.lower.path s-(b:ℂ))/(h:ℂ))).re := by
    rw [G.lower_path]
    simpa only [neg_one_mul,ofReal_neg,mul_neg,← sub_eq_add_neg] using
      dysonInnerPhase_farArc_lower ht hd G.particle_inside G.particle_distance hMass
        hr hSmall G.left_lt G.height_continuous G.height_right G.height_mass G.width_le
        hMoment hs u (-1) (Or.inr rfl) hu₀ hScale
  have hUpper (s : ℝ) (hs : s ∈ Icc G.left (b-r)) :
      A*r^3*criticalCount m ≤
        (Φ ((G.contour.upper.path s-(b:ℂ))/(h:ℂ))).re := by
    rw [G.upper_path]
    simpa only [one_mul] using
      dysonInnerPhase_farArc_lower ht hd G.particle_inside G.particle_distance hMass
        hr hSmall G.left_lt G.height_continuous G.height_right G.height_mass G.width_le
        hMoment hs u 1 (Or.inl rfl) hu₀ hScale
  have h (γ : DysonContourArc G.left b)
      (hRe : ∀ s ∈ Icc G.left b, (γ.path s).re ≤ b)
      (hPhase : ∀ s ∈ Icc G.left (b-r), A*r^3*criticalCount m ≤
        (Φ ((γ.path s-(b:ℂ))/(dysonSaddleStep m:ℂ))).re)
      (hLength : (∫ s in G.left..b, ‖γ.velocity s‖) ≤ L) :
      ‖dysonFarArcIntegral γ r (dysonSaddleStep m) Φ U‖ ≤
        (Real.exp (-(A*r^3)*criticalCount m)/dysonSaddleStep m)*L := by
    have hBound := norm_dysonFarArcIntegral_le hA (sub_le_self b hr.le) hh γ
      (fun s hs => hRe s (hSub hs)) Φ U hU hPhase
    rw [← neg_mul] at hBound
    simpa only [dysonFarArcIntegral,dysonContourIntegrand,← mul_div_assoc] using
      hBound.trans (mul_le_mul_of_nonneg_left
        (integral_norm_dysonSteepArcVelocity_initial_le hA hr.le γ hLength) (by positivity))
  have hL := h G.contour.lower G.contour.lower_re_le hLower G.lower_length
  have hR := h G.contour.upper G.contour.upper_re_le hUpper G.upper_length
  unfold dysonContourRemainder
  exact (norm_sub_le _ _).trans ((add_le_add hL hR).trans_eq (by ring))

theorem tendsto_dysonScaledCenteredKernel_squareRoot
    {m : ℕ → ℕ} {η : ℕ → ℝ} {x : ∀ j, Fin (m j + 1) → ℝ}
    (hm : Tendsto m atTop atTop) (hη : Tendsto η atTop (𝓝 0))
    (hx : ∀ j, HasSquareRootDysonEmpirical (η j) (x j)) (hxMono : ∀ j, StrictMono (x j))
    {t a : ℝ} (ht : 0 < t) (ha : 0 < a) (hRoot : squareRootDysonReciprocalMoment a 2 = t⁻¹)
    (b : ℕ → ℝ)
    (hSaddle : ∀ j, (∀ i, x j i / criticalCount (m j) < b j) ∧
      finiteDysonReciprocalMoment (fun i => x j i / criticalCount (m j)) (b j) 2 =
        criticalCount (m j) / t)
    (u v : ℝ) :
    let ell := (squareRootDysonReciprocalMoment a 3) ^ (1/3:ℝ)
    Tendsto (fun j =>
      let N := criticalCount (m j)
      let T := t/N
      let h := dysonSaddleStep (m j)
      let z (i : Fin (m j+1)) := x j i/N
      let E := b j+T*finiteDysonReciprocalMoment z (b j) 1
      dysonScaledCenteredKernel z T (b j) E h u v) atTop
      (𝓝 ((ell⁻¹*extendedKernel 0 (u/ell) 0 (v/ell):ℝ):ℂ)) := by
  classical
  intro ell
  let N (j : ℕ) := criticalCount (m j)
  let T (j : ℕ) := t/N j
  let h (j : ℕ) := dysonSaddleStep (m j)
  let z (j : ℕ) (i : Fin (m j+1)) := x j i/N j
  let E (j : ℕ) := b j+T j*finiteDysonReciprocalMoment (z j) (b j) 1
  let phase (y : ℝ) (j : ℕ) := dysonCenteredPhase (z j) (T j) (E j+T j/h j*y) (b j) (h j)
  let Wline (τ : ℝ) : ℂ := 1+I*(τ:ℂ)
  let A := squareRootDysonReciprocalMoment a 3
  let A₀ := A/2
  have hA : 0 < A := squareRootDysonReciprocalMoment_pos ha 3
  have hA₀ : 0 < A₀ := half_pos hA
  have hell : 0 < ell := Real.rpow_pos_of_pos hA _
  have hEll : ell^3 = A := by
    change (A^(1/3:ℝ))^3 = A
    rw [← Real.rpow_natCast,← Real.rpow_mul hA.le]
    norm_num
  have hB := tendsto_finiteDysonSaddle hη hx ht ha hRoot b hSaddle
  have hh (j : ℕ) : 0 < h j := dysonSaddleStep_pos _
  have hT (j : ℕ) : 0 < T j := div_pos ht (criticalCount_pos _)
  have hH : Tendsto h atTop (𝓝 0) := tendsto_dysonSaddleStep hm
  have hPhaseMeas (y : ℝ) (j : ℕ) : Measurable (phase y j) :=
    measurable_dysonCenteredPhase _ _ _ _ _
  have hWM : Measurable Wline := by unfold Wline; fun_prop
  have hWR (τ : ℝ) : (Wline τ).re = 1 := by simp [Wline, Complex.add_re, Complex.mul_re]
  have hPhaseLimit (y : ℝ) (w : ℂ) :
      Tendsto (fun j => phase y j w) atTop (𝓝 (dysonCubicPhase (ell^3) y w)) := by
    rw [hEll]
    simpa only [phase,dysonCenteredPhase,dysonCubicPhase,T,h,N,E,z,dysonSaddleStep_time_div]
      using tendsto_finiteDysonPhase_centered hm hη hx ht ha hB (fun j => (hSaddle j).2) y w
  obtain ⟨C,c,hc,hOuter⟩ := eventually_dysonOuterPhase_gaussian hm hη hx ht ha hB
    (fun j => (hSaddle j).2)
  have hOut : ∀ᶠ j in atTop, ∀ τ,
      (phase u j (Wline τ)).re ≤ C-u-c*τ^2 := by
    filter_upwards [hOuter] with j hj τ
    simpa only [phase,dysonCenteredPhase,T,h,N,E,z,Wline,dysonSaddleStep_time_div] using hj u τ
  obtain ⟨r,hr,d,hd,W,hW,L,hL,hSmall,hGeo⟩ :=
    eventually_nonempty_dysonSteepContourData hη hx ht ha hB hSaddle
  let P (j : ℕ) := DysonSteepContourData (z j) (T j) (b j) r d W L
  have hGeo' : ∀ᶠ j in atTop, Nonempty (P j) := hGeo
  let rem (j : ℕ) (τ : ℝ) : ℂ := if hp : Nonempty (P j) then
    dysonContourRemainder hp.some.contour r (h j) (phase v j) (Wline τ)
    else 0
  have hRemMeas (j : ℕ) : Measurable (rem j) := by
    by_cases hJ : Nonempty (P j)
    · let G := hJ.some
      have hLeft : G.left ≤ b j-r := by linarith [G.left_lt]
      have hL := (measurable_dysonFarArcIntegral (h := h j) hLeft hr.le
        G.contour.lower (hPhaseMeas v j)).comp hWM
      have hU := (measurable_dysonFarArcIntegral (h := h j) hLeft hr.le
        G.contour.upper (hPhaseMeas v j)).comp hWM
      simp only [rem, dif_pos hJ, dysonContourRemainder]
      exact hL.sub hU
    · simp only [rem,dif_neg hJ,measurable_const]
  have hMoment : ∀ᶠ j in atTop, A₀ ≤ finiteDysonReciprocalMoment (z j) (b j) 3 / N j :=
    ((tendsto_finiteDysonReciprocalMoment_at_saddle hη hx ha hB (k := 3) (by decide)).eventually
      (Ioi_mem_nhds (show A₀ < A by dsimp only [A₀]; linarith))).mono fun _ hj => hj.le
  have hIn : ∀ᶠ j in atTop, ∀ s ∈ Ioc (0:ℝ) (r/h j),
      A₀*s^3+v*s ≤ (phase v j (-(airyUpperRaySlope*(s:ℂ)))).re ∧
      A₀*s^3+v*s ≤ (phase v j (-(conj airyUpperRaySlope*(s:ℂ)))).re := by
    filter_upwards [hGeo',hMoment] with j hj hjMom s hs
    let G := hj.some
    have hCoef : A₀ ≤ 2*(finiteDysonReciprocalMoment (z j) (b j) 3/N j) := by
      linarith only [hjMom,hA₀]
    have hLower := add_le_add_left (mul_le_mul_of_nonneg_right hCoef (pow_nonneg hs.1.le 3)) (v*s)
    refine ⟨hLower.trans ?_,hLower.trans ?_⟩
    · simpa only [phase,airyUpperRaySlope,neg_one_mul,ofReal_neg,mul_neg,sub_neg_eq_add] using
        dysonInnerPhase_nearRay_lower ht hd G.particle_inside G.particle_distance (hSaddle j).2
          hr hSmall G.left_lt G.height_continuous G.height_right G.height_mass hs v (-1) (Or.inr rfl)
    · simpa only [phase,airyUpperRaySlope,one_mul,map_add,map_one,map_mul,conj_I,conj_ofReal,
        neg_mul,← sub_eq_add_neg] using
        dysonInnerPhase_nearRay_lower ht hd G.particle_inside G.particle_distance (hSaddle j).2
          hr hSmall G.left_lt G.height_continuous G.height_right G.height_mass hs v 1 (Or.inl rfl)
  let bound (j : ℕ) := (2*L)*(Real.exp (-(A₀*r^3)*N j)/h j)
  have hBoundLim : Tendsto bound atTop (𝓝 0) := by
    simpa only [bound,N,h,mul_zero] using
      (tendsto_dysonFarArcPrefactor_zero hm (mul_pos hA₀ (pow_pos hr 3))).const_mul (2*L)
  have hRem : ∀ᶠ j in atTop, ∀ τ, ‖rem j τ‖ ≤ bound j := by
    have hScale : ∀ᶠ j in atTop, |v| * W*h j^2 ≤ A₀*r^3 := by
      have hLim : Tendsto (fun j => |v| * W*h j^2) atTop (𝓝 0) := by
        simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using (hH.pow 2).const_mul (|v| * W)
      exact (hLim.eventually_lt_const (mul_pos hA₀ (pow_pos hr 3))).mono fun _ hj => hj.le
    filter_upwards [hGeo',hMoment,hScale] with j hj hjMom hjScale τ
    rw [show rem j τ = dysonContourRemainder hj.some.contour r (h j) (phase v j) (Wline τ) by
      simp only [rem,dif_pos hj]]
    exact norm_dysonContourRemainder_le_of_phase ht hr hd hSmall hj.some (hSaddle j).2
      hjMom v τ le_rfl hjScale
  have hRemLim (τ : ℝ) : Tendsto (fun j => rem j τ) atTop (𝓝 0) :=
    squeeze_zero_norm' (hRem.mono fun _ hj => hj τ) hBoundLim
  have hRemOne : ∀ᶠ j in atTop, ∀ τ, ‖rem j τ‖ ≤ 1 := by
    filter_upwards [hRem,hBoundLim.eventually_lt_const zero_lt_one] with j hj hb τ
    exact (hj τ).trans hb.le
  have hKernel := tendsto_dysonContourIntegral hh hH hr hell hA₀ hc C u v
    (phase u) (phase v) rem (hPhaseMeas u) (hPhaseMeas v) hRemMeas
    (hPhaseLimit u) (hPhaseLimit v) hOut hIn hRemLim hRemOne
  apply hKernel.congr'
  filter_upwards [hGeo'] with j hj
  let G := hj.some
  have hSplit : G.left ≤ b j-r := by linarith [G.left_lt]
  have hAB : G.left < b j := by linarith [G.left_lt]
  have hMono : StrictMono (z j) := fun i k hik =>
    div_lt_div_of_pos_right (hxMono j hik) (criticalCount_pos _)
  change _ = dysonScaledCenteredKernel (z j) (T j) (b j) (E j) (h j) u v
  rw [dysonScaledCenteredKernel_eq_contour hAB G.contour (hT j) (hh j) hMono
    G.particle_inside (E j) u v]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro τ
  have hSplitEq := dysonSteepContour_eq_rays_add_remainder hr (hh j) hSplit G.contour
    G.particle_inside G.height (dysonHeightGraphVelocity (z j) G.height) G.lower_path
    G.upper_path G.lower_velocity G.upper_velocity (T j) (E j+T j/h j*v) (Wline τ) (hWR τ)
  change Complex.exp (phase u j (Wline τ)) *
    (dysonLocalRayIntegral r (h j) (phase v j) airyUpperRaySlope (Wline τ) -
      dysonLocalRayIntegral r (h j) (phase v j) (conj airyUpperRaySlope) (Wline τ) + rem j τ) =
    G.contour.integral (fun q => Complex.exp (phase u j (Wline τ) -
      phase v j ((q-(b j:ℂ))/(h j:ℂ))) / ((b j:ℂ)+(h j:ℂ)*Wline τ-q))
  rw [show rem j τ = dysonContourRemainder G.contour r (h j) (phase v j) (Wline τ) by
    simp only [rem,dif_pos hj,G]]
  change G.contour.integral (dysonContourIntegrand (b j) (h j) (phase v j) (Wline τ)) =
    dysonLocalRayIntegral r (h j) (phase v j) airyUpperRaySlope (Wline τ) -
    dysonLocalRayIntegral r (h j) (phase v j) (conj airyUpperRaySlope) (Wline τ) +
    dysonContourRemainder G.contour r (h j) (phase v j) (Wline τ) at hSplitEq
  rw [← hSplitEq, ← G.contour.integral_const_mul]
  simp only [dysonContourIntegrand,Complex.exp_sub,Complex.exp_neg,div_eq_mul_inv,mul_assoc]

end

end AggarwalHuang
