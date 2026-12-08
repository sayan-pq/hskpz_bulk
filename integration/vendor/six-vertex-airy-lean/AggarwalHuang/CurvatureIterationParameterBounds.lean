import AggarwalHuang.CurvatureIterationAspectRelations

/-!
# The neighboring-rectangle parameter bounds in Lemma 17.5
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

theorem curvature_parameter_inverse_power {θ L : ℝ} (hθ : 0 < θ) (hL : 0 ≤ L)
    (hProduct : θ*L^(5000:ℕ) ≤ 1) : L ≤ θ^(-(1/5000:ℝ)) := by
  have hPow : L^(5000:ℕ) ≤ θ⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hθ).mpr
    nlinarith only [hProduct]
  have h := Real.rpow_le_rpow (pow_nonneg hL _) hPow (by norm_num : (0:ℝ)≤1/5000)
  have hIdentity : (L^(5000:ℕ))^(1/5000:ℝ) = L := by
    rw [← Real.rpow_natCast_mul hL]
    norm_num
  rw [hIdentity,Real.inv_rpow hθ.le,← Real.rpow_neg hθ.le] at h
  exact h

@[irreducible] private def curvatureParameterPower : ℝ := Real.exp ((5000 : ℕ) * Real.log (4 / 3))

private theorem curvatureParameterPower_pos : 0 < curvatureParameterPower := by
  unfold curvatureParameterPower
  exact Real.exp_pos _

private theorem curvatureParameterPower_eq_pow : curvatureParameterPower = (4 / 3 : ℝ) ^ (5000 : ℕ) := by
  unfold curvatureParameterPower
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num : 0 < (4 / 3 : ℝ))]

theorem exists_curvatureIteration_parameter_bounds {c₀ C₀ : ℝ} (hc : 0 < c₀) (hC : 0 < C₀) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ᶠ n : ℕ in atTop,
      ∀ δ₀ ∈ Ioo (0:ℝ) c, (Real.log (n:ℝ))⁻¹ ≤ δ₀ →
      ∀ k : ℕ, 1 ≤ k → k ≤ curvatureIterationLast δ₀ n →
        |Real.log (curvatureIterationError c₀ C₀ δ₀ n (k-1))|^20 ≤
          4*curvatureIterationAspect δ₀ k/3 ∧
        4*curvatureIterationAspect δ₀ k/3 ≤
          (curvatureIterationError c₀ C₀ δ₀ n (k-1))^(-(1/5000:ℝ)) := by
  obtain ⟨c₁,hc₁,hc₁One,hTotal⟩ := exists_curvatureIteration_total_bound hc hC
  obtain ⟨Z₁,hZ₁,hLogBound⟩ := exists_curvature_parameter_log_bound hc hC
  let D := curvatureParameterPower
  have hDPow : D = (4 / 3 : ℝ) ^ (5000 : ℕ) := curvatureParameterPower_eq_pow
  have hD : 0 < D := curvatureParameterPower_pos
  let ε := (2*D)⁻¹
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨Z₂,hZ₂,hProductBound⟩ := exists_curvature_parameter_product_bound
    (C₀ := C₀) hc (ε := ε) hε
  let Z := max Z₁ Z₂
  have hZ : 0 < Z := zero_lt_one.trans_le (hZ₁.trans (le_max_left _ _))
  let c := min c₁ (min (1/4) Z⁻¹)
  have hcPos : 0 < c := lt_min hc₁ (lt_min (by norm_num) (inv_pos.mpr hZ))
  have hcOne : c < 1 := (min_le_left _ _).trans_lt hc₁One
  refine ⟨c,hcPos,hcOne,?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hTotal,eventually_curvatureIteration_width_lower,
    eventually_curvatureIteration_parameter_noise hε,hLog.eventually_ge_atTop 1]
    with n hTotal hWidth hNoise hLog₁
  intro δ₀ hδ hLow k hk hkLast
  have hδ₁ : δ₀ ≤ 1 := hδ.2.le.trans hcOne.le
  have hδSmall : δ₀ ≤ 1/4 := hδ.2.le.trans
    ((min_le_right c₁ (min (1/4) Z⁻¹)).trans (min_le_left (1/4) Z⁻¹))
  have hδZ : δ₀ ≤ Z⁻¹ := hδ.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hInvZ : Z ≤ δ₀⁻¹ := by simpa only [inv_inv] using inv_anti₀ hδ.1 hδZ
  have hRelations := curvatureIterationAspect_previous_bounds hδ.1 hδ₁ hk
  let z := curvatureIterationAspect δ₀ (k-1)
  let L := curvatureIterationAspect δ₀ k
  let θ := curvatureIterationError c₀ C₀ δ₀ n (k-1)
  have hz : Z ≤ z := hInvZ.trans hRelations.1
  have hL : 0 < L := Real.rpow_pos_of_pos hδ.1 _
  have hStart := hWidth hLow hδ₁ 0 (by
    simpa only [Function.comp_def, Nat.cast_zero] using mul_nonneg (by norm_num : (0:ℝ)≤2)
      (Real.rpow_nonneg (zero_le_one.trans hLog₁) (1/3:ℝ)))
  have hK : (k:ℝ) ≤ Real.sqrt (Real.log (n:ℝ)) :=
    (by exact_mod_cast hkLast : (k:ℝ) ≤ (curvatureIterationLast δ₀ n:ℝ)).trans
      (curvatureIterationLast_le_sqrt_log hδ.1 hδ₁ hStart)
  have hPrev : ((k-1:ℕ):ℝ) ≤ (Real.log (n:ℝ))^(3/4:ℝ) := by
    have hSub : ((k-1:ℕ):ℝ) ≤ (k:ℝ) := by exact_mod_cast Nat.sub_le k 1
    refine (hSub.trans hK).trans ?_
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hLog₁ (by norm_num)
  have hC₁ : δ₀ ∈ Ioo (0:ℝ) c₁ := ⟨hδ.1,hδ.2.trans_le (min_le_left _ _)⟩
  have hTotalBounds := hTotal δ₀ hC₁ hLow (k-1) hPrev
  have hθ : 0 < θ := by
    unfold θ curvatureIterationError curvatureIterationBoundaryError
    exact add_pos_of_pos_of_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hθ₁ : θ ≤ 1 := by
    have hRoot : Real.sqrt δ₀ ≤ 1 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by simpa using hδ₁⟩
    have h := hTotalBounds.1.trans hTotalBounds.2
    change θ ≤ Real.sqrt δ₀/2 at h
    linarith only [h,hRoot]
  have hLower : 5*C₀*Real.exp (-(c₀/2)*z^(1/80:ℝ)) ≤ θ :=
    le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg n) (-(13/15:ℝ)))
  have hLeft := hLogBound z ((le_max_left _ _).trans hz) θ hθ hθ₁ hLower
  have hLeft' : |Real.log θ|^20 ≤ 4*L/3 := by
    have h := mul_le_mul_of_nonneg_left hRelations.2.1 (by norm_num : (0:ℝ)≤4/3)
    change (4/3:ℝ)*z ≤ (4/3:ℝ)*L at h
    linarith only [hLeft,h]
  have hBoundary := hProductBound z ((le_max_right _ _).trans hz)
  have hLUpper : L ≤ Real.exp (Real.sqrt (Real.log (n:ℝ))) :=
    curvatureIterationAspect_upper_of_width hδ.1
      ((curvatureIterationLast_width hδ.1 hδ₁ hStart).trans
        (antitone_curvatureIterationWidth hδ.1 hδ₁ hkLast))
  have hNoiseBound := hNoise L hL.le hLUpper
  have hPow : L^(5000:ℕ) ≤ z^(10000:ℕ) := by
    have h := pow_le_pow_left₀ hL.le hRelations.2.2 5000
    simpa only [← pow_mul,show (2:ℕ)*5000=10000 by decide] using h
  have hBoundaryBound : curvatureIterationBoundaryError c₀ C₀ δ₀ (k-1)*L^(5000:ℕ) ≤ ε :=
    (mul_le_mul_of_nonneg_left hPow (by unfold curvatureIterationBoundaryError; positivity)).trans hBoundary
  have hΘProduct : θ*L^(5000:ℕ) ≤ 2*ε := by
    change (curvatureIterationBoundaryError c₀ C₀ δ₀ (k-1)+(n:ℝ)^(-(13/15:ℝ)))*L^(5000:ℕ) ≤ _
    nlinarith only [hBoundaryBound,hNoiseBound]
  have hFullProduct : θ*((4/3:ℝ)*L)^(5000:ℕ) ≤ 1 := by
    calc
      _ = D*(θ*L^(5000:ℕ)) := by rw [hDPow, mul_pow, mul_left_comm]
      _ ≤ D*(2*ε) := mul_le_mul_of_nonneg_left hΘProduct hD.le
      _ = 1 := by dsimp only [ε]; field_simp [hD.ne']
  have hRight := curvature_parameter_inverse_power hθ (by positivity : 0 ≤ (4/3:ℝ)*L) hFullProduct
  exact ⟨hLeft',by change 4*L/3 ≤ θ^(-(1/5000:ℝ)); nlinarith only [hRight]⟩

end

end AggarwalHuang
