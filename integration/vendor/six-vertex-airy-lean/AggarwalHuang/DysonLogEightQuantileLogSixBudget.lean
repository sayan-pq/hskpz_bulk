import AggarwalHuang.ClosedDysonParameterizedQuantileBand

/-! # The paper's sixth-logarithmic rank padding from eighth-logarithmic variance -/

namespace AggarwalHuang

open Filter Set

noncomputable section

theorem logSixRank_logEightVariance_exponent {C ℓ : ℝ} (hC : 0 ≤ C)
    (hℓ : 2 ≤ ℓ) (hLarge : 2*C+4 ≤ ℓ) :
    let θ := (ℓ^3)⁻¹
    2*ℓ+(θ^2*(C*ℓ^8)-θ*((⌊ℓ^6⌋₊:ℝ)+1/2-C*ℓ^2)) ≤ -ℓ^2 := by
  intro θ
  have hℓ0 : 0 < ℓ := by linarith only [hℓ]
  have hℓ1 : 1 ≤ ℓ := by linarith only [hℓ]
  have hθ0 : 0 ≤ θ := by dsimp only [θ]; positivity
  have hθ1 : θ ≤ 1 := by
    exact (inv_le_one₀ (by positivity : 0 < ℓ^3)).mpr (one_le_pow₀ hℓ1)
  have hSquare : θ^2*ℓ^8=ℓ^2 := by dsimp only [θ]; field_simp
  have hSix : θ*ℓ^6=ℓ^3 := by dsimp only [θ]; field_simp
  have hVar : θ^2*(C*ℓ^8)=C*ℓ^2 := by
    calc
      _ = C*(θ^2*ℓ^8) := by ring
      _ = _ := by rw [hSquare]
  have hMean : θ*(C*ℓ^2) ≤ C*ℓ^2 :=
    mul_le_of_le_one_left (by positivity) hθ1
  have hFloor := mul_le_mul_of_nonneg_left ((Nat.sub_one_lt_floor (ℓ^6)).le) hθ0
  have hFloor' : ℓ^3-1 ≤ θ*(⌊ℓ^6⌋₊:ℝ) := by nlinarith only [hFloor,hSix,hθ1]
  have hCube : (2*C+4)*ℓ^2 ≤ ℓ^3 := by
    calc
      _ ≤ ℓ*ℓ^2 := mul_le_mul_of_nonneg_right hLarge (sq_nonneg ℓ)
      _ = _ := by ring
  rw [hVar]
  nlinarith only [hFloor',hMean,hCube,hθ0,hℓ]

theorem eventually_dyson_logSix_rank_failure_le_of_logEight_variance {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      let ℓ := Real.log (n:ℝ)
      let θ := (ℓ^3)⁻¹
      θ ∈ Icc (0:ℝ) 1 ∧
        2*(n:ℝ)*Real.exp (θ^2*(C*ℓ^8)-θ*((⌊ℓ^6⌋₊:ℝ)+1/2-C*ℓ^2)) ≤
          Real.exp (-ℓ^2) := by
  have hLog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),hLog.eventually_ge_atTop (max 2 (2*C+4))]
    with n hn hLogn
  let ℓ := Real.log (n:ℝ)
  let θ := (ℓ^3)⁻¹
  have hℓ : 2 ≤ ℓ := (le_max_left _ _).trans hLogn
  have hLarge : 2*C+4 ≤ ℓ := (le_max_right _ _).trans hLogn
  have hℓ1 : 1 ≤ ℓ := by linarith only [hℓ]
  refine ⟨⟨by positivity,
    (inv_le_one₀ (by positivity : 0 < ℓ^3)).mpr (one_le_pow₀ hℓ1)⟩,?_⟩
  have hN0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hN2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hPrefactor : 2*(n:ℝ) ≤ Real.exp (2*ℓ) := by
    rw [show 2*ℓ=ℓ+ℓ by ring,Real.exp_add,show Real.exp ℓ=(n:ℝ) from Real.exp_log hN0]
    exact mul_le_mul_of_nonneg_right hN2 hN0.le
  calc
    _ ≤ Real.exp (2*ℓ)*Real.exp (θ^2*(C*ℓ^8)-θ*((⌊ℓ^6⌋₊:ℝ)+1/2-C*ℓ^2)) :=
      mul_le_mul_of_nonneg_right hPrefactor (Real.exp_nonneg _)
    _ = Real.exp (2*ℓ+(θ^2*(C*ℓ^8)-θ*((⌊ℓ^6⌋₊:ℝ)+1/2-C*ℓ^2))) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (logSixRank_logEightVariance_exponent hC hℓ hLarge)

end
end AggarwalHuang
