module

public import HalfSpaceKPZ.Probability.SHEChainIncrements
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Single-leg estimates for spatial and temporal SHE increments -/

noncomputable section

public section

open scoped NNReal

namespace HalfSpaceKPZ

/-- A bound on the last leg of the ordered heat chain for two terminal endpoints. -/
@[expose] def TerminalIncrementBound (p : ℝ → ℝ → ℝ → ℝ) (T C q : ℝ) (b c : SpaceTime) : Prop :=
  ∀ a : SpaceTime, b.2-a.2 ≤ T → c.2-a.2 ≤ T → ∀ z : Fin 0 → SpaceTime,
    |cutKernelChain p 0 a c z - cutKernelChain p 0 a b z| ≤
      C * (weightedChainProfile q 0 a b z + weightedChainProfile q 0 a c z)

private theorem weightedChainProfile_zero_pos {a b : SpaceTime} (h : a.2 < b.2)
    (q : ℝ) (z : Fin 0 → SpaceTime) :
    weightedChainProfile q 0 a b z = (b.2-a.2)^q * scaledFullChainKernel 4 (b.2-a.2) a.1 b.1 := by
  rw [weightedChainProfile, cutKernelChain_eq _ h, kernelChain]
  exact congrArg (· * scaledFullChainKernel 4 (b.2-a.2) a.1 b.1) (gapPower_eq q (sub_pos.mpr h))

private theorem weightedChainProfile_zero_nonpos {a b : SpaceTime} (h : ¬ a.2 < b.2)
    (q : ℝ) (z : Fin 0 → SpaceTime) : weightedChainProfile q 0 a b z = 0 := by
  simp only [weightedChainProfile, cutKernelChain, ite_eq_right h, mul_zero]

/-- Convert spatial Gaussian increments at positive times into a bound on
the last leg, allowing the starting point of that leg to lie after its end. -/
theorem terminalIncrementBound_space {p : ℝ → ℝ → ℝ → ℝ} {θ T M y v t : ℝ}
    (hK : ∀ d x, 0 < d → d ≤ T →
      |p d x v - p d x y| ≤ M * (|v-y|/√d)^θ *
        (scaledFullChainKernel 4 d x y + scaledFullChainKernel 4 d x v)) :
    TerminalIncrementBound p T (M * |v-y|^θ) (-θ/2) (y,t) (v,t) := by
  intro a ha _ z
  by_cases ht : a.2 < t
  · rw [cutKernelChain_eq _ ht, cutKernelChain_eq _ ht, kernelChain, kernelChain,
      weightedChainProfile_zero_pos ht, weightedChainProfile_zero_pos ht]
    have hd : 0 < t-a.2 := sub_pos.mpr ht
    have hs := hK (t-a.2) a.1 hd ha
    have hR : (|v-y|/√(t-a.2))^θ = |v-y|^θ * (t-a.2)^(-θ/2) := by
      rw [Real.div_rpow (abs_nonneg _) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hd.le, div_eq_mul_inv, ← Real.rpow_neg hd.le]
      congr 2
      ring
    rw [hR] at hs
    refine hs.trans_eq ?_
    dsimp only [Prod.fst, Prod.snd]
    ring
  · simp only [cutKernelChain, ite_eq_right ht, weightedChainProfile_zero_nonpos (b := (y,t)) ht,
      weightedChainProfile_zero_nonpos (b := (v,t)) ht, sub_self,
      abs_zero, add_zero, mul_zero, le_refl]

private theorem rpow_neg_le_mul_rpow_neg_of_le_mul {θ κ d u : ℝ} (hθ : 0 ≤ θ)
    (hκ : 0 < κ) (hd : 0 < d) (hu : 0 < u) (h : u ≤ κ*d) :
    d ^ (-θ) ≤ κ^θ * u^(-θ) := by
  have hpow := Real.rpow_le_rpow_of_nonpos hu h (neg_nonpos.mpr hθ)
  rw [Real.mul_rpow hκ.le hd.le, Real.rpow_neg hκ.le] at hpow
  exact ((div_le_iff₀ (Real.rpow_pos_of_pos hκ _)).mp
    (by simpa only [inv_mul_eq_div] using hpow)).trans_eq (mul_comm _ _)

private theorem one_le_rpow_mul_rpow_neg_of_le_mul {θ κ d δ : ℝ} (hθ : 0 ≤ θ)
    (hκ : 0 < κ) (hd : 0 < d) (hδ : 0 < δ) (h : d ≤ κ*δ) :
    1 ≤ (κ^θ * δ^θ) * d^(-θ) := by
  have hpow := mul_le_mul_of_nonneg_left
    (rpow_neg_le_mul_rpow_neg_of_le_mul hθ hκ hδ hd h) (Real.rpow_nonneg hδ.le θ)
  rw [Real.rpow_neg hδ.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hδ _).ne'] at hpow
  exact hpow.trans_eq (by rw [← mul_assoc, mul_comm (δ^θ) (κ^θ)])

private theorem terminalHeatProfile_ge {p : ℝ → ℝ → ℝ → ℝ} {T d x y : ℝ}
    (h : GaussianKernelBound p T) (hd : 0 < d) (hT : d ≤ T) :
    p d x y ≤ (2*h.constant) * scaledFullChainKernel 4 d x y :=
  (h.le_mul_full d x y hd hT).trans ((mul_le_mul_of_nonneg_left
    (fullChainKernel_le_two_mul_scaledFullChainKernel_four hd x y) h.constant_nonneg).trans_eq (by ring))

/-- Temporal increments with both time-gap weights and the indicator for a
positive duration. This includes the newly available final leg. -/
theorem terminalIncrementBound_time {p : ℝ → ℝ → ℝ → ℝ} {T M θ y t u : ℝ}
    (h : GaussianKernelBound p T) (hθ : 0 ≤ θ) (htu : t ≤ u)
    (hK : ∀ d e x, 0 < d → d ≤ e → e ≤ T →
      |p e x y - p d x y| ≤ M * ((e-d)/d)^θ *
        (scaledFullChainKernel 4 d x y + scaledFullChainKernel 4 e x y)) :
    TerminalIncrementBound p T ((2:ℝ)^θ * max M (2*h.constant) * (u-t)^θ) (-θ) (y,t) (y,u) := by
  intro a htT huT z
  let d := t-a.2
  let e := u-a.2
  let δ := u-t
  let C := max M (2*h.constant)
  let H (v : ℝ) := scaledFullChainKernel 4 v a.1 y
  have hC : 0 ≤ C := (mul_nonneg (by norm_num) h.constant_nonneg).trans (le_max_right ..)
  have hδ : 0 ≤ δ := sub_nonneg.mpr htu
  have heqd : e-d = δ := by dsimp only [e,d,δ]; ring
  have hde : d ≤ e := sub_le_sub_right htu _
  have hH (v : ℝ) : 0 ≤ H v := heatKernel_nonneg _ _
  have hnew (v : ℝ) (hv : 0 < v) (hT : v ≤ T) (hcap : v ≤ 2*δ) (hδ' : 0 < δ) :
      p v a.1 y ≤ ((2:ℝ)^θ * C * δ^θ) * (v^(-θ) * H v) := by
    have hpow := one_le_rpow_mul_rpow_neg_of_le_mul hθ (by norm_num : (0:ℝ)<2) hv hδ' hcap
    calc
      _ ≤ (2*h.constant) * H v := terminalHeatProfile_ge h hv hT
      _ ≤ C * H v := mul_le_mul_of_nonneg_right (le_max_right ..) (hH _)
      _ ≤ ((2^θ * δ^θ) * v^(-θ)) * (C * H v) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow (mul_nonneg hC (hH _))
      _ = _ := by ring
  by_cases ht : a.2 < t
  · have hu := ht.trans_le htu
    have hd : 0 < d := sub_pos.mpr ht
    have he : 0 < e := sub_pos.mpr hu
    rw [cutKernelChain_eq _ hu, cutKernelChain_eq _ ht, kernelChain, kernelChain,
      weightedChainProfile_zero_pos ht, weightedChainProfile_zero_pos hu]
    change |p e a.1 y - p d a.1 y| ≤ (2^θ * C * δ^θ) * (d^(-θ) * H d + e^(-θ) * H e)
    by_cases hsmall : e ≤ 2*d
    · have hk := hK d e a.1 hd hde huT
      rw [heqd, Real.div_rpow hδ hd.le, div_eq_mul_inv, ← Real.rpow_neg hd.le] at hk
      have hp := rpow_neg_le_mul_rpow_neg_of_le_mul hθ (by norm_num : (0:ℝ)<2) hd he hsmall
      have htwo : 1 ≤ (2:ℝ)^θ := Real.one_le_rpow (by norm_num) hθ
      calc
        _ ≤ (C * δ^θ) * (d^(-θ) * H d + d^(-θ) * H e) := by
          refine hk.trans ?_
          rw [← mul_add, ← mul_assoc M (δ^θ) (d^(-θ))]
          change M * δ^θ * d^(-θ) * (H d + H e) ≤ C * δ^θ * (d^(-θ) * (H d + H e))
          rw [mul_assoc (M * δ^θ)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg hδ _))
            (mul_nonneg (Real.rpow_nonneg hd.le _) (add_nonneg (hH _) (hH _)))
        _ ≤ (C * δ^θ) * (2^θ * (d^(-θ) * H d + e^(-θ) * H e)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [mul_add, ← mul_assoc, ← mul_assoc]
          exact add_le_add
            (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Real.rpow_nonneg hd.le _) htwo) (hH _))
            (mul_le_mul_of_nonneg_right hp (hH _))
        _ = _ := by ring
    · have hlarge := lt_of_not_ge hsmall
      have hδ' : 0 < δ := by linarith only [heqd,hlarge,hd]
      have hD : d ≤ 2*δ := by linarith only [heqd,hlarge,hd]
      have hE : e ≤ 2*δ := by linarith only [heqd,hlarge]
      calc
        _ ≤ p e a.1 y + p d a.1 y := by
          simpa only [abs_of_nonneg (h.nonneg e a.1 y he), abs_of_nonneg (h.nonneg d a.1 y hd)] using abs_sub (p e a.1 y) (p d a.1 y)
        _ ≤ _ := (add_le_add (hnew e he huT hE hδ') (hnew d hd htT hD hδ')).trans_eq (by ring)
  · by_cases hu : a.2 < u
    · have he : 0 < e := sub_pos.mpr hu
      have hd : d ≤ 0 := sub_nonpos.mpr (le_of_not_gt ht)
      rw [cutKernelChain_eq _ hu, show cutKernelChain p 0 a (y,t) z = 0 from ite_eq_right ht, kernelChain,
        weightedChainProfile_zero_nonpos ht, weightedChainProfile_zero_pos hu, zero_add, sub_zero,
        abs_of_nonneg (h.nonneg e a.1 y he)]
      exact hnew e he huT (by linarith only [heqd,hδ,hd]) (by linarith only [heqd,he,hd])
    · simp only [cutKernelChain, ite_eq_right ht, ite_eq_right hu,
        weightedChainProfile_zero_nonpos (b := (y,t)) ht,
        weightedChainProfile_zero_nonpos (b := (y,u)) hu, sub_self, abs_zero, add_zero, mul_zero, le_refl]

/-- Spatial last-leg increments for the full-line Gaussian. -/
theorem terminalIncrementBound_full_space {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (T y v t : ℝ) :
    TerminalIncrementBound fullChainKernel T ((2 * Real.exp 1) * |v-y|^θ) (-θ/2) (y,t) (v,t) := by
  apply terminalIncrementBound_space
  intro d x hd _
  simpa only [fullChainKernel, scaledFullChainKernel, Real.coe_toNNReal _ hd.le, sub_sub_sub_cancel_right] using
    abs_heatKernel_sub_le (Real.toNNReal_pos.mpr hd) hθ hθ₁ (y-x) (v-x)

/-- Temporal last-leg increments for the full-line Gaussian. -/
theorem terminalIncrementBound_full_time {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (T y : ℝ) {t u : ℝ} (htu : t ≤ u) :
    TerminalIncrementBound fullChainKernel T ((2:ℝ)^θ * 6 * (u-t)^θ) (-θ) (y,t) (y,u) := by
  have h : max (6:ℝ) (2 * (fullSHEKernelBound T).constant) = 6 := by
    show max (6:ℝ) (2 * 1) = 6
    norm_num
  rw [← h]
  apply terminalIncrementBound_time (fullSHEKernelBound T) hθ htu
  intro d e x hd hde _
  simpa only [fullChainKernel, scaledFullChainKernel, Real.coe_toNNReal _ hd.le,
    Real.coe_toNNReal _ (hd.trans_le hde).le] using
    abs_heatKernel_time_sub_le (Real.toNNReal_pos.mpr hd) (Real.toNNReal_le_toNNReal hde) hθ hθ₁ (y-x)

private theorem terminalIncrementBound_halfLine_space {p : ℝ≥0 → ℝ≥0 → ℝ≥0 → ℝ}
    {θ T M t : ℝ} (hM : 0 ≤ M) (y v : ℝ≥0)
    (hK : ∀ d x : ℝ≥0, 0 < d → (d : ℝ) ≤ T →
      |p d x v - p d x y| ≤ M * (|(v:ℝ)-y|/√(d:ℝ))^θ *
        (heatKernel (4*d) ((y:ℝ)-x) + heatKernel (4*d) ((v:ℝ)-x))) :
    TerminalIncrementBound (halfLineChainKernel p) T (M * |(v:ℝ)-y|^θ) (-θ/2) ((y:ℝ),t) ((v:ℝ),t) := by
  apply terminalIncrementBound_space
  intro d x hd hT
  by_cases hx : 0 ≤ x
  · simpa only [halfLineChainKernel, hx, NNReal.coe_nonneg, and_self, ite_true, Real.toNNReal_coe,
      Real.coe_toNNReal _ hx, Real.coe_toNNReal _ hd.le, scaledFullChainKernel] using
      hK d.toNNReal x.toNNReal (Real.toNNReal_pos.mpr hd) (by simpa only [Real.coe_toNNReal _ hd.le] using hT)
  · simp only [halfLineChainKernel, hx, false_and, ite_false, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg hM (Real.rpow_nonneg (by positivity) _))
      (add_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _))

private theorem terminalIncrementBound_halfLine_time {p : ℝ≥0 → ℝ≥0 → ℝ≥0 → ℝ} {T θ M t u : ℝ}
    (h : GaussianKernelBound (halfLineChainKernel p) T) (hθ : 0 ≤ θ) (hM : 0 ≤ M) (htu : t ≤ u) (y : ℝ≥0)
    (hK : ∀ d e x : ℝ≥0, 0 < d → d ≤ e → (e:ℝ) ≤ T →
      |p e x y - p d x y| ≤ M * (((e:ℝ)-d)/(d:ℝ))^θ *
        (heatKernel (4*d) ((y:ℝ)-x) + heatKernel (4*e) ((y:ℝ)-x))) :
    TerminalIncrementBound (halfLineChainKernel p) T ((2:ℝ)^θ * max M (2*h.constant) * (u-t)^θ)
      (-θ) ((y:ℝ),t) ((y:ℝ),u) := by
  apply terminalIncrementBound_time h hθ htu
  intro d e x hd hde heT
  have he := hd.trans_le hde
  by_cases hx : 0 ≤ x
  · simpa only [halfLineChainKernel, hx, NNReal.coe_nonneg, and_self, ite_true, Real.toNNReal_coe,
      Real.coe_toNNReal _ hx, Real.coe_toNNReal _ hd.le, Real.coe_toNNReal _ he.le, scaledFullChainKernel] using
      hK d.toNNReal e.toNNReal x.toNNReal (Real.toNNReal_pos.mpr hd) (Real.toNNReal_le_toNNReal hde)
        (by simpa only [Real.coe_toNNReal _ he.le] using heT)
  · simp only [halfLineChainKernel, hx, false_and, ite_false, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg hM (Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hde) hd.le) _))
      (add_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _))

/-- Spatial last-leg increments for Dirichlet boundary conditions. -/
theorem terminalIncrementBound_dirichlet_space {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (T t : ℝ) (y v : ℝ≥0) :
    TerminalIncrementBound (halfLineChainKernel dirichletHeatKernel) T
      ((4 * Real.exp 1) * |(v:ℝ)-y|^θ) (-θ/2) ((y:ℝ),t) ((v:ℝ),t) :=
  terminalIncrementBound_halfLine_space (by positivity) y v
    (fun _ x hd _ ↦ abs_dirichletHeatKernel_sub_le hd hθ hθ₁ x y v)

/-- Temporal last-leg increments for Dirichlet boundary conditions. -/
theorem terminalIncrementBound_dirichlet_time {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (T : ℝ) (y : ℝ≥0) {t u : ℝ} (htu : t ≤ u) :
    TerminalIncrementBound (halfLineChainKernel dirichletHeatKernel) T
      ((2:ℝ)^θ * max 12 (2*(dirichletSHEKernelBound T).constant) * (u-t)^θ) (-θ) ((y:ℝ),t) ((y:ℝ),u) :=
  terminalIncrementBound_halfLine_time (dirichletSHEKernelBound T) hθ (by norm_num) htu y
    (fun _ _ x hd hde _ ↦ abs_dirichletHeatKernel_time_sub_le hd hde hθ hθ₁ x y)

/-- The Robin increment constant on a bounded time horizon. -/
def robinEndpointFactor (α T : ℝ) : ℝ :=
  2 + 2 * |α-1/2| * (Real.exp ((α-1/2)^2 * (4*T.toNNReal:ℝ≥0)) * √(Real.pi * (4*T.toNNReal:ℝ≥0)))

theorem robinEndpointFactor_nonneg (α T : ℝ) : 0 ≤ robinEndpointFactor α T := by
  unfold robinEndpointFactor
  positivity

theorem robinEndpointFactor_mono (α : ℝ) : Monotone (robinEndpointFactor α) := by
  intro t u htu
  have h : ((4*t.toNNReal : ℝ≥0):ℝ) ≤ ((4*u.toNNReal : ℝ≥0):ℝ) := by
    exact_mod_cast (mul_le_mul_of_nonneg_left (Real.toNNReal_le_toNNReal htu) (by positivity : (0:ℝ≥0) ≤ 4))
  unfold robinEndpointFactor
  gcongr

/-- Spatial last-leg increments for Robin boundary conditions. -/
theorem terminalIncrementBound_robin_space {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (α T t : ℝ) (y v : ℝ≥0) :
    TerminalIncrementBound (halfLineChainKernel (robinHeatKernel α)) T
      ((robinEndpointFactor α T * (2 * Real.exp 1)) * |(v:ℝ)-y|^θ) (-θ/2) ((y:ℝ),t) ((v:ℝ),t) := by
  apply terminalIncrementBound_halfLine_space (mul_nonneg (robinEndpointFactor_nonneg α T) (by positivity))
  intro d x hd hT
  have h := abs_robinHeatKernel_sub_le hd hθ hθ₁ α x y v
  have hEq : 2 + 2 * |α - 1 / 2| * (Real.exp ((α - 1 / 2) ^ 2 * ((4*d:ℝ≥0):ℝ)) *
        √(Real.pi * ((4*d:ℝ≥0):ℝ))) = robinEndpointFactor α d := by
    rw [robinEndpointFactor, Real.toNNReal_coe]
  rw [hEq, ← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (robinEndpointFactor_mono α hT) (by positivity)) (Real.rpow_nonneg (by positivity) _))
    (add_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _)))

/-- Temporal last-leg increments for Robin boundary conditions. -/
theorem terminalIncrementBound_robin_time {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (α T : ℝ) (y : ℝ≥0) {t u : ℝ} (htu : t ≤ u) :
    TerminalIncrementBound (halfLineChainKernel (robinHeatKernel α)) T
      ((2:ℝ)^θ * max (robinEndpointFactor α T * 6) (2*(robinSHEKernelBound α T).constant) * (u-t)^θ)
      (-θ) ((y:ℝ),t) ((y:ℝ),u) := by
  apply terminalIncrementBound_halfLine_time (robinSHEKernelBound α T) hθ
    (mul_nonneg (robinEndpointFactor_nonneg α T) (by norm_num)) htu y
  intro d e x hd hde hT
  have h := abs_robinHeatKernel_time_sub_le hd hde hθ hθ₁ α x y
  have hEq : 2 + 2 * |α - 1 / 2| * (Real.exp ((α - 1 / 2) ^ 2 * ((4*e:ℝ≥0):ℝ)) *
        √(Real.pi * ((4*e:ℝ≥0):ℝ))) = robinEndpointFactor α e := by
    rw [robinEndpointFactor, Real.toNNReal_coe]
  rw [hEq, ← mul_assoc] at h
  have hde' : (d:ℝ) ≤ e := NNReal.coe_le_coe.mpr hde
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (robinEndpointFactor_mono α hT) (by norm_num))
      (Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hde') (by positivity)) _))
    (add_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _)))

end HalfSpaceKPZ
