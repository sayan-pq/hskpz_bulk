module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonSpatialCells

/-! # The fixed-cut cylinder density limit on the multicut spatial cells -/

noncomputable section

public section

open Filter Finset Real
open scoped Topology NNReal

namespace HalfSpaceKPZ.Polymer

/-- Continuous cylinder density of the coalescing nonintersecting Brownian
bridge, extended by zero outside the ordered chamber. -/
@[expose] def oyGaussianCylinderDensity {m r : ℕ} (u : Fin (r+1) → ℝ) (t x : ℝ)
    (z : Fin (r+1) → Fin m → ℝ) : ℝ :=
  if ∀ j, StrictMono (z j) then
    oyGaussianEntranceDensity (u 0) (z 0) *
      (∏ j : Fin r, oyGaussianTransition (u j.succ-u j.castSucc) (z j.castSucc) (z j.succ)) *
      oyGaussianEntranceDensity (t-u (Fin.last r)) (fun i ↦ x-z (Fin.last r) i.rev) /
      oyGaussianConsecutiveNormalizer m t x
  else 0

theorem tendsto_oyPoissonSpatialGridRank_center (s z : ℝ) :
    Tendsto (fun N : ℕ ↦ ((oyPoissonSpatialGridRank N s z:ℝ)-(N:ℝ)*s)/√(N:ℝ))
      atTop (𝓝 z) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) ?_
    (tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  rw [Real.norm_eq_abs,abs_sub_comm]
  exact abs_sub_oyPoissonSpatialGridRank_center_le hN s z

theorem tendsto_oyPoissonSpatialGridRank_div (s z : ℝ) :
    Tendsto (fun N : ℕ ↦ (oyPoissonSpatialGridRank N s z:ℝ)/(N:ℝ)) atTop (𝓝 s) := by
  have hS : Tendsto (fun N : ℕ ↦ √(N:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h := (tendsto_oyPoissonSpatialGridRank_center s z).mul (tendsto_inv_atTop_zero.comp hS)
  have hTend : Tendsto (fun N : ℕ ↦ ((oyPoissonSpatialGridRank N s z:ℝ)-(N:ℝ)*s)/√(N:ℝ) *
      (√(N:ℝ))⁻¹ + s) atTop (𝓝 s) := by
    simpa only [mul_zero,zero_add,Function.comp_apply] using h.add (tendsto_const_nhds (x := s))
  apply hTend.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hs : 0 < √(N:ℝ) := sqrt_pos.mpr hn
  rw [div_eq_mul_inv _ (√(N:ℝ)),mul_assoc,← mul_inv,Real.mul_self_sqrt hn.le]
  field_simp
  exact sub_add_cancel _ _

/-- At every fixed spatial tuple the ceiling-cell density converges to the
Gaussian–Vandermonde density. Equal coordinates always remain in the zero
branch of the ceiling-cell density. -/
theorem tendsto_oyPoissonCylinderStepDensity {m r : ℕ}
    {t x : ℝ} {k : ℕ → ℕ} (u : Fin (r+1) → ℝ) (hu : StrictMono u) (h₀ : 0 < u 0)
    (hT : u (Fin.last r) < t)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x))
    (z : Fin (r+1) → Fin m → ℝ) :
    Tendsto (fun N ↦ oyPoissonCylinderStepDensity N (k N) u t z) atTop
      (𝓝 (oyGaussianCylinderDensity u t x z)) := by
  classical
  let l (N : ℕ) (j : Fin (r+1)) (i : Fin m) := oyPoissonSpatialGridRank N (u j) (z j i)
  by_cases hz : ∀ j, StrictMono (z j)
  · let good (N : ℕ) := (∀ j i, 0 ≤ l N j i) ∧ (∀ j, StrictMono (fun i ↦ (l N j i).toNat))
    have hn (j : Fin (r+1)) (i : Fin m) : ∀ᶠ N in atTop, 0 ≤ l N j i := by
      have h := (tendsto_oyPoissonSpatialGridRank_div (u j) (z j i)).eventually_const_lt
        (h₀.trans_le (hu.monotone (Fin.zero_le j)))
      filter_upwards [h] with N hN
      have hp : 0 < (l N j i:ℝ) := by
        have h := (div_pos_iff.mp hN).resolve_right (fun h ↦ (Nat.cast_nonneg N).not_gt h.2)
        exact h.1
      exact_mod_cast hp.le
    have ho (j : Fin (r+1)) (i i' : Fin m) (hi : i < i') :
        ∀ᶠ N in atTop, l N j i < l N j i' := by
      have h := (tendsto_oyPoissonSpatialGridRank_center (u j) (z j i)).eventually_lt
        (tendsto_oyPoissonSpatialGridRank_center (u j) (z j i')) (hz j hi)
      filter_upwards [h,eventually_gt_atTop (0:ℕ)] with N hN hN₀
      have hs : 0 < √(N:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hN₀)
      change (((l N j i:ℝ)-(N:ℝ)*u j)/√(N:ℝ)) <
        (((l N j i':ℝ)-(N:ℝ)*u j)/√(N:ℝ)) at hN
      rw [div_lt_div_iff_of_pos_right hs,sub_lt_sub_iff_right] at hN
      exact_mod_cast hN
    have hoop (j : Fin (r+1)) (i i' : Fin m) :
        ∀ᶠ N in atTop, i < i' → l N j i < l N j i' := by
      by_cases hi : i < i'
      · filter_upwards [ho j i i' hi] with N hN using fun _ ↦ hN
      · exact Eventually.of_forall (fun _ hh ↦ (hi hh).elim)
    have hg : ∀ᶠ N in atTop, good N := by
      filter_upwards [eventually_all.mpr (fun j ↦ eventually_all.mpr (hn j)),
        eventually_all.mpr (fun j ↦ eventually_all.mpr (fun i ↦ eventually_all.mpr (hoop j i)))]
        with N h₁ h₂
      refine ⟨h₁,fun j i i' hi ↦ ?_⟩
      exact (Int.toNat_lt_toNat (lt_of_le_of_lt (h₁ j i) (h₂ j i i' hi))).mpr (h₂ j i i' hi)
    let b (N : ℕ) (j : Fin (r+1)) : OYParticleConfiguration m :=
      if h : good N then ⟨fun i ↦ (l N j i).toNat,h.2 j⟩ else oyConsecutiveParticleConfiguration m 0
    have he (j : Fin (r+1)) (i : Fin m) : ∀ᶠ N in atTop, ((b N j).level i:ℝ) = (l N j i:ℝ) := by
      filter_upwards [hg] with N hN
      simp only [b,dite_eq_left hN]
      exact_mod_cast Int.toNat_of_nonneg (hN.1 j i)
    have hb (j : Fin (r+1)) (i : Fin m) :
        Tendsto (fun N : ℕ ↦ ((b N j).level i:ℝ)/N) atTop (𝓝 (u j)) := by
      apply (tendsto_oyPoissonSpatialGridRank_div (u j) (z j i)).congr'
      filter_upwards [he j i] with N hN
      rw [hN]
    have hcent (j : Fin (r+1)) (i : Fin m) : Tendsto
        (fun N : ℕ ↦ (((b N j).level i:ℝ)-(N:ℝ)*u j)/√(N:ℝ)) atTop (𝓝 (z j i)) := by
      apply (tendsto_oyPoissonSpatialGridRank_center (u j) (z j i)).congr'
      filter_upwards [he j i] with N hN
      rw [hN]
    rw [oyGaussianCylinderDensity,ite_eq_left hz]
    apply (tendsto_oyPoissonNonintersectingBridgeCylinderMass_consecutiveBlocks u hu h₀ hT b z hk hx hb hcent).congr'
    filter_upwards [hg] with N hN
    unfold oyPoissonCylinderStepDensity oyPoissonGridMass
    rw [dite_eq_left (show (∀ j i, 0 ≤ l N j i) ∧ (∀ j, StrictMono (fun i ↦ (l N j i).toNat)) from hN)]
    simp only [b,dite_eq_left hN,l]
  · rw [oyGaussianCylinderDensity,ite_eq_right hz]
    simp only [StrictMono] at hz
    push Not at hz
    obtain ⟨j,i,i',hi,hle⟩ := hz
    have hneg (N : ℕ) :
        ¬ ((∀ j i, 0 ≤ l N j i) ∧ (∀ j, StrictMono (fun i ↦ (l N j i).toNat))) := by
      intro h
      have hL : l N j i' ≤ l N j i := Int.ceil_mono (add_le_add_right
        (mul_le_mul_of_nonneg_left hle (sqrt_nonneg (N:ℝ))) _)
      exact (not_lt_of_ge (Int.toNat_le_toNat hL)) (h.2 j hi)
    convert tendsto_const_nhds (x := (0:ℝ)) using 1
    funext N
    exact dite_eq_right (hneg N)

end HalfSpaceKPZ.Polymer
