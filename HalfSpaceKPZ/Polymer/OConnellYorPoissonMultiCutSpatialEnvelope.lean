module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonSpatialEndpoints
public import HalfSpaceKPZ.Polymer.OConnellYorPoissonMultiCutLimit
import HalfSpaceKPZ.Polymer.WhittakerCappedSlice

/-! # Integrable spatial envelopes for pinned Poisson multicut masses -/

noncomputable section

public section

open Filter Finset MeasureTheory Real
open scoped Topology NNReal

namespace HalfSpaceKPZ.Polymer

private theorem sum_le_length_mul_first_add_variation {r : ℕ} (v : Fin (r+1) → ℝ) :
    (∑ i, v i) ≤ ((r+1:ℕ):ℝ)*(v 0 + ∑ i : Fin r, |v i.succ-v i.castSucc|) := by
  let V (n : ℕ) := v ⟨min n r,lt_of_le_of_lt (min_le_right _ _) (Nat.lt_succ_self _)⟩
  have hV (i : Fin (r+1)) : V i.val = v i := by unfold V; congr 1; exact Fin.ext (min_eq_left (by omega))
  have h0 : V 0 = v 0 := hV 0
  have hSum : (∑ i : Fin r, |v i.succ-v i.castSucc|) = ∑ k ∈ range r, |V (k+1)-V k| := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    rw [← hV i.succ,← hV i.castSucc,Fin.val_succ,Fin.val_castSucc]
  have hj (j : Fin (r+1)) : v j ≤ v 0 + ∑ i : Fin r, |v i.succ-v i.castSucc| := by
    have ht := Finset.sum_range_sub V j.val
    have hL : ∑ i ∈ range j.val, (V (i+1)-V i) ≤ ∑ i ∈ range r, |V (i+1)-V i| := by
      exact (sum_le_sum fun _ _ ↦ le_abs_self _).trans
        (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) (fun _ _ _ ↦ abs_nonneg _))
    rw [ht,hV,h0,← hSum] at hL
    linarith only [hL]
  exact (sum_le_sum fun i _ ↦ hj i).trans_eq (by simp [nsmul_eq_mul, mul_add])

private theorem scaled_oyPoissonCylinderMass_eq_scaled_transitions {m r N : ℕ}
    (hN : 0 < N) (u : Fin (r+1) → ℝ) (t : ℝ) (a b : OYParticleConfiguration m)
    (c : Fin (r+1) → OYParticleConfiguration m) :
    let H := ∏ i : Fin m, √(N:ℝ)*(√(N:ℝ))^i.val
    let J := ∏ i : Fin m, √(N:ℝ)*(N:ℝ)^i.val
    let R := (√(N:ℝ))^m
    (√(N:ℝ))^(m*(r+1))*oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) u t a b c =
      ((H*oyPoissonNonintersectingTransition (N:ℝ≥0) (u 0) a (c 0))*
        (∏ j : Fin r, R*oyPoissonNonintersectingTransition (N:ℝ≥0) (u j.succ-u j.castSucc)
          (c j.castSucc) (c j.succ)) *
        (H*oyPoissonNonintersectingTransition (N:ℝ≥0) (t-u (Fin.last r)) (c (Fin.last r)) b)) /
      (J*oyPoissonNonintersectingTransition (N:ℝ≥0) t a b) := by
  intro H J R
  let A := oyPoissonNonintersectingTransition (N:ℝ≥0) (u 0) a (c 0)
  let B := oyPoissonNonintersectingTransition (N:ℝ≥0) (t-u (Fin.last r)) (c (Fin.last r)) b
  let C := oyPoissonNonintersectingTransition (N:ℝ≥0) t a b
  let P (j : Fin r) := oyPoissonNonintersectingTransition (N:ℝ≥0) (u j.succ-u j.castSucc)
    (c j.castSucc) (c j.succ)
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hS : 0 < √(N:ℝ) := sqrt_pos.mpr hn
  have hJ : J ≠ 0 := (prod_pos (fun i _ ↦ mul_pos hS (pow_pos hn i.val))).ne'
  have hH : H*H = R*J := oyPoissonConsecutiveScale_mul_self m N
  change (√(N:ℝ))^(m*(r+1))*(A*(∏ j : Fin r, P j)*B/C) =
    (H*A*(∏ j : Fin r, R*P j)*(H*B))/(J*C)
  rw [prod_mul_distrib,Fin.prod_const,show (√(N:ℝ))^(m*(r+1)) = R^r*R by simp only [R,pow_mul,pow_succ]]
  rw [show H*A*(R^r*(∏ j : Fin r, P j))*(H*B) =
      (H*H)*(R^r*(A*(∏ j : Fin r, P j)*B)) by ring,hH]
  rw [show (R*J)*(R^r*(A*(∏ j : Fin r, P j)*B)) =
      (R^r*R)*(J*(A*(∏ j : Fin r, P j)*B)) by ring]
  rw [show (R^r*R)*(J*(A*(∏ j : Fin r, P j)*B))/(J*C) =
      (R^r*R)*((J*(A*(∏ j : Fin r, P j)*B))/(J*C)) by rw [mul_div_assoc],
    mul_div_mul_left _ _ hJ]

/-- A product exponential envelope in the spatial coordinates at every cut. -/
@[expose] def oyPoissonMultiCutSpatialEnvelope {m r : ℕ} (C β : ℝ)
    (z : Fin (r+1) → Fin m → ℝ) : ℝ :=
  C*exp (-β*(∑ j, oyParticleAbsoluteSum (z j)))

/-- The envelope is integrable over all cut coordinates. -/
theorem integrable_oyPoissonMultiCutSpatialEnvelope (m r : ℕ) (C : ℝ) {β : ℝ} (hβ : 0 < β) :
    Integrable (oyPoissonMultiCutSpatialEnvelope (m := m) (r := r) C β) := by
  have hI : Integrable (fun z : Fin (r+1) → Fin m → ℝ ↦ ∏ i, ∏ j, exp (-β*|z i j|)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (fun _ ↦ integrable_prod_exp_neg_mul_abs hβ)
  have he (z : Fin (r+1) → Fin m → ℝ) :
      exp (-β*(∑ j, oyParticleAbsoluteSum (z j))) = ∏ i, ∏ j, exp (-β*|z i j|) := by
    unfold oyParticleAbsoluteSum
    simp only [mul_sum,Real.exp_sum]
  rw [show oyPoissonMultiCutSpatialEnvelope (m := m) (r := r) C β =
      (fun z ↦ C * ∏ i, ∏ j, exp (-β*|z i j|)) by
    funext z
    exact congrArg (C * ·) (he z)]
  exact hI.const_mul C

/-- At any fixed strictly ordered interior cuts, one integrable spatial
exponential dominates the normalized cylinder masses of all sufficiently
large consecutive-pinned Poisson bridges. -/
theorem exists_scaled_oyPoissonCylinderMass_le_spatialEnvelope {m r : ℕ}
    {t x : ℝ} {k : ℕ → ℕ} (u : Fin (r+1) → ℝ) (hu : StrictMono u) (h₀ : 0 < u 0)
    (hT : u (Fin.last r) < t)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x)) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∀ᶠ N : ℕ in atTop, ∀ c : Fin (r+1) → OYParticleConfiguration m,
      ‖(√(N:ℝ))^(m*(r+1))*
        oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) u t
          (oyConsecutiveParticleConfiguration m 0) (oyConsecutiveParticleConfiguration m (k N)) c‖ ≤
        oyPoissonMultiCutSpatialEnvelope C β (fun j ↦ oyPoissonCenteredConfiguration (N:ℝ) (u j) (c j)) := by
  have ht : 0 < t := (h₀.trans_le (hu.monotone (Fin.zero_le _))).trans hT
  let β := (√t)⁻¹
  let η := β/2
  have hβ : 0 < β := inv_pos.mpr (sqrt_pos.mpr ht)
  have hη : 0 < η := half_pos hβ
  have hBeta {d : ℝ} (hd : 0 < d) (hdt : d ≤ t) : β ≤ (√d)⁻¹ :=
    inv_anti₀ (sqrt_pos.mpr hd) (sqrt_le_sqrt hdt)
  obtain ⟨A,hA,hIn⟩ := exists_scaled_oyPoissonTransition_consecutiveStart_le_exp_abs m h₀ hβ
    (hBeta h₀ ((hu.monotone (Fin.zero_le _)).trans hT.le))
  obtain ⟨E,hE,hOut⟩ := exists_scaled_oyPoissonTransition_consecutiveEnd_le m (sub_pos.mpr hT)
  have hMid (j : Fin r) := by
    have hd := sub_pos.mpr (hu j.castSucc_lt_succ)
    have hdt : u j.succ-u j.castSucc ≤ t := by
      have h₁ := (hu.monotone (Fin.le_last j.succ)).trans hT.le
      have h₂ := h₀.trans_le (hu.monotone (Fin.zero_le j.castSucc))
      linarith only [h₁,h₂]
    exact exists_scaled_oyPoissonTransition_le_exp_abs_sum_diff m (hu j.castSucc_lt_succ)
      hη.le ((half_lt_self hβ).le.trans (hBeta hd hdt))
  choose B hB hMid using hMid
  let a := oyConsecutiveParticleConfiguration m 0
  let b (N : ℕ) := oyConsecutiveParticleConfiguration m (k N)
  let J (N : ℕ) := ∏ i : Fin m, √(N:ℝ)*(N:ℝ)^i.val
  let D := oyGaussianConsecutiveNormalizer m t x/2
  have hD : 0 < D := half_pos (oyGaussianConsecutiveNormalizer_pos m ht x)
  have hDen : Tendsto (fun N ↦ J N*oyPoissonNonintersectingTransition (N:ℝ≥0) t a (b N))
      atTop (𝓝 (oyGaussianConsecutiveNormalizer m t x)) := by
    simpa only [J,a,b,oyConsecutiveParticleConfiguration,oyPoissonNonintersectingTransition,
      zero_add,NNReal.coe_natCast,oyGaussianConsecutiveNormalizer] using
      tendsto_det_oyPoissonAtom_consecutiveBlocks (m := m) ht hk hx
  let C := A*(∏ j, B j)*E
  let α := η/((r+1:ℕ):ℝ)
  have hC : 0 < C := mul_pos (mul_pos hA (prod_pos fun j _ ↦ hB j)) hE
  have hα : 0 < α := by unfold α; positivity
  refine ⟨C/D,α,div_pos hC hD,hα,?_⟩
  filter_upwards [hIn,hOut,eventually_all.mpr hMid,eventually_gt_atTop (0:ℕ),
    hDen.eventually_const_lt (half_lt_self (oyGaussianConsecutiveNormalizer_pos m ht x))]
    with N hInN hOutN hMidN hN hDenN
  intro c
  let z (j : Fin (r+1)) := oyPoissonCenteredConfiguration (N:ℝ) (u j) (c j)
  let ρ (j : Fin (r+1)) := oyParticleAbsoluteSum (z j)
  let V := ρ 0 + ∑ j : Fin r, |ρ j.succ-ρ j.castSucc|
  let H := ∏ i : Fin m, √(N:ℝ)*(√(N:ℝ))^i.val
  let R := (√(N:ℝ))^m
  let P (j : Fin r) := R*oyPoissonNonintersectingTransition (N:ℝ≥0) (u j.succ-u j.castSucc)
    (c j.castSucc) (c j.succ)
  let I := H*oyPoissonNonintersectingTransition (N:ℝ≥0) (u 0) a (c 0)
  let O := H*oyPoissonNonintersectingTransition (N:ℝ≥0) (t-u (Fin.last r)) (c (Fin.last r)) (b N)
  let G := J N*oyPoissonNonintersectingTransition (N:ℝ≥0) t a (b N)
  have hG : D ≤ G := hDenN.le
  have hG₀ : 0 < G := hD.trans_le hG
  have hI : ‖I‖ ≤ A*exp (-η*ρ 0) := hInN (c 0)
  have hO : ‖O‖ ≤ E := hOutN (k N) (c (Fin.last r))
  have hP' : (∏ j, ‖P j‖) ≤ (∏ j, B j)*exp (-η*(∑ j : Fin r, |ρ j.succ-ρ j.castSucc|)) := by
    have h := Finset.prod_le_prod₀ (s := univ) (fun j _ ↦ norm_nonneg (P j))
      (fun j _ ↦ hMidN j (c j.castSucc) (c j.succ))
    refine h.trans_eq ?_
    rw [prod_mul_distrib,← Real.exp_sum,← mul_sum]
  have hProd : ‖I‖*(∏ j, ‖P j‖)*‖O‖ ≤ C*exp (-η*V) := by
    calc
      _ ≤ (A*exp (-η*ρ 0))*((∏ j, B j)*exp (-η*(∑ j : Fin r, |ρ j.succ-ρ j.castSucc|)))*E := by
        exact mul_le_mul (mul_le_mul hI hP' (prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity))
          hO (norm_nonneg _) (mul_nonneg (mul_nonneg hA.le (exp_pos _).le)
            (mul_nonneg (prod_nonneg (fun j _ ↦ (hB j).le)) (exp_pos _).le))
      _ = _ := by
        unfold C V
        rw [mul_add,exp_add]
        ring
  have hRate : α*(∑ j, ρ j) ≤ η*V := by
    have h := mul_le_mul_of_nonneg_left (sum_le_length_mul_first_add_variation ρ) hα.le
    have he : α*(((r+1:ℕ):ℝ)*V) = η*V := by unfold α; field_simp
    exact h.trans_eq he
  rw [scaled_oyPoissonCylinderMass_eq_scaled_transitions hN,norm_div,norm_mul,norm_mul,norm_prod]
  change ‖I‖*(∏ j, ‖P j‖)*‖O‖/‖G‖ ≤ oyPoissonMultiCutSpatialEnvelope (C/D) α z
  rw [Real.norm_of_nonneg hG₀.le]
  calc
    _ ≤ (C*exp (-η*V))/G := div_le_div_of_nonneg_right hProd hG₀.le
    _ ≤ (C*exp (-η*V))/D := div_le_div_of_nonneg_left (by positivity) hD hG
    _ ≤ _ := by
      unfold oyPoissonMultiCutSpatialEnvelope
      have hs := mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (show -η*V ≤ -α*(∑ j, ρ j) by linarith only [hRate])) (div_nonneg hC.le hD.le)
      exact (by ring : C*exp (-η*V)/D = (C/D)*exp (-η*V)).trans_le hs

end HalfSpaceKPZ.Polymer
