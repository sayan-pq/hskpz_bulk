module

public import HalfSpaceKPZ.Polymer.RobinSpatialIncrement

/-! # Increment bounds with the Robin terminal normalization -/

public section

open Real

namespace HalfSpaceKPZ.Polymer

/-- The Robin transition with the relative terminal factor at the wall. -/
@[expose] noncomputable def robinEndpointTransition (m : ℝ) (n : ℕ) (i j : ℤ) : ℝ :=
  (if j = 0 then 2 else 1) * reflectedTiltedTransition m n i j

private theorem robinImageKernel_comm (r : ℝ) (n : ℕ) (i j : ℤ) :
    robinImageKernel r n i j = robinImageKernel r n j i := by
  unfold robinImageKernel
  rw [show i-j = -(j-i) by ring,simpleWalkMass_neg,add_comm i j]

private theorem robinEndpointTransition_eq_image {N A : ℝ} (hN : 0 < N)
    (hlarge : 2* |A| ≤ sqrt N) (n : ℕ) {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    robinEndpointTransition (sqrt N/(sqrt N+A)) n i j =
      robinImageKernel (robinImageCoefficient A N) n i j /
        (if j = 0 then sqrt N/(sqrt N+A) else 1) := by
  have hs := sqrt_pos.mpr hN
  have hden : 0 < sqrt N+A := by linarith [neg_abs_le A,abs_nonneg A]
  have hm := div_pos hs hden
  have h := normalized_reflectedTiltedTransition_eq_robinImageKernel hm.ne' n hi hj 2
  rw [← robinImageCoefficient_eq_two_mul_sub_one hden.ne'] at h
  simpa only [robinEndpointTransition,show (2:ℝ)/2 = 1 by norm_num,one_mul] using h

/-- Endpoint increments of the normalized Robin transition, including a
spatial increment starting at the wall. -/
theorem robinEndpointTransition_increment_bounds (A : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N n : ℕ), 0 < N → 0 < n → (n:ℝ) ≤ T*N →
      2* |A| ≤ sqrt N → ∀ i j : ℤ, 0 ≤ i → 0 ≤ j →
      let m := sqrt (N:ℝ)/(sqrt N+A)
      let K := robinEndpointTransition m
      |K n (i+2) j-K n i j| ≤ C/(n:ℝ) ∧
      |K n i (j+2)-K n i j| ≤ C/(n:ℝ) ∧
      |K (n+2) i j-K n i j| ≤ C/((n:ℝ)*sqrt n) := by
  obtain ⟨C₁,hC₁,hspat⟩ := robinImageKernel_abs_spatial_diff_le A hT
  obtain ⟨C₂,hC₂,htime⟩ := robinImageKernel_abs_time_diff_le A hT
  obtain ⟨G,hG,hGauss⟩ := reflectedTiltedTransition_le_gaussian A hT
  let C := 2*C₁+2*C₂+4* |A| *G*sqrt T
  refine ⟨C,by unfold C; positivity,?_⟩
  intro N n hN hn hshort hlarge i j hi hj m K
  let r := robinImageCoefficient A N
  let J := robinImageKernel r
  have hN₀ : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hsN := sqrt_pos.mpr hN₀
  have hs := sqrt_pos.mpr hn₀
  have hden : 0 < sqrt (N:ℝ)+A := by linarith [neg_abs_le A,abs_nonneg A]
  have hm : 0 < m := div_pos hsN hden
  have hEq (l : ℕ) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      K l a b = J l a b/(if b = 0 then m else 1) :=
    robinEndpointTransition_eq_image hN₀ hlarge l ha hb
  have hm₁ : 1/2 ≤ m := (robinImageCoefficient_bounds hN₀ hlarge).1
  have hm₂ : m ≤ 2 := by
    apply (div_le_iff₀ hden).mpr
    linarith [neg_abs_le A]
  have hfactor (b : ℤ) : 1/2 ≤ (if b = 0 then m else 1) := by
    split
    · exact hm₁
    · norm_num
  have hfactor₀ (b : ℤ) : 0 < (if b = 0 then m else 1) := (by norm_num : 0 < (1:ℝ)/2).trans_le (hfactor b)
  have hrescale (b : ℤ) {x y : ℝ} (hy : 0 ≤ y) (hxy : |x| ≤ y) :
      |x/(if b = 0 then m else 1)| ≤ 2*y := by
    rw [abs_div,abs_of_pos (hfactor₀ b)]
    calc
      _ ≤ y/(if b = 0 then m else 1) := div_le_div_of_nonneg_right hxy (hfactor₀ b).le
      _ ≤ y/(1/2) := div_le_div_of_nonneg_left hy (by norm_num) (hfactor b)
      _ = _ := by ring
  have hCtime : 2*C₂ ≤ C := by dsimp [C]; nlinarith [show 0 ≤ 4* |A| *G*sqrt T by positivity]
  have hCx : 2*C₁ ≤ C := by
    dsimp [C]
    linarith only [hC₂,show 0 ≤ 4* |A| *G*sqrt T by positivity]
  refine ⟨?_,?_,?_⟩
  · rw [hEq n (show 0 ≤ i+2 by omega) hj,hEq n hi hj,← sub_div]
    have hInc := hspat N n hN hn hshort hlarge j i hj hi
    rw [robinImageKernel_comm r n j (i+2),robinImageKernel_comm r n j i] at hInc
    exact (hrescale j (by positivity) hInc).trans
      (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hCx hn₀.le)
  · rw [hEq n hi (show 0 ≤ j+2 by omega),hEq n hi hj,
      ite_eq_right (show j+2 ≠ 0 by omega),div_one]
    have hInc := hspat N n hN hn hshort hlarge i j hi hj
    by_cases hwall : j = 0
    · rw [ite_eq_left hwall]
      have hJ : |J n i j| ≤ 4*(G/sqrt n) := by
        change |robinImageKernel r n i j| ≤ _
        rw [show r = 2*m-1 from robinImageCoefficient_eq_two_mul_sub_one hden.ne',
          robinImageKernel_eq_terminalFactor_mul_reflectedTiltedTransition m n hi hj,ite_eq_left hwall]
        rw [abs_of_nonneg (by positivity [reflectedTiltedTransition_nonneg hm.le n i j])]
        have hG' := (hGauss N n hN hlarge hn hshort i j hi hj).trans (mul_le_of_le_one_right (by positivity)
          (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
        exact mul_le_mul (by linarith only [hm₂]) hG'
          (reflectedTiltedTransition_nonneg hm.le n i j) (by norm_num)
      have hinv : |1-m⁻¹| = |A|/sqrt N := by
        dsimp [m]
        rw [inv_div,show (1:ℝ)-(sqrt N+A)/sqrt N = -A/sqrt N by field_simp [hsN.ne']; ring,
          abs_div,abs_neg,abs_of_pos hsN]
      have hscale : sqrt (n:ℝ) ≤ sqrt T*sqrt N := by
        rw [← sqrt_mul hT.le]
        exact sqrt_le_sqrt hshort
      have hErr : |J n i j*(1-m⁻¹)| ≤ 4* |A| *G*sqrt T/(n:ℝ) := by
        rw [abs_mul,hinv]
        refine (mul_le_mul_of_nonneg_right hJ (by positivity)).trans ?_
        apply (le_div_iff₀ hn₀).2
        rw [show 4*(G/sqrt n)*(|A|/sqrt N)*(n:ℝ) = 4* |A| *G*(sqrt n/sqrt N) by
          field_simp [hs.ne',hsN.ne']
          linarith only [congrArg (fun x : ℝ ↦ x* |A|) (sq_sqrt hn₀.le)]]
        exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hsN).2 hscale) (by positivity)
      rw [show ∀ a b : ℝ, a-b/m = (a-b)+b*(1-m⁻¹) by intros; ring]
      refine (abs_add_le _ _).trans ((add_le_add hInc hErr).trans ?_)
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hn₀.le
      dsimp [C]
      linarith only [hC₁,hC₂]
    · rw [ite_eq_right hwall,div_one]
      exact hInc.trans (div_le_div_of_nonneg_right (by linarith only [hCx,hC₁]) hn₀.le)
  · rw [hEq (n+2) hi hj,hEq n hi hj,← sub_div]
    exact (hrescale j (by positivity) (htime N n hN hn hshort hlarge i j hi hj)).trans
      (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hCtime (by positivity))

end HalfSpaceKPZ.Polymer
