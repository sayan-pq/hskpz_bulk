module

public import HalfSpaceKPZ.Probability.GeometricGridModulus

/-! # Uniform moduli from bounds only on fine-grid bad events -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ

/-- A summable direct bound on fine-grid bad events suffices for a uniform
modulus. This only tests the increment at its chaining threshold. -/
theorem eventually_modulus_of_geometricGrid_badEventBound
    {D Ω : Type*} [MetricSpace D] [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → D → Ω → ℝ)
    (hCont : ∀ N, ∀ᵐ ω ∂μ, Continuous (fun x ↦ X N x ω))
    {B Q α : ℝ} (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hR : Q < 1) (hα : 0 < α)
    {L R : ℕ} (grid : ∀ n, Fin (L * R^n) → D) (pick : ∀ n, D → Fin (L * R^n))
    (hCover : ∀ n x, dist (grid n (pick n x)) x ≤ (1/2:ℝ)^n) (J₀ : ℕ)
    (hTail : ∀ᶠ N in atTop, ∀ j, J₀ ≤ j →
      μ (geometricGridBadEvent (X N) grid (1/2:ℝ) α j) ≤ ENNReal.ofReal (B*Q^j))
    {η : ℝ} (hη : 0 < η) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N in atTop,
      μ {ω | ∃ x y : D, dist x y < δ ∧ η < |X N x ω-X N y ω|} ≤ ε := by
  let q := (1/2:ℝ)^α
  have hq : 0 < q := by unfold q; positivity
  have hq₁ : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have hqPow : Tendsto (fun J : ℕ ↦ q^J) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq₁
  have hQPow : Tendsto (fun J : ℕ ↦ Q^J) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hQ hR
  have hSmall (J : ℕ) : 0 ≤ B*Q^J := mul_nonneg hB (pow_nonneg hQ _)
  have hLimQ : Tendsto (fun J : ℕ ↦ ENNReal.ofReal ((B*Q^J)/(1-Q))) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hQPow.const_mul B).div_const (1-Q))
    simpa only [Function.comp_def,mul_zero,zero_div,ENNReal.ofReal_zero] using h
  have hLimq : Tendsto (fun J : ℕ ↦ (2/(1-q)+1)*q^J) atTop (𝓝 0) := by
    simpa only [mul_zero] using hqPow.const_mul (2/(1-q)+1)
  obtain ⟨J,⟨hJ,hJη⟩,hJJ₀⟩ := (((hLimQ.eventually_lt_const hε).and (hLimq.eventually_lt_const hη)).and
    (eventually_ge_atTop J₀)).exists
  refine ⟨(1/2)^J,by positivity,?_⟩
  filter_upwards [hTail] with N hN
  let E (j : ℕ) := geometricGridBadEvent (X N) grid (1/2:ℝ) α (J+j)
  have hBad : μ {ω | ∃ x y : D, dist x y < (1/2:ℝ)^J ∧ η < |X N x ω-X N y ω|} ≤ μ (⋃ j, E j) := by
    apply measure_mono_ae
    filter_upwards [hCont N] with ω hω hBad
    obtain ⟨x,y,hxy,hXxy⟩ := hBad
    by_contra hGood
    have hSkip (j : ℕ) (z : D) : dist (grid (J+j) (pick (J+j) z)) (grid (J+j+1) (pick (J+j+1) z)) ≤
        3*(1/2:ℝ)^(J+j) := by
      have h₀ := hCover (J+j) z
      have h₁ := hCover (J+j+1) z
      have hT := dist_triangle (grid (J+j) (pick (J+j) z)) z (grid (J+j+1) (pick (J+j+1) z))
      rw [pow_succ] at h₁
      rw [dist_comm z] at hT
      linarith only [h₀,h₁,hT,pow_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) (J+j)]
    have hNear (z : D) : dist (X N (grid J (pick J z)) ω) (X N z ω) ≤ q^J/(1-q) := by
      let f (j : ℕ) := grid (J+j) (pick (J+j) z)
      have hStep (j : ℕ) : dist (X N (f j) ω) (X N (f (j+1)) ω) ≤ q^J*q^j := by
        rw [← pow_add]
        apply le_of_not_gt
        intro hlt
        apply hGood
        refine mem_iUnion.mpr ⟨j,Or.inr ⟨pick (J+j) z,pick (J+j+1) z,hSkip j z,?_⟩⟩
        exact hlt
      have hL : Tendsto f atTop (𝓝 z) := by
        apply tendsto_iff_dist_tendsto_zero.mpr
        refine squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ hCover (J+j) z) ?_
        have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).const_mul ((1/2:ℝ)^J)
        simpa only [pow_add,mul_zero] using h
      have h := dist_le_of_le_geometric_of_tendsto₀ q (q^J) hq₁ hStep (hω.continuousAt.tendsto.comp hL)
      simpa only [f,Nat.add_zero] using h
    have hEdge : dist (X N (grid J (pick J x)) ω) (X N (grid J (pick J y)) ω) ≤ q^J := by
      apply le_of_not_gt
      intro ht
      apply hGood
      refine mem_iUnion.mpr ⟨0,?_⟩
      change ω ∈ geometricGridBadEvent (X N) grid (1/2:ℝ) α J
      refine Or.inl ⟨pick J x,pick J y,?_,ht⟩
      have hX := hCover J x
      have hY := hCover J y
      have hT₁ := dist_triangle (grid J (pick J x)) x (grid J (pick J y))
      have hT₂ := dist_triangle x y (grid J (pick J y))
      rw [dist_comm y] at hT₂
      linarith only [hX,hY,hT₁,hT₂,hxy]
    have hT₁ := dist_triangle (X N x ω) (X N (grid J (pick J x)) ω) (X N y ω)
    have hT₂ := dist_triangle (X N (grid J (pick J x)) ω) (X N (grid J (pick J y)) ω) (X N y ω)
    rw [dist_comm (X N x ω) (X N (grid J (pick J x)) ω),Real.dist_eq (X N x ω) (X N y ω)] at hT₁
    have hBound : |X N x ω-X N y ω| ≤ (2/(1-q)+1)*q^J := by
      rw [add_mul,div_mul_eq_mul_div,one_mul]
      have hNx := hNear x
      have hNy := hNear y
      simp only [div_eq_mul_inv] at hNx hNy ⊢
      linarith only [hT₁,hT₂,hNx,hNy,hEdge]
    exact hXxy.not_ge (hBound.trans hJη.le)
  have hE (j : ℕ) : μ (E j) ≤ ENNReal.ofReal ((B*Q^J)*Q^j) := by
    have h := hN (J+j) (hJJ₀.trans (Nat.le_add_right J j))
    simpa only [pow_add,mul_assoc] using h
  refine hBad.trans ((measure_iUnion_le E).trans ((tsum_le_tsum hE).trans ?_))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (hSmall J) (pow_nonneg hQ j))
    ((summable_geometric_of_lt_one hQ hR).mul_left _),tsum_mul_left,
    tsum_geometric_of_lt_one hQ hR,← div_eq_mul_inv]
  exact hJ.le

private theorem measure_nearGridPairs_fixedThreshold_le {D Ω : Type*} [PseudoMetricSpace D] [MeasurableSpace Ω]
    {μ : Measure Ω} {X : D → Ω → ℝ} {M β α : ℝ} (hM : 0 ≤ M) (hβ : 0 ≤ β)
    {N P : ℕ} (g : Fin N → D) (f : Fin P → D) (n : ℕ)
    (hTail : ∀ x y : D, dist x y ≤ 3*(1/2:ℝ)^n →
      μ {ω | ((1/2:ℝ)^α)^n < dist (X x ω) (X y ω)} ≤ ENNReal.ofReal (M*dist x y^β)) :
    μ {ω | ∃ i j, dist (g i) (f j) ≤ 3*(1/2:ℝ)^n ∧
      ((1/2:ℝ)^α)^n < dist (X (g i) ω) (X (f j) ω)} ≤
      (N:ℝ≥0∞)*(P:ℝ≥0∞)*ENNReal.ofReal (M*3^β*((1/2:ℝ)^β)^n) := by
  let E (i : Fin N) (j : Fin P) := {ω | dist (g i) (f j) ≤ 3 * (1/2:ℝ)^n ∧
    (((1/2:ℝ)^α)^n) < dist (X (g i) ω) (X (f j) ω)}
  let A := ENNReal.ofReal (M*3^β*((1/2:ℝ)^β)^n)
  have hE (i j) : μ (E i j) ≤ A := by
    by_cases h : dist (g i) (f j) ≤ 3*(1/2:ℝ)^n
    · simp only [E,h,true_and]
      refine (hTail _ _ h).trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ ≤ M*(3*(1/2:ℝ)^n)^β := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow dist_nonneg h hβ) hM
        _ = _ := by
          rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num : 0 ≤ (1/2:ℝ)),mul_comm (n:ℝ),
            Real.rpow_mul (by norm_num : 0 ≤ (1/2:ℝ)),Real.rpow_natCast, mul_assoc]
    · have hz : E i j = ∅ := by
        ext ω
        exact ⟨fun hω ↦ (h hω.1).elim, fun hω ↦ hω.elim⟩
      rw [hz, measure_empty]
      exact zero_le
  have hU : {ω | ∃ i j, dist (g i) (f j) ≤ 3*(1/2:ℝ)^n ∧
        (((1/2:ℝ)^α)^n) < dist (X (g i) ω) (X (f j) ω)} =
        ⋃ i, ⋃ j, E i j := by ext ω; simp [E]
  rw [hU]
  calc
    _ ≤ ∑' i : Fin N, ∑' j : Fin P, μ (E i j) :=
      (measure_iUnion_le _).trans (tsum_le_tsum fun _ ↦ measure_iUnion_le _)
    _ ≤ ∑' _ : Fin N, ∑' _ : Fin P, A :=
      tsum_le_tsum fun i ↦ tsum_le_tsum fun j ↦ hE i j
    _ = _ := by simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_assoc, A]

/-- A uniform increment tail bounds the probability of each exceptional
grid event by a geometric sequence. -/
theorem measure_geometricGridBadEvent_fixedThreshold_le
    {D Ω : Type*} [PseudoMetricSpace D] [MeasurableSpace Ω] {μ : Measure Ω}
    {X : D → Ω → ℝ} {M β α : ℝ} (hM : 0 ≤ M) (hβ : 0 ≤ β)
    (L R : ℕ) (grid : ∀ n, Fin (L * R^n) → D) (n : ℕ)
    (hTail : ∀ x y : D, dist x y ≤ 3*(1/2:ℝ)^n →
      μ {ω | ((1/2:ℝ)^α)^n < dist (X x ω) (X y ω)} ≤ ENNReal.ofReal (M*dist x y^β)) :
    μ (geometricGridBadEvent X grid (1/2:ℝ) α n) ≤
      ENNReal.ofReal ((L:ℝ)^2 * (1+R) * (M * 3^β) * ((R:ℝ)^2 * (1/2:ℝ)^β)^n) := by
  have hm₁ := measure_nearGridPairs_fixedThreshold_le hM hβ (grid n) (grid n) n hTail
  have hm₂ := measure_nearGridPairs_fixedThreshold_le hM hβ (grid n) (grid (n+1)) n hTail
  have hUnion : geometricGridBadEvent X grid (1/2:ℝ) α n =
      {ω | ∃ i j, dist (grid n i) (grid n j) ≤ 3 * (1/2:ℝ)^n ∧
        (((1/2:ℝ)^α)^n) < dist (X (grid n i) ω) (X (grid n j) ω)} ∪
      {ω | ∃ i j, dist (grid n i) (grid (n+1) j) ≤ 3 * (1/2:ℝ)^n ∧
        (((1/2:ℝ)^α)^n) < dist (X (grid n i) ω) (X (grid (n+1) j) ω)} := rfl
  rw [hUnion]
  refine (measure_union_le _ _).trans ((add_le_add hm₁ hm₂).trans_eq ?_)
  have h₁ : 0 ≤ (L:ℝ) * (R:ℝ)^n := by positivity
  have h₂ : 0 ≤ (L:ℝ) * (R:ℝ)^(n+1) := by positivity
  rw [← ENNReal.ofReal_natCast (L * R^n), ← ENNReal.ofReal_natCast (L * R^(n+1))]
  push_cast
  rw [← ENNReal.ofReal_mul h₁, ← ENNReal.ofReal_mul h₁,
    ← ENNReal.ofReal_mul (mul_nonneg h₁ h₁), ← ENNReal.ofReal_mul (mul_nonneg h₁ h₂),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  simp only [mul_pow, pow_succ (R:ℝ) n, ← pow_mul]
  ring

end HalfSpaceKPZ
