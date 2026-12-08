import AggarwalHuang.RecenteringOnScale

/-!
# The reduction in Section 7.1

The medium, regularity, and gap estimates of Propositions 6.3, 7.1,
and 7.2 imply Theorem 3.8. The GAP estimate is applied at paper rank
`2*n`, so its conclusion controls exactly `GAP_n`. The TOP interval
in Proposition 6.3 uses the exponent `1/3` from its proof.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

def mediumScaleEvent (n : ℕ) (A B : ℝ) : Set Ensemble :=
  ⋂ i : ℕ, if i+1 ∈ Icc ⌊(n : ℝ) / B⌋₊ ⌊B * (n : ℝ)⌋₊ then
    mediumEvent i (onScaleRankHeight i / 100) (450 * onScaleRankHeight i)
      (onScaleInterval n A) else univ

/-- Proposition 6.3, with the time scale used in its proof. -/
def HasMediumScaleEstimates (μ : Measure Ensemble) : Prop :=
  ∀ A ≥ 20, ∀ B ≥ 1, ∃ C > 1, ∀ n : ℕ, 0 < n →
    μ (topEvent (onScaleTime n^2 / (200*B)) (onScaleInterval n (10*A*B)) ∩
      (mediumScaleEvent n A B)ᶜ) ≤ ENNReal.ofReal (C * Real.exp (-(Real.log n)^2))

/-- Proposition 7.1. -/
def HasRegularEstimates (μ : Measure Ensemble) : Prop :=
  ∀ A ≥ 1, ∀ B ≥ 1, ∃ C > 1, ∀ i : ℕ,
    let k := i+1
    μ ((onScaleRegularEvent i (onScaleInterval k A) (3*(2*A+B)) k)ᶜ ∩
      topEvent (onScaleTime k^2) (onScaleInterval k (3*A)) ∩
      mediumEvent (i+1) (-B*onScaleTime k^2) (B*onScaleTime k^2) (onScaleInterval k (3*A))) ≤
      ENNReal.ofReal (C * Real.exp (-(Real.log k)^2))

def onScaleEndpoints (k : ℕ) (A : ℝ) : Set ℝ :=
  {-A * onScaleTime k, A * onScaleTime k}

/-- Proposition 7.2. -/
def HasGapEstimates (μ : Measure Ensemble) : Prop :=
  ∀ B ≥ 1, ∃ c > 0, ∃ A > B, ∃ C > 1, ∀ i : ℕ,
    let k := i+1
    μ (topEvent (B*onScaleTime k^2) (onScaleEndpoints k A) ∩
      mediumEvent i (-B*onScaleTime k^2) (B*onScaleTime k^2) (onScaleEndpoints k A) ∩
      (onScaleGapEvent (k/2) (onScaleInterval k (A/2)) C)ᶜ) ≤
      ENNReal.ofReal (c⁻¹ * Real.exp (-c*(Real.log k)^2))

private theorem mediumEvent_mono_bounds {i : ℕ} {l u l' u' : ℝ} {D E : Set ℝ}
    (hD : D ⊆ E) (hl : l' ≤ l) (hu : u ≤ u') :
    mediumEvent i l u E ⊆ mediumEvent i l' u' D :=
  fun _ h t ht => ⟨hl.trans (h t (hD ht)).1, (h t (hD ht)).2.trans hu⟩

private theorem onScaleInterval_subset_of_mul_le {k n : ℕ} {A B : ℝ}
    (h : A*onScaleTime k ≤ B*onScaleTime n) :
    onScaleInterval k A ⊆ onScaleInterval n B := by
  intro t ht
  exact ⟨by
    change -B * onScaleTime n ≤ t
    have ht' : -A * onScaleTime k ≤ t := ht.1
    linarith only [h,ht'], ht.2.trans h⟩

private theorem onScaleEndpoints_subset_of_mul_le {k n : ℕ} {A B : ℝ}
    (hA : 0 ≤ A) (h : A*onScaleTime k ≤ B*onScaleTime n) :
    onScaleEndpoints k A ⊆ onScaleInterval n B := by
  have hP : 0 ≤ A * onScaleTime k := mul_nonneg hA (Real.rpow_nonneg (by positivity) _)
  refine (fun t ht => ?_)
  rw [onScaleEndpoints, mem_insert_iff, mem_singleton_iff] at ht
  change -B * onScaleTime n ≤ t ∧ t ≤ B * onScaleTime n
  rcases ht with rfl | rfl <;> constructor <;> linarith

private theorem nat_rpow_le_factor {k n : ℕ} {B a : ℝ}
    (hB : 1 ≤ B) (ha : 0 ≤ a) (ha' : a ≤ 1) (hk : (k : ℝ) ≤ B*n) :
    (k : ℝ)^a ≤ B * (n : ℝ)^a := by
  refine (Real.rpow_le_rpow (by positivity) hk ha).trans ?_
  rw [Real.mul_rpow (zero_le_one.trans hB) (by positivity)]
  have h : B^a ≤ B := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hB ha'
  exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (by positivity) _)

private theorem rankHeight_eq_time_sq (i : ℕ) :
    onScaleRankHeight i = onScaleTime (i+1)^2 := by
  rw [onScaleTime_sq, onScaleRankHeight, Nat.cast_add, Nat.cast_one]

private theorem onScaleTime_nonneg (n : ℕ) : 0 ≤ onScaleTime n :=
  Real.rpow_nonneg (by positivity) _

private theorem onScaleTime_mono : Monotone onScaleTime := by
  intro k n h
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr h) (by norm_num)

private theorem onScaleRegularEvent_mono_bounds {i : ℕ} {D E : Set ℝ} {B B' v v' : ℝ}
    (hD : D ⊆ E) (hB : B ≤ B') (hv : v ≤ v') :
    onScaleRegularEvent i E B v ⊆ onScaleRegularEvent i D B' v' := by
  intro L h t ht s hs
  apply (h t (hD ht) s (hD hs)).trans
  unfold regularAllowance
  have hS := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hv (abs_nonneg (s-t)))
  have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB
    (show 0 ≤ ((i : ℝ)+1) ^ (1/3 : ℝ) from Real.rpow_nonneg (by positivity) _))
    (abs_nonneg (s-t))
  linarith

private theorem onScaleGapEvent_mono_bounds {n : ℕ} {D E : Set ℝ} {R R' : ℝ}
    (hD : D ⊆ E) (hR : R ≤ R') :
    onScaleGapEvent n E R ⊆ onScaleGapEvent n D R' := by
  intro L h i j hij hj t ht
  apply (h i j hij hj t (hD ht)).trans
  unfold gapAllowance
  have hj' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij.le 1
  have hh : onScaleRankHeight i ≤ onScaleRankHeight j :=
    Real.rpow_le_rpow (by positivity) hj' (by norm_num)
  exact add_le_add_left (mul_le_mul_of_nonneg_right hR (sub_nonneg.mpr hh)) _

private theorem mediumScaleEvent_rank {n : ℕ} {A B : ℝ} {i : ℕ}
    (hB : 0 < B) (hlo : (n : ℝ)/B ≤ i+1) (hhi : (i : ℝ)+1 ≤ B*n) :
    mediumScaleEvent n A B ⊆ mediumEvent i (onScaleRankHeight i/100)
      (450*onScaleRankHeight i) (onScaleInterval n A) := by
  intro L hL
  have hh : i+1 ∈ Icc ⌊(n : ℝ)/B⌋₊ ⌊B*(n : ℝ)⌋₊ := by
    refine ⟨?_, Nat.le_floor ?_⟩
    · exact Nat.cast_le.mp ((Nat.floor_le (div_nonneg (by positivity) hB.le)).trans
        (by simpa only [Nat.cast_add, Nat.cast_one] using hlo))
    · simpa only [Nat.cast_add, Nat.cast_one] using hhi
  have h := mem_iInter.mp hL i
  rwa [if_pos hh] at h

private def ScaleBand (n : ℕ) (B : ℝ) (i : ℕ) : Prop :=
  i+1 ∈ Icc ⌈(n : ℝ)/B⌉₊ ⌊B*(n : ℝ)⌋₊

private theorem scaleBand_real (n : ℕ) {B : ℝ} {i : ℕ} (hB : 0 < B)
    (h : ScaleBand n B i) :
    (n : ℝ) ≤ B*((i : ℝ)+1) ∧ (i : ℝ)+1 ≤ B*n := by
  change i+1 ∈ Icc ⌈(n : ℝ)/B⌉₊ ⌊B*(n : ℝ)⌋₊ at h
  have hlo := Nat.ceil_le.mp h.1
  have hhi := (Nat.cast_le.mpr h.2).trans (Nat.floor_le (mul_nonneg hB.le (by positivity)))
  push_cast at hlo hhi
  exact ⟨by simpa only [mul_comm B] using (div_le_iff₀ hB).mp hlo, hhi⟩

private theorem measure_onScale_failure_le
    {μ : Measure Ensemble} {n : ℕ} {A B R : ℝ}
    {E M : Set Ensemble} {p q : ℝ≥0∞}
    (hMed : ∀ i, ScaleBand n B i → M ⊆ mediumEvent i (onScaleRankHeight i / 100)
      (450 * onScaleRankHeight i) (onScaleInterval n (3*A)))
    (hReg : ∀ i, ScaleBand n B i →
      μ (E ∩ M ∩ (onScaleRegularEvent i (onScaleInterval n A) (1000*A*B) (B*n))ᶜ) ≤ p)
    (hGap : μ (E ∩ M ∩ (onScaleGapEvent n (onScaleInterval n A) R)ᶜ) ≤ q) :
    μ (E ∩ (onScaleEvent n A B R)ᶜ) ≤ μ (E ∩ Mᶜ) + (⌊B*(n : ℝ)⌋₊ : ℝ≥0∞) * p + q := by
  classical
  let J := Finset.range ⌊B*(n : ℝ)⌋₊
  let G := onScaleGapEvent n (onScaleInterval n A) R
  let D (i : ℕ) := if ScaleBand n B i then
    E ∩ M ∩ (onScaleRegularEvent i (onScaleInterval n A) (1000*A*B) (B*n))ᶜ else ∅
  have hSplit : E ∩ (onScaleEvent n A B R)ᶜ ⊆
      ((E ∩ Mᶜ) ∪ (⋃ i ∈ J, D i)) ∪ (E ∩ M ∩ Gᶜ) := by
    rintro L ⟨hE, hFail⟩
    by_cases hM : L ∈ M
    swap
    · exact Or.inl (Or.inl ⟨hE,hM⟩)
    by_cases hG : L ∈ G
    swap
    · exact Or.inr ⟨⟨hE,hM⟩,hG⟩
    have hN : ¬ ∀ i : ℕ, L ∈ (if i+1 ∈ Icc ⌈(n : ℝ)/B⌉₊ ⌊B*(n : ℝ)⌋₊ then
        mediumEvent i (onScaleRankHeight i/100) (450*onScaleRankHeight i)
          (onScaleInterval n (3*A)) ∩
        onScaleRegularEvent i (onScaleInterval n A) (1000*A*B) (B*n) else univ) :=
      fun h => hFail ⟨mem_iInter.mpr h,hG⟩
    push_neg at hN
    obtain ⟨i, hi⟩ := hN
    have hBand : ScaleBand n B i := by
      by_contra h
      have hh : i+1 ∉ Icc ⌈(n : ℝ)/B⌉₊ ⌊B*(n : ℝ)⌋₊ := h
      exact hi (by rw [if_neg hh]; exact mem_univ L)
    have hh : i+1 ∈ Icc ⌈(n : ℝ)/B⌉₊ ⌊B*(n : ℝ)⌋₊ := hBand
    rw [if_pos hh] at hi
    have hBad : L ∉ onScaleRegularEvent i (onScaleInterval n A) (1000*A*B) (B*n) :=
      fun hr => hi ⟨hMed i hBand hM, hr⟩
    have hIndex : i ∈ J := Finset.mem_range.mpr (Nat.lt_of_succ_le hBand.2)
    exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i,hIndex,by
      simp only [D, if_pos hBand]
      exact ⟨⟨hE,hM⟩,hBad⟩⟩))
  have hD (i : ℕ) : μ (D i) ≤ p := by
    by_cases hBand : ScaleBand n B i
    · simpa only [D, if_pos hBand] using hReg i hBand
    · simp [D,hBand]
  have hUnion : μ (⋃ i ∈ J, D i) ≤ (⌊B*(n : ℝ)⌋₊ : ℝ≥0∞) * p := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun i _ => hD i).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    simp [J]
  exact ((measure_mono hSplit).trans (measure_union_le _ _)).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add_right hUnion _)) hGap)

private theorem onScaleEvent_mono_radius {n : ℕ} {A B R R' : ℝ} (h : R ≤ R') :
    onScaleEvent n A B R ⊆ onScaleEvent n A B R' :=
  fun _ hL => ⟨hL.1, onScaleGapEvent_mono_bounds (subset_refl _) h hL.2⟩

private theorem eventual_poly_absorbs_reg_tail {B : ℝ} (hB : 1 ≤ B) :
    ∀ᶠ n : ℕ in atTop,
      (∀ i, ScaleBand n B i → Real.exp (-(Real.log ((i : ℝ)+1))^2) ≤
        Real.exp (-(1/4 : ℝ)*(Real.log n)^2)) ∧
      (n : ℝ) * Real.exp (-(1/4 : ℝ)*(Real.log n)^2) ≤
        Real.exp (-(1/8 : ℝ)*(Real.log n)^2) := by
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hLog.eventually_ge_atTop (2 * Real.log B), hLog.eventually_ge_atTop 8,
    eventually_gt_atTop (0 : ℕ)] with n hLarge hEight hn
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hl0 : 0 ≤ Real.log (n : ℝ) := by linarith
  constructor
  · intro i hi
    have hlog := Real.log_le_log hnR (scaleBand_real n (by linarith) hi).1
    rw [Real.log_mul (by linarith : B ≠ 0) (by positivity)] at hlog
    have hh : Real.log (n : ℝ) / 2 ≤ Real.log ((i : ℝ)+1) := by linarith
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ Real.log ((i : ℝ)+1) + Real.log (n : ℝ) / 2 from
        add_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i])) (by positivity))]
  · nth_rw 1 [← Real.exp_log hnR]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hEight) hl0]

set_option maxHeartbeats 2000000 in
private theorem eventually_onScale_failure_bound_of_parts {μ : Measure Ensemble}
    (hMedium : HasMediumScaleEstimates μ) (hReg : HasRegularEstimates μ)
    (hGap : HasGapEstimates μ) {A B : ℝ} (hA : 2 ≤ A) (hB : 2 ≤ B) :
    ∃ K > 0, ∃ c > 0, ∃ C₁ > 1, ∃ C₂ > 1,
      ∀ᶠ n : ℕ in atTop,
        μ (topEvent (C₁⁻¹ * onScaleTime n^2) (onScaleInterval n C₂) ∩
          (onScaleEvent n A B C₂)ᶜ) ≤ ENNReal.ofReal (K * Real.exp (-c*(Real.log n)^2)) := by
  let Ag₀ := max 1000 (2*A)
  have hAg₀ : 1000 ≤ Ag₀ := le_max_left _ _
  obtain ⟨cg, hcg, Ag, hAg, Rg, hRg, hG⟩ := hGap Ag₀ (by linarith)
  obtain ⟨Cr, hCr, hR⟩ := hReg (A*B)
    (by nlinarith only [hA,hB,mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)]) 900 (by norm_num)
  let U := 20 + 3*(A*B)*B + 2*Ag
  let M := 2*B + 2
  have hAgpos' : 0 < Ag := by linarith
  have hU : 20 ≤ U := by
    have hAB : 0 ≤ 3*(A*B)*B := by positivity
    dsimp [U]
    linarith
  have hM : 1 ≤ M := by dsimp [M]; linarith
  obtain ⟨Cm, hCm, hME⟩ := hMedium U hU M hM
  let C₁ := 200*M
  let C₂ := 10*U*M+Rg+1
  let c := min (1/8 : ℝ) cg
  let K := Cm + B*Cr + cg⁻¹
  have hc : 0 < c := lt_min (by norm_num) hcg
  have hK : 0 < K := by dsimp [K]; positivity
  have hC₁ : 1 < C₁ := by dsimp [C₁]; linarith
  have hC₂ : 1 < C₂ := by
    have h : 0 ≤ 10*U*M := by positivity
    dsimp [C₂]
    linarith
  refine ⟨K,hK,c,hc,C₁,hC₁,C₂,hC₂,?_⟩
  have hDomain : 10*U*M ≤ C₂ := by dsimp [C₂]; linarith
  have hUC : U ≤ C₂ :=
    (show U ≤ 10*U*M by nlinarith only [mul_nonneg (sub_nonneg.mpr hM) (show 0 ≤ U by linarith), hU]).trans
      hDomain
  have hBM : B ≤ M := by dsimp [M]; linarith
  have hBMc : B ≤ C₁ := hBM.trans (by dsimp [C₁]; linarith)
  filter_upwards [eventual_poly_absorbs_reg_tail (show 1 ≤ B by linarith),
    eventually_gt_atTop (0 : ℕ)] with n hDecay hn
  let S := onScaleTime n
  let E := topEvent (C₁⁻¹*S^2) (onScaleInterval n C₂)
  let F := mediumScaleEvent n U M
  have hS : 0 ≤ S := onScaleTime_nonneg _
  have hTopM : E ⊆ topEvent (onScaleTime n^2 / (200*M)) (onScaleInterval n (10*U*M)) := by
    apply topEvent_mono
    · change C₁⁻¹*S^2 ≤ S^2/(200*M)
      rw [div_eq_mul_inv, mul_comm]
    · exact onScaleInterval_subset_of_mul_le (mul_le_mul_of_nonneg_right hDomain hS)
  have hMF : μ (E ∩ Fᶜ) ≤ ENNReal.ofReal (Cm * Real.exp (-(Real.log n)^2)) :=
    (measure_mono (inter_subset_inter_left _ hTopM)).trans (hME n hn)
  have hF (i : ℕ) (hi : ScaleBand n B i) :
      F ⊆ mediumEvent i (onScaleRankHeight i / 100) (450 * onScaleRankHeight i)
        (onScaleInterval n (3*A)) := by
    obtain ⟨hlo,hhi⟩ := scaleBand_real n (by linarith) hi
    have hLow : (n : ℝ)/M ≤ (i : ℝ)+1 := (div_le_iff₀ (by linarith : 0 < M)).2 (by
      rw [mul_comm _ M]
      exact hlo.trans (mul_le_mul_of_nonneg_right hBM (by positivity)))
    have hHigh := hhi.trans (mul_le_mul_of_nonneg_right hBM (Nat.cast_nonneg n))
    have hInt : 3*A ≤ U := by
      have hU' : 3*(A*B)*B ≤ U := by dsimp [U]; linarith [show 0 < Ag by linarith]
      calc
        3*A ≤ 3*(A*B)*B := by
          nlinarith only [mul_nonneg (show 0 ≤ A by linarith)
            (show 0 ≤ B^2-1 by nlinarith only [hB,sq_nonneg (B-1)])]
        _ ≤ _ := hU'
    exact (mediumScaleEvent_rank (by linarith : 0 < M) hLow hHigh).trans
      (mediumEvent_mono_bounds (onScaleInterval_subset_of_mul_le
        (mul_le_mul_of_nonneg_right hInt hS)) le_rfl le_rfl)
  have hRF (i : ℕ) (hi : ScaleBand n B i) :
      μ (E ∩ F ∩ (onScaleRegularEvent i (onScaleInterval n A) (1000*A*B) (B*n))ᶜ) ≤
        ENNReal.ofReal (Cr * Real.exp (-(1/4 : ℝ)*(Real.log n)^2)) := by
    let k := i+1
    let T := onScaleTime k
    have hT : 0 ≤ T := onScaleTime_nonneg k
    obtain ⟨hlo,hhi⟩ := scaleBand_real n (by linarith) hi
    have hlo' : (n : ℝ) ≤ B*k := by simpa only [k,Nat.cast_add,Nat.cast_one] using hlo
    have hhi' : (k : ℝ) ≤ B*n := by simpa only [k,Nat.cast_add,Nat.cast_one] using hhi
    have hSt : S ≤ B*T := nat_rpow_le_factor (by linarith) (by norm_num) (by norm_num) hlo'
    have hTs : T ≤ B*S := nat_rpow_le_factor (by linarith) (by norm_num) (by norm_num) hhi'
    have hSt2 : S^2 ≤ B*T^2 := by
      dsimp [S,T]
      rw [onScaleTime_sq, onScaleTime_sq]
      exact nat_rpow_le_factor (by linarith) (by norm_num) (by norm_num) hlo'
    have hRegSmall : onScaleRegularEvent i (onScaleInterval k (A*B)) (3*(2*(A*B)+900)) k ⊆
        onScaleRegularEvent i (onScaleInterval n A) (1000*A*B) (B*n) := by
      apply onScaleRegularEvent_mono_bounds
      · apply onScaleInterval_subset_of_mul_le
        nlinarith only [mul_nonneg (show 0 ≤ A by linarith) (sub_nonneg.mpr hSt)]
      · have hh : 4 ≤ A*B := by
          nlinarith only [hA,hB,mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)]
        linarith
      · exact hhi'
    have hRegInt : 3*(A*B)*T ≤ U*S := by
      have hU' : 3*(A*B)*B ≤ U := by dsimp [U]; linarith [show 0 < Ag by linarith]
      nlinarith only [mul_nonneg (show 0 ≤ 3*(A*B) by positivity) (sub_nonneg.mpr hTs),
        mul_nonneg (sub_nonneg.mpr hU') hS]
    have hTopR : E ⊆ topEvent (T^2) (onScaleInterval k (3*(A*B))) := by
      apply topEvent_mono
      · have hCoeff : C₁⁻¹ * B ≤ 1 := by
          rw [mul_comm, ← div_eq_mul_inv]
          exact (div_le_one (by linarith : 0 < C₁)).2 hBMc
        calc
          C₁⁻¹*S^2 ≤ C₁⁻¹*(B*T^2) := mul_le_mul_of_nonneg_left hSt2 (inv_nonneg.mpr (by linarith))
          _ = (C₁⁻¹*B)*T^2 := by ring
          _ ≤ T^2 := mul_le_of_le_one_left (sq_nonneg _) hCoeff
      · exact onScaleInterval_subset_of_mul_le
          (hRegInt.trans (mul_le_mul_of_nonneg_right hUC hS))
    have hMN : (n : ℝ)/M ≤ ((i+1 : ℕ) : ℝ)+1 := by
      have h : (n : ℝ)/M ≤ (i : ℝ)+1 := (div_le_iff₀ (by linarith : 0 < M)).2 (by
        rw [mul_comm _ M]
        exact hlo.trans (mul_le_mul_of_nonneg_right hBM (by positivity)))
      push_cast
      linarith
    have hMQ : ((i+1 : ℕ) : ℝ)+1 ≤ M*n := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hh : B+1 ≤ M := by dsimp [M]; linarith
      have hZ := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) n)
      push_cast
      linarith only [hhi,hn1,hZ]
    have hRank : onScaleRankHeight (i+1) ≤ 2*T^2 := by
      dsimp [T,k]
      rw [rankHeight_eq_time_sq, onScaleTime_sq, onScaleTime_sq]
      apply nat_rpow_le_factor (by norm_num) (by norm_num) (by norm_num)
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) i]
    have hMedR : F ⊆ mediumEvent (i+1) (-900*T^2) (900*T^2) (onScaleInterval k (3*(A*B))) :=
      (mediumScaleEvent_rank (by linarith : 0 < M) hMN hMQ).trans
      (mediumEvent_mono_bounds (onScaleInterval_subset_of_mul_le hRegInt)
        (by
          have h : 0 ≤ onScaleRankHeight (i+1) := Real.rpow_nonneg (by positivity) _
          linarith only [sq_nonneg T,h]) (by linarith only [hRank]))
    have hSub : E ∩ F ∩ (onScaleRegularEvent i (onScaleInterval n A)
        (1000*A*B) (B*n))ᶜ ⊆
        (onScaleRegularEvent i (onScaleInterval k (A*B)) (3*(2*(A*B)+900)) k)ᶜ ∩
          topEvent (T^2) (onScaleInterval k (3*(A*B))) ∩
          mediumEvent (i+1) (-900*T^2) (900*T^2) (onScaleInterval k (3*(A*B))) := by
      rintro L ⟨⟨hE,hF⟩,hBad⟩
      exact ⟨⟨fun h => hBad (hRegSmall h), hTopR hE⟩, hMedR hF⟩
    refine (measure_mono hSub).trans ((hR i).trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_left (by
      simpa only [k,Nat.cast_add,Nat.cast_one] using hDecay.1 i hi) (by linarith)
  have hGF : μ (E ∩ F ∩ (onScaleGapEvent n (onScaleInterval n A) C₂)ᶜ) ≤
      ENNReal.ofReal (cg⁻¹*Real.exp (-cg*(Real.log n)^2)) := by
    let j := 2*n - 1
    let k := 2*n
    let T := onScaleTime k
    have hj : j+1 = k := by dsimp [j,k]; omega
    have hk : k/2 = n := by simp [k,Nat.mul_comm]
    have hT : 0 ≤ T := onScaleTime_nonneg _
    have hTk : T ≤ 2*S := nat_rpow_le_factor (by norm_num) (by norm_num) (by norm_num)
      (by simp [k])
    have hST : S ≤ T := onScaleTime_mono (by dsimp [k]; omega)
    have hAgpos : 0 ≤ Ag := by linarith
    have hLen : Ag*T ≤ U*S := by
      have hu : 2*Ag ≤ U := by dsimp [U]; nlinarith only [show 0 ≤ 3*(A*B)*B by positivity]
      nlinarith only [mul_nonneg hAgpos (sub_nonneg.mpr hTk), mul_nonneg (sub_nonneg.mpr hu) hS]
    have hTopG : E ⊆ topEvent (Ag₀*T^2) (onScaleEndpoints k Ag) := by
      apply topEvent_mono
      · calc
          C₁⁻¹*S^2 ≤ S^2 := mul_le_of_le_one_left (sq_nonneg _)
            ((inv_le_one₀ (by linarith : 0 < C₁)).2 hC₁.le)
          _ ≤ T^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hST) (add_nonneg hS hT)]
          _ ≤ Ag₀*T^2 := le_mul_of_one_le_left (sq_nonneg _) (by linarith)
      · exact onScaleEndpoints_subset_of_mul_le hAgpos
          (hLen.trans (mul_le_mul_of_nonneg_right hUC hS))
    have hJ : (j : ℝ)+1 = k := by exact_mod_cast hj
    have hMj : (n : ℝ)/M ≤ (j : ℝ)+1 := by
      rw [hJ]
      have h : (n : ℝ) / M ≤ n := (div_le_iff₀ (by linarith : 0 < M)).2
        (le_mul_of_one_le_right (Nat.cast_nonneg n) hM)
      dsimp [k]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hMhi : (j : ℝ)+1 ≤ M*n := by
      rw [hJ]
      dsimp [k]
      push_cast
      exact mul_le_mul_of_nonneg_right (by dsimp [M]; linarith : 2 ≤ M) (Nat.cast_nonneg n)
    have hMedG : F ⊆ mediumEvent j (-Ag₀*T^2) (Ag₀*T^2) (onScaleEndpoints k Ag) := by
      apply (mediumScaleEvent_rank (by linarith : 0 < M) hMj hMhi).trans
      apply mediumEvent_mono_bounds (onScaleEndpoints_subset_of_mul_le hAgpos hLen)
      · rw [rankHeight_eq_time_sq, hj]
        have hAg₀' : 0 ≤ Ag₀ := by linarith
        nlinarith only [mul_nonneg hAg₀' (sq_nonneg T), sq_nonneg T]
      · rw [rankHeight_eq_time_sq, hj]
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have hGapG : onScaleGapEvent (k/2) (onScaleInterval k (Ag/2)) Rg ⊆
        onScaleGapEvent n (onScaleInterval n A) C₂ := by
      rw [hk]
      apply onScaleGapEvent_mono_bounds
      · apply onScaleInterval_subset_of_mul_le
        have hh : A ≤ Ag/2 := by linarith [le_max_right (1000 : ℝ) (2*A)]
        nlinarith only [mul_nonneg (show 0 ≤ A by linarith) (sub_nonneg.mpr hST),
          mul_nonneg (sub_nonneg.mpr hh) hT]
      · dsimp [C₂]
        have : 0 ≤ 10*U*M := by positivity
        linarith
    have hSub : E ∩ F ∩ (onScaleGapEvent n (onScaleInterval n A) C₂)ᶜ ⊆
        topEvent (Ag₀*T^2) (onScaleEndpoints k Ag) ∩
          mediumEvent j (-Ag₀*T^2) (Ag₀*T^2) (onScaleEndpoints k Ag) ∩
          (onScaleGapEvent (k/2) (onScaleInterval k (Ag/2)) Rg)ᶜ := by
      rintro L ⟨⟨hE,hM⟩,hBad⟩
      exact ⟨⟨hTopG hE,hMedG hM⟩,fun h => hBad (hGapG h)⟩
    have hg := hG j
    dsimp only at hg
    rw [hj] at hg
    refine (measure_mono hSub).trans (hg.trans (ENNReal.ofReal_le_ofReal ?_))
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hcg.le)
    apply Real.exp_le_exp.mpr
    have hLog : Real.log (n : ℝ) ≤ Real.log (k : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr (by dsimp [k]; omega))
    have hnlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hlog2 : (Real.log (n : ℝ))^2 ≤ (Real.log (k : ℝ))^2 :=
      pow_le_pow_left₀ hnlog hLog 2
    exact mul_le_mul_of_nonpos_left hlog2 (neg_nonpos.mpr hcg.le)
  have hFailed := measure_onScale_failure_le (μ := μ) hF hRF hGF
  have hCount : (⌊B*(n : ℝ)⌋₊ : ℝ≥0∞) ≤ ENNReal.ofReal (B*n) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le (by positivity))
  have hRF' : (⌊B*(n : ℝ)⌋₊ : ℝ≥0∞) *
        ENNReal.ofReal (Cr * Real.exp (-(1/4 : ℝ)*(Real.log n)^2)) ≤
      ENNReal.ofReal (B*Cr*Real.exp (-(1/8 : ℝ)*(Real.log n)^2)) := by
    have hScale : (⌊B*(n : ℝ)⌋₊ : ℝ≥0∞) *
        ENNReal.ofReal (Cr * Real.exp (-(1/4 : ℝ)*(Real.log n)^2)) ≤
        ENNReal.ofReal (B*n) * ENNReal.ofReal (Cr * Real.exp (-(1/4 : ℝ)*(Real.log n)^2)) := by
      gcongr
    refine hScale.trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (B*Cr) * ((n : ℝ) * Real.exp (-(1/4 : ℝ)*(Real.log n)^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hDecay.2 (by positivity)
  -- The choice of exponent accommodates all three terms.
  have hRate {a : ℝ} (ha : c ≤ a) :
      Real.exp (-a*(Real.log n)^2) ≤ Real.exp (-c*(Real.log n)^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) (sq_nonneg _))
  apply hFailed.trans
  calc
    _ ≤ ENNReal.ofReal (Cm * Real.exp (-(Real.log n)^2) +
        B*Cr*Real.exp (-(1/8 : ℝ)*(Real.log n)^2) + cg⁻¹*Real.exp (-cg*(Real.log n)^2)) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add_left (add_le_add hMF hRF') _
    _ ≤ ENNReal.ofReal (K*Real.exp (-c*(Real.log n)^2)) := by
      apply ENNReal.ofReal_le_ofReal
      have hOne : c ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have h1 := mul_le_mul_of_nonneg_left (hRate hOne) (show 0 ≤ Cm by linarith)
      have h2 := mul_le_mul_of_nonneg_left (hRate (min_le_left _ _)) (show 0 ≤ B*Cr by positivity)
      have h3 := mul_le_mul_of_nonneg_left (hRate (min_le_right _ _)) (inv_nonneg.mpr hcg.le)
      dsimp [K]
      rw [add_mul, add_mul]
      rw [neg_one_mul] at h1
      exact add_le_add (add_le_add h1 h2) h3

theorem absorb_constants_in_exp_log_tail
    {p : ℕ → ℝ≥0∞} (hp : ∀ n, p n ≤ 1)
    {K c : ℝ} (hK : 0 < K) (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, p n ≤ ENNReal.ofReal (K * Real.exp (-c*(Real.log n)^2))) :
    ∃ d > 0, ∀ n : ℕ, 0 < n → p n ≤ ENNReal.ofReal (d⁻¹ * Real.exp (-d*(Real.log n)^2)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let D := (Real.log ((max 1 N : ℕ) : ℝ))^2 + 1
  let d := min c (min K⁻¹ (min D⁻¹ (Real.exp 1)⁻¹))
  have hD : 0 < D := by dsimp [D]; positivity
  have hd : 0 < d := lt_min hc (lt_min (inv_pos.mpr hK) (lt_min (inv_pos.mpr hD) (by positivity)))
  have hdc : d ≤ c := min_le_left _ _
  have hdK : d ≤ K⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have hdD : d ≤ D⁻¹ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdE : d ≤ (Real.exp 1)⁻¹ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hK' : K ≤ d⁻¹ := by
    simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr hK) hd).2 hdK
  have hE' : Real.exp 1 ≤ d⁻¹ := by
    simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr (Real.exp_pos 1)) hd).2 hdE
  refine ⟨d,hd,fun n hn => ?_⟩
  by_cases hLarge : N ≤ n
  · apply (hN n hLarge).trans
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul hK' (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hdc) (sq_nonneg _))) (Real.exp_nonneg _) (inv_nonneg.mpr hd.le)
  · have hLog : Real.log (n : ℝ) ≤ Real.log ((max 1 N : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr (by omega))
    have hL : (Real.log (n : ℝ))^2 ≤ D :=
      (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hn)) hLog 2).trans (by dsimp [D]; linarith)
    have hOne : d * (Real.log (n : ℝ))^2 ≤ 1 := by
      calc
        _ ≤ d*D := mul_le_mul_of_nonneg_left hL hd.le
        _ ≤ D⁻¹ * D := mul_le_mul_of_nonneg_right hdD hD.le
        _ = 1 := inv_mul_cancel₀ hD.ne'
    have hBound : 1 ≤ d⁻¹ * Real.exp (-d*(Real.log n)^2) := by
      calc
        1 = Real.exp 1 * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
        _ ≤ _ := mul_le_mul hE' (Real.exp_le_exp.mpr (by linarith))
          (Real.exp_nonneg _) (inv_nonneg.mpr hd.le)
    exact (hp n).trans (by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hBound)

/-- Theorem 3.8 from the three estimates used in Section 7.1. -/
theorem hasOnScaleEstimates_of_parts
    {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hMedium : HasMediumScaleEstimates μ) (hReg : HasRegularEstimates μ)
    (hGap : HasGapEstimates μ) :
    HasOnScaleEstimates μ := by
  intro A hA B hB
  obtain ⟨K,hK,c,hc,C₁,hC₁,C₂,hC₂,h⟩ :=
    eventually_onScale_failure_bound_of_parts hMedium hReg hGap hA hB
  obtain ⟨d,hd,hD⟩ := absorb_constants_in_exp_log_tail (fun _ => prob_le_one) hK hc h
  refine ⟨d,hd,C₁,hC₁,C₂,hC₂,fun R hR n hn => ?_⟩
  exact (measure_mono (inter_subset_inter_right _ (compl_subset_compl.mpr
    (onScaleEvent_mono_radius hR)))).trans (hD n hn)

end

end AggarwalHuang
