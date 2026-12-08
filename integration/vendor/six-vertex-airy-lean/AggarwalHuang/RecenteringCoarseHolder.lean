import AggarwalHuang.RecenteringRegularEstimates

/-!
# The coarse Hölder bound from the wall estimate in Lemma 4.10

The tuning coefficient is (k^2). In Lemma 4.10 this gives a
probability bound (exp(-c k^4)) and a threshold bounded by
(k^5 |t-s|^{1/3}) on the paper's resampling interval.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

def interiorHolderAllowance (D M Q κ d : ℝ) : ℝ :=
  Real.sqrt d * (Q*Real.log (2*D/d) + κ⁻¹*D*(M+Q))^2

/-- The bottom curve case of Lemma 4.10 after removing its endpoint chord. -/
def HasCenteredBridgeInteriorHolder : Prop :=
  ∃ c > 0, ∃ C > 1, ∀ (i : ℕ) (a b : ℝ), a < b →
    ∀ (M Q κ : ℝ), 1 ≤ M → 1 ≤ Q → 0 < κ → κ < min ((b-a)/2) 1 →
    ∀ L : Ensemble, StrictlyOrdered L → L i a = 0 → L i b = 0 →
      (∀ t ∈ Icc a b, L (i+1) t ≤ M*Real.sqrt (b-a)) →
      0 < blockBridgeMeasure 1 a b 0 i L {Z | AcceptsBlock a b 0 i L Z} →
      avoidanceBlockMeasure 1 a b 0 i L
        {Z | ∃ u v : UnitTime, a+κ ≤ physicalTime a b u ∧
          physicalTime a b u < physicalTime a b v ∧ physicalTime a b v ≤ b-κ ∧
          interiorHolderAllowance (b-a) M Q κ (physicalTime a b v-physicalTime a b u) <
            |Z (Fin.last i) v-Z (Fin.last i) u|} ≤
          ENNReal.ofReal (C*Real.exp (C*((i : ℝ)+1)-c*Q^2))

private theorem log_sq_mul_rpow_le {d D : ℝ} (hd : 0 < d) (hle : d ≤ 2*D) :
    d^(1/6 : ℝ) * (Real.log (2*D/d))^2 ≤ 144*(2*D)^(1/6 : ℝ) := by
  let r := 2*D/d
  have hr₁ : 1 ≤ r := (le_div_iff₀ hd).2 (by simpa only [one_mul] using hle)
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  have hL : Real.log r ≤ 12*r^(1/12 : ℝ) := by
    have hh := Real.add_one_le_exp ((Real.log r)/12)
    rw [Real.rpow_def_of_pos hr]
    rw [show Real.log r*(1/12 : ℝ) = Real.log r/12 by ring]
    linarith
  have hSq := pow_le_pow_left₀ (Real.log_nonneg hr₁) hL 2
  have hMul : d*r = 2*D := by dsimp [r]; field_simp [hd.ne']
  have hEq : (12*r^(1/12 : ℝ))^2 = 144*r^(1/6 : ℝ) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hr.le]
    norm_num
  rw [hEq] at hSq
  change d^(1/6 : ℝ)*(Real.log r)^2 ≤ _
  calc
    _ ≤ d^(1/6 : ℝ)*(144*r^(1/6 : ℝ)) :=
      mul_le_mul_of_nonneg_left hSq (Real.rpow_nonneg hd.le _)
    _ = 144*(d^(1/6 : ℝ)*r^(1/6 : ℝ)) := by ring
    _ = _ := by rw [← Real.mul_rpow hd.le hr.le, hMul]

set_option maxHeartbeats 1200000 in
private theorem coarseAllowance_power_bound {A M₀ k d : ℝ} (hA : 1 ≤ A) (hM : 0 ≤ M₀)
    (hk : 1 ≤ k) (hd : 0 < d) (hdD : d ≤ 6*A*k^(1/3 : ℝ)) :
    interiorHolderAllowance (6*A*k^(1/3 : ℝ)) (M₀*k^(2/3 : ℝ)) (k^2) (1/2) d ≤
      (288+2*(12*A*(M₀+1))^2)*(12*A)^(1/6 : ℝ)*k^(85/18 : ℝ)*d^(1/3 : ℝ) := by
  let T := 6*A*k^(1/3 : ℝ)
  let r := Real.log (2*T/d)
  let x := k^2*r
  let y := 2*T*(M₀*k^(2/3 : ℝ)+k^2)
  let P := 12*A*(M₀+1)
  let D := (12*A)^(1/6 : ℝ)
  have hk₀ : 0 < k := zero_lt_one.trans_le hk
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hdT : d ≤ 2*T := hdD.trans (by linarith)
  have hTD : (2*T)^(1/6 : ℝ) = D*k^(1/18 : ℝ) := by
    dsimp [T,D]
    rw [show 2*(6*A*k^(1/3 : ℝ)) = (12*A)*k^(1/3 : ℝ) by ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hk₀.le]
    norm_num
  have hr : d^(1/6 : ℝ)*r^2 ≤ 144*(D*k^(1/18 : ℝ)) := by
    rw [← hTD]
    exact log_sq_mul_rpow_le hd hdT
  have hdP : d^(1/6 : ℝ) ≤ D*k^(1/18 : ℝ) :=
    (Real.rpow_le_rpow hd.le hdT (by norm_num)).trans_eq hTD
  have hYP : 0 ≤ y := by dsimp [y]; positivity
  have hY : y ≤ P*k^(7/3 : ℝ) := by
    have hSq : k^(2/3 : ℝ) ≤ k^(2 : ℕ) := by
      simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hk (by norm_num : (2/3 : ℝ) ≤ ↑(2 : ℕ))
    have hMul : M₀*k^(2/3 : ℝ)+k^2 ≤ (M₀+1)*k^2 := by
      rw [add_mul,one_mul]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hSq hM) _
    calc
      y ≤ 2*T*((M₀+1)*k^2) := mul_le_mul_of_nonneg_left hMul (by positivity)
      _ = P*(k^(1/3 : ℝ)*k^(2 : ℕ)) := by dsimp [T,P]; ring
      _ = _ := by rw [← Real.rpow_natCast,← Real.rpow_add hk₀]; norm_num
  have hXTerm : d^(1/6 : ℝ)*x^2 ≤ 144*D*k^(85/18 : ℝ) := by
    have hEq : x^2 = k^4*r^2 := by dsimp [x]; rw [mul_pow,← pow_mul]
    rw [hEq]
    calc
      _ = k^4*(d^(1/6 : ℝ)*r^2) := by ring
      _ ≤ k^4*(144*(D*k^(1/18 : ℝ))) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = 144*D*k^(73/18 : ℝ) := by
        rw [show k^4*(144*(D*k^(1/18 : ℝ))) = 144*D*(k^4*k^(1/18 : ℝ)) by ring,
          ← Real.rpow_natCast, ← Real.rpow_add hk₀]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk (by norm_num)) (by positivity)
  have hYTerm : d^(1/6 : ℝ)*y^2 ≤ P^2*D*k^(85/18 : ℝ) := by
    have hSq := pow_le_pow_left₀ hYP hY 2
    have hRight : d^(1/6 : ℝ)*y^2 ≤ (D*k^(1/18 : ℝ))*(P*k^(7/3 : ℝ))^2 :=
      mul_le_mul hdP hSq (sq_nonneg y) (by positivity)
    refine hRight.trans_eq ?_
    rw [mul_pow, ← Real.rpow_mul_natCast hk₀.le]
    rw [show D*k^(1/18 : ℝ)*(P^2*k^((7/3 : ℝ)*(2 : ℕ))) =
      P^2*D*(k^(1/18 : ℝ)*k^((7/3 : ℝ)*(2 : ℕ))) by ring]
    rw [← Real.rpow_add hk₀]
    norm_num
  have hAll : d^(1/6 : ℝ)*(x+y)^2 ≤ (288+2*P^2)*D*k^(85/18 : ℝ) := by
    nlinarith only [hXTerm,hYTerm,mul_nonneg (Real.rpow_nonneg hd.le (1/6 : ℝ)) (sq_nonneg (x-y))]
  have hRoot : Real.sqrt d = d^(1/6 : ℝ)*d^(1/3 : ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hd]
    norm_num
  unfold interiorHolderAllowance
  change Real.sqrt d * (k^2*r + (1/2 : ℝ)⁻¹*T*(M₀*k^(2/3 : ℝ)+k^2))^2 ≤ _
  rw [show (1/2 : ℝ)⁻¹ = 2 by norm_num,hRoot]
  exact (show (d^(1/6 : ℝ)*d^(1/3 : ℝ))*(x+y)^2 ≤ _ from by
    rw [show (d^(1/6 : ℝ)*d^(1/3 : ℝ))*(x+y)^2 =
      (d^(1/6 : ℝ)*(x+y)^2)*d^(1/3 : ℝ) by ring]
    exact mul_le_mul_of_nonneg_right hAll (Real.rpow_nonneg hd.le _))

private theorem eventually_coarseAllowance_le (A M₀ : ℝ) (hA : 1 ≤ A) (hM : 0 ≤ M₀) :
    ∀ᶠ i : ℕ in atTop, ∀ d : ℝ, 0 < d → d ≤ 6*A*onScaleTime (i+1) →
      interiorHolderAllowance (6*A*onScaleTime (i+1)) (M₀*onScaleTime (i+1)^2)
        (((i : ℝ)+1)^2) (1/2) d ≤ ((i : ℝ)+1)^5*d^(1/3 : ℝ) := by
  let C := (288+2*(12*A*(M₀+1))^2)*(12*A)^(1/6 : ℝ)
  have hT : Tendsto (fun i : ℕ => ((i : ℝ)+1)^(5/18 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop)
  filter_upwards [hT.eventually_ge_atTop C] with i hi d hd hdD
  let k := (i : ℝ)+1
  have hk : 1 ≤ k := le_add_of_nonneg_left (Nat.cast_nonneg i)
  have hS : onScaleTime (i+1) = k^(1/3 : ℝ) := by simp only [onScaleTime,Nat.cast_add,Nat.cast_one,k]
  have hS2 : onScaleTime (i+1)^2 = k^(2/3 : ℝ) := by simp only [onScaleTime_sq,Nat.cast_add,Nat.cast_one,k]
  rw [hS2,hS]
  apply (coarseAllowance_power_bound hA hM hk hd (by rwa [← hS])).trans
  have hC : C*k^(85/18 : ℝ) ≤ k^5 := by
    refine (mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg (by positivity) _)).trans_eq ?_
    rw [← Real.rpow_add (zero_lt_one.trans_le hk)]
    norm_num
  exact mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hd.le _)

def coarseEndpointExterior (i : ℕ) (A B : ℝ) : Set Ensemble :=
  topEvent (onScaleTime (i+1)^2) (onScaleEndpoints (i+1) (3*A)) ∩
    mediumEvent (i+1) (-B*onScaleTime (i+1)^2) (B*onScaleTime (i+1)^2)
      (onScaleInterval (i+1) (3*A))

theorem measurableSet_coarseEndpointExterior (i : ℕ) (A B : ℝ) :
    MeasurableSet[exteriorSigma 0 i (-(3*A) * onScaleTime (i+1)) ((3*A)*onScaleTime (i+1))]
      (coarseEndpointExterior i A B) := by
  let S := onScaleTime (i+1)
  let a := -(3*A)*S
  let b := (3*A)*S
  letI : MeasurableSpace Ensemble := exteriorSigma 0 i a b
  have hTop : MeasurableSet (topEvent (S^2) (onScaleEndpoints (i+1) (3*A))) := by
    have hEq : topEvent (S^2) (onScaleEndpoints (i+1) (3*A)) =
        {L | |L 0 a + a^2/Real.sqrt 2| ≤ S^2} ∩ {L | |L 0 b + b^2/Real.sqrt 2| ≤ S^2} := by
      ext L
      rw [mem_topEvent]
      simp [onScaleEndpoints,parabolicResidual,a,b,S]
    rw [hEq]
    exact (measurableSet_le
      ((measurable_eval_exterior 0 i 0 a b a (by simp)).add_const _).abs measurable_const).inter
      (measurableSet_le ((measurable_eval_exterior 0 i 0 a b b (by simp)).add_const _).abs measurable_const)
  have hMed : MeasurableSet (mediumEvent (i+1) (-B*S^2) (B*S^2) (Icc a b)) := by
    let F (L : Ensemble) (t : ℝ) := |L (i+1) t+t^2/Real.sqrt 2|-B*S^2
    have hF (L : Ensemble) : Continuous (F L) := by dsimp [F]; fun_prop
    have hM (t : ℝ) : Measurable (fun L => F L t) :=
      (((measurable_eval_exterior 0 i (i+1) a b t (by simp)).add_const _).abs).sub_const _
    have hEq : mediumEvent (i+1) (-B*S^2) (B*S^2) (Icc a b) =
        {L | ∀ t ∈ Icc a b, F L t ≤ 0} := by
      ext L
      simp only [F, mediumEvent, mem_setOf_eq, mem_Icc, sub_nonpos, abs_le]
      constructor <;> intro h t ht <;> obtain ⟨hp,hq⟩ := h t ht <;>
        constructor <;> linarith only [hp,hq]
    rw [hEq]
    exact measurableSet_forall_continuous_nonpos_on _ F hF hM
  exact hTop.inter hMed

private theorem coarseEndpoint_medium {i : ℕ} {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    {L : Ensemble} (hO : StrictlyOrdered L) (hE : L ∈ coarseEndpointExterior i A B) :
    ∀ t ∈ onScaleEndpoints (i+1) (3*A),
      |L i t + t^2/Real.sqrt 2| ≤ B*onScaleTime (i+1)^2 := by
  let S := onScaleTime (i+1)
  let a := -(3*A)*S
  let b := (3*A)*S
  have hS : 0 < S := onScaleTime_pos (Nat.succ_pos i)
  have hAB : a ≤ b := by
    have h : 0 ≤ (3*A)*S := by positivity
    dsimp [a,b]
    linarith
  intro t ht
  have hTop := (abs_le.mp ((mem_topEvent.mp hE.1) t ht)).2
  have ht' : t ∈ Icc a b := by
    change t ∈ {a,b} at ht
    rw [mem_insert_iff,mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact ⟨le_rfl,hAB⟩
    · exact ⟨hAB,le_rfl⟩
  have hB' : L ∈ mediumEvent (i+1) (-(B*S^2)) (B*S^2) (Icc a b) := by
    simpa only [S, a, b, onScaleInterval, neg_mul] using! hE.2
  have hFloor := (abs_le.mp (medium_residual_bound hB' ht')).1
  have hOrd : StrictAnti (fun j => L j t) := strictAnti_nat_of_succ_lt (fun j => hO j t)
  have hl := hOrd.antitone (Nat.zero_le i)
  have hu := hO i t
  have hP := le_mul_of_one_le_left (sq_nonneg S) hB
  simp only [parabolicResidual,zero_mul,sub_zero] at hTop
  exact abs_le.mpr ⟨by linarith only [hFloor,hu], by linarith only [hTop,hl,hP]⟩

theorem coarseEndpoint_floorEnvelope {i : ℕ} {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    {L : Ensemble} (hO : StrictlyOrdered L) (hE : L ∈ coarseEndpointExterior i A B) :
    let S := onScaleTime (i+1)
    let a := -(3*A)*S
    let b := (3*A)*S
    ∀ t ∈ Icc a b, chordCentered i a b L (i+1) t ≤
      (9*A^2+2*B+1)*S^2*Real.sqrt (b-a) := by
  dsimp only
  let S := onScaleTime (i+1)
  let a := -(3*A)*S
  let b := (3*A)*S
  have hS : 0 < S := onScaleTime_pos (Nat.succ_pos i)
  have hS₁ : 1 ≤ S := Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) (by norm_num)
  have hT : b-a = 6*A*S := by dsimp [a,b]; ring
  have hD : 1 ≤ b-a := by rw [hT]; nlinarith only [hA,hS₁,mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hS₁)]
  have hab : a < b := sub_pos.mp (zero_lt_one.trans_le hD)
  intro t ht
  change chordCentered i a b L (i+1) t ≤ _
  have hEa := coarseEndpoint_medium hA hB hO hE a (by exact mem_insert _ _)
  have hEb := coarseEndpoint_medium hA hB hO hE b (by exact mem_insert_of_mem _ (mem_singleton _))
  let c := -B*S^2-((3*A)*S)^2/Real.sqrt 2
  have ha : c ≤ L i a := by
    have h := (abs_le.mp hEa).1
    have ha2 : a^2 = ((3*A)*S)^2 := by dsimp [a]; ring
    rw [ha2] at h
    dsimp [c]
    linarith only [h]
  have hb : c ≤ L i b := by
    have h := (abs_le.mp hEb).1
    exact by dsimp [c,b] at *; linarith only [h]
  have hFl : L (i+1) t ≤ B*S^2 := by
    have hMed : L ∈ mediumEvent (i+1) (-(B*S^2)) (B*S^2) (Icc a b) := by
      simpa only [S, a, b, onScaleInterval, neg_mul] using! hE.2
    have h := (abs_le.mp (medium_residual_bound hMed ht)).2
    linarith only [h,div_nonneg (sq_nonneg t) (Real.sqrt_nonneg 2)]
  have hθ₀ : 0 ≤ (t-a)/(b-a) := div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hab.le)
  have hθ₁ : (t-a)/(b-a) ≤ 1 := (div_le_one (sub_pos.mpr hab)).2 (sub_le_sub_right ht.2 a)
  have hChord : c ≤ L i a+(t-a)/(b-a)*(L i b-L i a) := by
    nlinarith only [mul_nonneg hθ₀ (sub_nonneg.mpr hb),
      mul_nonneg (sub_nonneg.mpr hθ₁) (sub_nonneg.mpr ha)]
  have hDiv : ((3*A)*S)^2/Real.sqrt 2 ≤ ((3*A)*S)^2 :=
    div_le_self (sq_nonneg _) ((Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num))
  have hSq : 1 ≤ Real.sqrt (b-a) :=
    (Real.le_sqrt (by norm_num) (zero_le_one.trans hD)).2 (by norm_num; exact hD)
  rw [chordCentered_eval i (i+1) hab]
  calc
    _ ≤ (9*A^2+2*B+1)*S^2 := by
      dsimp [c] at hChord
      nlinarith only [hFl,hChord,hDiv,sq_nonneg S]
    _ ≤ _ := by
      change (9*A^2+2*B+1)*S^2 ≤ (9*A^2+2*B+1)*S^2*Real.sqrt (b-a)
      exact le_mul_of_one_le_right (by positivity) hSq

private theorem coarseEndpoint_slope_abs_le {i : ℕ} {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    {L : Ensemble} (hO : StrictlyOrdered L) (hE : L ∈ coarseEndpointExterior i A B) :
    let S := onScaleTime (i+1)
    |removeChordSlope i (-(3*A)*S) ((3*A)*S) L| ≤ B*S := by
  let S := onScaleTime (i+1)
  let a := -(3*A)*S
  let b := (3*A)*S
  have hS : 0 < S := onScaleTime_pos (Nat.succ_pos i)
  have hT : b-a = 6*A*S := by dsimp [a,b]; ring
  have hT₀ : 0 < b-a := by rw [hT]; positivity
  have hEa := coarseEndpoint_medium hA hB hO hE a (by exact mem_insert _ _)
  have hEb := coarseEndpoint_medium hA hB hO hE b (by exact mem_insert_of_mem _ (mem_singleton _))
  have heq : L i a-L i b = (L i a+a^2/Real.sqrt 2) - (L i b+b^2/Real.sqrt 2) := by
    rw [show a^2 = b^2 by dsimp [a,b]; ring]
    ring
  have hDiff : |L i a-L i b| ≤ 2*B*S^2 := by
    rw [heq]
    exact (abs_sub _ _).trans (by linarith only [hEa,hEb])
  change |removeChordSlope i a b L| ≤ B*S
  rw [removeChordSlope,abs_div,abs_of_pos hT₀,div_le_iff₀ hT₀,hT]
  exact hDiff.trans (by
    nlinarith only [mul_nonneg (show 0 ≤ 6*A-2 by linarith) (show 0 ≤ B*S^2 by positivity)])

theorem eventually_slope_regularAllowance {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    ∀ᶠ i : ℕ in atTop, ∀ d : ℝ, 0 ≤ d → d ≤ 4*A*onScaleTime (i+1) →
      B*onScaleTime (i+1)*d ≤ ((i : ℝ)+1)^5*d^(1/3 : ℝ) := by
  let C := B*(4*A)^(2/3 : ℝ)
  have hPow : Tendsto (fun i : ℕ => ((i : ℝ)+1)^(40/9 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop)
  filter_upwards [hPow.eventually_ge_atTop C] with i hi d hd hd'
  let S := onScaleTime (i+1)
  let k := (i : ℝ)+1
  have hk : 0 < k := by dsimp [k]; positivity
  have hS : S = k^(1/3 : ℝ) := by simp only [S,onScaleTime,Nat.cast_add,Nat.cast_one,k]
  have hC : B*S*(4*A*S)^(2/3 : ℝ) = C*k^(5/9 : ℝ) := by
    rw [hS, Real.mul_rpow (show 0 ≤ 4*A by positivity) (by positivity), ← Real.rpow_mul hk.le]
    dsimp [C]
    rw [show B*k^(1/3 : ℝ)*((4*A)^(2/3 : ℝ)*k^((1/3 : ℝ)*(2/3))) =
      B*(4*A)^(2/3 : ℝ)*(k^(1/3 : ℝ)*k^((1/3 : ℝ)*(2/3))) by ring,
      ← Real.rpow_add hk]
    norm_num
  have hK : C*k^(5/9 : ℝ) ≤ k^(5 : ℕ) := by
    refine (mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg hk.le _)).trans_eq ?_
    rw [← Real.rpow_add hk]
    norm_num
  have hdEq : d = d^(2/3 : ℝ)*d^(1/3 : ℝ) := by
    rw [← Real.rpow_add_of_nonneg hd (by norm_num) (by norm_num)]
    norm_num
  calc
    B*S*d = (B*S*d^(2/3 : ℝ))*d^(1/3 : ℝ) := by rw [mul_assoc (B*S), ← hdEq]
    _ ≤ (B*S*(4*A*S)^(2/3 : ℝ))*d^(1/3 : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd hd' (by norm_num))
          (mul_nonneg (by linarith) (onScaleTime_pos (Nat.succ_pos i)).le))
        (Real.rpow_nonneg hd _)
    _ ≤ _ := by rw [hC]; exact mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hd _)

def centeredCoarseBlockEvent (i : ℕ) (A : ℝ) : Set (Block i) :=
  let S := onScaleTime (i+1)
  let a := -(3*A)*S
  let b := (3*A)*S
  let K := physicalTime a b ⁻¹' onScaleInterval (i+1) (2*A)
  {Z | ∀ u ∈ K, ∀ v ∈ K, |Z (Fin.last i) v-Z (Fin.last i) u| ≤
    ((i : ℝ)+1)^5 * |physicalTime a b v-physicalTime a b u|^(1/3 : ℝ)}

theorem measurableSet_centeredCoarseBlockEvent (i : ℕ) (A : ℝ) :
    MeasurableSet (centeredCoarseBlockEvent i A) := by
  let S := onScaleTime (i+1)
  let a := -(3*A)*S
  let b := (3*A)*S
  let K := physicalTime a b ⁻¹' onScaleInterval (i+1) (2*A)
  let F (Z : Block i) (uv : UnitTime × UnitTime) :=
    |Z (Fin.last i) uv.2 - Z (Fin.last i) uv.1| -
      ((i : ℝ)+1)^5 * |physicalTime a b uv.2-physicalTime a b uv.1|^(1/3 : ℝ)
  have hCont (Z : Block i) : Continuous (F Z) := by
    have hd : Continuous (fun uv : UnitTime × UnitTime => |physicalTime a b uv.2-physicalTime a b uv.1|) :=
      (((physicalTime a b).continuous.comp continuous_snd).sub
        ((physicalTime a b).continuous.comp continuous_fst)).abs
    exact ((((Z (Fin.last i)).continuous.comp continuous_snd).sub
      ((Z (Fin.last i)).continuous.comp continuous_fst)).abs).sub
      (continuous_const.mul ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1/3)).comp hd))
  have hM (uv : UnitTime × UnitTime) : Measurable (fun Z : Block i => F Z uv) :=
    ((((continuous_eval_const uv.2).measurable.comp (measurable_pi_apply _)).sub
      ((continuous_eval_const uv.1).measurable.comp (measurable_pi_apply _))).abs).sub_const _
  have hEq : centeredCoarseBlockEvent i A = {Z | ∀ uv ∈ K ×ˢ K, F Z uv ≤ 0} := by
    ext Z
    simp only [centeredCoarseBlockEvent, mem_setOf_eq, F, sub_nonpos]
    exact ⟨fun h uv huv => h uv.1 huv.1 uv.2 huv.2, fun h u hu v hv => h (u,v) ⟨hu,hv⟩⟩
  rw [hEq]
  exact measurableSet_forall_continuous_nonpos_on _ F hCont hM

set_option maxHeartbeats 1500000 in
private theorem block_bad_subset_holder_failure (i : ℕ) {A M₀ : ℝ} (hA : 1 ≤ A)
    (hAllowance : ∀ d : ℝ, 0 < d → d ≤ 6*A*onScaleTime (i+1) →
      interiorHolderAllowance (6*A*onScaleTime (i+1)) (M₀*onScaleTime (i+1)^2)
        (((i : ℝ)+1)^2) (1/2) d ≤ ((i : ℝ)+1)^5*d^(1/3 : ℝ)) :
    let S := onScaleTime (i+1)
    let a := -(3*A)*S
    let b := (3*A)*S
    (centeredCoarseBlockEvent i A)ᶜ ⊆
      {Z | ∃ u v : UnitTime, a+1/2 ≤ physicalTime a b u ∧
        physicalTime a b u < physicalTime a b v ∧ physicalTime a b v ≤ b-1/2 ∧
        interiorHolderAllowance (b-a) (M₀*S^2) (((i : ℝ)+1)^2) (1/2)
          (physicalTime a b v-physicalTime a b u) <
            |Z (Fin.last i) v-Z (Fin.last i) u|} := by
  dsimp only
  let S := onScaleTime (i+1)
  let a := -(3*A)*S
  let b := (3*A)*S
  let q := physicalTime a b
  let K := q ⁻¹' onScaleInterval (i+1) (2*A)
  have hS : 0 < S := onScaleTime_pos (Nat.succ_pos i)
  have hS₁ : 1 ≤ S := Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) (by norm_num)
  have hAS : 1 ≤ A*S := one_le_mul_of_one_le_of_one_le hA hS₁
  have hD : b-a = 6*A*S := by dsimp [a,b]; ring
  have hPos : 0 < b-a := by rw [hD]; positivity
  have hInj : Function.Injective q := by
    intro u v h
    apply Subtype.ext
    change physicalTime a b u = physicalTime a b v at h
    simp only [physicalTime_apply] at h
    exact (mul_right_inj' hPos.ne').mp (add_left_cancel h)
  intro Z hZ
  change ¬ (∀ u ∈ K, ∀ v ∈ K, _) at hZ
  push_neg at hZ
  obtain ⟨u,hu,v,hv,hBad⟩ := hZ
  have hK (w : UnitTime) (hw : w ∈ K) : a+1/2 ≤ q w ∧ q w ≤ b-1/2 := by
    change q w ∈ onScaleInterval (i+1) (2*A) at hw
    dsimp [a,b]
    exact ⟨by linarith only [hw.1,hAS],by linarith only [hw.2,hAS]⟩
  have hne : q u ≠ q v := by
    intro h
    have h' := hInj h
    subst v
    simp at hBad
  have witness (u v : UnitTime) (hu : u ∈ K) (hv : v ∈ K) (h : q u < q v)
      (hBad : ((i : ℝ)+1)^5*|q v-q u|^(1/3 : ℝ) < |Z (Fin.last i) v-Z (Fin.last i) u|) :
      ∃ u v : UnitTime, a+1/2 ≤ q u ∧ q u < q v ∧ q v ≤ b-1/2 ∧
        interiorHolderAllowance (b-a) (M₀*S^2) (((i : ℝ)+1)^2) (1/2) (q v-q u) <
          |Z (Fin.last i) v-Z (Fin.last i) u| := by
    refine ⟨u,v,(hK u hu).1,h,(hK v hv).2,?_⟩
    have hd : 0 < q v-q u := sub_pos.mpr h
    have hd' : q v-q u ≤ 6*A*S := by linarith only [(hK u hu).1,(hK v hv).2,hD]
    rw [abs_of_pos hd] at hBad
    rw [hD]
    exact (hAllowance _ hd hd').trans_lt hBad
  rcases lt_or_gt_of_ne hne with h | h
  · exact witness u v hu hv h hBad
  · exact witness v u hv hu h (by simpa only [abs_sub_comm (q u),abs_sub_comm (Z (Fin.last i) u)] using hBad)

set_option maxHeartbeats 1500000 in
theorem centeredCoarseBlockEvent_imp_coarse {i : ℕ} {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hSlope : ∀ d : ℝ, 0 ≤ d → d ≤ 4*A*onScaleTime (i+1) →
      B*onScaleTime (i+1)*d ≤ ((i : ℝ)+1)^5*d^(1/3 : ℝ))
    {L : Ensemble} (hO : StrictlyOrdered L) (hE : L ∈ coarseEndpointExterior i A B)
    (hGood : let S := onScaleTime (i+1)
      let a := -(3*A)*S
      let b := (3*A)*S
      extractBlock a b 0 i (chordCentered i a b L) ∈ centeredCoarseBlockEvent i A) :
    L ∈ coarseRegularEvent i A := by
  let S := onScaleTime (i+1)
  let a := -(3*A)*S
  let b := (3*A)*S
  have hAS : 0 < A*S := mul_pos (zero_lt_one.trans_le hA) (onScaleTime_pos (Nat.succ_pos i))
  have hab : a < b := by dsimp [a,b]; linarith
  have hSub : onScaleInterval (i+1) (2*A) ⊆ Icc a b := by
    intro x hx
    change a ≤ x ∧ x ≤ b
    dsimp [a,b]
    exact ⟨by linarith only [hx.1,hAS], by linarith only [hx.2,hAS]⟩
  intro t ht s hs
  let u := unitTimeOfInterval a b hab ⟨t,hSub ht⟩
  let v := unitTimeOfInterval a b hab ⟨s,hSub hs⟩
  have hu : physicalTime a b u = t := physicalTime_unitTimeOfInterval hab ⟨t,hSub ht⟩
  have hv : physicalTime a b v = s := physicalTime_unitTimeOfInterval hab ⟨s,hSub hs⟩
  have huK : u ∈ physicalTime a b ⁻¹' onScaleInterval (i+1) (2*A) := by
    simpa only [mem_preimage,hu] using ht
  have hvK : v ∈ physicalTime a b ⁻¹' onScaleInterval (i+1) (2*A) := by
    simpa only [mem_preimage,hv] using hs
  have hEval := hGood u huK v hvK
  simp only [extractBlock,ContinuousMap.comp_apply,Fin.val_last,zero_add] at hEval
  change |chordCentered i a b L i (physicalTime a b v) -
      chordCentered i a b L i (physicalTime a b u)| ≤
    ((i : ℝ)+1)^5*|physicalTime a b v-physicalTime a b u|^(1/3 : ℝ) at hEval
  rw [hu,hv] at hEval
  have hD : |s-t| ≤ 4*A*S := by
    have h := abs_sub s t
    have h₁ := interval_abs_le hs
    have h₂ := interval_abs_le ht
    linarith only [h,h₁,h₂]
  have hCoeff := coarseEndpoint_slope_abs_le hA hB hO hE
  have hp : |removeChordSlope i a b L*(s-t)| ≤ ((i : ℝ)+1)^5*|s-t|^(1/3 : ℝ) := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hCoeff (abs_nonneg _)).trans
      (hSlope _ (abs_nonneg _) hD)
  have hEq : L i s-L i t = (chordCentered i a b L i s-chordCentered i a b L i t) -
      removeChordSlope i a b L*(s-t) := by simp only [chordCentered,affineShift_apply]; ring
  rw [hEq]
  exact (abs_sub _ _).trans (by linarith only [hEval,hp])

set_option maxHeartbeats 2300000 in
/-- Lemma 4.10 implies the coarse regularity estimate (7.2) in the
proof of Proposition 7.1. -/
theorem hasCoarseRegularity_of_centeredBridgeInteriorHolder
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    (hHolder : HasCenteredBridgeInteriorHolder) : HasCoarseRegularity μ := by
  obtain ⟨c,hc,C,hC,hH⟩ := hHolder
  intro A hA B hB
  refine ⟨C,hC,c/2,half_pos hc,?_⟩
  let M₀ := 9*A^2+2*B+1
  have hM₀ : 1 ≤ M₀ := by dsimp [M₀]; nlinarith only [sq_nonneg A,hB]
  have hK : Tendsto (fun i : ℕ => ((i : ℝ)+1)^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp
      (tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_coarseAllowance_le A M₀ hA (zero_le_one.trans hM₀),
    eventually_slope_regularAllowance hA hB, hK.eventually_ge_atTop (C/(c/2))]
    with i hAllow hSlope hTail
  let S := onScaleTime (i+1)
  let a := -(3*A)*S
  let b := (3*A)*S
  let k := (i : ℝ)+1
  let M := M₀*S^2
  let Q := k^2
  let E := coarseEndpointExterior i A B
  let F := (centeredCoarseBlockEvent i A)ᶜ
  have hS : 0 < S := onScaleTime_pos (Nat.succ_pos i)
  have hS₁ : 1 ≤ S := Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) (by norm_num)
  have hD : b-a = 6*A*S := by dsimp [a,b]; ring
  have hD₁ : 6 ≤ b-a := by
    rw [hD]
    have hAS : 1 ≤ A*S := one_le_mul_of_one_le_of_one_le hA hS₁
    linarith
  have hab : a < b := by linarith
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le hM₀ (one_le_pow₀ hS₁)
  have hQ : 1 ≤ Q := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg i))
  have hκ : (1/2 : ℝ) < min ((b-a)/2) 1 := lt_min (by linarith) (by norm_num)
  have hE : MeasurableSet[exteriorSigma 0 i a b] E := measurableSet_coarseEndpointExterior i A B
  have hE' : MeasurableSet E := exteriorSigma_le 0 i a b _ hE
  have hF : MeasurableSet F := (measurableSet_centeredCoarseBlockEvent i A).compl
  let p := removeChordSlope i a b
  let q := removeChordIntercept i a b
  have hp : Measurable[exteriorSigma 0 i a b] p :=
    ((measurable_eval_exterior 0 i i a b a (by simp)).sub
      (measurable_eval_exterior 0 i i a b b (by simp))).div_const _
  have hq : Measurable[exteriorSigma 0 i a b] q :=
    (measurable_eval_exterior 0 i i a b a (by simp)).neg.sub (hp.mul_const a)
  let sample (L : Ensemble) := extractBlock a b 0 i (chordCentered i a b L)
  have hLaw := (hG.conditional_affineShift hab 0 i hp hq hF).2 E hE
  have hBound : ∀ᵐ L ∂(μ.restrict E), avoidanceBlockMeasure 1 a b 0 i (chordCentered i a b L) F ≤
      ENNReal.ofReal (C*Real.exp (C*k-c*Q^2)) := by
    filter_upwards [ae_restrict_of_ae (hG.2.2 a b 0 i hab).1, ae_restrict_of_ae hG.2.1,
      ae_restrict_mem hE'] with L hP hO hIn
    obtain ⟨ha,hb⟩ := chordCentered_endpoints i hab L
    have hO' : StrictlyOrdered (chordCentered i a b L) :=
      fun j t => by simpa only [chordCentered,affineShift_apply,add_lt_add_iff_right] using hO j t
    have hP' : 0 < blockBridgeMeasure 1 a b 0 i (chordCentered i a b L)
        {Z | AcceptsBlock a b 0 i (chordCentered i a b L) Z} := by
      simpa only [chordCentered,blockBridgeMeasure_acceptance_affineShift] using hP
    have hFloor := coarseEndpoint_floorEnvelope hA hB hO hIn
    exact (measure_mono (block_bad_subset_holder_failure i hA hAllow)).trans
      (hH i a b hab M Q (1/2) hM hQ (by norm_num) hκ (chordCentered i a b L) hO' ha hb hFloor hP')
  have hProb : μ (E ∩ sample ⁻¹' F) ≤ ENNReal.ofReal (C*Real.exp (C*k-c*Q^2)) := by
    change μ (E ∩ sample ⁻¹' F) =
      ∫⁻ L in E, avoidanceBlockMeasure 1 a b 0 i (chordCentered i a b L) F ∂μ at hLaw
    rw [hLaw]
    refine (lintegral_mono_ae hBound).trans ?_
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact mul_le_of_le_one_right' prob_le_one
  have hSub : (coarseRegularEvent i A)ᶜ ∩ E ⊆ (E ∩ sample ⁻¹' F) ∪ {L | ¬StrictlyOrdered L} := by
    rintro L ⟨hBad,hIn⟩
    by_cases hO : StrictlyOrdered L
    swap
    · exact Or.inr hO
    refine Or.inl ⟨hIn,fun h => hBad ?_⟩
    exact centeredCoarseBlockEvent_imp_coarse hA hB hSlope hO hIn h
  change μ ((coarseRegularEvent i A)ᶜ ∩
      topEvent (S^2) (onScaleEndpoints (i+1) (3*A)) ∩ _) ≤ _
  rw [inter_assoc]
  refine ((measure_mono hSub).trans (measure_union_le _ _)).trans ?_
  rw [ae_iff.mp hG.2.1,add_zero]
  apply hProb.trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply Real.exp_le_exp.mpr
  have hTail' : C ≤ (c/2)*k^3 := by
    have h := (div_le_iff₀ (half_pos hc)).1 hTail
    simpa only [mul_comm (c/2)] using h
  have hMul := mul_le_mul_of_nonneg_right hTail' (show 0 ≤ k by dsimp [k]; positivity)
  simp only [Q,Nat.cast_add,Nat.cast_one]
  change C*k-c*(k^2)^2 ≤ -(c/2)*k^4
  nlinarith only [hMul]

/-- Proposition 7.1 from its two Brownian bridge inputs. -/
theorem hasRegularEstimates_of_bridge_bounds {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hG : HasBrownianGibbs 1 μ) (hTail : HasCenteredBottomBridgeTails)
    (hHolder : HasCenteredBridgeInteriorHolder) : HasRegularEstimates μ :=
  hasRegularEstimates_of_onePair_and_coarse hG.2.1
    (hasOnePairRegularity_of_bottomBridgeTails hG hTail)
    (hasCoarseRegularity_of_centeredBridgeInteriorHolder hG hHolder)

end

end AggarwalHuang
