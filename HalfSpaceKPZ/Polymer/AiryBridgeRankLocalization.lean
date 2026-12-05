module

public import HalfSpaceKPZ.Polymer.AiryBridgeComponentTail
public import HalfSpaceKPZ.Polymer.AiryRankSharpConcentration

/-! # Classical rank windows for the Airy component estimate -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem rank_mul_neg_third (x : ℝ) (hx : 0 < x) :
    x * x^(-(1/3:ℝ)) = x^(2/3:ℝ) := by
  calc
    _ = x^(1:ℝ)*x^(-(1/3:ℝ)) := by rw [rpow_one]
    _ = _ := by rw [← rpow_add hx]; norm_num

private theorem exists_airyBridgeRankLocalization_interval_of_depth :
    ∃ D : ℝ, 0 < D ∧ ∀ A ≥ 1, ∀ K V E : ℝ, 1 ≤ V → A^(2/3:ℝ) ≤ V →
      V^3 ≤ A*K → E ≤ A → E ≤ V → ∀ R ≥ 1, R ≤ 2*K →
      ∃ low len : ℝ, 1 ≤ low ∧ 0 ≤ len ∧ low^2*len ≤ D*A*K ∧
        ∀ S ∈ Icc R (R+A), ∀ x : ℝ,
          |x+airyClassicalRankConstant*S^(2/3:ℝ)| ≤ E*S^(-(1/3:ℝ)) →
          x ∈ Ioo (-low) (-low+len) := by
  let κ := airyClassicalRankConstant
  have hκ := airyClassicalRankConstant_pos
  let D := (2*κ+2)^2*(2*(κ+4)+(2*κ+4))
  refine ⟨D, by unfold D; positivity, ?_⟩
  intro A hA K V E hV hAV hVK hEA hEV R hR hRK
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hAK : 0 ≤ A*K := (pow_nonneg (zero_le_one.trans hV) _).trans hVK
  by_cases hRA : A ≤ R
  · let U := R^(2/3:ℝ)
    let v := R^(-(1/3:ℝ))
    have hU : 1 ≤ U := one_le_rpow hR (by norm_num)
    have hv : 0 < v := rpow_pos_of_pos hR₀ _
    have hAv : A*v ≤ U := by
      exact (mul_le_mul_of_nonneg_right hRA hv.le).trans_eq (rank_mul_neg_third R hR₀)
    let low := κ*U+(κ+2)*A*v
    let len := (κ+4)*A*v
    have hlow : 1 ≤ low := by
      have h := mul_le_mul_of_nonneg_left hU hκ.le
      have hκ' : (2:ℝ) ≤ κ := two_le_airyClassicalRankConstant
      dsimp only [low]
      nlinarith only [h,hκ',mul_nonneg (by positivity : 0 ≤ (κ+2)*A) hv.le]
    have hlen : 0 ≤ len := by unfold len; positivity
    refine ⟨low,len,hlow,hlen,?_,?_⟩
    · have hLow : low ≤ (2*κ+2)*U := by
        have h := mul_le_mul_of_nonneg_left hAv (by positivity : 0 ≤ κ+2)
        unfold low
        nlinarith only [h]
      have hScale : U^2*v = R := by
        unfold U v
        rw [pow_two, mul_assoc, ← rpow_add hR₀, ← rpow_add hR₀]
        norm_num
      have hD : (2*κ+2)^2*(2*(κ+4)) ≤ D := by
        calc
          _ ≤ (2*κ+2)^2*(2*(κ+4)) + (2*κ+2)^2*(2*κ+4) :=
            le_add_of_nonneg_right (by positivity)
          _ = D := by unfold D; ring
      calc
        _ ≤ ((2*κ+2)*U)^2*len :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith : 0 ≤ low) hLow 2) hlen
        _ = (2*κ+2)^2*(κ+4)*A*R := by
          unfold len
          rw [mul_pow]
          linear_combination (2*κ+2)^2*(κ+4)*A*hScale
        _ ≤ (2*κ+2)^2*(κ+4)*A*(2*K) := mul_le_mul_of_nonneg_left hRK (by positivity)
        _ = ((2*κ+2)^2*(2*(κ+4)))*(A*K) := by ring
        _ ≤ D*(A*K) := mul_le_mul_of_nonneg_right hD
          hAK
        _ = D*A*K := by ring
    · intro S hS x hx
      have hS₀ := hR₀.trans_le hS.1
      have hvS : S^(-(1/3:ℝ)) ≤ v := rpow_le_rpow_of_nonpos hR₀ hS.1 (by norm_num)
      have hvS' := (mul_le_mul_of_nonneg_right hEA (rpow_nonneg hS₀.le _)).trans
        (mul_le_mul_of_nonneg_left hvS hA₀.le)
      have hSU : U ≤ S^(2/3:ℝ) := rpow_le_rpow hR₀.le hS.1 (by norm_num)
      have hSU' : S^(2/3:ℝ) ≤ U+A*v := by
        calc
          _ = S*S^(-(1/3:ℝ)) := (rank_mul_neg_third S hS₀).symm
          _ ≤ S*v := mul_le_mul_of_nonneg_left hvS hS₀.le
          _ ≤ (R+A)*v := mul_le_mul_of_nonneg_right hS.2 hv.le
          _ = U+A*v := by rw [add_mul, rank_mul_neg_third R hR₀]
      obtain ⟨hLo,hHi⟩ := abs_le.mp hx
      have hlo' := mul_le_mul_of_nonneg_left hSU' hκ.le
      have hhi' := mul_le_mul_of_nonneg_left hSU hκ.le
      have hPos : 0 < A*v := mul_pos hA₀ hv
      change -low < x ∧ x < -low+len
      unfold low len
      constructor <;> nlinarith only [hLo,hHi,hlo',hhi',hvS',hPos]
  · let low := (2*κ+2)*V
    let len := (2*κ+4)*V
    have hlen : 0 ≤ len := by unfold len; positivity
    have hlow : 1 ≤ low := by
      unfold low
      have h := mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ 2*κ+2)
      nlinarith only [h,hκ]
    refine ⟨low,len,hlow,hlen,?_,?_⟩
    · have hD : (2*κ+2)^2*(2*κ+4) ≤ D := by
        calc
          _ ≤ (2*κ+2)^2*(2*(κ+4)) + (2*κ+2)^2*(2*κ+4) :=
            le_add_of_nonneg_left (by positivity)
          _ = D := by unfold D; ring
      calc
        _ = (2*κ+2)^2*(2*κ+4)*V^3 := by unfold low len; ring
        _ ≤ (2*κ+2)^2*(2*κ+4)*(A*K) := mul_le_mul_of_nonneg_left hVK (by positivity)
        _ ≤ D*(A*K) := mul_le_mul_of_nonneg_right hD
          hAK
        _ = D*A*K := by ring
    · intro S hS x hx
      have hS₁ := hR.trans hS.1
      have hS₂ : S ≤ 2*A := by linarith only [hS.2,lt_of_not_ge hRA]
      have hDepth : S^(2/3:ℝ) ≤ 2*V := by
        calc
          _ ≤ (2*A)^(2/3:ℝ) := rpow_le_rpow (zero_le_one.trans hS₁) hS₂ (by norm_num)
          _ = (2:ℝ)^(2/3:ℝ)*A^(2/3:ℝ) := mul_rpow (by norm_num) hA₀.le
          _ ≤ 2*V := mul_le_mul (rpow_le_self_of_one_le (by norm_num) (by norm_num))
            hAV (rpow_nonneg hA₀.le _) (by norm_num)
      have hSdepth : κ*S^(2/3:ℝ) ≤ κ*(2*V) := mul_le_mul_of_nonneg_left hDepth hκ.le
      have hSdepth₀ : 0 ≤ κ * S^(2/3:ℝ) :=
        mul_nonneg hκ.le (rpow_nonneg (zero_le_one.trans hS₁) _)
      have hSpos : 0 ≤ S^(-(1/3:ℝ)) := rpow_nonneg (zero_le_one.trans hS₁) _
      have hSerr := (mul_le_mul_of_nonneg_right hEV hSpos).trans (mul_le_of_le_one_right
        (zero_le_one.trans hV) (rpow_le_one_of_one_le_of_nonpos hS₁ (by norm_num : (-(1/3:ℝ)) ≤ 0)))
      obtain ⟨hLo,hHi⟩ := abs_le.mp hx
      change -(E*S^(-(1/3:ℝ))) ≤ x+κ*S^(2/3:ℝ) at hLo
      change x+κ*S^(2/3:ℝ) ≤ E*S^(-(1/3:ℝ)) at hHi
      change -low < x ∧ x < -low+len
      unfold low len
      constructor <;> nlinarith only [hSdepth,hSdepth₀,hSerr,hLo,hHi,hV]


/-- A window of at most `A` ranks on the rigidity event fits in an open
interval whose depth squared times length is bounded by a constant times `A*K`. -/
theorem exists_airyBridgeRankLocalization_interval :
    ∃ D : ℝ, 0 < D ∧ ∀ A ≥ 1, ∀ K : ℝ, A^2 ≤ K → ∀ R ≥ 1, R ≤ 2*K →
      ∃ low len : ℝ, 1 ≤ low ∧ 0 ≤ len ∧ low^2*len ≤ D*A*K ∧
        ∀ S ∈ Icc R (R+A), ∀ x : ℝ,
          |x+airyClassicalRankConstant*S^(2/3:ℝ)| ≤ A*S^(-(1/3:ℝ)) →
          x ∈ Ioo (-low) (-low+len) := by
  obtain ⟨D,hD,h⟩ := exists_airyBridgeRankLocalization_interval_of_depth
  refine ⟨D,hD,fun A hA K hK R hR hRK ↦ ?_⟩
  apply h A hA K A A hA (rpow_le_self_of_one_le hA (by norm_num)) _ le_rfl le_rfl R hR hRK
  rw [pow_succ,mul_comm]
  exact mul_le_mul_of_nonneg_left hK (zero_le_one.trans hA)

/-- With rigidity tolerance `sqrt A`, the same spatial localization
estimate holds for all rank widths up to `K`. -/
theorem exists_airyBridgeRankLocalization_sqrt_interval :
    ∃ D : ℝ, 0 < D ∧ ∀ A ≥ 1, ∀ K : ℝ, A ≤ K → ∀ R ≥ 1, R ≤ 2*K →
      ∃ low len : ℝ, 1 ≤ low ∧ 0 ≤ len ∧ low^2*len ≤ D*A*K ∧
        ∀ S ∈ Icc R (R+A), ∀ x : ℝ,
          |x+airyClassicalRankConstant*S^(2/3:ℝ)| ≤ sqrt A*S^(-(1/3:ℝ)) →
          x ∈ Ioo (-low) (-low+len) := by
  obtain ⟨D,hD,h⟩ := exists_airyBridgeRankLocalization_interval_of_depth
  refine ⟨D,hD,fun A hA K hK R hR hRK ↦ ?_⟩
  have hA₀ := zero_le_one.trans hA
  refine h A hA K (A^(2/3:ℝ)) (sqrt A) (one_le_rpow hA (by norm_num)) le_rfl ?_ ?_ ?_ R hR hRK
  · rw [← rpow_mul_natCast hA₀,show (2/3:ℝ)*(3:ℕ) = 2 by norm_num,rpow_two,pow_two]
    exact mul_le_mul_of_nonneg_left hK hA₀
  · rw [sqrt_eq_rpow]
    exact rpow_le_self_of_one_le hA (by norm_num)
  · rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le hA (by norm_num)

/-- At least one restored Airy grid pin lies outside its local classical
rank window. -/
@[expose] def airyBridgePinRigidityFailure {n m : ℕ} (a : ℝ) (T : ℝ≥0) (A : ℝ) :
    Set (AiryBridgeExterior n m) :=
  {z | ∃ (t : Fin (m+1)) (i : Fin (n+1)),
    A*((i.val+1:ℕ):ℝ)^(-(1/3:ℝ)) <
      |z.1 t i+(a+t.val*(T:ℝ))^2+
        airyClassicalRankConstant*((i.val+1:ℕ):ℝ)^(2/3:ℝ)|}

theorem measurableSet_airyBridgePinRigidityFailure {n m : ℕ} (a : ℝ) (T : ℝ≥0) (A : ℝ) :
    MeasurableSet (airyBridgePinRigidityFailure (n := n) (m := m) a T A) := by
  let E (t : Fin (m+1)) (i : Fin (n+1)) : Set (AiryBridgeExterior n m) :=
    {z | A*((i.val+1:ℕ):ℝ)^(-(1/3:ℝ)) <
      |z.1 t i+(a+t.val*(T:ℝ))^2+
        airyClassicalRankConstant*((i.val+1:ℕ):ℝ)^(2/3:ℝ)|}
  rw [show airyBridgePinRigidityFailure (n := n) (m := m) a T A = ⋃ t, ⋃ i, E t i by
    ext z; simp [airyBridgePinRigidityFailure,E]]
  refine MeasurableSet.iUnion fun t ↦ MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const ?_
  have h : Continuous (fun z : AiryBridgeExterior n m ↦ z.1 t i) :=
    (continuous_apply i).comp ((continuous_apply t).comp continuous_fst)
  exact (((h.add continuous_const).add continuous_const).abs).measurable

theorem airyBridgePinRigidity_le_of_notMem {n m : ℕ} {a : ℝ} {T : ℝ≥0} {A : ℝ}
    {z : AiryBridgeExterior n m} (hz : z ∉ airyBridgePinRigidityFailure a T A)
    (t : Fin (m+1)) (i : Fin (n+1)) :
    |z.1 t i+(a+t.val*(T:ℝ))^2+
      airyClassicalRankConstant*((i.val+1:ℕ):ℝ)^(2/3:ℝ)| ≤ A*((i.val+1:ℕ):ℝ)^(-(1/3:ℝ)) :=
  le_of_not_gt fun h ↦ hz ⟨t,i,h⟩

/-- A finite union of the one-time rigidity bounds controls the exterior
pin event in the bridge representation. -/
theorem exists_airyBridgeAiryExteriorLaw_pinRigidityFailure_le :
    ∃ B c C : ℝ, 0 < B ∧ 0 < c ∧ 0 < C ∧ ∀ (n m : ℕ) (a : ℝ) (T : ℝ≥0) (A : ℝ),
      B*log ((n:ℝ)+2) ≤ A →
      airyBridgeAiryExteriorLaw n m a T (airyBridgePinRigidityFailure a T A) ≤
        (((m+1)*(n+1):ℕ):ℝ≥0∞) * ENNReal.ofReal (C*exp (-c*A)) := by
  obtain ⟨B,c,C,hB,hc,hC,h⟩ := exists_airyRankedProcessLaw_classical_location_tails
  refine ⟨B,c,C,hB,hc,hC,?_⟩
  intro n m a T A hA
  let F := airyBridgeAiryExterior n m a T
  let ν := parabolicAiryRankedPathLaw
  let G (f : ℕ → C(ℝ,ℝ)) (p : ℕ × ℝ) := f p.1 p.2+p.2^2
  have mG : Measurable G := Measurable.of_eval fun p ↦
    (((continuous_apply p.1).eval_const p.2).add continuous_const).measurable
  let time (t : Fin (m+1)) := a+t.val*(T:ℝ)
  let E (t : Fin (m+1)) (i : Fin (n+1)) : Set (ℕ × ℝ → ℝ) :=
    {x | A*((i.val+1:ℕ):ℝ)^(-(1/3:ℝ)) <
      |x (i.val,time t) + airyClassicalRankConstant*((i.val+1:ℕ):ℝ)^(2/3:ℝ)|}
  have mE (t : Fin (m+1)) (i : Fin (n+1)) : MeasurableSet (E t i) := by
    have h : Measurable (fun x : ℕ × ℝ → ℝ ↦ x (i.val,time t)) := measurable_pi_apply _
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (h.add_const _))
  have hSub : F ⁻¹' airyBridgePinRigidityFailure a T A = ⋃ t, ⋃ i, G ⁻¹' E t i := by
    ext f
    simp only [mem_preimage, mem_iUnion, E, G, F, airyBridgePinRigidityFailure, airyBridgeAiryExterior, time,
      mem_ofPred_eq]
  have hOne (t : Fin (m+1)) (i : Fin (n+1)) :
      ν (G ⁻¹' E t i) ≤ ENNReal.ofReal (C*exp (-c*A)) := by
    have hRank : (i.val:ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    have hLog := log_le_log (show 0 < (i.val:ℝ)+2 by positivity) (by linarith : (i.val:ℝ)+2 ≤ n+2)
    have hTol := (mul_le_mul_of_nonneg_left hLog hB.le).trans hA
    have hh := h i.val (time t) A hTol
    rw [← Measure.map_apply mG (mE t i)]
    change (parabolicAiryRankedPathLaw.map G) (E t i) ≤ _
    rw [parabolicAiryRankedPathLaw_map_restoredEvaluation, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hh
  change (ν.map F) (airyBridgePinRigidityFailure a T A) ≤ _
  rw [Measure.map_apply (continuous_airyBridgeAiryExterior n m a T).measurable
      (measurableSet_airyBridgePinRigidityFailure a T A), hSub]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin (m+1), ∑ _ : Fin (n+1), ENNReal.ofReal (C*exp (-c*A)) :=
      Finset.sum_le_sum fun t _ ↦ (measure_iUnion_fintype_le _ _).trans
        (Finset.sum_le_sum fun i _ ↦ hOne t i)
    _ = _ := by simp [Nat.cast_mul, mul_assoc]


/-- The component estimate with classical rank localization. Both terms
are proportional to the number of observed grid pins. -/
theorem exists_airyBridgeAiryExteriorLaw_largeComponent_le_classical :
    ∃ B c C D : ℝ, 0 < B ∧ 0 < c ∧ 0 < C ∧ 0 < D ∧
      ∀ {n m : ℕ} (a : ℝ) (T : ℝ≥0) {δ δ' : ℝ}, 0 ≤ δ → δ < δ' →
      ∀ (pairs : ℕ) (A K : ℝ), 1 ≤ A → ((4*pairs:ℕ):ℝ) ≤ A →
      A^2 ≤ K → ((n+1:ℕ):ℝ) ≤ 2*K → B*log ((n:ℝ)+2) ≤ A →
      airyBridgeAiryExteriorLaw n m a T (airyBridgeLargeComponentEvent δ pairs) ≤
        (((m+1)*(n+1):ℕ):ℝ≥0∞) *
          (ENNReal.ofReal (C*exp (-c*A)) + ENNReal.ofReal ((D*A*K*δ'^3)^pairs)) := by
  obtain ⟨B,c,C,hB,hc,hC,hRig⟩ := exists_airyBridgeAiryExteriorLaw_pinRigidityFailure_le
  obtain ⟨D,hD,hWindow⟩ := exists_airyBridgeRankLocalization_interval
  obtain ⟨J,hJ,hComp⟩ := exists_airyBridgeAiryExteriorLaw_largeComponent_le
  refine ⟨B,c,C,J*D,hB,hc,hC,by positivity,?_⟩
  intro n m a T δ δ' hδ hδ' pairs A K hA hSpan hK hN hTol
  let R (i : Fin (n+1)) := ((i.val+1:ℕ):ℝ)
  have hWin (i : Fin (n+1)) :=
    hWindow A hA K hK (R i)
      (by simp only [R, Nat.cast_add, Nat.cast_one]; linarith only [Nat.cast_nonneg (α := ℝ) i.val])
      ((show R i ≤ ((n+1:ℕ):ℝ) by unfold R; exact_mod_cast (Nat.succ_le_of_lt i.isLt)).trans hN)
  choose low len hLow hLen hProd hBand using hWin
  let B₀ := airyBridgePinRigidityFailure (n := n) (m := m) a T A
  have hLocal (z : AiryBridgeExterior n m) (hz : z ∉ B₀) (t : Fin (m+1)) (i j : Fin (n+1))
      (hij : i ≤ j) (hji : j.val ≤ i.val+4*pairs) :
      z.1 t j+(a+t.val*(T:ℝ))^2 ∈ Ioo (-low i) (-low i+len i) := by
    have hRij : R i ≤ R j := by
      unfold R
      exact_mod_cast (Nat.succ_le_succ (show i.val ≤ j.val from hij))
    have hRji : R j ≤ R i+A := by
      have h := (show (j.val:ℝ) ≤ ((i.val+4*pairs:ℕ):ℝ) by exact_mod_cast hji)
      simp only [Nat.cast_add] at h
      simp only [R,Nat.cast_add,Nat.cast_one]
      linarith only [h,hSpan]
    exact hBand i (R j) ⟨hRij,hRji⟩ _ (airyBridgePinRigidity_le_of_notMem hz t j)
  have h := hComp a T hδ hδ' pairs low len hLow hLen (measurableSet_airyBridgePinRigidityFailure a T A)
    hLocal
  have hPower (i : Fin (n+1)) : ENNReal.ofReal ((J*(low i)^2*(len i)*δ'^3)^pairs) ≤
      ENNReal.ofReal ((J*D*A*K*δ'^3)^pairs) := by
    apply ENNReal.ofReal_le_ofReal
    have hδ'₀ : 0 ≤ δ' := hδ.trans hδ'.le
    have hLi := hLen i
    refine pow_le_pow_left₀ (by positivity) ?_ _
    calc
      _ = (J*δ'^3)*((low i)^2*(len i)) := by ring
      _ ≤ (J*δ'^3)*(D*A*K) := mul_le_mul_of_nonneg_left (hProd i) (by positivity)
      _ = _ := by ring
  refine h.trans ?_
  rw [mul_add]
  apply add_le_add (hRig n m a T A hTol)
  calc
    _ ≤ ((m+1:ℕ):ℝ≥0∞) * ∑ _ : Fin (n+1), ENNReal.ofReal ((J*D*A*K*δ'^3)^pairs) := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hPower i) zero_le
    _ = _ := by simp [Nat.cast_mul, mul_assoc]


/-- At DV's threshold and rigidity scales, the large-component probability
has an exponential bound in `k^(γ/12)`. -/
theorem exists_airyBridgeAiryExteriorLaw_largeComponent_le_dv :
    ∃ B A₀ c C : ℝ, 0 < B ∧ 8 ≤ A₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ {k n m : ℕ}, 1 ≤ k → n+1 = 2*k → ∀ (a : ℝ) (T : ℝ≥0) (γ : ℝ), γ ≤ 2 →
      let A := (k:ℝ)^(γ/12)
      let δ := (k:ℝ)^(-(1/3:ℝ)-γ/4)
      let pairs := ⌊A/4⌋₊
      A₀ ≤ A → B*log (2*(k:ℝ)+1) ≤ A →
      airyBridgeAiryExteriorLaw n m a T (airyBridgeLargeComponentEvent (5*δ) pairs) ≤
        (((m+1)*(n+1):ℕ):ℝ≥0∞) * ENNReal.ofReal (C*exp (-c*A)) := by
  obtain ⟨B,b,C,D,hB,hb,hC,hD,hComp⟩ := exists_airyBridgeAiryExteriorLaw_largeComponent_le_classical
  let A₀ := max 8 (D*6^3*exp 1)
  let c := min b (1/8)
  refine ⟨B,A₀,c,C+1,hB,le_max_left _ _,lt_min hb (by norm_num),by positivity,?_⟩
  intro k n m hk hn a T γ hγ A δ pairs hA₀ hLog
  let K : ℝ := k
  have hK : 1 ≤ K := by
    have hK' : (↑(1:ℕ):ℝ) ≤ (k:ℝ) := Nat.cast_le.mpr hk
    simpa only [Nat.cast_one] using hK'
  have hK₀ := zero_lt_one.trans_le hK
  have hA₈ : 8 ≤ A := (le_max_left _ _).trans hA₀
  have hA : 1 ≤ A := by linarith
  have hδ : 0 < δ := rpow_pos_of_pos hK₀ _
  have hSpan : ((4*pairs:ℕ):ℝ) ≤ A := by
    have h := Nat.floor_le (show 0 ≤ A/4 by positivity)
    simp only [Nat.cast_mul, Nat.cast_ofNat, pairs]
    linarith
  have hpairs : A/8 ≤ (pairs:ℝ) := by
    have h := Nat.lt_floor_add_one (A/4)
    change A/4 < (pairs:ℝ)+1 at h
    linarith
  have hAK : A^2 ≤ K := by
    change (K^(γ/12))^2 ≤ K
    rw [pow_two, ← rpow_add hK₀]
    exact rpow_le_self_of_one_le hK (by linarith)
  have hN : ((n+1:ℕ):ℝ) = 2*K := by
    unfold K
    exact_mod_cast hn
  have hLog' : B*log ((n:ℝ)+2) ≤ A := by
    have he : (n:ℝ)+2 = 2*K+1 := by
      simp only [Nat.cast_add, Nat.cast_one] at hN
      linarith
    rw [he]
    exact hLog
  have h := hComp (n := n) (m := m) a T (show 0 ≤ 5*δ by positivity)
    (show 5*δ < 6*δ by linarith) pairs A K
    hA hSpan hAK hN.le hLog'
  have hBase : D*A*K*(6*δ)^3 = (D*6^3)*A^(-8:ℝ) := by
    calc
      _ = (D*6^3)*(A*K*δ^3) := by ring
      _ = _ := by
        congr 1
        calc
          A*K*δ^3 = K^(γ/12)*K^(1:ℝ)*K^((-(1/3:ℝ)-γ/4)*3) := by
            rw [← rpow_natCast δ 3, rpow_one, rpow_mul hK₀.le]
            rfl
          _ = K^((γ/12)*(-8)) := by
            rw [← rpow_add hK₀, ← rpow_add hK₀]
            congr 1
            ring
          _ = A^(-8:ℝ) := rpow_mul hK₀.le _ _
  have hBase' : D*A*K*(6*δ)^3 ≤ exp (-1) := by
    rw [hBase]
    have hP : A^(-8:ℝ) ≤ A⁻¹ := by
      rw [← rpow_neg_one]
      exact rpow_le_rpow_of_exponent_le hA (by norm_num)
    refine (mul_le_mul_of_nonneg_left hP (by positivity)).trans ?_
    have hSize : D*6^3*exp 1 ≤ A := (le_max_right _ _).trans hA₀
    rw [← div_eq_mul_inv, exp_neg]
    apply (div_le_iff₀ (by linarith : 0 < A)).mpr
    apply (le_inv_mul_iff₀ (exp_pos 1)).mpr
    simpa only [mul_comm (exp 1)] using hSize
  have hPow : (D*A*K*(6*δ)^3)^pairs ≤ exp (-(1/8)*A) := by
    refine (pow_le_pow_left₀ (by positivity) hBase' _).trans ?_
    rw [← exp_natCast_mul]
    exact exp_le_exp.mpr (by linarith)
  have hExp : C * exp (-b*A) + (D*A*K*(6*δ)^3)^pairs ≤ (C+1)*exp (-c*A) := by
    have hC₁ : exp (-b*A) ≤ exp (-c*A) := by
      apply exp_le_exp.mpr
      have he := mul_le_mul_of_nonneg_right (min_le_left b (1/8)) (by linarith : 0 ≤ A)
      linarith
    have hC₂ : exp (-(1/8)*A) ≤ exp (-c*A) := by
      apply exp_le_exp.mpr
      have he := mul_le_mul_of_nonneg_right (min_le_right b (1/8)) (by linarith : 0 ≤ A)
      linarith
    rw [add_mul,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hC₁ hC.le) (hPow.trans hC₂)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hExp

end HalfSpaceKPZ.Polymer
