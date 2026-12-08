import AggarwalHuang.TallRectangleFullLocation
import AggarwalHuang.TallReferencePathComparison
import AggarwalHuang.BridgeHolderEndpointShift
import AggarwalHuang.MediumScaleArithmetic

/-!
# Coarse Hölder estimates inside completed tall rectangles

The interior bridge bound is applied to each prefix. On the completed
rectangle the pins and the floor fit the same polynomial envelope.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

def tallCoarseHolderEvent (k N : ℕ) (A : ℝ) : Set Ensemble :=
  {X | ∀ i < N, ∀ s ∈ onScaleInterval k A, ∀ t ∈ onScaleInterval k A, s<t →
    |X i t-X i s| ≤ (k:ℝ)^5*(t-s)^(1/3:ℝ)}

theorem tallCoarseHolderEvent_abs {k N : ℕ} {A : ℝ} {X : Ensemble}
    (h : X ∈ tallCoarseHolderEvent k N A) {i : ℕ} (hi : i < N)
    {s t : ℝ} (hs : s ∈ onScaleInterval k A) (ht : t ∈ onScaleInterval k A) :
    |X i t-X i s| ≤ (k:ℝ)^5*|t-s|^(1/3:ℝ) := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · simpa only [abs_of_pos (sub_pos.mpr hst)] using h i hi s hs t ht hst
  · simp
  · simpa only [abs_sub_comm,abs_of_pos (sub_pos.mpr hts),abs_of_neg (sub_neg.mpr hts),neg_sub]
      using h i hi t ht s hs hts

private def tallCoarseExterior (k i : ℕ) : Set Ensemble :=
  {X | |X i (-4*onScaleTime k)| ≤ (k:ℝ)^2 ∧ |X i (4*onScaleTime k)| ≤ (k:ℝ)^2 ∧
    ∀ t ∈ onScaleInterval k 4, X (i+1) t ≤ (k:ℝ)^2}

private theorem measurableSet_tallCoarseExterior (k i : ℕ) :
    MeasurableSet[exteriorSigma 0 i (-4*onScaleTime k) (4*onScaleTime k)] (tallCoarseExterior k i) := by
  let a := -4*onScaleTime k
  let b := 4*onScaleTime k
  letI : MeasurableSpace Ensemble := exteriorSigma 0 i a b
  have hA : Measurable (fun X : Ensemble => X i a) :=
    measurable_eval_exterior 0 i i a b a (by simp)
  have hB : Measurable (fun X : Ensemble => X i b) :=
    measurable_eval_exterior 0 i i a b b (by simp)
  have hW (t : ℝ) : Measurable (fun X : Ensemble => X (i+1) t) :=
    measurable_eval_exterior 0 i (i+1) a b t (fun h => by have hh := h.1.2; omega)
  have hw : MeasurableSet {X : Ensemble | ∀ t ∈ onScaleInterval k 4, X (i+1) t ≤ (k:ℝ)^2} := by
    simpa only [sub_nonpos] using measurableSet_forall_continuous_nonpos_on (onScaleInterval k 4)
      (fun (X : Ensemble) t => X (i+1) t-(k:ℝ)^2)
      (fun X => (X (i+1)).continuous.sub continuous_const)
      (fun t => (hW t).sub_const _)
  exact (measurableSet_le hA.abs measurable_const).inter ((measurableSet_le hB.abs measurable_const).inter hw)

private theorem coarseExterior_of_completed {P k i : ℕ} (hk : 0 < k) (hi : i < P*k)
    {B L : ℝ} (hB : 1 ≤ B)
    (hEnvelope : (192*B^3)*((P:ℝ)+1)*onScaleTime k^2 ≤ (k:ℝ)^2) {X : Ensemble}
    (hX : X ∈ completeTallRectangleEvent (P*k) k 4 (192*B^3) L) :
    X ∈ tallCoarseExterior k i := by
  let T := onScaleTime k
  let D := 192*B^3
  have ha : -4*T ∈ onScaleInterval k 4 := ⟨le_rfl,by linarith only [onScaleTime_pos hk]⟩
  have hb : 4*T ∈ onScaleInterval k 4 := ⟨by linarith only [onScaleTime_pos hk],le_rfl⟩
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hU {j : ℕ} {t : ℝ} (hj : j ≤ P*k) (ht : t ∈ onScaleInterval k 4) :
      X j t ≤ D*T^2 := by
    have hLoc : X j t ∈ tallRectangleLocation k j D := by
      rcases hj.lt_or_eq with h | rfl
      · exact hX.2 j h t ht
      · exact hX.1.2.1 t ht
    have h := hLoc.2
    change X j t ≤ D*T^2-D⁻¹*onScaleRankHeight j at h
    exact h.trans (sub_le_self _ (mul_nonneg (inv_nonneg.mpr hD)
      (Real.rpow_nonneg (by positivity) _)))
  have hT : 0 ≤ T^2 := sq_nonneg T
  have hBT : D*T^2 ≤ (k:ℝ)^2 :=
    (show D*T^2 ≤ D*((P:ℝ)+1)*T^2 by
      have h := mul_nonneg (mul_nonneg hD (Nat.cast_nonneg (α := ℝ) P)) hT
      linarith only [h]).trans hEnvelope
  have hR : onScaleRankHeight i ≤ (P:ℝ)*T^2 := by
    unfold onScaleRankHeight
    have hP : 1 ≤ P := by
      by_contra! hp
      have he : P = 0 := by omega
      simp [he] at hi
    have hP' : (1:ℝ) ≤ (P:ℝ) := by exact_mod_cast hP
    have hcount : (i:ℝ)+1 ≤ (P:ℝ)*(k:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hi)
    refine (Real.rpow_le_rpow (by positivity) hcount (by norm_num)).trans ?_
    rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),← onScaleTime_sq k]
    apply mul_le_mul_of_nonneg_right _ hT
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hP'
      (show (2/3:ℝ) ≤ 1 by norm_num)
  have hL (t : ℝ) (ht : t ∈ onScaleInterval k 4) : -(k:ℝ)^2 ≤ X i t := by
    have hh := (hX.2 i hi t ht).1
    have h := mul_le_mul_of_nonneg_left hR hD
    change -D*onScaleRankHeight i-D*T^2 ≤ X i t at hh
    have he : D*((P:ℝ)+1)*T^2 = D*((P:ℝ)*T^2)+D*T^2 := by ring
    rw [he] at hEnvelope
    linarith only [h,hh,hEnvelope]
  exact ⟨abs_le.mpr ⟨hL _ ha,(hU hi.le ha).trans hBT⟩,
    abs_le.mpr ⟨hL _ hb,(hU hi.le hb).trans hBT⟩,fun _ ht => (hU (Nat.succ_le_of_lt hi) ht).trans hBT⟩

private theorem coarseHolder_fail_at_rank
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {k i : ℕ} (hk : 0 < k) {A : ℝ} (hA : A ∈ Ioo (0:ℝ) 4)
    {Q₀ C : ℝ} (hQ : Q₀ ≤ (k:ℝ)^2)
    (hH : ∀ (m : ℕ) (x y : Fin (m+1) → ℝ) (f : UnitPath) (κ M F : ℝ),
      0 < κ → κ < 1/2 → 0 ≤ M → 0 ≤ F →
      |x (Fin.last m)| ≤ M → |y (Fin.last m)| ≤ M → (∀ u, f u ≤ F) →
      0 < SixVertexJams.Dyson.independentUnitBridges x y
        (unitBridgeAvoidanceEvent (fun u => (f u:EReal)) (fun _ => ⊤)) →
      ∀ Q ≥ Q₀, normalizedRestriction (SixVertexJams.Dyson.independentUnitBridges x y)
        (unitBridgeAvoidanceEvent (fun u => (f u:EReal)) (fun _ => ⊤))
        (rankInteriorHolderFailure (Fin.last m) κ (18*(Q+(F+M+2*Q)/κ)+2*M)) ≤
        ENNReal.ofReal (C*Real.exp (5*((m+1:ℕ):ℝ)-Q^2/16)))
    (hLarge : 8*(18*(1+4/((4-A)/8))+2) ≤ (k:ℝ)^2) :
    μ (tallCoarseExterior k i ∩
      {X | ∃ s ∈ onScaleInterval k A, ∃ t ∈ onScaleInterval k A, s<t ∧
        (k:ℝ)^5*(t-s)^(1/3:ℝ) < |X i t-X i s|}) ≤
        ENNReal.ofReal (C*Real.exp (5*((i+1:ℕ):ℝ)-((k:ℝ)^2)^2/16)) := by
  let a := -4*onScaleTime k
  let b := 4*onScaleTime k
  let D := b-a
  let d := Real.sqrt D
  let Q := (k:ℝ)^2
  let κ := (4-A)/8
  let H := 18*(Q+(Q+Q+2*Q)/κ)+2*Q
  let U := rankInteriorHolderFailure (Fin.last i) κ H
  let S := normalizeTopBlock (m := i) a b 0
  let E := tallCoarseExterior k i
  have hD : D = 8*onScaleTime k := by dsimp only [D,a,b]; ring
  have h₁ : 1 ≤ D := by rw [hD]; linarith only [one_le_onScaleTime hk]
  have hab : a < b := sub_pos.mp (zero_lt_one.trans_le h₁)
  have hd : 0 < d := Real.sqrt_pos_of_pos (sub_pos.mpr hab)
  have hd₁ : 1 ≤ d := by dsimp only [d]; exact Real.le_sqrt (by norm_num) (by positivity) |>.mpr (by simpa using h₁)
  have hdD : d ≤ D :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one.trans h₁,
      by nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (zero_le_one.trans h₁)]⟩
  have hκ : 0 < κ := by dsimp only [κ]; linarith only [hA.2]
  have hκ' : κ < 1/2 := by dsimp only [κ]; linarith only [hA.1]
  have hH₀ : 0 ≤ H := by dsimp only [H,Q]; positivity
  have hCoef : d*H ≤ (k:ℝ)^5 := by
    have hD' : D ≤ 8*(k:ℝ) := by rw [hD]; exact mul_le_mul_of_nonneg_left (onScaleTime_le_natCast _) (by norm_num)
    have he : H = (18*(1+4/κ)+2)*(k:ℝ)^2 := by dsimp only [H,Q]; field_simp [hκ.ne']; ring
    have h := mul_le_mul_of_nonneg_right hLarge (pow_nonneg (Nat.cast_nonneg k : (0:ℝ)≤k) 3)
    change 8*(18*(1+4/κ)+2)*(k:ℝ)^3 ≤ (k:ℝ)^2*(k:ℝ)^3 at h
    refine (mul_le_mul_of_nonneg_right (hdD.trans hD') hH₀).trans ?_
    rw [he]
    calc
      _ = 8*(18*(1+4/κ)+2)*(k:ℝ)^3 := by ring
      _ ≤ _ := h.trans_eq (by ring)
  have hE : MeasurableSet[exteriorSigma 0 i a b] E := measurableSet_tallCoarseExterior k i
  have hU : MeasurableSet U := (isOpen_rankInteriorHolderFailure ..).measurableSet
  have hSU : MeasurableSet (S ⁻¹' U) := (continuous_normalizeTopBlock a b 0 i).measurable hU
  have hT (t : ℝ) (ht : t ∈ onScaleInterval k A) :
      t ∈ Icc a b ∧ κ ≤ (t-a)/D ∧ (t-a)/D ≤ 1-κ := by
    have hTk := onScaleTime_pos hk
    change -A*onScaleTime k ≤ t ∧ t ≤ A*onScaleTime k at ht
    have hP := mul_lt_mul_of_pos_right hA.2 hTk
    refine ⟨⟨by dsimp only [a]; linarith only [ht.1,hP],
      by dsimp only [b]; linarith only [ht.2,hP]⟩,?_,?_⟩
    · apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
      change κ*D ≤ t-a
      rw [hD]
      dsimp only [κ,a]
      nlinarith only [ht.1]
    · apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
      change t-a ≤ (1-κ)*D
      rw [hD]
      dsimp only [κ,a]
      nlinarith only [ht.2]
  have hSub : E ∩ {X | ∃ s ∈ onScaleInterval k A, ∃ t ∈ onScaleInterval k A, s<t ∧
      (k:ℝ)^5*(t-s)^(1/3:ℝ) < |X i t-X i s|} ⊆ E ∩ extractBlock a b 0 i ⁻¹' (S ⁻¹' U) := by
    rintro X ⟨hX,s,hs,t,ht,hst,hBad⟩
    obtain ⟨hsi,hSl,hSu⟩ := hT s hs
    obtain ⟨hti,hTl,hTu⟩ := hT t ht
    let u := unitTimeOfInterval a b hab ⟨s,hsi⟩
    let v := unitTimeOfInterval a b hab ⟨t,hti⟩
    have hu : physicalTime a b u = s := physicalTime_unitTimeOfInterval hab ⟨s,hsi⟩
    have hv : physicalTime a b v = t := physicalTime_unitTimeOfInterval hab ⟨t,hti⟩
    have huv : (v:ℝ)-(u:ℝ) = (t-s)/D := by
      dsimp only [u,v]
      rw [unitTimeOfInterval_val,unitTimeOfInterval_val,← sub_div]
      congr 1
      ring
    have hdif : 0 < (v:ℝ)-(u:ℝ) := by
      rw [huv]
      exact div_pos (sub_pos.mpr hst) (sub_pos.mpr hab)
    refine ⟨hX,⟨u,v,?_,sub_pos.mp hdif,?_,?_⟩⟩
    · simpa only [u,unitTimeOfInterval_val] using hSl
    · simpa only [v,unitTimeOfInterval_val] using hTu
    · simp only [S,normalizeTopBlock_apply,sub_zero,extractBlock,zero_add,Fin.val_last,
        ContinuousMap.comp_apply,hu,hv,← sub_div,abs_div,huv]
      rw [abs_of_pos (show 0 < Real.sqrt (b-a) from hd)]
      apply (lt_div_iff₀ hd).mpr
      have hLen : (t-s)/D ≤ t-s := div_le_self (sub_nonneg.mpr hst.le) h₁
      have hPow := Real.rpow_le_rpow (div_nonneg (sub_nonneg.mpr hst.le) (sub_pos.mpr hab).le)
        hLen (by norm_num : (0:ℝ) ≤ 1/3)
      have hₚ := mul_le_mul_of_nonneg_left hPow (mul_nonneg hH₀ hd.le)
      have h := mul_le_mul_of_nonneg_right hCoef (Real.rpow_nonneg (sub_nonneg.mpr hst.le) (1/3:ℝ))
      nlinarith only [hₚ,h,hBad]
  refine (measure_mono hSub).trans ?_
  rw [((hG.2.2 a b 0 i hab).2 _ hSU).2 E hE]
  have hBound : ∀ᵐ X ∂μ.restrict E, avoidanceBlockMeasure 1 a b 0 i X (S ⁻¹' U) ≤
      ENNReal.ofReal (C*Real.exp (5*((i+1:ℕ):ℝ)-Q^2/16)) := by
    filter_upwards [ae_restrict_mem (exteriorSigma_le _ _ _ _ _ hE),
      ae_restrict_of_ae (hG.2.2 a b 0 i hab).1] with X hX hP
    let f : UnitPath := d⁻¹ • (X (i+1)).comp (physicalTime a b)
    have hf : normalizedFloor a b 0 i X = fun t => (f t:EReal) := by
      funext t
      simp only [normalizedFloor,sub_zero,f,ContinuousMap.smul_apply,smul_eq_mul,
        ContinuousMap.comp_apply,div_eq_inv_mul,d,D]
    have hP' := normalizedTopBridge_pos hab 0 i X hP
    rw [hf] at hP'
    have hM (x : ℝ) (hx : |x| ≤ Q) : |x/d| ≤ Q := by
      rw [abs_div,abs_of_pos hd]
      exact (div_le_self (abs_nonneg _) hd₁).trans hx
    have hx : |normalizedEndpoint a b 0 a i X (Fin.last i)| ≤ Q := by
      simpa only [normalizedEndpoint,Fin.val_last,sub_zero,d,D] using hM (X i a) hX.1
    have hy : |normalizedEndpoint a b 0 b i X (Fin.last i)| ≤ Q := by
      simpa only [normalizedEndpoint,Fin.val_last,sub_zero,d,D] using hM (X i b) hX.2.1
    have hW (t : UnitTime) : f t ≤ Q := by
      have ht : physicalTime a b t ∈ onScaleInterval k 4 := by
        have h := mul_le_mul_of_nonneg_left t.2.2 (sub_pos.mpr hab).le
        rw [physicalTime_apply]
        exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_pos.mpr hab).le t.2.1),by linarith only [h]⟩
      have hF := hX.2.2 _ ht
      change d⁻¹*X (i+1) (physicalTime a b t) ≤ Q
      rw [← div_eq_inv_mul]
      apply (div_le_iff₀ hd).mpr
      exact hF.trans (le_mul_of_one_le_right (sq_nonneg _) hd₁)
    rw [← Measure.map_apply (continuous_normalizeTopBlock a b 0 i).measurable hU,
      avoidanceBlockMeasure_map_normalizeTopBlock hab,hf]
    exact hH i _ _ f κ Q Q hκ hκ' (sq_nonneg _) (sq_nonneg _) hx hy hW hP' Q hQ
  exact (lintegral_mono_ae hBound).trans (by
    rw [lintegral_const,Measure.restrict_apply_univ]
    exact mul_le_of_le_one_right' prob_le_one)

/-- The quantitative form of the coarse-grid error used in Eq. (14.10),
on the completed rectangle and for a fixed aspect. -/
theorem eventually_tallCoarseHolder_on_completed
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {A : ℝ} (hA : A ∈ Ioo (0:ℝ) 4) :
    ∃ C > 0, ∀ (P : ℕ), ∀ B ≥ 1, ∀ᶠ k : ℕ in atTop, ∀ L : ℝ,
      μ ((boundaryTallRectangleEvent (P*k) k 4 B L ∩
        completeTallRectangleEvent (P*k) k 4 (192*B^3) L) \
          tallCoarseHolderEvent k (P*k) A) ≤ ENNReal.ofReal (C*Real.exp (-(k:ℝ))) := by
  obtain ⟨Q₀,hQ₀,C,hC,hH⟩ := exists_avoidingUnitBridge_bottom_holder_shifted
  refine ⟨C,hC,?_⟩
  intro P B hB
  let K := max Q₀ (8*(18*(1+4/((4-A)/8))+2))
  let W := max (192*B^3*((P:ℝ)+1)) (16*(5*(P:ℝ)+4))
  have hK := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hW := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hK.eventually_ge_atTop K,hW.eventually_ge_atTop W,eventually_ge_atTop P,
    eventually_gt_atTop (0:ℕ)] with k hkK hkW hkP hk L
  let N := P*k
  let E := boundaryTallRectangleEvent N k 4 B L ∩ completeTallRectangleEvent N k 4 (192*B^3) L
  let F (i : Fin N) := E ∩ {X | ∃ s ∈ onScaleInterval k A, ∃ t ∈ onScaleInterval k A, s<t ∧
    (k:ℝ)^5*(t-s)^(1/3:ℝ) < |X i.val t-X i.val s|}
  have hEnvelope : (192*B^3)*((P:ℝ)+1)*onScaleTime k^2 ≤ (k:ℝ)^2 := by
    have hk₁ : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    have hR : onScaleTime k^2 ≤ (k:ℝ) := by
      rw [onScaleTime_sq]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk₁
        (by norm_num : (2/3:ℝ) ≤ 1)
    have hB' : 0 ≤ 192*B^3*((P:ℝ)+1) := by positivity
    have hBound := mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans hkW : 192*B^3*((P:ℝ)+1) ≤ (k:ℝ)) (Nat.cast_nonneg (α := ℝ) k)
    exact (mul_le_mul_of_nonneg_left hR hB').trans (by simpa only [pow_two] using hBound)
  have hExp (i : Fin N) : 5*((i.val+1:ℕ):ℝ)-((k:ℝ)^2)^2/16 ≤ -4*(k:ℝ) := by
    have hn : ((i.val+1:ℕ):ℝ) ≤ (P:ℝ)*(k:ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hk₁ : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    have hCube : (k:ℝ) ≤ (k:ℝ)^3 := le_self_pow₀ hk₁ (by decide)
    have h := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (hkW.trans hCube) :
      16*(5*(P:ℝ)+4) ≤ (k:ℝ)^3) (Nat.cast_nonneg (α := ℝ) k)
    nlinarith only [hn,h]
  have hEach (i : Fin N) : μ (F i) ≤ ENNReal.ofReal (C*Real.exp (-4*(k:ℝ))) := by
    have h := coarseHolder_fail_at_rank hG (i := i.val) hk hA
      ((le_max_left _ _).trans hkK : Q₀ ≤ (k:ℝ)^2) hH ((le_max_right _ _).trans hkK)
    refine (measure_mono ?_).trans (h.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hExp i)) hC.le)))
    exact fun X hX => ⟨coarseExterior_of_completed hk i.isLt hB hEnvelope hX.1.2,hX.2⟩
  have hSub : E \ tallCoarseHolderEvent k N A ⊆ ⋃ i : Fin N, F i := by
    rintro X ⟨hX,hbad⟩
    change ¬ ∀ i < N, ∀ s ∈ onScaleInterval k A, ∀ t ∈ onScaleInterval k A, s<t →
      |X i t-X i s| ≤ (k:ℝ)^5*(t-s)^(1/3:ℝ) at hbad
    push_neg at hbad
    obtain ⟨i,hi,s,hs,t,ht,hst,hbad⟩ := hbad
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hX,s,hs,t,ht,hst,hbad⟩
  refine (measure_mono hSub).trans ((measure_iUnion_fintype_le μ F).trans
    ((Finset.sum_le_sum fun i _ => hEach i).trans ?_))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hP' : (P:ℝ) ≤ (k:ℝ) := by exact_mod_cast hkP
  have hk' : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hN : (N:ℝ) ≤ Real.exp (2*(k:ℝ)) := by
    simp only [N,Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_right hP' hk').trans ?_
    have h : (k:ℝ) ≤ Real.exp (k:ℝ) := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    rw [show 2*(k:ℝ) = (k:ℝ)+(k:ℝ) by ring,Real.exp_add]
    exact mul_le_mul h h hk' (Real.exp_nonneg _)
  calc
    _ ≤ Real.exp (2*(k:ℝ))*(C*Real.exp (-4*(k:ℝ))) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    _ = C*Real.exp (-2*(k:ℝ)) := by
      rw [mul_left_comm,← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hk'])) hC.le

end
end AggarwalHuang
