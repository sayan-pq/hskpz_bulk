import AggarwalHuang.BridgeCutIncrement
import AggarwalHuang.DyadicHolder

/-!
# An interior Hölder estimate for the bottom bridge

On each dyadic grid, use a Gaussian upper bound at the grid points
and the lower chord comparison for adjacent pairs. The geometric
gain in the cutoff absorbs the number of grid points.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

private def dyadicRadius (k : ℕ) : ℝ := (2:ℝ)^((k:ℝ)/6)

private theorem dyadicRadius_pos (k : ℕ) : 0 < dyadicRadius k := by
  unfold dyadicRadius
  positivity

private theorem dyadicRadius_ge_one (k : ℕ) : 1 ≤ dyadicRadius k :=
  Real.one_le_rpow (by norm_num) (by positivity)

private theorem dyadicRadius_sq (k : ℕ) : dyadicRadius k^2 = (2^(1/3:ℝ))^k := by
  rw [dyadicRadius, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  push_cast
  ring

private theorem dyadicRadius_sq_ge (k : ℕ) : 1+(k:ℝ)/5 ≤ dyadicRadius k^2 := by
  rw [dyadicRadius_sq]
  have hComp : (6/5:ℝ) ≤ 2^(1/3:ℝ) := by
    rw [← pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 6/5)
      (Real.rpow_nonneg (by norm_num) _) (by decide : 3 ≠ 0)]
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hComp k)
  have h := one_add_mul_sub_le_pow (show (-1:ℝ) ≤ 6/5 by norm_num) k
  convert h using 1
  ring

private theorem dyadicRadius_scale {w : ℝ} (hw : 0 < w) (hw₁ : w ≤ 1) (k : ℕ) :
    Real.sqrt (w/(2:ℝ)^k)*dyadicRadius k ≤ (w/(2:ℝ)^k)^(1/3:ℝ) ∧
      (w/(2:ℝ)^k)*dyadicRadius k ≤ (w/(2:ℝ)^k)^(1/3:ℝ) := by
  let h := w/(2:ℝ)^k
  have hp : 0 < (2:ℝ)^k := by positivity
  have hh : 0 < h := div_pos hw hp
  have hh₁ : h ≤ 1 := (div_le_one hp).mpr (hw₁.trans (one_le_pow₀ (by norm_num)))
  have hR : dyadicRadius k ≤ h^(-(1/6:ℝ)) := by
    rw [dyadicRadius, show (k:ℝ)/6 = (k:ℝ)*(1/6) by ring,
      Real.rpow_neg hh.le, ← Real.inv_rpow hh.le,
      Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.rpow_le_rpow hp.le _ (by norm_num)
    change (2:ℝ)^k ≤ (w/(2:ℝ)^k)⁻¹
    rw [inv_div, le_div_iff₀ hw]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hw₁ hp.le
  have hs : Real.sqrt h*dyadicRadius k ≤ h^(1/3:ℝ) := by
    refine (mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hh]
    norm_num
  refine ⟨hs,?_⟩
  have hSQ : h ≤ Real.sqrt h :=
    (Real.le_sqrt hh.le hh.le).mpr (by nlinarith only [mul_nonneg hh.le (sub_nonneg.mpr hh₁)])
  exact (mul_le_mul_of_nonneg_right hSQ (dyadicRadius_pos k).le).trans hs

private theorem normalizedRestriction_iUnion_fin_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (N : ℕ) (F : Fin N → Set X) {r : ℝ}
    (hF : ∀ j, μ (F j) ≤ ENNReal.ofReal r) :
    μ (⋃ j, F j) ≤ ENNReal.ofReal ((N:ℝ)*r) := by
  refine (measure_iUnion_fintype_le μ F).trans ((Finset.sum_le_sum fun j _ => hF j).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]

/-- Universal constants for the interior bottom bridge estimate. -/
theorem exists_avoidingUnitBridge_bottom_holder :
    ∃ Q₀ ≥ 1, ∃ C > 0, ∀ (m : ℕ) (x y : Fin (m+1) → ℝ),
    ∀ (f : UnitPath), x (Fin.last m)=0 → y (Fin.last m)=0 →
    ∀ κ M : ℝ, 0 < κ → κ < 1/2 → 0 ≤ M →
    (∀ t, f t ≤ M) →
    0 < independentUnitBridges x y
      (unitBridgeAvoidanceEvent (fun t => (f t:EReal)) (fun _ => ⊤)) →
    ∀ Q ≥ Q₀,
      let U := M+2*Q
      normalizedRestriction (independentUnitBridges x y)
        (unitBridgeAvoidanceEvent (fun t => (f t:EReal)) (fun _ => ⊤))
        {p | ∃ s t : UnitTime, κ ≤ (s:ℝ) ∧ (s:ℝ) < t ∧ (t:ℝ) ≤ 1-κ ∧
          18*(Q+U/κ)*((t:ℝ)-(s:ℝ))^(1/3:ℝ) < |p (Fin.last m) t-p (Fin.last m) s|} ≤
        ENNReal.ofReal (C*Real.exp (5*((m+1:ℕ):ℝ)-Q^2/16)) := by
  obtain ⟨C₀,hC₀,hTail⟩ :=
    exists_brownianUnitBridgeMeasure_nearSharpTail (η := 1/2) (by norm_num) (by norm_num)
  have ht := (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_mul_atTop
      (by norm_num : (0:ℝ)<1/8)))).const_mul C₀
  have hL : Tendsto (fun r : ℝ => C₀*Real.exp (-r^2/8)) atTop (𝓝 0) := by
    convert ht using 1
    · funext r
      simp only [Function.comp_apply]
      congr 2
      ring
    · ring
  have hP : ∀ᶠ r : ℝ in atTop, ENNReal.ofReal (C₀*Real.exp (-r^2/8)) ≤ (4:ℝ≥0∞)⁻¹ := by
    have he : (0:ℝ≥0∞) < (4:ℝ≥0∞)⁻¹ := by norm_num
    have h := ENNReal.tendsto_ofReal hL
    rw [ENNReal.ofReal_zero] at h
    exact (h.eventually (gt_mem_nhds he)).mono fun _ hx => hx.le
  obtain ⟨Q₁,hQ₁⟩ := eventually_atTop.mp hP
  let C := 32+16*C₀
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨max 10 Q₁,(by norm_num : (1:ℝ) ≤ 10).trans (le_max_left _ _),C,hC,?_⟩
  intro m x y f hx hy κ M hκ hκ' hM hf hAcc Q hQ U
  let μ := normalizedRestriction (independentUnitBridges x y)
    (unitBridgeAvoidanceEvent (fun t => (f t:EReal)) (fun _ => ⊤))
  have hQ₁' : Q₁ ≤ Q := (le_max_right _ _).trans hQ
  have hQ₁₀ : 10 ≤ Q := (le_max_left _ _).trans hQ
  have hQp : 0 < Q := by linarith only [hQ₁₀]
  have hU : 0 ≤ U := add_nonneg hM (mul_nonneg (by norm_num) hQp.le)
  have hw : 0 < 1-2*κ := by linarith only [hκ']
  have hw₁ : 1-2*κ ≤ 1 := by linarith only [hκ]
  let w := 1-2*κ
  let a (k j : ℕ) : ℝ := κ+w*((j:ℝ)/(2:ℝ)^k)
  have ha (k j : ℕ) (hj : j ≤ 2^k) : a k j ∈ Icc κ (1-κ) := by
    have hL : 0 ≤ (j:ℝ)/(2:ℝ)^k := by positivity
    have hU : (j:ℝ)/(2:ℝ)^k ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hj)
    have hD := mul_le_mul_of_nonneg_left hU hw.le
    have hN := mul_nonneg hw.le hL
    change κ ≤ κ+w*((j:ℝ)/(2:ℝ)^k) ∧ κ+w*((j:ℝ)/(2:ℝ)^k) ≤ 1-κ
    dsimp only [w] at *
    constructor <;> linarith only [hD,hN]
  let s (k : ℕ) (j : Fin (2^k+1)) : UnitTime :=
    ⟨a k j, hκ.le.trans (ha k j (Nat.le_of_lt_succ j.isLt)).1,
      (ha k j (Nat.le_of_lt_succ j.isLt)).2.trans (by linarith only [hκ])⟩
  let l (k : ℕ) (j : Fin (2^k)) : UnitTime := s k j.castSucc
  let r (k : ℕ) (j : Fin (2^k)) : UnitTime := s k j.succ
  let d (k : ℕ) : ℝ := w/(2:ℝ)^k
  have hd (k : ℕ) : 0 < d k := div_pos hw (by positivity)
  have hstep (k : ℕ) (j : Fin (2^k)) : (r k j:ℝ)-(l k j:ℝ) = d k := by
    change a k (j.val+1) - a k j = _
    dsimp only [a,d]
    rw [Nat.cast_add,Nat.cast_one]
    ring
  let R (k : ℕ) := Q * dyadicRadius k
  have hR (k : ℕ) : 0 < R k := mul_pos hQp (dyadicRadius_pos k)
  have hRQ (k : ℕ) : Q ≤ R k :=
    le_mul_of_one_le_right hQp.le (dyadicRadius_ge_one k)
  let E (k : ℕ) (j : Fin (2^k+1)) : Set (Block m) :=
    {p | M+2*R k ≤ p (Fin.last m) (s k j)}
  let F (k : ℕ) (j : Fin (2^k)) : Set (Block m) :=
    {p | p (Fin.last m) (l k j) ≤ M+2*R k ∧ p (Fin.last m) (r k j) ≤ M+2*R k ∧
      Real.sqrt (d k)*R k + d k*(M+2*R k)/κ <
        |p (Fin.last m) (r k j)-p (Fin.last m) (l k j)|}
  have hE (k : ℕ) (j : Fin (2^k+1)) :
      μ (E k j) ≤ ENNReal.ofReal (2*C₀*Real.exp (-(R k)^2/8)) := by
    have hh : brownianUnitBridgeMeasure {p | R k/2 < ‖p‖} ≤
        ENNReal.ofReal (C₀*Real.exp (-(R k)^2/8)) := by
      refine (hTail (R k/2) (div_nonneg (hR k).le (by norm_num))).trans_eq ?_
      congr 2
      ring
    have hquarter := hh.trans (hQ₁ (R k) (hQ₁'.trans (hRQ k)))
    have hμ := unitBridgeAvoidance_bottom_upperTail_of_norm x y
      (continuous_coe_real_ereal.comp f.continuous) (hR k)
      (by rw [hx]; exact hM) (by rw [hy]; exact hM)
      (fun t => EReal.coe_le_coe_iff.mpr (hf t)) hAcc hquarter (s k j)
    have hMeas : MeasurableSet (E k j) := measurableSet_le measurable_const
      (bridgeBottom_eval_measurable m (s k j))
    dsimp only [μ]
    rw [normalizedRestriction_apply_ratio _ _ hMeas]
    refine hμ.trans ((mul_le_mul_right hh 2).trans_eq ?_)
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hF (k : ℕ) (j : Fin (2^k)) :
      μ (F k j) ≤ ENNReal.ofReal (8*Real.exp (5*((m+1:ℕ):ℝ)-(529/5000)*(R k)^2)) := by
    have hst : l k j < r k j := by
      change (l k j:ℝ) < r k j
      rw [← sub_pos, hstep]
      exact hd k
    have h := avoidingUnitBridge_increment_event_le x y f hx hy hst hκ
      (ha k _ (Nat.le_of_lt_succ (j.castSucc).isLt)).1
      (ha k _ (Nat.le_of_lt_succ (j.succ).isLt)).2
      (M := M+2*R k) (add_nonneg hM (mul_nonneg (by norm_num) (hR k).le)) (hR k)
    simpa only [μ,F,hstep] using h
  have hSubset :
      {p : Block m | ∃ s t : UnitTime, κ ≤ (s:ℝ) ∧ (s:ℝ) < t ∧ (t:ℝ) ≤ 1-κ ∧
        18*(Q+U/κ)*((t:ℝ)-(s:ℝ))^(1/3:ℝ) < |p (Fin.last m) t-p (Fin.last m) s|} ⊆
          (⋃ k, ⋃ j, E k j) ∪ (⋃ k, ⋃ j, F k j) := by
    intro p hp
    by_contra! hb
    have hbE : ∀ k j, p ∉ E k j := by
      intro k j hj
      exact hb (Or.inl (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨j,hj⟩⟩))
    have hbF : ∀ k j, p ∉ F k j := by
      intro k j hj
      exact hb (Or.inr (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨j,hj⟩⟩))
    let cl (t : ℝ) : UnitTime := ⟨min 1 (max 0 (κ+w*t)),
      le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
    have hCl : Continuous cl :=
      (continuous_const.min (continuous_const.max (continuous_const.add
        (continuous_const.mul continuous_id)))).subtype_mk _
    have hClEval {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : (cl t:ℝ) = κ+w*t := by
      dsimp only [cl]
      rw [max_eq_right (add_nonneg hκ.le (mul_nonneg hw.le ht.1)), min_eq_right]
      have h := mul_le_mul_of_nonneg_left ht.2 hw.le
      change (1-2*κ)*t ≤ (1-2*κ)*1 at h
      linarith only [h,hκ]
    let g (t : ℝ) := p (Fin.last m) (cl t)
    have hg : Continuous g := (p (Fin.last m)).continuous.comp hCl
    let K := (Q+U/κ)*w^(1/3:ℝ)
    have hK : 0 ≤ K := by dsimp only [K]; positivity
    have hGrid (k j : ℕ) (hj : j < 2^k) :
        |g ((j:ℝ)/(2:ℝ)^k)-g (((j:ℝ)+1)/(2:ℝ)^k)| ≤
          K*(((2:ℝ)^k)⁻¹)^(1/3:ℝ) := by
      let jj : Fin (2^k) := ⟨j,hj⟩
      have hpN : 0 < (2:ℝ)^k := by positivity
      have hPt (i : ℕ) (hi : i ≤ 2^k) : (i:ℝ)/(2:ℝ)^k ∈ Icc (0:ℝ) 1 :=
        ⟨by positivity,(div_le_one hpN).mpr (by exact_mod_cast hi)⟩
      have h₁ : cl ((j:ℝ)/(2:ℝ)^k) = l k jj := Subtype.ext (hClEval (hPt j hj.le))
      have h₂ : cl (((j:ℝ)+1)/(2:ℝ)^k) = r k jj := by
        rw [← Nat.cast_one,← Nat.cast_add]
        exact Subtype.ext (hClEval (hPt (j+1) hj))
      dsimp only [g]
      rw [h₁,h₂,abs_sub_comm]
      have hLeft : p (Fin.last m) (l k jj) ≤ M+2*R k :=
        (lt_of_not_ge (hbE k jj.castSucc)).le
      have hRight : p (Fin.last m) (r k jj) ≤ M+2*R k :=
        (lt_of_not_ge (hbE k jj.succ)).le
      have h : |p (Fin.last m) (r k jj)-p (Fin.last m) (l k jj)| ≤
          Real.sqrt (d k)*R k + d k*(M+2*R k)/κ :=
        le_of_not_gt fun h' => hbF k jj ⟨hLeft,hRight,h'⟩
      apply h.trans
      have hOne := dyadicRadius_ge_one k
      have hScale := dyadicRadius_scale hw hw₁ k
      change Real.sqrt (d k)*dyadicRadius k ≤ (d k)^(1/3:ℝ) ∧
        d k*dyadicRadius k ≤ (d k)^(1/3:ℝ) at hScale
      have hRu : M+2*R k ≤ U*dyadicRadius k := by
        dsimp only [R,U]
        have hM' := mul_le_mul_of_nonneg_left hOne hM
        nlinarith only [hM']
      have h1 := mul_le_mul_of_nonneg_left hScale.1 hQp.le
      have h2 := mul_le_mul_of_nonneg_left hScale.2 (div_nonneg hU hκ.le)
      have hRu' := mul_le_mul_of_nonneg_right hRu (div_nonneg (hd k).le hκ.le)
      have h3 : (d k)^(1/3:ℝ) = w^(1/3:ℝ)*(((2:ℝ)^k)⁻¹)^(1/3:ℝ) := by
        rw [show d k = w*((2:ℝ)^k)⁻¹ by rfl, Real.mul_rpow hw.le (by positivity)]
      dsimp only [K]
      rw [mul_assoc, ← h3]
      dsimp only [R]
      simp only [div_eq_mul_inv] at h2 hRu' ⊢
      nlinarith only [h1,h2,hRu']
    obtain ⟨a,b,ha,hab,hb,hLarge⟩ := hp
    let a' := ((a:ℝ)-κ)/w
    let b' := ((b:ℝ)-κ)/w
    have ha' : a' ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr ha) hw.le, (div_le_one hw).mpr (by change (a:ℝ)-κ ≤ 1-2*κ; linarith only [hab,hb])⟩
    have hb' : b' ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (by linarith only [ha,hab]) hw.le, (div_le_one hw).mpr (by change (b:ℝ)-κ ≤ 1-2*κ; linarith only [hb])⟩
    have hA : cl a' = a := by
      apply Subtype.ext
      rw [hClEval ha']
      dsimp only [a']
      rw [mul_div_cancel₀ _ hw.ne']
      ring
    have hB : cl b' = b := by
      apply Subtype.ext
      rw [hClEval hb']
      dsimp only [b']
      rw [mul_div_cancel₀ _ hw.ne']
      ring
    have h := holder_oneThird_of_dyadic hg hK hGrid ha' hb'
    have hd' : b'-a' = ((b:ℝ)-(a:ℝ))/w := by dsimp only [a',b']; ring
    have hD : 0 ≤ (b:ℝ)-(a:ℝ) := sub_nonneg.mpr hab.le
    have hPow : w^(1/3:ℝ)*|b'-a'|^(1/3:ℝ) = ((b:ℝ)-(a:ℝ))^(1/3:ℝ) := by
      rw [hd',abs_of_nonneg (div_nonneg hD hw.le), ← Real.mul_rpow hw.le (div_nonneg hD hw.le)]
      rw [mul_div_cancel₀ _ hw.ne']
    dsimp only [g,K] at h
    rw [hA,hB,show 18*((Q+U/κ)*w^(1/3:ℝ))*|b'-a'|^(1/3:ℝ) =
      18*(Q+U/κ)*(w^(1/3:ℝ)*|b'-a'|^(1/3:ℝ)) by ring,hPow] at h
    exact (not_lt_of_ge h) hLarge
  have hqsq : (100:ℝ) ≤ Q^2 := by
    simpa only [show (10:ℝ)^2 = 100 by norm_num] using
      pow_le_pow_left₀ (show (0:ℝ) ≤ 10 by norm_num) hQ₁₀ 2
  have hExp (k : ℕ) : - (R k)^2/16 ≤ -Q^2/16- (k:ℝ) := by
    dsimp only [R]
    rw [mul_pow]
    have h := mul_le_mul_of_nonneg_left (dyadicRadius_sq_ge k) (sq_nonneg Q)
    have h' := mul_le_mul_of_nonneg_right hqsq (Nat.cast_nonneg (α := ℝ) k)
    nlinarith only [h,h']
  have hWeight (k : ℕ) : ((2:ℝ)^k)*Real.exp (-(R k)^2/16) ≤
      Real.exp (-Q^2/16)*(3/4:ℝ)^k := by
    have hBase : 2*Real.exp (-1) ≤ (3/4:ℝ) := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      apply (div_le_iff₀ (Real.exp_pos 1)).mpr
      have hh := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (1:ℝ)) 5
      simp_rw [Finset.sum_range_succ, Nat.factorial_succ] at hh
      norm_num at hh
      linarith only [hh]
    calc
      _ ≤ (2:ℝ)^k*Real.exp (-Q^2/16-(k:ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hExp k)) (by positivity)
      _ = Real.exp (-Q^2/16)*(2*Real.exp (-1))^k := by
        rw [show -Q^2/16-(k:ℝ) = -Q^2/16+(-1)*(k:ℝ) by ring,
          Real.exp_add, Real.exp_mul, Real.rpow_natCast, mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hBase _) (Real.exp_nonneg _)
  have hEF (k : ℕ) : μ ((⋃ j, E k j) ∪ (⋃ j, F k j)) ≤
      ENNReal.ofReal ((8+4*C₀)*Real.exp (5*((m+1:ℕ):ℝ)-Q^2/16)*(3/4:ℝ)^k) := by
    refine (measure_union_le _ _).trans ((add_le_add
      (normalizedRestriction_iUnion_fin_bound μ _ (E k) (hE k))
      (normalizedRestriction_iUnion_fin_bound μ _ (F k) (hF k))).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    have hCount : (2:ℝ)^k+1 ≤ 2*(2:ℝ)^k := by
      have hh : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
      linarith only [hh]
    have hEexp : -(R k)^2/8 ≤ 5*((m+1:ℕ):ℝ)-(R k)^2/16 := by
      nlinarith only [sq_nonneg (R k),Nat.cast_nonneg (α := ℝ) (m+1)]
    have hFexp : 5*((m+1:ℕ):ℝ)-(529/5000)*(R k)^2 ≤ 5*((m+1:ℕ):ℝ)-(R k)^2/16 := by
      nlinarith only [sq_nonneg (R k)]
    have hW := hWeight k
    simp only [Nat.cast_add,Nat.cast_one] at hEexp hFexp
    rw [show 5*((m:ℝ)+1)-Q^2/16 = 5*((m:ℝ)+1)+(-Q^2/16) by ring, Real.exp_add]
    have hh := mul_le_mul_of_nonneg_left hW
      (mul_nonneg (show 0 ≤ 8+4*C₀ by positivity) (Real.exp_nonneg (5*((m+1:ℕ):ℝ))))
    simp only [Nat.cast_add,Nat.cast_one] at hh
    apply le_trans _ (hh.trans_eq (by ring))
    have h1 := mul_le_mul hCount (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hEexp)
      (show 0 ≤ 2*C₀ by positivity)) (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hFexp)
      (show 0 ≤ (2:ℝ)^k*8 by positivity)
    have he : Real.exp (5*((m+1:ℕ):ℝ)-(R k)^2/16) =
        Real.exp (5*((m+1:ℕ):ℝ))*Real.exp (-(R k)^2/16) := by rw [← Real.exp_add]; congr 1; ring
    simp only [Nat.cast_add,Nat.cast_one] at he
    rw [he] at h1 h2
    nlinarith only [h1,h2]
  have hUnion : (⋃ k, ⋃ j, E k j) ∪ (⋃ k, ⋃ j, F k j) =
      ⋃ k, (⋃ j, E k j) ∪ (⋃ j, F k j) := by
    ext p
    simp only [mem_union,mem_iUnion]
    constructor
    · rintro (⟨k,j,h⟩ | ⟨k,j,h⟩)
      · exact ⟨k,Or.inl ⟨j,h⟩⟩
      · exact ⟨k,Or.inr ⟨j,h⟩⟩
    · rintro ⟨k,h|h⟩
      · exact Or.inl ⟨k,h⟩
      · exact Or.inr ⟨k,h⟩
  refine (measure_mono hSubset).trans ?_
  rw [hUnion]
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hEF).trans_eq ?_)
  have hS := summable_geometric_of_lt_one (show 0 ≤ (3/4:ℝ) by norm_num)
    (show (3/4:ℝ) < 1 by norm_num)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hS.mul_left _),
    tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  congr 1
  simp only [C]
  ring

end

end AggarwalHuang
