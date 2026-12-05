module

public import HalfSpaceKPZ.Polymer.AiryBridgeActiveRanks
public import HalfSpaceKPZ.Polymer.AiryBridgeRankLocalization
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The corrected active-rank bound in DOV Proposition 6.7 -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

private def airySortedClosePairEvent (p N : ℕ) (s a len δ : ℝ) :
    Set (ℕ × ℝ → ℝ) :=
  {x | ∃ e : (Fin p ⊕ Fin p) ↪ Fin N,
    StrictAnti (fun j ↦ x ((e (.inl j)).val,s)) ∧
    ∀ j, x ((e (.inl j)).val,s) ∈ Ioo (-a) (-a+len) ∧
      -a < x ((e (.inr j)).val,s) ∧
      |x ((e (.inl j)).val,s)-x ((e (.inr j)).val,s)| < δ}

private theorem measurableSet_airySortedClosePairEvent (p N : ℕ) (s a len δ : ℝ) :
    MeasurableSet (airySortedClosePairEvent p N s a len δ) := by
  classical
  let E := (Fin p ⊕ Fin p) ↪ Fin N
  let u (e : E) (j : Fin p) (x : ℕ × ℝ → ℝ) := x ((e (.inl j)).val,s)
  let v (e : E) (j : Fin p) (x : ℕ × ℝ → ℝ) := x ((e (.inr j)).val,s)
  have mu (e : E) (j : Fin p) : Measurable (u e j) := measurable_pi_apply _
  have mv (e : E) (j : Fin p) : Measurable (v e j) := measurable_pi_apply _
  rw [show airySortedClosePairEvent p N s a len δ =
    ⋃ e : E, (⋂ (i : Fin p) (j : Fin p) (_ : i < j), {x | u e j x < u e i x}) ∩
      ⋂ j : Fin p, {x | u e j x ∈ Ioo (-a) (-a+len) ∧ -a < v e j x ∧ |u e j x-v e j x| < δ} by
    ext x
    simp only [airySortedClosePairEvent,mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_iInter,StrictAnti,u,v]
    exact ⟨fun ⟨e,h,h'⟩ ↦ ⟨e,fun _ _ hij ↦ h hij,h'⟩,
      fun ⟨e,h,h'⟩ ↦ ⟨e,fun _ _ hij ↦ h _ _ hij,h'⟩⟩]
  refine MeasurableSet.iUnion fun e ↦
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (mu e j) (mu e i)).inter (MeasurableSet.iInter fun j ↦ ?_)
  exact (mu e j measurableSet_Ioo).inter
    ((measurableSet_lt measurable_const (mv e j)).inter
      (measurableSet_lt (continuous_abs.measurable.comp ((mu e j).sub (mv e j))) measurable_const))

/-- Spatial localization uses just the two boundary ranks of the enlarged
window at either endpoint of the slab. -/
private theorem exists_airyBridgeActiveRankTail_localized :
    ∃ B c C D : ℝ, 0 < B ∧ 0 < c ∧ 0 < C ∧ 0 < D ∧
      ∀ {n ℓ : ℕ} (r : Fin ℓ) (lo hi : Fin (n+1)) (a : ℝ) (T : ℝ≥0)
        (A K δ δ' b : ℝ) (p : ℕ),
        lo ≤ hi → 1 ≤ A → A ≤ K → ((n+1:ℕ):ℝ) ≤ 2*K →
        (hi.val:ℝ)-(lo.val:ℝ)+2 ≤ A → B*log ((n:ℝ)+2) ≤ sqrt A →
        0 ≤ δ → δ < δ' → ((8*p:ℕ):ℝ) ≤ b →
        parabolicAiryRankedPathLaw.real
          {f | b < (airyBridgeActiveRankCount δ (airyBridgeAiryExterior n ℓ a T f).1 r lo hi:ℝ)} ≤
        4*C*exp (-c*sqrt A)+2*((D*A*K*δ'^3)^p/(p.factorial:ℝ)) := by
  obtain ⟨B,c,C,hB,hc,hC,hRigidity⟩ := exists_airyRankedProcessLaw_classical_location_tails
  obtain ⟨J,hJ,hClose⟩ := exists_airyRankedProcessLaw_sorted_close_pairs_le
  obtain ⟨D,hD,hLoc⟩ := exists_airyBridgeRankLocalization_sqrt_interval
  refine ⟨B,c,C,J*D,hB,hc,hC,by positivity,?_⟩
  intro n ℓ r lo hi a T A K δ δ' b p hlohi hA hAK hK hWidth hLog hδ hδ' hb
  let L : Fin (n+1) := ⟨lo.val-1,lt_of_le_of_lt (Nat.sub_le ..) lo.isLt⟩
  let U : Fin (n+1) := ⟨min n (hi.val+1),(min_le_left _ _).trans_lt (Nat.lt_succ_self _)⟩
  let rank (j : Fin (n+1)) := ((j.val+1:ℕ):ℝ)
  have hRank₁ (j : Fin (n+1)) : 1 ≤ rank j := by
    unfold rank
    exact_mod_cast (show 1 ≤ j.val+1 by omega)
  have hRankMax (j : Fin (n+1)) : rank j ≤ ((n+1:ℕ):ℝ) := by
    unfold rank
    exact_mod_cast Nat.succ_le_of_lt j.isLt
  have hLlo : L ≤ lo := Nat.sub_le ..
  have hhiU : hi ≤ U := le_min (Nat.le_of_lt_succ hi.isLt) (Nat.le_succ _)
  have hLU : L ≤ U := hLlo.trans (hlohi.trans hhiU)
  have hUL : rank U ≤ rank L+A := by
    have h₀ : (lo.val:ℝ) ≤ (L.val:ℝ)+1 := by
      exact_mod_cast (show lo.val ≤ L.val+1 by dsimp [L]; omega)
    have h₁ : (U.val:ℝ) ≤ (hi.val:ℝ)+1 := by
      exact_mod_cast (show U.val ≤ hi.val+1 from min_le_right _ _)
    dsimp [rank]
    push_cast
    linarith only [h₀,h₁,hWidth]
  obtain ⟨depth,len,hDepth,hLen,hProd,hBand⟩ :=
    hLoc A hA K hAK (rank L) (hRank₁ L) ((hRankMax L).trans hK)
  let F := airyBridgeAiryExterior n ℓ a T
  let μ := parabolicAiryRankedPathLaw
  let G (f : ℕ → C(ℝ,ℝ)) (q : ℕ × ℝ) := f q.1 q.2+q.2^2
  let time (j : Fin (ℓ+1)) := a+j.val*(T:ℝ)
  let R (s : ℝ) (j : Fin (n+1)) : Set (ℕ × ℝ → ℝ) :=
    {x | sqrt A*(rank j)^(-(1/3:ℝ)) <
      |x (j.val,s)+airyClassicalRankConstant*(rank j)^(2/3:ℝ)|}
  let P (s : ℝ) := airySortedClosePairEvent p (n+1) s depth len δ'
  let E (s : ℝ) := (G ⁻¹' R s L ∪ G ⁻¹' R s U) ∪ G ⁻¹' P s
  have mG : Measurable G := Measurable.of_eval fun q ↦
    ((ContinuousMap.measurable_eval q.2).comp (measurable_pi_apply q.1)).add_const _
  have hG : μ.map G = airyRankedProcessLaw := parabolicAiryRankedPathLaw_map_restoredEvaluation
  have mR (s : ℝ) (j : Fin (n+1)) : MeasurableSet (R s j) := by
    have hEval : Measurable (fun x : ℕ × ℝ → ℝ ↦ x (j.val,s)) := measurable_pi_apply _
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (hEval.add_const _))
  have hR (s : ℝ) (j : Fin (n+1)) : μ.real (G ⁻¹' R s j) ≤ C*exp (-c*sqrt A) := by
    rw [← map_measureReal_apply mG (mR s j),hG]
    have hj : ((j.val:ℕ):ℝ) ≤ (n:ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)
    have hJ := log_le_log (show 0 < (j.val:ℝ)+2 by positivity)
      (add_le_add_left hj 2)
    exact hRigidity j.val s (sqrt A) ((mul_le_mul_of_nonneg_left hJ hB.le).trans hLog)
  have hδ'₀ := hδ.trans hδ'.le
  have hDepth₀ := zero_le_one.trans hDepth
  have hP (s : ℝ) : μ.real (G ⁻¹' P s) ≤ ((J*D)*A*K*δ'^3)^p/(p.factorial:ℝ) := by
    rw [← map_measureReal_apply mG (measurableSet_airySortedClosePairEvent ..),hG]
    have h := hClose depth hDepth len δ' hLen (hδ.trans hδ'.le) p (n+1) s
    change (p.factorial:ℝ≥0∞)*airyRankedProcessLaw (P s) ≤ _ at h
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity)] at hr
    have hn : 0 < (p.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    apply (le_div_iff₀ hn).mpr
    have hBase : J*depth^2*len*δ'^3 ≤ (J*D)*A*K*δ'^3 := by
      rw [show J*depth^2*len = J*(depth^2*len) by ring,
        show J*D*A*K = J*(D*A*K) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hProd hJ.le)
        (pow_nonneg (hδ.trans hδ'.le) _)
    rw [mul_comm]
    exact hr.trans (pow_le_pow_left₀ (by positivity) hBase _)
  have hSub : ∀ᵐ f ∂μ, f ∈ {f | b < (airyBridgeActiveRankCount δ (F f).1 r lo hi:ℝ)} →
      f ∈ E (time r.castSucc) ∪ E (time r.succ) := by
    filter_upwards [ae_parabolicAiryRankedPathLaw_strict_order] with f hf hfBig
    have hBig : 8*p ≤ airyBridgeActiveRankCount δ (F f).1 r lo hi := by
      exact_mod_cast hb.trans (le_of_lt (show b < (airyBridgeActiveRankCount δ (F f).1 r lo hi:ℝ) from hfBig))
    obtain ⟨t,ht,e,hSort,hRange,hGap⟩ :=
      airyBridgeActiveRankCount_exists_disjoint_close_pairs r lo hi p hBig
    have hE : f ∈ E (time t) := by
      by_cases hL : G f ∈ R (time t) L
      · exact Or.inl (Or.inl hL)
      by_cases hU : G f ∈ R (time t) U
      · exact Or.inl (Or.inr hU)
      have hLower := (hBand (rank U) ⟨Nat.cast_le.mpr (Nat.succ_le_succ hLU),hUL⟩
        (G f (U.val,time t)) (le_of_not_gt hU)).1
      have hUpper := (hBand (rank L) ⟨le_rfl,le_add_of_nonneg_right (zero_le_one.trans hA)⟩
        (G f (L.val,time t)) (le_of_not_gt hL)).2
      have hMember (j : Fin p ⊕ Fin p) : G f ((e j).val,time t) ∈ Ioo (-depth) (-depth+len) := by
        have hj := hRange j
        have hLo : L.val ≤ (e j).val := by dsimp [L]; omega
        have hHi : (e j).val ≤ U.val := by
          exact le_min (Nat.le_of_lt_succ (e j).isLt) hj.2
        have h₀ := add_le_add_left ((hf (time t)).antitone hLo) ((time t)^2)
        have h₁ := add_le_add_left ((hf (time t)).antitone hHi) ((time t)^2)
        exact ⟨hLower.trans_le h₁,h₀.trans_lt hUpper⟩
      apply Or.inr
      refine ⟨e,fun i j hij ↦ add_lt_add_left (hf (time t) (hSort hij)) _,fun j ↦ ?_⟩
      exact ⟨hMember (.inl j),(hMember (.inr j)).1,by
        dsimp [G]
        rw [add_sub_add_right_eq_sub]
        exact (hGap j).trans_lt hδ'⟩
    rcases ht with h|h
    · exact Or.inl (h ▸ hE)
    · exact Or.inr (h ▸ hE)
  have hBound (s : ℝ) : μ.real (E s) ≤
      2*C*exp (-c*sqrt A)+((J*D)*A*K*δ'^3)^p/(p.factorial:ℝ) := by
    refine (measureReal_union_le _ _).trans (add_le_add ?_ (hP s))
    exact (measureReal_union_le _ _).trans ((add_le_add (hR s L) (hR s U)).trans_eq (by ring))
  have hMono := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hSub)
  exact hMono.trans ((measureReal_union_le _ _).trans
    ((add_le_add (hBound _) (hBound _)).trans_eq (by ring)))

private theorem closePair_factorial_tail {D q m : ℝ} (hD : 0 ≤ D) (hq : 0 ≤ q)
    (hm : 32 ≤ m) (hmD : 256*D ≤ m) :
    let p := ⌊m*(1+q)/16⌋₊
    (D*q)^p/(p.factorial:ℝ) ≤ exp (-m/128) := by
  let x := m*(1+q)
  let p := ⌊x/16⌋₊
  have hm₀ : 0 ≤ m := by linarith
  have hx : m ≤ x := by dsimp [x]; nlinarith only [mul_nonneg hm₀ hq]
  have hp : x/32 ≤ (p:ℝ) := by
    have hFloor : x/16 < (p:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hFloor,hx,hm]
  have hLog : (1/2:ℝ) ≤ log 2 := by
    simpa only [show (1:ℝ)-2⁻¹ = 1/2 by norm_num] using one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  have hTerm := pow_div_factorial_le_exp (2*D*q) (show 0 ≤ 2*D*q by positivity) p
  have hExp : 2*D*q-(p:ℝ)*log 2 ≤ -m/128 := by
    have h₀ := mul_le_mul_of_nonneg_right hmD hq
    have h₁ := mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg (α := ℝ) p)
    dsimp only [x] at hp hx
    linarith only [h₀,h₁,hp,hx]
  change (D*q)^p/(p.factorial:ℝ) ≤ _
  calc
    _ = ((2*D*q)^p/(p.factorial:ℝ))*exp (-(p:ℝ)*log 2) := by
      rw [show -(p:ℝ)*log 2 = -((p:ℝ)*log 2) by ring,exp_neg,exp_natCast_mul,exp_log (by norm_num)]
      rw [show (2*D*q)^p = (2:ℝ)^p*(D*q)^p by rw [mul_assoc,mul_pow]]
      have h₂ : (2:ℝ)^p ≠ 0 := by positivity
      field_simp
    _ ≤ exp (2*D*q)*exp (-(p:ℝ)*log 2) := mul_le_mul_of_nonneg_right hTerm (exp_nonneg _)
    _ = exp (2*D*q-(p:ℝ)*log 2) := by rw [← exp_add]; congr 1; ring
    _ ≤ _ := exp_le_exp.mpr hExp

private theorem eventually_log_mesh_le {α B : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (hB : 0 < B) :
    ∀ᶠ k : ℕ in atTop, B*log (2*(k:ℝ)+1) ≤ (k:ℝ)^(α/2) := by
  have hT : Tendsto (fun k : ℕ ↦ 3*(k:ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ) < 3)).mpr tendsto_natCast_atTop_atTop
  have h := ((isLittleO_log_rpow_atTop (r := α/2) (by positivity)).comp_tendsto hT).bound
    (show 0 < 1/(3*B) by positivity)
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with k hk hk₁
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk₁
  have h₀ : (0:ℝ) ≤ k := zero_le_one.trans hK
  have hLog : 0 ≤ log (3*(k:ℝ)) := log_nonneg (by linarith only [hK])
  have hNonneg : 0 ≤ (3*(k:ℝ))^(α/2) := rpow_nonneg (by positivity) _
  simp only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg hLog,abs_of_nonneg hNonneg] at hk
  have hExp : (3:ℝ)^(α/2) ≤ 3 := rpow_le_self_of_one_le (by norm_num) (by linarith)
  have h₁ : B*log (3*(k:ℝ)) ≤ (3*(k:ℝ))^(α/2)/3 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 3)).mpr
    have hh := (le_div_iff₀ (show 0 < 3*B by positivity)).mp
      (by simpa only [one_div,mul_comm,div_eq_mul_inv,one_mul] using hk :
        log (3*(k:ℝ)) ≤ (3*(k:ℝ))^(α/2)/(3*B))
    linarith only [hh]
  calc
    _ ≤ B*log (3*(k:ℝ)) := mul_le_mul_of_nonneg_left
      (log_le_log (by positivity) (by linarith only [hK])) hB.le
    _ ≤ (3*(k:ℝ))^(α/2)/3 := h₁
    _ ≤ _ := by
      rw [mul_rpow (by norm_num : (0:ℝ) ≤ 3) h₀]
      exact (div_le_iff₀ (by norm_num)).mpr
        (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hExp (rpow_nonneg h₀ _))

/-- Corrected DOV Proposition 6.7 for the parabolic Airy bridge graph.
The time interval starts at `a` and has `ℓ` slabs of width `T`. The rank
indices are zero-based. The constants depend only on the rank-window
exponent `α`. -/
theorem airyBridge_corrected_proposition_6_7 {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
      ∀ {k n ℓ : ℕ}, n+1 = 2*k → ∀ (γ : ℝ), 0 < γ → γ ≤ 2 →
      ∀ (a : ℝ) (T : ℝ≥0) (r : Fin ℓ) (i : Fin (n+1)),
        ∀ (m : ℝ), 0 < m → m ≤ (k:ℝ)^(α/2) → ∀ (_hi : ⌊(k:ℝ)^α⌋₊ ≤ i.val),
          let δ := (k:ℝ)^(-(1/3:ℝ)-γ/4)
          let j : Fin (n+1) := ⟨i.val-⌊(k:ℝ)^α⌋₊,lt_of_le_of_lt (Nat.sub_le ..) i.isLt⟩
          parabolicAiryRankedPathLaw.real
            {f | m*(1+(k:ℝ)^(α-3*γ/4)) <
              (airyBridgeActiveRankCount δ (airyBridgeAiryExterior n ℓ a T f).1 r j i:ℝ)} ≤
            c*exp (-d*m) := by
  obtain ⟨B,c,C,D,hB,hc,hC,hD,hLocal⟩ := exists_airyBridgeActiveRankTail_localized
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_log_mesh_le hα hα₁ hB)
  let d := min c (1/128)
  have hd : 0 < d := lt_min hc (by norm_num)
  let J := 72*D
  let M := max 32 (256*J)
  let b₀ := max M ((N:ℝ)^(α/2))
  let c₀ := max (4*C+2) (exp (d*b₀))
  have hc₀ : 0 < c₀ := (exp_pos _).trans_le (le_max_right _ _)
  refine ⟨c₀,d,hc₀,hd,?_⟩
  intro k n ℓ hn γ _hγ _hγ₁ a T r i m hm hmK hi δ j
  let x : ℝ := k
  let q := x^(α-3*γ/4)
  let w := x^α
  let A := 3*w
  let K := 3*x
  let p := ⌊m*(1+q)/16⌋₊
  let S := {f : ℕ → C(ℝ,ℝ) | m*(1+q) <
    (airyBridgeActiveRankCount δ (airyBridgeAiryExterior n ℓ a T f).1 r j i:ℝ)}
  change parabolicAiryRankedPathLaw.real S ≤ c₀*exp (-d*m)
  have hk : 1 ≤ k := by omega
  have hx₁ : 1 ≤ x := by change (1:ℝ) ≤ (k:ℝ); exact_mod_cast hk
  have hx := zero_lt_one.trans_le hx₁
  have hw : 1 ≤ w := one_le_rpow hx₁ hα.le
  have hq := rpow_nonneg hx.le (α-3*γ/4)
  have hSmall (h : m ≤ b₀) : parabolicAiryRankedPathLaw.real S ≤ c₀*exp (-d*m) := by
    refine measureReal_le_one.trans ?_
    rw [show -d*m = -(d*m) by ring,exp_neg,← div_eq_mul_inv]
    apply (le_div_iff₀ (exp_pos _)).mpr
    rw [one_mul]
    exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hd.le)).trans (le_max_right _ _)
  by_cases hkN : N ≤ k
  · by_cases hmM : M ≤ m
    · have hm₁ : 32 ≤ m := (le_max_left _ _).trans hmM
      have hm₂ : 256*J ≤ m := (le_max_right _ _).trans hmM
      have hA : 1 ≤ A := by dsimp [A]; linarith only [hw]
      have hAK : A ≤ K := mul_le_mul_of_nonneg_left (rpow_le_self_of_one_le hx₁ hα₁) (by norm_num)
      have hK : ((n+1:ℕ):ℝ) ≤ 2*K := by
        rw [hn,Nat.cast_mul,Nat.cast_ofNat]
        dsimp [K]
        linarith only [hx₁]
      have hW : (i.val:ℝ)-(j.val:ℝ)+2 ≤ A := by
        have he : j.val+⌊w⌋₊ = i.val := Nat.sub_add_cancel hi
        have h₀ : (j.val:ℝ)+(⌊w⌋₊:ℝ) = (i.val:ℝ) := by exact_mod_cast he
        have h₁ := Nat.floor_le (zero_le_one.trans hw)
        dsimp [A]
        linarith only [h₀,h₁,hw]
      have hAroot : x^(α/2) ≤ sqrt A := by
        have he : sqrt w = x^(α/2) := by
          unfold w
          rw [sqrt_eq_rpow,← rpow_mul hx.le]
          congr 1
          ring
        rw [← he]
        apply sqrt_le_sqrt
        dsimp [A]
        linarith only [hw]
      have hLog : B*log ((n:ℝ)+2) ≤ sqrt A := by
        have hn' : (n:ℝ)+1 = 2*x := by dsimp [x]; exact_mod_cast hn
        rw [show (n:ℝ)+2 = 2*x+1 by linarith only [hn']]
        exact (hN k hkN).trans hAroot
      have hδ : 0 < δ := rpow_pos_of_pos hx _
      have hp : ((8*p:ℕ):ℝ) ≤ m*(1+q) := by
        have hpFloor := Nat.floor_le (show 0 ≤ m*(1+q)/16 by positivity)
        dsimp [p]
        push_cast
        linarith only [hpFloor,mul_nonneg hm.le (show 0 ≤ 1+q by positivity)]
      have hL := hLocal r j i a T A K δ (2*δ) (m*(1+q)) p (Nat.sub_le ..)
        hA hAK hK hW hLog hδ.le (by linarith only [hδ]) hp
      have hBase : D*A*K*(2*δ)^3 = J*q := by
        have h₀ : δ^3 = x^(-1-3*γ/4) := by
          change (x^(-(1/3:ℝ)-γ/4))^3 = _
          rw [← rpow_mul_natCast hx.le]
          congr 1
          push_cast
          ring
        rw [mul_pow,h₀]
        calc
          _ = J*(x^α*x*x^(-1-3*γ/4)) := by dsimp [A,K,w,J]; ring
          _ = J*(x^α*x^(1:ℝ)*x^(-1-3*γ/4)) := by rw [rpow_one]
          _ = _ := by
            rw [← rpow_add hx,← rpow_add hx]
            congr 2
            ring
      rw [hBase] at hL
      have hPair := closePair_factorial_tail (D := J) (q := q) (m := m) (by unfold J; positivity) hq hm₁ hm₂
      have hRate₀ : exp (-c*sqrt A) ≤ exp (-d*m) := by
        apply exp_le_exp.mpr
        have hM := hmK.trans hAroot
        nlinarith only [mul_le_mul (min_le_left c (1/128)) hM hm.le hc.le]
      have hRate₁ : exp (-m/128) ≤ exp (-d*m) := by
        apply exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonneg_right (min_le_right c (1/128)) hm.le]
      refine hL.trans ((add_le_add (mul_le_mul_of_nonneg_left hRate₀ (by positivity))
        (mul_le_mul_of_nonneg_left (hPair.trans hRate₁) (by norm_num))).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_nonneg _)
    · exact hSmall ((le_of_not_ge hmM).trans (le_max_left _ _))
  · have hKN : (k:ℝ) ≤ (N:ℝ) := by exact_mod_cast (le_of_not_ge hkN)
    exact hSmall (hmK.trans ((rpow_le_rpow hx.le hKN (by positivity)).trans (le_max_right _ _)))

end HalfSpaceKPZ.Polymer
