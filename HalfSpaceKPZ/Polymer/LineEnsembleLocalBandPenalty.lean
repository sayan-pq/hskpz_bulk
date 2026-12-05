module

public import HalfSpaceKPZ.Polymer.LineEnsembleRankTilt

/-! # A penalty localized in both rank and time detects a late crossing -/

noncomputable section
public section

open MeasureTheory Set

namespace HalfSpaceKPZ.Polymer

/-- A unit-slope time ramp that is constant outside `[a,b]`. -/
@[expose] def lineEnsembleWindowRamp (a b : ℝ) : C(ℝ,ℝ) :=
  ⟨fun t ↦ min (max (t-a) 0) (b-a),by fun_prop⟩

theorem monotone_lineEnsembleWindowRamp (a b : ℝ) : Monotone (lineEnsembleWindowRamp a b) :=
  fun _ _ h ↦ min_le_min (max_le_max (sub_le_sub_right h _) le_rfl) le_rfl

theorem lineEnsembleWindowRamp_sub_le (a b : ℝ) {s t : ℝ} (hst : s ≤ t) :
    lineEnsembleWindowRamp a b t-lineEnsembleWindowRamp a b s ≤ t-s := by
  let d := t-s
  have hd : 0 ≤ d := sub_nonneg.mpr hst
  have h₁ : max (t-a) 0 ≤ max (s-a) 0+d := by
    apply max_le
    · linarith only [le_max_left (s-a) (0:ℝ)]
    · exact add_nonneg (le_max_right _ _) hd
  have h₂ : min (max (t-a) 0) (b-a) ≤ min (max (s-a) 0+d) (b-a+d) :=
    min_le_min h₁ (le_add_of_nonneg_right hd)
  rw [min_add_add_right] at h₂
  exact sub_le_iff_le_add'.mpr h₂

/-- Subtract a time ramp only on the selected closed rank band. -/
@[expose] def lineEnsembleLocalBandPenalty (f : ℕ → C(ℝ,ℝ)) (lo hi : ℕ) (a b θ : ℝ) :
    ℕ → C(ℝ,ℝ) :=
  fun i ↦ if lo ≤ i ∧ i ≤ hi then f i - θ • lineEnsembleWindowRamp a b else f i

/-- Telescoping over chronological path clocks. -/
private theorem sum_succ_sub_castSucc_real {n : ℕ} (u : Fin (n+1) → ℝ) :
    (∑ i : Fin n, (u i.succ-u i.castSucc)) = u (Fin.last n)-u 0 := by
  induction n with
  | zero => simp [Fin.last_zero]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    change u 1-u 0+(∑ i : Fin n, (u i.succ.succ-u i.castSucc.succ)) = _
    have ht := ih (u ∘ Fin.succ)
    simp only [Function.comp_def,Fin.succ_last,Fin.succ_zero_eq_one] at ht
    rw [ht]
    ring

/-- The local penalty costs at most the time-window ramp increment,
independently of how many active ranks cross the band. -/
theorem lineEnsemblePathWeight_localBandPenalty_bounds
    (f : ℕ → C(ℝ,ℝ)) (base n lo hi : ℕ) (a b : ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    {s t : ℝ} {p : Fin (n+2) → ℝ} (hp : p ∈ lineEnsembleJumpTimes n s t) :
    lineEnsemblePathWeight f base n p-
        θ*(lineEnsembleWindowRamp a b t-lineEnsembleWindowRamp a b s) ≤
      lineEnsemblePathWeight (lineEnsembleLocalBandPenalty f lo hi a b θ) base n p ∧
    lineEnsemblePathWeight (lineEnsembleLocalBandPenalty f lo hi a b θ) base n p ≤
      lineEnsemblePathWeight f base n p := by
  let g := lineEnsembleLocalBandPenalty f lo hi a b θ
  let R := lineEnsembleWindowRamp a b
  let W (j : Fin (n+1)) := f (base+(n-j.val)) (p j.succ)-f (base+(n-j.val)) (p j.castSucc)
  let V (j : Fin (n+1)) := g (base+(n-j.val)) (p j.succ)-g (base+(n-j.val)) (p j.castSucc)
  let D (j : Fin (n+1)) := R (p j.succ)-R (p j.castSucc)
  have hD (j : Fin (n+1)) : 0 ≤ D j :=
    sub_nonneg.mpr (monotone_lineEnsembleWindowRamp a b (hp.1 j.castSucc_lt_succ.le))
  have hV (j : Fin (n+1)) : W j-θ*D j ≤ V j ∧ V j ≤ W j := by
    by_cases h : lo ≤ base+(n-j.val) ∧ base+(n-j.val) ≤ hi
    · have e : V j = W j-θ*D j := by
        simp only [V,W,D,g,lineEnsembleLocalBandPenalty,ite_eq_left h,sub_apply,smul_apply,smul_eq_mul,R]
        ring
      rw [e]
      exact ⟨le_rfl,sub_le_self _ (mul_nonneg hθ (hD j))⟩
    · have e : V j = W j := by simp [V,W,g,lineEnsembleLocalBandPenalty,h]
      rw [e]
      exact ⟨sub_le_self _ (mul_nonneg hθ (hD j)),le_rfl⟩
  have hTel : ∑ j, D j = R t-R s := by
    change ∑ j : Fin (n+1), ((R ∘ p) j.succ-(R ∘ p) j.castSucc) = _
    rw [sum_succ_sub_castSucc_real]
    simp only [Function.comp_apply,hp.2.1,hp.2.2]
  change (∑ j, W j)-θ*(R t-R s) ≤ ∑ j, V j ∧ (∑ j, V j) ≤ ∑ j, W j
  rw [← hTel,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact ⟨Finset.sum_le_sum (fun j _ ↦ (hV j).1),Finset.sum_le_sum (fun j _ ↦ (hV j).2)⟩

/-- The same uniform time-local error bound for optimized last passage. -/
theorem lineEnsembleLastPassage_localBandPenalty_bounds
    (f : ℕ → C(ℝ,ℝ)) (base n lo hi : ℕ) (a b : ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    {s t : ℝ} (hst : s ≤ t) :
    lineEnsembleLastPassage f base n s t-
        θ*(lineEnsembleWindowRamp a b t-lineEnsembleWindowRamp a b s) ≤
      lineEnsembleLastPassage (lineEnsembleLocalBandPenalty f lo hi a b θ) base n s t ∧
    lineEnsembleLastPassage (lineEnsembleLocalBandPenalty f lo hi a b θ) base n s t ≤
      lineEnsembleLastPassage f base n s t := by
  let g := lineEnsembleLocalBandPenalty f lo hi a b θ
  obtain ⟨p,hp,hpF,_⟩ := exists_lineEnsembleLastPassage_maximizer f base n hst
  obtain ⟨q,hq,hqG,_⟩ := exists_lineEnsembleLastPassage_maximizer g base n hst
  refine ⟨?_,?_⟩
  · rw [hpF]
    exact (lineEnsemblePathWeight_localBandPenalty_bounds f base n lo hi a b hθ hp).1.trans
      (lineEnsemblePathWeight_le_lastPassage g base n hp)
  · rw [hqG]
    exact (lineEnsemblePathWeight_localBandPenalty_bounds f base n lo hi a b hθ hq).2.trans
      (lineEnsemblePathWeight_le_lastPassage f base n hq)

/-- A rank band below the top boundary with a clipped time penalty always
decreases the maximum by less than the unrestricted top-rank slope does. -/
theorem lineEnsembleLastPassage_upperRankTilt_le_localBandPenalty
    (f : ℕ → C(ℝ,ℝ)) (base n lo hi : ℕ) (a b : ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    {s t : ℝ} (hst : s ≤ t) :
    lineEnsembleLastPassage (lineEnsembleUpperRankTilt f hi (-θ)) base n s t ≤
      lineEnsembleLastPassage (lineEnsembleLocalBandPenalty f lo hi a b θ) base n s t := by
  let g := lineEnsembleUpperRankTilt f hi (-θ)
  let h := lineEnsembleLocalBandPenalty f lo hi a b θ
  obtain ⟨p,hp,hpG,_⟩ := exists_lineEnsembleLastPassage_maximizer g base n hst
  refine (le_of_eq hpG).trans (le_trans ?_ (lineEnsemblePathWeight_le_lastPassage h base n hp))
  unfold lineEnsemblePathWeight
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let i := base+(n-j.val)
  let u := p j.castSucc
  let v := p j.succ
  have hvu : u ≤ v := hp.1 j.castSucc_lt_succ.le
  change g i v-g i u ≤ h i v-h i u
  by_cases hi' : i ≤ hi
  · have eG : g i v-g i u = f i v-f i u-θ*(v-u) := by
      simp only [g,lineEnsembleUpperRankTilt,ite_eq_left hi',lineEnsembleAffineRescale,
        ContinuousMap.coe_mk,zero_add,one_mul,add_zero]
      ring
    rw [eG]
    by_cases hlo : lo ≤ i
    · have hBand : lo ≤ i ∧ i ≤ hi := ⟨hlo,hi'⟩
      have eH : h i v-h i u =
          f i v-f i u-θ*(lineEnsembleWindowRamp a b v-lineEnsembleWindowRamp a b u) := by
        simp only [h,lineEnsembleLocalBandPenalty,ite_eq_left hBand,sub_apply,smul_apply,smul_eq_mul]
        ring
      rw [eH]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left (lineEnsembleWindowRamp_sub_le a b hvu) hθ) _
    · have eH : h i v-h i u = f i v-f i u := by simp [h,lineEnsembleLocalBandPenalty,hlo]
      rw [eH]
      exact sub_le_self _ (mul_nonneg hθ (sub_nonneg.mpr hvu))
  · have eG : g i v-g i u = f i v-f i u := by simp [g,lineEnsembleUpperRankTilt,hi']
    have eH : h i v-h i u = f i v-f i u := by simp [h,lineEnsembleLocalBandPenalty,hi']
    rw [eG,eH]

/-- A late crossing can be detected by the loss under an arbitrary time-local
penalty on a rank band contained in the ranks below the crossing boundary. -/
theorem measure_lateRankCrossing_le_localBandPenaltyDrop
    (μ : Measure (ℕ → C(ℝ,ℝ))) (base k l lo : ℕ) (a b : ℝ) {s t d θ : ℝ}
    (hst : s ≤ t) (hθ : 0 < θ) :
    μ {f | d < lineEnsembleReverseJumpTimes (k+1+l)
        (rightmostLineEnsembleGeodesic f base (k+1+l) hst) (k+1)} ≤
      μ {f | lineEnsembleLastPassage f base (k+1+l) s t -
          lineEnsembleLastPassage (lineEnsembleLocalBandPenalty f lo (base+k) a b θ) base (k+1+l) s t <
        θ*(t-d)} := by
  refine (measure_lateRankCrossing_le_penaltyDrop μ base k l hst hθ).trans (measure_mono ?_)
  intro f hf
  exact (sub_le_sub_left (lineEnsembleLastPassage_upperRankTilt_le_localBandPenalty f base (k+1+l) lo (base+k)
    a b hθ.le hst) _).trans_lt hf

/-- Penalizing a clipped observation window throughout the upper ranks
charges exactly the portion of the window after the crossing. -/
theorem lineEnsemblePathWeight_localUpperPenalty_eq
    (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ) (a b θ : ℝ)
    {s t : ℝ} {p : Fin (k+1+l+2) → ℝ} (hp : p ∈ lineEnsembleJumpTimes (k+1+l) s t) :
    let u := lineEnsembleReverseJumpTimes (k+1+l) p (k+1)
    lineEnsemblePathWeight (lineEnsembleLocalBandPenalty f base (base+k) a b θ) base (k+1+l) p =
      lineEnsemblePathWeight f base (k+1+l) p -
        θ*(lineEnsembleWindowRamp a b t-lineEnsembleWindowRamp a b u) := by
  intro u
  let R := lineEnsembleWindowRamp a b
  let g := lineEnsembleLocalBandPenalty f base (base+k) a b θ
  let e : Fin (l+1) ⊕ Fin (k+1) ≃ Fin (k+1+l+1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let w (j : Fin (k+2)) := R (p ⟨l+1+j.val,by omega⟩)
  let Δ (j : Fin (k+1+l+1)) :=
    R (p j.succ)-R (p j.castSucc)
  have eLo (j : Fin (l+1)) :
      g (base+(k+1+l-(e (.inl j)).val)) = f (base+(k+1+l-(e (.inl j)).val)) := by
    have hj : (e (.inl j)).val = j.val := rfl
    have hb : ¬ (base ≤ base+(k+1+l-(e (.inl j)).val) ∧ base+(k+1+l-(e (.inl j)).val) ≤ base+k) := by
      rw [hj]
      have := j.isLt
      omega
    simp only [g,lineEnsembleLocalBandPenalty,ite_eq_right hb]
  have eHi (j : Fin (k+1)) :
      g (base+(k+1+l-(e (.inr j)).val)) =
        f (base+(k+1+l-(e (.inr j)).val))-θ • R := by
    have hj : (e (.inr j)).val = l+1+j.val := rfl
    have hb : base ≤ base+(k+1+l-(e (.inr j)).val) ∧ base+(k+1+l-(e (.inr j)).val) ≤ base+k := by
      rw [hj]
      have := j.isLt
      omega
    simp only [g,R,lineEnsembleLocalBandPenalty,ite_eq_left hb]
  have hΔ (j : Fin (k+1)) : Δ (e (.inr j)) = w j.succ - w j.castSucc := by
    have hj : (e (.inr j)).val = l+1+j.val := rfl
    have e₁ : (e (.inr j)).succ = ⟨l+1+j.succ.val,by have := j.isLt; simp; omega⟩ :=
      Fin.ext (by simp only [Fin.val_succ,hj]; omega)
    have e₂ : (e (.inr j)).castSucc = ⟨l+1+j.castSucc.val,by omega⟩ :=
      Fin.ext (by simp only [Fin.val_castSucc,hj])
    simp only [Δ,w,e₁,e₂]
  have e₀ : w 0 = R u := by
    unfold w u lineEnsembleReverseJumpTimes
    congr 2
    apply Fin.ext
    simp
    omega
  have eLast : w (Fin.last (k+1)) = R t := by
    have e' : (⟨l+1+(Fin.last (k+1)).val,by simp; omega⟩ : Fin (k+1+l+2)) =
        Fin.last (k+1+l+1) := Fin.ext (by simp; omega)
    unfold w
    rw [e',hp.2.2]
  let V (j : Fin (k+1+l+1)) :=
    g (base+(k+1+l-j.val)) (p j.succ)-g (base+(k+1+l-j.val)) (p j.castSucc)
  let W (j : Fin (k+1+l+1)) :=
    f (base+(k+1+l-j.val)) (p j.succ)-f (base+(k+1+l-j.val)) (p j.castSucc)
  change (∑ j, V j) = (∑ j, W j) - θ*(R t-R u)
  rw [← Equiv.sum_comp e,Fintype.sum_sum_type,← Equiv.sum_comp e,Fintype.sum_sum_type]
  have hL : (∑ j : Fin (l+1), V (e (.inl j))) = ∑ j : Fin (l+1), W (e (.inl j)) :=
    Finset.sum_congr rfl (fun j _ ↦ by simp only [V,W,eLo])
  rw [hL]
  have hR : (∑ j : Fin (k+1), V (e (.inr j))) =
      (∑ j : Fin (k+1), W (e (.inr j))) - θ*(R t-R u) := by
    have hSum : (∑ j : Fin (k+1), Δ (e (.inr j))) = R t-R u := by
      simp_rw [hΔ]
      rw [sum_succ_sub_castSucc_real,e₀,eLast]
    rw [← hSum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [V,W,eHi,sub_apply,smul_apply,smul_eq_mul,Δ]
    ring
  rw [hR]
  ring

/-- A strictly positive loss under a localized upper-rank penalty is
equivalent to a strictly early rightmost crossing of that rank. -/
theorem lineEnsembleLastPassage_localUpperPenalty_loss_pos_iff
    (f : ℕ → C(ℝ,ℝ)) (base k l : ℕ) {a b θ s t : ℝ}
    (hab : a < b) (hbt : b ≤ t) (hθ : 0 < θ) (hst : s ≤ t) :
    0 < lineEnsembleLastPassage f base (k+1+l) s t -
        lineEnsembleLastPassage (lineEnsembleLocalBandPenalty f base (base+k) a b θ) base (k+1+l) s t ↔
      lineEnsembleReverseJumpTimes (k+1+l) (rightmostLineEnsembleGeodesic f base (k+1+l) hst) (k+1) < b := by
  let g := lineEnsembleLocalBandPenalty f base (base+k) a b θ
  let R := lineEnsembleWindowRamp a b
  let u (p : Fin (k+1+l+2) → ℝ) := lineEnsembleReverseJumpTimes (k+1+l) p (k+1)
  let p := rightmostLineEnsembleGeodesic f base (k+1+l) hst
  have hp := (isGreatest_rightmostLineEnsembleGeodesic f base (k+1+l) hst)
  have hR (x : ℝ) (hx : b ≤ x) : R x = b-a := by
    change min (max (x-a) 0) (b-a) = b-a
    exact min_eq_right ((sub_le_sub_right hx _).trans (le_max_left _ _))
  have ht := hR t hbt
  change 0 < lineEnsembleLastPassage f base (k+1+l) s t-lineEnsembleLastPassage g base (k+1+l) s t ↔ u p < b
  constructor
  · intro h
    by_contra! hn
    have hW := lineEnsemblePathWeight_localUpperPenalty_eq f base k l a b θ hp.1.1
    dsimp only at hW
    change lineEnsemblePathWeight g base (k+1+l) p =
      lineEnsemblePathWeight f base (k+1+l) p - θ*(R t-R (u p)) at hW
    rw [ht,hR (u p) hn,sub_self,mul_zero,sub_zero,← hp.1.2] at hW
    exact h.not_ge (sub_nonpos.mpr (hW ▸ lineEnsemblePathWeight_le_lastPassage g base (k+1+l) hp.1.1))
  · intro h
    by_contra! hn
    have hLe := (lineEnsembleLastPassage_localBandPenalty_bounds f base (k+1+l) base (base+k)
      a b hθ.le hst).2
    have hEq : lineEnsembleLastPassage f base (k+1+l) s t = lineEnsembleLastPassage g base (k+1+l) s t :=
      le_antisymm (sub_nonpos.mp hn) hLe
    obtain ⟨q,hq,hqG,_⟩ := exists_lineEnsembleLastPassage_maximizer g base (k+1+l) hst
    have hW := lineEnsemblePathWeight_localUpperPenalty_eq f base k l a b θ hq
    dsimp only at hW
    change lineEnsemblePathWeight g base (k+1+l) q =
      lineEnsemblePathWeight f base (k+1+l) q - θ*(R t-R (u q)) at hW
    have hF := (lineEnsemblePathWeight_localBandPenalty_bounds f base (k+1+l) base (base+k) a b hθ.le hq).2
    have hqF : lineEnsembleLastPassage f base (k+1+l) s t = lineEnsemblePathWeight f base (k+1+l) q :=
      le_antisymm (hEq.trans_le (hqG.trans_le hF)) (lineEnsemblePathWeight_le_lastPassage f _ _ hq)
    have hqP : q ≤ p := hp.2 ⟨hq,hqF⟩
    have huq : u q < b := lt_of_le_of_lt (hqP _) h
    have hRlt : R (u q) < b-a := by
      change min (max (u q-a) 0) (b-a) < b-a
      exact (min_le_left _ _).trans_lt (max_lt (sub_lt_sub_right huq _) (sub_pos.mpr hab))
    rw [← hqG,← hqF,hEq,ht] at hW
    have hPos := mul_pos hθ (sub_pos.mpr hRlt)
    linarith only [hW,hPos]

end HalfSpaceKPZ.Polymer
