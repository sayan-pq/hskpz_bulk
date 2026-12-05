module

public import HalfSpaceKPZ.Polymer.LineEnsembleLastPassageOrder
public import HalfSpaceKPZ.Polymer.LineEnsembleLastPassageLineCut
import Mathlib.Topology.Order.OrderClosed

/-! # Comparison by the optimizing exit of a tilted boundary profile -/

noncomputable section
public section

open Filter Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Starting along a tilted boundary and then crossing the finite block.
The tilt is measured relative to the terminal time. -/
@[expose] def lineEnsembleBoundaryReward (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    (B : C(ℝ,ℝ)) (θ t s : ℝ) : ℝ :=
  B s+θ*(s-t)+lineEnsembleLastPassage f base k s t

theorem continuous_lineEnsembleBoundaryReward (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    (B : C(ℝ,ℝ)) (θ t : ℝ) : Continuous (lineEnsembleBoundaryReward f base k B θ t) :=
  (B.continuous.add ((continuous_id.sub continuous_const).const_mul θ)).add
    ((continuous_lineEnsembleLastPassage base k).comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)))

/-- Sublinear past bounds on the boundary and all active drivers make
the tilted reward tend to minus infinity as its exit moves to the past. -/
theorem tendsto_lineEnsembleBoundaryReward_atBot_of_past_envelope
    (f : ℕ → C(ℝ,ℝ)) (base k : ℕ) (B : C(ℝ,ℝ)) (θ t C η : ℝ)
    (hη : 0 ≤ η) (hθ : (2*((k:ℝ)+1)+1)*η < θ)
    (hB : ∀ x ≤ t, B x ≤ C+η*|x|)
    (hf : ∀ i ≤ k, ∀ x ≤ t, |f (base+i) x| ≤ C+η*|x|) :
    Tendsto (lineEnsembleBoundaryReward f base k B θ t) atBot atBot := by
  let w : ℝ := 2*((k:ℝ)+1)+1
  have hSlope : 0 < θ-w*η := sub_pos.mpr hθ
  have hLimit : Tendsto (fun s : ℝ ↦ (θ-w*η)*s+(w*C-θ*t)) atBot atBot := by
    apply tendsto_atBot.mpr
    intro z
    filter_upwards [eventually_le_atBot ((z-(w*C-θ*t))/(θ-w*η))] with s hs
    have h := (le_div_iff₀ hSlope).mp hs
    linarith only [h,mul_comm s (θ-w*η)]
  apply tendsto_atBot_mono' atBot _ hLimit
  filter_upwards [eventually_le_atBot (min t (-|t|))] with s hs
  have hst : s ≤ t := hs.trans (min_le_left _ _)
  have hs₀ : s ≤ 0 := (hs.trans (min_le_right _ _)).trans (neg_nonpos.mpr (abs_nonneg t))
  have hTime (x : ℝ) (hx : x ∈ Icc s t) : |x| ≤ -s := by
    have ht : |t| ≤ -s := by simpa only [neg_neg] using neg_le_neg (hs.trans (min_le_right _ _))
    apply abs_le.mpr
    exact ⟨by simpa only [neg_neg] using hx.1,hx.2.trans ((le_abs_self t).trans ht)⟩
  obtain ⟨u,hu,hU,_⟩ := exists_lineEnsembleLastPassage_maximizer f base k hst
  have hClock (j : Fin (k+2)) : u j ∈ Icc s t :=
    ⟨hu.2.1 ▸ hu.1 (Fin.zero_le j),hu.2.2 ▸ hu.1 (Fin.le_last j)⟩
  have hCost (j : Fin (k+1)) :
      f (base+(k-j.val)) (u j.succ)-f (base+(k-j.val)) (u j.castSucc) ≤ 2*(C+η*(-s)) := by
    have hA := (hf (k-j.val) (Nat.sub_le _ _) _ (hClock j.succ).2).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (hTime _ (hClock j.succ)) hη) C)
    have hD := (hf (k-j.val) (Nat.sub_le _ _) _ (hClock j.castSucc).2).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (hTime _ (hClock j.castSucc)) hη) C)
    linarith only [(abs_le.mp hA).2,(abs_le.mp hD).1]
  have hLP : lineEnsembleLastPassage f base k s t ≤ 2*((k:ℝ)+1)*(C+η*(-s)) := by
    rw [hU,lineEnsemblePathWeight]
    calc
      _ ≤ ∑ _ : Fin (k+1), 2*(C+η*(-s)) := Finset.sum_le_sum fun j _ ↦ hCost j
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_add,Nat.cast_one]; ring
  have hb := hB s hst
  rw [abs_of_nonpos hs₀] at hb
  unfold lineEnsembleBoundaryReward
  dsimp only [w]
  linarith only [hLP,hb,mul_sub θ s t,
    show (θ-(2*((k:ℝ)+1)+1)*η)*s+((2*((k:ℝ)+1)+1)*C-θ*t) =
      C+η*(-s)+θ*s-θ*t+2*((k:ℝ)+1)*(C+η*(-s)) by ring]

/-- The optimized boundary reward over every possible past exit. -/
@[expose] def lineEnsembleBoundaryValue (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    (B : C(ℝ,ℝ)) (θ t : ℝ) : ℝ :=
  sSup (lineEnsembleBoundaryReward f base k B θ t '' Iic t)

theorem exists_lineEnsembleBoundaryValue_exit (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    (B : C(ℝ,ℝ)) (θ t : ℝ) (hPast : Tendsto (lineEnsembleBoundaryReward f base k B θ t) atBot atBot) :
    ∃ s ≤ t, lineEnsembleBoundaryReward f base k B θ t s = lineEnsembleBoundaryValue f base k B θ t ∧
      IsMaxOn (lineEnsembleBoundaryReward f base k B θ t) (Iic t) s := by
  let g := lineEnsembleBoundaryReward f base k B θ t
  obtain ⟨a,ha⟩ := eventually_atBot.mp (hPast.eventually_le_atBot (g t))
  let b := min a t
  have hb : b ≤ t := min_le_right _ _
  obtain ⟨s,hs,hMax⟩ := isCompact_Icc.exists_isMaxOn ⟨t,hb,le_rfl⟩
    (continuous_lineEnsembleBoundaryReward f base k B θ t).continuousOn
  have hAll : IsMaxOn g (Iic t) s := by
    intro u hu
    by_cases hbu : b ≤ u
    · exact hMax ⟨hbu,hu⟩
    · exact (ha u ((le_of_not_ge hbu).trans (min_le_left _ _))).trans (hMax ⟨hb,le_rfl⟩)
  have hGreat : IsGreatest (g '' Iic t) (g s) :=
    ⟨mem_image_of_mem _ hs.2,by rintro _ ⟨u,hu,rfl⟩; exact hAll hu⟩
  exact ⟨s,hs.2,hGreat.csSup_eq.symm,hAll⟩

/-- The optimizer's elapsed time is bracketed by the two adjacent
secant slopes of the optimized tilted boundary values. -/
theorem lineEnsembleBoundaryExit_age_bounds (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    (B : C(ℝ,ℝ)) {θ δ t s : ℝ} (hδ : 0 < δ) (hs : s ≤ t)
    (hOpt : lineEnsembleBoundaryReward f base k B θ t s = lineEnsembleBoundaryValue f base k B θ t)
    (hLo : BddAbove (lineEnsembleBoundaryReward f base k B (θ-δ) t '' Iic t))
    (hHi : BddAbove (lineEnsembleBoundaryReward f base k B (θ+δ) t '' Iic t)) :
    (lineEnsembleBoundaryValue f base k B θ t-lineEnsembleBoundaryValue f base k B (θ+δ) t)/δ ≤ t-s ∧
      t-s ≤ (lineEnsembleBoundaryValue f base k B (θ-δ) t-lineEnsembleBoundaryValue f base k B θ t)/δ := by
  have hlo := le_csSup hLo (mem_image_of_mem _ (mem_Iic.mpr hs))
  have hhi := le_csSup hHi (mem_image_of_mem _ (mem_Iic.mpr hs))
  change lineEnsembleBoundaryReward f base k B (θ-δ) t s ≤ lineEnsembleBoundaryValue f base k B (θ-δ) t at hlo
  change lineEnsembleBoundaryReward f base k B (θ+δ) t s ≤ lineEnsembleBoundaryValue f base k B (θ+δ) t at hhi
  rw [← hOpt]
  unfold lineEnsembleBoundaryReward at hlo hhi ⊢
  exact ⟨(div_le_iff₀ hδ).mpr (by linarith only [hhi,mul_add θ δ (s-t),mul_sub δ t s]),
    (le_div_iff₀ hδ).mpr (by linarith only [hlo,sub_mul θ δ (s-t),mul_sub δ t s,mul_comm δ (t-s)])⟩

/-- A reciprocal shape estimate at three adjacent positive tilts gives
an explicit characteristic exit age on the same common environment. -/
theorem lineEnsembleBoundaryExit_age_scaled_bounds (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    (B : C(ℝ,ℝ)) {θ δ t s N ε : ℝ} (hδ : 0 < δ) (hθ : δ < θ) (hN : 0 < N) (hs : s ≤ t)
    (hOpt : lineEnsembleBoundaryReward f base k B θ t s = lineEnsembleBoundaryValue f base k B θ t)
    (hLo : BddAbove (lineEnsembleBoundaryReward f base k B (θ-δ) t '' Iic t))
    (hHi : BddAbove (lineEnsembleBoundaryReward f base k B (θ+δ) t '' Iic t))
    (hShape : ∀ q ∈ ({θ-δ,θ,θ+δ} : Set ℝ),
      |(lineEnsembleBoundaryValue f base k B q t-B t)/N-1/q| ≤ ε) :
    1/(θ*(θ+δ))-2*ε/δ ≤ (t-s)/N ∧ (t-s)/N ≤ 1/(θ*(θ-δ))+2*ε/δ := by
  let V (q : ℝ) := (lineEnsembleBoundaryValue f base k B q t-B t)/N
  have hθ₀ : 0 < θ := hδ.trans hθ
  have hθLo : 0 < θ-δ := sub_pos.mpr hθ
  have hθHi : 0 < θ+δ := add_pos hθ₀ hδ
  have hA := abs_le.mp (show |V (θ-δ)-1/(θ-δ)| ≤ ε from hShape _ (by simp))
  have hB := abs_le.mp (show |V θ-1/θ| ≤ ε from hShape _ (by simp))
  have hC := abs_le.mp (show |V (θ+δ)-1/(θ+δ)| ≤ ε from hShape _ (by simp))
  obtain ⟨hl,hr⟩ := lineEnsembleBoundaryExit_age_bounds f base k B hδ hs hOpt hLo hHi
  have hL : (V θ-V (θ+δ))/δ ≤ (t-s)/N := by
    convert div_le_div_of_nonneg_right hl hN.le using 1
    dsimp only [V]
    field_simp [hδ.ne',hN.ne']
    ring
  have hR : (t-s)/N ≤ (V (θ-δ)-V θ)/δ := by
    convert div_le_div_of_nonneg_right hr hN.le using 1
    dsimp only [V]
    field_simp [hδ.ne',hN.ne']
    ring
  have hID₁ : 1/(θ*(θ+δ))-2*ε/δ = (1/θ-1/(θ+δ)-2*ε)/δ := by
    field_simp [hδ.ne',hθ₀.ne',hθHi.ne']
    ring
  have hID₂ : 1/(θ*(θ-δ))+2*ε/δ = (1/(θ-δ)-1/θ+2*ε)/δ := by
    field_simp [hδ.ne',hθ₀.ne',hθLo.ne']
    ring
  exact ⟨hID₁.trans_le ((div_le_div_of_nonneg_right (by linarith only [hB.1,hC.2]) hδ.le).trans hL),
    hR.trans ((div_le_div_of_nonneg_right (by linarith only [hA.2,hB.1]) hδ.le).trans_eq hID₂.symm)⟩

/-- Cutting the boundary-optimized path at its jump into the top line
yields the tandem reflected-supremum recursion, with an attained cut. -/
theorem lineEnsembleBoundaryValue_succ (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    (B : C(ℝ,ℝ)) (θ t : ℝ)
    (hPast : Tendsto (lineEnsembleBoundaryReward f base (k+1) B θ t) atBot atBot)
    (hTail : ∀ u ≤ t, Tendsto (lineEnsembleBoundaryReward f (base+1) k B θ u) atBot atBot) :
    let Q (u : ℝ) := lineEnsembleBoundaryValue f (base+1) k B θ u+θ*(u-t)+f base t-f base u
    IsGreatest (Q '' Iic t) (lineEnsembleBoundaryValue f base (k+1) B θ t) := by
  intro Q
  let M := lineEnsembleBoundaryValue f base (k+1) B θ t
  obtain ⟨s,hs,hS,hMax⟩ := exists_lineEnsembleBoundaryValue_exit f base (k+1) B θ t hPast
  have hUpper (u : ℝ) (hu : u ≤ t) : Q u ≤ M := by
    obtain ⟨v,hv,hV,_⟩ := exists_lineEnsembleBoundaryValue_exit f (base+1) k B θ u (hTail u hu)
    have hC := (lineEnsembleLastPassage_lineCut f base 0 k (hv.trans hu)).2 u ⟨hv,hu⟩
    rw [zero_add,lineEnsembleLastPassage_zero f base hu,Nat.add_comm 1 k] at hC
    have hM := hMax (show v ∈ Iic t from hv.trans hu)
    change lineEnsembleBoundaryReward f base (k+1) B θ t v ≤ _ at hM
    rw [hS] at hM
    dsimp only [Q,M]
    rw [← hV]
    unfold lineEnsembleBoundaryReward at hM ⊢
    linarith only [hC,hM,mul_sub θ v u,mul_sub θ u t,mul_sub θ v t]
  obtain ⟨u,hu,hU⟩ := (lineEnsembleLastPassage_lineCut f base 0 k hs).1
  rw [zero_add,lineEnsembleLastPassage_zero f base hu.2,Nat.add_comm 1 k] at hU
  obtain ⟨v,_,hV,hVM⟩ := exists_lineEnsembleBoundaryValue_exit f (base+1) k B θ u (hTail u hu.2)
  have hVBound := hVM (show s ∈ Iic u from hu.1)
  change lineEnsembleBoundaryReward f (base+1) k B θ u s ≤ _ at hVBound
  rw [hV] at hVBound
  refine ⟨⟨u,hu.2,le_antisymm (hUpper u hu.2) ?_⟩,?_⟩
  · dsimp only [Q,M]
    rw [← hS]
    unfold lineEnsembleBoundaryReward at hVBound ⊢
    linarith only [hU,hVBound,mul_sub θ s u,mul_sub θ u t,mul_sub θ s t]
  · rintro _ ⟨w,hw,rfl⟩
    exact hUpper w hw

/-- A boundary optimizer to the right of the fixed source at the first
target bounds that source's terminal increment from above. An optimizer
to its left at the second target gives the reverse bound. -/
theorem lineEnsembleBoundaryValue_increment_compare (f : ℕ → C(ℝ,ℝ)) (base k : ℕ)
    (B : C(ℝ,ℝ)) (θ : ℝ) {s y z : ℝ} (hsy : s ≤ y) (hyz : y ≤ z)
    (hY : BddAbove (lineEnsembleBoundaryReward f base k B θ y '' Iic y))
    (hZ : BddAbove (lineEnsembleBoundaryReward f base k B θ z '' Iic z)) :
    let D := lineEnsembleLastPassage f base k s z-lineEnsembleLastPassage f base k s y
    let V := lineEnsembleBoundaryValue f base k B θ z-lineEnsembleBoundaryValue f base k B θ y+θ*(z-y)
    (∀ u ∈ Icc s y, lineEnsembleBoundaryReward f base k B θ y u = lineEnsembleBoundaryValue f base k B θ y →
      D ≤ V) ∧
    (∀ u ≤ s, lineEnsembleBoundaryReward f base k B θ z u = lineEnsembleBoundaryValue f base k B θ z →
      V ≤ D) := by
  intro D V
  constructor
  · intro u hu hOpt
    have hBound : lineEnsembleBoundaryReward f base k B θ z u ≤ lineEnsembleBoundaryValue f base k B θ z :=
      le_csSup hZ (mem_image_of_mem _ (mem_Iic.mpr (hu.2.trans hyz)))
    have hOrder := lineEnsembleLastPassage_add_le_ordered f base k hu.1 hu.2 hyz
    dsimp only [D,V]
    rw [← hOpt]
    unfold lineEnsembleBoundaryReward at hBound ⊢
    linarith only [hOrder,hBound,mul_sub θ u y,mul_sub θ u z,mul_sub θ z y]
  · intro u hu hOpt
    have hBound : lineEnsembleBoundaryReward f base k B θ y u ≤ lineEnsembleBoundaryValue f base k B θ y :=
      le_csSup hY (mem_image_of_mem _ (mem_Iic.mpr (hu.trans hsy)))
    have hOrder := lineEnsembleLastPassage_add_le_ordered f base k hu hsy hyz
    dsimp only [D,V]
    rw [← hOpt]
    unfold lineEnsembleBoundaryReward at hBound ⊢
    linarith only [hOrder,hBound,mul_sub θ u y,mul_sub θ u z,mul_sub θ z y]

end HalfSpaceKPZ.Polymer
