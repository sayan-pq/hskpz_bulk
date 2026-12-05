module

public import HalfSpaceKPZ.Polymer.WalkPrefixIncrementMoment
import HalfSpaceKPZ.Polymer.BoundaryRenewalBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Terminal spatial modulus of the bulk-driven walk prefix -/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem sum_sq_terminalSpatialCoefficients_bound (A : ℝ) {τ T : ℝ}
    (hτ : 0 < τ) (hT : 0 < T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ), 0 < N → 2* |A| ≤ sqrt N →
      ∀ (kind : WalkKind) (p q q' : Site), time p ≤ time q → time q = time q' →
      τ*N ≤ (stepCount p q:ℝ) → (stepCount p q:ℝ) ≤ T*N →
      (kind = .full ∨ 0 ≤ position q) → ∀ u : ℕ, position q' = position q+2*(u:ℤ) →
      ∀ (k r : ℕ), 0 < r → ∀ (D a : ℝ), 0 ≤ D → 0 < a →
      let m := sqrt (N:ℝ)/(sqrt N+A)
      let b := D*(bulkWalkNoiseCoefficient N)^2
      let B := b*(1+C*(1+sqrt (π/a)))
      let E := C*(b*(1+2*C*sqrt r))+(u:ℝ)/sqrt r*B
      let L := 1+τ⁻¹
      D^k * (∑ v ∈ walkKernelTuples kind p q k,
          ((noiseCellCoefficient N)^k * (walkTupleKernel N kind m p q' v-walkTupleKernel N kind m p q v))^2) ≤
      exp (a*(stepCount p q)) * (C*L^2*(k+1)^3/4) *
        ((u:ℝ)/sqrt N*B^k+E*B^(k-1)) := by
  obtain ⟨C₀,hC₀,hOrig⟩ := walkModelTransition_sq_bounds A hT
  obtain ⟨C₁,hC₁,hDiff⟩ := walkEndpointTransition_terminal_spatial_square_bounds A hT
  let C := max C₀ C₁
  have hC : 1 ≤ C := hC₀.trans (le_max_left ..)
  have hC' : 0 ≤ C := zero_le_one.trans hC
  refine ⟨C,hC,?_⟩
  classical
  intro N hN hlarge kind p q q' hpq htime hlow hhigh hpos u hshift k r hr D a hD ha m b B E L
  let ell := stepCount p q
  let S := (robinDepartureUniverse p q).image position
  let G := robinFixedLengthGaps k ell
  let K := walkEndpointTransition kind m
  let P := walkModelTransition kind m
  let Δ (d : ℕ) (x : ℤ) := K d x (position q')-K d x (position q)
  let R (e : Fin (k+1)) (d : Fin (ell+1)) (x y : ℤ) :=
    if e = Fin.last k then (Δ d x)^2 else (P d x y)^2
  let W (_ : Fin k) (_ : ℤ) := b
  let η := (u:ℝ)/sqrt N
  let ε := (u:ℝ)/sqrt r
  let Q := C*(L*(k+1))^2/(N:ℝ)
  let cap (e : Fin (k+1)) := Q*(if e = Fin.last k then η else 1)
  let f (d : Fin (ell+1)) := robinOverlapGapMass C b 0 false d
  let f' (d : Fin (ell+1)) := if (d:ℕ) ≤ r then C*f d else ε*f d
  let w (e : Fin (k+1)) (i : Fin k) (d : Fin (ell+1)) :=
    exp (-(a*(d:ℕ)))*(if e.succAbove i = Fin.last k then f' d else f d)
  have hN₀ : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hsn := sqrt_pos.mpr hN₀
  have hL : 1 ≤ L := le_add_of_nonneg_right (inv_nonneg.mpr hτ.le)
  have hb : 0 ≤ b := by unfold b; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hη : 0 ≤ η := by unfold η; positivity
  have hdt (d : Fin (ell+1)) : ((d:ℕ):ℝ) ≤ T*N :=
    (by exact_mod_cast Nat.le_of_lt_succ d.isLt : ((d:ℕ):ℝ) ≤ ell).trans hhigh
  have hfixed (d : Fin (k+1) → Fin (ell+1)) (hd : d ∈ G) : ∑ e, (d e:ℕ) = ell :=
    (Finset.mem_filter.mp hd).2
  have hf (d) : 0 ≤ f d := robinOverlapGapMass_nonneg hC' hb le_rfl false d
  have hf' (d) : 0 ≤ f' d := by unfold f'; split <;> positivity [hf d]
  have hw₀ (e i d) : 0 ≤ w e i d :=
    mul_nonneg (exp_nonneg _) (by split <;> first | exact hf' d | exact hf d)
  have hRow (d : Fin (ell+1)) (x : ℤ) :
      (∑ y : ↥S, (P d x y.val)^2 * b) ≤ f d ∧
      (∑ y : ↥S, (P d y.val x)^2 * b) ≤ f d := by
    have h := (hOrig N d hN hlarge (hdt d) kind).2 S x
    have help : (if (d:ℕ) = 0 then 1 else C₀/sqrt (d:ℕ))*b ≤ f d := by
      unfold f
      rw [robinOverlapGapMass]
      split
      · simp
      · simp only [Bool.false_eq_true,ite_false]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_max_left ..) (sqrt_nonneg _)) hb
    rw [Finset.sum_coe_sort S (fun y ↦ (P d x y)^2*b),
      Finset.sum_coe_sort S (fun y ↦ (P d y x)^2*b),← Finset.sum_mul,← Finset.sum_mul]
    exact ⟨(mul_le_mul_of_nonneg_right h.1 hb).trans help,(mul_le_mul_of_nonneg_right h.2 hb).trans help⟩
  have hDiff' (d : Fin (ell+1)) := hDiff N d u hN (hdt d) hlarge kind (position q) hpos
  have hCol (d : Fin (ell+1)) : (∑ x : ↥S, (Δ d x.val)^2*b) ≤ f' d := by
    rw [Finset.sum_coe_sort S (fun x ↦ (Δ d x)^2*b),← Finset.sum_mul]
    have hd' := (hDiff' d).2 S
    simp only [← hshift] at hd'
    unfold f'
    split_ifs with hd
    · refine (mul_le_mul_of_nonneg_right hd'.1 hb).trans ?_
      unfold f
      simp only [robinOverlapGapMass,Bool.false_eq_true,ite_false]
      split
      · exact mul_le_mul_of_nonneg_right (le_max_right ..) hb
      · have hc₁ : C₁ ≤ C*C := (le_max_right ..).trans (le_mul_of_one_le_right hC' hC)
        have h := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc₁ (sqrt_nonneg (d:ℕ))) hb
        exact h.trans_eq (by ring)
    · have hd₀ : 0 < (d:ℕ) := by omega
      refine (mul_le_mul_of_nonneg_right (hd'.2 hd₀) hb).trans ?_
      unfold f
      simp only [robinOverlapGapMass,ite_eq_right hd₀.ne',Bool.false_eq_true,ite_false]
      have hdR : (0:ℝ) < (d:ℕ) := Nat.cast_pos.mpr hd₀
      have hsd := sqrt_pos.mpr hdR
      have hsr := sqrt_pos.mpr (Nat.cast_pos.mpr hr : (0:ℝ) < r)
      calc
        _ = C₁*u/(sqrt (d:ℕ))^2*b := by rw [sq_sqrt hdR.le]
        _ = ((u:ℝ)/sqrt (d:ℕ))*(b*(C₁/sqrt (d:ℕ))) := by field_simp [hsd.ne']
        _ ≤ _ := by
          apply mul_le_mul
          · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hsr
              (sqrt_le_sqrt (by exact_mod_cast (le_of_lt (lt_of_not_ge hd))))
          · exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (le_max_right ..) hsd.le) hb
          · positivity
          · exact hε
  have hGap (d : Fin (k+1) → Fin (ell+1)) (hd : d ∈ G) (e : Fin (k+1)) (he : ∀ j, d j ≤ d e) :
      0 < (d e:ℕ) ∧ (N:ℝ)/(d e:ℕ) ≤ L*(k+1) ∧ sqrt N/sqrt (d e:ℕ) ≤ L*(k+1) := by
    have hl : 0 < (ell:ℝ) := (mul_pos hτ hN₀).trans_le hlow
    have hlen : ell ≤ (k+1)*(d e:ℕ) := (hfixed d hd).symm.le.trans
      ((Finset.sum_le_sum fun j _ ↦ show (d j:ℕ) ≤ (d e:ℕ) from he j).trans_eq (by simp))
    have hd₀ : 0 < (d e:ℕ) := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hlen
      have : 0 < ell := by exact_mod_cast hl
      omega
    have hdR : (0:ℝ) < (d e:ℕ) := Nat.cast_pos.mpr hd₀
    have hcast : (ell:ℝ) ≤ (k+1)*(d e:ℕ) := by exact_mod_cast hlen
    have hMain : (N:ℝ)/(d e:ℕ) ≤ (k+1)/τ := by
      apply (div_le_div_iff₀ hdR hτ).mpr
      simpa only [mul_comm (N:ℝ) τ] using hlow.trans hcast
    have hW : 1+(k+1:ℝ)/τ ≤ L*(k+1) := by
      unfold L
      rw [add_mul,one_mul,div_eq_mul_inv,mul_comm τ⁻¹]
      linarith [show 0 ≤ (k:ℝ) by positivity]
    have hRat : sqrt N/sqrt (d e:ℕ) ≤ 1+(N:ℝ)/(d e:ℕ) := by
      rw [← sqrt_div hN₀.le]
      apply (sqrt_le_left (by positivity)).mpr
      nlinarith only [sq_nonneg ((N:ℝ)/(d e:ℕ)),show 0 ≤ (N:ℝ)/(d e:ℕ) by positivity]
    exact ⟨hd₀,hMain.trans ((le_add_of_nonneg_left zero_le_one).trans hW),
      hRat.trans ((add_le_add_right hMain 1).trans hW)⟩
  have hLong (d : Fin (k+1) → Fin (ell+1)) (hd : d ∈ G) (e : Fin (k+1))
      (he : ∀ j, d j ≤ d e) (x y : ℤ) : R e (d e) x y ≤ cap e := by
    obtain ⟨hd₀,hrat,hsrat⟩ := hGap d hd e he
    have hdR : (0:ℝ) < (d e:ℕ) := Nat.cast_pos.mpr hd₀
    have hsd := sqrt_pos.mpr hdR
    have hCommon : 1 ≤ L*(k+1:ℝ) := one_le_mul_of_one_le_of_one_le hL
      (le_add_of_nonneg_left (Nat.cast_nonneg _))
    unfold R cap
    split_ifs with he₀
    · have h := ((hDiff' (d e)).1 x hd₀).2
      simp only [← hshift] at h
      calc
        _ ≤ C₁*u/((d e:ℕ)*sqrt (d e:ℕ)) := h
        _ = (C₁/N)*((N:ℝ)/(d e:ℕ))*(sqrt N/sqrt (d e:ℕ))*η := by
          unfold η
          field_simp [hN₀.ne',hsn.ne',hdR.ne',hsd.ne']
        _ ≤ (C/N)*(L*(k+1))*(L*(k+1))*η := by
          gcongr
          exact le_max_right ..
        _ = _ := by unfold Q; ring
    · have h := (hOrig N (d e) hN hlarge (hdt (d e)) kind).1 x y hd₀
      rw [mul_one]
      calc
        _ ≤ C₀/(d e:ℕ) := h
        _ = (C₀/N)*((N:ℝ)/(d e:ℕ)) := by field_simp [hN₀.ne',hdR.ne']
        _ ≤ (C/(N:ℝ))*(L*(k+1)) := by gcongr; exact le_max_left ..
        _ ≤ _ := by
          unfold Q
          exact (le_mul_of_one_le_right (show 0 ≤ (C/(N:ℝ))*(L*(k+1)) by positivity) hCommon).trans_eq (by ring)
  have hmass0 : (∑ d : Fin (ell+1), exp (-(a*(d:ℕ)))*f d) ≤ B := by
    simpa only [f,B,Bool.false_eq_true,ite_false] using sum_discounted_robinOverlapGapMass_le ell hC' ha hb le_rfl false
  have hmass1 : (∑ d : Fin (ell+1), exp (-(a*(d:ℕ)))*f' d) ≤ E :=
    sum_discounted_modified_bulkGapMass_le ell r hC' ha hb hε hC' f'
      (fun d hd ↦ by simp [f',hd,f]) (fun d hd ↦ by simp [f',(not_le.mpr hd),f])
  have hCaps :=
    sum_markedKernelChains_fixedLength_le_of_legwise_caps S G R W w cap a
      (fun e ↦ mul_nonneg (by unfold Q; positivity) (by split <;> positivity))
      hfixed (fun e v x y ↦ by unfold R; split <;> positivity)
      (fun _ _ ↦ hb) hw₀
      (by
        intro d _ e _ i hi x
        have hn : e.succAbove i ≠ Fin.last k := ne_of_lt (hi.trans_le (Fin.le_last _))
        simp only [R,W,w,ite_eq_right hn,mul_assoc,← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hRow _ x).1 (exp_nonneg _))
      (by
        intro d _ e _ i _ y
        by_cases hn : e.succAbove i = Fin.last k
        · simp only [R,W,w,ite_eq_left hn,mul_assoc,← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hCol _) (exp_nonneg _)
        · simp only [R,W,w,ite_eq_right hn,mul_assoc,← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hRow _ y).2 (exp_nonneg _))
      (fun d hd e he x y ↦ (mul_le_of_le_one_left
        (by unfold R; split <;> positivity)
        (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le (Nat.cast_nonneg _))))).trans (hLong d hd e he x y))
      (position p) (position q)
  have hCapsSum : (∑ e : Fin (k+1), cap e * ∏ i : Fin k, ∑ d, w e i d) ≤
      (k+1)*Q*(η*B^k+E*B^(k-1)) := by
    have hEach (e : Fin (k+1)) :
        cap e * (∏ i : Fin k, ∑ d, w e i d) ≤ Q*(η*B^k+E*B^(k-1)) := by
      by_cases he : e = Fin.last k
      · have hw' (i : Fin k) : ∑ d, w e i d ≤ B := by
          simpa only [w,ite_eq_right ((Fin.succAbove_ne e i).trans_eq he)] using hmass0
        have hprod := Finset.prod_le_prod₀ (s := Finset.univ)
          (fun i _ ↦ Finset.sum_nonneg (fun d _ ↦ hw₀ e i d))
          (fun i _ ↦ hw' i)
        rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hprod
        unfold cap
        rw [ite_eq_left he,mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hprod hη).trans (le_add_of_nonneg_right (by positivity))) (by unfold Q; positivity)
      · obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (Ne.symm he)
        have hw' (i : Fin k) (hi : i ≠ j) : ∑ d, w e i d ≤ B := by
          have hn : e.succAbove i ≠ Fin.last k := fun hh ↦ hi (Fin.succAbove_right_injective (hh.trans hj.symm))
          simpa only [w,ite_eq_right hn] using hmass0
        have hs' : (∑ d, w e j d) ≤ E := by simpa only [w,ite_eq_left hj] using hmass1
        have hp' : (∏ i ∈ (Finset.univ : Finset (Fin k)).erase j, ∑ d, w e i d) ≤ B^(k-1) := by
          have ht := Finset.prod_le_prod₀ (s := Finset.univ.erase j)
            (fun i _ ↦ Finset.sum_nonneg (fun d _ ↦ hw₀ e i d))
            (fun i hi ↦ hw' i (Finset.mem_erase.mp hi).1)
          simpa only [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,
            Fintype.card_fin] using ht
        unfold cap
        rw [ite_eq_right he,mul_one,← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        refine mul_le_mul_of_nonneg_left ((mul_le_mul hs' hp' ?_ hE).trans
          (le_add_of_nonneg_left (by positivity))) (by unfold Q; positivity)
        exact Finset.prod_nonneg fun i _ ↦ Finset.sum_nonneg fun d _ ↦ hw₀ e i d
    exact (Finset.sum_le_sum fun e _ ↦ hEach e).trans_eq (by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
      ring)
  have hChain := sum_scaled_walkTupleKernel_sub_end_time_eq_le_chain (k := k) hN kind m hpq htime hD
  refine hChain.trans ((mul_le_mul_of_nonneg_left (hCaps.trans
    (mul_le_mul_of_nonneg_left hCapsSum (exp_nonneg _))) (by positivity)).trans_eq ?_)
  unfold Q η
  field_simp [hN₀.ne']
  ring

/-- On compact positive duration windows, the bulk-driven prefix has a
uniform higher-moment modulus in its terminal spatial coordinate. -/
theorem walkModelPrefix_terminal_spatial_lpNorm_sq_le (A : ℝ) {τ T : ℝ}
    (hτ : 0 < τ) (hT : 0 < T) (pwr : ℕ) (hpwr : 2 ≤ pwr) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ N : ℕ in atTop, 2* |A| ≤ sqrt N →
      ∀ (kind : WalkKind) (p q q' : Site), time p ≤ time q → time q = time q' →
        τ*N ≤ (stepCount p q:ℝ) → (stepCount p q:ℝ) ≤ T*N →
        (kind = .full ∨ 0 ≤ position q) → ∀ u : ℕ, (u:ℝ) ≤ sqrt N →
        position q' = position q+2*(u:ℤ) →
      let m := sqrt (N:ℝ)/(sqrt N+A)
      lpNorm (fun ω ↦ (walkModelPrefix N kind m p q' ω-walkModelPrefix N kind m p q ω)^2)
        (pwr:ℝ≥0∞) (environmentLaw (latticeTheta N)) ≤ H*sqrt ((u:ℝ)/sqrt N) := by
  obtain ⟨C,hC,hCoeff⟩ := sum_sq_terminalSpatialCoefficients_bound A hτ hT
  obtain ⟨D,hD,hPrefix⟩ := walkModelPrefix_sub_end_time_eq_lpNorm_sq_uniform pwr hpwr
  obtain ⟨rate,hrate,hDiscount⟩ := exists_diffusive_renewal_discount hC (L := D/2) (by positivity) hT
  let E₀ := C*(D/2)*(1+2*C*sqrt 2)+1/2
  have hE₀ : 0 ≤ E₀ := by unfold E₀; positivity
  let g (k : ℕ) := (k+1:ℝ)^3*(1/2:ℝ)^k
  have hg : Summable g := by
    have h := ((summable_pow_mul_geometric_of_norm_lt_one 3
      (show ‖(1/2:ℝ)‖ < 1 by norm_num)).comp_injective Nat.succ_injective).mul_left 2
    convert h using 1
    funext k
    simp only [g,Function.comp_apply,Nat.cast_succ,pow_succ (1/2:ℝ) k]
    ring
  let H := exp (rate*T)*(C*(1+τ⁻¹)^2/4)*(1+2*E₀)*∑' k, g k
  have hgs : 0 ≤ ∑' k, g k := tsum_nonneg fun _ ↦ by unfold g; positivity
  refine ⟨H,by unfold H; positivity,?_⟩
  filter_upwards [hDiscount,hPrefix] with N hDisc hPrefix
  obtain ⟨hN,hDisc⟩ := hDisc
  intro hlarge kind p q q' hpq htime hlow hhigh hpos u hu hshift m
  by_cases hu₀ : u = 0
  · have hEq : position q' = position q := by simpa [hu₀] using hshift
    have : q' = q := by rw [← time_position_coordinates q',← time_position_coordinates q,hEq,htime]
    simp [this,hu₀,show (fun _ : Environment ↦ (0:ℝ)) = 0 from rfl,lpNorm_zero]
  have hN₀ : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hu' : (0:ℝ) < u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu₀)
  have hu₁ : (1:ℝ) ≤ u := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hu₀)
  let s := sqrt (N:ℝ)
  have hs : 0 < s := sqrt_pos.mpr hN₀
  have hs₁ : 1 ≤ s := one_le_sqrt.mpr (Nat.one_le_cast.mpr hN)
  let r := u*⌈s⌉₊
  have hceil : s ≤ (⌈s⌉₊:ℝ) := Nat.le_ceil _
  have hceil' : (⌈s⌉₊:ℝ) ≤ 2*s := by linarith [Nat.ceil_lt_add_one hs.le]
  have hr₁ : (u:ℝ)*s ≤ r := by
    simpa only [r,Nat.cast_mul] using mul_le_mul_of_nonneg_left hceil hu'.le
  have hr₂ : (r:ℝ) ≤ 2*((u:ℝ)*s) := by
    rw [show 2*((u:ℝ)*s) = (u:ℝ)*(2*s) by ring]
    simpa only [r,Nat.cast_mul] using mul_le_mul_of_nonneg_left hceil' hu'.le
  have hr₀ : 0 < r := Nat.cast_pos.mp ((mul_pos hu' hs).trans_le hr₁)
  let η := (u:ℝ)/s
  have hη : 0 ≤ η := by unfold η; positivity
  have hη₁ : η ≤ 1 := (div_le_one hs).mpr hu
  have hηroot : η ≤ sqrt η := (le_sqrt hη hη).mpr
    (by nlinarith only [mul_nonneg hη (sub_nonneg.mpr hη₁)])
  have hInv : 1/s ≤ sqrt η := by
    refine (div_le_div_of_nonneg_right hu₁ hs.le).trans hηroot
  have hSqrt : sqrt r/s ≤ sqrt 2*sqrt η := by
    rw [← sqrt_div (Nat.cast_nonneg r),← sqrt_mul (by norm_num : 0 ≤ (2:ℝ))]
    apply sqrt_le_sqrt
    refine (div_le_div_of_nonneg_right hr₂ hN₀.le).trans_eq ?_
    rw [show (N:ℝ) = s^2 from (sq_sqrt hN₀.le).symm]
    unfold η
    field_simp [hs.ne']
  have hRatio : (u:ℝ)/sqrt r ≤ sqrt η := by
    calc
      _ ≤ (u:ℝ)/sqrt ((u:ℝ)*s) :=
        div_le_div_of_nonneg_left hu'.le (sqrt_pos.mpr (mul_pos hu' hs)) (sqrt_le_sqrt hr₁)
      _ = _ := by
        rw [sqrt_mul hu'.le,sqrt_div hu'.le]
        field_simp [(sqrt_pos.mpr hu').ne',(sqrt_pos.mpr hs).ne']
        exact (sq_sqrt hu'.le).symm
  let b := D*(bulkWalkNoiseCoefficient N)^2
  let a := rate/(N:ℝ)
  let B := b*(1+C*(1+sqrt (π/a)))
  let E := C*(b*(1+2*C*sqrt r))+(u:ℝ)/sqrt r*B
  let L := 1+τ⁻¹
  have hb : 0 ≤ b := by unfold b; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have ha : 0 < a := by unfold a; positivity
  have hbEq : b = (D/2)/s := by
    unfold b bulkWalkNoiseCoefficient
    rw [inv_pow,sq_sqrt (by positivity)]
    change D*(2*s)⁻¹ = _
    ring
  have hLen : 0 < stepCount p q := Nat.cast_pos.mp ((mul_pos hτ hN₀).trans_le hlow)
  have hBsmall : B ≤ 1/2 := by
    have h := (hDisc (stepCount p q) hLen hhigh b 0 (by rw [hbEq]) (by positivity)).1
    simpa only [B,a,zero_mul,add_zero] using h
  have hE' : E ≤ E₀*sqrt η := by
    unfold E E₀
    have hNear : b*(1+2*C*sqrt r) ≤ (D/2)*(1+2*C*sqrt 2)*sqrt η := by
      rw [hbEq,show ∀ d c x y : ℝ, d/y*(1+2*c*x) = d*(1/y+2*c*(x/y)) by intros; ring]
      calc
        _ ≤ (D/2)*(sqrt η+2*C*(sqrt 2*sqrt η)) := by gcongr
        _ = _ := by ring
    have hFar := mul_le_mul hRatio hBsmall hB (sqrt_nonneg η)
    exact (add_le_add (mul_le_mul_of_nonneg_left hNear (zero_le_one.trans hC)) hFar).trans_eq (by ring)
  have hExp : exp (a*stepCount p q) ≤ exp (rate*T) := by
    apply exp_le_exp.mpr
    refine (mul_le_mul_of_nonneg_left hhigh ha.le).trans_eq ?_
    unfold a
    field_simp [hN₀.ne']
  have hDecay (k : ℕ) : B^(k-1) ≤ 2*(1/2:ℝ)^k := by
    refine (pow_le_pow_left₀ hB hBsmall _).trans ?_
    cases k with
    | zero => norm_num
    | succ k => rw [Nat.succ_sub_one,pow_succ]; ring_nf; exact le_rfl
  refine (hPrefix kind m p q q' hpq htime).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range ((robinDepartureUniverse p q).card+1),
        (exp (rate*T)*(C*L^2/4)*(1+2*E₀)*sqrt η)*g k := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      refine (hCoeff N hN hlarge kind p q q' hpq htime hlow hhigh hpos u hshift k r hr₀ D a hD ha).trans ?_
      change exp (a*stepCount p q)*(C*L^2*(k+1)^3/4)*(η*B^k+E*B^(k-1)) ≤ _
      have hAll : η*B^k+E*B^(k-1) ≤ (1+2*E₀)*sqrt η*(1/2:ℝ)^k := by
        calc
          _ ≤ sqrt η*(1/2:ℝ)^k+(E₀*sqrt η)*(2*(1/2:ℝ)^k) :=
            add_le_add (mul_le_mul hηroot (pow_le_pow_left₀ hB hBsmall _) (pow_nonneg hB _) (sqrt_nonneg _))
              (mul_le_mul hE' (hDecay k) (pow_nonneg hB _) (by positivity))
          _ = _ := by ring
      refine (mul_le_mul (mul_le_mul_of_nonneg_right hExp (by positivity)) hAll
        (by positivity) (by positivity)).trans_eq ?_
      unfold g
      ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (hg.sum_le_tsum _ (fun _ _ ↦ by unfold g; positivity))
        (by positivity)).trans_eq ?_
      unfold H L
      ring

end HalfSpaceKPZ.Polymer
