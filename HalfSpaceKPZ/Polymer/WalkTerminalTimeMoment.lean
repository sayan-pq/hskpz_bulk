module

public import HalfSpaceKPZ.Polymer.WalkTemporalIncrementMoment
public import HalfSpaceKPZ.Polymer.WalkTerminalTimeKernel
public import HalfSpaceKPZ.Polymer.TerminalChainCaps
import HalfSpaceKPZ.Polymer.BoundaryRenewalBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Terminal temporal modulus of the bulk-driven walk prefix -/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem sum_sq_terminalTimeCoefficients_bound (A : ℝ) {τ T : ℝ}
    (hτ : 0 < τ) (hT : 0 < T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ), 0 < N → 2* |A| ≤ sqrt N →
      ∀ (kind : WalkKind) (p q q' : Site), time p ≤ time q →
      τ*N ≤ (stepCount p q:ℝ) → (stepCount p q':ℝ) ≤ T*N →
      (kind = .full ∨ 0 ≤ position q) → position q' = position q →
      ∀ u : ℕ, time q' = time q+2*(u:ℤ) →
      ∀ (k r : ℕ), 0 < r → ∀ (D a : ℝ), 0 ≤ D → 0 < a →
      let m := sqrt (N:ℝ)/(sqrt N+A)
      let b := D*(bulkWalkNoiseCoefficient N)^2
      let B := b*(1+C*(1+sqrt (π/a)))
      let E := C*(b*(1+2*C*sqrt r))+(u:ℝ)/r*B
      let L := 1+τ⁻¹
      D^k * (∑ v ∈ walkKernelTuples kind p q' k,
        ((noiseCellCoefficient N)^k * (walkTupleKernel N kind m p q' v-
          if v ∈ walkKernelTuples kind p q k then walkTupleKernel N kind m p q v else 0))^2) ≤
      2*exp (a*(stepCount p q'))*(C*L^2*(k+1)^3/4)*((u:ℝ)/N*B^k+E*B^(k-1)) := by
  obtain ⟨C₀,hC₀,hOrig⟩ := walkModelTransition_sq_bounds A hT
  obtain ⟨C₁,hC₁,hDiff⟩ := walkEndpointTransition_terminal_time_square_bounds A hT
  let C := max (8*C₀) C₁
  have hC : 1 ≤ C := hC₁.trans (le_max_right ..)
  have hC₀' : 0 < C₀ := zero_lt_one.trans_le hC₀
  have h4 : 4*C₀ ≤ C := (show 4*C₀ ≤ 8*C₀ by linarith only [hC₀]).trans (le_max_left ..)
  have hOrd : C₀ ≤ C := (show C₀ ≤ 8*C₀ by linarith only [hC₀]).trans (le_max_left ..)
  refine ⟨C,hC,?_⟩
  classical
  intro N hN hlarge kind p q q' hpq hlow hhigh hpos hx u ht k r hr D a hD ha m b B E L
  let V := walkKernelTuples kind p q k
  let V' := walkKernelTuples kind p q' k
  let K := walkEndpointTransition kind m
  let P := walkModelTransition kind m
  let J (d : ℕ) (x : ℤ) := K (d+2*u) x (position q)-K d x (position q)
  let F (d : ℕ) (x : ℤ) := if d ≤ 2*u then K d x (position q') else 0
  let η := (u:ℝ)/N
  let Q := C*L^2*(k+1)^3/4
  have hN₀ : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hb : 0 ≤ b := by unfold b; positivity
  have hTail : time q ≤ time q' := by omega
  have hpq' := hpq.trans hTail
  have hStep : stepCount p q' = stepCount p q+2*u := by unfold stepCount; omega
  have hStepR : (stepCount p q:ℝ) ≤ stepCount p q' := by exact_mod_cast (by omega : stepCount p q ≤ stepCount p q')
  have hlow' := hlow.trans hStepR
  have hV : V ⊆ V' := walkKernelTuples_mono_of_end_time_le kind hTail k
  have hAux (d : ℕ) (hd : (d:ℝ) ≤ T*N) :
      (∀ i j, 0 < d → (P d i j)^2 ≤ C/d) ∧
      ∀ (S : Finset ℤ) (i : ℤ),
        (∑ j ∈ S, (P d i j)^2) ≤ (if d = 0 then 1 else C/sqrt d) ∧
        (∑ j ∈ S, (P d j i)^2) ≤ (if d = 0 then 1 else C/sqrt d) := by
    obtain ⟨h₁,h₂⟩ := hOrig N d hN hlarge hd kind
    refine ⟨fun i j hd ↦ (h₁ i j hd).trans (div_le_div_of_nonneg_right hOrd (Nat.cast_nonneg _)),?_⟩
    intro S i
    have h := h₂ S i
    have hC' : (if d = 0 then 1 else C₀/sqrt d) ≤ (if d = 0 then 1 else C/sqrt d) := by
      split_ifs
      · exact le_rfl
      · exact div_le_div_of_nonneg_right hOrd (sqrt_nonneg _)
    exact ⟨h.1.trans hC',h.2.trans hC'⟩
  have hTimeCap (d : ℕ) (hd : ((d+2*u:ℕ):ℝ) ≤ T*N) :
      (∀ x, 0 < d → (J d x)^2 ≤ C*u/(d:ℝ)^2) ∧
      ∀ S : Finset ℤ,
        (∑ x ∈ S, (J d x)^2) ≤ (if d = 0 then C else C/sqrt d) ∧
        (0 < d → (∑ x ∈ S, (J d x)^2) ≤ C*u/((d:ℝ)*sqrt d)) := by
    obtain ⟨h₁,h₂⟩ := hDiff N d u hN hd hlarge kind (position q) hpos
    have hMul : C₁*u ≤ C*u := mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _)
    refine ⟨fun i hd ↦ ((h₁ i hd).2).trans (div_le_div_of_nonneg_right hMul (sq_nonneg _)),?_⟩
    intro S
    have h := h₂ S
    have hC' : (if d = 0 then C₁ else C₁/sqrt d) ≤ (if d = 0 then C else C/sqrt d) := by
      split_ifs
      · exact le_max_right ..
      · exact div_le_div_of_nonneg_right (le_max_right ..) (sqrt_nonneg _)
    exact ⟨h.1.trans hC',fun hd ↦ (h.2 hd).trans (div_le_div_of_nonneg_right hMul (by positivity))⟩
  have hEndpoint (d : ℕ) (i j : ℤ) : (K d i j)^2 ≤ 4*(P d i j)^2 := by
    change ((if forcedDeparture kind j then (2:ℝ) else 1)*P d i j)^2 ≤ _
    split
    · rw [mul_pow]
      norm_num
    · rw [one_mul]
      nlinarith only [sq_nonneg (P d i j)]
  have hLateCap (d : ℕ) (hd : (d:ℝ) ≤ T*N) :
      (∀ x, 0 < d → (F d x)^2 ≤ C*u/(d:ℝ)^2) ∧
      ∀ S : Finset ℤ,
        (∑ x ∈ S, (F d x)^2) ≤ (if d = 0 then C else C/sqrt d) ∧
        (0 < d → (∑ x ∈ S, (F d x)^2) ≤ C*u/((d:ℝ)*sqrt d)) := by
    have h₀ := hOrig N d hN hlarge hd kind
    have hL (hd₀ : d ≤ 2*u) : (4*C₀)*(d:ℝ) ≤ C*u := by
      have h := mul_le_mul_of_nonneg_left (show (d:ℝ) ≤ 2*(u:ℝ) by exact_mod_cast hd₀)
        (show 0 ≤ 4*C₀ by positivity)
      exact h.trans ((by ring : 4*C₀*(2*(u:ℝ)) = (8*C₀)*u).le.trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _)))
    refine ⟨?_,?_⟩
    · intro x hd₀
      have hdR : (0:ℝ) < d := Nat.cast_pos.mpr hd₀
      unfold F
      split_ifs with hh
      · calc
          _ ≤ 4*(P d x (position q'))^2 := hEndpoint d x _
          _ ≤ 4*(C₀/(d:ℝ)) := mul_le_mul_of_nonneg_left (h₀.1 x _ hd₀) (by norm_num)
          _ = (4*C₀)/(d:ℝ) := by ring
          _ ≤ _ := by
            rw [pow_two,← div_div]
            exact div_le_div_of_nonneg_right ((le_div_iff₀ hdR).mpr (hL hh)) hdR.le
      · rw [zero_pow (by decide : 2 ≠ 0)]
        positivity
    · intro S
      by_cases h : d ≤ 2*u
      · have hSum : (∑ x ∈ S, (F d x)^2) ≤ 4*(if d = 0 then 1 else C₀/sqrt d) := by
          refine (Finset.sum_le_sum (g := fun x ↦ 4*(P d x (position q'))^2) fun x _ ↦ ?_).trans ?_
          · simpa only [F,ite_eq_left h] using hEndpoint d x (position q')
          · rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (h₀.2 S (position q')).2 (by norm_num)
        refine ⟨hSum.trans ?_,fun hd₀ ↦ hSum.trans ?_⟩
        · split_ifs
          · linarith only [h4,hC₀]
          · rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right h4 (sqrt_nonneg _)
        · rw [ite_eq_right hd₀.ne',← mul_div_assoc,← div_div]
          have hdR : (0:ℝ) < d := Nat.cast_pos.mpr hd₀
          exact div_le_div_of_nonneg_right ((le_div_iff₀ hdR).mpr (hL h)) (sqrt_nonneg _)
      · simp only [F,ite_eq_right h,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero]
        exact ⟨by split <;> positivity,fun _ ↦ by positivity⟩
  have hChain (p₁ : Site) (h₁ : time p ≤ time p₁) (hlo : τ*N ≤ (stepCount p p₁:ℝ))
      (U : Finset (Fin k → Site)) (hU : U ⊆ walkKernelTuples kind p p₁ k)
      (G : (Fin k → Site) → ℝ) (J₁ : ℕ → ℤ → ℝ)
      (hG : ∀ v ∈ U,
        let d := markGap (time p) (time p₁) v
        let x : Fin (k+1) → ℤ := Fin.cons (position p) (fun e ↦ position (v e))
        (G v)^2 ≤ ((sqrt N/2)*(bulkWalkNoiseCoefficient N)^k *
          (∏ e : Fin k, P (d e.castSucc) (x e.castSucc) (x e.succ)) *
          J₁ (d (Fin.last k)) (x (Fin.last k)))^2)
      (hRange : (stepCount p p₁:ℝ) ≤ stepCount p q')
      (hJ₁ : ∀ d ≤ stepCount p p₁, (∀ x, 0 < d → (J₁ d x)^2 ≤ C*u/(d:ℝ)^2) ∧
        ∀ S : Finset ℤ, (∑ x ∈ S, (J₁ d x)^2) ≤ (if d = 0 then C else C/sqrt d) ∧
          (0 < d → (∑ x ∈ S, (J₁ d x)^2) ≤ C*u/((d:ℝ)*sqrt d))) :
      D^k * (∑ v ∈ U, (G v)^2) ≤ exp (a*(stepCount p q'))*Q*(η*B^k+E*B^(k-1)) := by
    let S := (robinDepartureUniverse p p₁).image position
    let ell := stepCount p p₁
    have hTime (d : Fin (ell+1)) : ((d:ℕ):ℝ) ≤ T*N :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ d.isLt)).trans (hRange.trans hhigh)
    have hP (d : Fin (ell+1)) := hAux d (hTime d)
    have hJ₁' (d : Fin (ell+1)) := hJ₁ d (Nat.le_of_lt_succ d.isLt)
    refine (sum_factoredWalkTerminalCoefficients_le kind m h₁ hD U hU G J₁ hG).trans ?_
    refine (sum_markedTerminalTimeChains_le (u := u) S hN hr hτ hC hb ha hlo
      (robinFixedLengthGaps k ell) (fun d x y ↦ (P d x y)^2) (fun d x ↦ (J₁ d x)^2)
      (fun d hd ↦ (Finset.mem_filter.mp hd).2) (fun _ _ _ ↦ sq_nonneg _) (fun _ _ ↦ sq_nonneg _)
      (fun d x ↦ by rw [Finset.sum_coe_sort S (fun y ↦ (P d x y)^2)]; exact ((hP d).2 S x).1)
      (fun d y ↦ by rw [Finset.sum_coe_sort S (fun x ↦ (P d x y)^2)]; exact ((hP d).2 S y).2)
      (fun d ↦ by rw [Finset.sum_coe_sort S (fun x ↦ (J₁ d x)^2)]; exact ((hJ₁' d).2 S).1)
      (fun d hd ↦ by rw [Finset.sum_coe_sort S (fun x ↦ (J₁ d x)^2)]; exact ((hJ₁' d).2 S).2 hd)
      (fun d hd x y ↦ (hP d).1 x y hd) (fun d hd x ↦ (hJ₁' d).1 x hd) (position p) (position p₁)).trans ?_
    change exp (a*ell)*Q*(η*B^k+E*B^(k-1)) ≤ _
    have hExp : exp (a*ell) ≤ exp (a*(stepCount p q')) := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hRange ha.le)
    gcongr
  let G₁ (v : Fin k → Site) := (noiseCellCoefficient N)^k *
    (walkTupleKernel N kind m p q' v-walkTupleKernel N kind m p q v)
  let G₂ (v : Fin k → Site) := (noiseCellCoefficient N)^k * walkTupleKernel N kind m p q' v
  have hCommon := hChain q hpq hlow V (fun _ ↦ id) G₁ J
    (fun v hv ↦ by dsimp only [G₁]; rw [scaled_walkTupleKernel_sub_terminal_time hN kind m hpq ht hx hv])
    hStepR (fun d hd ↦ hTimeCap d ((Nat.cast_le.mpr (Nat.add_le_add_right hd _)).trans (by simpa only [hStep] using hhigh)))
  have hNew := hChain q' hpq' hlow' (V' \ V) (Finset.sdiff_subset) G₂ F
    (fun v hv ↦ by
      obtain ⟨hv',hv⟩ := Finset.mem_sdiff.mp hv
      have hnear := terminal_markGap_le_of_mem_later hpq hTail hv' hv
      have hTwo : (time q'-time q).toNat = 2*u := by rw [ht]; omega
      have hnear' := hnear.trans_eq hTwo
      dsimp only [G₂]
      rw [scaled_walkTupleKernel_eq_departures_mul_terminal hN]
      simp only [F,ite_eq_left hnear']
      exact le_rfl)
    le_rfl (fun d hd ↦ hLateCap d ((Nat.cast_le.mpr hd).trans hhigh))
  change D^k*(∑ v ∈ V', ((noiseCellCoefficient N)^k * (walkTupleKernel N kind m p q' v-
    if v ∈ V then walkTupleKernel N kind m p q v else 0))^2) ≤ _
  have hsum : (∑ v ∈ V', ((noiseCellCoefficient N)^k * (walkTupleKernel N kind m p q' v-
      if v ∈ V then walkTupleKernel N kind m p q v else 0))^2) =
      (∑ v ∈ V' \ V, (G₂ v)^2)+(∑ v ∈ V, (G₁ v)^2) := by
    rw [← Finset.sum_sdiff hV]
    congr 1
    · exact Finset.sum_congr rfl fun v hv ↦ by simp [G₂,(Finset.mem_sdiff.mp hv).2]
    · exact Finset.sum_congr rfl fun v hv ↦ by simp [G₁,hv]
  rw [hsum,mul_add]
  exact (add_le_add hNew hCommon).trans_eq (by unfold Q η; ring)

/-- On compact positive duration windows, the bulk-driven prefix has a
uniform higher-moment modulus in its terminal time coordinate. -/
theorem walkModelPrefix_terminal_time_lpNorm_sq_le (A : ℝ) {τ T : ℝ}
    (hτ : 0 < τ) (hT : 0 < T) (pwr : ℕ) (hpwr : 2 ≤ pwr) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ N : ℕ in atTop, 2* |A| ≤ sqrt N →
      ∀ (kind : WalkKind) (p q q' : Site), time p ≤ time q →
        τ*N ≤ (stepCount p q:ℝ) → (stepCount p q':ℝ) ≤ T*N →
        (kind = .full ∨ 0 ≤ position q) → position q' = position q →
        ∀ u : ℕ, u ≤ N → time q' = time q+2*(u:ℤ) →
      let m := sqrt (N:ℝ)/(sqrt N+A)
      lpNorm (fun ω ↦ (walkModelPrefix N kind m p q' ω-walkModelPrefix N kind m p q ω)^2)
        (pwr:ℝ≥0∞) (environmentLaw (latticeTheta N)) ≤ H*sqrt (sqrt ((u:ℝ)/N)) := by
  obtain ⟨C,hC,hCoeff⟩ := sum_sq_terminalTimeCoefficients_bound A hτ hT
  obtain ⟨D,hD,hPrefix⟩ := walkModelPrefix_sub_terminal_time_lpNorm_sq_uniform pwr hpwr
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
  let H := 2*exp (rate*T)*(C*(1+τ⁻¹)^2/4)*(1+2*E₀)*∑' k, g k
  have hgs : 0 ≤ ∑' k, g k := tsum_nonneg fun _ ↦ by unfold g; positivity
  refine ⟨H,by unfold H; positivity,?_⟩
  filter_upwards [hDiscount,hPrefix] with N hDisc hPrefix
  obtain ⟨hN,hDisc⟩ := hDisc
  intro hlarge kind p q q' hpq hlow hhigh hpos hx u hu ht m
  by_cases hu₀ : u = 0
  · have hEq : time q' = time q := by simpa [hu₀] using ht
    have : q' = q := by rw [← time_position_coordinates q',← time_position_coordinates q,hEq,hx]
    simp [this,hu₀,show (fun _ : Environment ↦ (0:ℝ)) = 0 from rfl,lpNorm_zero]
  have hN₀ : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hu' : (0:ℝ) < u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu₀)
  have hu₁ : (1:ℝ) ≤ u := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hu₀)
  let s := sqrt (N:ℝ)
  have hs : 0 < s := sqrt_pos.mpr hN₀
  let x := sqrt ((u:ℝ)*N)
  have hx₁ : 1 ≤ x := one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hu₁ (Nat.one_le_cast.mpr hN))
  have hx₀ := zero_lt_one.trans_le hx₁
  let r := ⌈x⌉₊
  have hceil : x ≤ (r:ℝ) := Nat.le_ceil _
  have hceil' : (r:ℝ) ≤ 2*x := by linarith [Nat.ceil_lt_add_one hx₀.le]
  have hr₀ : 0 < r := Nat.cast_pos.mp (hx₀.trans_le hceil)
  let η := (u:ℝ)/N
  let δ := sqrt (sqrt η)
  have hη : 0 ≤ η := by unfold η; positivity
  have hη₁ : η ≤ 1 := (div_le_one hN₀).mpr (Nat.cast_le.mpr hu)
  have hRoot (z : ℝ) (hz : 0 ≤ z) (hz₁ : z ≤ 1) : z ≤ sqrt z := (le_sqrt hz hz).mpr
    (by nlinarith only [mul_nonneg hz (sub_nonneg.mpr hz₁)])
  have hηroot : η ≤ sqrt η := hRoot η hη hη₁
  have hRootδ : sqrt η ≤ δ := hRoot _ (sqrt_nonneg _) (sqrt_le_one.mpr hη₁)
  have hηδ := hηroot.trans hRootδ
  have hInv : 1/s ≤ δ := by
    have h : (1:ℝ)/s = sqrt (1/(N:ℝ)) := by rw [sqrt_div zero_le_one,sqrt_one]
    rw [h]
    exact (sqrt_le_sqrt (div_le_div_of_nonneg_right hu₁ hN₀.le)).trans hRootδ
  have hxN : x/(N:ℝ) = sqrt η := by
    unfold x η
    rw [sqrt_mul hu'.le,sqrt_div hu'.le]
    field_simp [(sqrt_pos.mpr hN₀).ne',hN₀.ne']
    rw [sq_sqrt hN₀.le]
  have hSqrt : sqrt r/s ≤ sqrt 2*δ := by
    unfold δ
    rw [← sqrt_div (Nat.cast_nonneg r),← sqrt_mul (by norm_num : 0 ≤ (2:ℝ))]
    refine sqrt_le_sqrt ((div_le_div_of_nonneg_right hceil' hN₀.le).trans_eq ?_)
    rw [mul_div_assoc,hxN]
  have hRatio : (u:ℝ)/r ≤ δ := by
    refine ((div_le_div_of_nonneg_left hu'.le hx₀ hceil).trans_eq ?_).trans hRootδ
    unfold x η
    rw [sqrt_mul hu'.le,sqrt_div hu'.le]
    field_simp [(sqrt_pos.mpr hu').ne',(sqrt_pos.mpr hN₀).ne']
    exact (sq_sqrt hu'.le).symm
  have hLater : time q ≤ time q' := by omega
  have hstep : stepCount p q ≤ stepCount p q' := Int.toNat_le_toNat (sub_le_sub_right hLater _)
  let b := D*(bulkWalkNoiseCoefficient N)^2
  let a := rate/(N:ℝ)
  let B := b*(1+C*(1+sqrt (π/a)))
  let E := C*(b*(1+2*C*sqrt r))+(u:ℝ)/r*B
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
  have hLen : 0 < stepCount p q' :=
    (Nat.cast_pos.mp ((mul_pos hτ hN₀).trans_le hlow)).trans_le hstep
  have hBsmall : B ≤ 1/2 := by
    have h := (hDisc (stepCount p q') hLen hhigh b 0 (by rw [hbEq]) (by positivity)).1
    simpa only [B,a,zero_mul,add_zero] using h
  have hE' : E ≤ E₀*δ := by
    unfold E E₀
    have hNear : b*(1+2*C*sqrt r) ≤ (D/2)*(1+2*C*sqrt 2)*δ := by
      rw [hbEq,show ∀ d c x y : ℝ, d/y*(1+2*c*x) = d*(1/y+2*c*(x/y)) by intros; ring]
      calc
        _ ≤ (D/2)*(δ+2*C*(sqrt 2*δ)) := by gcongr
        _ = _ := by ring
    have hFar := mul_le_mul hRatio hBsmall hB (sqrt_nonneg _)
    exact (add_le_add (mul_le_mul_of_nonneg_left hNear (zero_le_one.trans hC)) hFar).trans_eq (by ring)
  have hExp : exp (a*stepCount p q') ≤ exp (rate*T) := by
    apply exp_le_exp.mpr
    refine (mul_le_mul_of_nonneg_left hhigh ha.le).trans_eq ?_
    unfold a
    field_simp [hN₀.ne']
  have hDecay (k : ℕ) : B^(k-1) ≤ 2*(1/2:ℝ)^k := by
    refine (pow_le_pow_left₀ hB hBsmall _).trans ?_
    cases k with
    | zero => norm_num
    | succ k => rw [Nat.succ_sub_one,pow_succ]; ring_nf; exact le_rfl
  refine (hPrefix kind m p q q' hpq hLater).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range ((robinDepartureUniverse p q').card+1),
        (2*exp (rate*T)*(C*L^2/4)*(1+2*E₀)*δ)*g k := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      refine (hCoeff N hN hlarge kind p q q' hpq hlow hhigh hpos hx u ht k r hr₀ D a hD ha).trans ?_
      change 2*exp (a*stepCount p q')*(C*L^2*(k+1)^3/4)*(η*B^k+E*B^(k-1)) ≤ _
      have hAll : η*B^k+E*B^(k-1) ≤ (1+2*E₀)*δ*(1/2:ℝ)^k := by
        calc
          _ ≤ δ*(1/2:ℝ)^k+(E₀*δ)*(2*(1/2:ℝ)^k) :=
            add_le_add (mul_le_mul hηδ (pow_le_pow_left₀ hB hBsmall _) (pow_nonneg hB _) (sqrt_nonneg _))
              (mul_le_mul hE' (hDecay k) (pow_nonneg hB _) (by positivity))
          _ = _ := by ring
      refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (by norm_num : (0:ℝ) ≤ 2)) (by positivity)) hAll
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
