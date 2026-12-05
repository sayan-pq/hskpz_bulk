module

public import HalfSpaceKPZ.Polymer.FullSpaceSpatialModulus

/-! # Chaining the full-space narrow-wedge increment bounds -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private def spatialDyadicRatio : ℝ := (√(√2))⁻¹

private theorem spatialDyadicRatio_pos : 0 < spatialDyadicRatio := by
  unfold spatialDyadicRatio
  positivity

private theorem spatialDyadicRatio_lt_one : spatialDyadicRatio < 1 := by
  unfold spatialDyadicRatio
  have h : (1:ℝ) < √(√2) := by
    refine (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).2 ?_
    norm_num only [one_pow]
    exact (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).2 (by norm_num)
  exact inv_lt_one_of_one_lt₀ h

private theorem spatialDyadicRatio_pow_four : spatialDyadicRatio^4 = 1/2 := by
  unfold spatialDyadicRatio
  rw [inv_pow,show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),one_div]

/-- At a scale `A⁻⁴`, relative to the left endpoint of any interval in a
fixed compact set, the height has a uniform exponentially small modulus
tail above a threshold proportional to `L/A`. -/
theorem exists_fullSHESpatialWindow_modulus_exp_bound_of_crossoverLaw
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F) :
    ∃ C c B L₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < B ∧ 0 < L₀ ∧
      ∀ {t : ℝ} (ht : 0 < t), 4 ≤ (t/2)^(1/3:ℝ) →
      ∀ a R A L : ℝ, |a|+1 ≤ R → 1 ≤ A → L₀ ≤ L → 64*(R+1) ≤ L →
      whiteNoiseLaw {ω | ∃ x ∈ Icc a (a+1/A^4), B*L/A <
        |fullSHEFixedTimeSpatialHeight ht F x ω-fullSHEFixedTimeSpatialHeight ht F a ω|} ≤
      ENNReal.ofReal (C*exp (-c*L*A)) := by
  obtain ⟨C,c,hC,hc,hEdge⟩ := exists_fullSHESpatialHeight_increment_exp_bound_of_crossoverLaw F mF hLaw
  let q := spatialDyadicRatio
  let c₀ := min c (1/2)
  have hq : 0 < q := spatialDyadicRatio_pos
  have hq₁ : q < 1 := spatialDyadicRatio_lt_one
  have hc₀ : 0 < c₀ := lt_min hc (by norm_num)
  let L₀ := 4/(c₀*(q⁻¹-1))+128
  have hqInv : 1 < q⁻¹ := one_lt_inv₀ hq |>.mpr hq₁
  have hDen : 0 < c₀*(q⁻¹-1) := mul_pos hc₀ (sub_pos.mpr hqInv)
  refine ⟨2*(C+2),c₀,3/(1-q),L₀,by positivity,hc₀,
    div_pos (by norm_num) (sub_pos.mpr hq₁),by positivity,?_⟩
  intro t ht ht₀ a R A L ha hA hL hRL
  have hA₀ : 0 < A := by linarith
  have hL₁₂₈ : 128 ≤ L := by
    unfold L₀ at hL
    linarith [div_nonneg (show (0:ℝ) ≤ 4 by norm_num) hDen.le]
  have hL₀ : 0 < L := by linarith
  let δ := 1/A^4
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simpa only [one_mul] using one_le_pow₀ hA (n := 4))
  let H (x : ℝ) := fullSHEFixedTimeSpatialHeight ht F x
  let f (ω : NoiseTests → ℝ) (u : ℝ) := H (a+δ*u) ω
  have hf : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (f ω) := by
    filter_upwards [F.ae_continuous_and_holder,F.ae_pos_full] with ω hCω hp
    let S := t^(1/3:ℝ)
    let e (u : ℝ) : SHEEndpointDomain univ := ⟨((0,0),(S^2*(a+δ*u),t)),mem_univ _,mem_univ _,ht⟩
    have he : Continuous e := (continuous_const.prodMk
      ((continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id))).prodMk
      continuous_const)).subtype_mk _
    exact ((((hCω.1.comp he).log (fun u => (hp (e u)).ne')).add_const _).div_const _)
  let M := 3*L/A
  let E (n : ℕ) (j : Fin (2^n)) := {ω | M*q^n <
    |f ω (dyadicPathPoint n (j.val+1))-f ω (dyadicPathPoint n j.val)|}
  have hE (n : ℕ) (j : Fin (2^n)) :
      whiteNoiseLaw (E n j) ≤ ENNReal.ofReal ((C+2)*exp (-c₀*L*(A*(q⁻¹)^n))) := by
    let x := a+δ*dyadicPathPoint n j.val
    let y := a+δ*dyadicPathPoint n (j.val+1)
    let w := A*(q⁻¹)^n
    have hw : 1 ≤ w := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hqInv.le)
    have hw₀ : 0 < w := by linarith
    have hW : w⁻¹ = q^n/A := by
      unfold w
      rw [mul_inv,inv_pow,inv_inv,div_eq_mul_inv,mul_comm]
    have hD : y-x = 1/w^4 := by
      have he : dyadicPathPoint n (j.val+1)-dyadicPathPoint n j.val = 1/(2:ℝ)^n := by
        unfold dyadicPathPoint
        push_cast
        rw [← sub_div]
        ring
      have hq₄ : (q⁻¹)^4 = 2 := by
        rw [inv_pow,spatialDyadicRatio_pow_four]
        norm_num
      unfold y x w δ
      rw [show a+(1/A^4)*dyadicPathPoint n (j.val+1)-(a+(1/A^4)*dyadicPathPoint n j.val) =
        (1/A^4)*(dyadicPathPoint n (j.val+1)-dyadicPathPoint n j.val) by ring,
        he,mul_pow,← pow_mul,show n*4 = 4*n by omega,pow_mul,hq₄,one_div,one_div,one_div,mul_inv]
    have hxy : x < y := sub_pos.mp (hD ▸ (by positivity : 0 < 1/w^4))
    have hR (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : |a+δ*u| ≤ R := by
      have hδu : 0 ≤ δ*u := mul_nonneg hδ.le hu.1
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg hδu]
      linarith [mul_le_mul_of_nonneg_left hu.2 hδ.le]
    have hTail := hEdge ht ht₀ x y R (L*w) (L/w) hxy (by linarith [abs_nonneg a])
      (hR _ (dyadicPathPoint_mem_unitInterval j.isLt.le))
      (hR _ (dyadicPathPoint_mem_unitInterval j.isLt))
      (hRL.trans (le_mul_of_one_le_right hL₀.le hw)) (by positivity)
    have hThreshold : L*w*(y-x)+L/w+2*exp (-((L*w)^2/8)) ≤ M*q^n := by
      have h₁ : L*w*(y-x) ≤ L/w := by
        rw [hD]
        have hp : w^4 > 0 := by positivity
        have hEq : L*w*(1/w^4) = (L*w)/w^4 := by ring
        rw [hEq,div_le_div_iff₀ hp hw₀]
        have h' := mul_le_mul_of_nonneg_right (one_le_pow₀ hw (n := 2)) (sq_nonneg w)
        have hw₂ : w^2 ≤ w^4 := by nlinarith
        nlinarith only [mul_le_mul_of_nonneg_left hw₂ hL₀.le]
      have h₂ : 2*exp (-((L*w)^2/8)) ≤ L/w := by
        rw [exp_neg,← div_eq_mul_inv]
        apply (div_le_div_iff₀ (exp_pos _) hw₀).2
        have hE : 2*w ≤ exp ((L*w)^2/8) := by
          have h' : 16*w ≤ (L*w)^2 := by
            have hLw : 128*w ≤ L*w := mul_le_mul_of_nonneg_right hL₁₂₈ hw₀.le
            nlinarith [sq_nonneg (L*w-1)]
          nlinarith [add_one_le_exp ((L*w)^2/8)]
        exact hE.trans (le_mul_of_one_le_left (exp_nonneg _) (by linarith))
      have hEq : M*q^n = 3*(L/w) := by unfold M; rw [div_eq_mul_inv L,hW]; ring
      linarith
    have hGauss : exp (-(L/w)^2/(2*(y-x))) ≤ exp (-c₀*L*w) := by
      rw [hD,exp_le_exp]
      have he : -(L/w)^2/(2*(1/w^4)) = -(L*w)^2/2 := by field_simp [hw₀.ne']
      rw [he]
      have hLw : 1 ≤ L*w := by exact one_le_mul_of_one_le_of_one_le (by linarith) hw
      have hc' : c₀ ≤ 1/2 := min_le_right _ _
      nlinarith [mul_le_mul_of_nonneg_right hc' (show 0 ≤ L*w by positivity),
        mul_le_mul_of_nonneg_left hLw (show 0 ≤ L*w by positivity)]
    have hLoc : exp (-c*(L*w)) ≤ exp (-c₀*L*w) := by
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right (min_le_left c (1/2)) (show 0 ≤ L*w by positivity)]
    refine ((measure_mono (t := {ω | L*w*(y-x)+L/w+2*exp (-((L*w)^2/8)) <
      |H y ω-H x ω|}) ?_).trans hTail).trans ?_
    · intro ω h
      exact hThreshold.trans_lt h
    · apply ENNReal.ofReal_le_ofReal
      have hh := add_le_add (mul_le_mul_of_nonneg_left hLoc hC.le)
        (mul_le_mul_of_nonneg_left hGauss (by norm_num : (0:ℝ) ≤ 2))
      exact hh.trans_eq (by unfold w; ring)
  have hSup : whiteNoiseLaw {ω | ∃ x ∈ Icc a (a+1/A^4), (3/(1-q))*L/A <
      |H x ω-H a ω|} ≤ whiteNoiseLaw (⋃ n : ℕ, ⋃ j, E n j) := by
    apply measure_mono_ae
    filter_upwards [hf] with ω hω hFail
    by_contra hGood
    have hDy (n j : ℕ) (hj : j < 2^n) :
        ‖f ω (dyadicPathPoint n (j+1))-f ω (dyadicPathPoint n j)‖ ≤ M*q^n := by
      rw [Real.norm_eq_abs]
      exact le_of_not_gt fun h => hGood (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨⟨j,hj⟩,h⟩⟩)
    obtain ⟨x,hx,hxBad⟩ := hFail
    let u := (x-a)/δ
    have hx₂ : x ≤ a+δ := hx.2
    have hu : u ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hx.1) hδ.le,
      (div_le_iff₀ hδ).mpr (by linarith)⟩
    have hU : a+δ*u = x := by unfold u; field_simp [hδ.ne']; ring
    have hBd := norm_path_sub_origin_le_of_dyadic (f ω) hω.continuousOn (show 0 ≤ M by positivity)
      hq.le hq₁ hDy u hu
    rw [Real.norm_eq_abs] at hBd
    have he : M/(1-q) = (3/(1-q))*L/A := by unfold M; ring
    change |H (a+δ*u) ω-H (a+δ*0) ω| ≤ M/(1-q) at hBd
    rw [hU,mul_zero,add_zero,he] at hBd
    exact (not_lt_of_ge hBd) hxBad
  have hGeom : (∑' n : ℕ, ∑' j : Fin (2^n), whiteNoiseLaw (E n j))
      ≤ ENNReal.ofReal (2*(C+2)*exp (-c₀*L*A)) := by
    let B := (C+2)*exp (-c₀*L*A)
    have hBernoulli (n : ℕ) : 1+(n:ℝ)*(q⁻¹-1) ≤ (q⁻¹)^n := by
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [pow_succ,Nat.cast_succ]
        have hh := mul_le_mul_of_nonneg_right ih (inv_nonneg.mpr hq.le)
        nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) (sq_nonneg (q⁻¹-1))]
    have hLarge : 4 ≤ c₀*L*A*(q⁻¹-1) := by
      have h' : 4/(c₀*(q⁻¹-1)) ≤ L := by unfold L₀ at hL; linarith
      rw [div_le_iff₀ hDen] at h'
      have h'' := mul_le_mul_of_nonneg_left hA (show 0 ≤ L*(c₀*(q⁻¹-1)) by positivity)
      nlinarith
    have hEvery (n : ℕ) : (∑' j : Fin (2^n), whiteNoiseLaw (E n j)) ≤
        ENNReal.ofReal B*(1/2:ℝ≥0∞)^n := by
      have h₁ : exp (-c₀*L*(A*(q⁻¹)^n)) ≤ exp (-c₀*L*A)*exp (-(n:ℝ)*4) := by
        rw [← exp_add,exp_le_exp]
        have h := mul_le_mul_of_nonneg_left (hBernoulli n) (show 0 ≤ c₀*L*A by positivity)
        have hn := mul_le_mul_of_nonneg_left hLarge (Nat.cast_nonneg n : (0:ℝ) ≤ n)
        nlinarith
      have hSmall : exp (-4) ≤ (1:ℝ)/4 := by
        rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
        norm_num
        linarith [add_one_le_exp (4:ℝ)]
      have h₂ : exp (-(n:ℝ)*4) ≤ (1/4:ℝ)^n := by
        rw [show -(n:ℝ)*4 = (n:ℝ)*(-4) by ring,exp_natCast_mul]
        exact pow_le_pow_left₀ (exp_nonneg _) hSmall n
      calc
        _ ≤ ∑' j : Fin (2^n), ENNReal.ofReal (B*(1/4:ℝ)^n) := by
          apply tsum_le_tsum
          intro j
          refine (hE n j).trans (ENNReal.ofReal_le_ofReal ?_)
          unfold B
          have hh := h₁.trans (mul_le_mul_of_nonneg_left h₂ (exp_nonneg _))
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (show 0 ≤ C+2 by positivity)
        _ = _ := by
          rw [tsum_fintype]
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,
            Nat.cast_ofNat,ENNReal.ofReal_mul (show 0 ≤ B by positivity),ENNReal.ofReal_pow (by norm_num : 0 ≤ (1/4:ℝ))]
          rw [mul_left_comm,← mul_pow,show (2:ℝ≥0∞)*ENNReal.ofReal (1/4:ℝ) = 1/2 by
            rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (by norm_num),show (2:ℝ)*(1/4)=1/2 by norm_num,
              ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]]
    refine (tsum_le_tsum hEvery).trans_eq ?_
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric,
      show (1-(1/2:ℝ≥0∞))⁻¹ = 2 by norm_num]
    rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (show 0 ≤ B by positivity)]
    congr 1
    unfold B
    ring
  exact hSup.trans ((measure_iUnion_le _).trans
    ((tsum_le_tsum fun _ => measure_iUnion_le _).trans hGeom))

end HalfSpaceKPZ.Polymer
