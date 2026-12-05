module

public import HalfSpaceKPZ.Polymer.PolymerPathIncrementTails
public import HalfSpaceKPZ.Polymer.QuenchedDyadicConfinement

/-! # Long-time increment scaling from endpoint mass tails -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem exp_neg_le_two_div_sq {x : ℝ} (hx : 0 < x) : exp (-x) ≤ 2/x^2 := by
  have h := Real.pow_div_factorial_le_exp x hx.le 2
  norm_num at h
  rw [Real.exp_neg,← inv_div]
  exact inv_anti₀ (by positivity) h

/-- Equal-space endpoint free-energy tails of order two are enough for
the increment estimate, with constants independent of the intermediate times. -/
theorem annealed_quenchedBridge_increment_abs_le_of_endpoint_tails
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (x : ℝ) {s t : ℝ}
    (P : Kernel (NoiseTests → ℝ) C(Icc s t,ℝ)) [IsMarkovKernel P]
    (u v : Icc s t) (huv : u < v)
    (hP : ∀ a b : Ioo s t, a < b → ∀ᵐ ω ∂whiteNoiseLaw,
      (P ω).map (fun f i ↦ f (bridgeInteriorTime ((![a,b] : Fin 2 → Ioo s t) i))) =
        quenchedBridgeSkeletonLaw F ω (x,s) (x,t) ![a.val,b.val])
    {S C R : ℝ} (hS : 1 ≤ S) (hC : 0 ≤ C) (hR : 0 < R)
    (hTail : ∀ z : ℝ, 0 < z →
      let Q (ω : NoiseTests → ℝ) := quenchedSpaceTimeKernel F ω (x,s) (x,t)
      whiteNoiseLaw {ω | Q ω < ENNReal.ofReal (exp (-(t-s)/24-z*S))} +
        whiteNoiseLaw {ω | ENNReal.ofReal (exp (-(t-s)/24+z*S)) < Q ω} ≤
          ENNReal.ofReal (C/z^2)) :
    (whiteNoiseLaw.bind P) {f | R < |f v-f u|} ≤
      ENNReal.ofReal ((128*C+64)/(R^2/((v.val-u.val)*S))^2) := by
  let d := v.val-u.val
  have hd : 0 < d := sub_pos.mpr huv
  have hS₀ : 0 < S := by linarith
  let A := R^2/(d*S)
  have hA : 0 < A := by unfold A; positivity
  let z := A/8
  have hz : 0 < z := by unfold z; positivity
  let γ := R/d
  have hγ : 0 ≤ γ := div_nonneg hR.le hd.le
  let L := ENNReal.ofReal (exp (-(t-s)/24-z*S))
  let U := ENNReal.ofReal (exp (-(t-s)/24+z*S))
  let E := γ^2*d/2-γ*R
  have hUL : ENNReal.ofReal (exp E) * U / L = ENNReal.ofReal (exp (-S*A/4)) := by
    unfold L U
    rw [← ENNReal.ofReal_mul (exp_nonneg _),← ENNReal.ofReal_div_of_pos (exp_pos _),
      ← exp_add,← exp_sub]
    congr 2
    unfold E γ z A
    field_simp [hd.ne',hS₀.ne']
    ring
  have hE : ENNReal.ofReal (exp E) * U / L ≤ ENNReal.ofReal (32/A^2) := by
    rw [hUL]
    apply ENNReal.ofReal_le_ofReal
    have hSA : A/4 ≤ S*A/4 := by
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hA.le hS) (by norm_num)
    calc
      exp (-S*A/4) ≤ exp (-(A/4)) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 2/(A/4)^2 := exp_neg_le_two_div_sq (by positivity)
      _ = 32/A^2 := by ring
  have hSign (ε : ℝ) (hε : ε^2 = 1) :
      (whiteNoiseLaw.bind P) {f | R < ε*(f v-f u)} ≤ ENNReal.ofReal ((64*C+32)/A^2) := by
    refine (annealed_quenchedBridge_increment_le F mF x P u v huv hP hε hγ L U).trans ?_
    refine (add_le_add (hTail z hz) hE).trans ?_
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ C/z^2) (by positivity : 0 ≤ 32/A^2)]
    apply ENNReal.ofReal_le_ofReal
    unfold z
    ring_nf
    rfl
  have hSet : {f : C(Icc s t,ℝ) | R < |f v-f u|} =
      {f | R < (1:ℝ)*(f v-f u)} ∪ {f | R < (-1:ℝ)*(f v-f u)} := by
    ext f
    simp only [mem_ofPred_eq,mem_union,one_mul,neg_one_mul,lt_abs,lt_neg]
  rw [hSet]
  refine (measure_union_le _ _).trans ((add_le_add (hSign 1 (by norm_num))
    (hSign (-1) (by norm_num))).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change (64*C+32)/A^2+(64*C+32)/A^2 ≤ (128*C+64)/A^2
  ring_nf
  rfl


private noncomputable def bridgeDyadicTailBound (C M : ℝ) (n : ℕ) : ℝ≥0∞ :=
  if 0 < M then ENNReal.ofReal ((128*C+64)/M^4) * (ENNReal.ofReal ((50/81:ℝ)^2))^n else 1

private theorem tendsto_bridgeDyadicTailBound (C : ℝ) :
    Tendsto (fun M ↦ ∑' n : ℕ, (2:ℝ≥0∞)^n * bridgeDyadicTailBound C M n) atTop (𝓝 0) := by
  let r := ENNReal.ofReal ((50/81:ℝ)^2)
  have hr : (2:ℝ≥0∞)*r < 1 := by
    have h : ENNReal.ofReal (2*((50/81:ℝ)^2)) < ENNReal.ofReal (1:ℝ) :=
      ENNReal.ofReal_lt_ofReal_iff (by norm_num : 0 < (1:ℝ)) |>.mpr (by norm_num)
    rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ))] at h
    simpa only [r,ENNReal.ofReal_ofNat,ENNReal.ofReal_one] using h
  have hg : (1-(2:ℝ≥0∞)*r)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr).ne'
  have hT : Tendsto (fun M : ℝ ↦ ENNReal.ofReal ((128*C+64)/M^4)) atTop (𝓝 0) := by
    have hi : Tendsto (fun M : ℝ ↦ (128*C+64)/M^4) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero] using
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (n := 4) (by decide))).const_mul (128*C+64)
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hi
  have he := ENNReal.Tendsto.mul_const (b := (1-(2:ℝ≥0∞)*r)⁻¹) hT (Or.inr hg)
  rw [zero_mul] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with M hM
  simp only [bridgeDyadicTailBound,ite_eq_left hM]
  change ENNReal.ofReal ((128*C+64)/M^4) * (1-(2:ℝ≥0∞)*r)⁻¹ =
    ∑' n : ℕ, (2:ℝ≥0∞)^n * (ENNReal.ofReal ((128*C+64)/M^4)*r^n)
  rw [← ENNReal.tsum_geometric,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [mul_pow]
  ac_rfl

private theorem dyadic_time_gap {s t : ℝ} (hst : s < t) (n : ℕ) (k : Fin (2^n)) :
    let u := (iccHomeoI s t hst).symm
      ⟨dyadicPathPoint n k.val,dyadicPathPoint_mem_unitInterval k.isLt.le⟩
    let v := (iccHomeoI s t hst).symm
      ⟨dyadicPathPoint n (k.val+1),dyadicPathPoint_mem_unitInterval k.isLt⟩
    v.val-u.val = (t-s)/(2:ℝ)^n := by
  simp only [iccHomeoI_symm_apply_coe,dyadicPathPoint,Nat.cast_add,Nat.cast_one]
  ring

/-- Uniform inverse-square endpoint free-energy tails imply the dyadic
increment bound at spatial scale T^(2/3) for T ≥ 1. -/
private theorem annealed_quenchedBridge_dyadic_increment_le_of_endpoint_tails
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (x : ℝ) {s t : ℝ} (hst : s < t)
    (P : Kernel (NoiseTests → ℝ) C(Icc s t,ℝ)) [IsMarkovKernel P]
    (hP : ∀ a b : Ioo s t, a < b → ∀ᵐ ω ∂whiteNoiseLaw,
      (P ω).map (fun f i ↦ f (bridgeInteriorTime ((![a,b] : Fin 2 → Ioo s t) i))) =
        quenchedBridgeSkeletonLaw F ω (x,s) (x,t) ![a.val,b.val])
    (hT : 1 ≤ t-s) {C : ℝ} (hC : 0 ≤ C)
    (hTail : ∀ z : ℝ, 0 < z →
      let Q (ω : NoiseTests → ℝ) := quenchedSpaceTimeKernel F ω (x,s) (x,t)
      let S := (t-s)^(1/3:ℝ)
      whiteNoiseLaw {ω | Q ω < ENNReal.ofReal (exp (-(t-s)/24-z*S))} +
        whiteNoiseLaw {ω | ENNReal.ofReal (exp (-(t-s)/24+z*S)) < Q ω} ≤
          ENNReal.ofReal (C/z^2))
    (M : ℝ) (n : ℕ) (k : Fin (2^n)) :
    (whiteNoiseLaw.bind P) {f | M*(9/10:ℝ)^n <
      ‖dyadicPathIncrement n k (rescaledUnitBridge (a := (x,s)) (b := (x,t)) hst ((t-s)^(2/3:ℝ)) f)‖} ≤
        bridgeDyadicTailBound C M n := by
  let u := (iccHomeoI s t hst).symm
    ⟨dyadicPathPoint n k.val,dyadicPathPoint_mem_unitInterval k.isLt.le⟩
  let v := (iccHomeoI s t hst).symm
    ⟨dyadicPathPoint n (k.val+1),dyadicPathPoint_mem_unitInterval k.isLt⟩
  let T := t-s
  let S := T^(1/3:ℝ)
  let σ := T^(2/3:ℝ)
  let q : ℝ := 9/10
  let R := M*q^n*σ
  have hT₀ : 0 < T := sub_pos.mpr hst
  have hS : 1 ≤ S := one_le_rpow hT (by norm_num)
  have hσ : 0 < σ := rpow_pos_of_pos hT₀ _
  have hσsq : σ^2 = T*S := by
    unfold σ S
    rw [← Real.rpow_mul_natCast hT₀.le]
    have he : (2/3:ℝ)*↑(2:ℕ) = 1+1/3 := by norm_num
    rw [he,Real.rpow_add hT₀,Real.rpow_one]
  have hd : v.val-u.val = T/(2:ℝ)^n := dyadic_time_gap hst n k
  have huv : u < v := by
    change u.val < v.val
    apply sub_pos.mp
    rw [hd]
    exact div_pos hT₀ (by positivity)
  by_cases hM : 0 < M
  · rw [bridgeDyadicTailBound,ite_eq_left hM]
    have hR : 0 < R := mul_pos (mul_pos hM (pow_pos (by unfold q; norm_num) _)) hσ
    have hEvents : {f : C(Icc s t,ℝ) | M*q^n <
        ‖dyadicPathIncrement n k (rescaledUnitBridge (a := (x,s)) (b := (x,t)) hst σ f)‖} =
          {f | R < |f v-f u|} := by
      ext f
      simp only [mem_ofPred_eq,Real.norm_eq_abs]
      have hInc : dyadicPathIncrement n k (rescaledUnitBridge (a := (x,s)) (b := (x,t)) hst σ f) =
          (f v-f u)/σ := by
        change σ⁻¹*(f v-x)-σ⁻¹*(f u-x) = _
        rw [div_eq_mul_inv]
        ring
      rw [hInc,abs_div,abs_of_pos hσ,lt_div_iff₀ hσ]
    change (whiteNoiseLaw.bind P) {f | M*q^n <
      ‖dyadicPathIncrement n k (rescaledUnitBridge (a := (x,s)) (b := (x,t)) hst σ f)‖} ≤ _
    rw [hEvents]
    refine (annealed_quenchedBridge_increment_abs_le_of_endpoint_tails F mF x P u v huv hP
      hS hC hR hTail).trans ?_
    have hRatio : R^2/((v.val-u.val)*S) = M^2 * (2*q^2)^n := by
      rw [hd]
      unfold R
      rw [mul_pow,mul_pow,hσsq,mul_pow]
      have hT' : T ≠ 0 := hT₀.ne'
      have hS' : S ≠ 0 := (zero_lt_one.trans_le hS).ne'
      field_simp [hT',hS',show (2:ℝ)^n ≠ 0 by positivity]
      rw [← pow_mul,← pow_mul,Nat.mul_comm n 2]
    rw [hRatio]
    have hPow : ((128*C+64)/(M^2*(2*q^2)^n)^2) =
        ((128*C+64)/M^4)*((50/81:ℝ)^2)^n := by
      have hq : (2*q^2)^2 = (((50/81:ℝ)^2))⁻¹ := by unfold q; norm_num
      have hr : ((2*q^2)^n)^2 = (((50/81:ℝ)^2)^n)⁻¹ := by
        rw [← pow_mul,Nat.mul_comm n 2,pow_mul,hq,inv_pow]
      rw [mul_pow,show (M^2)^2 = M^4 by ring,hr]
      simp only [div_eq_mul_inv,mul_inv,inv_inv,mul_assoc]
    rw [hPow,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num)]
  · rw [bridgeDyadicTailBound,ite_eq_right hM]
    exact prob_le_one

/-- Conditional on a uniform inverse-square endpoint free-energy tail,
the actual annealed bridge supremum is tight on the KPZ spatial scale. -/
theorem isTightMeasureSet_bridgeSupDisplacement_of_endpoint_tails
    {ι : Type*} (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (x s t : ι → ℝ)
    (hst : ∀ i, s i < t i) (hT : ∀ i, 1 ≤ t i-s i)
    (P : ∀ i, Kernel (NoiseTests → ℝ) C(Icc (s i) (t i),ℝ)) [∀ i, IsMarkovKernel (P i)]
    (hWeighted : ∀ i, (bridgeWeightedNoise F (x i,s i) (x i,t i)).bind (P i) =
      heatBridgeSpaceTimeKernel (x i,s i) (x i,t i) • brownianClosedBridgeLaw (x i,s i) (x i,t i))
    (hP : ∀ i (a b : Ioo (s i) (t i)), a < b → ∀ᵐ ω ∂whiteNoiseLaw,
      (P i ω).map (fun f j ↦ f (bridgeInteriorTime ((![a,b] : Fin 2 → Ioo (s i) (t i)) j))) =
        quenchedBridgeSkeletonLaw F ω (x i,s i) (x i,t i) ![a.val,b.val])
    {C : ℝ} (hC : 0 ≤ C)
    (hTail : ∀ i (z : ℝ), 0 < z →
      let Q (ω : NoiseTests → ℝ) := quenchedSpaceTimeKernel F ω (x i,s i) (x i,t i)
      let S := (t i-s i)^(1/3:ℝ)
      whiteNoiseLaw {ω | Q ω < ENNReal.ofReal (exp (-(t i-s i)/24-z*S))} +
        whiteNoiseLaw {ω | ENNReal.ofReal (exp (-(t i-s i)/24+z*S)) < Q ω} ≤
          ENNReal.ofReal (C/z^2)) :
    IsTightMeasureSet (range fun i ↦ (whiteNoiseLaw.bind (P i)).map
      (bridgeSupDisplacement (x i,s i) (x i,t i) (x i) ((t i-s i)^(2/3:ℝ)))) := by
  apply isTightMeasureSet_bridgeSupDisplacement_of_dyadic F mF (fun i ↦ (x i,s i))
    (fun i ↦ (x i,t i)) hst (fun i ↦ (t i-s i)^(2/3:ℝ))
    (fun i ↦ rpow_pos_of_pos (sub_pos.mpr (hst i)) _) P hWeighted
    (show (0:ℝ) ≤ 9/10 by norm_num) (show (9/10:ℝ) < 1 by norm_num)
    (bridgeDyadicTailBound C) (tendsto_bridgeDyadicTailBound C)
  intro i M _ n k
  exact annealed_quenchedBridge_dyadic_increment_le_of_endpoint_tails F mF (x i) (hst i)
    (P i) (hP i) (hT i) hC (hTail i) M n k

end HalfSpaceKPZ.Polymer
