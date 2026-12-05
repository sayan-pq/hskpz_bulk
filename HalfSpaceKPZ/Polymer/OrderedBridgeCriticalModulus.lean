module

public import HalfSpaceKPZ.Polymer.AiryBridgeLocalModulus
public import HalfSpaceKPZ.Polymer.AiryBridgeGridGibbs

/-! # Critical modulus bounds for a family of ordered Brownian bridges -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The one-component tail at the scale used to sum the Airy rank errors. -/
@[expose] def OrderedBridgeCriticalTail (C : ℝ) : Prop :=
  ∀ {d : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (p : BrownianBridgeBandParameters (d+1) 0 0), StrictAnti p.1 → StrictAnti p.2.1 →
    ∀ (i : Fin (d+1)) (A S : ℝ), ((d+1:ℕ):ℝ) ≤ A → 0 ≤ S → log 4 ≤ S^2/4 →
      brownianAvoidingBridgeFamilyKernel (sqrt 2) hT p
        ((fun f ↦ (f i).restrict (Iic T)) ⁻¹'
          airyBridgeLocalModulusBad T (2*C*A*S*sqrt (T:ℝ))) ≤
          ENNReal.ofReal (8*A*exp (-(S^2)/4))

private theorem airyBridgeUnitTime_dyadic {T : ℝ≥0} (n : ℕ) {j : ℤ}
    (hj₀ : 0 ≤ j) (hj₁ : j ≤ ((2^n:ℕ):ℤ)) :
    (airyBridgeUnitTime T (dyadicGridPoint n j)).val =
      (j.toNat:ℝ≥0)*(T/((2^n:ℕ):ℝ≥0)) := by
  apply NNReal.eq
  rw [coe_airyBridgeUnitTime (dyadicGridPoint_mem_unitInterval n hj₀ hj₁)]
  simp only [dyadicGridPoint,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_natCast,Nat.cast_pow,Nat.cast_ofNat]
  have hj : (j.toNat:ℝ) = (j:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hj₀
  rw [hj]
  push_cast
  ring

private theorem dyadicMidpointChordDefect_airyBridgeCenteredUnit (T : ℝ≥0)
    (f : C(Iic T,ℝ)) (n : ℕ) (j : ℤ) :
    dyadicMidpointChordDefect (airyBridgeCenteredUnit T f) n j =
      f (airyBridgeUnitTime T (dyadicGridPoint (n+1) (2*j+1)))-
        (f (airyBridgeUnitTime T (dyadicGridPoint n j))+
          f (airyBridgeUnitTime T (dyadicGridPoint n (j+1))))/2 := by
  have h : dyadicGridPoint (n+1) (2*j+1) =
      (dyadicGridPoint n j+dyadicGridPoint n (j+1))/2 := by
    unfold dyadicGridPoint
    push_cast
    rw [pow_succ]
    ring
  simp only [dyadicMidpointChordDefect,airyBridgeCenteredUnit]
  have hAffine (a b : ℝ) : (1-dyadicGridPoint (n+1) (2*j+1))*a+
      dyadicGridPoint (n+1) (2*j+1)*b =
      ((1-dyadicGridPoint n j)*a+dyadicGridPoint n j*b+
      ((1-dyadicGridPoint n (j+1))*a+dyadicGridPoint n (j+1)*b))/2 := by rw [h]; ring
  rw [hAffine]
  ring

/-- Dyadic subinterval resampling and the ordered-bridge tube bound yield
a critical modulus with a cost linear in the component size. -/
theorem exists_orderedBridgeCriticalTail : ∃ C : ℝ, 0 < C ∧ OrderedBridgeCriticalTail C := by
  obtain ⟨C,hC,hChain⟩ := exists_measure_dyadic_critical_modulus_bad_le
  refine ⟨C,hC,?_⟩
  intro d T hT p hp₀ hp₁ i A S hA hS hS₄
  let μ := brownianAvoidingBridgeFamilyKernel (sqrt 2) hT p
  let F (f : BrownianBridgeFamily (d+1)) :=
    airyBridgeCenteredUnit T ((f i).restrict (Iic T))
  have hD : 0 < ((d+1:ℕ):ℝ) := by positivity
  have hA₀ : 0 < A := hD.trans_le hA
  have hS₀ : 0 < S := by
    by_contra! h
    have he : S = 0 := le_antisymm h hS
    rw [he] at hS₄
    have hlog := log_pos (by norm_num : (1:ℝ) < 4)
    norm_num at hS₄
    linarith
  let b := 2*A*S*sqrt (T:ℝ)
  have hb : 0 ≤ b := by unfold b; positivity
  let c := 1/(16*A^2*(T:ℝ))
  have hc : 0 < c := by unfold c; positivity
  have hcb : c*b^2 = S^2/4 := by
    dsimp [c,b]
    rw [show (2*A*S*sqrt (T:ℝ))^2 = (2*A*S)^2*(T:ℝ) by
      rw [mul_pow,sq_sqrt (NNReal.coe_nonneg T)]]
    field_simp; ring
  have hLog : log 4 ≤ c*b^2 := hcb ▸ hS₄
  have hTail (n : ℕ) (j : ℤ) (hj₀ : 0 ≤ j) (hj₁ : j < ((2^n:ℕ):ℤ)) :
      μ {f | b*((1/2:ℝ)^(1/2:ℝ))^n*sqrt ((n:ℝ)+1) <
          |dyadicMidpointChordDefect (F f) n j|} ≤
        ENNReal.ofReal (4*A*exp (-c*b^2*((n:ℝ)+1))) := by
    let m := 2^n-1
    have hm : m+1 = 2^n := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
    let U : ℝ≥0 := T/((2^n:ℕ):ℝ≥0)
    have hU : 0 < U := by dsimp [U]; positivity
    have hTU : ((m+1:ℕ):ℝ≥0)*U = T := by
      rw [hm]
      dsimp [U]
      rw [mul_comm,div_mul_cancel₀ _ (by positivity)]
    have hDU : 0 < ((m+1:ℕ):ℝ≥0)*U := hTU ▸ hT
    let p' : BrownianBridgeBandParameters (d+1) 0 0 := p
    have hj : ((j.toNat:ℤ)) = j := Int.toNat_of_nonneg hj₀
    let r : Fin (m+1) := ⟨j.toNat,by rw [hm]; exact_mod_cast hj ▸ hj₁⟩
    let w := S*sqrt (U:ℝ)*sqrt ((n:ℝ)+1)
    have hw : 0 < w := by unfold w; positivity
    have hLift := measure_orderedBridge_grid_midpoint_defect_le d m
      (sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)) hU hDU p' hp₀ hp₁ r i hw
    have hμ : μ = brownianAvoidingBridgeFamilyKernel (sqrt 2) hDU p' := by
      unfold μ p'
      generalize_proofs
      congr
      exact hTU.symm
    rw [← hμ] at hLift
    have h₀ : (airyBridgeUnitTime T (dyadicGridPoint n j)).val = r.val*U :=
      airyBridgeUnitTime_dyadic n hj₀ hj₁.le
    have h₁ : (airyBridgeUnitTime T (dyadicGridPoint n (j+1))).val =
        ((r.val+1:ℕ):ℝ≥0)*U := by
      rw [airyBridgeUnitTime_dyadic n (by omega) (by omega : j+1 ≤ ((2^n:ℕ):ℤ))]
      have he : (j+1).toNat = r.val+1 := by dsimp [r]; omega
      rw [he]
    have hmid : (airyBridgeUnitTime T (dyadicGridPoint (n+1) (2*j+1))).val =
        r.val*U+U/2 := by
      have hj₂ : 2*j+1 ≤ ((2^(n+1):ℕ):ℤ) := by
        rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat]
        omega
      rw [airyBridgeUnitTime_dyadic (n+1) (by omega) hj₂]
      have he : (2*j+1).toNat = 2*r.val+1 := by dsimp [r]; omega
      rw [he]
      apply NNReal.eq
      simp only [U,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_ofNat,Nat.cast_mul,
        Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_succ]
      push_cast
      ring
    have hScale : sqrt (U:ℝ) = sqrt (T:ℝ)*((1/2:ℝ)^(1/2:ℝ))^n := by
      have he : (U:ℝ) = (T:ℝ)*(1/2:ℝ)^n := by
        simp only [U,NNReal.coe_div,NNReal.coe_natCast,div_pow,one_pow]
        rw [div_eq_mul_one_div]
        push_cast
        rfl
      rw [he,sqrt_mul (NNReal.coe_nonneg T)]
      congr 1
      rw [sqrt_eq_rpow,← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),
        ← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2),mul_comm (n:ℝ)]
    have hLE : 2*((d+1:ℕ):ℝ)*w ≤ b*((1/2:ℝ)^(1/2:ℝ))^n*sqrt ((n:ℝ)+1) := by
      unfold w b
      rw [hScale]
      have he : 2*((d+1:ℕ):ℝ)*(S*(sqrt (T:ℝ)*((1/2:ℝ)^(1/2:ℝ))^n)*sqrt ((n:ℝ)+1)) =
          ((d+1:ℕ):ℝ)*(2*S*sqrt (T:ℝ)*((1/2:ℝ)^(1/2:ℝ))^n*sqrt ((n:ℝ)+1)) := by ring
      rw [he,show 2*A*S*sqrt (T:ℝ)*((1/2:ℝ)^(1/2:ℝ))^n*sqrt ((n:ℝ)+1) =
        A*(2*S*sqrt (T:ℝ)*((1/2:ℝ)^(1/2:ℝ))^n*sqrt ((n:ℝ)+1)) by ring]
      exact mul_le_mul_of_nonneg_right hA (by positivity)
    refine (measure_mono (t := {f : BrownianBridgeFamily (d+1) | 2*((d+1:ℕ):ℝ)*w <
        |f i (r.val*U+U/2)-(f i (r.val*U)+f i (((r.val+1:ℕ):ℝ≥0)*U))/2|}) ?_).trans
      (hLift.trans ?_)
    · intro f hf
      have hh := hLE.trans_lt (show _ < |dyadicMidpointChordDefect (F f) n j| from hf)
      simpa only [F,dyadicMidpointChordDefect_airyBridgeCenteredUnit,
        ContinuousMap.restrict_apply,h₀,h₁,hmid,mem_ofPred_eq] using hh
    · have he : -(w^2)/(2*(sqrt 2)^2*(U:ℝ)) = -c*b^2*((n:ℝ)+1) := by
        rw [show -c*b^2 = -(c*b^2) by ring,hcb,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
        unfold w
        rw [mul_pow,mul_pow,sq_sqrt (NNReal.coe_nonneg U),sq_sqrt (by positivity : (0:ℝ) ≤ (n:ℝ)+1)]
        field_simp; ring
      rw [he,← ENNReal.ofReal_natCast,show (4:ℝ≥0∞) = ENNReal.ofReal (4:ℝ) by norm_num,
        ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_comm (4:ℝ) A,mul_assoc A]
      exact mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ 4*exp (-c*b^2*((n:ℝ)+1)))
  have h := hChain μ F (fun f ↦ continuous_airyBridgeCenteredUnit T _) (fun f ↦
    airyBridgeCenteredUnit_endpoints T _) (4*A) c b (by positivity) hc hb hLog hTail
  have he : 2*(4*A)*exp (-c*b^2) = 8*A*exp (-(S^2)/4) := by
    rw [show -c*b^2 = -(c*b^2) by ring,hcb]
    ring
  rw [he] at h
  change μ {f | ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1,
    (2*C*A*S*sqrt (T:ℝ))*sqrt (dist s t*(1-log (dist s t))) <
      dist (F f s) (F f t)} ≤ _
  rwa [show 2*C*A*S*sqrt (T:ℝ) = C*b by unfold b; ring]

end HalfSpaceKPZ.Polymer
