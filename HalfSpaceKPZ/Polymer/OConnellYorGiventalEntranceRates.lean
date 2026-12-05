module

public import HalfSpaceKPZ.Polymer.OConnellYorRankedGiventalRates
public import HalfSpaceKPZ.Polymer.OConnellYorRankedTemperature
import Mathlib.Analysis.Calculus.MeanValue

/-! # Zero entrance and causal geometric insertion of the actual rows -/

noncomputable section
public section

open MeasureTheory Real Set Filter
open scoped Topology ENNReal Interval

namespace HalfSpaceKPZ.Polymer

private theorem continuous_oyScaledLines_time (f : ℕ → C(ℝ,ℝ)) :
    Continuous (fun t : ℝ ↦ oyScaledLines 1 t f) := by
  apply continuous_pi
  intro j
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ℝ × ℝ ↦ 1*f j (p.1*p.2))
  fun_prop

private theorem continuous_oyScaledRankedPartition_time (n m : ℕ) (f : ℕ → C(ℝ,ℝ))
    (hm : m ≤ n+1) : Continuous (fun t : ℝ ↦ oyRankedPartition n m 1 (oyScaledLines 1 t f) 1) := by
  let u : Ioi (0:ℝ) := ⟨1,zero_lt_one⟩
  exact (continuous_oyRankedPartition n m hm 1).comp
    ((continuous_oyScaledLines_time f).prodMk (continuous_const (y := u)))

/-- The initial value of every insertion primitive of the actual
narrow-wedge shape is zero. The dilation degrees differ by the
positive number of columns still to be crossed. -/
theorem tendsto_oyRankedGiventalPrimitive_zero (n : ℕ) (f : ℕ → C(ℝ,ℝ)) (h₀ : ∀ j, f j 0 = 0)
    (i : Fin (n+1)) : Tendsto (oyRankedGiventalPrimitive n f i) (𝓝[>] 0) (𝓝 0) := by
  let m := i.val
  let e := n+1-m
  let g (j : ℕ) := f (j+1)
  let A (t : ℝ) := oyRankedPartition (n+1) (m+1) 1 (oyScaledLines 1 t f) 1
  let B (t : ℝ) := oyRankedPartition n m 1 (oyScaledLines 1 t g) 1
  let D (t : ℝ) := B t*exp (f 0 t)
  have hm : m ≤ n := Nat.le_of_lt_succ i.isLt
  have he : e ≠ 0 := by dsimp [e]; omega
  have cA : Continuous A := continuous_oyScaledRankedPartition_time (n+1) (m+1) f (by omega)
  have cB : Continuous B := continuous_oyScaledRankedPartition_time n m g (by omega)
  have cD : Continuous D := cB.mul (continuous_exp.comp (f 0).continuous)
  have hD : D 0 ≠ 0 := (mul_pos (oyRankedPartition_pos n m 1 _ zero_lt_one) (exp_pos _)).ne'
  have hRatio (t : ℝ) (ht : 0 < t) : oyRankedGiventalPrimitive n f i t = t^e*(A t/D t) := by
    have hLog := log_oyRankedGiventalPrimitive_eq_partitionLogs n f h₀ i ht
    have hPos := oyRankedGiventalPrimitive_pos n f h₀ i ht
    have hU := oyRankedPartition_pos (n+1) (m+1) 1 f ht
    have hL := oyRankedPartition_pos n m 1 g ht
    change log (oyRankedGiventalPrimitive n f i t) =
      log (oyRankedPartition (n+1) (m+1) 1 f t)-log (oyRankedPartition n m 1 g t)-f 0 t at hLog
    have hEq := congrArg exp hLog
    rw [exp_log hPos,exp_sub,exp_sub,exp_log hU,exp_log hL] at hEq
    have h₁ := oyRankedPartition_dilation (n+1) (m+1) ht 1 f (t := 1) zero_le_one
    have h₂ := oyRankedPartition_dilation n m ht 1 g (t := 1) zero_le_one
    rw [mul_one,show (n+1)+1-(m+1) = e by dsimp [e]; omega] at h₁
    rw [mul_one,show n+1-m = e from rfl] at h₂
    change oyRankedPartition (n+1) (m+1) 1 f t = t^((m+1)*e)*A t at h₁
    change oyRankedPartition n m 1 g t = t^(m*e)*B t at h₂
    rw [hEq,h₁,h₂,Nat.add_mul,Nat.one_mul,pow_add]
    unfold D
    have hB : B t ≠ 0 := (oyRankedPartition_pos n m 1 _ zero_lt_one).ne'
    have hPower := (pow_pos ht (m*e)).ne'
    field_simp
  have hSmall : Tendsto (fun t : ℝ ↦ t^e*(A t/D t)) (𝓝 0) (𝓝 0) := by
    have hC : ContinuousAt (fun t : ℝ ↦ t^e*(A t/D t)) 0 :=
      (continuous_id.pow e).continuousAt.mul (cA.continuousAt.div cD.continuousAt hD)
    simpa only [zero_pow he,zero_mul] using hC.tendsto
  apply (hSmall.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hRatio t ht).symm

private theorem hasDerivAt_oyRankedGiventalPrimitive_raw (n : ℕ) (f : ℕ → C(ℝ,ℝ))
    (h₀ : ∀ j, f j 0 = 0) (i : Fin (n+1)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (oyRankedGiventalPrimitive n f i)
      (exp (oyRankedLogPartition n 1 (fun k ↦ f (k+1)) i t-
        oyRankedLogPartition (n+1) 1 f i.castSucc t)*oyRankedGiventalPrimitive n f i t) t := by
  have h := (hasDerivAt_log_oyRankedGiventalPrimitive n f h₀ i ht).exp
  change HasDerivAt (fun q ↦ exp (log (oyRankedGiventalPrimitive n f i q)))
    (exp (log (oyRankedGiventalPrimitive n f i t))*exp (oyRankedLogPartition n 1 (fun k ↦ f (k+1)) i t-
      oyRankedLogPartition (n+1) 1 f i.castSucc t)) t at h
  rw [exp_log (oyRankedGiventalPrimitive_pos n f h₀ i ht),mul_comm] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with q hq
  exact (exp_log (oyRankedGiventalPrimitive_pos n f h₀ i hq)).symm

/-- The entrance primitive at a coordinate is driven by the preceding
primitive and the specified observed input row. -/
theorem hasDerivAt_oyRankedGiventalPrimitive_entrance (n : ℕ) (f : ℕ → C(ℝ,ℝ))
    (h₀ : ∀ j, f j 0 = 0) (i : Fin (n+1)) {t : ℝ} (ht : 0 < t) :
    let y (j : Fin (n+1)) := oyRankedLogPartition n 1 (fun k ↦ f (k+1)) j t
    let z := Fin.cons (α := fun _ ↦ ℝ) (f 0 t) y
    let p := Fin.cons (α := fun _ ↦ ℝ) 1 (fun j ↦ oyRankedGiventalPrimitive n f j t)
    HasDerivAt (oyRankedGiventalPrimitive n f i) (exp (y i-z i.castSucc)*p i.castSucc) t := by
  let y (j : Fin (n+1)) := oyRankedLogPartition n 1 (fun k ↦ f (k+1)) j t
  let z := Fin.cons (α := fun _ ↦ ℝ) (f 0 t) y
  let p := Fin.cons (α := fun _ ↦ ℝ) 1 (fun j ↦ oyRankedGiventalPrimitive n f j t)
  let L (j : Fin (n+1)) := log (oyRankedGiventalPrimitive n f j t)
  have hX : oyRankedLogPartition (n+1) 1 f i.castSucc t =
      z i.castSucc+L i-Fin.cons (α := fun _ ↦ ℝ) 0 L i.castSucc := by
    simpa only [Fin.snoc_castSucc] using oyRankedLogPartition_eq_giventalInsertion n f h₀ ht i.castSucc
  have hP : exp (Fin.cons (α := fun _ ↦ ℝ) 0 L i.castSucc) = p i.castSucc := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change exp 0 = 1
      exact exp_zero
    · change exp (log (oyRankedGiventalPrimitive n f j.castSucc t)) = oyRankedGiventalPrimitive n f j.castSucc t
      rw [exp_log (oyRankedGiventalPrimitive_pos n f h₀ _ ht)]
  have h := hasDerivAt_oyRankedGiventalPrimitive_raw n f h₀ i ht
  change HasDerivAt _ (exp (y i-z i.castSucc)*p i.castSucc) t
  change HasDerivAt _ (exp (y i-oyRankedLogPartition (n+1) 1 f i.castSucc t)*
    oyRankedGiventalPrimitive n f i t) t at h
  rw [hX,show y i-(z i.castSucc+L i-Fin.cons (α := fun _ ↦ ℝ) 0 L i.castSucc) =
    (y i-z i.castSucc+Fin.cons (α := fun _ ↦ ℝ) 0 L i.castSucc)-L i by ring,
    exp_sub,exp_add,hP,show exp (L i) = oyRankedGiventalPrimitive n f i t from
      exp_log (oyRankedGiventalPrimitive_pos n f h₀ i ht),div_mul_cancel₀ _
        (oyRankedGiventalPrimitive_pos n f h₀ i ht).ne'] at h
  exact h

/-- Integrating the positive recursive rate from zero gives the
entrance primitive. This formula uses only the lower row and the fresh
driver on the interval being observed. -/
theorem oyRankedGiventalPrimitive_lintegral (n : ℕ) (f : ℕ → C(ℝ,ℝ))
    (h₀ : ∀ j, f j 0 = 0) (i : Fin (n+1)) {t : ℝ} (ht : 0 < t) :
    let y (s : ℝ) (j : Fin (n+1)) := oyRankedLogPartition n 1 (fun k ↦ f (k+1)) j s
    let z (s : ℝ) := Fin.cons (α := fun _ ↦ ℝ) (f 0 s) (y s)
    let p (s : ℝ) := Fin.cons (α := fun _ ↦ ℝ) 1 (fun j ↦ oyRankedGiventalPrimitive n f j s)
    ENNReal.ofReal (oyRankedGiventalPrimitive n f i t) =
      ∫⁻ s in Ioc 0 t, ENNReal.ofReal (exp (y s i-z s i.castSucc)*p s i.castSucc) := by
  let R := oyRankedGiventalPrimitive n f i
  let A (s : ℝ) := if 0 < s then R s else 0
  let y (s : ℝ) (j : Fin (n+1)) := oyRankedLogPartition n 1 (fun k ↦ f (k+1)) j s
  let z (s : ℝ) := Fin.cons (α := fun _ ↦ ℝ) (f 0 s) (y s)
  let p (s : ℝ) := Fin.cons (α := fun _ ↦ ℝ) 1 (fun j ↦ oyRankedGiventalPrimitive n f j s)
  let G (s : ℝ) := exp (y s i-z s i.castSucc)*p s i.castSucc
  have hA₀ : A 0 = 0 := by simp only [A,lt_self_iff_false,ite_false]
  have hA (s : ℝ) (hs : 0 < s) : A s = R s := ite_eq_left hs
  have hDeriv (s : ℝ) (hs : 0 < s) : HasDerivAt A (G s) s := by
    apply (hasDerivAt_oyRankedGiventalPrimitive_entrance n f h₀ i hs).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hs] with q hq
    exact hA q hq
  have hNN (s : ℝ) (hs : 0 < s) : 0 ≤ G s := by
    refine mul_nonneg (exp_pos _).le ?_
    dsimp only [p]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact zero_le_one
    · exact (oyRankedGiventalPrimitive_pos n f h₀ j.castSucc hs).le
  have hAt : ContinuousWithinAt A (Ici 0) 0 := by
    have hSet : Ioi (0:ℝ) ∪ {(0:ℝ)} = Ici 0 := by
      ext s
      simp only [mem_union,mem_Ioi,mem_singleton_iff,mem_Ici]
      exact ⟨fun h ↦ h.elim le_of_lt (fun e ↦ e.ge),fun h ↦ h.lt_or_eq.imp_right Eq.symm⟩
    have hRight : Tendsto A (𝓝[>] 0) (𝓝 (A 0)) := by
      rw [hA₀]
      apply (tendsto_oyRankedGiventalPrimitive_zero n f h₀ i).congr'
      filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with q hq
      exact (hA q hq).symm
    have hPoint : ContinuousWithinAt A ({0}:Set ℝ) 0 := continuousWithinAt_singleton
    rw [← hSet,continuousWithinAt_union]
    exact ⟨hRight,hPoint⟩
  have hCont : ContinuousOn A (Icc 0 t) := by
    intro q hq
    rcases hq.1.lt_or_eq with hp | hz
    · exact (hDeriv q hp).continuousAt.continuousWithinAt
    · subst q
      exact hAt.mono Icc_subset_Ici_self
  have hInt := intervalIntegral.integrableOn_deriv_of_nonneg hCont
    (fun q hq ↦ hDeriv q hq.1) (fun q hq ↦ hNN q hq.1)
  have hI : IntervalIntegrable G volume 0 t := ⟨hInt,by
    rw [Ioc_eq_empty (not_lt.mpr ht.le)]
    exact integrableOn_empty⟩
  have hCalc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hCont
    (fun q hq ↦ hDeriv q hq.1) hI
  rw [hA t ht,hA₀,sub_zero,intervalIntegral.integral_of_le ht.le] at hCalc
  have hAE : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] G :=
    (ae_restrict_mem measurableSet_Ioc).mono fun q hq ↦ hNN q hq.1
  change ENNReal.ofReal (R t) = ∫⁻ s in Ioc 0 t, ENNReal.ofReal (G s)
  rw [← hCalc,ofReal_integral_eq_lintegral_ofReal hInt hAE]

end HalfSpaceKPZ.Polymer
