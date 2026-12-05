module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalJumpMinorRates
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankGenerator
public import HalfSpaceKPZ.Polymer.OConnellYorRankedPaths

/-! # Exact Givental rates for actual O'Connell–Yor ranked rows -/

noncomputable section
public section

open MeasureTheory Real Set Finset
open scoped Interval

namespace HalfSpaceKPZ.Polymer

private theorem oyWeightedJumpKernel_congr_below (a b : ℕ) (g h : ℕ → C(ℝ,ℝ))
    (hh : ∀ i < b, g i = h i) (s t : ℝ) :
    oyWeightedJumpKernel g s a b t = oyWeightedJumpKernel h s a b t := by
  induction b generalizing t with
  | zero => rfl
  | succ b ih =>
    rw [oyWeightedJumpKernel,oyWeightedJumpKernel,hh b (Nat.lt_succ_self b)]
    simp_rw [ih (fun i hi ↦ hh i (hi.trans (Nat.lt_succ_self b)))]

private theorem oyGiventalJumpMinor_shiftedLineInput (n m e : ℕ) (f : ℕ → C(ℝ,ℝ))
    (h : e+m ≤ n+1) (t : ℝ) :
    oyGiventalJumpMinor (oyLineJumpWeight 1 (fun j ↦ f (j+1)) n) 0 m e t =
      oyGiventalJumpMinor (oyLineJumpWeight 1 f (n+1)) 0 m e t := by
  rw [oyGiventalJumpMinor_eq_det,oyGiventalJumpMinor_eq_det]
  apply congrArg Matrix.det
  ext i j
  simp only [Matrix.of_apply]
  apply oyWeightedJumpKernel_congr_below
  intro k hk
  ext u
  change exp (1*(f (n-k+1) u-f (n-(k+1)+1) u)) =
    exp (1*(f (n+1-k) u-f (n+1-(k+1)) u))
  have hj := j.isLt
  rw [show n-k+1 = n+1-k by omega,show n-(k+1)+1 = n+1-(k+1) by omega]

private theorem oyRankedPartition_eq_gaugedJumpMinor (L m : ℕ) (f : ℕ → C(ℝ,ℝ))
    (h₀ : ∀ i, f i 0 = 0) (hm : m ≤ L+1) (t : ℝ) :
    oyRankedPartition L m 1 f t =
      exp (∑ i : Fin m, f i.val t)*oyGiventalJumpMinor (oyLineJumpWeight 1 f L) 0 m (L+1-m) t := by
  let a := oyConsecutiveParticleConfiguration m 0
  let b := oyConsecutiveParticleConfiguration m (L+1-m)
  let g := oyLineJumpWeight 1 f L
  have hDet : oyGiventalJumpMinor g 0 m (L+1-m) t = oyNonintersectingJumpKernel g 0 a b t := by
    rw [oyGiventalJumpMinor_eq_det]
    simpa only [a,b,oyConsecutiveParticleConfiguration,Nat.zero_add] using
      det_oyWeightedJumpKernel_eq_nonintersecting g 0 a b t
  have hSum : (∑ i : Fin m, f (L-b.level i) t) = ∑ i : Fin m, f i.val t := by
    apply Fintype.sum_equiv Fin.revPerm
    intro i
    have hj := i.isLt
    have hi : L-b.level i = (i.rev).val := by
      change L-(L+1-m+i.val) = m-(i.val+1)
      omega
    rw [hi]
    rfl
  change oyNonintersectingLinePartition 1 f L a b 0 t = _
  rw [oyNonintersectingLinePartition,← hDet]
  simp only [h₀,mul_zero,exp_zero,Finset.prod_const_one,one_mul,← exp_sum,hSum]
  ac_rfl

/-- The finite-variation primitive attached to coordinate `i` when
inserting the final driver into the preceding OY row. -/
@[expose] def oyRankedGiventalPrimitive (n : ℕ) (f : ℕ → C(ℝ,ℝ)) (i : Fin (n+1)) (t : ℝ) : ℝ :=
  oyGiventalJumpMinor (oyLineJumpWeight 1 f (n+1)) 0 (i.val+1) (n-i.val+1) t /
    oyGiventalJumpMinor (oyLineJumpWeight 1 f (n+1)) 0 i.val (n-i.val+1) t

private theorem oyGiventalJumpMinor_pos_of_ranked (L m : ℕ) (f : ℕ → C(ℝ,ℝ))
    (h₀ : ∀ i, f i 0 = 0) (hm : m ≤ L+1) {t : ℝ} (ht : 0 < t) :
    0 < oyGiventalJumpMinor (oyLineJumpWeight 1 f L) 0 m (L+1-m) t := by
  have h := oyRankedPartition_pos L m 1 f ht
  rw [oyRankedPartition_eq_gaugedJumpMinor L m f h₀ hm t] at h
  exact pos_of_mul_pos_right h (exp_pos _).le

private theorem sum_driver_succ (f : ℕ → C(ℝ,ℝ)) (m : ℕ) (t : ℝ) :
    (∑ j : Fin (m+1), f j.val t) = (∑ j : Fin m, f j.val t)+f m t := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last]

theorem oyRankedGiventalPrimitive_pos (n : ℕ) (f : ℕ → C(ℝ,ℝ)) (h₀ : ∀ j, f j 0 = 0)
    (i : Fin (n+1)) {t : ℝ} (ht : 0 < t) : 0 < oyRankedGiventalPrimitive n f i t := by
  let m := i.val
  let e := n-m
  have hm : m ≤ n := Nat.le_of_lt_succ i.isLt
  have hA := oyGiventalJumpMinor_pos_of_ranked (n+1) (m+1) f h₀ (by omega) ht
  have hB := oyGiventalJumpMinor_pos_of_ranked n m (fun j ↦ f (j+1)) (fun j ↦ h₀ (j+1)) (by omega) ht
  rw [show (n+1)+1-(m+1) = e+1 by dsimp [e]; omega] at hA
  rw [show n+1-m = e+1 by dsimp [e]; omega,
    oyGiventalJumpMinor_shiftedLineInput n m (e+1) f (by dsimp [e]; omega) t] at hB
  exact div_pos hA hB

/-- Every actual ranked width has the logarithmic geometric insertion
rate determined by its own row and the preceding input row. -/
theorem hasDerivAt_log_oyRankedGiventalPrimitive (n : ℕ) (f : ℕ → C(ℝ,ℝ))
    (h₀ : ∀ j, f j 0 = 0) (i : Fin (n+1)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun q ↦ log (oyRankedGiventalPrimitive n f i q))
      (oyGiventalEdgeA (fun j ↦ oyRankedLogPartition (n+1) 1 f j t)
        (fun j ↦ oyRankedLogPartition n 1 (fun k ↦ f (k+1)) j t) i) t := by
  let m := i.val
  let e := n-m
  let g := oyLineJumpWeight 1 f (n+1)
  let a := oyGiventalJumpMinor g 0 (m+1) (e+1) t
  let b := oyGiventalJumpMinor g 0 m (e+1) t
  let c := oyGiventalJumpMinor g 0 (m+1) e t
  let d := oyGiventalJumpMinor g 0 m (e+2) t
  let f' (j : ℕ) := f (j+1)
  have hm : m ≤ n := Nat.le_of_lt_succ i.isLt
  have he₁ : (n+1)+1-(m+1) = e+1 := by dsimp [e]; omega
  have he₂ : (n+1)+1-m = e+2 := by dsimp [e]; omega
  have he₃ : n+1-m = e+1 := by dsimp [e]; omega
  have he₄ : n+1-(m+1) = e := by dsimp [e]; omega
  have hPosA : 0 < a := by
    have h := oyGiventalJumpMinor_pos_of_ranked (n+1) (m+1) f h₀ (by omega) ht
    rw [he₁] at h
    exact h
  have hPosB : 0 < b := by
    have h := oyGiventalJumpMinor_pos_of_ranked n m f' (fun j ↦ h₀ (j+1)) (by omega) ht
    rw [he₃,oyGiventalJumpMinor_shiftedLineInput n m (e+1) f (by dsimp [e]; omega) t] at h
    exact h
  have hPosC : 0 < c := by
    have h := oyGiventalJumpMinor_pos_of_ranked n (m+1) f' (fun j ↦ h₀ (j+1)) (by omega) ht
    rw [he₄,oyGiventalJumpMinor_shiftedLineInput n (m+1) e f (by dsimp [e]; omega) t] at h
    exact h
  have hPosD : 0 < d := by
    have h := oyGiventalJumpMinor_pos_of_ranked (n+1) m f h₀ (by omega) ht
    rw [he₂] at h
    exact h
  have hUpperA := oyRankedPartition_eq_gaugedJumpMinor (n+1) (m+1) f h₀ (by omega) t
  have hUpperD := oyRankedPartition_eq_gaugedJumpMinor (n+1) m f h₀ (by omega) t
  have hLowerB := oyRankedPartition_eq_gaugedJumpMinor n m f' (fun j ↦ h₀ (j+1)) (by omega) t
  have hLowerC := oyRankedPartition_eq_gaugedJumpMinor n (m+1) f' (fun j ↦ h₀ (j+1)) (by omega) t
  rw [he₁] at hUpperA
  rw [he₂] at hUpperD
  rw [he₃,oyGiventalJumpMinor_shiftedLineInput n m (e+1) f (by dsimp [e]; omega) t] at hLowerB
  rw [he₄,oyGiventalJumpMinor_shiftedLineInput n (m+1) e f (by dsimp [e]; omega) t] at hLowerC
  change oyRankedPartition (n+1) (m+1) 1 f t = exp (∑ j : Fin (m+1), f j.val t)*a at hUpperA
  change oyRankedPartition (n+1) m 1 f t = exp (∑ j : Fin m, f j.val t)*d at hUpperD
  change oyRankedPartition n m 1 f' t = exp (∑ j : Fin m, f' j.val t)*b at hLowerB
  change oyRankedPartition n (m+1) 1 f' t = exp (∑ j : Fin (m+1), f' j.val t)*c at hLowerC
  have hUpper : oyRankedLogPartition (n+1) 1 f i.castSucc t = f m t+log a-log d := by
    change log (oyRankedPartition (n+1) (m+1) 1 f t)-log (oyRankedPartition (n+1) m 1 f t) = _
    rw [hUpperA,hUpperD,log_mul (exp_pos _).ne' hPosA.ne',log_mul (exp_pos _).ne' hPosD.ne',
      log_exp,log_exp,sum_driver_succ]
    ring
  have hLower : oyRankedLogPartition n 1 f' i t = f' m t+log c-log b := by
    change log (oyRankedPartition n (m+1) 1 f' t)-log (oyRankedPartition n m 1 f' t) = _
    rw [hLowerC,hLowerB,log_mul (exp_pos _).ne' hPosC.ne',log_mul (exp_pos _).ne' hPosB.ne',
      log_exp,log_exp,sum_driver_succ]
    ring
  have hg : g e t = exp (f' m t-f m t) := by
    change exp (1*(f (n+1-e) t-f (n+1-(e+1)) t)) = _
    rw [one_mul,show n+1-e = m+1 by dsimp [e]; omega,show n+1-(e+1) = m by dsimp [e]; omega]
  have hDeriv := (hasDerivAt_oyGiventalJumpMinor_ratio_of_succ g 0 t m e hPosB.ne').log
    (div_pos hPosA hPosB).ne'
  change HasDerivAt (fun q ↦ log (oyGiventalJumpMinor g 0 (m+1) (e+1) q /
    oyGiventalJumpMinor g 0 m (e+1) q))
    (exp (oyRankedLogPartition n 1 f' i t-oyRankedLogPartition (n+1) 1 f i.castSucc t)) t
  change HasDerivAt _ (g e t*c*d/b^2/(a/b)) t at hDeriv
  convert hDeriv using 1
  rw [hUpper,hLower,show f' m t+log c-log b-(f m t+log a-log d) =
    (f' m t-f m t+log c+log d)-(log a+log b) by ring,
    exp_sub,exp_add,exp_add,exp_add,exp_log hPosA,exp_log hPosB,exp_log hPosC,exp_log hPosD,← hg]
  field_simp [hPosA.ne',hPosB.ne']

/-- The geometric insertion correction is the difference of the two
consecutive partition logarithms after removing the entering line. -/
theorem log_oyRankedGiventalPrimitive_eq_partitionLogs (n : ℕ) (f : ℕ → C(ℝ,ℝ))
    (h₀ : ∀ j, f j 0 = 0) (i : Fin (n+1)) {t : ℝ} (ht : 0 < t) :
    log (oyRankedGiventalPrimitive n f i t) =
      log (oyRankedPartition (n+1) (i.val+1) 1 f t)-
        log (oyRankedPartition n i.val 1 (fun j ↦ f (j+1)) t)-f 0 t := by
  let m := i.val
  let e := n-m
  let f' (j : ℕ) := f (j+1)
  let g := oyLineJumpWeight 1 f (n+1)
  let a := oyGiventalJumpMinor g 0 (m+1) (e+1) t
  let b := oyGiventalJumpMinor g 0 m (e+1) t
  have hm : m ≤ n := Nat.le_of_lt_succ i.isLt
  have hA : (n+1)+1-(m+1) = e+1 := by dsimp [e]; omega
  have hB : n+1-m = e+1 := by dsimp [e]; omega
  have hUpper := oyRankedPartition_eq_gaugedJumpMinor (n+1) (m+1) f h₀ (by omega) t
  have hLower := oyRankedPartition_eq_gaugedJumpMinor n m f' (fun j ↦ h₀ (j+1)) (by omega) t
  rw [hA] at hUpper
  rw [hB,oyGiventalJumpMinor_shiftedLineInput n m (e+1) f (by dsimp [e]; omega) t] at hLower
  change oyRankedPartition (n+1) (m+1) 1 f t = exp (∑ j : Fin (m+1), f j.val t)*a at hUpper
  change oyRankedPartition n m 1 f' t = exp (∑ j : Fin m, f' j.val t)*b at hLower
  have ha := oyRankedPartition_pos (n+1) (m+1) 1 f ht
  have hb := oyRankedPartition_pos n m 1 f' ht
  rw [hUpper] at ha
  rw [hLower] at hb
  have ha' : 0 < a := pos_of_mul_pos_right ha (exp_pos _).le
  have hb' : 0 < b := pos_of_mul_pos_right hb (exp_pos _).le
  change log (a/b) = log (oyRankedPartition (n+1) (m+1) 1 f t)-log (oyRankedPartition n m 1 f' t)-f 0 t
  rw [log_div ha'.ne' hb'.ne',hUpper,hLower,log_mul (exp_pos _).ne' ha'.ne',
    log_mul (exp_pos _).ne' hb'.ne',log_exp,log_exp,Fin.sum_univ_succ]
  change _ = f 0 t+(∑ j : Fin m, f' j.val t)+log a-((∑ j : Fin m, f' j.val t)+log b)-f 0 t
  ring

private theorem oyWeightedJumpKernel_diagonal (g : ℕ → C(ℝ,ℝ)) (s t : ℝ) (a : ℕ) :
    oyWeightedJumpKernel g s a a t = 1 := by
  cases a with
  | zero => rfl
  | succ a => simp only [oyWeightedJumpKernel,ite_true,
      oyWeightedJumpKernel_zero_of_lt _ _ _ (Nat.lt_succ_self a),mul_zero,intervalIntegral.integral_zero,add_zero]

theorem oyRankedPartition_full_eq_expSum (L : ℕ) (f : ℕ → C(ℝ,ℝ))
    (h₀ : ∀ j, f j 0 = 0) (t : ℝ) :
    oyRankedPartition L (L+1) 1 f t = exp (∑ j : Fin (L+1), f j.val t) := by
  rw [oyRankedPartition_eq_gaugedJumpMinor L (L+1) f h₀ le_rfl t,tsub_self,oyGiventalJumpMinor_eq_det]
  let M : Matrix (Fin (L+1)) (Fin (L+1)) ℝ := Matrix.of
    (fun i j ↦ oyWeightedJumpKernel (oyLineJumpWeight 1 f L) 0 i.val (0+j.val) t)
  have hUpper : M.IsUpperTriangular := by
    intro i j hij
    change oyWeightedJumpKernel _ _ i.val (0+j.val) _ = 0
    rw [Nat.zero_add]
    exact oyWeightedJumpKernel_zero_of_lt _ _ _ hij
  change exp (∑ j : Fin (L+1), f j.val t)*M.det = _
  rw [Matrix.det_of_isUpperTriangular hUpper]
  simp only [M,Matrix.of_apply,Nat.zero_add,oyWeightedJumpKernel_diagonal,Finset.prod_const_one,mul_one]

/-- The actual output row is the input row shifted right, with the
fresh driver first and with the two adjacent insertion corrections. -/
theorem oyRankedLogPartition_eq_giventalInsertion (n : ℕ) (f : ℕ → C(ℝ,ℝ))
    (h₀ : ∀ j, f j 0 = 0) {t : ℝ} (ht : 0 < t) (i : Fin (n+2)) :
    let ℓ (j : Fin (n+1)) := log (oyRankedGiventalPrimitive n f j t)
    let v := Fin.cons (α := fun _ ↦ ℝ) (f 0 t)
      (fun j ↦ oyRankedLogPartition n 1 (fun k ↦ f (k+1)) j t)
    oyRankedLogPartition (n+1) 1 f i t =
      v i+Fin.snoc (α := fun _ ↦ ℝ) ℓ 0 i-Fin.cons (α := fun _ ↦ ℝ) 0 ℓ i := by
  let ℓ (j : Fin (n+1)) := log (oyRankedGiventalPrimitive n f j t)
  let f' (k : ℕ) := f (k+1)
  let P (k : ℕ) := log (oyRankedPartition (n+1) k 1 f t)
  let Q (k : ℕ) := log (oyRankedPartition n k 1 f' t)
  have hℓ (j : Fin (n+1)) : ℓ j = P (j.val+1)-Q j.val-f 0 t :=
    log_oyRankedGiventalPrimitive_eq_partitionLogs n f h₀ j ht
  have h0 (L : ℕ) (u : ℕ → C(ℝ,ℝ)) (hu : ∀ i, u i 0 = 0) : log (oyRankedPartition L 0 1 u t) = 0 := by
    rw [oyRankedPartition_eq_gaugedJumpMinor L 0 u hu (by omega) t,Finset.univ_eq_empty,Finset.sum_empty,
      exp_zero,oyGiventalJumpMinor_zero,mul_one,log_one]
  have hFull : P (n+2)-Q (n+1) = f 0 t := by
    unfold P Q
    rw [oyRankedPartition_full_eq_expSum (n+1) f h₀,
      oyRankedPartition_full_eq_expSum n f' (fun j ↦ h₀ (j+1)),log_exp,log_exp,Fin.sum_univ_succ]
    change f 0 t+(∑ j : Fin (n+1), f' j.val t)-(∑ j : Fin (n+1), f' j.val t) = f 0 t
    ring
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hLast : Fin.last (n+1) = (Fin.last n).succ := (Fin.succ_last n).symm
    change P (n+2)-P (n+1) =
      Fin.cons (α := fun _ ↦ ℝ) (f 0 t) (fun j ↦ oyRankedLogPartition n 1 f' j t) (Fin.last (n+1))+
        Fin.snoc (α := fun _ ↦ ℝ) ℓ 0 (Fin.last (n+1))-
        Fin.cons (α := fun _ ↦ ℝ) 0 ℓ (Fin.last (n+1))
    rw [Fin.snoc_last,hLast,Fin.cons_succ,Fin.cons_succ,hℓ]
    change P (n+2)-P (n+1) = Q (n+1)-Q n+0-(P (n+1)-Q n-f 0 t)
    linarith
  · refine Fin.cases ?_ (fun k ↦ ?_) j
    · change P 1-P 0 = Fin.cons (α := fun _ ↦ ℝ) (f 0 t)
        (fun j ↦ oyRankedLogPartition n 1 f' j t) (0:Fin (n+1)).castSucc+
        Fin.snoc (α := fun _ ↦ ℝ) ℓ 0 (0:Fin (n+1)).castSucc-
        Fin.cons (α := fun _ ↦ ℝ) 0 ℓ (0:Fin (n+1)).castSucc
      rw [Fin.snoc_castSucc,Fin.castSucc_zero,Fin.cons_zero,Fin.cons_zero,hℓ]
      change P 1-log (oyRankedPartition (n+1) 0 1 f t) = f 0 t+
        (P 1-log (oyRankedPartition n 0 1 f' t)-f 0 t)-0
      rw [h0 (n+1) f h₀,h0 n f' (fun j ↦ h₀ (j+1))]
      ring
    · change P (k.val+1+1)-P (k.val+1) =
        Fin.cons (α := fun _ ↦ ℝ) (f 0 t) (fun j ↦ oyRankedLogPartition n 1 f' j t) k.succ.castSucc+
          Fin.snoc (α := fun _ ↦ ℝ) ℓ 0 k.succ.castSucc-
          Fin.cons (α := fun _ ↦ ℝ) 0 ℓ k.succ.castSucc
      rw [Fin.snoc_castSucc,Fin.castSucc_succ,Fin.cons_succ,Fin.cons_succ,hℓ,hℓ]
      change P (k.val+1+1)-P (k.val+1) = Q (k.val+1)-Q k.val+
        (P (k.val+1+1)-Q (k.val+1)-f 0 t)-(P (k.val+1)-Q k.val-f 0 t)
      ring

private theorem continuousOn_oyRankedLogPartition_time (n : ℕ) (f : ℕ → C(ℝ,ℝ)) (i : Fin (n+1)) :
    ContinuousOn (oyRankedLogPartition n 1 f i) (Ioi (0:ℝ)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_oyRankedLogPartition n 1 i).comp (continuous_const.prodMk continuous_id)

/-- On each positive-time interval, the actual OY rows satisfy the
finite-start geometric insertion equation driven by the preceding
row and the fresh Brownian input. -/
theorem oyRankedLogPartition_giventalPath_eq (n : ℕ) (f : ℕ → C(ℝ,ℝ))
    (h₀ : ∀ j, f j 0 = 0) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (i : Fin (n+2)) :
    let X (q : ℝ) (j : Fin (n+2)) := oyRankedLogPartition (n+1) 1 f j q
    let Y (q : ℝ) (j : Fin (n+1)) := oyRankedLogPartition n 1 (fun k ↦ f (k+1)) j q
    let v (q : ℝ) := Fin.cons (α := fun _ ↦ ℝ) (f 0 q) (Y q)
    let R (j : Fin (n+1)) := ∫ q in s..t, oyGiventalEdgeA (X q) (Y q) j
    X t i-X s i =
      v t i-v s i+Fin.snoc (α := fun _ ↦ ℝ) R 0 i-Fin.cons (α := fun _ ↦ ℝ) 0 R i := by
  let X (q : ℝ) (j : Fin (n+2)) := oyRankedLogPartition (n+1) 1 f j q
  let Y (q : ℝ) (j : Fin (n+1)) := oyRankedLogPartition n 1 (fun k ↦ f (k+1)) j q
  let v (q : ℝ) := Fin.cons (α := fun _ ↦ ℝ) (f 0 q) (Y q)
  let ℓ (q : ℝ) (j : Fin (n+1)) := log (oyRankedGiventalPrimitive n f j q)
  let R (j : Fin (n+1)) := ∫ q in s..t, oyGiventalEdgeA (X q) (Y q) j
  have hP : uIcc s t ⊆ Ioi (0:ℝ) := by
    rw [uIcc_of_le hst]
    exact fun _ h ↦ hs.trans_le h.1
  have hR (j : Fin (n+1)) : R j = ℓ t j-ℓ s j := by
    have hC : ContinuousOn (fun q ↦ oyGiventalEdgeA (X q) (Y q) j) (Ioi (0:ℝ)) := by
      unfold oyGiventalEdgeA
      exact continuous_exp.comp_continuousOn ((continuousOn_oyRankedLogPartition_time n _ j).sub
        (continuousOn_oyRankedLogPartition_time (n+1) f j.castSucc))
    have hD (u : ℝ) (hu : u ∈ uIcc s t) :
        HasDerivAt (fun q ↦ ℓ q j) (oyGiventalEdgeA (X u) (Y u) j) u :=
      hasDerivAt_log_oyRankedGiventalPrimitive n f h₀ j (hP hu)
    change (∫ q in s..t, oyGiventalEdgeA (X q) (Y q) j) = ℓ t j-ℓ s j
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hD (hC.mono hP).intervalIntegrable
  have hS : Fin.snoc (α := fun _ ↦ ℝ) (ℓ t) 0 i-Fin.snoc (α := fun _ ↦ ℝ) (ℓ s) 0 i =
      Fin.snoc (α := fun _ ↦ ℝ) R 0 i := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last,sub_zero]
    · simp only [Fin.snoc_castSucc,hR]
  have hC : Fin.cons (α := fun _ ↦ ℝ) 0 (ℓ t) i-Fin.cons (α := fun _ ↦ ℝ) 0 (ℓ s) i =
      Fin.cons (α := fun _ ↦ ℝ) 0 R i := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.cons_zero,sub_zero]
    · simp only [Fin.cons_succ,hR]
  have hX (u : ℝ) (hu : 0 < u) : X u i =
      v u i+Fin.snoc (α := fun _ ↦ ℝ) (ℓ u) 0 i-Fin.cons (α := fun _ ↦ ℝ) 0 (ℓ u) i :=
    oyRankedLogPartition_eq_giventalInsertion n f h₀ hu i
  change X t i-X s i = v t i-v s i+Fin.snoc (α := fun _ ↦ ℝ) R 0 i-Fin.cons (α := fun _ ↦ ℝ) 0 R i
  linarith [hX t (hs.trans_le hst),hX s hs]

end HalfSpaceKPZ.Polymer
