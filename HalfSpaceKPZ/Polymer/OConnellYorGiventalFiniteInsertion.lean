module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankGenerator
public import HalfSpaceKPZ.Polymer.OConnellYorPitmanInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Deterministic adjacent-rank insertion from finite initial rows -/

noncomputable section
public section

open MeasureTheory Real Set
open scoped Interval

namespace HalfSpaceKPZ.Polymer

private def finiteInsertionIntegral (c y : C(ℝ,ℝ)) (t : ℝ) : ℝ := ∫ s in 0..t, exp (y s-c s)

private theorem hasDerivAt_finiteInsertionIntegral (c y : C(ℝ,ℝ)) (t : ℝ) :
    HasDerivAt (finiteInsertionIntegral c y) (exp (y t-c t)) t := by
  have hc : Continuous (fun s ↦ exp (y s-c s)) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem continuous_finiteInsertionIntegral (c y : C(ℝ,ℝ)) : Continuous (finiteInsertionIntegral c y) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_finiteInsertionIntegral c y t).continuousAt

private theorem finiteInsertionIntegral_nonneg (c y : C(ℝ,ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ finiteInsertionIntegral c y t := intervalIntegral.integral_nonneg ht fun _ _ ↦ exp_nonneg _

def finiteInsertionCorrection (c y : C(ℝ,ℝ)) : C(ℝ,ℝ) :=
  ⟨fun t ↦ log (1+finiteInsertionIntegral c y (max 0 t)),
    (continuous_const.add ((continuous_finiteInsertionIntegral c y).comp
      (continuous_const.max continuous_id))).log fun _ ↦
        (add_pos_of_pos_of_nonneg zero_lt_one (finiteInsertionIntegral_nonneg c y (le_max_left _ _))).ne'⟩

theorem finiteInsertionCorrection_zero (c y : C(ℝ,ℝ)) : finiteInsertionCorrection c y 0 = 0 := by
  change log (1+finiteInsertionIntegral c y (max 0 0)) = 0
  simp only [max_self,finiteInsertionIntegral,intervalIntegral.integral_same,add_zero,log_one]

private theorem finiteInsertionCorrection_integral (c y : C(ℝ,ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    finiteInsertionCorrection c y t = ∫ s in 0..t, exp (y s-(c s+finiteInsertionCorrection c y s)) := by
  let F (s : ℝ) := log (1+finiteInsertionIntegral c y s)
  have hAgree (s : ℝ) (hs : 0 ≤ s) : finiteInsertionCorrection c y s = F s := by
    change log (1+finiteInsertionIntegral c y (max 0 s)) = _
    rw [max_eq_right hs]
  have hDeriv (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivAt F (exp (y s-(c s+finiteInsertionCorrection c y s))) s := by
    rw [uIcc_of_le ht] at hs
    have hP : 0 < 1+finiteInsertionIntegral c y s :=
      add_pos_of_pos_of_nonneg zero_lt_one (finiteInsertionIntegral_nonneg c y hs.1)
    rw [hAgree s hs.1,show y s-(c s+F s) = (y s-c s)-F s by ring,exp_sub]
    change HasDerivAt F (exp (y s-c s)/exp (log (1+finiteInsertionIntegral c y s))) s
    rw [exp_log hP]
    exact ((hasDerivAt_finiteInsertionIntegral c y s).const_add 1).log hP.ne'
  have hContinuous : Continuous (fun s ↦ exp (y s-(c s+finiteInsertionCorrection c y s))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv (hContinuous.intervalIntegrable _ _),hAgree t ht,
    ← hAgree 0 le_rfl,finiteInsertionCorrection_zero,sub_zero]

@[expose] def finiteInsertionDriver (x : ℝ) (w : C(ℝ,ℝ)) : C(ℝ,ℝ) :=
  ContinuousMap.const ℝ (x-w 0)+w

theorem finiteInsertionDriver_apply (x : ℝ) (w : C(ℝ,ℝ)) (t : ℝ) :
    finiteInsertionDriver x w t = x+w t-w 0 := by
  change (x-w 0)+w t = _
  ring

theorem finiteInsertionCorrection_apply (c y : C(ℝ,ℝ)) (t : ℝ) :
    finiteInsertionCorrection c y t = log (1+∫ s in 0..max 0 t, exp (y s-c s)) := by
  simp only [finiteInsertionCorrection,finiteInsertionIntegral,ContinuousMap.coe_mk]

private theorem continuous_finiteInsertionCorrection :
    Continuous (fun p : C(ℝ,ℝ) × C(ℝ,ℝ) ↦ finiteInsertionCorrection p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let G (p : C(ℝ,ℝ) × C(ℝ,ℝ)) (t : ℝ) := exp (p.2 t-p.1 t)
  have hG : Continuous (Function.uncurry G) := by
    unfold G Function.uncurry
    fun_prop
  have hI : Continuous (fun p : (C(ℝ,ℝ) × C(ℝ,ℝ)) × ℝ ↦
      finiteInsertionIntegral p.1.1 p.1.2 (max 0 p.2)) := by
    have hP := intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume) (a₀ := 0) hG
    exact hP.comp (continuous_fst.prodMk (continuous_const.max continuous_snd))
  exact (continuous_const.add hI).log fun p ↦ (add_pos_of_pos_of_nonneg zero_lt_one
    (finiteInsertionIntegral_nonneg p.1.1 p.1.2 (le_max_left _ _))).ne'

private theorem continuous_finiteInsertionDriver :
    Continuous (fun p : ℝ × C(ℝ,ℝ) ↦ finiteInsertionDriver p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (ℝ × C(ℝ,ℝ)) × ℝ ↦ (p.1.1-p.1.2 0)+p.1.2 p.2)
  fun_prop

/-- Insert a fresh path into a lower row and use the prescribed upper
row as initial state. The finite-variation correction of each entry
is passed to the next driver with opposite sign. -/
def oyGiventalFiniteInsertion : (n : ℕ) → (Fin (n+1) → ℝ) → (Fin n → C(ℝ,ℝ)) →
    C(ℝ,ℝ) → (Fin (n+1) → C(ℝ,ℝ))
  | 0, x, _, w => fun i ↦ finiteInsertionDriver (x i) w
  | n+1, x, y, w =>
    let d := finiteInsertionDriver (x 0) w
    let c := finiteInsertionCorrection d (y 0)
    Fin.cons (α := fun _ ↦ C(ℝ,ℝ)) (d+c)
      (oyGiventalFiniteInsertion n (Fin.tail x) (Fin.tail y) (y 0-c))

theorem oyGiventalFiniteInsertion_apply_zero (x : Fin 1 → ℝ) (y : Fin 0 → C(ℝ,ℝ))
    (w : C(ℝ,ℝ)) (i : Fin 1) (t : ℝ) :
    oyGiventalFiniteInsertion 0 x y w i t = finiteInsertionDriver (x i) w t := by
  rw [oyGiventalFiniteInsertion]

theorem oyGiventalFiniteInsertion_apply_head (n : ℕ) (x : Fin (n+2) → ℝ)
    (y : Fin (n+1) → C(ℝ,ℝ)) (w : C(ℝ,ℝ)) (t : ℝ) :
    oyGiventalFiniteInsertion (n+1) x y w 0 t = finiteInsertionDriver (x 0) w t+
      finiteInsertionCorrection (finiteInsertionDriver (x 0) w) (y 0) t := by
  rw [oyGiventalFiniteInsertion]
  rfl

theorem oyGiventalFiniteInsertion_apply_tail (n : ℕ) (x : Fin (n+2) → ℝ)
    (y : Fin (n+1) → C(ℝ,ℝ)) (w : C(ℝ,ℝ)) (j : Fin (n+1)) (t : ℝ) :
    oyGiventalFiniteInsertion (n+1) x y w j.succ t = oyGiventalFiniteInsertion n (Fin.tail x) (Fin.tail y)
      (y 0-finiteInsertionCorrection (finiteInsertionDriver (x 0) w) (y 0)) j t := by
  rw [oyGiventalFiniteInsertion]
  rfl

/-- Only the lower inputs and the entering increments through time `a`
enter the insertion through time `a`. -/
theorem oyGiventalFiniteInsertion_eq_of_inputs (n : ℕ) (x : Fin (n+1) → ℝ)
    (y z : Fin n → C(ℝ,ℝ)) (w v : C(ℝ,ℝ)) {a : ℝ}
    (hy : ∀ i, Set.EqOn (y i) (z i) (Icc 0 a))
    (hw : ∀ s ∈ Icc 0 a, w s-w 0 = v s-v 0) (t : ℝ) (ht : t ∈ Icc 0 a) (i : Fin (n+1)) :
    oyGiventalFiniteInsertion n x y w i t = oyGiventalFiniteInsertion n x z v i t := by
  induction n generalizing w v with
  | zero =>
    rw [oyGiventalFiniteInsertion,oyGiventalFiniteInsertion,finiteInsertionDriver_apply,finiteInsertionDriver_apply]
    linarith [hw t ht]
  | succ n ih =>
    let d := finiteInsertionDriver (x 0) w
    let e := finiteInsertionDriver (x 0) v
    let c := finiteInsertionCorrection d (y 0)
    let f := finiteInsertionCorrection e (z 0)
    have hD : Set.EqOn d e (Icc 0 a) := by
      intro s hs
      rw [finiteInsertionDriver_apply,finiteInsertionDriver_apply]
      linarith [hw s hs]
    have hC : Set.EqOn c f (Icc 0 a) := by
      intro s hs
      change log (1+(∫ u in 0..max 0 s, exp (y 0 u-d u))) = log (1+(∫ u in 0..max 0 s, exp (z 0 u-e u)))
      rw [max_eq_right hs.1]
      congr 2
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hs.1] at hu
      have hu' : u ∈ Icc (0:ℝ) a := ⟨hu.1,hu.2.trans hs.2⟩
      change exp (y 0 u-d u) = exp (z 0 u-e u)
      rw [hy 0 hu',hD hu']
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change d t+c t = e t+f t
      rw [hD ht,hC ht]
    · change oyGiventalFiniteInsertion n (Fin.tail x) (Fin.tail y) (y 0-c) j t =
        oyGiventalFiniteInsertion n (Fin.tail x) (Fin.tail z) (z 0-f) j t
      apply ih
      · exact fun i ↦ hy i.succ
      · intro s hs
        have hz : (0:ℝ) ∈ Icc 0 a := ⟨le_rfl,hs.1.trans hs.2⟩
        change y 0 s-c s-(y 0 0-c 0) = z 0 s-f s-(z 0 0-f 0)
        rw [hy 0 hs,hy 0 hz,hC hs,hC hz]

theorem continuous_oyGiventalFiniteInsertion (n : ℕ) :
    Continuous (fun p : (Fin (n+1) → ℝ) × (Fin n → C(ℝ,ℝ)) × C(ℝ,ℝ) ↦
      oyGiventalFiniteInsertion n p.1 p.2.1 p.2.2) := by
  induction n with
  | zero =>
    apply continuous_pi
    intro i
    have h : Continuous (fun p : (Fin 1 → ℝ) × (Fin 0 → C(ℝ,ℝ)) × C(ℝ,ℝ) ↦
        (p.1 i,p.2.2)) := by fun_prop
    exact continuous_finiteInsertionDriver.comp h
  | succ n ih =>
    let D := (Fin (n+2) → ℝ) × (Fin (n+1) → C(ℝ,ℝ)) × C(ℝ,ℝ)
    let d (p : D) := finiteInsertionDriver (p.1 0) p.2.2
    let c (p : D) := finiteInsertionCorrection (d p) (p.2.1 0)
    have hD : Continuous (fun p : D ↦ (p.1 0,p.2.2)) := by dsimp [D]; fun_prop
    have hY : Continuous (fun p : D ↦ p.2.1 0) := by dsimp [D]; fun_prop
    have hd : Continuous d := continuous_finiteInsertionDriver.comp hD
    have hc : Continuous c := continuous_finiteInsertionCorrection.comp (hd.prodMk hY)
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change Continuous (fun p : D ↦ d p+c p)
      exact hd.add hc
    · let Q (p : D) := (Fin.tail p.1,Fin.tail p.2.1,p.2.1 0-c p)
      have hQ : Continuous Q := by
        dsimp only [Q,Fin.tail,D]
        exact (continuous_pi fun _ ↦ by fun_prop).prodMk
          ((continuous_pi fun _ ↦ by fun_prop).prodMk (hY.sub hc))
      change Continuous (fun p : D ↦ oyGiventalFiniteInsertion n (Q p).1 (Q p).2.1 (Q p).2.2 j)
      exact ((continuous_apply j).comp ih).comp hQ

/-- The finite insertion has exactly the prescribed starting row. -/
theorem oyGiventalFiniteInsertion_zero (n : ℕ) (x : Fin (n+1) → ℝ)
    (y : Fin n → C(ℝ,ℝ)) (w : C(ℝ,ℝ)) (i : Fin (n+1)) :
    oyGiventalFiniteInsertion n x y w i 0 = x i := by
  induction n generalizing w with
  | zero =>
    rw [oyGiventalFiniteInsertion,finiteInsertionDriver_apply,add_sub_cancel_right]
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [oyGiventalFiniteInsertion,Fin.cons_zero,add_apply,finiteInsertionCorrection_zero,
        add_zero,finiteInsertionDriver_apply,add_sub_cancel_right]
    · simp only [oyGiventalFiniteInsertion,Fin.cons_succ,ih,Fin.tail]

/-- At width two, the insertion adds and subtracts the same explicit
logarithmic correction to the two Brownian increments. -/
theorem oyGiventalFiniteInsertion_rankTwo {t : ℝ} (ht : 0 ≤ t) (x : Fin 2 → ℝ)
    (y : Fin 1 → C(ℝ,ℝ)) (w : C(ℝ,ℝ)) :
    let L := log (1+∫ s in 0..t, exp (y 0 s-(x 0+w s-w 0)))
    oyGiventalFiniteInsertion 1 x y w 0 t = x 0+w t-w 0+L ∧
      oyGiventalFiniteInsertion 1 x y w 1 t = x 1+y 0 t-y 0 0-L := by
  let d := finiteInsertionDriver (x 0) w
  let c := finiteInsertionCorrection d (y 0)
  intro L
  have hC : c t = L := by
    change log (1+finiteInsertionIntegral d (y 0) (max 0 t)) = _
    rw [max_eq_right ht]
    simp only [finiteInsertionIntegral,d,finiteInsertionDriver_apply,L]
  constructor
  · change d t+c t = _
    rw [hC,finiteInsertionDriver_apply]
  · change finiteInsertionDriver (x 1) (y 0-c) t = _
    rw [finiteInsertionDriver_apply]
    have hC₀ : c 0 = 0 := finiteInsertionCorrection_zero _ _
    simp only [sub_apply,hC₀,sub_zero,hC]
    ring

/-- The three output paths are obtained by two consecutive adjacent
insertion corrections. -/
theorem oyGiventalFiniteInsertion_rankThree_paths (x : Fin 3 → ℝ)
    (y : Fin 2 → C(ℝ,ℝ)) (w : C(ℝ,ℝ)) :
    let W := oyGiventalFiniteInsertion 2 x y w
    let d := finiteInsertionDriver (x 0) w
    let L₁ := finiteInsertionCorrection d (y 0)
    let U₂ := finiteInsertionDriver (x 1) (y 0-L₁)
    let L₂ := finiteInsertionCorrection U₂ (y 1)
    W 0 = d+L₁ ∧ W 1 = U₂+L₂ ∧ W 2 = finiteInsertionDriver (x 2) (y 1-L₂) := by
  exact ⟨rfl,rfl,rfl⟩

/-- The exact all-rank path equation of finite-start geometric
insertion. The Brownian noise from the lower row is shared with the
upper row shifted one coordinate to the right. -/
theorem oyGiventalFiniteInsertion_path_eq (n : ℕ) (x : Fin (n+1) → ℝ)
    (y : Fin n → C(ℝ,ℝ)) (w : C(ℝ,ℝ)) {t : ℝ} (ht : 0 ≤ t) (i : Fin (n+1)) :
    let W := oyGiventalFiniteInsertion n x y w
    let R (j : Fin n) := ∫ s in 0..t, oyGiventalEdgeA (fun k ↦ W k s) (fun k ↦ y k s) j
    let v := Fin.cons (α := fun _ ↦ C(ℝ,ℝ)) w y
    W i t = x i+(v i t-v i 0)+Fin.snoc (α := fun _ ↦ ℝ) R 0 i-Fin.cons (α := fun _ ↦ ℝ) 0 R i := by
  induction n generalizing w with
  | zero =>
    have hi : i = (0:Fin 1) := Fin.eq_zero i
    subst i
    have hLast : (0 : Fin 1) = Fin.last 0 := rfl
    dsimp only [oyGiventalFiniteInsertion]
    rw [Fin.cons_zero,Fin.cons_zero,hLast,Fin.snoc_last,finiteInsertionDriver_apply]
    ring
  | succ n ih =>
    let d := finiteInsertionDriver (x 0) w
    let c := finiteInsertionCorrection d (y 0)
    let U := oyGiventalFiniteInsertion n (Fin.tail x) (Fin.tail y) (y 0-c)
    let W := oyGiventalFiniteInsertion (n+1) x y w
    let R (j : Fin (n+1)) := ∫ s in 0..t, oyGiventalEdgeA (fun k ↦ W k s) (fun k ↦ y k s) j
    let Ru (j : Fin n) := ∫ s in 0..t, oyGiventalEdgeA (fun k ↦ U k s) (fun k ↦ (Fin.tail y) k s) j
    have hW₀ : W 0 = d+c := rfl
    have hW (j : Fin (n+1)) : W j.succ = U j := rfl
    have hR₀ : R 0 = c t := by
      unfold R oyGiventalEdgeA
      simp only [Fin.castSucc_zero,hW₀,add_apply]
      exact (finiteInsertionCorrection_integral d (y 0) ht).symm
    have hRs (j : Fin n) : R j.succ = Ru j := by
      unfold R Ru oyGiventalEdgeA
      apply intervalIntegral.integral_congr
      intro s _
      change exp (y j.succ s-W j.succ.castSucc s) = exp (y j.succ s-U j.castSucc s)
      rw [Fin.castSucc_succ,hW]
    have hR : R = Fin.cons (α := fun _ ↦ ℝ) (c t) Ru :=
      funext fun j ↦ Fin.cases hR₀ (fun k ↦ hRs k) j
    have hSnoc : Fin.snoc (α := fun _ ↦ ℝ) R 0 = Fin.cons (c t) (Fin.snoc (α := fun _ ↦ ℝ) Ru 0) := by
      rw [hR,Fin.cons_snoc_eq_snoc_cons]
    let v := Fin.cons (α := fun _ ↦ C(ℝ,ℝ)) w y
    change W i t = x i+(v i t-v i 0)+Fin.snoc (α := fun _ ↦ ℝ) R 0 i-Fin.cons (α := fun _ ↦ ℝ) 0 R i
    rw [hSnoc]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [v,Fin.cons_zero,hW₀,add_apply]
      rw [show d t = x 0+w t-w 0 from finiteInsertionDriver_apply _ _ _]
      ring
    · rw [hW,Fin.cons_succ,Fin.cons_succ, hR]
      have hj := ih (Fin.tail x) (Fin.tail y) (y 0-c) j
      change U j t = x j.succ+
        (Fin.cons (α := fun _ ↦ C(ℝ,ℝ)) (y 0-c) (Fin.tail y) j t-
          Fin.cons (α := fun _ ↦ C(ℝ,ℝ)) (y 0-c) (Fin.tail y) j 0)+
          Fin.snoc (α := fun _ ↦ ℝ) Ru 0 j-Fin.cons (α := fun _ ↦ ℝ) 0 Ru j at hj
      rw [hj]
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · simp only [v,Fin.cons_zero,Fin.cons_succ,sub_apply]
        rw [show c 0 = 0 from finiteInsertionCorrection_zero _ _]
        ring
      · simp only [v,Fin.tail,Fin.cons_succ]

/-- The adjacent-rank path equation determines the finite-start
output on the nonnegative half-line. -/
theorem oyGiventalFiniteInsertion_unique (n : ℕ) (x : Fin (n+1) → ℝ)
    (y : Fin n → C(ℝ,ℝ)) (w : C(ℝ,ℝ)) (W : Fin (n+1) → C(ℝ,ℝ))
    (h : ∀ (t : ℝ), 0 ≤ t → ∀ i : Fin (n+1),
      let R (j : Fin n) := ∫ s in 0..t, oyGiventalEdgeA (fun k ↦ W k s) (fun k ↦ y k s) j
      let v := Fin.cons (α := fun _ ↦ C(ℝ,ℝ)) w y
      W i t = x i+(v i t-v i 0)+Fin.snoc (α := fun _ ↦ ℝ) R 0 i-Fin.cons (α := fun _ ↦ ℝ) 0 R i)
    (t : ℝ) (ht : 0 ≤ t) (i : Fin (n+1)) : W i t = oyGiventalFiniteInsertion n x y w i t := by
  induction n generalizing w with
  | zero =>
    have hi : i = (0:Fin 1) := Fin.eq_zero i
    subst i
    have h₀ := h t ht 0
    have hLast : (0:Fin 1) = Fin.last 0 := rfl
    simp only [Fin.cons_zero] at h₀
    rw [hLast,Fin.snoc_last] at h₀
    rw [← hLast] at h₀
    rw [oyGiventalFiniteInsertion,finiteInsertionDriver_apply]
    linarith
  | succ n ih =>
    let d := finiteInsertionDriver (x 0) w
    let c := finiteInsertionCorrection d (y 0)
    let A (u : ℝ) := finiteInsertionIntegral (W 0) (y 0) u
    have hHead (u : ℝ) (hu : 0 ≤ u) : W 0 u = d u+A u := by
      have h₀ := h u hu 0
      simp only [← Fin.castSucc_zero (n := n+1),Fin.snoc_castSucc] at h₀
      change W 0 u = x 0+(w u-w 0)+ A u-0 at h₀
      rw [show d u = x 0+w u-w 0 from finiteInsertionDriver_apply _ _ _]
      linarith
    have hCorr (u : ℝ) (hu : 0 ≤ u) : A u = c u := by
      have hD (s : ℝ) (hs : s ∈ uIcc 0 u) : HasDerivAt (fun q ↦ exp (A q)) (exp (y 0 s-d s)) s := by
        rw [uIcc_of_le hu] at hs
        have h' := (hasDerivAt_finiteInsertionIntegral (W 0) (y 0) s).exp
        change HasDerivAt (fun q ↦ exp (A q)) (exp (A s)*exp (y 0 s-W 0 s)) s at h'
        rw [hHead s hs.1,← exp_add,show A s+(y 0 s-(d s+A s)) = y 0 s-d s by ring] at h'
        exact h'
      have hC : Continuous (fun s ↦ exp (y 0 s-d s)) := by fun_prop
      have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt hD (hC.intervalIntegrable _ _)
      have hA₀ : A 0 = 0 := intervalIntegral.integral_same
      change finiteInsertionIntegral d (y 0) u = exp (A u)-exp (A 0) at hInt
      rw [hA₀,exp_zero] at hInt
      change A u = log (1+finiteInsertionIntegral d (y 0) (max 0 u))
      rw [max_eq_right hu,show 1+finiteInsertionIntegral d (y 0) u = exp (A u) by linarith,log_exp]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change W 0 t = d t+c t
      rw [hHead t ht,hCorr t ht]
    · let V := Fin.tail W
      let y' := Fin.tail y
      let w' := y 0-c
      have hTail (u : ℝ) (hu : 0 ≤ u) (j : Fin (n+1)) :
          let S (k : Fin n) := ∫ s in 0..u, oyGiventalEdgeA (fun ℓ ↦ V ℓ s) (fun ℓ ↦ y' ℓ s) k
          let z := Fin.cons (α := fun _ ↦ C(ℝ,ℝ)) w' y'
          V j u = (Fin.tail x) j+(z j u-z j 0)+
            Fin.snoc (α := fun _ ↦ ℝ) S 0 j-Fin.cons (α := fun _ ↦ ℝ) 0 S j := by
        let R (k : Fin (n+1)) := ∫ s in 0..u, oyGiventalEdgeA (fun ℓ ↦ W ℓ s) (fun ℓ ↦ y ℓ s) k
        let S (k : Fin n) := ∫ s in 0..u, oyGiventalEdgeA (fun ℓ ↦ V ℓ s) (fun ℓ ↦ y' ℓ s) k
        have hR₀ : R 0 = c u := by
          change A u = c u
          exact hCorr u hu
        have hRs (k : Fin n) : R k.succ = S k := by
          unfold R S oyGiventalEdgeA V y' Fin.tail
          apply intervalIntegral.integral_congr
          intro s _
          change exp (y k.succ s-W k.succ.castSucc s) = exp (y k.succ s-W k.castSucc.succ s)
          rw [Fin.castSucc_succ]
        have hR : R = Fin.cons (α := fun _ ↦ ℝ) (c u) S :=
          funext fun k ↦ Fin.cases hR₀ (fun ℓ ↦ hRs ℓ) k
        have hSnoc : Fin.snoc (α := fun _ ↦ ℝ) R 0 = Fin.cons (c u) (Fin.snoc (α := fun _ ↦ ℝ) S 0) := by
          rw [hR,Fin.cons_snoc_eq_snoc_cons]
        have hj := h u hu j.succ
        change V j u = x j.succ+(y j u-y j 0)+
          Fin.snoc (α := fun _ ↦ ℝ) R 0 j.succ-Fin.cons (α := fun _ ↦ ℝ) 0 R j.succ at hj
        rw [hSnoc,Fin.cons_succ,Fin.cons_succ,hR] at hj
        let z := Fin.cons (α := fun _ ↦ C(ℝ,ℝ)) w' y'
        change V j u = (Fin.tail x) j+(z j u-z j 0)+
          Fin.snoc (α := fun _ ↦ ℝ) S 0 j-Fin.cons (α := fun _ ↦ ℝ) 0 S j
        rw [hj]
        refine Fin.cases ?_ (fun k ↦ ?_) j
        · simp only [z,w',Fin.cons_zero,sub_apply,Fin.tail]
          rw [show c 0 = 0 from finiteInsertionCorrection_zero _ _]
          ring
        · simp only [z,y',Fin.cons_succ,Fin.tail]
      change V j t = oyGiventalFiniteInsertion n (Fin.tail x) y' w' j t
      exact ih (Fin.tail x) y' w' V hTail j

end HalfSpaceKPZ.Polymer
