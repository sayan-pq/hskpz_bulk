module

public import HalfSpaceKPZ.Polymer.BrownianMelonTopIncrementTail
public import HalfSpaceKPZ.Polymer.BrownianMelonTerminalReflection
public import HalfSpaceKPZ.Polymer.HermiteBulkTopTail

/-! # An exponentially reliable diameter cap at every width -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- A one-time native melon row is the ascending stationary Hermite row
scaled by the square root of Brownian time. -/
theorem map_brownianMelonDriverLaw_timeRow_eq_ascending (n : ℕ) {T : ℝ≥0} (hT : 0 < T) :
    brownianMelonDriverLaw.map (brownianMelonDriverTimeRow n T) =
      (noncollidingOUStationaryLaw (n+1)).map
        (fun x i ↦ √(T:ℝ)*ascendingConfiguration x i) := by
  let V := Fin (n+1) → ℝ
  let v (_ : Fin 1) : ℝ := T
  let s (_ : Fin 1) : ℝ := log (T:ℝ)/2
  let W (p : ℕ → C(ℝ≥0,ℝ)) (_ : Fin 1) := brownianMelonDriverTimeRow n T p
  let E (f : C(Fin (n+1) × ℝ,ℝ)) (j : Fin 1) (i : Fin (n+1)) := f (i.rev,s j)
  let Z (f : C(Fin (n+1) × ℝ,ℝ)) (j : Fin 1) (i : Fin (n+1)) := √(T:ℝ)*E f j i
  let J (x : Fin 1 → V) := x 0
  let R (x : Fin 1 → V) (i : Fin (n+1)) := √(T:ℝ)*x 0 i
  let A (x : V) (_ : Fin 1) := ascendingConfiguration x
  let ν := noncollidingOUStationaryLaw (n+1)
  let φ := (hermitePhysicalPathLaw n).toMeasure
  let r (_ : ℕ) : Ioo (0:ℝ) 1 := ⟨1/2,by norm_num,by norm_num⟩
  have hv : StrictMono v := fun i j hij ↦ (hij.ne (Subsingleton.elim i j)).elim
  have hs : StrictMono s := fun i j hij ↦ (hij.ne (Subsingleton.elim i j)).elim
  have mW : Measurable W := Measurable.of_eval fun _ ↦ measurable_brownianMelonDriverTimeRow n T
  have mE : Measurable E := Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _
  have mZ : Measurable Z := Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦
    (ContinuousMap.measurable_eval _).const_mul _
  have mJ : Measurable J := measurable_pi_apply _
  have mR : Measurable R := Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp mJ).const_mul _
  have mA : Measurable A := Measurable.of_eval fun _ ↦ measurable_ascendingConfiguration
  have hRaw := brownianMelonDysonGridIdentity n 0 v hv (fun _ ↦ NNReal.coe_pos.mpr hT)
  have hPhysical := map_hermitePhysicalPathLaw_brownianGrid_eq_withDensity n v hv (fun _ ↦ NNReal.coe_pos.mpr hT)
  have h : brownianMelonDriverLaw.map W = φ.map Z := hRaw.trans hPhysical.symm
  have hPhysical' := map_hermitePhysicalPathLaw_orderedGrid_eq_withDensity n s hs
  have hChain := map_noncollidingOUChain_ascendingGrid_eq_withDensity (n := n+1) s r (fun i ↦ i.elim0)
  have hRead : (fun (ω : ℕ → V) (j : Fin 1) ↦ ascendingConfiguration (ω j.val)) =
      A ∘ (fun ω : ℕ → V ↦ ω 0) := by
    funext ω j
    rw [Subsingleton.elim j 0]
    rfl
  rw [hRead] at hChain
  have hLaw : φ.map E = (noncollidingOUChain (n+1) r).map (A ∘ fun ω ↦ ω 0) := by
    exact hPhysical'.trans hChain.symm
  rw [← Measure.map_map mA (measurable_pi_apply 0),noncollidingOUChain_map_eval] at hLaw
  change brownianMelonDriverLaw.map (J ∘ W) = ν.map (R ∘ A)
  rw [← Measure.map_map mJ mW, h, Measure.map_map mJ mZ]
  change φ.map (R ∘ E) = ν.map (R ∘ A)
  rw [← Measure.map_map mR mE,hLaw,Measure.map_map mR mA]

/-- The native top point at Brownian time `T` obeys the bulk Hermite
tail at cutoff `b` after dividing the height by `√T`. -/
theorem measure_brownianMelonDriver_top_far_le (n : ℕ) {T : ℝ≥0} (hT : 0 < T) (b : ℝ) :
    brownianMelonDriverLaw {p | √(T:ℝ)*b < brownianMelonDriverTimeRow n T p (Fin.last n)} ≤
      ENNReal.ofReal (exp (hermiteUpperRayCovariance (n+1) b).trace-1) := by
  let E : Set (Fin (n+1) → ℝ) := {x | √(T:ℝ)*b < x (Fin.last n)}
  have mE : MeasurableSet E := measurableSet_lt measurable_const (measurable_pi_apply _)
  let F (x : Fin (n+1) → ℝ) (i : Fin (n+1)) := √(T:ℝ)*ascendingConfiguration x i
  have mF : Measurable F := Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp measurable_ascendingConfiguration).const_mul _
  change brownianMelonDriverLaw (brownianMelonDriverTimeRow n T ⁻¹' E) ≤ _
  rw [← Measure.map_apply (measurable_brownianMelonDriverTimeRow n T) mE,
    map_brownianMelonDriverLaw_timeRow_eq_ascending n hT,Measure.map_apply mF mE]
  refine (measure_mono (t := {x : Fin (n+1) → ℝ | ∃ i, b < x i}) ?_).trans ?_
  · intro x hx
    change √(T:ℝ)*b < √(T:ℝ)*ascendingConfiguration x (Fin.last n) at hx
    have hu := lt_of_mul_lt_mul_left hx (sqrt_nonneg _)
    obtain ⟨σ,hσ⟩ := ascendingConfiguration_eq_permute x
    rw [hσ] at hu
    exact ⟨σ (Fin.last n),hu⟩
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (measureReal_noncollidingOUStationaryLaw_exists_above_le (n+1) b)

/-- The diameter cap failure is exponentially small in the width,
uniformly over positive Brownian time. -/
theorem exists_measure_brownianMelonDriver_diameter_far_le :
    ∃ L C : ℝ, 0 < L ∧ 0 < C ∧ ∀ (n : ℕ) {T : ℝ≥0}, 0 < T →
      brownianMelonDriverLaw {p | L*√(((n:ℝ)+1)*(T:ℝ)) <
        brownianMelonDriverTimeRow n T p (Fin.last n)-brownianMelonDriverTimeRow n T p 0} ≤
        ENNReal.ofReal (C*exp (-((n:ℝ)+1))) := by
  obtain ⟨C,c,hC,hc,hTrace⟩ := exists_hermiteUpperRayCovariance_trace_le_bulk_gaussian
  let L := 2*√(2/c)
  refine ⟨L,2*C*exp C,by unfold L; positivity,by positivity,?_⟩
  intro n T hT
  let b := √(2/c)*√((n:ℝ)+1)
  have hb : 0 ≤ b := by unfold b; positivity
  have hT' : 0 < (T:ℝ) := by exact_mod_cast hT
  have hWidth : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hB : L*√(((n:ℝ)+1)*(T:ℝ)) = 2*(√(T:ℝ)*b) := by
    rw [sqrt_mul hWidth.le]
    unfold L b
    ring
  have hX : ((n+1:ℕ):ℝ)-c*b^2 = -((n:ℝ)+1) := by
    rw [Nat.cast_add,Nat.cast_one]
    unfold b
    rw [mul_pow,sq_sqrt (by positivity : 0 ≤ (2:ℝ)/c),sq_sqrt hWidth.le]
    field_simp
    ring
  let A := (hermiteUpperRayCovariance (n+1) b).trace
  have hA : A ≤ C*exp (-((n:ℝ)+1)) := by
    have h := hTrace (n+1) hb
    rwa [hX] at h
  have hOne : exp (-((n:ℝ)+1)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hWidth.le)
  have hAC : A ≤ C := hA.trans (mul_le_of_le_one_right hC.le hOne)
  have hExp : exp A-1 ≤ C*exp (-((n:ℝ)+1))*exp C := by
    have hSucc := mul_le_mul_of_nonneg_right (add_one_le_exp (-A)) (exp_nonneg A)
    rw [← exp_add,neg_add_cancel,exp_zero] at hSucc
    have hStep : exp A-1 ≤ A*exp A := by linarith only [hSucc]
    exact hStep.trans (mul_le_mul hA (exp_le_exp.mpr hAC) (exp_nonneg _) (by positivity))
  let P (p : ℕ → C(ℝ≥0,ℝ)) := brownianMelonDriverTimeRow n T p (Fin.last n)
  let Q (p : ℕ → C(ℝ≥0,ℝ)) := -brownianMelonDriverTimeRow n T p 0
  let F := {p | √(T:ℝ)*b < P p}
  let G := {p | √(T:ℝ)*b < Q p}
  let μ := brownianMelonDriverLaw
  have mP : Measurable P := (measurable_pi_apply (Fin.last n)).comp (measurable_brownianMelonDriverTimeRow n T)
  have mQ : Measurable Q := ((measurable_pi_apply (0 : Fin (n+1))).comp
    (measurable_brownianMelonDriverTimeRow n T)).neg
  have hPQ : μ.map P = μ.map Q := by
    simpa only [P,Q,brownianMelonDriverTimeRow,Fin.rev_last,Fin.val_zero,Fin.rev_zero,Fin.val_last] using
      map_brownianMelonDriverLaw_top_eq_neg_bottom n hT
  have hFG : μ F = μ G := by
    change μ (P ⁻¹' Ioi _) = μ (Q ⁻¹' Ioi _)
    rw [← Measure.map_apply mP measurableSet_Ioi,hPQ,Measure.map_apply mQ measurableSet_Ioi]
  have hF := measure_brownianMelonDriver_top_far_le n hT b
  change μ F ≤ ENNReal.ofReal (exp A-1) at hF
  refine (measure_mono (t := F ∪ G) ?_).trans ((measure_union_le _ _).trans ?_)
  · intro p hp
    by_contra h
    simp only [mem_union,not_or] at h
    have hl : P p ≤ √(T:ℝ)*b := le_of_not_gt h.1
    have hr : Q p ≤ √(T:ℝ)*b := le_of_not_gt h.2
    change L*√(((n:ℝ)+1)*(T:ℝ)) < P p+Q p at hp
    rw [hB] at hp
    linarith only [hp,hl,hr]
  rw [← hFG]
  have hU := hF.trans (ENNReal.ofReal_le_ofReal hExp)
  refine (add_le_add hU hU).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end HalfSpaceKPZ.Polymer
