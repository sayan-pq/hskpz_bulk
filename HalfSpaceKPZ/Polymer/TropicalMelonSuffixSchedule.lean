module

public import HalfSpaceKPZ.Polymer.TropicalIntegralMelonGrid

/-! # The suffix-first and descending tropical melon schedules agree -/

noncomputable section
public section

namespace HalfSpaceKPZ.Polymer

theorem lineEnsembleTropicalPitmanPair_commute_of_separated (f : ℕ → C(ℝ,ℝ))
    (a : ℝ) {i j : ℕ} (hij : i+1 < j) :
    lineEnsembleTropicalPitmanPair (lineEnsembleTropicalPitmanPair f i a) j a =
      lineEnsembleTropicalPitmanPair (lineEnsembleTropicalPitmanPair f j a) i a := by
  let g := lineEnsembleTropicalPitmanPair f i a
  let h := lineEnsembleTropicalPitmanPair f j a
  have hg₀ : g j = f j := lineEnsembleTropicalPitmanPair_off f a (by omega) (by omega)
  have hg₁ : g (j+1) = f (j+1) := lineEnsembleTropicalPitmanPair_off f a (by omega) (by omega)
  have hh₀ : h i = f i := lineEnsembleTropicalPitmanPair_off f a (by omega) (by omega)
  have hh₁ : h (i+1) = f (i+1) := lineEnsembleTropicalPitmanPair_off f a (by omega) (by omega)
  funext n
  ext t
  change (lineEnsembleTropicalPitmanPair g j a n) t =
    (lineEnsembleTropicalPitmanPair h i a n) t
  simp only [lineEnsembleTropicalPitmanPair,ContinuousMap.coe_mk,hg₀,hg₁,hh₀,hh₁]
  simp only [g,h,lineEnsembleTropicalPitmanPair,ContinuousMap.coe_mk]
  ring

private theorem lineEnsembleTropicalPitmanPair_commute_sequence (f : ℕ → C(ℝ,ℝ))
    (a : ℝ) (i : ℕ) (order : List ℕ) (h : ∀ j ∈ order, i+1 < j) :
    lineEnsembleTropicalPitmanSequence (lineEnsembleTropicalPitmanPair f i a) a order =
      lineEnsembleTropicalPitmanPair (lineEnsembleTropicalPitmanSequence f a order) i a := by
  induction order generalizing f with
  | nil => rfl
  | cons j order ih =>
    change lineEnsembleTropicalPitmanSequence
      (lineEnsembleTropicalPitmanPair (lineEnsembleTropicalPitmanPair f i a) j a) a order =
        lineEnsembleTropicalPitmanPair
          (lineEnsembleTropicalPitmanSequence (lineEnsembleTropicalPitmanPair f j a) a order) i a
    rw [lineEnsembleTropicalPitmanPair_commute_of_separated f a (h j List.mem_cons_self)]
    exact ih _ fun k hk ↦ h k (List.mem_cons_of_mem _ hk)

/-- The reversed descending sweep executes the same adjacent indices in ascending order. -/
@[expose] def tropicalAscendingOrder (base n : ℕ) : List ℕ :=
  (lineEnsembleTropicalSweepOrder base n).reverse

@[simp] theorem tropicalAscendingOrder_succ (base n : ℕ) :
    tropicalAscendingOrder base (n+1) = base :: tropicalAscendingOrder (base+1) n := by
  simp [tropicalAscendingOrder,lineEnsembleTropicalSweepOrder]

/-- The actual melon can apply the suffix melon first, followed by one
ascending sweep through the entire block. -/
theorem lineEnsembleTropicalMelon_succ_suffix (f : ℕ → C(ℝ,ℝ)) (a : ℝ) (base n : ℕ) :
    lineEnsembleTropicalMelon f base (n+1) a =
      lineEnsembleTropicalPitmanSequence (lineEnsembleTropicalMelon f (base+1) n a) a
        (tropicalAscendingOrder base (n+1)) := by
  induction n generalizing f base with
  | zero => rfl
  | succ n ih =>
    let g := lineEnsembleTropicalPitmanSequence f a (lineEnsembleTropicalSweepOrder (base+1) (n+1))
    let tail := lineEnsembleTropicalMelon g (base+2) n a
    have hComm := lineEnsembleTropicalPitmanPair_commute_sequence g a base
      (lineEnsembleTropicalMelonOrder (base+2) n) (fun j hj ↦ by
        have hm := (mem_lineEnsembleTropicalMelonOrder (base+2) n j hj).1
        omega)
    have hL : lineEnsembleTropicalMelon f base (n+1+1) a =
        lineEnsembleTropicalMelon (lineEnsembleTropicalPitmanPair g base a) (base+1) (n+1) a := by
      conv_lhs =>
        rw [lineEnsembleTropicalMelon,lineEnsembleTropicalMelonOrder,lineEnsembleTropicalSweepOrder,
          lineEnsembleTropicalPitmanSequence_append,lineEnsembleTropicalPitmanSequence_append]
      rfl
    have hR : lineEnsembleTropicalMelon f (base+1) (n+1) a = tail := by
      rw [lineEnsembleTropicalMelon,lineEnsembleTropicalMelonOrder,lineEnsembleTropicalPitmanSequence_append]
      rfl
    rw [hL,ih,hR,tropicalAscendingOrder_succ base (n+1)]
    change lineEnsembleTropicalPitmanSequence
      (lineEnsembleTropicalPitmanSequence (lineEnsembleTropicalPitmanPair g base a) a
        (lineEnsembleTropicalMelonOrder (base+2) n)) a (tropicalAscendingOrder (base+1) (n+1)) =
      lineEnsembleTropicalPitmanSequence (lineEnsembleTropicalPitmanPair tail base a) a
        (tropicalAscendingOrder (base+1) (n+1))
    rw [hComm]
    rfl

private theorem sweepOrder_shift (base n : ℕ) :
    lineEnsembleTropicalSweepOrder (base+1) n =
      (lineEnsembleTropicalSweepOrder base n).map Nat.succ := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    simp only [lineEnsembleTropicalSweepOrder,List.map_append,List.map_singleton,← ih]

private theorem melonOrder_shift (base n : ℕ) :
    lineEnsembleTropicalMelonOrder (base+1) n =
      (lineEnsembleTropicalMelonOrder base n).map Nat.succ := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    simp only [lineEnsembleTropicalMelonOrder,List.map_append,← sweepOrder_shift,← ih]

private theorem tropicalAscendingOrder_eq_range_map (base n : ℕ) :
    tropicalAscendingOrder base n = (List.range n).map (fun i ↦ i+base) := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    rw [tropicalAscendingOrder_succ,ih,List.range_succ_eq_map,List.map_cons,List.map_map,zero_add]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    omega

theorem tropicalAscendingSweep_eq_sequence (f : ℕ → C(ℝ,ℝ)) (a : ℝ) (n : ℕ) :
    tropicalAscendingSweep f a n = lineEnsembleTropicalPitmanSequence f a (List.range n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tropicalAscendingSweep,List.range_succ,lineEnsembleTropicalPitmanSequence_append,ih]
    rfl

private theorem lineEnsembleTropicalPitmanPair_prepend (u : C(ℝ,ℝ)) (g : ℕ → C(ℝ,ℝ))
    (a : ℝ) (j : ℕ) :
    lineEnsembleTropicalPitmanPair (prependTropicalPath u g) (j+1) a =
      prependTropicalPath u (lineEnsembleTropicalPitmanPair g j a) := by
  funext i
  cases i with
  | zero =>
    rw [lineEnsembleTropicalPitmanPair_off _ _ (by omega) (by omega)]
    rfl
  | succ i =>
    ext t
    simp [lineEnsembleTropicalPitmanPair,prependTropicalPath]

private theorem lineEnsembleTropicalPitmanSequence_prepend (u : C(ℝ,ℝ)) (g : ℕ → C(ℝ,ℝ))
    (a : ℝ) (order : List ℕ) :
    lineEnsembleTropicalPitmanSequence (prependTropicalPath u g) a (order.map Nat.succ) =
      prependTropicalPath u (lineEnsembleTropicalPitmanSequence g a order) := by
  induction order generalizing g with
  | nil => rfl
  | cons j order ih =>
    change lineEnsembleTropicalPitmanSequence
      (lineEnsembleTropicalPitmanPair (prependTropicalPath u g) (j+1) a) a (order.map Nat.succ) =
        prependTropicalPath u
          (lineEnsembleTropicalPitmanSequence (lineEnsembleTropicalPitmanPair g j a) a order)
    rw [lineEnsembleTropicalPitmanPair_prepend,ih]

private theorem prependTropicalPath_self (f : ℕ → C(ℝ,ℝ)) :
    prependTropicalPath (f 0) (fun i ↦ f (i+1)) = f := by
  funext i
  cases i <;> rfl

/-- The packed suffix construction realizes the original descending melon
as an equality of full path functions. -/
theorem tropicalPackedMelon_eq_lineEnsembleTropicalMelon (f : ℕ → C(ℝ,ℝ)) (a : ℝ) (n : ℕ) :
    tropicalPackedMelon f a (n+1) = lineEnsembleTropicalMelon f 0 n a := by
  induction n generalizing f with
  | zero => exact prependTropicalPath_self f
  | succ n ih =>
    have hs : lineEnsembleTropicalMelon f 1 n a =
        prependTropicalPath (f 0) (lineEnsembleTropicalMelon (fun i ↦ f (i+1)) 0 n a) := by
      unfold lineEnsembleTropicalMelon
      rw [melonOrder_shift 0 n]
      conv_lhs => rw [← prependTropicalPath_self f]
      exact lineEnsembleTropicalPitmanSequence_prepend (f 0) (fun i ↦ f (i+1)) a _
    funext i
    rw [tropicalPackedMelon,ih,tropicalAscendingSweep_eq_sequence,
      lineEnsembleTropicalMelon_succ_suffix,hs,tropicalAscendingOrder_eq_range_map]
    simp

namespace IntegralTropicalTriangle

/-- With all inputs at zero, the native melon on a unit-ramp grid is exactly
the visible row of the chronological integer word, at any width. -/
theorem lineEnsembleTropicalMelon_eq_readWord (n : ℕ) (f : ℕ → C(ℝ,ℝ)) (a : ℝ)
    (word : ℕ → Fin (n+1)) (hStart : ∀ i, f i a = 0)
    (hStep : ∀ (k i : ℕ) t, t ∈ Set.Icc (0:ℝ) 1 →
      f i (a+k+t) = f i (a+k)+(if i=(word k).val then t else 0))
    (k : ℕ) (i : Fin (n+1)) :
    lineEnsembleTropicalMelon f 0 n a i.val (a+k) = ( ((zero (n+1)).readWord word k).upper i.val : ℝ) := by
  have hRep := (represents_readWord (zero (n+1)) word (interlaces_zero (n+1)) f a
    (represents_zero f a hStart (n+1)) hStep k).2
  rw [← tropicalPackedMelon_eq_lineEnsembleTropicalMelon]
  generalize h : (zero (n+1)).readWord word k = x at hRep ⊢
  cases x with
  | addRow l r => exact hRep.2 i.val i.isLt

end IntegralTropicalTriangle
end HalfSpaceKPZ.Polymer
