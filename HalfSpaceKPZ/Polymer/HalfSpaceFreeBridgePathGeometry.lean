module

public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaPrefixLimit
public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaReversal

/-! # Deterministic interpolation, prefixes, and reversal of finite bridges -/

noncomputable section

public section

open Filter Finset MeasureTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- A relative free path is the finite sum of interpolated increments. -/
theorem freeGammaFinitePath_apply (m : ℕ) (x : Fin m → ℝ) (u : Set.Icc (0:ℝ) 1) :
    freeGammaFinitePath m x u = ∑ i : Fin m, stepFraction ((m:ℝ)*u.val) i.val*x i := by
  let g (i : ℕ) := if h : i<m then x ⟨i,h⟩ else 0
  change (0+∑ i ∈ range m, stepFraction ((m:ℝ)*u.val/1) i*g i) = _
  rw [div_one,zero_add,←Fin.sum_univ_eq_sum_range (fun i : ℕ => stepFraction ((m:ℝ)*u.val) i*g i)]
  apply Finset.sum_congr rfl
  intro i _
  simp [g]

/-- The fraction of a nondegenerate grid used by its first `m` edges. -/
@[expose] def freeGammaPrefixRatio (m n : ℕ) : Set.Icc (0:ℝ) 1 :=
  ⟨(m:ℝ)/(m+n:ℕ),div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),by
    by_cases h : m+n=0
    · simp [h]
    · exact (div_le_one (by exact_mod_cast Nat.pos_iff_ne_zero.mpr h)).2 (by exact_mod_cast Nat.le_add_right m n)⟩

/-- Restricting the full interpolation to a lattice cut gives exactly the
interpolation of that increment prefix. -/
theorem unitPathLeftPrefix_freeGammaFinitePath (m n : ℕ) (hmn : 0 < m+n) (x : Fin (m+n) → ℝ) :
    unitPathLeftPrefix (freeGammaPrefixRatio m n) (freeGammaFinitePath (m+n) x) =
      freeGammaFinitePath m (fun i => x (Fin.castAdd n i)) := by
  ext u
  change freeGammaFinitePath (m+n) x (unitPathLeftClock (freeGammaPrefixRatio m n) u) = _
  rw [freeGammaFinitePath_apply,freeGammaFinitePath_apply]
  have hn : ((m+n:ℕ):ℝ) ≠ 0 := by exact_mod_cast hmn.ne'
  have htime : ((m+n:ℕ):ℝ)*(unitPathLeftClock (freeGammaPrefixRatio m n) u).val = (m:ℝ)*u.val := by
    change ((m+n:ℕ):ℝ)*((m:ℝ)/((m+n:ℕ):ℝ)*u.val) = _
    field_simp
  rw [htime,Fin.sum_univ_add]
  have h₀ (i : Fin n) : stepFraction ((m:ℝ)*u.val) (Fin.natAdd m i).val = 0 := by
    have hh : (m:ℝ)*u.val ≤ ((Fin.natAdd m i).val:ℝ) :=
      (mul_le_of_le_one_right (Nat.cast_nonneg _) u.property.2).trans (by exact_mod_cast Nat.le_add_right m i.val)
    rw [stepFraction,max_eq_left (sub_nonpos.mpr hh),min_eq_right (by norm_num)]
  have he : (∑ i : Fin n, stepFraction ((m:ℝ)*u.val) (Fin.natAdd m i).val*x (Fin.natAdd m i)) = 0 := by
    exact Finset.sum_eq_zero (fun i _ => by rw [h₀,zero_mul])
  rw [he,add_zero]
  rfl

private theorem stepFraction_reverse {m : ℕ} (i : Fin (m+1)) (u : ℝ) :
    stepFraction ((m+1:ℕ)-(m+1:ℕ)*u) i.rev.val + stepFraction ((m+1:ℕ)*u) i.val = 1 := by
  have hi : ((i.rev.val:ℕ):ℝ)+(i.val:ℝ)=(m:ℝ) := by exact_mod_cast Fin.rev_add_cast i
  unfold stepFraction
  let x : ℝ := (m+1:ℕ)*u-i.val
  have he : ((m+1:ℕ):ℝ)-((m+1:ℕ):ℝ)*u-(i.rev.val:ℝ) = 1-x := by
    dsimp only [x]
    simp only [Nat.cast_add,Nat.cast_one]
    linarith only [hi]
  change min 1 (max 0 (((m+1:ℕ):ℝ)-((m+1:ℕ):ℝ)*u-(i.rev.val:ℝ)))+min 1 (max 0 x) = 1
  rw [he]
  rcases le_total x 0 with h | h
  · rw [max_eq_left h, max_eq_right (show 0 ≤ 1-x by linarith),
      min_eq_left (show 1 ≤ 1-x by linarith),min_eq_right (show (0:ℝ) ≤ 1 by norm_num)]
    ring
  · rcases le_total x 1 with h₁ | h₁
    · rw [max_eq_right h,max_eq_right (show 0 ≤ 1-x by linarith),min_eq_right h₁,
        min_eq_right (show 1-x ≤ 1 by linarith)]
      ring
    · rw [max_eq_right h,min_eq_left h₁,max_eq_left (by linarith),min_eq_right (by norm_num)]
      ring

/-- Reverse the unit interval. -/
@[expose] def freeBridgeReverseClock : C(Set.Icc (0:ℝ) 1,Set.Icc (0:ℝ) 1) :=
  unitPathRightClock ⟨0,le_rfl,zero_le_one⟩

theorem freeBridgeReverseClock_apply (u : Set.Icc (0:ℝ) 1) : (freeBridgeReverseClock u).val = 1-u.val := by
  change 1-(1-0)*u.val = _
  ring

private theorem freeGammaFinitePath_reverse {m : ℕ} (x : Fin (m+1) → ℝ) (u : Set.Icc (0:ℝ) 1) :
    freeGammaFinitePath (m+1) (fun i => -x i.rev) u =
      freeGammaFinitePath (m+1) x (freeBridgeReverseClock u)-∑ i,x i := by
  rw [freeGammaFinitePath_apply,freeGammaFinitePath_apply,freeBridgeReverseClock_apply]
  rw [←Equiv.sum_comp (Fin.revPerm : Fin (m+1) ≃ Fin (m+1)),←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.revPerm_apply,Fin.rev_rev]
  have h := stepFraction_reverse i (1-u.val)
  rw [show ((m+1:ℕ):ℝ)-((m+1:ℕ):ℝ)*(1-u.val) = ((m+1:ℕ):ℝ)*u.val by ring] at h
  nlinarith only [congrArg (fun a : ℝ => a*x i) h]

/-- Full finite bridge path from its two endpoint heights and interior
positions, with all lattice edges interpolated. -/
@[expose] def freeGammaPositionPath (m : ℕ) (a b : ℝ) (z : Fin m → ℝ) : UnitIntervalRealPath :=
  freeGammaFinitePath (m+1) (fun i => freeGammaBridgeVertices a b z i.succ-freeGammaBridgeVertices a b z i.castSucc) +
    ContinuousMap.const _ a

private theorem measurable_vertices (m : ℕ) (a b : ℝ) (j : Fin (m+2)) :
    Measurable fun z : Fin m → ℝ => freeGammaBridgeVertices a b z j := by
  refine Fin.cases ?_ (fun j' => ?_) j
  · simp [freeGammaBridgeVertices]
  · refine Fin.lastCases ?_ (fun k => ?_) j'
    · simp [freeGammaBridgeVertices]
    · simpa [freeGammaBridgeVertices] using (measurable_pi_apply k : Measurable fun z : Fin m → ℝ => z k)

theorem measurable_freeGammaPositionPath (m : ℕ) (a b : ℝ) : Measurable (freeGammaPositionPath m a b) :=
  ((continuous_id.add continuous_const : Continuous (fun p : UnitIntervalRealPath =>
    p+ContinuousMap.const _ a)).measurable.comp ((measurable_freeGammaFinitePath (m+1)).comp
      (Measurable.of_eval fun i => (measurable_vertices m a b i.succ).sub (measurable_vertices m a b i.castSucc))))

/-- Reversing the interpolation of the full path is precisely reversing its
pinned position vector and exchanging the endpoint heights. -/
theorem freeGammaPositionPath_reverse (m : ℕ) (a b : ℝ) (z : Fin m → ℝ) :
    (freeGammaPositionPath m a b z).comp freeBridgeReverseClock = freeGammaPositionPath m b a (z ∘ Fin.rev) := by
  let q (i : Fin (m+1)) := freeGammaBridgeVertices a b z i.succ-freeGammaBridgeVertices a b z i.castSucc
  have hq : (fun i : Fin (m+1) => freeGammaBridgeVertices b a (z ∘ Fin.rev) i.succ-
      freeGammaBridgeVertices b a (z ∘ Fin.rev) i.castSucc) = fun i => -q i.rev := by
    funext i
    rw [freeGammaBridgeVertices_reverse]
    simp [q,Fin.rev_succ,Fin.rev_castSucc,neg_sub]
  ext u
  change freeGammaFinitePath (m+1) q (freeBridgeReverseClock u)+a = _
  unfold freeGammaPositionPath
  rw [hq]
  change freeGammaFinitePath (m+1) q (freeBridgeReverseClock u)+a =
    freeGammaFinitePath (m+1) (fun i => -q i.rev) u+b
  rw [freeGammaFinitePath_reverse,show (∑ i,q i)=b-a from sum_freeGammaBridgeVertices_increments a b z]
  ring

/-- The normalized time coordinate of lattice vertex `j`. -/
@[expose] def freeGammaBridgeVertexFraction (m : ℕ) (j : Fin (m+2)) : Set.Icc (0:ℝ) 1 :=
  ⟨(j.val:ℝ)/(m+1:ℕ), div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (by positivity)).2 (by exact_mod_cast Nat.le_of_lt_succ j.isLt)⟩

/-- Polygonal interpolation takes the exact original position at every
lattice vertex, including both pinned endpoints. -/
theorem freeGammaPositionPath_apply_vertex (m : ℕ) (a b : ℝ) (z : Fin m → ℝ) (j : Fin (m+2)) :
    freeGammaPositionPath m a b z (freeGammaBridgeVertexFraction m j) = freeGammaBridgeVertices a b z j := by
  let v := freeGammaBridgeVertices a b z
  let d (i : ℕ) := if hi : i<m+2 then v ⟨i,hi⟩ else 0
  let q (i : Fin (m+1)) := v i.succ-v i.castSucc
  change freeGammaFinitePath (m+1) q (freeGammaBridgeVertexFraction m j)+a = v j
  rw [freeGammaFinitePath_apply]
  have he : ((m+1:ℕ):ℝ)*(freeGammaBridgeVertexFraction m j).val = j.val := by
    change ((m+1:ℕ):ℝ)*((j.val:ℝ)/(m+1:ℕ)) = j.val
    field_simp
  rw [he]
  have hInd (i : Fin (m+1)) : stepFraction (j.val:ℝ) i.val = if i.val<j.val then 1 else 0 := by
    unfold stepFraction
    split
    · rename_i h
      have h' : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt h
      rw [max_eq_right (by linarith),min_eq_left (by linarith)]
    · rename_i h
      have h' : (j.val:ℝ) ≤ i.val := by exact_mod_cast Nat.le_of_not_gt h
      rw [max_eq_left (by linarith),min_eq_right (by norm_num)]
  have hD (i : Fin (m+1)) : q i = d (i.val+1)-d i.val := by
    change v i.succ-v i.castSucc = _
    simp [d,show i.val+1<m+2 by omega,show i.val<m+2 by omega]
    rfl
  simp_rw [hInd,hD,ite_mul,one_mul,zero_mul]
  let g (i : ℕ) := if i<j.val then d (i+1)-d i else 0
  change (∑ i : Fin (m+1), g i.val) + a = _
  rw [Fin.sum_univ_eq_sum_range g]
  unfold g
  have hCut : j.val ≤ m+1 := Nat.le_of_lt_succ j.isLt
  rw [←Finset.sum_subset (Finset.range_subset_range.mpr hCut)
    (f := fun i : ℕ => if i<j.val then d (i+1)-d i else 0) (by intro i _ hi; simp [show ¬ i<j.val from hi ∘ Finset.mem_range.mpr])]
  have hSum : (∑ i ∈ range j.val, if i<j.val then d (i+1)-d i else 0) = ∑ i ∈ range j.val, (d (i+1)-d i) :=
    Finset.sum_congr rfl (fun i hi => ite_eq_left (Finset.mem_range.mp hi))
  rw [hSum,Finset.sum_range_sub]
  simp [d,j.isLt,v,freeGammaBridgeVertices]

end HalfSpaceKPZ.Polymer
