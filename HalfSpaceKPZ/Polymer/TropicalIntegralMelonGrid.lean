module

public import HalfSpaceKPZ.Polymer.TropicalIntegralAscendingSweep
public import HalfSpaceKPZ.Polymer.TropicalIntegralTriangleInsertion

/-! # Integral insertion along a triangular tropical sweep -/

noncomputable section
public section

open Set

namespace HalfSpaceKPZ.Polymer

/-- Prepend a path to a sequence, shifting its other indices by one. -/
@[expose] def prependTropicalPath (u : C(ℝ,ℝ)) (f : ℕ → C(ℝ,ℝ)) : ℕ → C(ℝ,ℝ)
  | 0 => u
  | i+1 => f i

/-- Transform the shorter suffix, then insert its preceding driver by sweeping
up through the coordinates in ascending index order. -/
@[expose] def tropicalPackedMelon (f : ℕ → C(ℝ,ℝ)) (a : ℝ) : ℕ → (ℕ → C(ℝ,ℝ))
  | 0 => f
  | n+1 => tropicalAscendingSweep
      (prependTropicalPath (f 0) (tropicalPackedMelon (fun i ↦ f (i+1)) a n)) a n

/-- Constancy on the next interval survives application of a Pitman pair. -/
theorem lineEnsembleTropicalPitmanPair_frozen (f : ℕ → C(ℝ,ℝ)) {a s : ℝ} (has : a ≤ s)
    {T : ℝ} (h : ∀ i t, t ∈ Icc (0:ℝ) T → f i (s+t) = f i s) (base i : ℕ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    lineEnsembleTropicalPitmanPair f base a i (s+t) = lineEnsembleTropicalPitmanPair f base a i s := by
  let d := f (base+1)-f base
  let dShift := d.comp ⟨fun u ↦ s+u,continuous_const.add continuous_id⟩
  have hCut := pitmanRunningMaximum_cut_eq (f:=d) (g:=dShift) has ht.1 (fun _ _ ↦ rfl)
  obtain ⟨u,hu,hMax⟩ := (exists_pitmanRunningMaximum_eq dShift ht.1).1
  have hVal : dShift u = d s := by
    change (f (base+1)-f base) (s+u) = (f (base+1)-f base) s
    rw [sub_apply,sub_apply,h _ u ⟨hu.1,hu.2.trans ht.2⟩,h _ u ⟨hu.1,hu.2.trans ht.2⟩]
  rw [← hMax,hVal,max_eq_left ((exists_pitmanRunningMaximum_eq d has).2 s ⟨has,le_rfl⟩)] at hCut
  simp only [lineEnsembleTropicalPitmanPair,ContinuousMap.coe_mk,h i t ht]
  rw [show pitmanRunningMaximum (f (base+1)-f base) a (s+t) =
    pitmanRunningMaximum (f (base+1)-f base) a s from hCut]

theorem tropicalAscendingSweep_frozen (f : ℕ → C(ℝ,ℝ)) {a s : ℝ} (has : a ≤ s)
    {T : ℝ} (h : ∀ i t, t ∈ Icc (0:ℝ) T → f i (s+t) = f i s) :
    ∀ k i t, t ∈ Icc (0:ℝ) T → tropicalAscendingSweep f a k i (s+t) = tropicalAscendingSweep f a k i s := by
  intro k
  induction k with
  | zero => exact h
  | succ k ih =>
    intro i t ht
    exact lineEnsembleTropicalPitmanPair_frozen (tropicalAscendingSweep f a k) has ih k i ht

theorem tropicalPackedMelon_frozen (f : ℕ → C(ℝ,ℝ)) {a s : ℝ} (has : a ≤ s)
    {T : ℝ} (h : ∀ i t, t ∈ Icc (0:ℝ) T → f i (s+t) = f i s) (n : ℕ) :
    ∀ i t, t ∈ Icc (0:ℝ) T → tropicalPackedMelon f a n i (s+t) = tropicalPackedMelon f a n i s := by
  induction n generalizing f with
  | zero => exact h
  | succ n ih =>
    apply tropicalAscendingSweep_frozen _ has _ n
    intro i t ht
    cases i with
    | zero => exact h 0 t ht
    | succ i => exact ih (fun j ↦ f (j+1)) (fun j ↦ h (j+1)) i t ht

theorem tropicalAscendingSweep_start_zero (f : ℕ → C(ℝ,ℝ)) (a : ℝ)
    (h : ∀ i, f i a = 0) (n : ℕ) : ∀ i, tropicalAscendingSweep f a n i a = 0 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro i
    let g := tropicalAscendingSweep f a n
    change (lineEnsembleTropicalPitmanPair g n a i) a = 0
    have hM : pitmanRunningMaximum (g (n+1)-g n) a a = 0 := by
      rw [pitmanRunningMaximum_eq_sSup _ le_rfl,Icc_self,image_singleton,csSup_singleton,sub_apply]
      exact sub_eq_zero.mpr ((ih (n+1)).trans (ih n).symm)
    simp [lineEnsembleTropicalPitmanPair,hM,show g i a = 0 from ih i]

theorem tropicalPackedMelon_start_zero (f : ℕ → C(ℝ,ℝ)) (a : ℝ)
    (h : ∀ i, f i a = 0) (n : ℕ) : ∀ i, tropicalPackedMelon f a n i a = 0 := by
  induction n generalizing f with
  | zero => exact h
  | succ n ih =>
    apply tropicalAscendingSweep_start_zero _ _ _ n
    intro i
    cases i with
    | zero => exact h 0
    | succ i => exact ih (fun j ↦ f (j+1)) (fun j ↦ h (j+1)) i

namespace IntegralTropicalTriangle

/-- Read the triangle from the transformed suffixes at a common time. -/
@[expose] def Represents : {n : ℕ} → IntegralTropicalTriangle n → (ℕ → C(ℝ,ℝ)) → ℝ → ℝ → Prop
  | 0, .empty, _, _, _ => True
  | n+1, .addRow l x, f, a, s =>
    l.Represents (fun i ↦ f (i+1)) a s ∧ ∀ i < n+1, tropicalPackedMelon f a (n+1) i s = (x i:ℝ)

theorem represents_frozen {n : ℕ} (x : IntegralTropicalTriangle n) (f : ℕ → C(ℝ,ℝ))
    {a s : ℝ} (has : a ≤ s) {T : ℝ} (hRep : x.Represents f a s)
    (h : ∀ i t, t ∈ Icc (0:ℝ) T → f i (s+t) = f i s) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    x.Represents f a (s+t) := by
  induction x generalizing f with
  | empty => trivial
  | @addRow n l row ih =>
    refine ⟨ih _ hRep.1 (fun i ↦ h (i+1)),?_⟩
    intro i hi
    exact (tropicalPackedMelon_frozen f has h _ i t ht).trans (hRep.2 i hi)

/-- A letter ramp on the actual drivers routes to the marked upper coordinate
and its new triangle records all suffixes at the right endpoint. -/
theorem represents_insert {n : ℕ} (x : IntegralTropicalTriangle n) (i : Fin n)
    (hInt : x.Interlaces) (f : ℕ → C(ℝ,ℝ)) {a s : ℝ} (has : a ≤ s)
    (hRep : x.Represents f a s)
    (hf : ∀ j t, t ∈ Icc (0:ℝ) 1 → f j (s+t) = f j s+(if j=i.val then t else 0)) :
    (x.insert i).1.Represents f a (s+1) ∧
      ∀ j t, t ∈ Icc (0:ℝ) 1 →
        tropicalPackedMelon f a n j (s+t) = tropicalPackedMelon f a n j s+
          (if j=(x.insert i).2.val then t else 0) := by
  induction x generalizing f with
  | empty => exact Fin.elim0 i
  | @addRow n l r ih =>
    let g (k : ℕ) := f (k+1)
    let h := prependTropicalPath (f 0) (tropicalPackedMelon g a n)
    have hUpper : ∀ j < n+1, tropicalAscendingSweep h a n j s = (r j:ℝ) := hRep.2
    have hLower : ∀ j < n, h (j+1) s = (l.upper j:ℝ) := by
      cases l with
      | empty => intro j hj; omega
      | addRow l r => exact hRep.1.2
    revert hf
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · intro hf
      have hFrozen (j t) (ht : t ∈ Icc (0:ℝ) 1) : g j (s+t) = g j s := by
        change f (j+1) (s+t) = f (j+1) s
        rw [hf _ t ht]
        simp
      have hG (j t) (ht : t ∈ Icc (0:ℝ) 1) :
          h j (s+t) = h j s+(if j=0 then t else 0) := by
        cases j with
        | zero => exact hf 0 t ht
        | succ j =>
          change tropicalPackedMelon g a n j (s+t) =
            tropicalPackedMelon g a n j s+(if j+1=0 then t else 0)
          simpa using tropicalPackedMelon_frozen g has hFrozen n j t ht
      have hRamp := tropicalAscendingSweep_unitLetter h has hInt.2 none hUpper hLower hG
      refine ⟨⟨?_,?_⟩,hRamp⟩
      · exact represents_frozen l g has hRep.1 hFrozen ⟨zero_le_one,le_rfl⟩
      · intro j hj
        have hh := hRamp j 1 ⟨zero_le_one,le_rfl⟩
        change tropicalAscendingSweep h a n j (s+1) = (integralRowModify r 0 1 j:ℝ)
        rw [hh,hUpper j hj]
        by_cases he : j = 0 <;> simp [integralAdjacentRoute,integralRowModify,he]
    · intro hf
      let p := l.insert j
      let k := integralAdjacentRoute r l.upper (some p.2)
      have hF (v t) (ht : t ∈ Icc (0:ℝ) 1) :
          g v (s+t) = g v s+(if v=j.val then t else 0) := by
        change f (v+1) (s+t) = f (v+1) s+(if v=j.val then t else 0)
        rw [hf _ t ht]
        simp
      obtain ⟨hEndpoint,hBelowRamp⟩ := ih j hInt.1 g hRep.1 hF
      have hG (v t) (ht : t ∈ Icc (0:ℝ) 1) :
          h v (s+t) = h v s+(if v=p.2.val+1 then t else 0) := by
        cases v with
        | zero =>
          change f 0 (s+t) = f 0 s+(if 0=p.2.val+1 then t else 0)
          rw [hf _ t ht]
          simp
        | succ v => simpa [h,prependTropicalPath] using hBelowRamp v t ht
      have hRamp := tropicalAscendingSweep_unitLetter h has hInt.2 (some p.2) hUpper hLower hG
      refine ⟨⟨hEndpoint,?_⟩,hRamp⟩
      intro v hv
      have hh := hRamp v 1 ⟨zero_le_one,le_rfl⟩
      change tropicalAscendingSweep h a n v (s+1) = (integralRowModify r k.val 1 v:ℝ)
      rw [hh,hUpper v hv]
      by_cases he : v = k.val <;> simp [k,integralRowModify,he]

/-- The coalesced entrance triangle. -/
@[expose] def zero : (n : ℕ) → IntegralTropicalTriangle n
  | 0 => .empty
  | n+1 => .addRow (zero n) (fun _ ↦ 0)

@[simp] theorem upper_zero (n : ℕ) : (zero n).upper = fun _ ↦ 0 := by cases n <;> rfl

theorem interlaces_zero (n : ℕ) : (zero n).Interlaces := by
  induction n with
  | zero => trivial
  | succ n ih =>
    exact ⟨ih,fun i hi ↦ by simp⟩

theorem represents_zero (f : ℕ → C(ℝ,ℝ)) (a : ℝ) (h : ∀ i, f i a = 0) (n : ℕ) :
    (zero n).Represents f a a := by
  induction n generalizing f with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih (fun j ↦ f (j+1)) (fun j ↦ h (j+1)),?_⟩
    intro i hi
    simpa only [Int.cast_zero] using tropicalPackedMelon_start_zero f a h (n+1) i

/-- Read the first k letters of a chronological word. -/
@[expose] def readWord {n : ℕ} (x : IntegralTropicalTriangle n) (word : ℕ → Fin n) :
    ℕ → IntegralTropicalTriangle n
  | 0 => x
  | k+1 => ((x.readWord word k).insert (word k)).1

/-- The transformed suffixes on the integer mesh agree with word insertion. -/
theorem represents_readWord {n : ℕ} (x : IntegralTropicalTriangle n) (word : ℕ → Fin n)
    (hInt : x.Interlaces) (f : ℕ → C(ℝ,ℝ)) (a : ℝ) (hRep : x.Represents f a a)
    (hf : ∀ (k i : ℕ) t, t ∈ Icc (0:ℝ) 1 →
      f i (a+k+t) = f i (a+k)+(if i=(word k).val then t else 0)) :
    ∀ k, (x.readWord word k).Interlaces ∧ (x.readWord word k).Represents f a (a+k) := by
  intro k
  induction k with
  | zero => simpa only [readWord,Nat.cast_zero,add_zero] using And.intro hInt hRep
  | succ k ih =>
    have hA : a ≤ a+(k:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg k)
    have hNext := represents_insert _ (word k) ih.1 f hA ih.2 (hf k)
    simpa only [readWord,Nat.cast_succ,← add_assoc] using
      And.intro (insert_valid _ (word k) ih.1).1 hNext.1

end IntegralTropicalTriangle
end HalfSpaceKPZ.Polymer
