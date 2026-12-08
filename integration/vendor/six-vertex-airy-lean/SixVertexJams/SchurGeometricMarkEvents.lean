import SixVertexJams.SchurGeometricLaw

/-! # Void and one-point probabilities of finite Schur marks -/

namespace SixVertexJams.SchurProcess

open GeometricLPP MeasureTheory Matrix
open scoped ENNReal Classical

noncomputable section

def shapeBoundaryHits (r : ℕ) (site : ℕ × ℤ) :
    {word : List Bool} → {s e : Shape} → ℕ → ShapeBoundary word s e → Prop
  | [], _, _, _, _ => False
  | _ :: _, _, _, d, p =>
      (site.1 = d+1 ∧ ∃ i : Fin r, shapeParticles p.1.val r i = site.2) ∨
        shapeBoundaryHits r site (d+1) p.2

def ShapeBoundaryHasMark (r : ℕ) (S : Finset (ℕ × ℤ)) {word : List Bool} {s e : Shape}
    (d : ℕ) (p : ShapeBoundary word s e) : Prop :=
  ∃ site ∈ S, shapeBoundaryHits r site d p

theorem shapeBoundaryHits_iff {r : ℕ} {site : ℕ × ℤ} {word : List Bool} {s e : Shape}
    (d : ℕ) (p : ShapeBoundary word s e) :
    shapeBoundaryHits r site d p ↔
      ∃ k shape, 0 < k ∧ (shapeBoundaryVertices p)[k]? = some shape ∧
        site.1 = d+k ∧ ∃ i : Fin r, shapeParticles shape r i = site.2 := by
  induction word generalizing s d with
  | nil =>
    simp only [shapeBoundaryHits, shapeBoundaryVertices, false_iff, not_exists]
    intro k shape h
    obtain ⟨hK,h⟩ := h
    cases k with
    | zero => omega
    | succ k => simp at h
  | cons b word ih =>
    obtain ⟨⟨mid,he⟩,tail⟩ := p
    change (_ ∨ shapeBoundaryHits r site (d+1) tail) ↔
      ∃ k shape, 0 < k ∧ (s :: shapeBoundaryVertices tail)[k]? = some shape ∧
        site.1 = d+k ∧ ∃ i : Fin r, shapeParticles shape r i = site.2
    rw [ih]
    constructor
    · rintro (⟨hTime,i,hI⟩ | ⟨k,shape,hpos,hget,hTime,i,hI⟩)
      · exact ⟨1,mid,by omega,by cases word <;> rfl,hTime,i,hI⟩
      · exact ⟨k+1,shape,by omega,hget,by omega,i,hI⟩
    · rintro ⟨k,shape,hpos,hget,hTime,i,hI⟩
      cases k with
      | zero => omega
      | succ k =>
        change (shapeBoundaryVertices tail)[k]? = some shape at hget
        by_cases h : k=0
        · subst k
          have hmid : shape = mid := by cases word <;> simpa [shapeBoundaryVertices] using hget.symm
          subst shape
          exact Or.inl ⟨by omega,i,hI⟩
        · exact Or.inr ⟨k,shape,by omega,hget,by omega,i,hI⟩

theorem shapeBoundaryHasMark_iff {r : ℕ} {S : Finset (ℕ × ℤ)} {word : List Bool} {s e : Shape}
    (d : ℕ) (p : ShapeBoundary word s e) :
    ShapeBoundaryHasMark r S d p ↔
      ∃ k shape, 0 < k ∧ (shapeBoundaryVertices p)[k]? = some shape ∧
        ∃ i : Fin r, (d+k,shapeParticles shape r i) ∈ S := by
  constructor
  · rintro ⟨⟨time,x⟩,hS,h⟩
    obtain ⟨k,shape,hk,hget,hTime,i,hI⟩ := (shapeBoundaryHits_iff d p).mp h
    change time = d+k at hTime
    change shapeParticles shape r i = x at hI
    exact ⟨k,shape,hk,hget,i,hTime ▸ hI ▸ hS⟩
  · rintro ⟨k,shape,hk,hget,i,hS⟩
    exact ⟨_,hS,(shapeBoundaryHits_iff d p).mpr ⟨k,shape,hk,hget,rfl,i,rfl⟩⟩

private theorem shapeBoundaryHasMark_cons (r : ℕ) (S : Finset (ℕ × ℤ)) (d : ℕ)
    {b : Bool} {word : List Bool} {s e : Shape} (p : ShapeBoundary (b :: word) s e) :
    ShapeBoundaryHasMark r S d p ↔
      (∃ i : Fin r, (d+1,shapeParticles p.1.val r i) ∈ S) ∨ ShapeBoundaryHasMark r S (d+1) p.2 := by
  constructor
  · rintro ⟨⟨time,x⟩,hS,h⟩
    rcases h with ⟨hTime,i,hI⟩ | h
    · change time = d+1 at hTime
      change shapeParticles p.1.val r i = x at hI
      exact Or.inl ⟨i,hTime ▸ hI ▸ hS⟩
    · exact Or.inr ⟨_,hS,h⟩
  · rintro (⟨i,hS⟩ | ⟨site,hS,h⟩)
    · exact ⟨_,hS,Or.inl ⟨rfl,i,rfl⟩⟩
    · exact ⟨site,hS,Or.inr h⟩

theorem shapeBoundaryVisits_eq_indicator_void (r : ℕ) (S : Finset (ℕ × ℤ))
    {word : List Bool} {s e : Shape} (d : ℕ) (p : ShapeBoundary word s e) :
    shapeBoundaryVisits r S (-1) d p = if ShapeBoundaryHasMark r S d p then 0 else 1 := by
  classical
  induction word generalizing s d with
  | nil => simp [shapeBoundaryVisits, ShapeBoundaryHasMark, shapeBoundaryHits]
  | cons b word ih =>
    rw [shapeBoundaryHasMark_cons, shapeBoundaryVisits, ih]
    by_cases h : ∃ i : Fin r, (d+1,shapeParticles p.1.val r i) ∈ S
    · obtain ⟨i,hi⟩ := h
      rw [if_pos (Or.inl ⟨i,hi⟩), Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
      simp
    · have hNo (i : Fin r) : (d+1,shapeParticles p.1.val r i) ∉ S :=
        fun hx => h ⟨i,hx⟩
      simp [hNo]

private theorem shapeBoundaryHits_false_of_le {r : ℕ} {site : ℕ × ℤ} {word : List Bool} {s e : Shape}
    (d : ℕ) (p : ShapeBoundary word s e) (h : site.1 ≤ d) :
    ¬ shapeBoundaryHits r site d p := by
  intro hp
  obtain ⟨k,_,hk,_,he,_⟩ := (shapeBoundaryHits_iff d p).mp hp
  omega

private theorem shapeBoundaryVisits_singleton_of_le (r : ℕ) (site : ℕ × ℤ)
    {word : List Bool} {s e : Shape} (t : ℝ) (d : ℕ) (p : ShapeBoundary word s e)
    (h : site.1 ≤ d) :
    shapeBoundaryVisits r {site} t d p = 1 := by
  classical
  induction word generalizing s d with
  | nil => rfl
  | cons b word ih =>
    rw [shapeBoundaryVisits, ih _ _ (by omega)]
    have hn (i : Fin r) : (d+1,shapeParticles p.1.val r i) ∉ ({site} : Finset (ℕ × ℤ)) := by
      intro hm
      have he := congrArg Prod.fst (Finset.mem_singleton.mp hm)
      omega
    simp [hn]

theorem shapeBoundaryVisits_eq_one_add_indicator_singleton (r : ℕ) (site : ℕ × ℤ)
    {word : List Bool} {s e : Shape} (d : ℕ) (p : ShapeBoundary word s e) :
    shapeBoundaryVisits r {site} 1 d p = 1 + if shapeBoundaryHits r site d p then 1 else 0 := by
  classical
  induction word generalizing s d with
  | nil => simp [shapeBoundaryVisits, shapeBoundaryHits]
  | cons b word ih =>
    have hAnti : Antitone p.1.val := by
      cases b
      · exact ShapeInterlaces.inner_antitone p.1.property
      · exact ShapeInterlaces.outer_antitone p.1.property
    rw [shapeBoundaryVisits]
    by_cases hTime : site.1 = d+1
    · rw [shapeBoundaryVisits_singleton_of_le r site 1 (d+1) p.2 hTime.le, mul_one]
      have hNo := shapeBoundaryHits_false_of_le (r := r) (site := site) (d+1) p.2 hTime.le
      simp only [shapeBoundaryHits, hTime, true_and, hNo, or_false]
      by_cases h : ∃ i : Fin r, shapeParticles p.1.val r i = site.2
      · obtain ⟨i,hi⟩ := h
        have hm : (d+1,shapeParticles p.1.val r i) ∈ ({site} : Finset (ℕ × ℤ)) :=
          Finset.mem_singleton.mpr (Prod.ext hTime.symm hi)
        rw [if_pos ⟨i,hi⟩, Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
        · norm_num [hm, ENNReal.ofReal_add]
        · intro j _ hj
          have hNot : (d+1,shapeParticles p.1.val r j) ∉ ({site} : Finset (ℕ × ℤ)) := by
            intro hm'
            have he := congrArg Prod.snd (Finset.mem_singleton.mp hm')
            exact hj ((strictAnti_shapeParticles hAnti r).injective (he.trans hi.symm))
          simp only [hNot, if_false]
      · have hNot (i : Fin r) : (d+1,shapeParticles p.1.val r i) ∉ ({site} : Finset (ℕ × ℤ)) :=
          fun hm => h ⟨i,congrArg Prod.snd (Finset.mem_singleton.mp hm)⟩
        simp [h,hNot]
    · have hNot (i : Fin r) : (d+1,shapeParticles p.1.val r i) ∉ ({site} : Finset (ℕ × ℤ)) :=
        fun hm => hTime (congrArg Prod.fst (Finset.mem_singleton.mp hm)).symm
      simp only [shapeBoundaryHits,hTime,false_and,false_or,hNot,if_false,Finset.prod_const_one,
        ENNReal.ofReal_one,one_mul]
      exact ih (d+1) p.2

private theorem arrivalMarkProduct_eq_of_truncated {L r : ℕ} {s : Shape}
    (hs : ShapeTruncated L s) (hr : L ≤ r) (S : Finset (ℕ × ℤ))
    (hS : ∀ q ∈ S, 0 < q.2) (d : ℕ) (t : ℝ) :
    (∏ i : Fin r, if (d,shapeParticles s r i) ∈ S then 1+t else 1) =
      ∏ i : Fin L, if (d,shapeParticles s L i) ∈ S then 1+t else 1 := by
  induction r, hr using Nat.le_induction with
  | base => rfl
  | succ r hr ih =>
    have hLast : (d,shapeParticles s (r+1) (Fin.last r)) ∉ S := by
      intro h
      have h' := hS _ h
      change 0 < (s r : ℤ) - (r:ℤ) at h'
      rw [hs _ hr, Nat.cast_zero] at h'
      omega
    rw [Fin.prod_univ_castSucc, if_neg hLast, mul_one]
    exact ih

theorem shapeBoundaryVisits_eq_of_truncated {L r : ℕ} {word : List Bool} {s e : Shape}
    (hr : L ≤ r) (S : Finset (ℕ × ℤ)) (hS : ∀ q ∈ S, 0 < q.2) (d : ℕ) (t : ℝ)
    (p : ShapeBoundary word s e) (hs : ∀ x ∈ shapeBoundaryVertices p, ShapeTruncated L x) :
    shapeBoundaryVisits r S t d p = shapeBoundaryVisits L S t d p := by
  induction word generalizing s d with
  | nil => rfl
  | cons b word ih =>
    have hCons : ∀ x ∈ s :: shapeBoundaryVertices p.2, ShapeTruncated L x := hs
    have hMid : p.1.val ∈ shapeBoundaryVertices p.2 := by cases word <;> simp [shapeBoundaryVertices]
    rw [shapeBoundaryVisits, shapeBoundaryVisits, arrivalMarkProduct_eq_of_truncated
      (hCons _ (List.mem_cons_of_mem _ hMid)) hr S hS, ih]
    intro x hx
    exact hCons x (List.mem_cons_of_mem _ hx)

theorem shapeBoundaryVisits_rank_stable {r r' : ℕ} {word : List Bool}
    (hr : word.length ≤ r) (hr' : word.length ≤ r') (S : Finset (ℕ × ℤ))
    (hS : ∀ q ∈ S, 0 < q.2) (d : ℕ) (t : ℝ) (p : ShapeBoundary word zeroShape zeroShape) :
    shapeBoundaryVisits r S t d p = shapeBoundaryVisits r' S t d p := by
  have h (x : Shape) (hx : x ∈ shapeBoundaryVertices p) : ShapeTruncated word.length x :=
    shapeBoundaryVertices_truncated p (zeroShape_truncated 0) (by simp) hx
  exact (shapeBoundaryVisits_eq_of_truncated hr S hS d t p h).trans
    (shapeBoundaryVisits_eq_of_truncated hr' S hS d t p h).symm

def geometricBulkBoundary {n m k : ℕ} {word : List Bool}
    (plan : BoundaryGrowth (List.replicate n false ++ List.replicate m true) word k)
    (w : Fin n → Fin m → ℕ) : ShapeBoundary word zeroShape zeroShape :=
  let cells := boundaryGrowthCells plan (0,n)
  geometricBoundaryEquiv plan (fun i => gridWeight w (cells i).1 (cells i).2)

theorem geometricBulk_measure_markVoid_eq_det {n m k : ℕ} {word : List Bool}
    (plan : BoundaryGrowth (List.replicate n false ++ List.replicate m true) word k)
    {r : ℕ} (hr : 2*word.length ≤ r) {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (S : Finset (ℕ × ℤ)) (hS : ∀ p ∈ S, 0 < p.2)
    (hTimes : ∀ q ∈ S, 0 < q.1 ∧ q.1 ≤ word.length) :
    let P := geometricBoundarySteps a ha ha' word
    let K := extendedLatticeKernel P S word.length (vacuumDescending r) (vacuumDescending r)
    geometricBulkLaw m n (ENNReal.ofReal (a^2))
      {w | ¬ ShapeBoundaryHasMark r S 0 (geometricBulkBoundary plan w)} =
      ENNReal.ofReal ((1 - K).det) := by
  let P := geometricBoundarySteps a ha ha' word
  let K := extendedLatticeKernel P S word.length (vacuumDescending r) (vacuumDescending r)
  let E : Set (Fin n → Fin m → ℕ) :=
    {w | ¬ ShapeBoundaryHasMark r S 0 (geometricBulkBoundary plan w)}
  let μ := geometricBulkLaw m n (ENNReal.ofReal (a^2))
  have hMeas : MeasurableSet E := (Set.to_countable E).measurableSet
  have hI (w : Fin n → Fin m → ℕ) : shapeBoundaryVisits r S (-1) 0 (geometricBulkBoundary plan w) =
      E.indicator (1 : (Fin n → Fin m → ℕ) → ℝ≥0∞) w := by
    rw [shapeBoundaryVisits_eq_indicator_void]
    by_cases h : ShapeBoundaryHasMark r S 0 (geometricBulkBoundary plan w) <;> simp [E,h]
  have h := geometricBulk_lintegral_visits_eq_det plan hr ha ha' S hS (-1) (by norm_num) hTimes
  change (∫⁻ w, shapeBoundaryVisits r S (-1) 0 (geometricBulkBoundary plan w) ∂μ) =
    ENNReal.ofReal ((1 + K * Matrix.diagonal (fun _ : S => -1)).det) at h
  simp_rw [hI] at h
  rw [lintegral_indicator_one hMeas] at h
  have hD : K * Matrix.diagonal (fun _ : S => -1) = -K := by
    ext i j
    simp [Matrix.mul_diagonal]
  exact (by simpa only [hD, ← sub_eq_add_neg] using h : μ E = _)

theorem geometricBulk_one_add_measure_mark_eq_det {n m k : ℕ} {word : List Bool}
    (plan : BoundaryGrowth (List.replicate n false ++ List.replicate m true) word k)
    {r : ℕ} (hr : 2*word.length ≤ r) {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (site : ℕ × ℤ) (hSite : 0 < site.2) (hTime : 0 < site.1 ∧ site.1 ≤ word.length) :
    let S : Finset (ℕ × ℤ) := {site}
    let p : S := ⟨site,Finset.mem_singleton.mpr rfl⟩
    let P := geometricBoundarySteps a ha ha' word
    let K := extendedLatticeKernel P S word.length (vacuumDescending r) (vacuumDescending r)
    1 + geometricBulkLaw m n (ENNReal.ofReal (a^2))
      {w | shapeBoundaryHits r site 0 (geometricBulkBoundary plan w)} =
      ENNReal.ofReal (1 + K p p) := by
  let S : Finset (ℕ × ℤ) := {site}
  let p : S := ⟨site,Finset.mem_singleton.mpr rfl⟩
  let P := geometricBoundarySteps a ha ha' word
  let K := extendedLatticeKernel P S word.length (vacuumDescending r) (vacuumDescending r)
  let E : Set (Fin n → Fin m → ℕ) :=
    {w | shapeBoundaryHits r site 0 (geometricBulkBoundary plan w)}
  let μ := geometricBulkLaw m n (ENNReal.ofReal (a^2))
  have hRatio : ENNReal.ofReal (a^2) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by nlinarith only [ha,ha', mul_pos ha (sub_pos.mpr ha')])
  haveI := isProbabilityMeasure_geometricBulkLaw m n hRatio
  have hMeas : MeasurableSet E := (Set.to_countable E).measurableSet
  have hI (w : Fin n → Fin m → ℕ) : shapeBoundaryVisits r S 1 0 (geometricBulkBoundary plan w) =
      1 + E.indicator (1 : (Fin n → Fin m → ℕ) → ℝ≥0∞) w := by
    change shapeBoundaryVisits r {site} 1 0 _ = _
    rw [shapeBoundaryVisits_eq_one_add_indicator_singleton]
    by_cases h : shapeBoundaryHits r site 0 (geometricBulkBoundary plan w) <;> simp [E,h]
  have h := geometricBulk_lintegral_visits_eq_det plan hr ha ha' S
    (by simp [S,hSite]) 1 (by norm_num) (by simp [S,hTime])
  change (∫⁻ w, shapeBoundaryVisits r S 1 0 (geometricBulkBoundary plan w) ∂μ) =
    ENNReal.ofReal ((1 + K * Matrix.diagonal (fun _ : S => 1)).det) at h
  simp_rw [hI] at h
  rw [lintegral_add_left measurable_const, lintegral_one, measure_univ, lintegral_indicator_one hMeas] at h
  haveI : Subsingleton S := ⟨fun x y => Subtype.ext ((Finset.mem_singleton.mp x.property).trans
    (Finset.mem_singleton.mp y.property).symm)⟩
  rw [show Matrix.diagonal (fun _ : S => (1:ℝ)) = 1 from Matrix.diagonal_one,
    mul_one, Matrix.det_eq_elem_of_subsingleton _ p, Matrix.add_apply, Matrix.one_apply_eq] at h
  exact h

/-- A kernel entry depends on its two sites and the underlying boundary,
independently of the set of marked sites used to index the matrix. -/
theorem extendedLatticeKernel_apply_eq_of_sites {r : ℕ} (P : ℕ → LatticeTransfer)
    {S S' : Finset (ℕ × ℤ)} (T : ℕ) (x y : Fin r → ℤ)
    (p q : S) (p' q' : S') (hp : p.val = p'.val) (hq : q.val = q'.val) :
    extendedLatticeKernel P S T x y p q = extendedLatticeKernel P S' T x y p' q' := by
  simp only [extendedLatticeKernel, latticeRightMatrix, latticeLeftMatrix, latticeForwardMatrix,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, hp, hq]

theorem geometricBulk_measureReal_mark_eq_kernel {n m k : ℕ} {word : List Bool}
    (plan : BoundaryGrowth (List.replicate n false ++ List.replicate m true) word k)
    {r : ℕ} (hr : 2*word.length ≤ r) {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (S : Finset (ℕ × ℤ)) (p : S) (hSite : 0 < p.val.2)
    (hTime : 0 < p.val.1 ∧ p.val.1 ≤ word.length) :
    let P := geometricBoundarySteps a ha ha' word
    let K := extendedLatticeKernel P S word.length (vacuumDescending r) (vacuumDescending r)
    (geometricBulkLaw m n (ENNReal.ofReal (a^2))).real
      {w | shapeBoundaryHits r p.val 0 (geometricBulkBoundary plan w)} = K p p := by
  let P := geometricBoundarySteps a ha ha' word
  let S' : Finset (ℕ × ℤ) := {p.val}
  let p' : S' := ⟨p.val, Finset.mem_singleton.mpr rfl⟩
  let K' := extendedLatticeKernel P S' word.length (vacuumDescending r) (vacuumDescending r)
  let E : Set (Fin n → Fin m → ℕ) :=
    {w | shapeBoundaryHits r p.val 0 (geometricBulkBoundary plan w)}
  let μ := geometricBulkLaw m n (ENNReal.ofReal (a^2))
  have hRatio : ENNReal.ofReal (a^2) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by nlinarith only [ha,ha', mul_pos ha (sub_pos.mpr ha')])
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_geometricBulkLaw m n hRatio
  have h : 1 + μ E = ENNReal.ofReal (1 + K' p' p') :=
    geometricBulk_one_add_measure_mark_eq_det plan hr ha ha' p.val hSite hTime
  have hPos : 0 < 1 + K' p' p' := ENNReal.ofReal_pos.mp (by rw [← h]; positivity)
  have hR := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add ENNReal.one_ne_top (measure_ne_top _ _), ENNReal.toReal_one,
    ENNReal.toReal_ofReal hPos.le] at hR
  have hK : μ.real E = K' p' p' := by simpa only [Measure.real, add_right_inj] using hR
  exact hK.trans (extendedLatticeKernel_apply_eq_of_sites P _ _ _ p' p' p p rfl rfl)

end

end SixVertexJams.SchurProcess
