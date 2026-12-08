import SixVertexJams.SchurGeometricMarkEvents
import SixVertexJams.GeometricSchurExitFront
import SixVertexJams.GeometricGapBandComparison

/-! # Marked particle events on the geometric exit front -/

namespace SixVertexJams.GeometricLPP

open SchurProcess MeasureTheory Matrix
open scoped ENNReal Classical

noncomputable section

abbrev geometricLShapePlan (N : ℕ) :=
  boundaryGrowthOfCounts (geometricLShapeWord_count N false) (geometricLShapeWord_count N true)

private theorem boundaryAgrees_getElem?_shapeBoundaryVertices {G : ℕ → ℕ → Shape}
    {word : List Bool} {s e : Shape} {p : ℕ × ℕ} {z : ShapeBoundary word s e}
    (h : boundaryAgrees G p z) (i : ℕ) (hi : i ≤ word.length) :
    (shapeBoundaryVertices z)[i]? =
      some (G (boundaryPosition (word.take i) p).1 (boundaryPosition (word.take i) p).2) := by
  induction word generalizing s p i with
  | nil =>
    have he : i = 0 := by simpa using hi
    subst i
    simpa [shapeBoundaryVertices, boundaryPosition] using congrArg some (boundaryAgrees_left h)
  | cons b word ih =>
    cases i with
    | zero =>
      simpa [shapeBoundaryVertices, boundaryPosition] using congrArg some (boundaryAgrees_left h)
    | succ i =>
      have h' : boundaryAgrees G (boundaryStep b p) z.2 :=
        (show s = G p.1 p.2 ∧ boundaryAgrees G (boundaryStep b p) z.2 from h).2
      simpa only [shapeBoundaryVertices, List.getElem?_cons_succ, List.take_succ_cons, boundaryPosition]
        using ih h' i (Nat.le_of_succ_le_succ hi)

def exitBulkLatticeShape {n : ℕ} (a : AxisEntrance n n) (w : Fin (n+1) → Fin (n+1) → ℕ) : Shape :=
  rskGridShape (gridWeight w) (exitBulkWidth a) (exitBulkRows a)

theorem geometricLShapeBoundary_getElem?_exitBulkFrontCut {n : ℕ}
    (a : AxisEntrance n n) (w : Fin (n+1) → Fin (n+1) → ℕ) :
    (shapeBoundaryVertices (geometricBulkBoundary (geometricLShapePlan (n+1)).2 w))[exitBulkFrontCut a]? =
      some (exitBulkLatticeShape a w) := by
  have h := geometricBoundaryEquiv_agrees_grid (geometricLShapePlan (n+1)).2 (gridWeight w)
  simpa only [geometricBulkBoundary, boundaryPosition_exitBulkFrontCut, exitBulkLatticeShape]
    using boundaryAgrees_getElem?_shapeBoundaryVertices h _ (exitBulkFrontCut_range a).2

def exitBulkLatticeParticle {n : ℕ} (r : ℕ) (a : AxisEntrance n n)
    (w : Fin (n+1) → Fin (n+1) → ℕ) (i : Fin r) : ℤ :=
  shapeParticles (exitBulkLatticeShape a w) r i

def exitBulkLatticeMarkEvent {n : ℕ} (r : ℕ) (a : AxisEntrance n n) (x : ℤ) :
    Set (Fin (n+1) → Fin (n+1) → ℕ) :=
  {w | ∃ i : Fin r, exitBulkLatticeParticle r a w i = x}

theorem exitBulkLatticeMarkEvent_iff_hits {n : ℕ} (r : ℕ) (a : AxisEntrance n n) (x : ℤ)
    (w : Fin (n+1) → Fin (n+1) → ℕ) :
    w ∈ exitBulkLatticeMarkEvent r a x ↔ shapeBoundaryHits r (exitBulkFrontCut a,x) 0
      (geometricBulkBoundary (geometricLShapePlan (n+1)).2 w) := by
  have hGet := geometricLShapeBoundary_getElem?_exitBulkFrontCut a w
  constructor
  · rintro ⟨i,hi⟩
    exact (shapeBoundaryHits_iff _ _).mpr
      ⟨_,_,(exitBulkFrontCut_range a).1,hGet,(Nat.zero_add _).symm,i,hi⟩
  · intro h
    obtain ⟨j,s,_,hget,ht,i,hi⟩ := (shapeBoundaryHits_iff _ _).mp h
    change exitBulkFrontCut a = 0+j at ht
    rw [Nat.zero_add] at ht
    subst j
    rw [hGet] at hget
    refine ⟨i,?_⟩
    unfold exitBulkLatticeParticle
    rw [Option.some.inj hget]
    exact hi

theorem exitBulkLatticeMarkEvent_top {n : ℕ} {r : ℕ} (hr : 0 < r) (a : AxisEntrance n n)
    (w : Fin (n+1) → Fin (n+1) → ℕ) :
    w ∈ exitBulkLatticeMarkEvent r a (exitBulkHeight w a : ℤ) := by
  refine ⟨⟨0,hr⟩,?_⟩
  simp [exitBulkLatticeParticle, exitBulkLatticeShape, shapeParticles, exitBulkHeight_eq_rskFrontTop]

theorem exitBulkLatticeMarkEvent_le_top {n r : ℕ} (a : AxisEntrance n n)
    (x : ℤ) (w : Fin (n+1) → Fin (n+1) → ℕ) (h : w ∈ exitBulkLatticeMarkEvent r a x) :
    x ≤ (exitBulkHeight w a : ℤ) := by
  obtain ⟨i,hi⟩ := h
  have hle : exitBulkLatticeShape a w i.val ≤ exitBulkLatticeShape a w 0 :=
    rskGridShape_antitone _ _ _ (Nat.zero_le _)
  rw [exitBulkHeight_eq_rskFrontTop]
  change x ≤ ((exitBulkLatticeShape a w 0 : ℕ) : ℤ)
  change ((exitBulkLatticeShape a w i.val:ℕ):ℤ) - (i.val:ℤ) = x at hi
  omega

def exitBulkBandSites {n : ℕ} {I : Type*} [Fintype I] (a : I → AxisEntrance n n)
    (level : I → ℤ) (cap : ℕ) : Finset (ℕ × ℤ) :=
  (Finset.univ : Finset (I × Fin (cap+1))).image fun i =>
    (exitBulkFrontCut (a i.1),level i.1+1+(i.2.val:ℤ))

theorem mem_exitBulkBandSites_iff {n : ℕ} {I : Type*} [Fintype I] (a : I → AxisEntrance n n)
    (level : I → ℤ) (cap : ℕ) (p : ℕ × ℤ) :
    p ∈ exitBulkBandSites a level cap ↔
      ∃ (i : I) (k : Fin (cap+1)), (exitBulkFrontCut (a i),level i+1+(k.val:ℤ)) = p := by
  simp [exitBulkBandSites]

theorem exitBulkGapBand_eq_markVoid {n : ℕ} {I : Type*} [Fintype I]
    (r : ℕ) (a : I → AxisEntrance n n) (level : I → ℤ) (cap : ℕ) :
    latticeGapBandEvent (fun i x => exitBulkLatticeMarkEvent r (a i) x) level cap =
      {w | ¬ ShapeBoundaryHasMark r (exitBulkBandSites a level cap) 0
        (geometricBulkBoundary (geometricLShapePlan (n+1)).2 w)} := by
  ext w
  change (∀ i (k : Fin (cap+1)), w ∉ exitBulkLatticeMarkEvent r (a i) (level i+1+(k.val:ℤ))) ↔
    ¬ ∃ p ∈ exitBulkBandSites a level cap, shapeBoundaryHits r p 0
      (geometricBulkBoundary (geometricLShapePlan (n+1)).2 w)
  constructor
  · rintro h ⟨p,hMem,hMark⟩
    obtain ⟨i,k,rfl⟩ := (mem_exitBulkBandSites_iff a level cap p).mp hMem
    exact h i k ((exitBulkLatticeMarkEvent_iff_hits _ _ _ _).mpr hMark)
  · intro h i k hMark
    let p := (exitBulkFrontCut (a i),level i+1+(k.val:ℤ))
    exact h ⟨p,(mem_exitBulkBandSites_iff a level cap p).mpr ⟨i,k,rfl⟩,
      (exitBulkLatticeMarkEvent_iff_hits _ _ _ _).mp hMark⟩

theorem exitBulkGapBand_measure_eq_det {n : ℕ} {I : Type*} [Fintype I]
    {r : ℕ} (hr : 2*(geometricLShapeWord (n+1)).length ≤ r) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (a : I → AxisEntrance n n) (level : I → ℤ) (hLevel : ∀ i, 0 ≤ level i) (cap : ℕ) :
    let S := exitBulkBandSites a level cap
    let word := geometricLShapeWord (n+1)
    let P := geometricBoundarySteps q hq hq₁ word
    let K := extendedLatticeKernel P S word.length (vacuumDescending r) (vacuumDescending r)
    geometricBulkLaw (n+1) (n+1) (ENNReal.ofReal q * ENNReal.ofReal q)
      (latticeGapBandEvent (fun i x => exitBulkLatticeMarkEvent r (a i) x) level cap) =
      ENNReal.ofReal ((1-K).det) := by
  have hPos : ∀ p ∈ exitBulkBandSites a level cap, 0 < p.2 := by
    intro p hp
    obtain ⟨i,k,rfl⟩ := (mem_exitBulkBandSites_iff a level cap p).mp hp
    have h := hLevel i
    omega
  have hTimes : ∀ p ∈ exitBulkBandSites a level cap, 0 < p.1 ∧ p.1 ≤ (geometricLShapeWord (n+1)).length := by
    intro p hp
    obtain ⟨i,k,rfl⟩ := (mem_exitBulkBandSites_iff a level cap p).mp hp
    exact exitBulkFrontCut_range (a i)
  dsimp only
  rw [exitBulkGapBand_eq_markVoid, ← ENNReal.ofReal_mul hq.le, ← pow_two]
  exact geometricBulk_measure_markVoid_eq_det (geometricLShapePlan (n+1)).2 hr hq hq₁ _ hPos hTimes

theorem exitBulkLatticeMark_measureReal_eq_kernel {n r : ℕ}
    (hr : 2*(geometricLShapeWord (n+1)).length ≤ r) {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (a : AxisEntrance n n) (x : ℤ) (hx : 0 < x) (S : Finset (ℕ × ℤ)) (hS : (exitBulkFrontCut a,x) ∈ S) :
    let word := geometricLShapeWord (n+1)
    let P := geometricBoundarySteps q hq hq₁ word
    let K := extendedLatticeKernel P S word.length (vacuumDescending r) (vacuumDescending r)
    let p : S := ⟨(exitBulkFrontCut a,x),hS⟩
    (geometricBulkLaw (n+1) (n+1) (ENNReal.ofReal q * ENNReal.ofReal q)).real
      (exitBulkLatticeMarkEvent r a x) = K p p := by
  have hE : exitBulkLatticeMarkEvent r a x = {w | shapeBoundaryHits r (exitBulkFrontCut a,x) 0
      (geometricBulkBoundary (geometricLShapePlan (n+1)).2 w)} :=
    Set.ext (exitBulkLatticeMarkEvent_iff_hits r a x)
  dsimp only
  rw [hE, ← ENNReal.ofReal_mul hq.le, ← pow_two]
  exact geometricBulk_measureReal_mark_eq_kernel (geometricLShapePlan (n+1)).2 hr hq hq₁ S ⟨_,hS⟩ hx
    (exitBulkFrontCut_range a)

end

end SixVertexJams.GeometricLPP
