import SixVertexJams.GeometricSchurKernel
import SixVertexJams.GeometricLPPBulkBandError

/-! # Identify the geometric Schur contour kernel at the manuscript's exits -/

namespace SixVertexJams.GeometricLPP

open SchurProcess Matrix Filter MeasureTheory
open scoped Topology Classical

noncomputable section

theorem geometricContourFrontKernel_apply_exitSites {n : ℕ} (q R V : ℝ)
    (S : Finset (ℕ × ℤ)) (i j : S) (a b : AxisEntrance n n) (x y : ℤ)
    (hi : i.val = (exitBulkFrontCut a,x)) (hj : j.val = (exitBulkFrontCut b,y)) :
    geometricContourFrontKernel q (geometricLShapeWord (n+1)) (n+1) S R V i j =
      pngIntegerKernel q (exitBulkWidth a) (exitBulkRows a) x (exitBulkWidth b) (exitBulkRows b) y R V := by
  unfold geometricContourFrontKernel pngIntegerKernel
  rw [Matrix.of_apply, hi, hj]
  dsimp only
  rw [show geometricFrontPosition (geometricLShapeWord (n+1)) (n+1) (exitBulkFrontCut a) =
      (exitBulkWidth a,exitBulkRows a) from boundaryPosition_exitBulkFrontCut a,
    show geometricFrontPosition (geometricLShapeWord (n+1)) (n+1) (exitBulkFrontCut b) =
      (exitBulkWidth b,exitBulkRows b) from boundaryPosition_exitBulkFrontCut b]
  simp only [exitBulkFrontCut_lt_iff]

/-- Index the finite marked band by its slice and height offset. -/
def exitBulkBandSitesEquiv {n : ℕ} {I : Type*} [Fintype I]
    (a : I → AxisEntrance n n) (hInj : Function.Injective (exitBulkFrontCut ∘ a))
    (level : I → ℤ) (cap : ℕ) :
    (I × Fin (cap+1)) ≃ (exitBulkBandSites a level cap) := by
  let f (u : I × Fin (cap+1)) : exitBulkBandSites a level cap :=
    ⟨(exitBulkFrontCut (a u.1),level u.1+1+(u.2.val:ℤ)),
      (mem_exitBulkBandSites_iff a level cap _).mpr ⟨u.1,u.2,rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨i,k⟩ ⟨j,l⟩ h
    have h' : (exitBulkFrontCut (a i),level i+1+(k.val:ℤ)) =
        (exitBulkFrontCut (a j),level j+1+(l.val:ℤ)) := congrArg Subtype.val h
    have hi : i=j := hInj (congrArg Prod.fst h')
    subst j
    have hk : k=l := Fin.ext (by
      have h₂ := congrArg Prod.snd h'
      dsimp only at h₂
      omega)
    subst l
    rfl
  · intro u
    obtain ⟨i,k,h⟩ := (mem_exitBulkBandSites_iff a level cap u.val).mp u.property
    exact ⟨(i,k), Subtype.ext h⟩

lemma exitBulkBandSitesEquiv_val {n : ℕ} {I : Type*} [Fintype I]
    (a : I → AxisEntrance n n) (hInj : Function.Injective (exitBulkFrontCut ∘ a))
    (level : I → ℤ) (cap : ℕ) (u : I × Fin (cap+1)) :
    (exitBulkBandSitesEquiv a hInj level cap u).val =
      (exitBulkFrontCut (a u.1),level u.1+1+(u.2.val:ℤ)) := rfl

theorem det_exitBulkContourFront_eq_pngBandMatrix {n : ℕ} (q ε c d : ℝ)
    (T : Finset ℝ) (a : T → AxisEntrance n n) (hInj : Function.Injective (exitBulkFrontCut ∘ a))
    (β : T → ℝ) (cap : ℕ) :
    let S := exitBulkBandSites a (curvedBulkLevel q ε T a β) cap
    (1-geometricContourFrontKernel q (geometricLShapeWord (n+1)) (n+1) S (ε*c) (ε*d)).det =
      (1-pngBandMatrix T q ε c d (exitBulkWidth ∘ a) (exitBulkRows ∘ a) β cap).det := by
  let level := curvedBulkLevel q ε T a β
  let S := exitBulkBandSites a level cap
  let e := exitBulkBandSitesEquiv a hInj level cap
  let K := geometricContourFrontKernel q (geometricLShapeWord (n+1)) (n+1) S (ε*c) (ε*d)
  change (1-K).det = _
  rw [← Matrix.det_submatrix_equiv_self e (1-K)]
  change ((1:Matrix S S ℝ).submatrix e e - K.submatrix e e).det = _
  rw [Matrix.submatrix_one_equiv]
  congr 1
  congr 1
  ext i j
  change K (e i) (e j) = _
  unfold K
  rw [geometricContourFrontKernel_apply_exitSites q (ε*c) (ε*d) S (e i) (e j) (a i.1) (a j.1) _ _
    (exitBulkBandSitesEquiv_val a hInj level cap i) (exitBulkBandSitesEquiv_val a hInj level cap j)]
  dsimp only [pngBandMatrix, Function.comp_apply]
  rw [curvedBulkLevel_add_band, curvedBulkLevel_add_band]

theorem exitBulkLatticeMark_measureReal_eq_contour {n : ℕ} {q R V : ℝ} (hq : 0 < q) (h₁ : q < 1)
    (hR : q*Real.exp R < 1) (hR' : q*Real.exp (-R) < 1)
    (hV : q*Real.exp V < 1) (hV' : q*Real.exp (-V) < 1) (hRV : 0 < R+V)
    (a : AxisEntrance n n) (x : ℤ) (hx : 0 < x) :
    (geometricBulkLaw (n+1) (n+1) (diagonalBulkParameter q)).real
      (exitBulkLatticeMarkEvent (n+1) a x) =
      pngIntegerKernel q (exitBulkWidth a) (exitBulkRows a) x (exitBulkWidth a) (exitBulkRows a) x R V := by
  let word := geometricLShapeWord (n+1)
  let S : Finset (ℕ × ℤ) := {(exitBulkFrontCut a,x)}
  have hp : (exitBulkFrontCut a,x) ∈ S := Finset.mem_singleton_self _
  let p : S := ⟨_,hp⟩
  have hT : ∀ u ∈ S, u.1 ≤ word.length := by
    intro u hu
    rw [Finset.mem_singleton.mp hu]
    exact (exitBulkFrontCut_range a).2
  have h := tendsto_geometricExtendedLatticeKernel_diagonal hq h₁ word (n+1)
    (geometricLShapeWord_count _ _) (geometricLShapeWord_count _ _) S hT hR hR' hV hV' hRV p
  rw [geometricContourFrontKernel_apply_exitSites q R V S p p a a x x rfl rfl] at h
  exact exitBulkLatticeMark_measureReal_eq_of_tendsto hq h₁ a hx S hp h

/-- The exact void probability for the finite band is its contour determinant. -/
theorem exitBulkGapBand_measureReal_eq_contour {n : ℕ} {q ε c d : ℝ} (hq : 0 < q) (h₁ : q < 1)
    (hR : q*Real.exp (ε*c) < 1) (hR' : q*Real.exp (-(ε*c)) < 1)
    (hV : q*Real.exp (ε*d) < 1) (hV' : q*Real.exp (-(ε*d)) < 1) (hRV : 0 < ε*c+ε*d)
    (T : Finset ℝ) (a : T → AxisEntrance n n) (hInj : Function.Injective (exitBulkFrontCut ∘ a))
    (β : T → ℝ) (hLevel : ∀ t : T, 0 ≤ curvedBulkLevel q ε T a β t) (cap : ℕ) :
    (geometricBulkLaw (n+1) (n+1) (diagonalBulkParameter q)).real
      (latticeGapBandEvent (fun t x => exitBulkLatticeMarkEvent (n+1) (a t) x)
        (curvedBulkLevel q ε T a β) cap) =
      (1-pngBandMatrix T q ε c d (exitBulkWidth ∘ a) (exitBulkRows ∘ a) β cap).det := by
  let word := geometricLShapeWord (n+1)
  let level := curvedBulkLevel q ε T a β
  let S := exitBulkBandSites a level cap
  have hTimes : ∀ p ∈ S, 0 < p.1 ∧ p.1 ≤ word.length := by
    intro p hp
    obtain ⟨t,k,rfl⟩ := (mem_exitBulkBandSites_iff a level cap p).mp hp
    exact exitBulkFrontCut_range (a t)
  have hK := tendsto_det_one_sub_geometricExtendedLatticeKernel hq h₁ word (n+1)
    (geometricLShapeWord_count _ _) (geometricLShapeWord_count _ _) S (fun p hp => (hTimes p hp).2)
    hR hR' hV hV' hRV
  have hNonneg : ∀ᶠ r : ℕ in atTop,
      0 ≤ (1 - extendedLatticeKernel (geometricBoundarySteps q hq h₁ word) S word.length
        (vacuumDescending r) (vacuumDescending r)).det := Eventually.of_forall fun r =>
    det_one_sub_geometricExtendedLatticeKernel_nonneg hq h₁ word (n+1) r
      (geometricLShapeWord_count _ _) (geometricLShapeWord_count _ _) S hTimes
  exact (exitBulkGapBand_measureReal_eq_of_tendsto hq h₁ a level hLevel cap hK hNonneg).trans
    (det_exitBulkContourFront_eq_pngBandMatrix q ε c d T a hInj β cap)

end

end SixVertexJams.GeometricLPP
