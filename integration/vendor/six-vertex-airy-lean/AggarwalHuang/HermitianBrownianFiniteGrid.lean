import AggarwalHuang.HermitianBrownianIncrements

/-!
# Exact finite-grid law of the actual Hermitian Brownian eigenvalue process

The initial matrix and the consecutive independent Gaussian
increments reconstruct every observation on a finite mesh.  The
entire spectral grid therefore has the pushforward of the actual
product increment law, rather than only the correct one-point laws.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson

noncomputable section

def hermitianIncrementPositions {n : ℕ} : {m : ℕ} → HermitianCoordinates n →
    (Fin m → HermitianCoordinates n) → (Fin (m+1) → HermitianCoordinates n)
  | 0,X,_ => fun _ => X
  | m+1,X,z =>
    let P := hermitianIncrementPositions X (fun i : Fin m => z i.castSucc)
    Fin.lastCases (P (Fin.last m)+z (Fin.last m)) P

theorem continuous_hermitianIncrementPositions {n m : ℕ} (X : HermitianCoordinates n) :
    Continuous (fun z : Fin m → HermitianCoordinates n => hermitianIncrementPositions X z) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    have hPrefix : Continuous (fun z : Fin (m+1) → HermitianCoordinates n =>
        hermitianIncrementPositions X (fun i : Fin m => z i.castSucc)) :=
      ih.comp (continuous_pi fun i => continuous_apply i.castSucc)
    apply continuous_pi
    intro k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp only [hermitianIncrementPositions, Fin.lastCases_last]
      have hLast : Continuous (fun z : Fin (m+1) → HermitianCoordinates n =>
          hermitianIncrementPositions X (fun i : Fin m => z i.castSucc) (Fin.last m)) :=
        (continuous_apply (Fin.last m)).comp hPrefix
      exact hLast.add (continuous_apply (Fin.last m))
    · simpa only [hermitianIncrementPositions, Fin.lastCases_castSucc, Function.comp_def] using
        (continuous_apply i).comp hPrefix

theorem hermitianBrownianMeshIncrements_reconstruct {n m : ℕ}
    (T : ℝ) (X : HermitianCoordinates n) (u : Fin (m+1) → UnitTime)
    (hStart : u 0=unitTimeZero) (f : HermitianBrownianDrivers n)
    (hZero : ∀ j,f j unitTimeZero=0) :
    ∀ k,hermitianIncrementPositions X (hermitianBrownianMeshIncrements T u f) k=
      X+Real.sqrt T • hermitianBrownianCoordinateAt f (u k) := by
  induction m with
  | zero =>
    intro k
    have hk : k=0 := Fin.ext (by omega)
    subst k
    rw [hStart]
    change X=X+Real.sqrt T • hermitianBrownianCoordinateAt f unitTimeZero
    have hC : hermitianBrownianCoordinateAt f unitTimeZero=0 := funext hZero
    rw [hC,smul_zero,add_zero]
  | succ m ih =>
    let v : Fin (m+1) → UnitTime := fun i => u i.castSucc
    have hvStart : v 0=unitTimeZero := hStart
    have hRec := ih v hvStart
    intro k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp only [hermitianIncrementPositions,Fin.lastCases_last]
      change hermitianIncrementPositions X (hermitianBrownianMeshIncrements T v f)
        (Fin.last m)+hermitianBrownianMeshIncrements T u f (Fin.last m)=_
      rw [hRec]
      funext j
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hermitianBrownianCoordinateAt,
        hermitianBrownianMeshIncrements,meshIncrements,v,Fin.succ_last]
      ring
    · simp only [hermitianIncrementPositions,Fin.lastCases_castSucc]
      change hermitianIncrementPositions X (hermitianBrownianMeshIncrements T v f) i=_
      exact hRec i

def hermitianGaussianGridSample {n m : ℕ} (x : closedChamber n)
    (z : Fin m → HermitianCoordinates n) (k : Fin (m+1)) : Fin n → ℝ :=
  hermitianCoordinateSpectrum (hermitianIncrementPositions (diagonalHermitianCoordinates x.val) z k)

theorem continuous_hermitianGaussianGridSample {n m : ℕ} (x : closedChamber n) :
    Continuous (hermitianGaussianGridSample (m := m) x) := by
  apply continuous_pi
  intro k
  exact continuous_hermitianCoordinateSpectrum.comp ((continuous_apply k).comp
    (continuous_hermitianIncrementPositions (diagonalHermitianCoordinates x.val)))

def hermitianBrownianGridObservation {n m : ℕ} (u : Fin (m+1) → UnitTime)
    (p : HermitianBrownianEigenPath n) (k : Fin (m+1)) : Fin n → ℝ := p (u k)

theorem continuous_hermitianBrownianGridObservation {n m : ℕ} (u : Fin (m+1) → UnitTime) :
    Continuous (hermitianBrownianGridObservation (n := n) u) :=
  continuous_pi fun k => continuous_eval_const (u k)

/-- The full observed eigenvalue grid is exactly the spectral image
of independent Gaussian matrix increments. -/
theorem hermitianBrownianEigenMeasure_map_grid {n m : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (x : closedChamber n) (u : Fin (m+1) → UnitTime)
    (hu : Monotone (fun j => (u j:ℝ))) (hStart : u 0=unitTimeZero) :
    (hermitianBrownianEigenMeasure T x).map (hermitianBrownianGridObservation u)=
      (Measure.pi (fun i : Fin m => gaussianCoordinateMeasure (HermitianCoordinate n)
        (T*((u i.succ:ℝ)-(u i.castSucc:ℝ))))).map (hermitianGaussianGridSample x) := by
  have hAE : (hermitianBrownianGridObservation (n := n) u ∘ hermitianBrownianEigenPath T x) =ᵐ[
      hermitianBrownianDriverMeasure n]
      (hermitianGaussianGridSample x ∘ hermitianBrownianMeshIncrements T u) := by
    filter_upwards [hermitianBrownianDriverMeasure_initial_ae n] with f hf
    funext k
    change hermitianCoordinateSpectrum (diagonalHermitianCoordinates x.val+
      Real.sqrt T • hermitianBrownianCoordinateAt f (u k))=
      hermitianCoordinateSpectrum (hermitianIncrementPositions (diagonalHermitianCoordinates x.val)
        (hermitianBrownianMeshIncrements T u f) k)
    rw [hermitianBrownianMeshIncrements_reconstruct T _ u hStart f hf k]
  rw [hermitianBrownianEigenMeasure,Measure.map_map
    (continuous_hermitianBrownianGridObservation u).measurable
    (continuous_hermitianBrownianEigenPath T x).measurable,
    Measure.map_congr hAE,←Measure.map_map (continuous_hermitianGaussianGridSample x).measurable
    (continuous_hermitianBrownianMeshIncrements T u).measurable,
    hermitianBrownianMeshIncrements_map hT u hu]

end
end AggarwalHuang
