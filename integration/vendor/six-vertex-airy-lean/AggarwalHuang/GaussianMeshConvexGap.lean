import AggarwalHuang.GaussianMeshOrderedSweep

/-!
# Comparison of two finite lower walls on a Gaussian mesh
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal ProbabilityTheory Topology

noncomputable section

/-- Restrict wall values to the interior sites of an endpoint-extended mesh. -/
def gaussianMeshInteriorWall {k : ℕ} (f : Fin (k+2) → ℝ) (j : Fin k) : Option ℝ :=
  some (f j.succ.castSucc)

private theorem midpointClearance_of_wall_convexity {k n : ℕ}
    {x y x' y' : Fin (n+1) → ℝ}
    (f g : Fin (k+2) → ℝ)
    (h₀ : x (Fin.last n) - f 0 ≤ x' (Fin.last n) - g 0)
    (h₁ : y (Fin.last n) - f (Fin.last (k+1)) ≤ y' (Fin.last n) - g (Fin.last (k+1)))
    (hConv : ∀ j : Fin k, 2*(g j.succ.castSucc - f j.succ.castSucc) ≤
      (g j.castSucc.castSucc - f j.castSucc.castSucc) + (g j.succ.succ - f j.succ.succ))
    (j : Fin k) (p : GaussianMesh k n × GaussianMesh k n)
    (hp : p ∈ gaussianMeshGapOrderWithFloors (gaussianMeshInteriorWall f) (gaussianMeshInteriorWall g)) :
    ∀ b ∈ gaussianMeshInteriorWall g j, ∃ a ∈ gaussianMeshInteriorWall f j,
      gaussianMeshMidpointMean x y j p.1 (Fin.last n) - a ≤
        gaussianMeshMidpointMean x' y' j p.2 (Fin.last n) - b := by
  let A := meshWithEndpoints x y p.1
  let B := meshWithEndpoints x' y' p.2
  have hAll (r : Fin (k+2)) : A r (Fin.last n) - f r ≤ B r (Fin.last n) - g r := by
    cases r using Fin.lastCases with
    | last => simpa only [A,B,meshWithEndpoints_last] using h₁
    | cast r =>
      cases r using Fin.cases with
      | zero =>
        simpa only [A,B,show (0 : Fin (k+1)).castSucc = 0 from Fin.ext rfl,meshWithEndpoints_zero]
          using h₀
      | succ r =>
        simpa only [A,B,meshWithEndpoints_interior] using hp.2 r (f r.succ.castSucc)
          (by simp [gaussianMeshInteriorWall]) (g r.succ.castSucc) (by simp [gaussianMeshInteriorWall])
  intro b hb
  have hbe : g j.succ.castSucc = b := by simpa [gaussianMeshInteriorWall] using hb
  subst b
  refine ⟨f j.succ.castSucc,by simp [gaussianMeshInteriorWall],?_⟩
  change (A j.castSucc.castSucc (Fin.last n) + A j.succ.succ (Fin.last n))/2 - f j.succ.castSucc ≤
    (B j.castSucc.castSucc (Fin.last n) + B j.succ.succ (Fin.last n))/2 - g j.succ.castSucc
  linarith only [hAll j.castSucc.castSucc,hAll j.succ.succ,hConv j]

/-- The finite-wall case of Proposition 5.5. The difference of the right wall
and the left wall is discretely convex, and the bottom endpoint clearances
are ordered. -/
theorem exists_gaussianMeshGapCoupling_of_convexWallDifference {k n : ℕ} (hk : 0 < k)
    {x y x' y' : Fin (n+1) → ℝ} (hx : StrictAnti x) (hy : StrictAnti y)
    (hx' : StrictAnti x') (hy' : StrictAnti y')
    (hX : ∀ i, endpointGap x i ≤ endpointGap x' i)
    (hY : ∀ i, endpointGap y i ≤ endpointGap y' i)
    (f g : Fin (k+2) → ℝ)
    (h₀ : x (Fin.last n) - f 0 ≤ x' (Fin.last n) - g 0)
    (h₁ : y (Fin.last n) - f (Fin.last (k+1)) ≤ y' (Fin.last n) - g (Fin.last (k+1)))
    (hConv : ∀ j : Fin k, 2*(g j.succ.castSucc - f j.succ.castSucc) ≤
      (g j.castSucc.castSucc - f j.castSucc.castSucc) + (g j.succ.succ - f j.succ.succ)) :
    ∃ ρ : ProbabilityMeasure (GaussianMesh k n × GaussianMesh k n),
      ρ.toMeasure.fst = oneWallBridgeMeshLaw x y (gaussianMeshInteriorWall f) ∧
      ρ.toMeasure.snd = oneWallBridgeMeshLaw x' y' (gaussianMeshInteriorWall g) ∧
      ∀ᵐ p ∂ρ.toMeasure, p ∈ gaussianMeshGapOrderWithFloors
        (gaussianMeshInteriorWall f) (gaussianMeshInteriorWall g) :=
  exists_gaussianMeshGapCoupling_of_midpointClearance hk hx hy hx' hy' hX hY
    (gaussianMeshInteriorWall f) (gaussianMeshInteriorWall g)
    (midpointClearance_of_wall_convexity f g h₀ h₁ hConv)

end
end AggarwalHuang
