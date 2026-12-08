import AggarwalHuang.HermitianDysonTensorTransition

/-!
# Actual native Dyson transition with arbitrary finite observation history

The last independent Gaussian matrix increment can be integrated after
any bounded continuous test of the preceding spectral observations.
Thus the canonical continuous process has the native Dyson transition
identity for arbitrary finite histories, not only tensor histories.
-/

namespace AggarwalHuang

open MeasureTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson
open scoped BoundedContinuousFunction

noncomputable section

private theorem last_product_equiv_apply {n m : ℕ}
    (p : HermitianCoordinates n × (Fin m → HermitianCoordinates n)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => HermitianCoordinates n) (Fin.last m)).symm p=
      Fin.snoc p.2 p.1 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  · simp [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]

/-- Actual finite matrix-grid transition, allowing repeated or zero
previous increments.  Only the final increment must have positive time. -/
theorem integral_hermitianGaussianGrid_last_transition {n m : ℕ}
    (x : closedChamber n) (v : Fin (m+1) → ℝ) (hv : 0 < v (Fin.last m))
    (f : ((Fin (m+1) → (Fin n → ℝ)) →ᵇ ℝ)) (g : (Fin n → ℝ) →ᵇ ℝ) :
    (∫ z,f (fun i => hermitianGaussianGridSample x z i.castSucc)*
      g (hermitianGaussianGridSample x z (Fin.last (m+1)))
      ∂Measure.pi (fun i => gaussianCoordinateMeasure (HermitianCoordinate n) (v i)))=
      ∫ z,f (hermitianGaussianGridSample x z)*dysonMotionTransitionTest hv g
        (hermitianGaussianGridSample x z (Fin.last m))
        ∂Measure.pi (fun i : Fin m => gaussianCoordinateMeasure (HermitianCoordinate n) (v i.castSucc)) := by
  let μ : Fin (m+1) → Measure (HermitianCoordinates n) :=
    fun i => gaussianCoordinateMeasure (HermitianCoordinate n) (v i)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => HermitianCoordinates n) (Fin.last m)).symm
  let F : (Fin (m+1) → HermitianCoordinates n) →ᵇ ℝ :=
    f.compContinuous ⟨fun z => fun i => hermitianGaussianGridSample x z i.castSucc,
      continuous_pi fun i => (continuous_apply i.castSucc).comp (continuous_hermitianGaussianGridSample x)⟩ *
    g.compContinuous ⟨fun z => hermitianGaussianGridSample x z (Fin.last (m+1)),
      (continuous_apply (Fin.last (m+1))).comp (continuous_hermitianGaussianGridSample x)⟩
  have hMP : MeasurePreserving e
      ((μ (Fin.last m)).prod (Measure.pi fun i : Fin m => μ i.castSucc)) (Measure.pi μ) :=
    by simpa only [Fin.succAbove_last] using
      (measurePreserving_piFinSuccAbove μ (Fin.last m)).symm
  have hInt : Integrable (F ∘ e)
      ((μ (Fin.last m)).prod (Measure.pi fun i : Fin m => μ i.castSucc)) :=
    (hMP.integrable_comp_emb e.measurableEmbedding).mpr (F.integrable _)
  change (∫ z,F z ∂Measure.pi μ)=_
  rw [←hMP.integral_comp']
  change (∫ p,(F ∘ e) p ∂(μ (Fin.last m)).prod (Measure.pi fun i : Fin m => μ i.castSucc))=_
  rw [integral_prod_symm _ hInt]
  apply integral_congr_ae
  exact ae_of_all _ fun w => by
    have hPrefix (z : HermitianCoordinates n) :
        (fun i => hermitianGaussianGridSample x (Fin.snoc w z) i.castSucc)=
          hermitianGaussianGridSample x w := by
      funext i
      simp only [hermitianGaussianGridSample,hermitianIncrementPositions,Fin.lastCases_castSucc,
        Fin.snoc_castSucc]
    have hLast (z : HermitianCoordinates n) :
        hermitianGaussianGridSample x (Fin.snoc w z) (Fin.last (m+1))=
          hermitianCoordinateSpectrum (hermitianIncrementPositions
            (diagonalHermitianCoordinates x.val) w (Fin.last m)+z) := by
      simp only [hermitianGaussianGridSample,hermitianIncrementPositions,Fin.lastCases_last,
        Fin.snoc_castSucc,Fin.snoc_last]
    have hF (z : HermitianCoordinates n) : F (e (z,w))=
        f (hermitianGaussianGridSample x w)*g (hermitianCoordinateSpectrum
          (hermitianIncrementPositions (diagonalHermitianCoordinates x.val) w (Fin.last m)+z)) := by
      rw [show e (z,w)=Fin.snoc w z from last_product_equiv_apply (z,w)]
      change f (fun i => hermitianGaussianGridSample x (Fin.snoc w z) i.castSucc)*
        g (hermitianGaussianGridSample x (Fin.snoc w z) (Fin.last (m+1)))=_
      rw [hPrefix,hLast]
    change (∫ z,F (e (z,w)) ∂μ (Fin.last m))=_
    simp_rw [hF]
    rw [integral_const_mul]
    rw [integral_gaussianCoordinate_spectral_transition hv]
    rfl

theorem integral_hermitianBrownian_grid_boundedContinuous {n m : ℕ} {T : ℝ}
    (hT : 0 ≤ T) (x : closedChamber n) (u : Fin (m+1) → UnitTime)
    (hu : Monotone (fun j => (u j:ℝ))) (hStart : u 0=unitTimeZero)
    (F : ((Fin (m+1) → (Fin n → ℝ)) →ᵇ ℝ)) :
    (∫ p,F (hermitianBrownianGridObservation u p) ∂hermitianBrownianEigenMeasure T x)=
      ∫ z,F (hermitianGaussianGridSample x z)
        ∂Measure.pi (fun i : Fin m => gaussianCoordinateMeasure (HermitianCoordinate n)
          (T*((u i.succ:ℝ)-(u i.castSucc:ℝ)))) := by
  rw [←integral_map (continuous_hermitianBrownianGridObservation u).measurable.aemeasurable
    F.continuous.aestronglyMeasurable,hermitianBrownianEigenMeasure_map_grid hT x u hu hStart,
    integral_map (continuous_hermitianGaussianGridSample x).measurable.aemeasurable
      F.continuous.aestronglyMeasurable]

/-- The actual continuous eigenvalue process satisfies the native
Dyson transition identity after every bounded continuous finite history.
The past observations may have repeated times. -/
theorem integral_hermitianBrownian_extend_history {n m : ℕ} {T : ℝ}
    (hT : 0 ≤ T) (x : closedChamber n) (u : Fin (m+2) → UnitTime)
    (hu : Monotone (fun j => (u j:ℝ))) (hStart : u 0=unitTimeZero)
    (hStep : 0 < T*((u (Fin.last m).succ:ℝ)-(u (Fin.last m).castSucc:ℝ)))
    (f : ((Fin (m+1) → (Fin n → ℝ)) →ᵇ ℝ)) (g : (Fin n → ℝ) →ᵇ ℝ) :
    (∫ p,f (fun i => p (u i.castSucc))*g (p (u (Fin.last (m+1))))
      ∂hermitianBrownianEigenMeasure T x)=
      ∫ p,f (fun i => p (u i.castSucc))*dysonMotionTransitionTest hStep g
        (p (u (Fin.last m).castSucc)) ∂hermitianBrownianEigenMeasure T x := by
  let F : ((Fin (m+2) → (Fin n → ℝ)) →ᵇ ℝ) :=
    f.compContinuous ⟨fun z => fun i => z i.castSucc,
      continuous_pi fun i => continuous_apply i.castSucc⟩ *
    g.compContinuous ⟨fun z => z (Fin.last (m+1)),continuous_apply (Fin.last (m+1))⟩
  let H : ((Fin (m+1) → (Fin n → ℝ)) →ᵇ ℝ) :=
    f * (dysonMotionTransitionTest hStep g).compContinuous
      ⟨fun z => z (Fin.last m),continuous_apply (Fin.last m)⟩
  let w : Fin (m+1) → UnitTime := fun i => u i.castSucc
  have hw : Monotone (fun i => (w i:ℝ)) := fun _ _ hij => hu hij
  have hwStart : w 0=unitTimeZero := hStart
  let v : Fin (m+1) → ℝ := fun i => T*((u i.succ:ℝ)-(u i.castSucc:ℝ))
  change (∫ p,F (hermitianBrownianGridObservation u p) ∂hermitianBrownianEigenMeasure T x)=
    ∫ p,H (hermitianBrownianGridObservation w p) ∂hermitianBrownianEigenMeasure T x
  rw [integral_hermitianBrownian_grid_boundedContinuous hT x u hu hStart F,
    integral_hermitianBrownian_grid_boundedContinuous hT x w hw hwStart H]
  exact integral_hermitianGaussianGrid_last_transition x v hStep f g

end
end AggarwalHuang
