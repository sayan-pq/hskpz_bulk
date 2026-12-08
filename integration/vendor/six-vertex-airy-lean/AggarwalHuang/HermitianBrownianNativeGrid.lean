import AggarwalHuang.HermitianDysonTensorTransition

/-!
# Finite-grid native Dyson transitions of the Hermitian Brownian process

The forward cumulative positions split off the first independent
matrix increment.  Finite product integrals consequently satisfy
exactly the native Dyson transition recursion.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson
open scoped BoundedContinuousFunction

noncomputable section

def hermitianForwardPositions {n : ℕ} : {m : ℕ} → HermitianCoordinates n →
    (Fin m → HermitianCoordinates n) → (Fin (m+1) → HermitianCoordinates n)
  | 0,X,_ => fun _ => X
  | m+1,X,z => Fin.cases X (hermitianForwardPositions (m := m) (X+z 0) (fun i => z i.succ))

theorem continuous_hermitianForwardPositions {n m : ℕ} :
    Continuous (fun p : HermitianCoordinates n × (Fin m → HermitianCoordinates n) =>
      hermitianForwardPositions p.1 p.2) := by
  induction m with
  | zero => exact continuous_pi fun _ => continuous_fst
  | succ m ih =>
    have hTail : Continuous (fun p : HermitianCoordinates n × (Fin (m+1) → HermitianCoordinates n) =>
        hermitianForwardPositions (p.1+p.2 0) (fun i => p.2 i.succ)) :=
      ih.comp ((continuous_fst.add ((continuous_apply 0).comp continuous_snd)).prodMk
        (continuous_pi fun i : Fin m => (continuous_apply i.succ).comp continuous_snd))
    apply continuous_pi
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · simpa only [hermitianForwardPositions,Fin.cases_zero] using continuous_fst
    · simpa only [hermitianForwardPositions, Fin.cases_succ, Function.comp_def] using
        (continuous_apply i).comp hTail

theorem hermitianForwardPositions_mesh_reconstruct {n m : ℕ}
    (T : ℝ) (X : HermitianCoordinates n) (u : Fin (m+1) → UnitTime)
    (f : HermitianBrownianDrivers n) :
    ∀ k,hermitianForwardPositions X (hermitianBrownianMeshIncrements T u f) k=
      X+Real.sqrt T • (hermitianBrownianCoordinateAt f (u k)-
        hermitianBrownianCoordinateAt f (u 0)) := by
  induction m generalizing X with
  | zero =>
    intro k
    have hk : k=0 := Fin.ext (by omega)
    subst k
    simp [hermitianForwardPositions]
  | succ m ih =>
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp [hermitianForwardPositions]
    · let v : Fin (m+1) → UnitTime := fun j => u j.succ
      simp only [hermitianForwardPositions,Fin.cases_succ]
      change hermitianForwardPositions (X+hermitianBrownianMeshIncrements T u f 0)
        (hermitianBrownianMeshIncrements T v f) i=_
      rw [ih]
      funext j
      simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
        hermitianBrownianCoordinateAt,hermitianBrownianMeshIncrements,meshIncrements,v,
        Fin.castSucc_zero]
      ring

def hermitianForwardSpectralGrid {n m : ℕ} (X : HermitianCoordinates n)
    (z : Fin m → HermitianCoordinates n) (i : Fin m) : Fin n → ℝ :=
  hermitianCoordinateSpectrum (hermitianForwardPositions X z i.succ)

theorem continuous_hermitianForwardSpectralGrid {n m : ℕ} (X : HermitianCoordinates n) :
    Continuous (hermitianForwardSpectralGrid (m := m) X) := by
  apply continuous_pi
  intro i
  exact continuous_hermitianCoordinateSpectrum.comp ((continuous_apply i.succ).comp
    (continuous_hermitianForwardPositions.comp (continuous_const.prodMk continuous_id)))

def hermitianBrownianFutureGridObservation {n m : ℕ} (u : Fin (m+1) → UnitTime)
    (p : HermitianBrownianEigenPath n) (i : Fin m) : Fin n → ℝ := p (u i.succ)

theorem continuous_hermitianBrownianFutureGridObservation {n m : ℕ} (u : Fin (m+1) → UnitTime) :
    Continuous (hermitianBrownianFutureGridObservation (n := n) u) :=
  continuous_pi fun i => continuous_eval_const (u i.succ)

theorem hermitianBrownianEigenMeasure_map_futureGrid {n m : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (x : closedChamber n) (u : Fin (m+1) → UnitTime)
    (hu : Monotone (fun j => (u j:ℝ))) (hStart : u 0=unitTimeZero) :
    (hermitianBrownianEigenMeasure T x).map (hermitianBrownianFutureGridObservation u)=
      (Measure.pi (fun i : Fin m => gaussianCoordinateMeasure (HermitianCoordinate n)
        (T*((u i.succ:ℝ)-(u i.castSucc:ℝ))))).map
          (hermitianForwardSpectralGrid (diagonalHermitianCoordinates x.val)) := by
  have hAE : (hermitianBrownianFutureGridObservation (n := n) u ∘ hermitianBrownianEigenPath T x) =ᵐ[
      hermitianBrownianDriverMeasure n]
      (hermitianForwardSpectralGrid (diagonalHermitianCoordinates x.val) ∘
        hermitianBrownianMeshIncrements T u) := by
    filter_upwards [hermitianBrownianDriverMeasure_initial_ae n] with f hf
    funext i
    change hermitianCoordinateSpectrum (diagonalHermitianCoordinates x.val+
      Real.sqrt T • hermitianBrownianCoordinateAt f (u i.succ))=
      hermitianCoordinateSpectrum (hermitianForwardPositions (diagonalHermitianCoordinates x.val)
        (hermitianBrownianMeshIncrements T u f) i.succ)
    rw [hermitianForwardPositions_mesh_reconstruct,hStart]
    have hC : hermitianBrownianCoordinateAt f unitTimeZero=0 := funext hf
    rw [hC,sub_zero]
  rw [hermitianBrownianEigenMeasure,Measure.map_map
    (continuous_hermitianBrownianFutureGridObservation u).measurable
    (continuous_hermitianBrownianEigenPath T x).measurable,
    Measure.map_congr hAE,←Measure.map_map
    (continuous_hermitianForwardSpectralGrid (diagonalHermitianCoordinates x.val)).measurable
    (continuous_hermitianBrownianMeshIncrements T u).measurable,
    hermitianBrownianMeshIncrements_map hT u hu]

@[simp] theorem hermitianForwardPositions_zero {n m : ℕ} (X : HermitianCoordinates n)
    (z : Fin m → HermitianCoordinates n) : hermitianForwardPositions X z 0=X := by
  cases m <;> simp [hermitianForwardPositions]

def hermitianForwardTensorFunction {n m : ℕ} (X : HermitianCoordinates n)
    (g : Fin m → ((Fin n → ℝ) →ᵇ ℝ)) : (Fin m → HermitianCoordinates n) →ᵇ ℝ :=
  ∏ i,(g i).compContinuous ⟨fun z => hermitianForwardSpectralGrid X z i,
    (continuous_apply i).comp (continuous_hermitianForwardSpectralGrid X)⟩

@[simp] theorem hermitianForwardTensorFunction_apply {n m : ℕ} (X : HermitianCoordinates n)
    (g : Fin m → ((Fin n → ℝ) →ᵇ ℝ)) (z : Fin m → HermitianCoordinates n) :
    hermitianForwardTensorFunction X g z=
      ∏ i,g i (hermitianCoordinateSpectrum (hermitianForwardPositions X z i.succ)) := by
  classical
  unfold hermitianForwardTensorFunction
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi,BoundedContinuousFunction.mul_apply,ih]
    rfl

private theorem first_product_equiv_apply {n m : ℕ}
    (p : HermitianCoordinates n × (Fin m → HermitianCoordinates n)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => HermitianCoordinates n) 0).symm p=
      Fin.cons p.1 p.2 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  · simp [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]

/-- Product Gaussian increments obey the first-step nested expectation
recursion.  Every integrability assertion follows from bounded continuous
tensor tests. -/
theorem integral_hermitianForwardTensorFunction_eq_nested {n m : ℕ}
    (X : HermitianCoordinates n) (steps : Fin m → DysonTensorStep n) :
    (∫ z,hermitianForwardTensorFunction X (fun i => (steps i).2) z
      ∂Measure.pi (fun i => gaussianCoordinateMeasure (HermitianCoordinate n) (steps i).1.val))=
      hermitianGaussianTensorValue X (List.ofFn steps) := by
  induction m generalizing X with
  | zero => simp [hermitianForwardTensorFunction,hermitianGaussianTensorValue]
  | succ m ih =>
    let μ : Fin (m+1) → Measure (HermitianCoordinates n) :=
      fun i => gaussianCoordinateMeasure (HermitianCoordinate n) (steps i).1.val
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => HermitianCoordinates n) 0).symm
    let F := hermitianForwardTensorFunction X (fun i => (steps i).2)
    have hMP : MeasurePreserving e ((μ 0).prod (Measure.pi fun i : Fin m => μ i.succ))
        (Measure.pi μ) := (measurePreserving_piFinSuccAbove μ 0).symm
    have hInt : Integrable (F ∘ e) ((μ 0).prod (Measure.pi fun i : Fin m => μ i.succ)) :=
      (hMP.integrable_comp_emb e.measurableEmbedding).mpr (F.integrable _)
    change (∫ z,F z ∂Measure.pi μ)=_
    rw [←hMP.integral_comp']
    change (∫ p,(F ∘ e) p ∂(μ 0).prod (Measure.pi fun i : Fin m => μ i.succ))=_
    rw [integral_prod _ hInt,List.ofFn_succ]
    change (∫ z,(∫ w,F (e (z,w)) ∂Measure.pi fun i : Fin m => μ i.succ) ∂μ 0)=_
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      have hF (w : Fin m → HermitianCoordinates n) :
          F (e (z,w))=(steps 0).2 (hermitianCoordinateSpectrum (X+z))*
            hermitianForwardTensorFunction (X+z) (fun i : Fin m => (steps i.succ).2) w := by
        rw [show e (z,w)=Fin.cons z w from first_product_equiv_apply (z,w)]
        simp only [F,hermitianForwardTensorFunction_apply,Fin.prod_univ_succ]
        simp only [hermitianForwardPositions,Fin.cons_zero,Fin.cons_succ,Fin.cases_succ,
          hermitianForwardPositions_zero]
      simp_rw [hF]
      rw [integral_const_mul]
      rw [ih (X+z) (fun i : Fin m => steps i.succ)]

/-- Exact native Dyson transition tensor expectation for every finite
independent Gaussian matrix grid. -/
theorem integral_hermitianForwardTensorFunction_eq_native {n m : ℕ}
    (X : HermitianCoordinates n) (steps : Fin m → DysonTensorStep n) :
    (∫ z,hermitianForwardTensorFunction X (fun i => (steps i).2) z
      ∂Measure.pi (fun i => gaussianCoordinateMeasure (HermitianCoordinate n) (steps i).1.val))=
      dysonNativeTensorTest (List.ofFn steps) (hermitianCoordinateSpectrum X) := by
  rw [integral_hermitianForwardTensorFunction_eq_nested,hermitianGaussianTensorValue_eq_native]

/-- The actual continuous eigenvalue process has the finite-dimensional
native Dyson transition expectations on every strictly increasing mesh
starting at zero.  No Markov or finite-dimensional law premise is used. -/
theorem integral_hermitianBrownian_grid_tensor_eq_native {n m : ℕ} {T : ℝ}
    (hT : 0 < T) (x : closedChamber n) (u : Fin (m+1) → UnitTime)
    (hu : StrictMono (fun j => (u j:ℝ))) (hStart : u 0=unitTimeZero)
    (g : Fin m → ((Fin n → ℝ) →ᵇ ℝ)) :
    (∫ p,∏ i,g i (p (u i.succ)) ∂hermitianBrownianEigenMeasure T x)=
      dysonNativeTensorTest (List.ofFn (fun i : Fin m =>
        ((⟨T*((u i.succ:ℝ)-(u i.castSucc:ℝ)),
          mul_pos hT (sub_pos.mpr (hu (Fin.castSucc_lt_succ (i := i))))⟩ : {t : ℝ // 0 < t}),g i))) x.val := by
  classical
  let steps : Fin m → DysonTensorStep n := fun i =>
    (⟨T*((u i.succ:ℝ)-(u i.castSucc:ℝ)),
      mul_pos hT (sub_pos.mpr (hu (Fin.castSucc_lt_succ (i := i))))⟩,g i)
  let G : (Fin m → (Fin n → ℝ)) →ᵇ ℝ :=
    ∏ i,(g i).compContinuous ⟨fun z => z i,continuous_apply i⟩
  have hG (z : Fin m → (Fin n → ℝ)) : G z=∏ i,g i (z i) := by
    dsimp only [G]
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => rfl
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi,BoundedContinuousFunction.mul_apply,ih]
      rfl
  let X := diagonalHermitianCoordinates x.val
  let μ := Measure.pi (fun i : Fin m => gaussianCoordinateMeasure (HermitianCoordinate n)
    (T*((u i.succ:ℝ)-(u i.castSucc:ℝ))))
  have hDiag : hermitianCoordinateSpectrum X=x.val := by
    symm
    refine finiteIncreasingEigenvalues_eq_of_prod_eq _ x.val x.property ?_
    rw [hermitianOfCoordinates_diagonal,Matrix.charpoly_diagonal]
  calc
    (∫ p,∏ i,g i (p (u i.succ)) ∂hermitianBrownianEigenMeasure T x)=
        ∫ p,G (hermitianBrownianFutureGridObservation u p) ∂hermitianBrownianEigenMeasure T x := by
      apply integral_congr_ae
      exact ae_of_all _ fun p => (hG _).symm
    _=∫ z,G z ∂(hermitianBrownianEigenMeasure T x).map (hermitianBrownianFutureGridObservation u) :=
      (integral_map (continuous_hermitianBrownianFutureGridObservation u).measurable.aemeasurable
        G.continuous.aestronglyMeasurable).symm
    _=∫ z,G z ∂μ.map (hermitianForwardSpectralGrid X) := by
      rw [hermitianBrownianEigenMeasure_map_futureGrid hT.le x u hu.monotone hStart]
    _=∫ z,G (hermitianForwardSpectralGrid X z) ∂μ :=
      integral_map (continuous_hermitianForwardSpectralGrid X).measurable.aemeasurable
        G.continuous.aestronglyMeasurable
    _=∫ z,hermitianForwardTensorFunction X (fun i => (steps i).2) z ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        change G (hermitianForwardSpectralGrid X z)=_
        rw [hG,hermitianForwardTensorFunction_apply]
        rfl
    _=dysonNativeTensorTest (List.ofFn steps) (hermitianCoordinateSpectrum X) :=
      integral_hermitianForwardTensorFunction_eq_native X steps
    _=_ := by rw [hDiag]

/-- The full finite-grid tensor formula includes the deterministic
initial source observation. -/
theorem integral_hermitianBrownian_fullGrid_tensor_eq_native {n m : ℕ} {T : ℝ}
    (hT : 0 < T) (x : closedChamber n) (u : Fin (m+1) → UnitTime)
    (hu : StrictMono (fun j => (u j:ℝ))) (hStart : u 0=unitTimeZero)
    (g : Fin (m+1) → ((Fin n → ℝ) →ᵇ ℝ)) :
    (∫ p,∏ i,g i (p (u i)) ∂hermitianBrownianEigenMeasure T x)=
      g 0 x.val * dysonNativeTensorTest (List.ofFn (fun i : Fin m =>
        ((⟨T*((u i.succ:ℝ)-(u i.castSucc:ℝ)),
          mul_pos hT (sub_pos.mpr (hu (Fin.castSucc_lt_succ (i := i))))⟩ : {t : ℝ // 0 < t}),g i.succ))) x.val := by
  calc
    (∫ p,∏ i,g i (p (u i)) ∂hermitianBrownianEigenMeasure T x)=
        ∫ p,g 0 x.val * ∏ i : Fin m,g i.succ (p (u i.succ))
          ∂hermitianBrownianEigenMeasure T x := by
      apply integral_congr_ae
      filter_upwards [hermitianBrownianEigenMeasure_initial_ae T x] with p hp
      rw [Fin.prod_univ_succ,hStart,hp]
    _=g 0 x.val * (∫ p,∏ i : Fin m,g i.succ (p (u i.succ))
        ∂hermitianBrownianEigenMeasure T x) := integral_const_mul _ _
    _=_ := by rw [integral_hermitianBrownian_grid_tensor_eq_native hT x u hu hStart]

end
end AggarwalHuang
