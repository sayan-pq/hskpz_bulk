module

public import HalfSpaceKPZ.Probability.ConsecutiveGridSplit
public import HalfSpaceKPZ.Polymer.OUOrderedConfigurationDensity
public import HalfSpaceKPZ.Polymer.OUBridgeDeterminantGrid
public import HalfSpaceKPZ.Polymer.NoncollidingOURefinement

/-! # Ordered OU grids split at both endpoints of a resampling window -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

@[expose] def orderedOUStep {n : ℕ} (x y : ℝ × (Fin n → ℝ)) : ℝ :=
  ouOrderedTransitionDensity (y.1-x.1) x.2 y.2

private theorem zip_finAppend {A B : Type*} {l r : ℕ}
    (a : Fin l → A) (b : Fin r → A) (x : Fin l → B) (y : Fin r → B) :
    (fun i ↦ (Fin.append a b i,Fin.append x y i)) =
      Fin.append (fun i ↦ (a i,x i)) (fun i ↦ (b i,y i)) := by
  funext i
  refine Fin.addCases (m := l) (n := r) (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp only [Fin.append_left]
  · simp only [Fin.append_right]

private theorem zip_augmentBridgeGrid {A B : Type*} {k : ℕ}
    (a b : A) (x y : B) (t : Fin k → A) (z : Fin k → B) :
    (fun i ↦ (augmentBridgeGrid a b t i,augmentBridgeGrid x y z i)) =
      augmentBridgeGrid (a,x) (b,y) (fun i ↦ (t i,z i)) := by
  funext i
  refine Fin.cases rfl (fun j ↦ ?_) i
  refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · simp [augmentBridgeGrid]
  · simp [augmentBridgeGrid]

private theorem map_augmentBridgeGrid {A B : Type*} {k : ℕ}
    (a b : A) (t : Fin k → A) (f : A → B) :
    (fun i ↦ f (augmentBridgeGrid a b t i)) =
      augmentBridgeGrid (f a) (f b) (fun i ↦ f (t i)) := by
  funext i
  refine Fin.cases rfl (fun j ↦ ?_) i
  refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · simp [augmentBridgeGrid]
  · simp [augmentBridgeGrid]

/-- The bridge density with fixed absolute endpoints and strict interior
observations. Time shifts cancel from all transition differences. -/
@[expose] def orderedOUMiddleDensity {n k : ℕ} (s t : ℝ) (τ : Fin k → ℝ)
    (x y : Fin n → ℝ) (z : Fin k → Fin n → ℝ) : ℝ :=
  consecutiveGridProduct (orderedOUStep (n := n))
    (augmentBridgeGrid (s,x) (t,y) (fun i ↦ (τ i,z i))) /
      ouOrderedTransitionDensity (t-s) x y

/-- The shared bridge density on a translated ordered grid is exactly
the interior density of the ordered OU bridge. -/
theorem orderedOUMiddleDensity_eq_ouBridgeChamberGridDensity {n k : ℕ}
    (s : ℝ) (T : ℝ≥0) (τ : Fin k → ℝ≥0) (x y : Fin n → ℝ) (z : Fin k → Fin n → ℝ) :
    orderedOUMiddleDensity s (s+(T:ℝ)) (fun j ↦ s+(τ j:ℝ)) x y z =
      ouBridgeChamberGridDensity T τ x y (fun i j ↦ z j i) := by
  unfold orderedOUMiddleDensity ouBridgeChamberGridDensity
  rw [show s+(T:ℝ)-s = (T:ℝ) by ring,← zip_augmentBridgeGrid]
  have htime := map_augmentBridgeGrid (0 : ℝ≥0) T τ (fun u ↦ s+(u:ℝ))
  simp only [NNReal.coe_zero,add_zero] at htime
  rw [← htime]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  have hcfg (i : Fin (k+2)) :
      augmentBridgeGrid x y z i = fun a ↦ augmentBridgeGrid (x a) (y a) (fun j ↦ z j a) i := by
    funext a
    exact congrFun (map_augmentBridgeGrid x y z fun q ↦ q a) i
  simp only [orderedOUStep,hcfg]
  congr 1
  ring

private theorem ouOrderedTransitionDensity_gap_pos {n : ℕ} {d : ℝ} (hd : 0 < d)
    {x y : Fin n → ℝ} (hx : Function.Injective x) (hy : Function.Injective y) :
    0 < ouOrderedTransitionDensity d x y :=
  mul_pos (by positivity) (noncollidingOUTransitionDensity_pos (Real.exp_pos _) (by
    rw [Real.exp_lt_one_iff]
    linarith) hx hy)

/-- The stationary ordered OU density of the augmented grid factors
into the stationary density on the exterior and the conditional middle
density with both endpoint configurations fixed. -/
theorem orderedOUChainDensity_insert {n a b k : ℕ}
    (s : Fin (a+1) → ℝ) (t : Fin (b+1) → ℝ) (τ : Fin k → ℝ)
    (x : Fin (a+1) → Fin n → ℝ) (y : Fin (b+1) → Fin n → ℝ) (z : Fin k → Fin n → ℝ)
    (hgap : s (Fin.last a) < t 0) (hx : Function.Injective (x (Fin.last a)))
    (hy : Function.Injective (y 0)) :
    orderedOUChainDensity (k := (a+1)+(k+b))
      (Fin.append (m := a+1) (n := k+(b+1)) s (Fin.append τ t))
      (Fin.append (m := a+1) (n := k+(b+1)) x (Fin.append z y)) =
        orderedOUChainDensity (k := (a+1)+b)
          (Fin.append (m := a+1) (n := b+1) s t) (Fin.append (m := a+1) (n := b+1) x y) *
          orderedOUMiddleDensity (s (Fin.last a)) (t 0) τ (x (Fin.last a)) (y 0) z := by
  have hGap := (ouOrderedTransitionDensity_gap_pos (sub_pos.mpr hgap) hx hy).ne'
  have hL : (Fin.append (m := a+1) (n := k+(b+1)) x (Fin.append z y)) 0 = x 0 :=
    Fin.append_left _ _ 0
  have hR : (Fin.append (m := a+1) (n := b+1) x y) 0 = x 0 := Fin.append_left _ _ 0
  have hZipFull : (fun i : Fin ((a+1)+(k+b)+1) ↦
      (Fin.append (m := a+1) (n := k+(b+1)) s (Fin.append τ t) i,
        Fin.append (m := a+1) (n := k+(b+1)) x (Fin.append z y) i)) =
      Fin.append (fun i ↦ (s i,x i)) (Fin.append (fun i ↦ (τ i,z i)) (fun i ↦ (t i,y i))) :=
    (zip_finAppend s (Fin.append τ t) x (Fin.append z y)).trans
      (congrArg (Fin.append (fun i ↦ (s i,x i))) (zip_finAppend τ t z y))
  have hZipExterior : (fun i : Fin ((a+1)+b+1) ↦
      (Fin.append (m := a+1) (n := b+1) s t i,
        Fin.append (m := a+1) (n := b+1) x y i)) =
      Fin.append (fun i ↦ (s i,x i)) (fun i ↦ (t i,y i)) := zip_finAppend s t x y
  change hermiteDet ((Fin.append (m := a+1) (n := k+(b+1)) x (Fin.append z y)) 0)^2 *
    consecutiveGridProduct (n := (a+1)+(k+b)) orderedOUStep
      (fun i ↦ (Fin.append (m := a+1) (n := k+(b+1)) s (Fin.append τ t) i,
        Fin.append (m := a+1) (n := k+(b+1)) x (Fin.append z y) i)) =
      hermiteDet ((Fin.append (m := a+1) (n := b+1) x y) 0)^2 *
        consecutiveGridProduct (n := (a+1)+b) orderedOUStep
          (fun i ↦ (Fin.append (m := a+1) (n := b+1) s t i,
            Fin.append (m := a+1) (n := b+1) x y i)) * orderedOUMiddleDensity _ _ τ _ _ z
  rw [hL,hR,hZipFull,hZipExterior,consecutiveGridProduct_insert,consecutiveGridProduct_append,
    orderedOUMiddleDensity,augmentBridgeGrid]
  unfold orderedOUStep
  field_simp


/-- Lebesgue measure restricted to ascending configurations at every observation. -/
@[expose] def orderedOUGridVolume (k n : ℕ) : Measure (Fin k → Fin n → ℝ) :=
  volume.restrict (strictOUGridChamber (Fin k) n)

private theorem orderedOUGridVolume_eq_pi (k n : ℕ) :
    orderedOUGridVolume k n =
      Measure.pi (fun _ : Fin k ↦ (volume : Measure (Fin n → ℝ)).restrict {x | StrictMono x}) := by
  rw [orderedOUGridVolume,volume_pi,← Measure.restrict_pi_pi]
  congr 1
  ext x
  simp [strictOUGridChamber]

/-- The stationary ordered OU law on a finite observation grid. -/
@[expose] def orderedOUGridMeasure {n l : ℕ} (t : Fin (l+1) → ℝ) :
    Measure (Fin (l+1) → Fin n → ℝ) :=
  (orderedOUGridVolume (l+1) n).withDensity (fun x ↦ ENNReal.ofReal (orderedOUChainDensity t x))

private theorem measurable_orderedOUGridTransitionProduct {X : Type*} [MeasurableSpace X]
    {n l : ℕ} (t : Fin (l+1) → ℝ) (x : X → Fin (l+1) → Fin n → ℝ)
    (mx : ∀ j, Measurable (fun p ↦ x p j)) :
    Measurable (fun p ↦ consecutiveGridProduct orderedOUStep (fun i ↦ (t i,x p i))) := by
  refine Finset.measurable_prod _ fun j _ ↦ ?_
  exact ((measurable_noncollidingOUTransitionDensity n
    (Real.exp (-(t j.succ-t j.castSucc)))).comp ((mx j.castSucc).prodMk (mx j.succ))).const_mul _

theorem measurable_orderedOUChainDensity {n l : ℕ} (t : Fin (l+1) → ℝ) :
    Measurable (orderedOUChainDensity (n := n) t) :=
  ((continuous_hermiteDet.measurable.comp (measurable_pi_apply 0)).pow_const 2).mul
    (measurable_orderedOUGridTransitionProduct t id measurable_pi_apply)

private theorem measurable_orderedOUMiddleDensity {X : Type*} [MeasurableSpace X]
    {n k : ℕ} (s t : ℝ) (τ : Fin k → ℝ) (x y : X → Fin n → ℝ)
    (mx : Measurable x) (my : Measurable y) (z : X → Fin k → Fin n → ℝ)
    (mz : ∀ i, Measurable (fun p ↦ z p i)) :
    Measurable (fun p ↦ orderedOUMiddleDensity s t τ (x p) (y p) (z p)) := by
  unfold orderedOUMiddleDensity
  simp_rw [← zip_augmentBridgeGrid]
  refine (measurable_orderedOUGridTransitionProduct (augmentBridgeGrid s t τ)
    (fun p ↦ augmentBridgeGrid (x p) (y p) (z p)) ?_).div ?_
  · intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact mx
    · refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · simpa only [augmentBridgeGrid,Fin.cons_succ,Fin.snoc_last] using my
      · simpa only [augmentBridgeGrid,Fin.cons_succ,Fin.snoc_castSucc] using mz j
  · exact ((measurable_noncollidingOUTransitionDensity n (Real.exp (-(t-s)))).comp
      (mx.prodMk my)).const_mul _

private theorem orderedOUChainDensity_nonneg {n l : ℕ}
    (t : Fin (l+1) → ℝ) (ht : StrictMono t) (x : Fin (l+1) → Fin n → ℝ) :
    0 ≤ orderedOUChainDensity t x := by
  refine mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun j _ ↦ ?_)
  unfold ouOrderedTransitionDensity
  exact mul_nonneg (by positivity) (noncollidingOUTransitionDensity_nonneg (Real.exp_pos _) (by
    rw [Real.exp_lt_one_iff,neg_lt_zero,sub_pos]
    exact ht Fin.castSucc_lt_succ) _ _)

/-- The ordered OU grid law splits into the coarse exterior and the
conditional interior law. The hypothesis specifies the middle kernel
only under the exterior marginal. -/
theorem orderedOUGridMeasure_map_split {n a b k : ℕ}
    (s : Fin (a+1) → ℝ) (t : Fin (b+1) → ℝ) (τ : Fin k → ℝ)
    (ht : StrictMono (Fin.append (m := a+1) (n := b+1) s t))
    (K : Kernel (Fin ((a+1)+(b+1)) → Fin n → ℝ) (Fin k → Fin n → ℝ)) [IsMarkovKernel K]
    (hK : ∀ᵐ x ∂orderedOUGridMeasure (n := n) (l := (a+1)+b) (Fin.append (m := a+1) (n := b+1) s t),
      K x = (orderedOUGridVolume k n).withDensity (fun z ↦ ENNReal.ofReal
        (orderedOUMiddleDensity (s (Fin.last a)) (t 0) τ
          (x (Fin.castAdd (b+1) (Fin.last a))) (x (Fin.natAdd (a+1) 0)) z))) :
    (orderedOUGridMeasure (n := n) (l := (a+1)+(k+b))
      (Fin.append (m := a+1) (n := k+(b+1)) s (Fin.append τ t))).map
        (consecutiveGridSplitEquiv (a+1) k (b+1)) =
      (orderedOUGridMeasure (n := n) (l := (a+1)+b) (Fin.append (m := a+1) (n := b+1) s t)).compProd K := by
  let X := Fin ((a+1)+(b+1)) → Fin n → ℝ
  let Y := Fin k → Fin n → ℝ
  let Z := Fin ((a+1)+(k+(b+1))) → Fin n → ℝ
  let E : Z ≃ᵐ X × Y := consecutiveGridSplitEquiv (a+1) k (b+1)
  let μ := orderedOUGridVolume ((a+1)+(b+1)) n
  let ν := orderedOUGridVolume k n
  let ρ := orderedOUGridVolume ((a+1)+(k+(b+1))) n
  let F (w : Z) := ENNReal.ofReal (orderedOUChainDensity (k := (a+1)+(k+b))
    (Fin.append (m := a+1) (n := k+(b+1)) s (Fin.append τ t)) w)
  let f (x : X) := ENNReal.ofReal (orderedOUChainDensity (k := (a+1)+b)
    (Fin.append (m := a+1) (n := b+1) s t) x)
  let g (p : X × Y) := ENNReal.ofReal (orderedOUMiddleDensity (s (Fin.last a)) (t 0) τ
    (p.1 (Fin.castAdd (b+1) (Fin.last a))) (p.1 (Fin.natAdd (a+1) 0)) p.2)
  have mF : Measurable F := (measurable_orderedOUChainDensity _).ennreal_ofReal
  have mf : Measurable f := (measurable_orderedOUChainDensity _).ennreal_ofReal
  have mg : Measurable g :=
    (measurable_orderedOUMiddleDensity _ _ _ _ _ ((measurable_pi_apply _).comp measurable_fst)
      ((measurable_pi_apply _).comp measurable_fst) _ (fun _ ↦ (measurable_pi_apply _).comp
      measurable_snd)).ennreal_ofReal
  have hg : MeasurePreserving E ρ (μ.prod ν) := by
    unfold ρ μ ν E
    simp only [orderedOUGridVolume_eq_pi]
    exact measurePreserving_consecutiveGridSplitEquiv _ _ _
      ((volume : Measure (Fin n → ℝ)).restrict {x | StrictMono x})
  let _ : SigmaFinite μ := inferInstanceAs (SigmaFinite
    ((volume : Measure X).restrict (strictOUGridChamber (Fin ((a+1)+(b+1))) n)))
  let _ : SigmaFinite ν := inferInstanceAs (SigmaFinite
    ((volume : Measure Y).restrict (strictOUGridChamber (Fin k) n)))
  have hf : (F ∘ E.symm) =ᵐ[μ.prod ν] (fun p ↦ f p.1 * g p) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (mF.comp E.symm.measurable)
      ((mf.comp measurable_fst).mul mg))).2
    filter_upwards [ae_restrict_mem (μ := (volume : Measure X))
      (measurableSet_strictOUGridChamber (J := Fin ((a+1)+(b+1))) (n := n))] with x hx
    apply ae_of_all
    intro z
    have hgap : s (Fin.last a) < t 0 := by
      rw [← Fin.append_left s t (Fin.last a),← Fin.append_right s t (0 : Fin (b+1))]
      exact ht (by change a < a+1+0; omega)
    have hL : Function.Injective (x (Fin.castAdd (b+1) (Fin.last a))) :=
      (hx (Fin.castAdd (b+1) (Fin.last a))).injective
    have hR : Function.Injective (x (Fin.natAdd (a+1) 0)) := (hx (Fin.natAdd (a+1) 0)).injective
    have h := orderedOUChainDensity_insert s t τ (fun j ↦ x (Fin.castAdd (b+1) j))
      (fun j ↦ x (Fin.natAdd (a+1) j)) z hgap hL hR
    rw [Fin.append_castAdd_natAdd] at h
    change F (E.symm (x,z)) = f x * g (x,z)
    unfold F E f g
    rw [consecutiveGridSplitEquiv_symm_apply,h,ENNReal.ofReal_mul (orderedOUChainDensity_nonneg _ ht x)]
  change (ρ.withDensity F).map E = (μ.withDensity f).compProd K
  rw [map_withDensity_eq_of_measurePreserving_equiv E ρ (μ.prod ν) hg F mF,withDensity_congr_ae hf]
  exact withDensity_prod_eq_compProd_of_ae_sections μ ν f g mf mg K hK

end HalfSpaceKPZ.Polymer
