module

public import HalfSpaceKPZ.Polymer.HermiteTupleProbability
public import HalfSpaceKPZ.Polymer.AiryRankedPathLaw
public import HalfSpaceKPZ.Polymer.HermiteEdgeCountTrace
public import HalfSpaceKPZ.Polymer.AiryIntervalRepulsion
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Preorder.Finite

/-! # Correlation determinant bounds for distinct Airy particles -/

noncomputable section
public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology Function

namespace HalfSpaceKPZ.Polymer

private theorem tendsto_oneTime_hermiteKernelDetMeasure (s b : ℝ) {m : ℕ}
    {S : Set (Fin m → ℝ)} (mS : MeasurableSet S) (hS : ∀ x ∈ S, ∀ i, b < x i) :
    Tendsto (fun n ↦ kernelDetMeasure volume (fun x y ↦
      hermiteSoftEdgeKernel n (fun _ : Fin 1 ↦ s) (0,x) (0,y)) m S) atTop
      (𝓝 (kernelDetMeasure volume airyKernel m S)) := by
  let T (_ : Fin 1) := s
  let q (x : ℝ) := ((0 : Fin 1), x)
  let H (n : ℕ) (x y : ℝ) := hermiteSoftEdgeKernel n T (q x) (q y)
  let f (n : ℕ) (i : Fin (n+1)) (x : ℝ) := √(hermiteSoftEdgeSpatialMesh (n+1)) *
    gaussianHermiteFunction i.val (hermiteSoftEdgePosition (n+1) x)
  have Hf (n : ℕ) : H n = finiteFeatureKernel (f n) :=
    hermiteSoftEdgeKernel_sameTime_eq_finiteFeature n T 0
  have mf (n : ℕ) (i : Fin (n+1)) : Measurable (f n i) := by
    unfold f hermiteSoftEdgePosition
    exact ((continuous_gaussianHermiteFunction i.val).comp (by fun_prop)).measurable.const_mul _
  let ρ := Measure.pi (fun _ : Fin m ↦ (volume : Measure ℝ))
  let μ := (volume : Measure ℝ).restrict (Ioi b)
  let ν := ρ.restrict S
  have hV : ν ≤ Measure.pi (fun _ : Fin m ↦ μ) := by
    rw [← Measure.restrict_pi_pi (fun _ : Fin m ↦ (volume : Measure ℝ)) (fun _ ↦ Ioi b)]
    exact Measure.restrict_mono (fun x hx ↦ mem_univ_pi.mpr (hS x hx)) le_rfl
  let D (K : ℝ → ℝ → ℝ) (x : Fin m → ℝ) := ENNReal.ofReal (Matrix.of fun i j ↦ K (x i) (x j)).det
  simp_rw [kernelDetMeasure, withDensity_apply _ mS]
  change Tendsto (fun n ↦ ∫⁻ x, D (H n) x ∂ν) atTop (𝓝 (∫⁻ x, D airyKernel x ∂ν))
  have hE := (hermiteOccupiedSoftEdgeConvergence T).to_extended
  obtain ⟨g, ig, hg, hEnv⟩ := hE.2 (fun _ ↦ b)
  have hPres := measurePreserving_oneTimeUpperRay b
  have hgI : Integrable (g ∘ q) μ := hPres.integrable_comp_of_integrable ig
  have hInt : Integrable (fun x : Fin m → ℝ ↦ ∏ i, g (q (x i))) ν :=
    (Integrable.fintype_prod (fun _ : Fin m ↦ hgI)).mono_measure hV
  have hNonneg (x : Fin m → ℝ) : 0 ≤ ∏ i, g (q (x i)) :=
    Finset.prod_nonneg fun i _ ↦ hg (q (x i))
  have hFin : ∫⁻ x, ENNReal.ofReal (∏ i, g (q (x i))) ∂ν ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hNonneg)]
    exact ENNReal.ofReal_ne_top
  refine tendsto_lintegral_filter_of_dominated_convergence _ ?_ ?_ hFin ?_
  · exact Eventually.of_forall fun n ↦ by
      rw [Hf]
      exact (measurable_finiteFeatureKernelDet (f n) (mf n) m).ennreal_ofReal
  · filter_upwards [hEnv] with n hn
    filter_upwards [ae_restrict_mem mS] with x hx
    apply ENNReal.ofReal_le_ofReal
    rw [Hf]
    refine (finiteFeatureKernelDet_bounds (f n) x).2.trans ?_
    refine Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg fun u _ ↦ sq_nonneg _) ?_
    intro i _
    have hDiag : H n (x i) (x i) ≤ g (q (x i)) := (le_abs_self _).trans
      (hn (q (x i)) (hS x hx i) (q (x i)) (hS x hx i))
    simpa only [Hf, finiteFeatureKernel, ← pow_two] using hDiag
  · refine ae_of_all _ fun x ↦ ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    refine Continuous.tendsto (f := fun A : Fin m → Fin m → ℝ ↦ (Matrix.of A).det)
      (by fun_prop) _ |>.comp ?_
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simpa only [H, q, extendedAiryKernel_eq_airyKernel] using hE.1 (q (x i)) (q (x j))

/-- The probability that some ordered tuple of distinct selected Airy
ranks lies in an open set is bounded by the corresponding determinant integral. -/
theorem airyRankedFiniteLaw_exists_embedding_le {k m N : ℕ}
    (t : Fin (k+1) → ℝ) (ht : StrictMono t) (j : Fin (k+1))
    {S : Set (Fin m → ℝ)} (hOpen : IsOpen S) {b : ℝ} (hS : ∀ x ∈ S, ∀ i, b < x i) :
    (airyRankedFiniteLaw t ht (fun _ : Fin N ↦ j) Fin.val : Measure (Fin N → ℝ))
      {y | ∃ e : Fin m ↪ Fin N, y ∘ e ∈ S} ≤ kernelDetMeasure volume airyKernel m S := by
  let E := {y : Fin N → ℝ | ∃ e : Fin m ↪ Fin N, y ∘ e ∈ S}
  have hE : IsOpen E := by
    rw [show E = ⋃ e : Fin m ↪ Fin N, (fun y ↦ y ∘ e) ⁻¹' S by ext x; simp [E]]
    exact isOpen_iUnion fun e ↦ hOpen.preimage (continuous_pi fun i ↦ continuous_apply (e i))
  let P (n : ℕ) := hermiteSoftEdgeRankedLaw n t ht (fun _ : Fin N ↦ j) Fin.val
  let D (n : ℕ) := kernelDetMeasure volume (fun x y ↦
    hermiteSoftEdgeKernel n (fun _ : Fin 1 ↦ t j) (0,x) (0,y)) m S
  have hBound : ∀ᶠ n : ℕ in atTop, (P n : Measure _) E ≤ D n := by
    filter_upwards [eventually_ge_atTop N] with n hn
    let Q := noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)
    let Y := hermiteSoftEdgeRankedObservation n (fun _ : Fin N ↦ j) Fin.val
    change (Q.map Y) E ≤ D n
    rw [Measure.map_apply (measurable_hermiteSoftEdgeRankedObservation n _ _) hE.measurableSet]
    refine (measure_mono ?_).trans (noncollidingOUChain_edge_exists_embedding_le n m t ht j hOpen.measurableSet)
    rintro ω ⟨e, he⟩
    let X := hermiteSoftEdgeConfiguration n ω j
    let p : Fin N ↪ Fin (n+1) := (Fin.castLEEmb (hn.trans n.le_succ)).trans (Tuple.sortDesc X).toEmbedding
    have hY : Y ω = X ∘ p := by
      funext i
      have hi : i.val < n+1 := i.isLt.trans_le (hn.trans n.le_succ)
      simp [Y, hermiteSoftEdgeRankedObservation, hi, orderedConfiguration, p, X,
        Function.comp_def, Fin.castLE]
    change Y ω ∘ e ∈ S at he
    rw [hY] at he
    exact ⟨e.trans p, he⟩
  have hLim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (tendsto_hermiteSoftEdgeRankedLaw t ht (fun _ : Fin N ↦ j) Fin.val) hE
  exact hLim.trans ((liminf_le_liminf hBound).trans_eq
    (tendsto_oneTime_hermiteKernelDetMeasure (t j) b hOpen.measurableSet hS).liminf_eq)

/-- The one-time bound for a finite number of ranks of the Airy process. -/
theorem airyRankedProcessLaw_exists_embedding_le {m N : ℕ} (s : ℝ)
    {S : Set (Fin m → ℝ)} (hOpen : IsOpen S) {b : ℝ} (hS : ∀ x ∈ S, ∀ i, b < x i) :
    airyRankedProcessLaw {y | ∃ e : Fin m ↪ Fin N, (fun i ↦ y ((e i).val,s)) ∈ S} ≤
      kernelDetMeasure volume airyKernel m S := by
  let t (_ : Fin 1) := s
  have ht : StrictMono t := fun i j hij ↦ (hij.ne (Subsingleton.elim _ _)).elim
  let A (y : ℕ × ℝ → ℝ) (i : Fin N) := y (i.val,s)
  have mA : Measurable A := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  let E := {y : Fin N → ℝ | ∃ e : Fin m ↪ Fin N, y ∘ e ∈ S}
  have hE : IsOpen E := by
    rw [show E = ⋃ e : Fin m ↪ Fin N, (fun y ↦ y ∘ e) ⁻¹' S by ext x; simp [E]]
    exact isOpen_iUnion fun e ↦ hOpen.preimage (continuous_pi fun i ↦ continuous_apply (e i))
  change airyRankedProcessLaw (A ⁻¹' E) ≤ _
  rw [← Measure.map_apply mA hE.measurableSet]
  rw [show airyRankedProcessLaw.map A =
    (airyRankedFiniteLaw t ht (fun _ : Fin N ↦ 0) Fin.val : Measure _) from
    airyRankedProcessLaw_map_eval t ht (fun _ : Fin N ↦ 0) Fin.val]
  exact airyRankedFiniteLaw_exists_embedding_le t ht 0 hOpen hS

private theorem measurePreserving_pairTuple (m : ℕ) :
    let e := (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin m)).trans
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin m ↦ ℝ)).symm.trans
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (m+m) ↦ ℝ) finSumFinEquiv))
    MeasurePreserving e (Measure.pi fun _ ↦ (volume : Measure ℝ).prod volume)
      (Measure.pi fun _ ↦ (volume : Measure ℝ)) := by
  intro e
  exact (measurePreserving_piCongrLeft (fun _ : Fin (m+m) ↦ (volume : Measure ℝ)) finSumFinEquiv).comp
    ((measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin m ↦ (volume : Measure ℝ))).comp
      (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m) (fun _ ↦ volume) (fun _ ↦ volume)))

private theorem measurableSet_strictAnti_first {m : ℕ} :
    MeasurableSet {x : Fin m → ℝ × ℝ | StrictAnti (fun j ↦ (x j).1)} := by
  classical
  rw [show {x : Fin m → ℝ × ℝ | StrictAnti (fun j ↦ (x j).1)} =
    ⋂ (j : Fin m) (l : Fin m) (_ : j < l), {x | (x l).1 < (x j).1} by
      ext x; simp [StrictAnti]]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun l ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt (measurable_fst.comp (measurable_pi_apply l))
      (measurable_fst.comp (measurable_pi_apply j))

/-- The integrals on the strict order regions of an exchangeable product
measure are equal. Summing these disjoint regions gives the factorial. -/
private theorem factorial_mul_lintegral_strictAnti_first_le {m : ℕ}
    (μ : Measure (ℝ × ℝ)) [SigmaFinite μ] (D : (Fin m → ℝ × ℝ) → ℝ≥0∞)
    (hD : ∀ (e : Equiv.Perm (Fin m)) x, D (x ∘ e) = D x) :
    (m.factorial:ℝ≥0∞) *
      (∫⁻ x in {x | StrictAnti (fun j ↦ (x j).1)}, D x ∂Measure.pi (fun _ ↦ μ)) ≤
      ∫⁻ x, D x ∂Measure.pi (fun _ ↦ μ) := by
  classical
  let ν := Measure.pi (fun _ : Fin m ↦ μ)
  let B : Set (Fin m → ℝ × ℝ) := {x | StrictAnti (fun j ↦ (x j).1)}
  let F (e : Equiv.Perm (Fin m)) := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ × ℝ) e.symm
  let S (e : Equiv.Perm (Fin m)) := F e ⁻¹' B
  have mB : MeasurableSet B := measurableSet_strictAnti_first
  have mS (e : Equiv.Perm (Fin m)) : MeasurableSet (S e) := mB.preimage (F e).measurable
  have hF (e : Equiv.Perm (Fin m)) (x : Fin m → ℝ × ℝ) : F e x = x ∘ e := by
    funext j
    simpa only [F,Equiv.symm_apply_apply,Function.comp_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ × ℝ) e.symm x (e j)
  have hDis : Pairwise (Disjoint on S) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro x ha hb
    have ha' : StrictAnti (fun j ↦ (x (a j)).1) := by
      change F a x ∈ B at ha
      rwa [hF] at ha
    have hb' : StrictAnti (fun j ↦ (x (b j)).1) := by
      change F b x ∈ B at hb
      rwa [hF] at hb
    have hMono : StrictMono (a.symm ∘ b) := by
      intro j l hjl
      apply ha'.lt_iff_gt.mp
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hb' hjl
    apply hab
    apply Equiv.ext
    intro j
    have hj := congrFun hMono.eq_id j
    exact ((a.symm_apply_eq).mp (show a.symm (b j) = j from hj)).symm
  have hInt (e : Equiv.Perm (Fin m)) :
      (∫⁻ x in S e, D x ∂ν) = ∫⁻ x in B, D x ∂ν := by
    have hp : MeasurePreserving (F e) ν ν :=
      measurePreserving_piCongrLeft (fun _ ↦ μ) e.symm
    rw [← lintegral_indicator (mS e),← lintegral_indicator mB,
      ← hp.lintegral_comp_emb (F e).measurableEmbedding (B.indicator D)]
    apply lintegral_congr
    intro x
    by_cases hx : F e x ∈ B
    · rw [indicator_of_mem hx,indicator_of_mem (show x ∈ S e from hx),hF,hD]
    · rw [indicator_of_notMem hx,indicator_of_notMem (show x ∉ S e from hx)]
  calc
    _ = ∫⁻ x in ⋃ e, S e, D x ∂ν := by
      rw [lintegral_iUnion mS hDis]
      simp only [hInt,tsum_fintype,Finset.sum_const,Finset.card_univ,
        Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
      rfl
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

/-- The determinant bound for an open condition on labelled pairs, in
product coordinates. -/
private theorem airyRankedProcessLaw_exists_pair_embedding_le {m N : ℕ} (s : ℝ)
    {S : Set (Fin m → ℝ × ℝ)} (hS : IsOpen S) {b : ℝ}
    (hLower : ∀ x ∈ S, ∀ j, b < (x j).1 ∧ b < (x j).2) :
    airyRankedProcessLaw {x | ∃ e : (Fin m ⊕ Fin m) ↪ Fin N,
      (fun j ↦ (x ((e (.inl j)).val,s),x ((e (.inr j)).val,s))) ∈ S} ≤
      ∫⁻ x in S, ENNReal.ofReal ‖(Matrix.of fun i j ↦
        airyKernel (Sum.elim (fun r ↦ (x r).1) (fun r ↦ (x r).2) i)
          (Sum.elim (fun r ↦ (x r).1) (fun r ↦ (x r).2) j)).det‖
        ∂Measure.pi (fun _ : Fin m ↦ (volume : Measure ℝ).prod volume) := by
  let e := (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin m)).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin m ↦ ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (m+m) ↦ ℝ) finSumFinEquiv))
  have he (x : Fin m → ℝ × ℝ) (i : Fin m ⊕ Fin m) :
      e x (finSumFinEquiv i) = Sum.elim (fun j ↦ (x j).1) (fun j ↦ (x j).2) i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) finSumFinEquiv _ _
  have he' (z : Fin (m+m) → ℝ) (i : Fin m) :
      e.symm z i = (z (finSumFinEquiv (.inl i)), z (finSumFinEquiv (.inr i))) := by
    exact Prod.ext (by simpa only [MeasurableEquiv.apply_symm_apply,Sum.elim_inl] using
      (he (e.symm z) (.inl i)).symm) (by simpa only [MeasurableEquiv.apply_symm_apply,Sum.elim_inr] using
      (he (e.symm z) (.inr i)).symm)
  let Q := e.symm ⁻¹' S
  have hc : Continuous e.symm := continuous_pi fun i ↦ by
    simp_rw [he']
    exact (continuous_apply _).prodMk (continuous_apply _)
  have hQ : IsOpen Q := hS.preimage hc
  have hQLower : ∀ z ∈ Q, ∀ i, b < z i := by
    intro z hz i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    cases j with
    | inl j => exact (he' z j ▸ (hLower (e.symm z) hz j)).1
    | inr j => exact (he' z j ▸ (hLower (e.symm z) hz j)).2
  refine (measure_mono ?_).trans ((airyRankedProcessLaw_exists_embedding_le (N := N) s hQ hQLower).trans ?_)
  · rintro x ⟨j,hj⟩
    refine ⟨finSumFinEquiv.symm.toEmbedding.trans j,?_⟩
    change e.symm (fun i ↦ x ((j (finSumFinEquiv.symm i)).val,s)) ∈ S
    convert hj using 1
    funext i
    rw [he']
    simp only [Equiv.symm_apply_apply]
  · rw [kernelDetMeasure,withDensity_apply _ hQ.measurableSet,← lintegral_indicator hQ.measurableSet]
    have hp := measurePreserving_pairTuple m
    dsimp only at hp
    rw [← hp.lintegral_comp_emb e.measurableEmbedding,← lintegral_indicator hS.measurableSet]
    apply lintegral_mono
    intro x
    change Q.indicator _ (e x) ≤ S.indicator _ x
    by_cases hx : x ∈ S
    · have hx' : e x ∈ Q := by simpa [Q] using hx
      rw [indicator_of_mem hx',indicator_of_mem hx]
      apply ENNReal.ofReal_le_ofReal
      let A : Matrix (Fin (m+m)) (Fin (m+m)) ℝ := Matrix.of fun i j ↦ airyKernel (e x i) (e x j)
      let B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := Matrix.of fun i j ↦
        airyKernel (Sum.elim (fun r ↦ (x r).1) (fun r ↦ (x r).2) i)
          (Sum.elim (fun r ↦ (x r).1) (fun r ↦ (x r).2) j)
      have hAB : A.submatrix finSumFinEquiv finSumFinEquiv = B := by
        ext i j
        simp only [A,B,Matrix.submatrix_apply,Matrix.of_apply,he]
      change A.det ≤ ‖B.det‖
      rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv A,hAB,Real.norm_eq_abs]
      exact le_abs_self B.det
    · rw [indicator_of_notMem hx,indicator_of_notMem (show e x ∉ Q from by simpa [Q] using hx)]

/-- Sorting the first points of the pairs removes their ordering
multiplicity and improves the close-pair bound by a factorial. -/
theorem exists_airyRankedProcessLaw_sorted_close_pairs_le :
    ∃ C : ℝ, 0 < C ∧ ∀ a ≥ 1, ∀ ℓ δ : ℝ, 0 ≤ ℓ → 0 ≤ δ → ∀ m N : ℕ, ∀ s : ℝ,
      (m.factorial:ℝ≥0∞)*airyRankedProcessLaw {x | ∃ e : (Fin m ⊕ Fin m) ↪ Fin N,
        StrictAnti (fun j ↦ x ((e (.inl j)).val,s)) ∧
        ∀ j, x ((e (.inl j)).val,s) ∈ Ioo (-a) (-a+ℓ) ∧
          -a < x ((e (.inr j)).val,s) ∧
          |x ((e (.inl j)).val,s)-x ((e (.inr j)).val,s)| < δ} ≤
        ENNReal.ofReal ((C*a^2*ℓ*δ^3)^m) := by
  obtain ⟨C,hC,hInt⟩ := exists_airyKernelDet_pair_integral_bound
  refine ⟨C,hC,?_⟩
  intro a ha ℓ δ hℓ hδ m N s
  let P : Set (ℝ × ℝ) := {x | x.1 ∈ Ioc (-a) (-a+ℓ) ∧ -a ≤ x.2 ∧ |x.1-x.2| ≤ δ}
  let Q : Set (ℝ × ℝ) := {x | x.1 ∈ Ioo (-a) (-a+ℓ) ∧ -a < x.2 ∧ |x.1-x.2| < δ}
  let B : Set (Fin m → ℝ × ℝ) := {x | StrictAnti (fun j ↦ (x j).1)}
  let S := B ∩ univ.pi (fun _ : Fin m ↦ Q)
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  let ν := Measure.pi (fun _ : Fin m ↦ μ)
  let V (x : Fin m → ℝ × ℝ) := Sum.elim (fun r ↦ (x r).1) (fun r ↦ (x r).2)
  let D (x : Fin m → ℝ × ℝ) := ENNReal.ofReal ‖(Matrix.of fun i j ↦ airyKernel (V x i) (V x j)).det‖
  have mP : MeasurableSet P :=
    (measurable_fst measurableSet_Ioc).inter ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le ((continuous_fst.sub continuous_snd).abs.measurable) measurable_const))
  have hQ : IsOpen Q := (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.sub continuous_snd).abs continuous_const))
  have hB : IsOpen B := by
    rw [show B = ⋂ (j : Fin m) (l : Fin m) (_ : j < l), {x : Fin m → ℝ × ℝ | (x l).1 < (x j).1} by
      ext x; simp [B,StrictAnti]]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun l ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_lt (continuous_fst.comp (continuous_apply l)) (continuous_fst.comp (continuous_apply j))
  have hS : IsOpen S := hB.inter (isOpen_set_pi (Set.toFinite _) fun _ _ ↦ hQ)
  have hS' : ∀ x ∈ S, ∀ j, -a < (x j).1 ∧ -a < (x j).2 :=
    fun x hx j ↦ ⟨(mem_univ_pi.mp hx.2 j).1.1,(mem_univ_pi.mp hx.2 j).2.1⟩
  have hDP (e : Equiv.Perm (Fin m)) (x : Fin m → ℝ × ℝ) : D (x ∘ e) = D x := by
    let A := Matrix.of fun i j ↦ airyKernel (V x i) (V x j)
    have he (i : Fin m ⊕ Fin m) : V (x ∘ e) i = V x (Equiv.sumCongr e e i) := by cases i <;> rfl
    simp only [D,he]
    rw [← Matrix.det_submatrix_equiv_self (Equiv.sumCongr e e) A]
    rfl
  rw [show {x : ℕ × ℝ → ℝ | ∃ e : (Fin m ⊕ Fin m) ↪ Fin N,
      StrictAnti (fun j ↦ x ((e (.inl j)).val,s)) ∧
      ∀ j, x ((e (.inl j)).val,s) ∈ Ioo (-a) (-a+ℓ) ∧
        -a < x ((e (.inr j)).val,s) ∧
        |x ((e (.inl j)).val,s)-x ((e (.inr j)).val,s)| < δ} =
      {x | ∃ e : (Fin m ⊕ Fin m) ↪ Fin N,
        (fun j ↦ (x ((e (.inl j)).val,s),x ((e (.inr j)).val,s))) ∈ S} by
      ext x
      simp only [S,B,Q,mem_inter_iff,mem_univ_pi,mem_ofPred_eq]]
  refine (mul_le_mul_of_nonneg_left (airyRankedProcessLaw_exists_pair_embedding_le (N := N) s hS hS') zero_le).trans ?_
  change (m.factorial:ℝ≥0∞)*(∫⁻ x in S,D x ∂ν) ≤ _
  have hSub : S ⊆ B ∩ univ.pi (fun _ : Fin m ↦ P) := by
    intro x hx
    refine ⟨hx.1,mem_univ_pi.mpr fun j ↦ ?_⟩
    have hj := mem_univ_pi.mp hx.2 j
    exact ⟨⟨hj.1.1,hj.1.2.le⟩,hj.2.1.le,hj.2.2.le⟩
  refine (mul_le_mul_of_nonneg_left (lintegral_mono' (Measure.restrict_mono hSub le_rfl) le_rfl) zero_le).trans ?_
  rw [← Measure.restrict_restrict hB.measurableSet,show ν = _ from rfl,
    Measure.restrict_pi_pi (fun _ ↦ μ) (fun _ : Fin m ↦ P)]
  exact (factorial_mul_lintegral_strictAnti_first_le (μ.restrict P) D hDP).trans
    (hInt a ha ℓ δ hℓ hδ m)

/-- At one time, the probability of finding an ordered list of disjoint
close pairs among the first ranks has a cubic factor per pair. -/
theorem exists_airyRankedProcessLaw_disjoint_close_pairs_le :
    ∃ C : ℝ, 0 < C ∧ ∀ a ≥ 1, ∀ ℓ δ : ℝ, 0 ≤ ℓ → 0 ≤ δ → ∀ m N : ℕ, ∀ s : ℝ,
      airyRankedProcessLaw {x | ∃ e : (Fin m ⊕ Fin m) ↪ Fin N,
        ∀ j, x ((e (.inl j)).val,s) ∈ Ioo (-a) (-a+ℓ) ∧
          -a < x ((e (.inr j)).val,s) ∧
          |x ((e (.inl j)).val,s) - x ((e (.inr j)).val,s)| < δ} ≤
          ENNReal.ofReal ((C*a^2*ℓ*δ^3)^m) := by
  obtain ⟨C, hC, hInt⟩ := exists_airyKernelDet_pair_integral_bound
  refine ⟨C, hC, ?_⟩
  intro a ha ℓ δ hℓ hδ m N s
  let P : Set (ℝ × ℝ) := {q | q.1 ∈ Ioc (-a) (-a+ℓ) ∧ -a ≤ q.2 ∧ |q.1-q.2| ≤ δ}
  let Q : Set (ℝ × ℝ) := {q | q.1 ∈ Ioo (-a) (-a+ℓ) ∧ -a < q.2 ∧ |q.1-q.2| < δ}
  have hQ : IsOpen Q := (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.sub continuous_snd).abs continuous_const))
  have hQP : Q ⊆ P := fun _ h ↦ ⟨⟨h.1.1,h.1.2.le⟩,h.2.1.le,h.2.2.le⟩
  let S := univ.pi (fun _ : Fin m ↦ Q)
  have hS : IsOpen S := isOpen_set_pi (Set.toFinite _) fun _ _ ↦ hQ
  have hLower : ∀ x ∈ S, ∀ j, -a < (x j).1 ∧ -a < (x j).2 :=
    fun x hx j ↦ ⟨(mem_univ_pi.mp hx j).1.1,(mem_univ_pi.mp hx j).2.1⟩
  rw [show {x : ℕ × ℝ → ℝ | ∃ e : (Fin m ⊕ Fin m) ↪ Fin N,
      ∀ j, x ((e (.inl j)).val,s) ∈ Ioo (-a) (-a+ℓ) ∧
        -a < x ((e (.inr j)).val,s) ∧
        |x ((e (.inl j)).val,s)-x ((e (.inr j)).val,s)| < δ} =
      {x | ∃ e : (Fin m ⊕ Fin m) ↪ Fin N,
        (fun j ↦ (x ((e (.inl j)).val,s),x ((e (.inr j)).val,s))) ∈ S} by
      ext x
      simp only [S,Q,mem_univ_pi,mem_ofPred_eq]]
  refine (airyRankedProcessLaw_exists_pair_embedding_le s hS hLower).trans ?_
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  have hμ : (Measure.pi fun _ : Fin m ↦ μ).restrict S ≤ Measure.pi (fun _ : Fin m ↦ μ.restrict P) := by
    rw [← Measure.restrict_pi_pi (fun _ ↦ μ) (fun _ : Fin m ↦ P)]
    exact Measure.restrict_mono (fun x hx ↦ mem_univ_pi.mpr fun j ↦ hQP (mem_univ_pi.mp hx j)) le_rfl
  exact (lintegral_mono' hμ le_rfl).trans (hInt a ha ℓ δ hℓ hδ m)

/-- Restoring the deterministic parabola recovers all ranked evaluations
of the stationary Airy process. -/
theorem parabolicAiryRankedPathLaw_map_restoredEvaluation :
    parabolicAiryRankedPathLaw.map (fun (f : ℕ → C(ℝ,ℝ)) (p : ℕ × ℝ) ↦ f p.1 p.2+p.2^2) =
      airyRankedProcessLaw := by
  let G (x : ℕ × ℝ → ℝ) (p : ℕ × ℝ) := x p+p.2^2
  let H (x : ℕ × ℝ → ℝ) (p : ℕ × ℝ) := x p-p.2^2
  have mG : Measurable G := Measurable.of_eval fun p ↦ (measurable_pi_apply p).add_const _
  have mH : Measurable H := Measurable.of_eval fun p ↦ (measurable_pi_apply p).sub_const _
  have h : G ∘ H = id := by
    funext x p
    exact sub_add_cancel (x p) (p.2^2)
  change parabolicAiryRankedPathLaw.map (G ∘ airyRankedPathEvaluation) = _
  rw [← Measure.map_map mG measurable_airyRankedPathEvaluation, parabolicAiryRankedPathLaw_map_eval,
    Measure.map_map mG mH, h, Measure.map_id]

/-- The close-pair bound also applies to the restored heights of
the parabolic Airy paths. -/
theorem exists_parabolicAiryRankedPathLaw_disjoint_close_pairs_le :
    ∃ C : ℝ, 0 < C ∧ ∀ a ≥ 1, ∀ ℓ δ : ℝ, 0 ≤ ℓ → 0 ≤ δ → ∀ m N : ℕ, ∀ s : ℝ,
      parabolicAiryRankedPathLaw {f | ∃ e : (Fin m ⊕ Fin m) ↪ Fin N,
        ∀ j, f (e (.inl j)).val s+s^2 ∈ Ioo (-a) (-a+ℓ) ∧
          -a < f (e (.inr j)).val s+s^2 ∧
          |f (e (.inl j)).val s - f (e (.inr j)).val s| < δ} ≤
          ENNReal.ofReal ((C*a^2*ℓ*δ^3)^m) := by
  obtain ⟨C,hC,h⟩ := exists_airyRankedProcessLaw_disjoint_close_pairs_le
  refine ⟨C,hC,?_⟩
  intro a ha ℓ δ hℓ hδ m N s
  let E : Set (ℕ × ℝ → ℝ) := {x | ∃ e : (Fin m ⊕ Fin m) ↪ Fin N,
    ∀ j, x ((e (.inl j)).val,s) ∈ Ioo (-a) (-a+ℓ) ∧
      -a < x ((e (.inr j)).val,s) ∧ |x ((e (.inl j)).val,s) - x ((e (.inr j)).val,s)| < δ}
  have mE : MeasurableSet E := by
    rw [show E = ⋃ e : (Fin m ⊕ Fin m) ↪ Fin N, ⋂ j : Fin m,
      {x : ℕ × ℝ → ℝ | x ((e (.inl j)).val,s) ∈ Ioo (-a) (-a+ℓ) ∧
        -a < x ((e (.inr j)).val,s) ∧ |x ((e (.inl j)).val,s) - x ((e (.inr j)).val,s)| < δ} by
      ext x; simp [E]]
    refine MeasurableSet.iUnion fun e ↦ MeasurableSet.iInter fun j ↦ ?_
    let u : (ℕ × ℝ → ℝ) → ℝ := fun x ↦ x ((e (.inl j)).val,s)
    let v : (ℕ × ℝ → ℝ) → ℝ := fun x ↦ x ((e (.inr j)).val,s)
    have mu : Measurable u := measurable_pi_apply _
    have mv : Measurable v := measurable_pi_apply _
    exact (mu measurableSet_Ioo).inter ((measurableSet_lt measurable_const mv).inter
      (measurableSet_lt (continuous_abs.measurable.comp (mu.sub mv)) measurable_const))
  let A (f : ℕ → C(ℝ,ℝ)) (p : ℕ × ℝ) := f p.1 p.2+p.2^2
  have mA : Measurable A := Measurable.of_eval fun p ↦
    ((ContinuousMap.measurable_eval p.2).comp (measurable_pi_apply p.1)).add_const _
  have hA : A ⁻¹' E = {f | ∃ e : (Fin m ⊕ Fin m) ↪ Fin N,
    ∀ j, f (e (.inl j)).val s+s^2 ∈ Ioo (-a) (-a+ℓ) ∧
      -a < f (e (.inr j)).val s+s^2 ∧ |f (e (.inl j)).val s - f (e (.inr j)).val s| < δ} := by
    ext f
    simp only [Set.mem_preimage, E, A, Set.mem_ofPred_eq, add_sub_add_right_eq_sub]
  rw [← hA, ← Measure.map_apply mA mE, parabolicAiryRankedPathLaw_map_restoredEvaluation]
  exact h a ha ℓ δ hℓ hδ m N s

end HalfSpaceKPZ.Polymer
