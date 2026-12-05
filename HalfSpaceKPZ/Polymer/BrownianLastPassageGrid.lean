module

public import HalfSpaceKPZ.Polymer.BrownianMelonShiftedRectangle
import HalfSpaceKPZ.Probability.PoissonDriverEvaluationLimit
public import HalfSpaceKPZ.Probability.GaussianConcentration
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Probability.Independence.InfinitePi

/-! # Brownian last passage on a deterministic time mesh -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology InnerProductSpace NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Grid-valued chronological jump clocks, including the two boundary times. -/
abbrev LastPassageGridClocks (k m : ℕ) :=
  {q : Fin (k+2) → Fin (m+1) // Monotone q ∧ q 0 = 0 ∧ q (Fin.last (k+1)) = Fin.last m}

private instance (k m : ℕ) : Nonempty (LastPassageGridClocks k m) := by
  let q (i : Fin (k+2)) := if i = Fin.last (k+1) then Fin.last m else 0
  refine ⟨⟨q,?_,?_,by simp [q]⟩⟩
  · intro i j hij
    by_cases h : i = Fin.last (k+1)
    · have hj : j = Fin.last (k+1) := le_antisymm (Fin.le_last _) (h ▸ hij)
      simp [q,h,hj]
    · simpa only [q,ite_eq_right h] using Fin.zero_le (q j)
  · have h : (0 : Fin (k+2)) ≠ Fin.last (k+1) := by
      intro he
      have := congrArg Fin.val he
      simp at this
    simp [q,h]

/-- The occupancy of one path segment on the time mesh. -/
private def gridOccupied {k m : ℕ} (q : LastPassageGridClocks k m) (j : Fin (k+1)) (r : Fin m) : Prop :=
  q.val j.castSucc ≤ r.castSucc ∧ r.castSucc < q.val j.succ

private instance {k m : ℕ} (q : LastPassageGridClocks k m) (j : Fin (k+1)) (r : Fin m) :
    Decidable (gridOccupied q j r) := by
  unfold gridOccupied
  infer_instance

private theorem existsUnique_gridOccupied {k m : ℕ} (q : LastPassageGridClocks k m) (r : Fin m) :
    ∃! j, gridOccupied q j r := by
  classical
  let E := Finset.univ.filter (fun j : Fin (k+2) ↦ r.castSucc < q.val j)
  have hTop : Fin.last (k+1) ∈ E := by simp [E,q.property.2.2,Fin.castSucc_lt_last]
  let i := E.min' ⟨_,hTop⟩
  have hi : i ∈ E := E.min'_mem _
  have hri : r.castSucc < q.val i := (Finset.mem_filter.mp hi).2
  have hne : i ≠ 0 := by
    intro he
    rw [he,q.property.2.1] at hri
    exact (Fin.not_lt_zero _ hri)
  obtain ⟨j,hj⟩ := Fin.exists_succ_eq_of_ne_zero hne
  have hEntry : q.val j.castSucc ≤ r.castSucc := by
    apply le_of_not_gt
    intro hr
    have hMem : j.castSucc ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩
    have hle : i ≤ j.castSucc := E.min'_le _ hMem
    exact (Fin.castSucc_lt_succ (i := j)).not_ge (hj ▸ hle)
  refine ⟨j,⟨hEntry,hj ▸ hri⟩,?_⟩
  intro l hl
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    exact hl.1.not_gt ((hj ▸ hri).trans_le (q.property.1 (show j.val+1 ≤ l.val from h)))
  · apply le_of_not_gt
    intro h
    exact hEntry.not_gt (hl.2.trans_le (q.property.1 (show l.val+1 ≤ j.val from h)))

/-- A finite passage maximum in standard Gaussian coordinates,
where a cell has duration `x/m`. -/
def gaussianGridLastPassage (k m : ℕ) (x : ℝ) (z : EuclideanSpace ℝ (Fin (k+1) × Fin m)) : ℝ :=
  haveI : Nonempty (LastPassageGridClocks k m) := inferInstance
  letI : Fintype (LastPassageGridClocks k m) := Fintype.ofFinite _
  Finset.univ.sup' Finset.univ_nonempty (fun q : LastPassageGridClocks k m ↦
    ∑ r : Fin m, ∑ j : Fin (k+1), if gridOccupied q j r then Real.sqrt (x/m)*z (j,r) else 0)

theorem gaussianGridLastPassage_lipschitz {k m : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    LipschitzWith ⟨Real.sqrt x,Real.sqrt_nonneg x⟩ (gaussianGridLastPassage k m x) := by
  classical
  let E := EuclideanSpace ℝ (Fin (k+1) × Fin m)
  let w (q : LastPassageGridClocks k m) : E :=
    WithLp.toLp 2 (fun p ↦ if gridOccupied q p.1 p.2 then Real.sqrt (x/m) else 0)
  have hNorm (q) : ‖w q‖ ≤ Real.sqrt x := by
    rw [EuclideanSpace.norm_eq,Fintype.sum_prod_type_right]
    have hSum (r : Fin m) : ∑ j : Fin (k+1), ‖w q (j,r)‖ ^ 2 = x/m := by
      obtain ⟨j,hj,hUnique⟩ := existsUnique_gridOccupied q r
      rw [Finset.sum_eq_single j]
      · simp only [w,hj,ite_true,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (div_nonneg hx (Nat.cast_nonneg m))]
      · intro l _ hl
        simp [w,show ¬ gridOccupied q l r from fun h ↦ hl (hUnique l h)]
      · simp
    simp_rw [hSum]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    by_cases hm : m = 0
    · simp [hm]
    · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm)]
  have hI (q : LastPassageGridClocks k m) (z : E) :
      ⟪w q,z⟫_ℝ = ∑ r : Fin m, ∑ j : Fin (k+1), if gridOccupied q j r then Real.sqrt (x/m)*z (j,r) else 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro j _
    simp only [w,star_trivial]
    split <;> ring
  have hUpper (u v : E) :
      gaussianGridLastPassage k m x u ≤ gaussianGridLastPassage k m x v+Real.sqrt x*‖u-v‖ := by
    conv_lhs => unfold gaussianGridLastPassage
    rw [Finset.sup'_le_iff]
    intro q hq
    rw [← hI]
    have hqv : ⟪w q,v⟫_ℝ ≤ gaussianGridLastPassage k m x v := by
      rw [hI,gaussianGridLastPassage]
      exact Finset.le_sup' (fun q : LastPassageGridClocks k m ↦
        ∑ r : Fin m, ∑ j : Fin (k+1), if gridOccupied q j r then Real.sqrt (x/m)*v (j,r) else 0) hq
    have hCS : ⟪w q,u-v⟫_ℝ ≤ Real.sqrt x*‖u-v‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hNorm q) (norm_nonneg _))
    rw [inner_sub_right] at hCS
    linarith
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [Real.dist_eq,dist_eq_norm]
  change |gaussianGridLastPassage k m x u-gaussianGridLastPassage k m x v| ≤ Real.sqrt x*‖u-v‖
  have hUV := hUpper u v
  have hVU := hUpper v u
  rw [norm_sub_rev] at hVU
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Normalize the Brownian increments of all active ranks on the uniform
mesh of `m` intervals of duration `x/m`. -/
def brownianLastPassageMeshIncrements (k m : ℕ) (x : ℝ≥0) (p : ℕ → C(ℝ≥0,ℝ)) :
    EuclideanSpace ℝ (Fin (k+1) × Fin m) :=
  WithLp.toLp 2 fun (j,r) ↦
    (p (k-j.val) (((r.succ.val:ℕ):ℝ≥0)*(x/m)) -
      p (k-j.val) (((r.castSucc.val:ℕ):ℝ≥0)*(x/m))) / Real.sqrt ((x:ℝ)/m)

theorem measurable_brownianLastPassageMeshIncrements (k m : ℕ) (x : ℝ≥0) :
    Measurable (brownianLastPassageMeshIncrements k m x) := by
  have mPack : Measurable (WithLp.toLp 2 : (Fin (k+1) × Fin m → ℝ) → EuclideanSpace ℝ (Fin (k+1) × Fin m)) :=
    (PiLp.continuous_toLp 2 _).measurable
  apply mPack.comp
  apply Measurable.of_eval
  intro p
  exact (((ContinuousMap.measurable_eval (Y := ℝ) (((p.2.succ.val:ℕ):ℝ≥0)*(x/m))).comp
    (measurable_pi_apply (k-p.1.val))).sub
    ((ContinuousMap.measurable_eval (Y := ℝ) (((p.2.castSucc.val:ℕ):ℝ≥0)*(x/m))).comp
    (measurable_pi_apply (k-p.1.val)))).div_const _

/-- The standardized mesh increments are a finite standard Gaussian vector. -/
theorem map_brownianLastPassageMeshIncrements (k m : ℕ) {x : ℝ≥0} (hx : 0 < x) (hm : 0 < m) :
    brownianMelonDriverLaw.map (brownianLastPassageMeshIncrements k m x) =
      stdGaussian (EuclideanSpace ℝ (Fin (k+1) × Fin m)) := by
  let Δ : ℝ≥0 := x/m
  have hΔ : 0 < Δ := div_pos hx (by exact_mod_cast hm)
  let t (j : Fin (m+1)) : ℝ≥0 := (j.val:ℝ≥0)*Δ
  have ht : Monotone t := fun i j hij ↦ mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show i.val ≤ j.val from hij)) Δ.coe_nonneg
  let G (p : C(ℝ≥0,ℝ)) (r : Fin m) := (p (t r.succ)-p (t r.castSucc))/Real.sqrt Δ
  have mG : Measurable G := Measurable.of_eval fun _ ↦
    ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).div_const _
  have hB := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal
  have hLaw (r : Fin m) : HasLaw (fun p ↦ G p r) (gaussianReal 0 1) brownianPathLaw := by
    have hDiff : t r.succ - t r.castSucc = Δ := by
      apply NNReal.coe_injective
      rw [NNReal.coe_sub (ht (Fin.castSucc_le_succ _))]
      simp only [t,Fin.val_succ,Fin.val_castSucc,NNReal.coe_mul,NNReal.coe_natCast,Nat.cast_add,Nat.cast_one,NNReal.coe_add,NNReal.coe_one]
      ring
    have hDist : nnDist (t r.succ : ℝ) (t r.castSucc : ℝ) = Δ := by
      apply NNReal.coe_injective
      rw [coe_nnDist,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr
        (show (t r.castSucc : ℝ) ≤ (t r.succ : ℝ) from ht (Fin.castSucc_le_succ _)))]
      exact (NNReal.coe_sub (ht (Fin.castSucc_le_succ _))).symm.trans (congrArg NNReal.toReal hDiff)
    have h := hB.hasLaw_sub (t r.succ) (t r.castSucc)
    change HasLaw (fun p : C(ℝ≥0,ℝ) ↦ p (t r.succ)-p (t r.castSucc))
      (gaussianReal 0 (nnDist (t r.succ : ℝ) (t r.castSucc : ℝ))) brownianPathLaw at h
    rw [hDist] at h
    have hσ : Real.sqrt (Δ:ℝ) ≠ 0 := (Real.sqrt_pos.2 (NNReal.coe_pos.mpr hΔ)).ne'
    have hScale : (Real.sqrt (Δ:ℝ))⁻¹ ^ 2 * (Δ:ℝ) = 1 := by
      rw [inv_pow,Real.sq_sqrt Δ.coe_nonneg,inv_mul_cancel₀ (NNReal.coe_pos.mpr hΔ).ne']
    have he : NNReal.mk ((Real.sqrt (Δ:ℝ))⁻¹ ^ 2) (by positivity)*Δ = 1 :=
      NNReal.coe_injective hScale
    simpa only [G,div_eq_inv_mul,mul_zero,he] using gaussianReal_const_mul h (Real.sqrt (Δ:ℝ))⁻¹
  have hInd : iIndepFun (fun (r : Fin m) p ↦ G p r) brownianPathLaw := by
    simpa only [G,div_eq_mul_inv,Function.comp_def] using (hB.hasIndepIncrements m t ht).comp
      (fun (_ : Fin m) (y : ℝ) ↦ y*(Real.sqrt (Δ:ℝ))⁻¹) (fun _ ↦ measurable_id.mul_const _)
  have hGrid := (hInd.hasLaw_pi hLaw).map_eq
  let W (j : Fin (k+1)) : ℕ := k-j.val
  have hW : Function.Injective W := fun i j h ↦ Fin.ext (by
    have hi := i.isLt
    have hj := j.isLt
    dsimp [W] at h
    omega)
  have hIndRows : iIndepFun (fun (j : Fin (k+1)) p ↦ G (p (W j))) brownianMelonDriverLaw :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ brownianPathLaw) (X := fun _ ↦ G) (fun _ ↦ mG)).precomp hW
  have hRow (j : Fin (k+1)) : HasLaw (fun p : ℕ → C(ℝ≥0,ℝ) ↦ G (p (W j)))
      (Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1)) brownianMelonDriverLaw :=
    (hInd.hasLaw_pi hLaw).comp (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ brownianPathLaw) (W j)).hasLaw
  have hRows := (hIndRows.hasLaw_pi hRow).map_eq
  let pack (w : Fin (k+1) → Fin m → ℝ) : EuclideanSpace ℝ (Fin (k+1) × Fin m) :=
    WithLp.toLp 2 (fun p ↦ w p.1 p.2)
  have mUncurry : Measurable (fun (w : Fin (k+1) → Fin m → ℝ) (p : Fin (k+1) × Fin m) ↦ w p.1 p.2) :=
    Measurable.of_eval fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have mToLp : Measurable (WithLp.toLp 2 : (Fin (k+1) × Fin m → ℝ) → EuclideanSpace ℝ (Fin (k+1) × Fin m)) :=
    (PiLp.continuous_toLp 2 _).measurable
  have mPack : Measurable pack := mToLp.comp mUncurry
  change brownianMelonDriverLaw.map (pack ∘ fun p j ↦ G (p (W j))) = _
  have mRows : Measurable (fun (p : ℕ → C(ℝ≥0,ℝ)) (j : Fin (k+1)) ↦ G (p (W j))) :=
    Measurable.of_eval fun j ↦ mG.comp (measurable_pi_apply (W j))
  rw [← Measure.map_map mPack mRows,hRows]
  change (Measure.pi (fun _ : Fin (k+1) ↦ Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1))).map
    ((WithLp.toLp 2) ∘ fun w (p : Fin (k+1) × Fin m) ↦ w p.1 p.2) = _
  rw [← Measure.map_map mToLp mUncurry]
  have hUncurry : (Measure.pi (fun _ : Fin (k+1) ↦ Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1))).map
      (fun w (p : Fin (k+1) × Fin m) ↦ w p.1 p.2) =
        Measure.pi (fun _ : Fin (k+1) × Fin m ↦ gaussianReal 0 1) := by
    symm
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply (Measurable.of_eval fun p ↦
        (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)) (MeasurableSet.univ_pi hs)]
    have he : (fun (w : Fin (k+1) → Fin m → ℝ) (p : Fin (k+1) × Fin m) ↦ w p.1 p.2) ⁻¹'
        Set.univ.pi s = Set.univ.pi (fun j ↦ Set.univ.pi (fun r ↦ s (j,r))) := by
      ext w
      simp only [mem_preimage, mem_univ_pi]
      exact Prod.forall
    rw [he,Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [← Finset.prod_product',Finset.univ_product_univ]
  rw [hUncurry,map_pi_eq_stdGaussian]

private theorem sum_gridCell_increments (F : ℕ → ℝ) {a b m : ℕ} (hab : a ≤ b) (hbm : b ≤ m) :
    (∑ r : Fin m, if a ≤ r.val ∧ r.val < b then F (r.val+1)-F r.val else 0) = F b-F a := by
  let D (i : ℕ) := F (i+1)-F i
  have hPrefix (c : ℕ) (hc : c ≤ m) : (∑ r : Fin m, if r.val < c then D r.val else 0) = F c-F 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ if r < c then D r else 0),← Finset.sum_filter]
    have he : (Finset.range m).filter (fun r ↦ r < c) = Finset.range c := by
      ext r
      simp only [Finset.mem_filter,Finset.mem_range]
      exact ⟨And.right,fun h ↦ ⟨h.trans_le hc,h⟩⟩
    rw [he]
    exact Finset.sum_range_sub F c
  have h (r : Fin m) : (if a ≤ r.val ∧ r.val < b then D r.val else 0) =
      (if r.val < b then D r.val else 0)-(if r.val < a then D r.val else 0) := by
    by_cases h₁ : r.val < a
    · simp [h₁,h₁.trans_le hab,show ¬ a ≤ r.val from h₁.not_ge]
    · by_cases h₂ : r.val < b
      · simp [h₁,h₂,le_of_not_gt h₁]
      · simp [h₁,h₂]
  change (∑ r : Fin m, if a ≤ r.val ∧ r.val < b then D r.val else 0) = _
  simp_rw [h]
  rw [Finset.sum_sub_distrib,hPrefix b hbm,hPrefix a (hab.trans hbm)]
  ring

private def uniformMeshTime (m : ℕ) (x : ℝ) (i : Fin (m+1)) : ℝ :=
  (i.val:ℝ)*(x/m)

private theorem uniformMeshTime_clocks {k m : ℕ} {x : ℝ} (hx : 0 ≤ x) (hm : 0 < m)
    (q : LastPassageGridClocks k m) :
    uniformMeshTime m x ∘ q.val ∈ lineEnsembleJumpTimes k 0 x := by
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    have hj := q.property.1 hij
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show (q.val i).val ≤ (q.val j).val from hj))
      (div_nonneg hx (Nat.cast_nonneg m))
  · simp only [Function.comp_apply,q.property.2.1,uniformMeshTime,Fin.val_zero,Nat.cast_zero,zero_mul]
  · simp only [Function.comp_apply,q.property.2.2,uniformMeshTime,Fin.val_last]
    field_simp [show (m:ℝ) ≠ 0 by positivity]

private theorem gaussianGridLastPassage_brownian_eq_sup {k m : ℕ} {x : ℝ≥0} (hx : 0 < x) (hm : 0 < m)
    (p : ℕ → C(ℝ≥0,ℝ)) :
    gaussianGridLastPassage k m x (brownianLastPassageMeshIncrements k m x p) =
      letI : Fintype (LastPassageGridClocks k m) := Fintype.ofFinite _
      Finset.univ.sup' Finset.univ_nonempty (fun q : LastPassageGridClocks k m ↦
        lineEnsemblePathWeight (brownianMelonDriverLines p) 0 k (uniformMeshTime m x ∘ q.val)) := by
  have hσ : Real.sqrt ((x:ℝ)/m) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  unfold gaussianGridLastPassage
  congr 1
  funext q
  rw [Finset.sum_comm]
  unfold lineEnsemblePathWeight
  apply Finset.sum_congr rfl
  intro j _
  let F (i : ℕ) := p (k-j.val) ((i:ℝ≥0)*(x/m))
  have hCell (r : Fin m) :
      (if gridOccupied q j r then Real.sqrt ((x:ℝ)/m)*
        (brownianLastPassageMeshIncrements k m x p) (j,r) else 0) =
      if (q.val j.castSucc).val ≤ r.val ∧ r.val < (q.val j.succ).val then F (r.val+1)-F r.val else 0 := by
    change (if gridOccupied q j r then Real.sqrt ((x:ℝ)/m)*
      ((F (r.val+1)-F r.val)/Real.sqrt ((x:ℝ)/m)) else 0) = _
    simp only [gridOccupied,Fin.le_def,Fin.lt_def,Fin.val_castSucc,mul_div_cancel₀ _ hσ]
  simp_rw [hCell]
  have hab : (q.val j.castSucc).val ≤ (q.val j.succ).val := q.property.1 (Fin.castSucc_le_succ j)
  have hbm : (q.val j.succ).val ≤ m := Nat.le_of_lt_succ (q.val j.succ).isLt
  rw [sum_gridCell_increments F hab hbm]
  have hDiv : ((x:ℝ)/(m:ℝ)).toNNReal = x/(m:ℝ≥0) := by
    rw [← NNReal.coe_natCast,← NNReal.coe_div,Real.toNNReal_coe]
  congr 1 <;>
    simp only [F,brownianMelonDriverLines,ContinuousMap.coe_mk,Function.comp_apply,uniformMeshTime,
      zero_add,Real.toNNReal_mul (Nat.cast_nonneg _),Real.toNNReal_natCast,hDiv]

private def roundLastPassageClocks {k : ℕ} {x : ℝ} (hx : 0 < x) (m : ℕ)
    (q : Fin (k+2) → ℝ) (hq : q ∈ lineEnsembleJumpTimes k 0 x) : LastPassageGridClocks k m := by
  have hMono : Monotone (fun j ↦ ((m:ℝ)*(q j/x))) :=
    fun _ _ hij ↦ mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hq.1 hij) hx.le) (Nat.cast_nonneg _)
  have hTop : (m:ℝ)*(q (Fin.last (k+1))/x) = m := by rw [hq.2.2,div_self hx.ne',mul_one]
  let v (j : Fin (k+2)) : Fin (m+1) :=
    ⟨⌊(m:ℝ)*(q j/x)⌋₊, Nat.lt_succ_of_le ((Nat.floor_mono (hMono (Fin.le_last j))).trans
      (by change ⌊(m:ℝ)*(q (Fin.last (k+1))/x)⌋₊ ≤ m; rw [hTop,Nat.floor_natCast]))⟩
  refine ⟨v,⟨?_,?_,?_⟩⟩
  · exact fun _ _ hij ↦ Nat.floor_mono (hMono hij)
  · exact Fin.ext (by simp [v,hq.2.1])
  · exact Fin.ext (by simp [v,hq.2.2,hx.ne'])

/-- Last passage in the Gaussian coordinates of the Brownian mesh tends
pointwise to the continuous Brownian last passage. -/
theorem tendsto_gaussianGridLastPassage_brownian {k : ℕ} {x : ℝ≥0} (hx : 0 < x)
    (p : ℕ → C(ℝ≥0,ℝ)) :
    Tendsto (fun m : ℕ ↦ gaussianGridLastPassage k (m+1) x
        (brownianLastPassageMeshIncrements k (m+1) x p)) atTop
      (𝓝 (lineEnsembleLastPassage (brownianMelonDriverLines p) 0 k 0 x)) := by
  let f := brownianMelonDriverLines p
  obtain ⟨q,hq,hMax,-⟩ := exists_lineEnsembleLastPassage_maximizer f 0 k (NNReal.coe_nonneg x)
  let v (m : ℕ) := roundLastPassageClocks (NNReal.coe_pos.mpr hx) (m+1) q hq
  have hV (j : Fin (k+2)) :
      Tendsto (fun m : ℕ ↦ uniformMeshTime (m+1) x ((v m).val j)) atTop (𝓝 (q j)) := by
    have hq₀ : 0 ≤ q j := hq.2.1 ▸ hq.1 (Fin.zero_le j)
    have h0 : 0 ≤ q j/(x:ℝ) := div_nonneg hq₀ x.coe_nonneg
    have hM := ((tendsto_poissonGrid_floor_div _ h0).comp (tendsto_add_atTop_nat 1)).mul_const (x:ℝ)
    convert hM using 1
    · funext m
      unfold uniformMeshTime
      simp only [Function.comp_apply,v,roundLastPassageClocks,← Int.floor_toNat]
      ring
    · rw [div_mul_cancel₀ _ (NNReal.coe_pos.mpr hx).ne']
  have hC : Tendsto (fun m : ℕ ↦ lineEnsemblePathWeight f 0 k
      (uniformMeshTime (m+1) x ∘ (v m).val)) atTop (𝓝 (lineEnsembleLastPassage f 0 k 0 x)) := by
    have h := tendsto_pi_nhds.mpr hV
    rw [hMax]
    have hc : Continuous (lineEnsemblePathWeight f 0 k) :=
      (continuous_lineEnsemblePathWeight 0 k).comp ((continuous_const (y := f)).prodMk continuous_id)
    exact hc.continuousAt.tendsto.comp h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hC tendsto_const_nhds (fun m ↦ ?_) (fun m ↦ ?_)
  · rw [gaussianGridLastPassage_brownian_eq_sup hx (Nat.succ_pos _)]
    let : Fintype (LastPassageGridClocks k (m+1)) := Fintype.ofFinite _
    exact Finset.le_sup' (fun q : LastPassageGridClocks k (m+1) ↦
      lineEnsemblePathWeight f 0 k (uniformMeshTime (m+1) x ∘ q.val)) (Finset.mem_univ (v m))
  · rw [gaussianGridLastPassage_brownian_eq_sup hx (Nat.succ_pos _),Finset.sup'_le_iff]
    exact fun r _ ↦ lineEnsemblePathWeight_le_lastPassage f 0 k
      (uniformMeshTime_clocks x.coe_nonneg (Nat.succ_pos _) r)

/-- A rank-independent exponential moment for the difference between
two independent Brownian last-passage samples. -/
theorem lintegral_exp_sub_brownianLastPassage_le (k : ℕ) {x : ℝ≥0} (hx : 0 < x) (l : ℝ) :
    let L (p : ℕ → C(ℝ≥0,ℝ)) := lineEnsembleLastPassage (brownianMelonDriverLines p) 0 k 0 x
    (∫⁻ p, ENNReal.ofReal (Real.exp (l*(L p.2-L p.1)))
      ∂brownianMelonDriverLaw.prod brownianMelonDriverLaw) ≤
        ENNReal.ofReal (Real.exp ((l*(Real.pi/2))^2*(x:ℝ)/2)) := by
  let Ω := ℕ → C(ℝ≥0,ℝ)
  let μ := brownianMelonDriverLaw
  let L (p : Ω) := lineEnsembleLastPassage (brownianMelonDriverLines p) 0 k 0 x
  let Z (n : ℕ) := brownianLastPassageMeshIncrements k (n+1) x
  let G (n : ℕ) := gaussianGridLastPassage k (n+1) x
  let F (n : ℕ) (p : Ω × Ω) := ENNReal.ofReal (Real.exp (l*(G n (Z n p.2)-G n (Z n p.1))))
  let T := ENNReal.ofReal (Real.exp ((l*(Real.pi/2))^2*(x:ℝ)/2))
  have mZ (n : ℕ) : Measurable (Z n) := measurable_brownianLastPassageMeshIncrements _ _ _
  have mG (n : ℕ) : Continuous (G n) := (gaussianGridLastPassage_lipschitz x.coe_nonneg).continuous
  have mF (n : ℕ) : Measurable (F n) := by
    exact (measurable_const.mul
      (((mG n).measurable.comp ((mZ n).comp measurable_snd)).sub
        ((mG n).measurable.comp ((mZ n).comp measurable_fst)))).exp.ennreal_ofReal
  have hApprox (n : ℕ) : (∫⁻ p, F n p ∂μ.prod μ) ≤ T := by
    let K (p : EuclideanSpace ℝ (Fin (k+1) × Fin (n+1)) × EuclideanSpace ℝ (Fin (k+1) × Fin (n+1))) :=
      ENNReal.ofReal (Real.exp (l*(G n p.2-G n p.1)))
    have mK : Measurable K := (measurable_const.mul
      (((mG n).measurable.comp measurable_snd).sub ((mG n).measurable.comp measurable_fst))).exp.ennreal_ofReal
    have hMap := map_brownianLastPassageMeshIncrements k (n+1) hx (Nat.succ_pos _)
    have h := lintegral_exp_sub_le_stdGaussian (gaussianGridLastPassage_lipschitz (k := k) (m := n+1) x.coe_nonneg) l
    change (∫⁻ p, K p ∂(stdGaussian _).prod (stdGaussian _)) ≤ _ at h
    rw [← hMap,Measure.map_prod_map μ μ (mZ n) (mZ n),lintegral_map mK ((mZ n).prodMap (mZ n))] at h
    change (∫⁻ p, F n p ∂μ.prod μ) ≤ ENNReal.ofReal (Real.exp ((l*(Real.pi/2))^2*(Real.sqrt (x:ℝ))^2/2)) at h
    rw [Real.sq_sqrt x.coe_nonneg] at h
    exact h
  have hLimit (p : Ω × Ω) : liminf (fun n ↦ F n p) atTop =
      ENNReal.ofReal (Real.exp (l*(L p.2-L p.1))) := by
    have ht (w : Ω) : Tendsto (fun n ↦ G n (Z n w)) atTop (𝓝 (L w)) :=
      tendsto_gaussianGridLastPassage_brownian hx w
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp (((ht p.2).sub (ht p.1)).const_mul l))).liminf_eq
  change (∫⁻ p, ENNReal.ofReal (Real.exp (l*(L p.2-L p.1))) ∂μ.prod μ) ≤ T
  simp_rw [← hLimit]
  exact (lintegral_liminf_le mF).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall hApprox).frequently)

/-- A centered event of mass at least one half, together with the
two-sample concentration bound, controls the two tails about that center. -/
theorem measure_brownianLastPassage_abs_sub_gt_le (k : ℕ) {x : ℝ≥0} (hx : 0 < x)
    (c U R : ℝ)
    (hCenter : ENNReal.ofReal (1/2:ℝ) ≤ brownianMelonDriverLaw {p |
      |lineEnsembleLastPassage (brownianMelonDriverLines p) 0 k 0 x-c| < U}) :
    brownianMelonDriverLaw {p | R < |lineEnsembleLastPassage (brownianMelonDriverLines p) 0 k 0 x-c|} ≤
      ENNReal.ofReal (4*Real.exp ((Real.pi/2)^2*(x:ℝ)/2+U-R)) := by
  let μ := brownianMelonDriverLaw
  let L (p : ℕ → C(ℝ≥0,ℝ)) := lineEnsembleLastPassage (brownianMelonDriverLines p) 0 k 0 x
  let T := (Real.pi/2)^2*(x:ℝ)/2
  let A := {p | |L p-c| < U}
  let B := {p | R < |L p-c|}
  let F (p : (ℕ → C(ℝ≥0,ℝ)) × (ℕ → C(ℝ≥0,ℝ))) :=
    ENNReal.ofReal (Real.exp (L p.2-L p.1)) + ENNReal.ofReal (Real.exp (-(L p.2-L p.1)))
  have mL : Measurable L := measurable_brownianMelonDriverLastPassage _ _ _
  have mAbs : Measurable (fun p ↦ |L p-c|) := continuous_abs.measurable.comp (mL.sub_const c)
  have mA : MeasurableSet A := measurableSet_lt mAbs measurable_const
  have mB : MeasurableSet B := measurableSet_lt measurable_const mAbs
  have hF : (∫⁻ p, F p ∂μ.prod μ) ≤ ENNReal.ofReal (2*Real.exp T) := by
    have mDiff : Measurable (fun p : (ℕ → C(ℝ≥0,ℝ)) × (ℕ → C(ℝ≥0,ℝ)) ↦ L p.2-L p.1) :=
      (mL.comp measurable_snd).sub (mL.comp measurable_fst)
    unfold F
    rw [lintegral_add_left mDiff.exp.ennreal_ofReal _,
      show (2:ℝ)*Real.exp T = Real.exp T+Real.exp T by ring,
      ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
    exact add_le_add
      (by simpa only [one_mul,T] using lintegral_exp_sub_brownianLastPassage_le k hx 1)
      (by simpa only [neg_one_mul,one_mul,neg_sq,T] using lintegral_exp_sub_brownianLastPassage_le k hx (-1))
  have hOn (p : (ℕ → C(ℝ≥0,ℝ)) × (ℕ → C(ℝ≥0,ℝ))) (hp : p ∈ A ×ˢ B) :
      ENNReal.ofReal (Real.exp (R-U)) ≤ F p := by
    have hAbs : |L p.2-c| ≤ |L p.2-L p.1|+|L p.1-c| := by
      rw [show L p.2-c = (L p.2-L p.1)+(L p.1-c) by ring]
      exact abs_add_le _ _
    have hDiff : R-U ≤ |L p.2-L p.1| := by
      have h₁ : |L p.1-c| < U := hp.1
      have h₂ : R < |L p.2-c| := hp.2
      linarith
    apply (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hDiff)).trans
    unfold F
    rcases le_total 0 (L p.2-L p.1) with h | h
    · rw [abs_of_nonneg h]
      exact le_add_right le_rfl
    · rw [abs_of_nonpos h]
      exact le_add_left le_rfl
  have hLow : ENNReal.ofReal (Real.exp (R-U))*(ENNReal.ofReal (1/2:ℝ)*μ B) ≤ ∫⁻ p, F p ∂μ.prod μ := by
    calc
      _ ≤ ENNReal.ofReal (Real.exp (R-U))*(μ A*μ B) := by gcongr
      _ = ENNReal.ofReal (Real.exp (R-U))*(μ.prod μ) (A ×ˢ B) := by rw [Measure.prod_prod]
      _ = ∫⁻ p, (A ×ˢ B).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (R-U))) p ∂μ.prod μ := by
        rw [lintegral_indicator_const (mA.prod mB)]
      _ ≤ _ := lintegral_mono fun p ↦ by
        by_cases hp : p ∈ A ×ˢ B
        · rw [indicator_of_mem hp]
          exact hOn p hp
        · rw [indicator_of_notMem hp]
          exact bot_le
  have hNe : ENNReal.ofReal (Real.exp (R-U)*(1/2)) ≠ 0 := by positivity
  have hMul : μ B*ENNReal.ofReal (Real.exp (R-U)*(1/2)) ≤ ENNReal.ofReal (2*Real.exp T) := by
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _),show μ B*(ENNReal.ofReal (Real.exp (R-U))*ENNReal.ofReal (1/2:ℝ)) =
      ENNReal.ofReal (Real.exp (R-U))*(ENNReal.ofReal (1/2:ℝ)*μ B) by ac_rfl]
    exact hLow.trans hF
  apply ((ENNReal.le_div_iff_mul_le (Or.inl hNe) (Or.inl ENNReal.ofReal_ne_top)).mpr hMul).trans_eq
  rw [← ENNReal.ofReal_div_of_pos (by positivity : 0 < Real.exp (R-U)*(1/2))]
  congr 1
  rw [div_mul_eq_div_div,mul_div_assoc,← Real.exp_sub]
  rw [show T-(R-U) = (Real.pi/2)^2*(x:ℝ)/2+U-R by dsimp [T]; ring]
  ring

end HalfSpaceKPZ.Polymer
