module

public import HalfSpaceKPZ.Polymer.JointPolymerLimit
public import HalfSpaceKPZ.Polymer.PolymerOrder
public import HalfSpaceKPZ.Probability.PositiveAssociation
import Mathlib.Probability.Independence.Basic
import HalfSpaceKPZ.Probability.SHEContinuousPositivity

/-! # Positive association of finite full-space SHE kernel observations -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private def jointPolymerSites {I : Type*} [Fintype I] (p q : I → EvenSite) : Finset Site :=
  Finset.univ.biUnion fun i ↦ Finset.univ.biUnion fun w : Fin (stepCount (p i) (q i)) → Bool ↦
    (vertices (p i) (List.ofFn w)).toFinset

private theorem mem_jointPolymerSites {I : Type*} [Fintype I] (p q : I → EvenSite)
    (i : I) (w : Fin (stepCount (p i) (q i)) → Bool) {v : Site}
    (hv : v ∈ vertices (p i) (List.ofFn w)) :
    v ∈ jointPolymerSites p q := by
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr
    ⟨w,Finset.mem_univ _,List.mem_toFinset.mpr hv⟩⟩

private theorem isPositivelyAssociated_jointFullLogGamma {I : Type*} [Fintype I]
    (N : ℕ) (p q : I → EvenSite) :
    IsPositivelyAssociated ((environmentLaw (latticeTheta N)).map
      (fun ω i ↦ normalizedLogGammaPartition N .full 0 (p i) (q i) ω)) := by
  classical
  let S := jointPolymerSites p q
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let μ := environmentLaw (latticeTheta N)
  let G (ω : Environment) (i : Fin (Fintype.card S)) := bulkWeight ω (e i).val
  let W (z : Fin (Fintype.card S) → ℝ) (v : Site) :=
    if h : v ∈ S then max (z (e.symm ⟨v,h⟩)) 0 else 0
  let P (z : Fin (Fintype.card S) → ℝ) (i : I) :=
    (N:ℝ)^(stepCount (p i) (q i)/2+1) * partition (W z) (p i) (q i)
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; positivity
  let : IsProbabilityMeasure μ := isProbabilityMeasure_environmentLaw hθ
  have mG (i : Fin (Fintype.card S)) : Measurable (fun ω ↦ G ω i) :=
    measurable_environment_bulkWeight _
  have mG' : Measurable G := Measurable.of_eval mG
  have hG : iIndepFun (fun i ω ↦ G ω i) μ :=
    (iIndepFun_environment_weights hθ 0).precomp
      ((Sum.inl_injective.comp Subtype.val_injective).comp e.injective)
  let ν (i : Fin (Fintype.card S)) := μ.map (fun ω ↦ G ω i)
  have hν (i : Fin (Fintype.card S)) : IsProbabilityMeasure (ν i) :=
    (Measure.isProbabilityMeasure_map_iff (mG i).aemeasurable).2 inferInstance
  let _ : ∀ i, IsProbabilityMeasure (ν i) := hν
  have hGMap : μ.map G = Measure.pi ν :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (mG i).aemeasurable)).mp hG
  have mW (v : Site) : Measurable (fun z ↦ W z v) := by
    unfold W
    split_ifs
    · exact (measurable_pi_apply _).max measurable_const
    · exact measurable_const
  have mP : Measurable P := by
    apply Measurable.of_eval
    intro i
    unfold P partition
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro word _
    split_ifs
    · unfold pathWeight
      let V := vertices (p i : Site) (List.ofFn word)
      simpa only [List.map_map,Function.comp_def] using
        (List.measurable_fun_prod (V.map (fun v z ↦ W z v)) (fun f hf ↦ by
          obtain ⟨v,_,rfl⟩ := List.mem_map.mp hf
          exact mW v))
    · exact measurable_const
  have hP : Monotone P := by
    intro z z' hz i
    unfold P
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold partition
    apply Finset.sum_le_sum
    intro w _
    split_ifs
    · unfold pathWeight
      apply List.prod_map_le_prod_map₀
      · intro v _
        unfold W
        split_ifs
        · exact le_max_right _ _
        · rfl
      · intro v _
        unfold W
        split_ifs
        · exact max_le_max (hz _) le_rfl
        · rfl
    · rfl
  have hEq : (fun ω i ↦ normalizedLogGammaPartition N .full 0 (p i) (q i) ω) =ᵐ[μ] P ∘ G := by
    filter_upwards [ae_bulkWeight_pos hθ] with ω hω
    funext i
    change (N:ℝ)^(stepCount (p i) (q i)/2+1)*partition (bulkWeight ω) (p i) (q i) =
      (N:ℝ)^(stepCount (p i) (q i)/2+1)*partition (W (G ω)) (p i) (q i)
    congr 1
    unfold partition
    apply Finset.sum_congr rfl
    intro w _
    split_ifs
    · unfold pathWeight
      congr 1
      apply List.map_congr_left
      intro v hv
      have hV : v ∈ S := mem_jointPolymerSites p q i w hv
      simp only [W,dite_eq_left hV,G,e.apply_symm_apply,max_eq_left (hω v).le]
    · rfl
  have hPMap := (isPositivelyAssociated_pi_fin ν).map mP hP
  rw [Measure.map_congr hEq,← Measure.map_map mP mG',hGMap]
  exact hPMap

/-- Full-space SHE kernel values inherit positive association for bounded
continuous increasing tests from their joint lattice approximation. -/
theorem integral_mul_ge_of_monotone_fullSHE {I : Type*} [Fintype I]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (e : I → SHEEndpointDomain univ)
    (f g : BoundedContinuousFunction (I → ℝ) ℝ)
    (hf : Monotone f) (hg : Monotone g)
    (hF : ∀ x, f x ∈ Icc (0:ℝ) 1) (hG : ∀ x, g x ∈ Icc (0:ℝ) 1) :
    (∫ ω, f (fun i ↦ Z.kernel (e i) ω) ∂whiteNoiseLaw)*
      (∫ ω, g (fun i ↦ Z.kernel (e i) ω) ∂whiteNoiseLaw) ≤
      ∫ ω, f (fun i ↦ Z.kernel (e i) ω)*g (fun i ↦ Z.kernel (e i) ω) ∂whiteNoiseLaw := by
  let d (i : I) : WalkLimitInput :=
    ⟨.full,0,(fun N ↦ approximateEvenSite N (e i).val.1),
      (fun N ↦ approximateEvenSite N (e i).val.2),(e i).val.1,(e i).val.2,(e i).property.2.2,
      tendsto_scaled_approximateEvenSite _,tendsto_scaled_approximateEvenSite _,
      Or.inl rfl,Or.inl rfl,Eventually.of_forall fun _ ↦ ⟨Or.inl rfl,Or.inl rfl⟩⟩
  let P (N : ℕ) (ω : Environment) (i : I) :=
    normalizedLogGammaPartition N .full 0 ((d i).p N) ((d i).q N) ω
  let Q (ω : NoiseTests → ℝ) (i : I) := Z.kernel (e i) ω
  let μ (N : ℕ) := environmentLaw (latticeTheta N)
  have mP (N : ℕ) : Measurable (P N) :=
    Measurable.of_eval fun _ ↦ measurable_normalizedLogGammaPartition _ _ _ _ _
  have hQ : (fun ω i ↦ (d i).she ω) =ᵐ[whiteNoiseLaw] Q := by
    have h (i : I) : (d i).she =ᵐ[whiteNoiseLaw] Z.kernel (e i) := by
      rw [(d i).she_full rfl]
      exact Z.ae_eq _
    exact (ae_all_iff.mpr h).mono fun ω hω ↦ funext hω
  have h₀ := (tendstoInDistribution_jointLogGammaPolymer d).continuous_comp
    (PiLp.continuous_ofLp 2 (fun _ : I ↦ ℝ))
  have h : TendstoInDistribution P atTop Q μ whiteNoiseLaw :=
    h₀.congr (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) hQ
  have hTest := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable h.aemeasurable_limit).mp h
  have hL := (hTest f).mul (hTest g)
  have hR := hTest (f*g)
  apply le_of_tendsto_of_tendsto hL hR
  apply Eventually.of_forall
  intro N
  have hAssoc := isPositivelyAssociated_jointFullLogGamma N (fun i ↦ (d i).p N) (fun i ↦ (d i).q N)
  have hT := hAssoc f g f.continuous.measurable g.continuous.measurable hf hg hF hG
  have hFG : Measurable (fun x ↦ f x*g x) := f.continuous.measurable.mul g.continuous.measurable
  change (∫ x, f x ∂(μ N).map (P N))*(∫ x, g x ∂(μ N).map (P N)) ≤
    ∫ x, f x*g x ∂(μ N).map (P N) at hT
  rw [integral_map (mP N).aemeasurable f.continuous.aestronglyMeasurable,
    integral_map (mP N).aemeasurable g.continuous.aestronglyMeasurable,
    integral_map (mP N).aemeasurable hFG.aestronglyMeasurable] at hT
  exact hT

/-- The same positive association holds for two decreasing tests. -/
theorem integral_mul_ge_of_antitone_fullSHE {I : Type*} [Fintype I]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (e : I → SHEEndpointDomain univ) (f g : BoundedContinuousFunction (I → ℝ) ℝ)
    (hf : Antitone f) (hg : Antitone g)
    (hF : ∀ x, f x ∈ Icc (0:ℝ) 1) (hG : ∀ x, g x ∈ Icc (0:ℝ) 1) :
    (∫ ω, f (fun i ↦ Z.kernel (e i) ω) ∂whiteNoiseLaw)*
      (∫ ω, g (fun i ↦ Z.kernel (e i) ω) ∂whiteNoiseLaw) ≤
      ∫ ω, f (fun i ↦ Z.kernel (e i) ω)*g (fun i ↦ Z.kernel (e i) ω) ∂whiteNoiseLaw := by
  let Q (ω : NoiseTests → ℝ) (i : I) := Z.kernel (e i) ω
  have mQ : Measurable Q := Measurable.of_eval fun _ ↦ mZ.comp (measurable_const.prodMk measurable_id)
  have hf₁ : Monotone (1-f : BoundedContinuousFunction (I → ℝ) ℝ) :=
    fun _ _ h ↦ sub_le_sub_left (hf h) 1
  have hg₁ : Monotone (1-g : BoundedContinuousFunction (I → ℝ) ℝ) :=
    fun _ _ h ↦ sub_le_sub_left (hg h) 1
  have hF₁ (x : I → ℝ) : (1-f : BoundedContinuousFunction (I → ℝ) ℝ) x ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (hF x).2,sub_le_self _ (hF x).1⟩
  have hG₁ (x : I → ℝ) : (1-g : BoundedContinuousFunction (I → ℝ) ℝ) x ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (hG x).2,sub_le_self _ (hG x).1⟩
  have h := integral_mul_ge_of_monotone_fullSHE Z e (1-f) (1-g) hf₁ hg₁ hF₁ hG₁
  have isInt (H : BoundedContinuousFunction (I → ℝ) ℝ) (hH : ∀ x, H x ∈ Icc (0:ℝ) 1) :
      Integrable (fun ω ↦ H (Q ω)) whiteNoiseLaw :=
    Integrable.of_bound (H.continuous.measurable.comp mQ).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (hH (Q ω)).1]
        exact (hH (Q ω)).2)
  have iF := isInt f hF
  have iG := isInt g hG
  have iFG : Integrable (fun ω ↦ f (Q ω)*g (Q ω)) whiteNoiseLaw :=
    isInt (f*g) (fun x ↦ ⟨mul_nonneg (hF x).1 (hG x).1,
      (mul_le_mul_of_nonneg_right (hF x).2 (hG x).1).trans (by simpa using (hG x).2)⟩)
  change (∫ ω, (1:ℝ)-f (Q ω) ∂whiteNoiseLaw)*(∫ ω, (1:ℝ)-g (Q ω) ∂whiteNoiseLaw) ≤
    ∫ ω, ((1:ℝ)-f (Q ω))*((1:ℝ)-g (Q ω)) ∂whiteNoiseLaw at h
  have hForm (ω) : ((1:ℝ)-f (Q ω))*((1:ℝ)-g (Q ω)) =
      ((1:ℝ)-f (Q ω))-g (Q ω)+f (Q ω)*g (Q ω) := by ring
  simp_rw [hForm] at h
  have iOne : Integrable (fun _ : NoiseTests → ℝ ↦ (1:ℝ)) whiteNoiseLaw := integrable_const _
  have eAdd := integral_add ((iOne.sub iF).sub iG) iFG
  have eSub := integral_sub (iOne.sub iF) iG
  simp only [Pi.sub_apply] at eAdd eSub
  rw [eAdd,eSub,integral_sub iOne iF,integral_sub iOne iG] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  change (∫ ω, f (Q ω) ∂whiteNoiseLaw)*(∫ ω, g (Q ω) ∂whiteNoiseLaw) ≤
    ∫ ω, f (Q ω)*g (Q ω) ∂whiteNoiseLaw
  nlinarith only [h]

private def clippedSHELaplaceTest (i : Fin 2) (c : ℝ) (hc : 0 ≤ c) :
    BoundedContinuousFunction (Fin 2 → ℝ) ℝ := by
  let H (u : Fin 2 → ℝ) := exp (-(c*max (u i) 0))
  have hH (u : Fin 2 → ℝ) : H u ∈ Icc (0:ℝ) 1 :=
    ⟨exp_nonneg _,exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc (le_max_right _ _)))⟩
  refine ⟨⟨H,by dsimp [H]; fun_prop⟩,1,fun u v ↦ ?_⟩
  rw [Real.dist_eq,abs_le]
  exact ⟨by linarith only [(hH u).1,(hH v).2],by linarith only [(hH u).2,(hH v).1]⟩

/-- The actual two-terminal Laplace value is bounded below by the
product of its two one-terminal values, at all nonnegative coefficients. -/
theorem fullSHE_twoTerminal_laplace_ge_product
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel))
    (e₀ e₁ : SHEEndpointDomain univ) {c₀ c₁ : ℝ} (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) :
    (∫ ω, exp (-(c₀*Z.kernel e₀ ω)) ∂whiteNoiseLaw)*
      (∫ ω, exp (-(c₁*Z.kernel e₁ ω)) ∂whiteNoiseLaw) ≤
      ∫ ω, exp (-(c₀*Z.kernel e₀ ω+c₁*Z.kernel e₁ ω)) ∂whiteNoiseLaw := by
  let e : Fin 2 → SHEEndpointDomain univ := ![e₀,e₁]
  let c : Fin 2 → ℝ := ![c₀,c₁]
  have hc : ∀ i, 0 ≤ c i := Fin.forall_fin_two.2 ⟨h₀,h₁⟩
  let f (i : Fin 2) := clippedSHELaplaceTest i (c i) (hc i)
  have hEval (i : Fin 2) (u : Fin 2 → ℝ) : f i u = exp (-(c i*max (u i) 0)) := rfl
  have hAnti (i : Fin 2) : Antitone (f i) := by
    intro u v huv
    rw [hEval,hEval]
    exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (max_le_max (huv i) le_rfl) (hc i)))
  have hMem (i : Fin 2) (u : Fin 2 → ℝ) : f i u ∈ Icc (0:ℝ) 1 := by
    rw [hEval]
    exact ⟨exp_nonneg _,exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hc i) (le_max_right _ _)))⟩
  have h := integral_mul_ge_of_antitone_fullSHE Z mZ e (f 0) (f 1)
    (hAnti 0) (hAnti 1) (hMem 0) (hMem 1)
  have hE (i : Fin 2) : (fun ω ↦ f i (fun j ↦ Z.kernel (e j) ω)) =ᵐ[whiteNoiseLaw]
      fun ω ↦ exp (-(c i*Z.kernel (e i) ω)) := by
    filter_upwards [Z.ae_pos_full] with ω hω
    rw [hEval,max_eq_left (hω _).le]
  have hProd : (fun ω ↦ f 0 (fun j ↦ Z.kernel (e j) ω)*f 1 (fun j ↦ Z.kernel (e j) ω)) =ᵐ[whiteNoiseLaw]
      (fun ω ↦ exp (-(c₀*Z.kernel e₀ ω+c₁*Z.kernel e₁ ω))) := by
    filter_upwards [hE 0,hE 1] with ω hE₀ hE₁
    rw [show f 0 (fun j ↦ Z.kernel (e j) ω) = _ from hE₀,
      show f 1 (fun j ↦ Z.kernel (e j) ω) = _ from hE₁,← exp_add]
    change exp (-(c₀*Z.kernel e₀ ω)+ -(c₁*Z.kernel e₁ ω)) = _
    rw [neg_add]
  rw [integral_congr_ae (hE 0),integral_congr_ae (hE 1),integral_congr_ae hProd] at h
  exact h

end HalfSpaceKPZ.Polymer
