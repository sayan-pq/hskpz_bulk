module

public import HalfSpaceKPZ.Polymer.ACQInitialContourBounds
public import HalfSpaceKPZ.Polymer.ACQSquareLogGammaDensity
import HalfSpaceKPZ.Polymer.WhittakerSameSideBarnes
import HalfSpaceKPZ.Polymer.FredholmFiniteTermLimit
import HalfSpaceKPZ.Polymer.LogGammaShapeContinuity

/-! # The initial circle Fredholm determinant at coincident row nodes -/

public section

open Filter Finset Metric MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem continuous_logGammaMellinFactor_nodes {d : ℕ} (ν : Fin d → ℝ) (r : ℝ)
    (z : ℂ) : Continuous (fun α : Fin d → ℝ ↦ logGammaMellinFactor α ν r z) := by
  unfold logGammaMellinFactor
  apply continuous_const.mul
  apply continuous_finsetProd
  intro j _
  exact Complex.differentiable_one_div_Gamma.continuous.comp' (by fun_prop)

private theorem tendsto_squareSpectralLogGammaLaplace {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {α : ℕ → Fin (n+1) → ℝ} {α₀ ν : Fin (n+1) → ℝ} {l u : ℝ}
    (hl : 0 < l) (hlu : l ≤ u) (h₀ : ∀ i j, ν i-α₀ j ∈ Icc l u)
    (hα : ∀ j, Tendsto (fun k ↦ α k j) atTop (𝓝 (α₀ j)))
    (hBox : ∀ᶠ k in atTop, ∀ i j, ν i-α k j ∈ Icc l u) :
    Tendsto (fun k ↦ squareSpectralLogGammaLaplace n (α k) ν r) atTop
      (𝓝 (squareSpectralLogGammaLaplace n α₀ ν r)) := by
  let X := (Fin (n+1) × Fin (n+1)) → ℝ
  let g := grskLogged (geometricRSKRectangle (n+1) (n+1))
  let S (x : X) := exp (-(r*exp (x (Fin.last n,Fin.last n))))
  have mg : Measurable g := (measurePreserving_log_geometricRSKRectangle (n+1) (n+1)).measurable
  have mS : Measurable S := ((measurable_pi_apply _).exp.const_mul r).neg.exp
  have hS (x : X) : ‖S x‖ ≤ 1 := by
    unfold S
    rw [Real.norm_of_nonneg (exp_nonneg _),exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hr (exp_nonneg _))
  have hmap (a : Fin (n+1) → ℝ) : squareSpectralLogGammaLaplace n a ν r =
      ∫ x, (S ∘ g) x ∂((Measure.pi (fun p : Fin (n+1) × Fin (n+1) ↦
        inverseGammaMeasure (ν p.1-a p.2))).map (fun w p ↦ log (w p))) := by
    unfold squareSpectralLogGammaLaplace
    exact integral_map_of_stronglyMeasurable mg mS.stronglyMeasurable
  have h := tendsto_integral_logGammaPi_of_shapes hl hlu (fun p ↦ h₀ p.1 p.2)
    (fun p ↦ tendsto_const_nhds.sub (hα p.2)) (hBox.mono fun _ h p ↦ h p.1 p.2)
    (S ∘ g) (mS.comp mg) (fun x ↦ hS (g x))
  rw [hmap α₀]
  exact h.congr fun k ↦ (hmap (α k)).symm

private theorem tendsto_circleLogGammaKernel_of_nodes {n : ℕ} {ν : Fin (n+1) → ℝ}
    {r b : ℝ} {c : ℂ} {R : ℝ} {α : ℕ → Fin (n+1) → ℝ} {α₀ : Fin (n+1) → ℝ}
    (hα : Tendsto α atTop (𝓝 α₀))
    (hF₀ : ∀ t, logGammaMellinFactor α₀ ν r (circleMap c R t) ≠ 0)
    (mA : ∀ k, Measurable (Function.uncurry (circleLogGammaFactorA (α k) ν r b c R)))
    (mB : Measurable (Function.uncurry (circleLogGammaFactorB b c R)))
    {D : ℝ → ℝ} (hD : Integrable D) (hD₀ : ∀ y, 0 ≤ D y)
    (hA : ∀ k t y, ‖circleLogGammaFactorA (α k) ν r b c R t y‖ ≤ D y)
    {B : ℝ} (hB : ∀ y t, ‖circleLogGammaFactorB b c R y t‖ ≤ B) (t t' : ℝ) :
    Tendsto (fun k ↦ circleLogGammaKernel (α k) ν r b c R t t') atTop
      (𝓝 (circleLogGammaKernel α₀ ν r b c R t t')) := by
  unfold circleLogGammaKernel
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ D y*B) ?_ ?_ (hD.mul_const B) ?_
  · exact Eventually.of_forall fun k ↦ ((mA k).comp (measurable_const.prodMk measurable_id) |>.mul
      (mB.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  · exact Eventually.of_forall fun k ↦ ae_of_all _ fun y ↦ by
      rw [norm_mul]
      exact mul_le_mul (hA k t y) (hB y t') (norm_nonneg _) (hD₀ y)
  · apply ae_of_all
    intro y
    let v := circleMap c R t
    let w := (b:ℂ)+(y:ℂ)*Complex.I
    have hF (z : ℂ) := (continuous_logGammaMellinFactor_nodes ν r z).continuousAt.tendsto.comp hα
    unfold circleLogGammaFactorA
    dsimp only
    exact ((tendsto_const_nhds.mul ((hF w).const_mul _ |>.div (hF v) (hF₀ t))).mul tendsto_const_nhds)

/-- On the fixed initial contours, the homogeneous square Laplace
transform is the coincident-node Fredholm determinant. The approximation uses the
Barnes pairing at distinct row nodes and a
common finite Fredholm degree. -/
theorem squareSpectralLogGammaLaplace_homogeneous_eq_circleFredholm_and_truncates (n : ℕ)
    {γ r : ℝ} (hγ : 1 ≤ γ) (hr : 0 < r) :
    (squareSpectralLogGammaLaplace n (fun _ ↦ 0) (fun _ ↦ γ) r : ℂ) =
      fredholmPlusDet (volume.restrict (Ioc 0 (2*π)))
        (circleLogGammaKernel (fun _ : Fin (n+1) ↦ 0) (fun _ ↦ γ) r (1/2) 0 (1/4)) ∧
    ∀ k : ℕ, n+1 < k → fredholmPlusTerm (volume.restrict (Ioc 0 (2*π)))
      (circleLogGammaKernel (fun _ : Fin (n+1) ↦ 0) (fun _ ↦ γ) r (1/2) 0 (1/4)) k = 0 := by
  let A := Fin (n+1) → ℝ
  let α₀ : A := fun _ ↦ 0
  let ν : A := fun _ ↦ γ
  let α (k : ℕ) (i : Fin (n+1)) : ℝ := (i.val:ℝ)/((16*((n:ℝ)+1))*((k:ℝ)+1))
  let S : Set A := Icc (fun _ ↦ 0) (fun _ ↦ 1/16)
  let b : ℝ := 1/2
  let R : ℝ := 1/4
  let K (a : A) := circleLogGammaKernel a ν r b 0 R
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2*π))
  have hden (k : ℕ) : 0 < (16*((n:ℝ)+1))*((k:ℝ)+1) := by positivity
  have hS (k : ℕ) : α k ∈ S := by
    constructor
    · intro i
      unfold α
      positivity
    · intro i
      change α k i ≤ 1/16
      unfold α
      apply (div_le_iff₀ (hden k)).mpr
      have hi : (i.val:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast i.isLt.le
      have hk : 1 ≤ (k:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith [mul_le_mul_of_nonneg_left hk (show 0 ≤ (n:ℝ)+1 by positivity)]
  have hS₀ : α₀ ∈ S := ⟨fun _ ↦ le_rfl,fun _ ↦ by norm_num [α₀]⟩
  have hinj (k : ℕ) : Function.Injective (α k) := by
    intro i j h
    apply Fin.ext
    exact_mod_cast (div_left_inj₀ (hden k).ne').mp h
  have hαj (j : Fin (n+1)) : Tendsto (fun k ↦ α k j) atTop (𝓝 0) := by
    have hK : Tendsto (fun k : ℕ ↦ (k:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have hI : Tendsto (fun k : ℕ ↦ ((j.val:ℝ)/(16*((n:ℝ)+1)))/((k:ℝ)+1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using
        (tendsto_inv_atTop_zero.comp hK).const_mul ((j.val:ℝ)/(16*((n:ℝ)+1)))
    simpa only [div_div,α] using hI
  have hα : Tendsto α atTop (𝓝 α₀) := tendsto_pi_nhds.mpr hαj
  have hleft (a : A) (ha : a ∈ S) (j : Fin (n+1)) : -(1/4:ℝ) < a j := by linarith [ha.1 j]
  have hright (a : A) (ha : a ∈ S) (j : Fin (n+1)) : a j < b := by
    have h := ha.2 j
    dsimp only at h
    unfold b
    linarith
  have hneg (a : A) (ha : a ∈ S) (j : Fin (n+1)) : a j-1 < -(1/4:ℝ) := by
    have h := ha.2 j
    dsimp only at h
    linarith
  have hν (j : Fin (n+1)) : 1/4 ≤ ν j-b ∧ ν j-(-(1/4)) ≤ γ+2 := by
    constructor <;> dsimp [ν,b] <;> linarith
  have hBox (a : A) (ha : a ∈ S) (j : Fin (n+1)) :
      1/4 ≤ 1+a j-b ∧ 1+a j-(-(1/4)) ≤ γ+2 := by
    have hlo := ha.1 j
    have hhi := ha.2 j
    dsimp only at hlo hhi
    exact ⟨by dsimp [b]; linarith,by linarith⟩
  have hNode (a : A) (ha : a ∈ S) (j : Fin (n+1)) : (a j:ℂ) ∈ ball 0 R := by
    rw [mem_ball,dist_zero_right,Complex.norm_of_nonneg (ha.1 j)]
    have h := ha.2 j
    dsimp only at h
    unfold R
    linarith
  have hR : 0 < R := by norm_num [R]
  have hc_lo : b-1 < (0:ℂ).re-R := by norm_num [b,R]
  have hc_hi : (0:ℂ).re+R < b := by norm_num [b,R]
  have hcα (a : A) (ha : a ∈ S) (j : Fin (n+1)) : a j-1 < (0:ℂ).re-R := by
    simpa only [Complex.zero_re,zero_sub,R] using hneg a ha j
  have hl : (0:ℝ) < 1/4 := by norm_num
  have hab : -(1/4:ℝ) ≤ b := by norm_num [b]
  obtain ⟨D,hD,hD₀,hA⟩ := exists_circleLogGammaFactorA_uniform_envelope n ν r hab hl hν
    hR hc_lo hc_hi (isCompact_Icc (α := A)) hNode hneg hBox hcα
  have mA (k : ℕ) := (circleLogGammaFactorA_measurable_and_envelope n (α k) ν r hab
    (hright _ (hS k)) hl (hneg _ (hS k)) hν (hBox _ (hS k)) hR (hNode _ (hS k))
    hc_lo hc_hi (hcα _ (hS k))).1
  let B := circleLogGammaFactorB b 0 R
  have mB : Measurable (Function.uncurry B) := by
    unfold B circleLogGammaFactorB Function.uncurry
    have hQ : Continuous (fun p : ℝ × ℝ ↦ circleMap (0:ℂ) R p.2) :=
      (continuous_circleMap 0 R).comp continuous_snd
    fun_prop
  have hRe (t : ℝ) : |(circleMap (0:ℂ) R t).re| ≤ R :=
    (Complex.abs_re_le_norm _).trans_eq (norm_circleMap_zero _ _ ▸ abs_of_pos hR)
  have hB (y t : ℝ) : ‖B y t‖ ≤ (b-R)⁻¹ := by
    unfold B circleLogGammaFactorB
    rw [norm_inv]
    apply inv_anti₀ (by norm_num [b,R])
    have h := Complex.abs_re_le_norm ((b:ℂ)+(y:ℂ)*Complex.I-circleMap 0 R t)
    rw [Complex.sub_re,Complex.add_re,Complex.mul_re] at h
    simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,mul_zero,zero_mul,sub_zero,add_zero] at h
    exact (sub_le_sub_left ((le_abs_self _).trans (hRe t)) _).trans ((le_abs_self _).trans h)
  have hF₀ (t : ℝ) : logGammaMellinFactor α₀ ν r (circleMap 0 R t) ≠ 0 := by
    have h := abs_le.mp (hRe t)
    refine logGammaMellinFactor_ne_zero_of_strip _ _ _ _ (fun _ ↦ ?_) (fun _ ↦ ?_) (fun j hj ↦ ?_)
    · dsimp only [ν,R] at h ⊢
      linarith [h.2]
    · dsimp only [α₀,R] at h ⊢
      linarith [h.1]
    · have hq := mem_sphere.mp (circleMap_mem_sphere (0:ℂ) hR.le t)
      rw [hj,show (α₀ j:ℂ) = 0 by simp [α₀],dist_self] at hq
      exact hR.ne hq
  have mK (k : ℕ) : Measurable (Function.uncurry (K (α k))) := by
    have hm : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
        circleLogGammaFactorA (α k) ν r b 0 R p.1.1 p.2 * B p.2 p.1.2) :=
      ((mA k).comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (mB.comp (measurable_snd.prodMk measurable_fst.snd))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hK (k : ℕ) (t t' : ℝ) : ‖K (α k) t t'‖ ≤ ∫ y, D y*(b-R)⁻¹ := by
    apply norm_integral_le_of_norm_le (hD.mul_const _)
    apply ae_of_all
    intro y
    rw [norm_mul]
    exact mul_le_mul (hA _ (hS k) t y) (hB y t') (norm_nonneg _) (hD₀ y)
  have hT (t t' : ℝ) : Tendsto (fun k ↦ K (α k) t t') atTop (𝓝 (K α₀ t t')) :=
    tendsto_circleLogGammaKernel_of_nodes hα hF₀ mA mB hD hD₀ (fun k ↦ hA _ (hS k)) hB t t'
  have hdet (k : ℕ) := circleLogGammaFredholm_eq_fixedNodeDet_and_truncates n (α k) ν r
    (hinj k) (hleft _ (hS k)) (hright _ (hS k)) hl (hneg _ (hS k)) hν (hBox _ (hS k))
    hR (hNode _ (hS k)) hc_lo hc_hi (hcα _ (hS k))
  have hFredholm := tendsto_fredholmPlusDet_of_bounded_kernels_of_finite_terms μ mK
    (Eventually.of_forall hK) hT (Eventually.of_forall fun k ↦ (hdet k).2)
  have hShape (a : A) (ha : a ∈ S) (i j : Fin (n+1)) : ν i-a j ∈ Icc (1/2) (γ+1) := by
    have hlo := ha.1 j
    have hhi := ha.2 j
    dsimp only at hlo hhi
    constructor <;> dsimp [ν] <;> linarith
  have hLaplace := tendsto_squareSpectralLogGammaLaplace hr.le (by norm_num : (0:ℝ) < 1/2)
    (by linarith : 1/2 ≤ γ+1) (hShape α₀ hS₀) hαj (Eventually.of_forall fun k ↦ hShape _ (hS k))
  have hIdent (k : ℕ) : (squareSpectralLogGammaLaplace n (α k) ν r:ℂ) = fredholmPlusDet μ (K (α k)) := by
    rw [(hdet k).1]
    have hShift : Function.Injective (fun i ↦ α k i-(-(1/4:ℝ))) := fun i j h ↦
      hinj k (sub_left_inj.mp h)
    have hWidth (i j : Fin (n+1)) : (α k i-(-(1/4:ℝ)))-(α k j-(-(1/4:ℝ))) < 1 := by
      have hi : α k i ≤ 1/16 := (hS k).2 i
      have hj : 0 ≤ α k j := (hS k).1 j
      linarith
    have hPair := grskWhittakerProfilePairing_distinct (fun i ↦ ν i-(-(1/4:ℝ)))
      (fun i ↦ α k i-(-(1/4:ℝ))) (fun i ↦ by dsimp [ν]; linarith)
      (fun i ↦ sub_pos.mpr (hleft _ (hS k) i)) hShift hWidth hr
    exact squareSpectralLogGammaLaplace_eq_fixedNodeDet_of_profilePairing n (α k) ν hr (hinj k)
      (hleft _ (hS k)) (hright _ (hS k)) hl (hneg _ (hS k)) hν (hBox _ (hS k)) hPair
  refine ⟨tendsto_nhds_unique (Complex.continuous_ofReal.continuousAt.tendsto.comp hLaplace)
    (hFredholm.congr' (Eventually.of_forall fun k ↦ (hIdent k).symm)),?_⟩
  intro k hk
  have hCoeff := tendsto_fredholmPlusTerm_of_bounded_kernels μ mK (Eventually.of_forall hK) hT k
  exact tendsto_nhds_unique hCoeff (tendsto_const_nhds.congr fun j ↦ ((hdet j).2 k hk).symm)

/-- The homogeneous square transform on the fixed initial contours. -/
theorem squareSpectralLogGammaLaplace_homogeneous_eq_circleFredholm (n : ℕ)
    {γ r : ℝ} (hγ : 1 ≤ γ) (hr : 0 < r) :
    (squareSpectralLogGammaLaplace n (fun _ ↦ 0) (fun _ ↦ γ) r : ℂ) =
      fredholmPlusDet (volume.restrict (Ioc 0 (2*π)))
        (circleLogGammaKernel (fun _ : Fin (n+1) ↦ 0) (fun _ ↦ γ) r (1/2) 0 (1/4)) :=
  (squareSpectralLogGammaLaplace_homogeneous_eq_circleFredholm_and_truncates n hγ hr).1

/-- The initial determinant represents the actual inclusive homogeneous
lattice square when the common inverse-gamma shape is at least one. -/
theorem squareLogGammaLaplace_eq_circleFredholm (n : ℕ)
    {θ r : ℝ} (hθ : 1 ≤ 2*θ) (hr : 0 < r) :
    Complex.ofReal (∫ ω, exp (-(r*partition (bulkWeight ω) (0,0) (n,n))) ∂environmentLaw θ) =
      fredholmPlusDet (volume.restrict (Ioc 0 (2*π)))
        (circleLogGammaKernel (fun _ : Fin (n+1) ↦ 0) (fun _ ↦ 2*θ) r (1/2) 0 (1/4)) := by
  have hθ₀ : 0 < θ := by linarith
  rw [← squareSpectralLogGammaLaplace_homogeneous_eq_circleFredholm n hθ hr]
  apply congrArg Complex.ofReal
  rw [squareLogGammaLaplace_eq_grsk_integral n hθ₀ r,squareSpectralLogGammaLaplace]
  simp only [sub_zero]
  have hmap := map_geometricRSK_full_logGamma_density (n := n) θ hθ₀
  simp only [one_mul] at hmap
  rw [hmap]

end HalfSpaceKPZ.Polymer
