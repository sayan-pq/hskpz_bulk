import AggarwalHuang.DysonRadialMorseArmTransfer
import AggarwalHuang.DysonSingleCutMixedMorseIntegral

/-! # The actual native single-cut pole bound on each radial arm -/
namespace AggarwalHuang
open Set Complex MeasureTheory
noncomputable section
set_option maxHeartbeats 1400000

theorem dyson_single_cut_native_morse_arm_integrable_integral_norm_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P ρ A κ α : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (k₂ : ℕ)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (G : VerticalGraph)
    (hG : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (S₁ S₂ : ℝ → ℂ) (hS₂ : Continuous S₂)
    (hUpper : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₂ : G₂.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ)
    (hκ : 0 < κ) (hDirection : dysonSaddleHessian x u₂ v₂*e^2=(κ:ℂ))
    (hBudget : (P^2)⁻¹ ≤ κ*ρ^2/2) (hα : α=1 ∨ α= -1)
    (hA : 0 ≤ A) {T : Set (ℝ × ℝ)} (hT : MeasurableSet T)
    (hOwnBox : ∀ p ∈ T,|p.1| ≤ ρ)
    (hSign : ∀ p ∈ T,0 < α*p.2)
    (hCore : ∀ p ∈ T,‖dysonSaddleHessian x u₁ v₁‖*p.1^2/2 ≤ (P^2)⁻¹)
    (hCore₂ : ∀ p ∈ T,‖dysonSaddleHessian x u₂ v₂‖*p.2^2/2 ≤ (P^2)⁻¹)
    (hJump : ∀ p ∈ T, ((G.path (S₁ p.1).im).re < (S₁ p.1).re) ≠
      ((G.path (S₂ p.2).im).re < (S₂ p.2).re))
    {F : ℝ × ℝ → ℂ}
    (hM : Measurable F)
    (hDom : ∀ p ∈ T,‖F p‖ ≤ A/‖S₁ p.1-S₂ p.2‖) :
    IntegrableOn F T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤ 2500*A*ρ := by
  have hP0 : 0 < P := by linarith only [hP]
  have hQ : 0 < (P^2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hP0)
  have hBand₂' : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| < 1/2 := by linarith only [hBand₂]
  obtain ⟨ε,hε,hArm⟩ := exists_dyson_band_radial_arm_morse_coordinate x ht hv₂ hMass₂ k₂ hBand₂'
    hG₂ hSrc₂ hTarget₂ hκ hDirection he hρ.le hρ₂ hQ hBudget hα S₂ hS₂ hUpper₂ hPhase₂
  have hNorm : ‖dysonSaddleHessian x u₂ v₂‖*‖e‖^2=κ :=
    dysonHessian_norm_mul_direction_norm_sq hκ.le hDirection
  have heNe : e ≠ 0 := by intro h; rw [h,norm_zero] at hNorm; nlinarith only [hNorm,hκ]
  have heNormNe : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr heNe
  have hH : 0 < ‖dysonSaddleHessian x u₂ v₂‖ :=
    (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  have hαSq : α^2=1 := by rcases hα with h|h <;> rw [h] <;> norm_num
  have hSignValue : ε*α=1 ∨ ε*α= -1 := by
    rcases hε with hε|hε <;> rcases hα with hα|hα <;> rw [hε,hα] <;> norm_num
  have hSignNe : ε*α ≠ 0 := by rcases hSignValue with h|h <;> rw [h] <;> norm_num
  have hεNe : ε ≠ 0 := by intro h; apply hSignNe; rw [h,zero_mul]
  have hαNe : α ≠ 0 := by intro h; apply hSignNe; rw [h,mul_zero]
  let Q : ℝ × ℝ → ℝ × ℝ := fun p => (p.1,(ε*α)*p.2/‖e‖)
  let J : ℝ × ℝ → ℝ × ℝ := fun p => (p.1,(‖e‖/(ε*α))*p.2)
  have hJQ (p : ℝ × ℝ) : J (Q p)=p := by
    apply Prod.ext
    · rfl
    · dsimp only [J,Q]; field_simp [hεNe,hαNe,heNormNe]
  have hQJ (p : ℝ × ℝ) : Q (J p)=p := by
    apply Prod.ext
    · rfl
    · dsimp only [J,Q]; field_simp [hεNe,hαNe,heNormNe]
  have hJMeas : Measurable J := by dsimp only [J]; fun_prop
  let U := Q '' T
  have hUeq : U=J ⁻¹' T := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩; change J (Q q) ∈ T; rw [hJQ]; exact hq
    · intro hp; exact ⟨J p,hp,hQJ p⟩
  have hU : MeasurableSet U := by rw [hUeq]; exact hT.preimage hJMeas
  let Fphys : ℝ × ℝ → ℂ := fun p => F (J p)
  have hPhysical (p : ℝ × ℝ) (hp : p ∈ T) :
      S₂ p.2=dysonMorseRay G₂ e (Q p).2 ∧ |(Q p).2| ≤ ρ := by
    have hSmall : ‖dysonSaddleHessian x u₂ v₂‖*(α*p.2)^2/2 ≤ (P^2)⁻¹ := by
      simpa only [mul_pow,hαSq,one_mul] using hCore₂ p hp
    have hBind := hArm (α*p.2) (hSign p hp) hSmall
    have hαCancel : α*(α*p.2)=p.2 := by rw [←mul_assoc,←pow_two,hαSq,one_mul]
    rw [hαCancel] at hBind
    have hArg : ε*(α*p.2)/‖e‖=(Q p).2 := by dsimp only [Q];ring
    rw [hArg] at hBind
    refine ⟨hBind,?_⟩
    exact abs_le.mpr (radial_morse_scaled_parameter_mem_Icc hH hκ hNorm hρ.le
      ((hCore₂ p hp).trans hBudget) hSignValue)
  have hSub : U ⊆ Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ := by
    rintro p ⟨q,hq,rfl⟩
    exact ⟨abs_le.mp (hOwnBox q hq),abs_le.mp (hPhysical q hq).2⟩
  have hCoreU : ∀ p ∈ U,‖dysonSaddleHessian x u₁ v₁‖*p.1^2/2 ≤ (P^2)⁻¹ := by
    rintro p ⟨q,hq,rfl⟩; exact hCore q hq
  have hJumpU : ∀ p ∈ U, ((G.path (S₁ p.1).im).re < (S₁ p.1).re) ≠
      ((G.path (dysonMorseRay G₂ e p.2).im).re < (dysonMorseRay G₂ e p.2).re) := by
    rintro p ⟨q,hq,rfl⟩
    change ((G.path (S₁ q.1).im).re < (S₁ q.1).re) ≠ _
    rw [←(hPhysical q hq).1]
    exact hJump q hq
  have hDomU : ∀ p ∈ U,‖Fphys p‖ ≤ A/‖S₁ p.1-dysonMorseRay G₂ e p.2‖ := by
    rintro p ⟨q,hq,rfl⟩
    change ‖F (J (Q q))‖ ≤ A/‖S₁ q.1-dysonMorseRay G₂ e (Q q).2‖
    rw [hJQ,←(hPhysical q hq).1]
    exact hDom q hq
  obtain ⟨hI,hBound⟩ := dyson_single_cut_mixed_morse_integrable_integral_norm_le x ht hv₁ hv₂
    hMass₁ hMass₂ k hBand hP G hG S₁ hUpper hPhase G₂ hG₂ hSrc₂ hTarget₂ hd hNear he
    hρ hρ₁ hρ₂ hCenters hA hU hSub hCoreU hJumpU
    ((hM.comp hJMeas).aestronglyMeasurable) hDomU
  have hMap : MapsTo Q T U := fun p hp => ⟨p,hp,rfl⟩
  obtain ⟨hNative,hNativeB⟩ := morse_second_coordinate_pullback_integrable_norm_le_two
    hSignValue heNe (he.trans (by norm_num)) hT Fphys hI hBound hMap
  have hPull (p : ℝ × ℝ) : Fphys (Q p)=F p := by dsimp only [Fphys]; rw [hJQ]
  have hFun : (fun p : ℝ × ℝ => Fphys (p.1,(ε*α)*p.2/‖e‖))=F := by
    funext p; exact hPull p
  rw [hFun] at hNative
  change (∫ p in T,‖Fphys (Q p)‖ ∂((volume : Measure ℝ).prod volume)) ≤ _ at hNativeB
  simp_rw [hPull] at hNativeB
  exact ⟨hNative,hNativeB.trans_eq (by ring)⟩

theorem integrableOn_second_coordinate_split_norm_le {T : Set (ℝ × ℝ)}
    (hT : MeasurableSet T) (F : ℝ × ℝ → ℂ) {BPlus BMinus : ℝ}
    (hIPlus : IntegrableOn F (T ∩ {p | 0 < p.2}) ((volume : Measure ℝ).prod volume))
    (hIMinus : IntegrableOn F (T ∩ {p | p.2 < 0}) ((volume : Measure ℝ).prod volume))
    (hBPlus : (∫ p in T ∩ {p | 0 < p.2},‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤ BPlus)
    (hBMinus : (∫ p in T ∩ {p | p.2 < 0},‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤ BMinus) :
    IntegrableOn F T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤ BPlus+BMinus := by
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  let TPlus := T ∩ {p : ℝ × ℝ | 0 < p.2}
  let TMinus := T ∩ {p : ℝ × ℝ | p.2 < 0}
  have hTMinus : MeasurableSet TMinus := hT.inter (measurableSet_lt measurable_snd measurable_const)
  have hNe₀ : ∀ᵐ q : ℝ ∂volume,q ≠ 0 := by
    simpa only [Set.mem_singleton_iff] using (Set.countable_singleton (0:ℝ)).ae_notMem (volume : Measure ℝ)
  have hNe : ∀ᵐ p : ℝ × ℝ ∂μ,p.2 ≠ 0 := Measure.quasiMeasurePreserving_snd.ae hNe₀
  have hAE : T=ᵐ[μ] (show Set (ℝ × ℝ) from TPlus ∪ TMinus) := by
    filter_upwards [hNe] with p hp
    change p ∈ T ↔ (p ∈ T ∧ 0 < p.2) ∨ (p ∈ T ∧ p.2 < 0)
    constructor
    · intro h
      rcases lt_or_gt_of_ne hp with hm|hm
      · exact Or.inr ⟨h,hm⟩
      · exact Or.inl ⟨h,hm⟩
    · rintro (h|h) <;> exact h.1
  have hDisj : Disjoint TPlus TMinus := disjoint_left.mpr (by
    intro p hp hm
    have hp2 : 0 < p.2 := hp.2
    have hm2 : p.2 < 0 := hm.2
    exact (lt_trans hp2 hm2).false)
  have hIUnion : IntegrableOn F (TPlus ∪ TMinus) μ := hIPlus.union hIMinus
  have hIT : IntegrableOn F T μ := by
    change Integrable F (μ.restrict T)
    rw [Measure.restrict_congr_set hAE]
    exact hIUnion
  refine ⟨hIT,?_⟩
  change (∫ p,‖F p‖ ∂μ.restrict T) ≤ _
  rw [Measure.restrict_congr_set hAE]
  change (∫ p in TPlus ∪ TMinus,‖F p‖ ∂μ) ≤ _
  rw [setIntegral_union hDisj hTMinus hIPlus.norm hIMinus.norm]
  exact add_le_add hBPlus hBMinus

theorem dyson_single_cut_native_morse_integrable_integral_norm_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P ρ A κ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (k₂ : ℕ)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (G : VerticalGraph)
    (hG : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re)
    (S₁ S₂ : ℝ → ℂ) (hS₂ : Continuous S₂)
    (hUpper : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₂ : G₂.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ)
    (hκ : 0 < κ) (hDirection : dysonSaddleHessian x u₂ v₂*e^2=(κ:ℂ))
    (hBudget : (P^2)⁻¹ ≤ κ*ρ^2/2)
    (hA : 0 ≤ A) {T : Set (ℝ × ℝ)} (hT : MeasurableSet T)
    (hOwnBox : ∀ p ∈ T,|p.1| ≤ ρ)
    (hCore : ∀ p ∈ T,‖dysonSaddleHessian x u₁ v₁‖*p.1^2/2 ≤ (P^2)⁻¹)
    (hCore₂ : ∀ p ∈ T,‖dysonSaddleHessian x u₂ v₂‖*p.2^2/2 ≤ (P^2)⁻¹)
    (hJump : ∀ p ∈ T, ((G.path (S₁ p.1).im).re < (S₁ p.1).re) ≠
      ((G.path (S₂ p.2).im).re < (S₂ p.2).re))
    {F : ℝ × ℝ → ℂ}
    (hM : Measurable F)
    (hDom : ∀ p ∈ T,‖F p‖ ≤ A/‖S₁ p.1-S₂ p.2‖) :
    IntegrableOn F T ((volume : Measure ℝ).prod volume) ∧
      (∫ p in T,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤ 5000*A*ρ := by
  have hTPlus : MeasurableSet (T ∩ {p : ℝ × ℝ | 0 < p.2}) :=
    hT.inter (measurableSet_lt measurable_const measurable_snd)
  have hTMinus : MeasurableSet (T ∩ {p : ℝ × ℝ | p.2 < 0}) :=
    hT.inter (measurableSet_lt measurable_snd measurable_const)
  obtain ⟨hIPlus,hBPlus⟩ := dyson_single_cut_native_morse_arm_integrable_integral_norm_le
    (α:=1) x ht hv₁ hv₂ hMass₁ hMass₂ k hBand hP k₂ hBand₂ G hG S₁ S₂ hS₂
    hUpper hUpper₂ hPhase hPhase₂ G₂ hG₂ hSrc₂ hTarget₂ hd hNear he hρ hρ₁ hρ₂ hCenters
    hκ hDirection hBudget (Or.inl rfl) hA hTPlus
    (fun p hp => hOwnBox p hp.1) (fun p hp => by rw [one_mul]; exact (show 0 < p.2 from hp.2))
    (fun p hp => hCore p hp.1) (fun p hp => hCore₂ p hp.1)
    (fun p hp => hJump p hp.1) hM (fun p hp => hDom p hp.1)
  obtain ⟨hIMinus,hBMinus⟩ := dyson_single_cut_native_morse_arm_integrable_integral_norm_le
    (α:= -1) x ht hv₁ hv₂ hMass₁ hMass₂ k hBand hP k₂ hBand₂ G hG S₁ S₂ hS₂
    hUpper hUpper₂ hPhase hPhase₂ G₂ hG₂ hSrc₂ hTarget₂ hd hNear he hρ hρ₁ hρ₂ hCenters
    hκ hDirection hBudget (Or.inr rfl) hA hTMinus
    (fun p hp => hOwnBox p hp.1) (fun p hp => by rw [neg_one_mul]; exact neg_pos.mpr (show p.2 < 0 from hp.2))
    (fun p hp => hCore p hp.1) (fun p hp => hCore₂ p hp.1)
    (fun p hp => hJump p hp.1) hM (fun p hp => hDom p hp.1)
  obtain ⟨hI,hB⟩ := integrableOn_second_coordinate_split_norm_le hT F hIPlus hIMinus hBPlus hBMinus
  exact ⟨hI,hB.trans_eq (by ring)⟩

end
end AggarwalHuang
