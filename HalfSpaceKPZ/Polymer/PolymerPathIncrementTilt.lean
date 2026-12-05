module

public import HalfSpaceKPZ.Polymer.PolymerPathIncrementShear
public import HalfSpaceKPZ.Polymer.PolymerBridgeComparison

/-! # Exponential increments from a piecewise affine change of noise -/

noncomputable section

public section

open MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- A shear whose slope decreases by the tilt parameter on the measured
interval and whose two endpoint displacements vanish. -/
@[expose] def bridgeIncrementShear (s u v t γ w : ℝ) : ℝ :=
  (γ*(v-u)/(t-s))*(w-s)-γ*(max (w-u) 0-max (w-v) 0)

theorem continuous_bridgeIncrementShear (s u v t γ : ℝ) :
    Continuous (bridgeIncrementShear s u v t γ) := by
  unfold bridgeIncrementShear
  fun_prop

private theorem bridgeIncrementShear_start {s u v t : ℝ} (hsu : s ≤ u) (huv : u ≤ v)
    (γ : ℝ) : bridgeIncrementShear s u v t γ s = 0 := by
  unfold bridgeIncrementShear
  rw [max_eq_right (sub_nonpos.mpr hsu),max_eq_right (sub_nonpos.mpr (hsu.trans huv))]
  ring

private theorem bridgeIncrementShear_end {s u v t : ℝ} (hst : s < t)
    (huv : u ≤ v) (hvt : v ≤ t) (γ : ℝ) : bridgeIncrementShear s u v t γ t = 0 := by
  unfold bridgeIncrementShear
  rw [max_eq_left (sub_nonneg.mpr (huv.trans hvt)),max_eq_left (sub_nonneg.mpr hvt),
    div_mul_cancel₀ _ (sub_pos.mpr hst).ne']
  ring

private theorem bridgeIncrementShear_left {s u v t : ℝ} (huv : u ≤ v) (γ : ℝ)
    (w : ℝ) (hw : w ∈ Icc s u) :
    bridgeIncrementShear s u v t γ w =
      (γ*(v-u)/(t-s))*w - (γ*(v-u)/(t-s))*s := by
  unfold bridgeIncrementShear
  rw [max_eq_right (sub_nonpos.mpr hw.2),max_eq_right (sub_nonpos.mpr (hw.2.trans huv))]
  ring

private theorem bridgeIncrementShear_middle (s u v t γ w : ℝ) (hw : w ∈ Icc u v) :
    bridgeIncrementShear s u v t γ w =
      (γ*(v-u)/(t-s)-γ)*w + (-(γ*(v-u)/(t-s))*s+γ*u) := by
  unfold bridgeIncrementShear
  rw [max_eq_left (sub_nonneg.mpr hw.1),max_eq_right (sub_nonpos.mpr hw.2)]
  ring

private theorem bridgeIncrementShear_right {s u v t : ℝ} (huv : u ≤ v) (γ : ℝ)
    (w : ℝ) (hw : w ∈ Icc v t) :
    bridgeIncrementShear s u v t γ w =
      (γ*(v-u)/(t-s))*w + (-(γ*(v-u)/(t-s))*s-γ*(v-u)) := by
  unfold bridgeIncrementShear
  rw [max_eq_left (sub_nonneg.mpr (huv.trans hw.1)),max_eq_left (sub_nonneg.mpr hw.1)]
  ring

/-- The deterministic quadratic cost of the increment tilt. -/
@[expose] def bridgeIncrementTiltEnergy (s u v t γ : ℝ) : ℝ :=
  γ^2*(v-u)*(1-(v-u)/(t-s))/2

private theorem bridgeIncrementTiltEnergy_eq_sum {s u v t : ℝ} (hst : s < t) (γ : ℝ) :
    let a := γ*(v-u)/(t-s)
    a^2*(u-s)/2+(a-γ)^2*(v-u)/2+a^2*(t-v)/2 = bridgeIncrementTiltEnergy s u v t γ := by
  dsimp [bridgeIncrementTiltEnergy]
  field_simp [(sub_pos.mpr hst).ne']
  ring

theorem bridgeIncrementTiltEnergy_le {s u v t : ℝ} (hst : s < t) (huv : u ≤ v) (γ : ℝ) :
    bridgeIncrementTiltEnergy s u v t γ ≤ γ^2*(v-u)/2 := by
  unfold bridgeIncrementTiltEnergy
  have h : 0 ≤ (v-u)/(t-s) := div_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hst.le)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr huv)) (by linarith)

private theorem measurable_quenchedChain_at
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) {n : ℕ}
    (a b : SpaceTime) (τ : Fin n → ℝ) :
    Measurable (fun q : (NoiseTests → ℝ) × (Fin n → ℝ) ↦
      bridgeChain (quenchedSpaceTimeKernel F q.1) n a b (fun i ↦ (q.2 i,τ i))) :=
  (measurable_bridgeChain (measurable_quenchedSpaceTimeKernel F mF) n).comp
    (measurable_fst.prodMk (measurable_const.prodMk (measurable_const.prodMk
      (Measurable.of_eval fun i ↦ ((measurable_pi_apply i).comp measurable_snd).prodMk measurable_const))))

private theorem lintegral_quenchedChain_translate
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (ω : NoiseTests → ℝ)
    {n : ℕ} (a b : SpaceTime) (τ c : Fin n → ℝ) :
    (∫⁻ z : Fin n → ℝ, bridgeChain (quenchedSpaceTimeKernel F ω) n a b
        (fun i ↦ (z i+c i,τ i))) =
      ∫⁻ z : Fin n → ℝ, bridgeChain (quenchedSpaceTimeKernel F ω) n a b
        (fun i ↦ (z i,τ i)) := by
  have ht : MeasurePreserving (fun (z : Fin n → ℝ) i ↦ z i+c i) volume volume :=
    volume_preserving_pi fun i ↦ measurePreserving_add_right volume (c i)
  exact ht.lintegral_comp ((measurable_quenchedChain_at F mF a b τ).comp
    (measurable_const.prodMk measurable_id))

/-- The unnormalized two-cut bridge mass after weighting its increment by
an exponential, coupled to the unweighted mass on reindexed noise. -/
theorem ae_bridgeTwoCut_exponential_mass
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (x : ℝ) {s u v t : ℝ}
    (hsu : s < u) (huv : u < v) (hvt : v < t) (γ : ℝ) :
    let _h := bridgeIncrementShear s u v t γ
    let η := reindexWhiteNoise (measurePreserving_spaceShear
      (continuous_bridgeIncrementShear s u v t γ).measurable)
    ∀ᵐ ω ∂whiteNoiseLaw,
      (∫⁻ z : Fin 2 → ℝ, ENNReal.ofReal (Real.exp (γ*(z 1-z 0))) *
          bridgeChain (quenchedSpaceTimeKernel F ω) 2 (x,s) (x,t)
            (fun i ↦ (z i,(![u,v] : Fin 2 → ℝ) i))) =
        ENNReal.ofReal (Real.exp (bridgeIncrementTiltEnergy s u v t γ)) *
          quenchedSpaceTimeKernel F (η ω) (x,s) (x,t) := by
  intro h η
  let a := γ*(v-u)/(t-s)
  let E := bridgeIncrementTiltEnergy s u v t γ
  let τ : Fin 2 → ℝ := ![u,v]
  let hm : Measurable h := (continuous_bridgeIncrementShear s u v t γ).measurable
  have hη : MeasurePreserving η whiteNoiseLaw whiteNoiseLaw :=
    measurePreserving_reindexWhiteNoise (measurePreserving_spaceShear hm)
  have hst := hsu.trans (huv.trans hvt)
  have hA := ae_quenchedSpaceTimeKernel_spaceShear_of_affine F hm a (-a*s) s u hsu
    (fun w hw ↦ by
      change bridgeIncrementShear s u v t γ w = a*w + -a*s
      rw [bridgeIncrementShear_left huv.le γ w hw]
      unfold a
      ring)
  have hB := ae_quenchedSpaceTimeKernel_spaceShear_of_affine F hm (a-γ) (-a*s+γ*u) u v huv
    (bridgeIncrementShear_middle s u v t γ)
  have hC := ae_quenchedSpaceTimeKernel_spaceShear_of_affine F hm a (-a*s-γ*(v-u)) v t hvt
    (bridgeIncrementShear_right huv.le γ)
  have h₀ : h s = 0 := bridgeIncrementShear_start hsu.le huv.le γ
  have h₁ : h t = 0 := bridgeIncrementShear_end hst huv.le hvt.le γ
  have hτ : StrictMono τ := Fin.strictMono_iff_lt_succ.mpr (fun i ↦ by
    fin_cases i
    exact huv)
  have hmid : ∀ i, τ i ∈ Ioo s t := Fin.forall_fin_two.mpr
    ⟨⟨hsu,huv.trans hvt⟩,⟨hsu.trans huv,hvt⟩⟩
  filter_upwards [hA,hB,hC,hη.quasiMeasurePreserving.ae (ae_quenchedSpaceTimeKernel_composes F)]
    with ω hA hB hC hComp
  let K := quenchedSpaceTimeKernel F ω
  let K' := quenchedSpaceTimeKernel F (η ω)
  let W (z : Fin 2 → ℝ) := ENNReal.ofReal (Real.exp (γ*(z 1-z 0))) *
    bridgeChain K 2 (x,s) (x,t) (fun i ↦ (z i,τ i))
  have mW : Measurable W := by
    have ml : Measurable (fun z : Fin 2 → ℝ ↦ γ*(z 1-z 0)) := by fun_prop
    exact ml.exp.ennreal_ofReal.mul ((measurable_quenchedChain_at F mF (x,s) (x,t) τ).comp
      (measurable_const.prodMk measurable_id))
  have hfac (z : Fin 2 → ℝ) :
      bridgeChain K' 2 (x,s) (x,t) (fun i ↦ (z i+h (τ i),τ i)) =
        ENNReal.ofReal (Real.exp (-E)) * W z := by
    have hAl := hA x (z 0)
    have hBl := hB (z 0) (z 1)
    have hCl := hC (z 1) x
    rw [h₀,add_zero] at hAl
    rw [h₁,add_zero] at hCl
    change K' (x,s) (z 0+h u,u) = _ at hAl
    change K' (z 0+h u,u) (z 1+h v,v) = _ at hBl
    change K' (z 1+h v,v) (x,t) = _ at hCl
    change K' (x,s) (z 0+h u,u) * (K' (z 0+h u,u) (z 1+h v,v) * K' (z 1+h v,v) (x,t)) = _
    unfold W
    change _ = ENNReal.ofReal (Real.exp (-E)) * (ENNReal.ofReal (Real.exp (γ*(z 1-z 0))) *
      (K (x,s) (z 0,u) * (K (z 0,u) (z 1,v) * K (z 1,v) (x,t))))
    rw [hAl,hBl,hCl]
    have hsum :
        (-a*(z 0-x)-a^2*(u-s)/2)+ (-(a-γ)*(z 1-z 0)-(a-γ)^2*(v-u)/2)+
          (-a*(x-z 1)-a^2*(t-v)/2) = -E+γ*(z 1-z 0) := by
      have he := bridgeIncrementTiltEnergy_eq_sum (u := u) (v := v) hst γ
      change a^2*(u-s)/2+(a-γ)^2*(v-u)/2+a^2*(t-v)/2 = E at he
      rw [← he]
      ring
    have hMul (p q : ℝ) :
        ENNReal.ofReal (Real.exp p) * ENNReal.ofReal (Real.exp q) =
          ENNReal.ofReal (Real.exp (p+q)) := by
      rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
    conv_rhs => rw [← mul_assoc,hMul,← hsum,← hMul,← hMul]
    ac_rfl
  have hEndpoint :
      (∫⁻ z : Fin 2 → ℝ, bridgeChain K' 2 (x,s) (x,t) (fun i ↦ (z i,τ i))) = K' (x,s) (x,t) := by
    have mK' : Measurable (Function.uncurry K') :=
      (measurable_quenchedSpaceTimeKernel F mF).comp (measurable_const.prodMk measurable_id)
    exact lintegral_bridgeChain_eq_endpoint hComp.1 mK' _ _ τ hτ hmid
      (hComp.2 _ _ hst) (quenchedSpaceTimeKernel_ne_top _ _ _ _)
  have haux := lintegral_quenchedChain_translate F mF (η ω) (x,s) (x,t) τ (h ∘ τ)
  change (∫⁻ z : Fin 2 → ℝ, bridgeChain K' 2 (x,s) (x,t)
      (fun i ↦ (z i+h (τ i),τ i))) = _ at haux
  simp_rw [hfac] at haux
  rw [lintegral_const_mul _ mW,hEndpoint] at haux
  change (∫⁻ z, W z) = ENNReal.ofReal (Real.exp E) * K' (x,s) (x,t)
  rw [← haux,← mul_assoc,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,add_neg_cancel,
    Real.exp_zero,ENNReal.ofReal_one,one_mul]

end HalfSpaceKPZ.Polymer
