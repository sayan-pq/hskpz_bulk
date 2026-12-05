module

public import HalfSpaceKPZ.Probability.ContinuousBarrierNoTangency
public import HalfSpaceKPZ.Probability.BrownianPinnedResidual
public import HalfSpaceKPZ.Probability.BrownianBridgeVariableSoftLaw
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # A pinned Brownian bridge cannot just touch a continuous barrier -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ProbabilityTheory

namespace HalfSpaceKPZ

/-- A pinned standard Brownian bridge with strictly separated endpoints
has equal strict and weak avoidance events, up to a null set, against
any deterministic continuous barrier. -/
theorem ae_brownianBridge_strictBarrier_iff_weak {T : ℝ≥0} (hT : 0 < T)
    {x y : ℝ} (b : C(ℝ≥0,ℝ)) (hx : b 0 < x) (hy : b T < y) :
    ∀ᵐ p ∂brownianPathLaw,
      (∀ t ≤ T, b t ≤ brownianBridgePath T x y p t) ↔
        ∀ t ≤ T, b t < brownianBridgePath T x y p t := by
  let m : ℝ≥0 := T/2
  have hm₀ : 0 < m := by unfold m; positivity
  have hmT : m < T := by unfold m; exact div_lt_self hT one_lt_two
  have hT₀ : 0 < (T:ℝ) := by exact_mod_cast hT
  let τ (i : Fin 3) : ℝ≥0 := T*i.val/2
  have hτ : StrictMono τ := by
    intro i j hij
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by exact_mod_cast hij) hT) (by norm_num)
  have hτ₀ : τ 0 = 0 := by simp [τ]
  have hτ₁ : τ 1 = m := by simp [τ,m]
  have hτ₂ : τ 2 = T := by simp [τ,div_eq_mul_inv]
  let c : C(ℝ≥0,ℝ≥0) := ⟨fun t ↦ min t T,continuous_id.min continuous_const⟩
  let j (t : ℝ≥0) : Fin 2 := if c t ≤ m then 0 else 1
  have hLo (t : ℝ≥0) : τ (j t).castSucc ≤ c t := by
    by_cases ht : c t ≤ m
    · simp [j,ht,hτ₀]
    · have h : (1:Fin 2).castSucc = (1:Fin 3) := by decide
      simpa only [j,ht,ite_false,h,hτ₁] using (le_of_not_ge ht)
  have hHi (t : ℝ≥0) : c t ≤ τ (j t).succ := by
    by_cases ht : c t ≤ m
    · have h : (0:Fin 2).succ = (1:Fin 3) := by decide
      simp only [j,ht,ite_true,h,hτ₁]
    · have h : (1:Fin 2).succ = (2:Fin 3) := by decide
      simp only [j,ht,ite_false,h,hτ₂]
      exact min_le_right t T
  let G (p : C(ℝ≥0,ℝ)) := centeredBridge T (fun t (p : C(ℝ≥0,ℝ)) ↦ p t) m p
  have mG : Measurable G := (ContinuousMap.measurable_eval m).sub
    ((ContinuousMap.measurable_eval T).const_mul _)
  let w : C(ℝ≥0,ℝ) := ⟨fun t ↦ 2*min ((c t:ℝ)/(T:ℝ)) (1-(c t:ℝ)/(T:ℝ)),by fun_prop⟩
  have hw (t : ℝ≥0) (ht₀ : 0 < t) (htT : t < T) : 0 < w t := by
    have ht₀' : 0 < (t:ℝ) := by exact_mod_cast ht₀
    have htT' : (t:ℝ) < T := by exact_mod_cast htT
    change 0 < 2*min ((c t:ℝ)/(T:ℝ)) (1-(c t:ℝ)/(T:ℝ))
    rw [show c t = t from min_eq_left htT.le]
    exact mul_pos two_pos (lt_min (div_pos ht₀' hT₀) (sub_pos.mpr ((div_lt_one hT₀).mpr htT')))
  let R (p : C(ℝ≥0,ℝ)) := (brownianBridgePath T x y p).comp c-G p • w
  have mR : Measurable R := by
    have hD : Continuous (fun p : C(ℝ≥0,ℝ) ↦ ((⟨T,hT⟩ : {t : ℝ≥0 // 0 < t}),x,y,p)) :=
      continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hBr : Continuous (brownianBridgePath T x y) := continuous_brownianBridgePath_positive.comp hD
    exact ((ContinuousMap.continuous_precomp c).measurable.comp hBr.measurable).sub (mG.smul_const _)
  let X (p : C(ℝ≥0,ℝ)) (t : ℝ≥0) := brownianAffineResidual (τ (j t).castSucc) (τ (j t).succ) (c t) p
  let V (p : C(ℝ≥0,ℝ)) (i : Fin 3) := p (τ i)
  let F (p : ℝ≥0 → ℝ) (t : ℝ≥0) := p t+(x+(c t:ℝ)/(T:ℝ)*(y-x))
  let H (p : Fin 3 → ℝ) := p 1-(m:ℝ)/(T:ℝ)*p 2
  have mF : Measurable F := Measurable.of_eval fun t ↦ (measurable_pi_apply t).add_const _
  have mH : Measurable H := (measurable_pi_apply 1).sub ((measurable_pi_apply 2).const_mul _)
  have hI := (indepFun_brownianAffineResidual_grid τ hτ c j hLo hHi).comp mF mH
  have hX : F ∘ X =ᵐ[brownianPathLaw] fun p ↦ (R p : ℝ≥0 → ℝ) := by
    filter_upwards [isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.eval_zero_ae_eq_zero] with p hp
    funext t
    have hMid : (m:ℝ) = (T:ℝ)/2 := by simp [m,NNReal.coe_div]
    have hC : (c t:ℝ) ≤ T := by exact_mod_cast (min_le_right t T)
    by_cases ht : c t ≤ m
    · have h₁ : (c t:ℝ) ≤ (T:ℝ)/2 := by rw [← hMid]; exact_mod_cast ht
      have hh : (c t:ℝ)/(T:ℝ) ≤ 1-(c t:ℝ)/(T:ℝ) := by
        have h := (div_le_iff₀ hT₀).mpr (show (c t:ℝ) ≤ 1/2*(T:ℝ) by linarith)
        linarith
      have hC₀ : (j t).castSucc = (0:Fin 3) := by simp [j,ht]
      have hC₁ : (j t).succ = (1:Fin 3) := by simp [j,ht]
      simp only [Function.comp_apply,F,X,hC₀,hC₁,hτ₀,hτ₁,brownianAffineResidual,R,
        sub_apply,ContinuousMap.comp_apply,smul_apply,smul_eq_mul,
        brownianBridgePath,ContinuousMap.coe_mk,bridge,G,centeredBridge,NNReal.coe_zero,sub_zero,hp,
        w,min_eq_left hh,hMid]
      field_simp
      ring
    · have h₁ : (T:ℝ)/2 ≤ (c t:ℝ) := by rw [← hMid]; exact_mod_cast (le_of_not_ge ht)
      have hh : 1-(c t:ℝ)/(T:ℝ) ≤ (c t:ℝ)/(T:ℝ) := by
        have h := (le_div_iff₀ hT₀).mpr (show 1/2*(T:ℝ) ≤ (c t:ℝ) by linarith)
        linarith
      have hC₀ : (j t).castSucc = (1:Fin 3) := by simp [j,ht]
      have hC₁ : (j t).succ = (2:Fin 3) := by simp [j,ht]
      simp only [Function.comp_apply,F,X,hC₀,hC₁,hτ₁,hτ₂,brownianAffineResidual,R,
        sub_apply,ContinuousMap.comp_apply,smul_apply,smul_eq_mul,
        brownianBridgePath,ContinuousMap.coe_mk,bridge,G,centeredBridge,w,min_eq_right hh,hMid]
      field_simp
      ring
  have hG : H ∘ V = G := by
    funext p
    simp [H,V,G,centeredBridge,hτ₁,hτ₂]
  have hI' : IndepFun (fun p ↦ (R p : ℝ≥0 → ℝ)) G brownianPathLaw :=
    hI.congr hX (EventuallyEq.of_eq hG)
  let e : C(ℝ≥0,ℝ) → ℝ≥0 → ℝ := fun f ↦ f
  have hComap : MeasurableSpace.comap e (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)) =
      (inferInstance : MeasurableSpace C(ℝ≥0,ℝ)) := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    change MeasurableSpace.comap e (⨆ t : ℝ≥0, MeasurableSpace.comap (fun f : ℝ≥0 → ℝ ↦ f t) inferInstance) = _
    simp only [MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp]
    rfl
  have hInd : IndepFun R G brownianPathLaw := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul] at hI' ⊢
    intro A B mA mB
    have mA' : MeasurableSet[MeasurableSpace.comap e (inferInstance : MeasurableSpace (ℝ≥0 → ℝ))] A :=
      hComap ▸ mA
    obtain ⟨U,mU,rfl⟩ := (MeasurableSpace.measurableSet_comap (f := e)).mp mA'
    exact hI' U B mU mB
  let P := brownianPathLaw
  let P₁ := P.map R
  let P₂ := P.map G
  have hP : P.map (fun p ↦ (R p,G p)) = P₁.prod P₂ := hInd.map_prod_eq_prod_map_map mR.aemeasurable mG.aemeasurable
  have : NullSingletonClass P₂ := by
    have hB := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal
    have hGaussian : HasGaussianLaw G P := by
      have hG₀ : IsGaussianProcess (fun _ : Unit ↦ G) P := by
        apply hB.isGaussianProcess.of_isGaussianProcess
        intro _
        refine ⟨{m,T},
          { toFun := fun f ↦ f ⟨m,by simp⟩-(m:ℝ)/(T:ℝ)*f ⟨T,by simp⟩
            map_add' := by intro u v; simp; ring
            map_smul' := by intro a v; simp; ring }, fun _ ↦ rfl⟩
      exact hG₀.hasGaussianLaw_eval ()
    have hVar : Var[G;P] = (T:ℝ)/4 := by
      rw [← covariance_self mG.aemeasurable,covariance_centeredBridge hB hT.ne' hmT.le hmT.le,min_self]
      have hMid : (m:ℝ) = (T:ℝ)/2 := by simp [m,NNReal.coe_div]
      rw [hMid]
      field_simp
      ring
    change NullSingletonClass (P.map G)
    rw [hGaussian.map_eq_gaussianReal,hVar]
    exact nullSingletonClass_gaussianReal (by positivity)
  have hNo := ae_prod_strictBarrier_iff_weak b w hw P₁ P₂
  rw [← hP] at hNo
  have hNo' : ∀ᵐ p ∂P, b 0 < R p 0+G p*w 0 → b T < R p T+G p*w T →
      ((∀ t ≤ T, b t ≤ R p t+G p*w t) ↔ ∀ t ≤ T, b t < R p t+G p*w t) := by
    exact ae_of_ae_map ((mR.prodMk mG).aemeasurable) hNo
  filter_upwards [hNo',bridge_zero_ae_eq isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal T x y] with p hp h₀
  have hEq (t : ℝ≥0) (ht : t ≤ T) : R p t+G p*w t = brownianBridgePath T x y p t := by
    simp only [R,sub_apply,ContinuousMap.comp_apply,smul_apply,smul_eq_mul,
      sub_add_cancel]
    change brownianBridgePath T x y p (min t T) = _
    rw [min_eq_left ht]
  have h₁ : b 0 < R p 0+G p*w 0 := by rwa [hEq 0 bot_le,show brownianBridgePath T x y p 0 = x from h₀]
  have h₂ : b T < R p T+G p*w T := by
    rw [hEq T le_rfl,show brownianBridgePath T x y p T = y from bridge_at_duration hT.ne' x y p]
    exact hy
  constructor
  · intro h t ht
    rw [← hEq t ht]
    exact (hp h₁ h₂).mp (fun s hs ↦ by rw [hEq s hs]; exact h s hs) t ht
  · exact fun h t ht ↦ (h t ht).le

end HalfSpaceKPZ
