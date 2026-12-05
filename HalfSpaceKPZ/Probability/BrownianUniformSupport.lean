module

public import HalfSpaceKPZ.Probability.BrownianPinnedResidual
public import HalfSpaceKPZ.Probability.BrownianBridgeDensity
import HalfSpaceKPZ.Probability.BrownianBridgeGrid
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Full support of Brownian motion and Brownian bridges on compact intervals -/

noncomputable section
public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ

private theorem brownianPathLaw_knots_tube_pos {m : ℕ} (τ : Fin (m+1) → ℝ≥0)
    (hτ : StrictMono τ) (h₀ : τ 0 = 0) (g : C(ℝ≥0,ℝ)) (hg : g 0 = 0) {r : ℝ} (hr : 0 < r) :
    0 < brownianPathLaw {p | ∀ j, |p (τ j)-g (τ j)| < r} := by
  let F (p : C(ℝ≥0,ℝ)) (i : Fin m) := p (τ i.succ)
  let V : Set (Fin m → ℝ) := Set.univ.pi (fun i ↦ Ioo (g (τ i.succ)-r) (g (τ i.succ)+r))
  have mV : MeasurableSet V := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have mF : Measurable F := Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _
  have hV : 0 < (volume : Measure (Fin m → ℝ)) V := by
    unfold V
    rw [volume_pi_pi]
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  let Δ (i : Fin m) := τ i.succ-τ i.castSucc
  let d (z : Fin m → ℝ) := ENNReal.ofReal (∏ i, heatKernel (Δ i) ((firstDifferenceMatrix m).mulVec z i))
  have md : Measurable d := by unfold d heatKernel; fun_prop
  have hd (z : Fin m → ℝ) : d z ≠ 0 := by
    apply (ENNReal.ofReal_pos.mpr ?_).ne'
    exact Finset.prod_pos fun i _ ↦ heatKernel_pos (tsub_pos_of_lt (hτ Fin.castSucc_lt_succ)).ne' _
  have habs : (volume : Measure (Fin m → ℝ)) ≪ volume.withDensity d :=
    withDensity_absolutelyContinuous' md.aemeasurable (Eventually.of_forall hd)
  have hMass : 0 < brownianPathLaw (F ⁻¹' V) := by
    rw [← Measure.map_apply mF mV,show brownianPathLaw.map F = _ from map_brownianPathLaw_positions τ hτ h₀]
    exact pos_iff_ne_zero.mpr (fun h ↦ hV.ne' (habs h))
  let E : Set C(ℝ≥0,ℝ) := {p | ∀ j, |p (τ j)-g (τ j)| < r}
  change 0 < brownianPathLaw E
  have hAE : ∀ᵐ p ∂brownianPathLaw, p ∈ F ⁻¹' V → p ∈ E := by
    filter_upwards [isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.eval_zero_ae_eq_zero] with p h0 hp
    intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simpa only [h₀,h0,hg,sub_self,abs_zero] using hr
    · have h := (mem_univ_pi.mp hp) i
      exact abs_lt.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  exact hMass.trans_le (measure_mono_ae hAE)

private theorem affine_residual_tube_bound {a b t : ℝ≥0} (hab : a < b) (ha : a ≤ t) (hb : t ≤ b)
    (p : C(ℝ≥0,ℝ)) {r : ℝ} (hR : 0 < r) (hpa : |p a| < r) (hpb : |p b| < r) (hpt : |p t| < r) :
    |brownianAffineResidual a b t p| < 3*r := by
  let θ := ((t:ℝ)-(a:ℝ))/((b:ℝ)-(a:ℝ))
  have hab' : (a:ℝ) < (b:ℝ) := hab
  have hθ : θ ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr (show (a:ℝ) ≤ t from ha)) (sub_nonneg.mpr hab'.le),
      (div_le_iff₀ (sub_pos.mpr hab')).mpr (by linarith [show (t:ℝ) ≤ b from hb])⟩
  have ha' : |(1-θ)*p a| ≤ (1-θ)*r := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hθ.2)]
    exact mul_le_mul_of_nonneg_left hpa.le (sub_nonneg.mpr hθ.2)
  have hb' : |θ*p b| ≤ θ*r := by
    rw [abs_mul,abs_of_nonneg hθ.1]
    exact mul_le_mul_of_nonneg_left hpb.le hθ.1
  have hTri : |p t-(1-θ)*p a-θ*p b| ≤ |p t|+|(1-θ)*p a|+|θ*p b| := by
    simp only [← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  unfold brownianAffineResidual
  change |p t-(1-θ)*p a-θ*p b| < 3*r
  nlinarith

/-- Brownian motion has positive probability of being uniformly close to
any continuous template starting at zero, on any compact time interval. -/
theorem brownianPathLaw_compact_tube_pos {T : ℝ≥0} (hT : 0 < T)
    (g : C(ℝ≥0,ℝ)) (hg : g 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    0 < brownianPathLaw {p | ∀ t ≤ T, |p t-g t| < ε} := by
  let r := ε/12
  have hr : 0 < r := by unfold r; positivity
  have hK : IsCompact (Iic T) := by
    simpa only [Set.Icc_bot] using (isCompact_Icc (a := (⊥ : ℝ≥0)) (b := T))
  obtain ⟨d,hd,hg'⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous g.continuous.continuousOn) r hr
  obtain ⟨n,hn⟩ := exists_nat_gt ((T:ℝ)/d)
  let N : ℝ := (n:ℝ)+1
  have hN : 0 < N := by positivity
  have hMesh : (T:ℝ)/N < d := by
    have hh := (div_lt_iff₀ hd).mp (show (T:ℝ)/d < N from hn.trans (by dsimp [N]; linarith))
    exact (div_lt_iff₀ hN).mpr (by nlinarith)
  let τ (i : Fin (n+2)) : ℝ≥0 := T * i.val / ((n:ℕ)+1:ℝ≥0)
  have hτ : StrictMono τ := by
    intro i j hij
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by exact_mod_cast hij) hT) (by positivity)
  have hτ₀ : τ 0 = 0 := by simp [τ]
  have hτT : τ (Fin.last (n+1)) = T := by
    simp only [τ,Fin.val_last,Nat.cast_add,Nat.cast_one]
    exact mul_div_cancel_right₀ _ (by positivity)
  have hτLe (i : Fin (n+2)) : τ i ≤ T := hτ.monotone (Fin.le_last i) |>.trans_eq hτT
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq (Iic T)
  let k (i : ℕ) := bridgeLeftGridIndex T n ((u i).val)
  have hLo (i : ℕ) : τ (k i).castSucc ≤ u i := (bridgeLeftGrid_round_bounds hT n (u i).property).1
  have hStep (j : Fin (n+1)) : (τ j.succ:ℝ)-(τ j.castSucc:ℝ) = (T:ℝ)/N := by
    simp only [τ,Fin.val_succ,Fin.val_castSucc,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_natCast,
      NNReal.coe_add,NNReal.coe_one,N, Nat.cast_add,Nat.cast_one]
    ring
  have hHi (i : ℕ) : (u i).val ≤ τ (k i).succ := by
    have hh := (bridgeLeftGrid_round_bounds hT n (u i).property).2
    change ((u i).val:ℝ)-(τ (k i).castSucc:ℝ) ≤ _ at hh
    have hy := hStep (k i)
    exact_mod_cast (show ((u i).val:ℝ) ≤ (τ (k i).succ:ℝ) by dsimp only [N] at hy; linarith)
  let P (p : C(ℝ≥0,ℝ)) (i : ℕ) := brownianAffineResidual (τ (k i).castSucc) (τ (k i).succ) (u i).val p
  let V (p : C(ℝ≥0,ℝ)) (j : Fin (n+2)) := p (τ j)
  have hInd : IndepFun P V brownianPathLaw := indepFun_brownianAffineResidual_grid τ hτ _ k hLo hHi
  let A : Set (ℕ → ℝ) := {x | ∀ i, |x i| < 3*r}
  let D : Set (Fin (n+2) → ℝ) := {x | ∀ j, |x j-g (τ j)| < r}
  have mA : MeasurableSet A := by
    have he : A = univ.pi (fun _ : ℕ ↦ Ioo (-(3*r)) (3*r)) := by
      ext x
      simp only [A,mem_ofPred_eq,mem_univ_pi,Set.mem_Ioo,abs_lt]
    rw [he]
    exact MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ioo)
  have mD : MeasurableSet D := by
    have hD : D = univ.pi (fun j ↦ Ioo (g (τ j)-r) (g (τ j)+r)) := by
      ext x
      simp only [D,mem_ofPred_eq,mem_univ_pi,Set.mem_Ioo,abs_lt]
      exact forall_congr' fun j ↦ ⟨fun h ↦ ⟨by linarith [h.1],by linarith [h.2]⟩,
        fun h ↦ ⟨by linarith [h.1],by linarith [h.2]⟩⟩
    rw [hD]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hA : 0 < brownianPathLaw (P ⁻¹' A) := by
    refine (brownianPathLaw_compact_zero_tube_pos T hr).trans_le (measure_mono ?_)
    intro p hp i
    exact affine_residual_tube_bound (hτ Fin.castSucc_lt_succ) (hLo i) (hHi i) p hr
      (hp _ (hτLe _)) (hp _ (hτLe _)) (hp _ (u i).property)
  have hD : 0 < brownianPathLaw (V ⁻¹' D) := brownianPathLaw_knots_tube_pos τ hτ hτ₀ g hg hr
  have hBoth : 0 < brownianPathLaw (P ⁻¹' A ∩ V ⁻¹' D) := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul.mp hInd A D mA mD]
    exact ENNReal.mul_pos hA.ne' hD.ne'
  refine hBoth.trans_le (measure_mono ?_)
  intro p hp t ht
  have hNear (i : ℕ) : |p (u i).val-g (u i).val| ≤ ε/2 := by
    let a := τ (k i).castSucc
    let b := τ (k i).succ
    let z := (u i).val
    let θ := ((z:ℝ)-(a:ℝ))/((b:ℝ)-(a:ℝ))
    have hab : (a:ℝ) < (b:ℝ) := hτ Fin.castSucc_lt_succ
    have ha : (a:ℝ) ≤ z := hLo i
    have hb : (z:ℝ) ≤ b := hHi i
    have hθ : θ ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hab.le),
        (div_le_iff₀ (sub_pos.mpr hab)).mpr (by linarith [show (z:ℝ) ≤ b from hb])⟩
    have hm : (b:ℝ)-(a:ℝ) < d := (hStep (k i)).trans_lt hMesh
    have hA₁ : |g a-g z| < r := by
      have hdist : dist a z < d := by
        rw [NNReal.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ha)]
        linarith
      simpa only [Real.dist_eq] using hg' a (hτLe (k i).castSucc) z (u i).property hdist
    have hB₁ : |g b-g z| < r := by
      have hdist : dist b z < d := by
        rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr hb)]
        linarith
      simpa only [Real.dist_eq] using hg' b (hτLe (k i).succ) z (u i).property hdist
    have hA₂ : |p a-g z| ≤ 2*r := by
      have h := abs_sub_le (p a) (g a) (g z)
      have h' : |p a-g a| < r := hp.2 (k i).castSucc
      linarith
    have hB₂ : |p b-g z| ≤ 2*r := by
      have h := abs_sub_le (p b) (g b) (g z)
      have h' : |p b-g b| < r := hp.2 (k i).succ
      linarith
    have hR : |p z-(1-θ)*p a-θ*p b| < 3*r := hp.1 i
    have h₁ : |(1-θ)*(p a-g z)| ≤ (1-θ)*(2*r) := by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hθ.2)]
      exact mul_le_mul_of_nonneg_left hA₂ (sub_nonneg.mpr hθ.2)
    have h₂ : |θ*(p b-g z)| ≤ θ*(2*r) := by
      rw [abs_mul,abs_of_nonneg hθ.1]
      exact mul_le_mul_of_nonneg_left hB₂ hθ.1
    have h : |p z-g z| ≤ |p z-(1-θ)*p a-θ*p b|+|(1-θ)*(p a-g z)|+|θ*(p b-g z)| := by
      rw [show p z-g z = (p z-(1-θ)*p a-θ*p b)+(1-θ)*(p a-g z)+θ*(p b-g z) by ring]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    change |p z-g z| ≤ ε/2
    nlinarith [show r = ε/12 from rfl]
  have hClosed : IsClosed {s : Iic T | |p s.val-g s.val| ≤ ε/2} :=
    isClosed_le ((p.continuous.comp continuous_subtypeVal).sub (g.continuous.comp continuous_subtypeVal)).abs
      continuous_const
  have h : |p t-g t| ≤ ε/2 := hu.induction_on
    (p := fun s : Iic T ↦ |p s.val-g s.val| ≤ ε/2) ⟨t,ht⟩ hClosed hNear
  exact h.trans_lt (by linarith)

/-- A Brownian bridge from `x` to `y` has positive probability in every
uniform tube around a continuous matching-endpoint template. -/
theorem brownianBridge_compact_tube_pos {T : ℝ≥0} (hT : 0 < T) (x y : ℝ)
    (g : C(ℝ≥0,ℝ)) (h₀ : g 0 = x) (h₁ : g T = y) {ε : ℝ} (hε : 0 < ε) :
    0 < brownianPathLaw {p | ∀ t ≤ T, |brownianBridgePath T x y p t-g t| < ε} := by
  let ℓ (t : ℝ≥0) := x+((t:ℝ)/(T:ℝ))*(y-x)
  let f : C(ℝ≥0,ℝ) := ⟨fun t ↦ g t-ℓ t,g.continuous.sub (by unfold ℓ; fun_prop)⟩
  have hf : f 0 = 0 := by simp [f,ℓ,h₀]
  have hF : f T = 0 := by
    simp [f,ℓ,h₁,div_self (show (T:ℝ) ≠ 0 from (show 0 < (T:ℝ) from hT).ne')]
  refine (brownianPathLaw_compact_tube_pos hT f hf (show 0 < ε/3 by positivity)).trans_le (measure_mono ?_)
  intro p hp t ht
  have ht₀ := hp t ht
  have hpT := hp T le_rfl
  rw [hF,sub_zero] at hpT
  have hRatio : ((t:ℝ)/(T:ℝ)) ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_iff₀ (show 0 < (T:ℝ) from hT)).mpr (by simpa using ht)⟩
  have hP : |((t:ℝ)/(T:ℝ))*p T| ≤ |p T| := by
    rw [abs_mul,abs_of_nonneg hRatio.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hRatio.2
  change |p t-((t:ℝ)/(T:ℝ))*p T+ℓ t-g t| < ε
  rw [show p t-((t:ℝ)/(T:ℝ))*p T+ℓ t-g t = (p t-f t)-((t:ℝ)/(T:ℝ))*p T by
    change _ = (p t-(g t-ℓ t))-_ ; ring]
  have h := norm_sub_le (p t-f t) (((t:ℝ)/(T:ℝ))*p T)
  simp only [Real.norm_eq_abs] at h
  exact h.trans_lt (by linarith)

end HalfSpaceKPZ
