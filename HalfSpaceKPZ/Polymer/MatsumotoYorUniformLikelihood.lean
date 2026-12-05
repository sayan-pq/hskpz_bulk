module

public import HalfSpaceKPZ.Polymer.MatsumotoYorPathReadout

/-! # Convergence of the exact finite midpoint likelihood -/

noncomputable section
public section

open Filter MeasureTheory Set Real
open scoped ENNReal NNReal Topology Classical

namespace HalfSpaceKPZ.Polymer

@[expose] def matsumotoYorReadoutLikelihood (c : ℝ) (z : MatsumotoYorPathReadout) : ℝ≥0∞ :=
  let H := 1-c*z.2.1
  if 0 < H then ENNReal.ofReal (exp (c-c*exp (2*z.2.2)/H)/H) else 0

theorem measurable_matsumotoYorReadoutLikelihood (c : ℝ) :
    Measurable (matsumotoYorReadoutLikelihood c) := by
  unfold matsumotoYorReadoutLikelihood
  have hA : Measurable (fun z : MatsumotoYorPathReadout ↦ 1-c*z.2.1) := by fun_prop
  have hY : Measurable (fun z : MatsumotoYorPathReadout ↦ exp (2*z.2.2)) := by fun_prop
  exact ((((hY.const_mul c).div hA).const_sub c).exp.div hA).ennreal_ofReal.ite
    (measurableSet_lt measurable_const hA) measurable_const

theorem matsumotoYorReadoutLikelihood_stop_eq (c t : ℝ) (ht : 0 < t) (p : C(ℝ≥0,ℝ)) :
    matsumotoYorReadoutLikelihood c (matsumotoYorPathReadout t.toNNReal (matsumotoYorStop t.toNNReal p)) =
      matsumotoYorShiftLikelihood c t p := by
  rw [matsumotoYorShiftLikelihood_eq_terminal c t ht]
  have hEnd : matsumotoYorStop t.toNNReal p t.toNNReal = p t.toNNReal := by
    change p (min t.toNNReal t.toNNReal) = p t.toNNReal
    rw [min_self]
  unfold matsumotoYorReadoutLikelihood matsumotoYorPathReadout
  rw [matsumotoYorPrimitive_stop_end,hEnd]

theorem tendsto_matsumotoYorUniformLikelihood_of_pos {T : ℝ≥0} (hT : 0 < T)
    (p : C(ℝ≥0,ℝ)) (h₀ : p 0 = 0) (c : ℝ)
    (hH : 0 < 1-c*matsumotoYorPrimitive p T) {K : ℝ} (hK : 0 ≤ K)
    (hHolder : ∀ s ≤ T, ∀ t ≤ T, |p s-p t| ≤ K*|(s:ℝ)-t|^(17/48:ℝ)) :
    Tendsto (fun n ↦ matsumotoYorMidpointLikelihood (fun _ ↦ matsumotoYorUniformMesh T n)
      c (matsumotoYorUniformValues T n p)) atTop
      (𝓝 (matsumotoYorReadoutLikelihood c (matsumotoYorPathReadout T (matsumotoYorStop T p)))) := by
  let Q (n : ℕ) := matsumotoYorMidpointGaussianCost (fun _ ↦ matsumotoYorUniformMesh T n)
    c (matsumotoYorUniformValues T n p)
  let H (n : ℕ) := 1-c*matsumotoYorMidpointMass (fun _ ↦ matsumotoYorUniformMesh T n)
    (matsumotoYorMidpointExtend (matsumotoYorUniformValues T n p)) (n+1)
  let h := 1-c*matsumotoYorPrimitive p T
  have cH : Tendsto H atTop (𝓝 h) :=
    (tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_matsumotoYor_uniformMass_end T p h₀).const_mul c)
  have cQ := tendsto_matsumotoYor_uniformGaussianCost hT p h₀ c hH hK hHolder
  have cExp : Tendsto (fun n ↦ exp (-Q n)) atTop (𝓝 (exp (c-c*exp (2*p T)/h))) := by
    simpa only [Function.comp_def,neg_sub] using (continuous_exp.tendsto _).comp cQ.neg
  have cL := ENNReal.continuous_ofReal.tendsto _ |>.comp (cExp.div cH hH.ne')
  have hLim : matsumotoYorReadoutLikelihood c (matsumotoYorPathReadout T (matsumotoYorStop T p)) =
      ENNReal.ofReal (exp (c-c*exp (2*p T)/h)/h) := by
    unfold matsumotoYorReadoutLikelihood matsumotoYorPathReadout
    rw [matsumotoYorPrimitive_stop_end]
    change (if 0 < h then ENNReal.ofReal (exp (c-c*exp (2*(p (min T T)))/h)/h) else 0) = _
    rw [min_self,ite_eq_left hH]
  rw [hLim]
  refine cL.congr' ?_
  filter_upwards [cH.eventually_const_lt hH] with n hn
  change ENNReal.ofReal (exp (-Q n)/H n) = _
  have hDom : matsumotoYorUniformValues T n p ∈ matsumotoYorMidpointDomain
    (fun _ ↦ matsumotoYorUniformMesh T n) c := hn
  rw [matsumotoYorMidpointLikelihood,ite_eq_left hDom]

/-- Quadratic costs of a grid and its inverse grid are negatives of one another. -/
theorem matsumotoYorMidpointGaussianCost_shift {n : ℕ} (d : ℕ → ℝ) (c : ℝ) (z : Fin n → ℝ)
    (h : ∀ i ≤ n, 0 < 1+c*matsumotoYorMidpointMass d (matsumotoYorMidpointExtend z) i) :
    matsumotoYorMidpointGaussianCost d c (matsumotoYorMidpointVectorShift d c z) =
      -matsumotoYorMidpointGaussianCost d (-c) z := by
  unfold matsumotoYorMidpointGaussianCost
  rw [matsumotoYorMidpointVectorShift_inverse d c z h,←Finset.sum_neg_distrib,neg_neg]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [←neg_div,neg_sub]

/-- The same finite likelihood converges when evaluated on the shifted
grid. The identity of inverse costs avoids any further stochastic estimate. -/
theorem tendsto_matsumotoYorUniformLikelihood_shift {T : ℝ≥0} (hT : 0 < T)
    (p : C(ℝ≥0,ℝ)) (h₀ : p 0 = 0) (c : ℝ) (hc : 0 ≤ c) {K : ℝ} (hK : 0 ≤ K)
    (hHolder : ∀ s ≤ T, ∀ t ≤ T, |p s-p t| ≤ K*|(s:ℝ)-t|^(17/48:ℝ)) :
    Tendsto (fun n ↦ matsumotoYorMidpointLikelihood (fun _ ↦ matsumotoYorUniformMesh T n)
      c (matsumotoYorMidpointVectorShift (fun _ ↦ matsumotoYorUniformMesh T n) c (matsumotoYorUniformValues T n p)))
      atTop (𝓝 (matsumotoYorReadoutLikelihood c
        (matsumotoYorPathReadout T (matsumotoYorStop T (matsumotoYorShift c hc p))))) := by
  let y := matsumotoYorShift c hc p
  let d (n : ℕ) := fun _ : ℕ ↦ matsumotoYorUniformMesh T n
  let z (n : ℕ) := matsumotoYorUniformValues T n p
  let F (n : ℕ) := matsumotoYorMidpointVectorShift (d n) c (z n)
  let U := 1+c*matsumotoYorPrimitive p T
  have hU : 0 < U := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg hc (matsumotoYorPrimitive_nonneg p T.coe_nonneg))
  let H := 1-c*matsumotoYorPrimitive y T
  have hH : H = U⁻¹ := by
    unfold H y U
    rw [matsumotoYorPrimitive_shift c hc p T.coe_nonneg]
    have hU' : 1+c*matsumotoYorPrimitive p T ≠ 0 := hU.ne'
    field_simp
    ring
  have hH₀ : 0 < H := hH ▸ inv_pos.mpr hU
  have hd (n : ℕ) (i : ℕ) : 0 ≤ d n i := div_nonneg T.coe_nonneg (by positivity)
  have hPos (n i : ℕ) : 0 < 1+c*matsumotoYorMidpointMass (d n) (matsumotoYorMidpointExtend (z n)) i :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hc (matsumotoYorMidpointMass_nonneg _ _ (hd n) i))
  let Q (n : ℕ) := matsumotoYorMidpointGaussianCost (d n) (-c) (z n)
  have cQ : Tendsto Q atTop (𝓝 ((-c)*exp (2*p T)/U-(-c))) := by
    simpa only [Q,d,z,U,neg_mul,sub_neg_eq_add] using tendsto_matsumotoYor_uniformGaussianCost hT p h₀ (-c)
      (by simpa only [neg_mul,sub_neg_eq_add] using hU) hK hHolder
  let R (n : ℕ) := 1-c*matsumotoYorMidpointMass (d n) (matsumotoYorMidpointExtend (F n)) (n+1)
  have cF := tendsto_matsumotoYorUniformReadout_shift hT c hc p h₀
  have cR : Tendsto R atTop (𝓝 H) := by
    have hcF' := ((continuous_fst.comp continuous_snd).tendsto _).comp cF
    change Tendsto (fun n ↦ matsumotoYorMidpointMass (d n) (matsumotoYorMidpointExtend (F n)) (n+1))
      atTop (𝓝 (matsumotoYorPrimitive (matsumotoYorStop T y) T)) at hcF'
    rw [matsumotoYorPrimitive_stop_end] at hcF'
    exact tendsto_const_nhds.sub (hcF'.const_mul c)
  have cExp : Tendsto (fun n ↦ exp (Q n)) atTop (𝓝 (exp ((-c)*exp (2*p T)/U-(-c)))) :=
    (continuous_exp.tendsto _).comp cQ
  have cL := ENNReal.continuous_ofReal.tendsto _ |>.comp (cExp.div cR hH₀.ne')
  have hExp : exp (2*y T) = exp (2*p T)/U^2 := by
    change exp (2*(p T-log U)) = _
    rw [show 2*(p T-log U) = 2*p T-(log U+log U) by ring,
      exp_sub,exp_add,exp_log hU,pow_two]
  have hLim : matsumotoYorReadoutLikelihood c (matsumotoYorPathReadout T (matsumotoYorStop T y)) =
      ENNReal.ofReal (exp ((-c)*exp (2*p T)/U-(-c))/H) := by
    unfold matsumotoYorReadoutLikelihood matsumotoYorPathReadout
    rw [matsumotoYorPrimitive_stop_end]
    change (if 0 < H then ENNReal.ofReal (exp (c-c*exp (2*y (min T T))/H)/H) else 0) = _
    rw [min_self,ite_eq_left hH₀,hExp,hH]
    congr 3
    field_simp
    ring
  rw [hLim]
  refine cL.congr fun n ↦ ?_
  change ENNReal.ofReal (exp (Q n)/R n) = matsumotoYorMidpointLikelihood (d n) c (F n)
  have hDom : F n ∈ matsumotoYorMidpointDomain (d n) c :=
    mapsTo_matsumotoYorMidpointVectorShift (d n) (hd n) c hc (mem_univ (z n))
  rw [matsumotoYorMidpointLikelihood,ite_eq_left hDom]
  unfold F Q
  rw [matsumotoYorMidpointGaussianCost_shift _ _ _ (fun i _ ↦ hPos n i),neg_neg]

end HalfSpaceKPZ.Polymer
