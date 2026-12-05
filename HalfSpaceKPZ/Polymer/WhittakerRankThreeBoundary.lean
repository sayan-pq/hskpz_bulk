module

public import HalfSpaceKPZ.Polymer.WhittakerRankThreeLegs
public import HalfSpaceKPZ.Polymer.WhittakerRankThreeScalar
import HalfSpaceKPZ.Polymer.WhittakerPlancherelRankOne
import Mathlib.MeasureTheory.Integral.Pi

/-! # From the width-three boundary pairing to the scalar ladder -/

noncomputable section

public section

open Filter MeasureTheory Finset Real

namespace HalfSpaceKPZ.Polymer

private abbrev oneRow (x : ℝ) : Fin 1 → ℝ := fun _ ↦ x

private theorem integral_oneRow (f : (Fin 1 → ℝ) → ℂ) :
    (∫ x, f x) = ∫ t : ℝ, f (oneRow t) := by
  have h := integral_fintype_prod_volume_eq_prod (fun _ : Fin 1 ↦ fun t : ℝ ↦ f (oneRow t))
  simp only [Fin.prod_univ_one] at h
  calc
    (∫ x, f x) = ∫ x : Fin 1 → ℝ, f (oneRow (x 0)) := by
      apply integral_congr_ae
      refine ae_of_all _ fun x ↦ congrArg f ?_
      funext i
      exact congrArg x (Subsingleton.elim i 0)
    _ = _ := h

private theorem integral_oneRow_neg (f : (Fin 1 → ℝ) → ℂ) :
    (∫ x, f x) = ∫ t : ℝ, f (oneRow (-t)) := by
  rw [integral_oneRow]
  have hn : MeasurePreserving (Homeomorph.neg ℝ).toMeasurableEquiv volume volume :=
    Measure.measurePreserving_neg volume
  exact (hn.integral_comp' (f ∘ oneRow)).symm

private def scalarBaxter (p : ℂ) (u x : ℝ) : ℂ :=
  Complex.exp (p*((x-u:ℝ):ℂ)-(exp (x-u):ℂ))

private theorem scalarBaxter_eq (p : ℂ) (u x : ℝ) :
    whittakerBaxterKernel p (whittakerLogCoordinates (oneRow u))
      (whittakerLogCoordinates (oneRow x)) = scalarBaxter p u x := by
  simp only [scalarBaxter,whittakerBaxterKernel,whittakerLogCoordinates,Real.log_exp,Fin.sum_univ_one,
    Fin.val_zero,ite_true,add_zero,exp_sub]

private theorem integral_scalarBaxter_pair (p q : ℂ) (hpq : 0 < (p+q).re) (x y : ℝ) :
    (∫ u : ℝ, scalarBaxter p u x*scalarBaxter q u y) =
      Complex.Gamma (p+q)*Complex.exp (p*(x:ℂ)+q*(y:ℂ)-(p+q)*(log (exp x+exp y):ℂ)) := by
  let c := exp x+exp y
  have hc : 0 < c := add_pos (exp_pos _) (exp_pos _)
  have hF (u : ℝ) : scalarBaxter p u x*scalarBaxter q u y =
      Complex.exp (p*(x:ℂ)+q*(y:ℂ))*complexScaledLogInverseGammaWeight (p+q) c u := by
    simp only [scalarBaxter,complexScaledLogInverseGammaWeight,exp_sub,div_eq_mul_inv,← exp_neg,← Complex.exp_add,c]
    congr 1
    push_cast
    ring
  simp_rw [hF,integral_const_mul,integral_complexScaledLogInverseGammaWeight hpq hc]
  have hE : Complex.exp (p*(x:ℂ)+q*(y:ℂ))*(Complex.exp (-(p+q)*(log c:ℂ))*Complex.Gamma (p+q)) =
      Complex.Gamma (p+q)*(Complex.exp (p*(x:ℂ)+q*(y:ℂ))*Complex.exp (-(p+q)*(log c:ℂ))) := by ring
  rw [hE,← Complex.exp_add,neg_mul,← sub_eq_add_neg]

private theorem integrable_scalarBaxter_pair (p q : ℂ) (hpq : 0 < (p+q).re) (x y : ℝ) :
    Integrable (fun u : ℝ ↦ scalarBaxter p u x*scalarBaxter q u y) := by
  let c := exp x+exp y
  have hc : 0 < c := add_pos (exp_pos _) (exp_pos _)
  have hF (u : ℝ) : scalarBaxter p u x*scalarBaxter q u y =
      Complex.exp (p*(x:ℂ)+q*(y:ℂ))*complexScaledLogInverseGammaWeight (p+q) c u := by
    simp only [scalarBaxter,complexScaledLogInverseGammaWeight,exp_sub,div_eq_mul_inv,← exp_neg,← Complex.exp_add,c]
    congr 1
    push_cast
    ring
  simp_rw [hF]
  exact (integrable_complexScaledLogInverseGammaWeight hpq hc).const_mul _

private theorem ofReal_norm_scalarBaxter (p : ℂ) (u x : ℝ) :
    (‖scalarBaxter p u x‖:ℂ) = scalarBaxter (p.re:ℂ) u x := by
  rw [← scalarBaxter_eq,ofReal_norm_whittakerBaxterKernel,scalarBaxter_eq]

private def scalarLadderWeight (A B C a : ℂ) (h y z x : ℝ) : ℂ :=
  let s := 1+exp h
  Complex.exp ((C+a)*(h:ℂ)-(B+C+a)*(log s:ℂ)+(A+a)*(x:ℂ)-a*(z:ℂ)-
    ((s*(exp x+exp y)+exp z:ℝ):ℂ))

private def scalarLadderExpanded (A B C a : ℂ)
    (t : (ℝ × (ℝ × (ℝ × ℝ))) × (ℝ × ℝ)) : ℂ :=
  let h := t.1.1
  let y := t.1.2.1
  let z := t.1.2.2.1
  let x := t.1.2.2.2
  let u := t.2.1
  let v := t.2.2
  scalarLadderWeight A B C a h y z x*
    ((scalarBaxter (B+a) u (-x)*scalarBaxter (-a) u (-y))*
      (scalarBaxter (C+a) v (-y)*scalarBaxter 0 v (-z)))

private theorem log_exp_neg_add_exp_neg (x y : ℝ) :
    log (exp (-x)+exp (-y)) = log (exp x+exp y)-x-y := by
  have h : exp (-x)+exp (-y) = (exp x+exp y)*exp (-x-y) := by
    rw [add_mul,← exp_add,← exp_add]
    rw [show x+(-x-y) = -y by ring,show y+(-x-y) = -x by ring]
    exact add_comm _ _
  rw [h,log_mul (add_pos (exp_pos _) (exp_pos _)).ne' (exp_ne_zero _),log_exp]
  ring

private theorem scalarLadder_exp_factors (A B C a : ℂ) (h y z x : ℝ) :
    scalarLadderWeight A B C a h y z x *
      (Complex.exp ((B+a)*(-x:ℝ)-(a)*(-y:ℝ)-B*(log (exp (-x)+exp (-y)):ℂ)) *
        Complex.exp ((C+a)*(-y:ℝ)-(C+a)*(log (exp (-y)+exp (-z)):ℂ))) =
        whittakerRankThreeLadder A B C a h y z x := by
  simp only [scalarLadderWeight,whittakerRankThreeLadder,log_exp_neg_add_exp_neg,← Complex.exp_add]
  congr 1
  push_cast
  ring

private abbrev ScalarLadderRows := ℝ × (ℝ × (ℝ × ℝ))

private theorem integral_scalarLadderExpanded_fiber (A B C a : ℂ) (hB : 0 < B.re) (hP : 0 < (C+a).re)
    (q : ScalarLadderRows) :
    (∫ w : ℝ × ℝ, scalarLadderExpanded A B C a (q,w) ∂(volume : Measure ℝ).prod volume) =
      Complex.Gamma B*Complex.Gamma (C+a)*whittakerRankThreeLadder A B C a q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  let h := q.1
  let y := q.2.1
  let z := q.2.2.1
  let x := q.2.2.2
  have hBA : B+a+-a = B := by ring
  have hP0 : C+a+0 = C+a := add_zero _
  have hU := integral_scalarBaxter_pair (B+a) (-a) (by rwa [hBA]) (-x) (-y)
  have hV := integral_scalarBaxter_pair (C+a) 0 (by rwa [hP0]) (-y) (-z)
  rw [hBA] at hU
  simp only [hP0,zero_mul,add_zero] at hV
  change (∫ w : ℝ × ℝ, scalarLadderWeight A B C a h y z x*
    ((scalarBaxter (B+a) w.1 (-x)*scalarBaxter (-a) w.1 (-y))*
      (scalarBaxter (C+a) w.2 (-y)*scalarBaxter 0 w.2 (-z))) ∂(volume : Measure ℝ).prod volume) = _
  rw [integral_const_mul,integral_prod_mul (fun u : ℝ ↦ scalarBaxter (B+a) u (-x)*scalarBaxter (-a) u (-y))
    (fun v : ℝ ↦ scalarBaxter (C+a) v (-y)*scalarBaxter 0 v (-z)),hU,hV]
  have hFactor := scalarLadder_exp_factors A B C a h y z x
  rw [show (-a)*((-y:ℝ):ℂ) = -(a*((-y:ℝ):ℂ)) by ring,← sub_eq_add_neg]
  rw [show scalarLadderWeight A B C a h y z x *
      ((Complex.Gamma B * Complex.exp ((B+a)*(-x:ℝ)-a*(-y:ℝ)-B*(log (exp (-x)+exp (-y)):ℂ)))*
        (Complex.Gamma (C+a)*Complex.exp ((C+a)*(-y:ℝ)-(C+a)*(log (exp (-y)+exp (-z)):ℂ)))) =
      Complex.Gamma B*Complex.Gamma (C+a)*(scalarLadderWeight A B C a h y z x *
        (Complex.exp ((B+a)*(-x:ℝ)-a*(-y:ℝ)-B*(log (exp (-x)+exp (-y)):ℂ)) *
          Complex.exp ((C+a)*(-y:ℝ)-(C+a)*(log (exp (-y)+exp (-z)):ℂ)))) by ring]
  rw [hFactor]

private theorem ofReal_norm_scalarLadderExpanded (A B C a : ℂ)
    (t : ScalarLadderRows × (ℝ × ℝ)) :
    (‖scalarLadderExpanded A B C a t‖:ℂ) = scalarLadderExpanded (A.re:ℂ) (B.re:ℂ) (C.re:ℂ) (a.re:ℂ) t := by
  have hW (h y z x : ℝ) : (‖scalarLadderWeight A B C a h y z x‖:ℂ) =
      scalarLadderWeight (A.re:ℂ) (B.re:ℂ) (C.re:ℂ) (a.re:ℂ) h y z x := by
    simp only [scalarLadderWeight,Complex.norm_exp,Complex.ofReal_exp,Complex.add_re,Complex.sub_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    congr 1
    push_cast
    ring
  simp only [scalarLadderExpanded,norm_mul,Complex.ofReal_mul,hW,ofReal_norm_scalarBaxter,
    Complex.add_re,Complex.neg_re,Complex.ofReal_add,Complex.ofReal_neg,Complex.zero_re,Complex.ofReal_zero]

private theorem integrable_scalarLadderExpanded {A B C a : ℂ}
    (hA : 0 < A.re) (hB : 0 < B.re) (hC : 0 < C.re) (ha : 0 < a.re) :
    Integrable (scalarLadderExpanded A B C a) (volume : Measure (ScalarLadderRows × (ℝ × ℝ))) := by
  let X := ScalarLadderRows
  let Y := ℝ × ℝ
  let K := scalarLadderExpanded A B C a
  let k := Complex.Gamma (B.re:ℂ)*Complex.Gamma ((C.re:ℂ)+(a.re:ℂ))
  have hP : 0 < (C+a).re := by rw [Complex.add_re]; exact add_pos hC ha
  have mK : Measurable K := by unfold K scalarLadderExpanded scalarLadderWeight scalarBaxter; fun_prop
  change Integrable K ((volume : Measure X).prod ((volume : Measure ℝ).prod volume))
  refine (integrable_prod_iff mK.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · refine ae_of_all _ fun q ↦ ?_
    have hU := integrable_scalarBaxter_pair (B+a) (-a) (by rwa [show B+a+-a = B by ring])
      (-q.2.2.2) (-q.2.1)
    have hV := integrable_scalarBaxter_pair (C+a) 0 (by simpa only [add_zero] using hP) (-q.2.1) (-q.2.2.1)
    exact (hU.mul_prod hV).const_mul (scalarLadderWeight A B C a q.1 q.2.1 q.2.2.1 q.2.2.2)
  · have hN (q : X) : (∫ w : Y, ‖K (q,w)‖ ∂(volume : Measure ℝ).prod volume) =
        ‖k*whittakerRankThreeLadder (A.re:ℂ) (B.re:ℂ) (C.re:ℂ) (a.re:ℂ) q.1 q.2.1 q.2.2.1 q.2.2.2‖ := by
      have hh := integral_scalarLadderExpanded_fiber (A.re:ℂ) (B.re:ℂ) (C.re:ℂ) (a.re:ℂ)
        (by simpa only [Complex.ofReal_re] using hB)
        (by simpa only [Complex.add_re,Complex.ofReal_re] using hP) q
      simp_rw [← ofReal_norm_scalarLadderExpanded A B C a] at hh
      rw [integral_complex_ofReal] at hh
      have hn := congrArg norm hh
      simpa only [Complex.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] using hn
    have hI := integrable_whittakerRankThreeLadder (A := (A.re:ℂ)) (B := (B.re:ℂ)) (C := (C.re:ℂ)) (a := (a.re:ℂ))
      (by simpa only [Complex.ofReal_re] using hA) (by simpa only [Complex.ofReal_re] using hB)
      (by simpa only [Complex.ofReal_re] using hC) (by simpa only [Complex.ofReal_re] using ha)
    exact (hI.const_mul k).norm.congr (ae_of_all _ fun q ↦ (hN q).symm)

private theorem measurePreserving_swapScalarHeads {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [SFinite μ] : MeasurePreserving (fun p : ℝ × (ℝ × Z) ↦ (p.2.1,(p.1,p.2.2)))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod μ))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod μ)) := by
  let m := (volume : Measure ℝ)
  have h := measurePreserving_prodAssoc m m μ
  have s : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) (m.prod m) (m.prod m) :=
    Measure.measurePreserving_swap
  exact h.comp ((s.prod (MeasurePreserving.id μ)).comp (h.symm MeasurableEquiv.prodAssoc))

private abbrev ScalarLadderNested := ℝ × (ℝ × (ℝ × (ℝ × (ℝ × ℝ))))

private def scalarLadderNestEquiv : ScalarLadderNested ≃ᵐ (ScalarLadderRows × (ℝ × ℝ)) where
  toFun q := ((q.1,(q.2.2.2.1,(q.2.2.2.2.2,q.2.2.1))),(q.2.1,q.2.2.2.2.1))
  invFun q := (q.1.1,(q.2.1,(q.1.2.2.2,(q.1.2.1,(q.2.2,q.1.2.2.1)))))
  left_inv := by rintro ⟨h,u,x,y,v,z⟩; rfl
  right_inv := by rintro ⟨⟨h,y,z,x⟩,u,v⟩; rfl
  measurable_toFun := by
    change Measurable (fun q : ScalarLadderNested ↦
      ((q.1,(q.2.2.2.1,(q.2.2.2.2.2,q.2.2.1))),(q.2.1,q.2.2.2.2.1)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun q : ScalarLadderRows × (ℝ × ℝ) ↦
      (q.1.1,(q.2.1,(q.1.2.2.2,(q.1.2.1,(q.2.2,q.1.2.2.1))))))
    fun_prop

private theorem measurePreserving_scalarLadderNest :
    MeasurePreserving scalarLadderNestEquiv
      (volume : Measure ScalarLadderNested) (volume : Measure (ScalarLadderRows × (ℝ × ℝ))) := by
  let m := (volume : Measure ℝ)
  have idM := MeasurePreserving.id m
  have hSwap : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) (m.prod m) (m.prod m) :=
    Measure.measurePreserving_swap
  have h0 := idM.prod (idM.prod (idM.prod (idM.prod hSwap)))
  have h1 := idM.prod (idM.prod (measurePreserving_swapScalarHeads (m.prod m)))
  have h2 := idM.prod (idM.prod (idM.prod (measurePreserving_swapScalarHeads m)))
  have h3 := idM.prod (measurePreserving_swapScalarHeads (m.prod (m.prod m)))
  have h4 := idM.prod (idM.prod (measurePreserving_swapScalarHeads (m.prod m)))
  have h5 := idM.prod (idM.prod (idM.prod (measurePreserving_swapScalarHeads m)))
  have h6 := idM.prod (idM.prod ((measurePreserving_prodAssoc m m (m.prod m)).symm MeasurableEquiv.prodAssoc))
  have h7 := idM.prod ((measurePreserving_prodAssoc m (m.prod m) (m.prod m)).symm MeasurableEquiv.prodAssoc)
  have h8 := (measurePreserving_prodAssoc m (m.prod (m.prod m)) (m.prod m)).symm MeasurableEquiv.prodAssoc
  exact h8.comp (h7.comp (h6.comp (h5.comp (h4.comp (h3.comp (h2.comp (h1.comp h0)))))))

private theorem integral_scalarLadderNested_eq {F : ScalarLadderNested → ℂ} (hF : Integrable F) :
    (∫ q, F q) = ∫ h : ℝ, ∫ u : ℝ, ∫ x : ℝ, ∫ y : ℝ, ∫ v : ℝ, ∫ z : ℝ, F (h,(u,(x,(y,(v,z))))) := by
  have h₁ : Integrable F ((volume : Measure ℝ).prod (volume : Measure (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))))) := hF
  rw [show (∫ q, F q) = ∫ h : ℝ, ∫ q : ℝ × (ℝ × (ℝ × (ℝ × ℝ))), F (h,q) from integral_prod _ h₁]
  apply integral_congr_ae
  filter_upwards [h₁.prod_right_ae] with h hh
  have h₂ : Integrable (fun q : ℝ × (ℝ × (ℝ × (ℝ × ℝ))) ↦ F (h,q))
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × (ℝ × (ℝ × ℝ))))) := hh
  rw [show (∫ q : ℝ × (ℝ × (ℝ × (ℝ × ℝ))), F (h,q)) =
    ∫ u : ℝ, ∫ q : ℝ × (ℝ × (ℝ × ℝ)), F (h,(u,q)) from integral_prod _ h₂]
  apply integral_congr_ae
  filter_upwards [h₂.prod_right_ae] with u hu
  have h₃ : Integrable (fun q : ℝ × (ℝ × (ℝ × ℝ)) ↦ F (h,(u,q)))
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × (ℝ × ℝ)))) := hu
  rw [show (∫ q : ℝ × (ℝ × (ℝ × ℝ)), F (h,(u,q))) =
    ∫ x : ℝ, ∫ q : ℝ × (ℝ × ℝ), F (h,(u,(x,q))) from integral_prod _ h₃]
  apply integral_congr_ae
  filter_upwards [h₃.prod_right_ae] with x hx
  have h₄ : Integrable (fun q : ℝ × (ℝ × ℝ) ↦ F (h,(u,(x,q))))
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) := hx
  rw [show (∫ q : ℝ × (ℝ × ℝ), F (h,(u,(x,q)))) =
    ∫ y : ℝ, ∫ q : ℝ × ℝ, F (h,(u,(x,(y,q)))) from integral_prod _ h₄]
  apply integral_congr_ae
  filter_upwards [h₄.prod_right_ae] with y hy
  exact integral_prod _ hy

private theorem integral_scalarLadderRows_eq {F : ScalarLadderRows → ℂ} (hF : Integrable F) :
    (∫ q, F q) = ∫ h : ℝ, ∫ y : ℝ, ∫ z : ℝ, ∫ x : ℝ, F (h,(y,(z,x))) := by
  have h₁ : Integrable F ((volume : Measure ℝ).prod (volume : Measure (ℝ × (ℝ × ℝ)))) := hF
  rw [show (∫ q, F q) = ∫ h : ℝ, ∫ q : ℝ × (ℝ × ℝ), F (h,q) from integral_prod _ h₁]
  apply integral_congr_ae
  filter_upwards [h₁.prod_right_ae] with h hh
  have h₂ : Integrable (fun q : ℝ × (ℝ × ℝ) ↦ F (h,q))
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) := hh
  rw [show (∫ q : ℝ × (ℝ × ℝ), F (h,q)) = ∫ y : ℝ, ∫ q : ℝ × ℝ, F (h,(y,q))
    from integral_prod _ h₂]
  apply integral_congr_ae
  filter_upwards [h₂.prod_right_ae] with y hy
  exact integral_prod _ hy

private theorem integral_scalarLadderExpanded_eq {A B C a : ℂ}
    (hA : 0 < A.re) (hB : 0 < B.re) (hC : 0 < C.re) (ha : 0 < a.re) :
    (∫ h : ℝ, ∫ u : ℝ, ∫ x : ℝ, ∫ y : ℝ, ∫ v : ℝ, ∫ z : ℝ,
      scalarLadderExpanded A B C a ((h,(y,(z,x))),(u,v))) =
      Complex.Gamma B*Complex.Gamma (C+a)*(∫ h : ℝ, ∫ y : ℝ, ∫ z : ℝ, ∫ x : ℝ,
        whittakerRankThreeLadder A B C a h y z x) := by
  let K := scalarLadderExpanded A B C a
  let F (q : ScalarLadderNested) := K ((q.1,(q.2.2.2.1,(q.2.2.2.2.2,q.2.2.1))),(q.2.1,q.2.2.2.2.1))
  have hK := integrable_scalarLadderExpanded hA hB hC ha
  have hF : Integrable F := measurePreserving_scalarLadderNest.integrable_comp_of_integrable hK
  have hComp := measurePreserving_scalarLadderNest.integral_comp' K
  change (∫ h : ℝ, ∫ u : ℝ, ∫ x : ℝ, ∫ y : ℝ, ∫ v : ℝ, ∫ z : ℝ, F (h,(u,(x,(y,(v,z)))))) = _
  rw [← integral_scalarLadderNested_eq hF]
  rw [show (∫ q, F q) = (∫ q, K q) from hComp]
  have hI : Integrable K ((volume : Measure ScalarLadderRows).prod ((volume : Measure ℝ).prod volume)) := hK
  rw [show (∫ q, K q) = ∫ q : ScalarLadderRows, ∫ v : ℝ × ℝ, K (q,v) ∂(volume : Measure ℝ).prod volume
    from integral_prod _ hI]
  have hEq := integral_scalarLadderExpanded_fiber A B C a hB (by rw [Complex.add_re]; exact add_pos hC ha)
  change (∫ q : ScalarLadderRows, ∫ v : ℝ × ℝ, scalarLadderExpanded A B C a (q,v)
    ∂(volume : Measure ℝ).prod volume) = _
  simp_rw [hEq,integral_const_mul]
  rw [integral_scalarLadderRows_eq (integrable_whittakerRankThreeLadder hA hB hC ha)]

/-- The width-three right boundary reduces to the six-variable scalar
ladder, evaluated by the two shared-input contractions. -/
theorem whittakerMixedBoundaryRemainder_eq_widthThreeLadder (ell : Fin 3 → ℂ)
    (hell : ∀ i, 0 < (ell i).re) {b : ℝ} (hb : 0 < b) :
    let A := ell 0
    let B := ell 1
    let C := ell 2
    let a := 2*(b:ℂ)
    whittakerMixedBoundaryRemainder (n := 1) ell b 1 =
      Complex.Gamma (B+a)*Complex.Gamma C*Complex.Gamma (A+a)*Complex.Gamma B*Complex.Gamma (C+a)*
        (∫ h : ℝ, ∫ y : ℝ, ∫ z : ℝ, ∫ x : ℝ, whittakerRankThreeLadder A B C a h y z x) := by
  intro A B C a
  let p := C+a
  let q := B+a
  let ρ (i : Fin 2) := -ell i.castSucc-a
  let U := Fin 1 → ℝ
  let X := Fin 2 → ℝ
  let T {m : ℕ} (r : ℝ) (x : Fin (m+1) → ℝ) := whittakerTerminalLaplace r (whittakerLogCoordinates x)
  let W (x : X) := grskComplexWhittakerIntegral ρ (fun i ↦ -x i)
  let L (s : ℂ) (x : X) (u : U) := whittakerGiventalLink s (whittakerLogCoordinates x) (whittakerLogCoordinates u)
  let Q (s : ℂ) (v z : U) := whittakerBaxterKernel s (whittakerLogCoordinates v) (whittakerLogCoordinates z)
  let H := whittakerRightBoundaryInner 0 a 1
  let r (h : ℝ) := 1+exp h
  let G₁ (h : ℝ) (u : U) := ∫ x : X, T (r h) x*W x*L 0 x u
  let G₂ (h : ℝ) (u : U) := ∫ x : X, T (r h) x*(∫ v : U, L a x v*H v)*L (-p) x u
  let F₁ (h : ℝ) (u x : ℝ) := Complex.exp ((A+a)*(x:ℂ)-((r h*exp x:ℝ):ℂ))*scalarBaxter q u (-x)
  let F₂ (h : ℝ) (u y v z : ℝ) :=
    Complex.exp (-((r h*exp y:ℝ):ℂ))*scalarBaxter (-a) u (-y)*scalarBaxter p v (-y)*
      scalarBaxter 0 v (-z)*Complex.exp (-a*(z:ℂ)-(exp z:ℂ))
  let E₁ (h : ℝ) := Complex.exp (-q*(log (r h):ℂ))
  let E₂ (h : ℝ) := Complex.exp (-C*(log (r h):ℂ))
  let D₁ := Complex.Gamma q*Complex.Gamma (A+a)
  let D₂ := Complex.Gamma C
  have haCast : ((2*b:ℝ):ℂ) = a := by unfold a; push_cast; ring
  have ha : 0 < a.re := by rw [← haCast,Complex.ofReal_re]; positivity
  have hA : 0 < A.re := hell 0
  have hB : 0 < B.re := hell 1
  have hC : 0 < C.re := hell 2
  have hρ (i : Fin 2) : (ρ i).re < 0 := by simp only [ρ,Complex.sub_re,Complex.neg_re]; linarith [hell i.castSucc]
  have hr (h : ℝ) : 0 < r h := by unfold r; positivity
  have hρ0 : ρ 0 = -(A+a) := by unfold ρ A; rw [Fin.castSucc_zero]; ring
  have hρ1 : ρ 1 = -q := by unfold ρ q B; rw [show Fin.castSucc (1 : Fin 2) = (1 : Fin 3) from rfl]; ring
  have hTerminal (s x : ℝ) : T s (oneRow (-x)) = Complex.exp (-((s*exp x:ℝ):ℂ)) := by
    simp only [T,whittakerTerminalLaplace,whittakerLogCoordinates,oneRow,Real.exp_neg,div_inv_eq_mul,
      neg_mul,Complex.ofReal_neg]
  have hInner (v : ℝ) : H (oneRow v) = ∫ z : ℝ, scalarBaxter 0 v (-z)*Complex.exp (-a*(z:ℂ)-(exp z:ℂ)) := by
    unfold H whittakerRightBoundaryInner
    rw [integral_oneRow_neg]
    apply integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    rw [scalarBaxter_eq,whittakerRightTrapezoidProfile]
    change scalarBaxter 0 v (-z)*(T 1 (oneRow (-z))*whittakerLogCharacter a (oneRow (-z))) = _
    rw [hTerminal]
    simp only [whittakerLogCharacter,oneRow,Fin.sum_univ_one,one_mul,← Complex.exp_add,Complex.ofReal_neg]
    congr 2
    ring
  have hL (h u : ℝ) : G₁ h (oneRow u) = D₁*E₁ h*(∫ x : ℝ, F₁ h u x) := by
    have h₀ := integral_whittakerRankThreeLeftLeg ρ hρ (hr h) (oneRow u)
    rw [hρ0,hρ1,neg_neg,neg_neg] at h₀
    unfold G₁ W L
    rw [h₀,integral_oneRow_neg]
    have hEq (x : ℝ) : T (r h) (oneRow (-x))*Q q (oneRow u) (oneRow (-x))*
        grskComplexWhittakerIntegral (fun _ ↦ -(A+a)) (fun i ↦ -oneRow (-x) i) = F₁ h u x := by
      unfold F₁ Q
      rw [hTerminal,scalarBaxter_eq,grskComplexWhittakerIntegral_rankOne]
      simp only [oneRow,neg_neg,neg_mul]
      rw [mul_right_comm,← Complex.exp_add]
      congr 2
      ring
    change Complex.Gamma q*E₁ h*Complex.Gamma (A+a)*(∫ x : ℝ, T (r h) (oneRow (-x))*
      Q q (oneRow u) (oneRow (-x))*grskComplexWhittakerIntegral (fun _ ↦ -(A+a))
        (fun i ↦ -oneRow (-x) i)) = _
    simp_rw [hEq]
    unfold D₁
    ring
  have hR (h u : ℝ) : G₂ h (oneRow u) = D₂*E₂ h*(∫ y : ℝ, ∫ v : ℝ, ∫ z : ℝ, F₂ h u y v z) := by
    have hp : 2*b < p.re := by unfold p; rw [Complex.add_re,← haCast,Complex.ofReal_re]; linarith
    have h₀ := integral_whittakerRankThreeRightLeg p (show 0 < 2*b by positivity) (hr h)
      (show (0:ℝ) ≤ 1 by norm_num) hp (oneRow u)
    have hC₁ : p-a = C := by unfold p; ring
    have hC₂ : a-p = -C := by unfold p; ring
    rw [haCast,hC₁,hC₂] at h₀
    change (∫ x : X, T (r h) x*(∫ v : U, L a x v*H v)*L (-p) x (oneRow u)) =
      D₂*E₂ h*(∫ y : U, T (r h) y*Q (-a) (oneRow u) y*(∫ v : U, Q p v y*H v)) at h₀
    rw [show G₂ h (oneRow u) = _ from h₀,integral_oneRow_neg]
    have hV (y : ℝ) : (∫ v : U, Q p v (oneRow (-y))*H v) =
      ∫ v : ℝ, scalarBaxter p v (-y)*(∫ z : ℝ, scalarBaxter 0 v (-z)*Complex.exp (-a*(z:ℂ)-(exp z:ℂ))) := by
      rw [integral_oneRow]
      simp_rw [hInner,Q,scalarBaxter_eq]
    have hY (y : ℝ) : T (r h) (oneRow (-y))*Q (-a) (oneRow u) (oneRow (-y))*
        (∫ v : U, Q p v (oneRow (-y))*H v) = ∫ v : ℝ, ∫ z : ℝ, F₂ h u y v z := by
      rw [hV,hTerminal]
      unfold Q F₂
      rw [scalarBaxter_eq]
      simp_rw [mul_assoc,integral_const_mul]
    simp_rw [hY]
  have hK (h u x y v z : ℝ) : (Complex.exp (p*(h:ℂ))*E₁ h*E₂ h)*(F₁ h u x*F₂ h u y v z) =
      scalarLadderExpanded A B C a ((h,(y,(z,x))),(u,v)) := by
    have hWeight : Complex.exp (p*(h:ℂ))*E₁ h*E₂ h*
        Complex.exp ((A+a)*(x:ℂ)-((r h*exp x:ℝ):ℂ))*Complex.exp (-((r h*exp y:ℝ):ℂ))*
        Complex.exp (-a*(z:ℂ)-(exp z:ℂ)) = scalarLadderWeight A B C a h y z x := by
      unfold E₁ E₂ p q r scalarLadderWeight
      simp only [← Complex.exp_add]
      congr 1
      push_cast
      ring
    unfold scalarLadderExpanded F₁ F₂
    dsimp only
    rw [← hWeight]
    ring
  have hPoint (h u : ℝ) : Complex.exp (p*(h:ℂ))*G₁ h (oneRow u)*G₂ h (oneRow u) =
      (D₁*D₂)*(∫ x : ℝ, ∫ y : ℝ, ∫ v : ℝ, ∫ z : ℝ,
        scalarLadderExpanded A B C a ((h,(y,(z,x))),(u,v))) := by
    rw [hL,hR]
    simp_rw [← hK,mul_assoc,integral_const_mul,integral_mul_const]
    ring
  rw [whittakerMixedBoundaryRemainder_eq_commonRatePairing ell hb (by norm_num) hell]
  change (∫ h : ℝ, ∫ u : U, Complex.exp (p*(h:ℂ))*G₁ h u*G₂ h u) = _
  have hUInt (h : ℝ) : (∫ u : U, Complex.exp (p*(h:ℂ))*G₁ h u*G₂ h u) =
    ∫ u : ℝ, Complex.exp (p*(h:ℂ))*G₁ h (oneRow u)*G₂ h (oneRow u) := integral_oneRow _
  simp_rw [hUInt,hPoint,integral_const_mul]
  rw [integral_scalarLadderExpanded_eq hA hB hC ha]
  unfold D₁ D₂ q
  ring

/-- The raw mixed boundary evaluation into width three. -/
theorem whittakerMixedBoundaryRemainder_widthThree (ell : Fin 3 → ℂ)
    (hell : ∀ i, 0 < (ell i).re) {b : ℝ} (hb : 0 < b) :
    whittakerMixedBoundaryRemainder (n := 1) ell b 1 =
      Complex.Gamma (ell 2+2*(b:ℂ))^2*(∏ i : Fin 2, Complex.betaIntegral (ell i.castSucc+2*(b:ℂ)) (ell 2))*
        whittakerRightTrapezoidTransform (fun i : Fin 2 ↦ ell i.castSucc) (b:ℂ) 1 := by
  rw [whittakerMixedBoundaryRemainder_eq_widthThreeLadder ell hell hb]
  exact integral_whittakerRankThreeLadder_normalized ell hell hb

/-- The right-trapezoid transform at width three and unit boundary rate. -/
theorem whittakerRightTrapezoidTransform_widthThree (ell : Fin 3 → ℂ)
    (hell : ∀ i, 0 < (ell i).re) {b : ℝ} (hb : 0 < b) :
    let a := 2*(b:ℂ)
    whittakerRightTrapezoidTransform ell (b:ℂ) 1 =
      (∏ i : Fin 3, Complex.Gamma (ell i)^3*Complex.Gamma (ell i+a)^2)/
        (Complex.Gamma (ell 0+ell 1+a)*Complex.Gamma (ell 0+ell 2+a)*Complex.Gamma (ell 1+ell 2+a)) := by
  intro a
  have ha : 0 < a.re := by
    unfold a
    rw [show 2*(b:ℂ) = ((2*b:ℝ):ℂ) by push_cast; ring,Complex.ofReal_re]
    positivity
  have hPos (i : Fin 3) : 0 < (ell i+a).re := by rw [Complex.add_re]; exact add_pos (hell i) ha
  have hOld := whittakerRightTrapezoidTransform_widthTwo (fun i : Fin 2 ↦ ell i.castSucc)
    hb (show (0:ℝ) < 1 by norm_num) (fun i ↦ hell i.castSucc)
  have h0 : Fin.castSucc (0 : Fin 2) = (0 : Fin 3) := rfl
  have h1 : Fin.castSucc (1 : Fin 2) = (1 : Fin 3) := rfl
  rw [h0,h1] at hOld
  simp only [Real.log_one,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul] at hOld
  rw [whittakerRightTrapezoidTransform_eq_mixedBoundaryRemainder (n := 1) ell hb (by norm_num) hell,
    whittakerMixedBoundaryRemainder_widthThree ell hell hb,hOld]
  have hlast : Fin.last (1+1) = (2 : Fin 3) := rfl
  rw [hlast]
  simp only [Real.log_one,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one]
  rw [Fin.prod_univ_two (fun i : Fin (1+1) ↦ Complex.Gamma (ell i.castSucc)),Fin.prod_univ_two,Fin.prod_univ_three,h0,h1]
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (hPos 0) (hell 2),
    Complex.betaIntegral_eq_Gamma_mul_div _ _ (hPos 1) (hell 2),
    show ell 0+a+ell 2 = ell 0+ell 2+a by ring,
    show ell 1+a+ell 2 = ell 1+ell 2+a by ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- The equal-parameter Ishii–Stade pairing at width three and positive rate. -/
theorem whittakerOddBoundaryPairing_widthThree (ell : Fin 3 → ℂ)
    (hell : ∀ i, 0 < (ell i).re) {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    let a := 2*(b:ℂ)
    whittakerOddBoundaryPairing ell (b:ℂ) r =
      Complex.exp (-(∑ i, ell i)*(log r:ℂ)) *
        ((∏ i : Fin 3, Complex.Gamma (ell i)^3*Complex.Gamma (ell i+a)^3)/
          (Complex.Gamma (ell 0+ell 1+a)*Complex.Gamma (ell 0+ell 2+a)*Complex.Gamma (ell 1+ell 2+a))) := by
  intro a
  rw [whittakerOddBoundaryPairing_eq_unitRate ell _ hr,
    whittakerOddBoundaryPairing_eq_rightTransform_of_pos ell hb (by norm_num) hell,
    whittakerRightTrapezoidTransform_widthThree ell hell hb]
  rw [Fin.prod_univ_three (fun i : Fin (2+1) ↦ Complex.Gamma (ell i+2*(b:ℂ)))]
  simp only [Fin.prod_univ_three]
  unfold a
  ring

end HalfSpaceKPZ.Polymer
