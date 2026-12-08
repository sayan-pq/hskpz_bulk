import AggarwalHuang.DysonSmoothArcReversal
import AggarwalHuang.TwoParameterJacobian

namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

 theorem image_Icc_affine_reverse (a b : ℝ) :
    (fun q : ℝ => a+b-q) '' Icc a b=Icc a b := by
  ext q
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact ⟨by linarith only [hr.2],by linarith only [hr.1]⟩
  · intro hq
    exact ⟨a+b-q,⟨by linarith only [hq.2],by linarith only [hq.1]⟩,by ring⟩

theorem integrableOn_pair_affine_reverse_iff (a b c d : ℝ) (F : ℝ×ℝ → ℂ) :
    IntegrableOn F (Icc a b ×ˢ Icc c d) (volume.prod volume) ↔
      IntegrableOn (fun p : ℝ×ℝ => F (a+b-p.1,c+d-p.2))
        (Icc a b ×ˢ Icc c d) (volume.prod volume) := by
  have h := integrableOn_twoParameter_image_iff (S₁:=Icc a b) (S₂:=Icc c d) (fun q : ℝ => a+b-q) (fun r : ℝ => c+d-r)
    (fun _ => (-1:ℝ)) (fun _ => (-1:ℝ)) measurableSet_Icc measurableSet_Icc
    (fun q _ => by simpa only [id_eq,zero_sub] using (hasDerivAt_const q (a+b)).sub (hasDerivAt_id q))
    (fun q _ => by simpa only [id_eq,zero_sub] using (hasDerivAt_const q (c+d)).sub (hasDerivAt_id q))
    (fun _ _ _ _ h => by linarith only [h]) (fun _ _ _ _ h => by linarith only [h]) F
  simpa only [image_Icc_affine_reverse,twoParameterMap,Prod.map_apply,neg_mul_neg,one_mul,abs_one,one_smul] using h

theorem DysonContourArc.integrable_reversed_product_iff
    {a b c d : ℝ} (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hUV : ContinuousOn U.velocity (Icc a b)) (hUD : ∀ q ∈ Icc a b,HasDerivAt U.path (U.velocity q) q)
    (hVV : ContinuousOn V.velocity (Icc c d)) (hVD : ∀ r ∈ Icc c d,HasDerivAt V.path (V.velocity r) r)
    (K : ℂ → ℂ → ℂ) :
    Integrable (dysonNativeProductKernel (U.reversed hab hUV hUD) (V.reversed hcd hVV hVD) K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) ↔
    Integrable (dysonNativeProductKernel U V K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
  have hSet : (Ioc a b ×ˢ Ioc c d)=ᵐ[(volume : Measure ℝ).prod volume] (Icc a b ×ˢ Icc c d) :=
    Measure.set_prod_ae_eq Ioc_ae_eq_Icc Ioc_ae_eq_Icc
  have hOrig := integrableOn_pair_affine_reverse_iff a b c d (dysonNativeProductKernel U V K)
  have hRev : (fun p : ℝ×ℝ => dysonNativeProductKernel U V K (a+b-p.1,c+d-p.2))=
      dysonNativeProductKernel (U.reversed hab hUV hUD) (V.reversed hcd hVV hVD) K := by
    funext p
    dsimp only [dysonNativeProductKernel]
    rw [U.reversed_path,V.reversed_path,U.reversed_velocity,V.reversed_velocity]
    ring
  rw [hRev] at hOrig
  simpa only [Measure.prod_restrict,Measure.restrict_congr_set hSet,IntegrableOn] using hOrig.symm

end
end AggarwalHuang
