module

public import HalfSpaceKPZ.Polymer.FullStationaryRecenteringLaw
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! # Full-line Brownian stationarity of the stochastic heat equation -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The stationary Robin output profile seen from an interior point has the
two-sided Brownian law on every finite list within the translated half-line. -/
theorem map_shiftedStationarySHE_logProfile_eq_twoSidedBrownian
    {I : Type*} [Fintype I] {α t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel)) (u : ℝ≥0) (y : I → ℝ)
    (hy : ∀ i, 0 ≤ (u:ℝ)+y i) :
    (brownianPathPairLaw.prod whiteNoiseLaw).map (fun z i =>
      log (shiftedStationarySHEPartition ht R u (y i) z) -
        log (shiftedStationarySHEPartition ht R u 0 z)) =
      brownianPathPairLaw.map (fun p i => twoSidedBrownianPath p (y i)+α*y i) := by
  let J := Unit ⊕ I
  let w : J → ℝ := Sum.elim (fun _ => 0) y
  let q (j : J) := ((u:ℝ)+w j).toNNReal
  have hw (j : J) : 0 ≤ (u:ℝ)+w j := by
    cases j with
    | inl j => simp [w]
    | inr j => exact hy j
  let E := C(ℝ≥0,ℝ) × (NoiseTests → ℝ)
  let μ := brownianPathLaw.prod whiteNoiseLaw
  let ν := brownianPathPairLaw.prod whiteNoiseLaw
  let f (z : BrownianPathPair × (NoiseTests → ℝ)) (j : J) :=
    shiftedStationarySHEPartition ht R u (w j) z
  let P (q : ℝ≥0) (z : E) := stationarySHEPartition ht R q z
  let c (z : E) := exp (-(z.1 u+α*(u:ℝ)))
  let F (z : E) (j : J) := c z*P (q j) z
  let L (v : J → ℝ) (i : I) := log (v (.inr i))-log (v (.inl ()))
  let H (z : E) (i : I) := log (P (q (.inr i)) z)-log (P u z)
  have mL : Measurable L := Measurable.of_eval fun i =>
    (measurable_pi_apply _).log.sub (measurable_pi_apply _).log
  have mP (q : ℝ≥0) : Measurable (P q) :=
    (measurable_stationarySHEPartition ht R mR).comp (measurable_const.prodMk measurable_id)
  have mF : Measurable F := Measurable.of_eval fun j =>
    (((ContinuousMap.measurable_eval u).comp measurable_fst).add_const _).neg.exp.mul (mP (q j))
  have mf : Measurable f := Measurable.of_eval fun j => measurable_shiftedStationarySHEPartition ht R mR u (w j)
  have hMass : ν.map f = μ.map F := map_shiftedStationarySHEPartition_eq_recentered_robin ht R mR u w hw
  have hLog := congrArg (Measure.map L) hMass
  rw [Measure.map_map mL mf,Measure.map_map mL mF] at hLog
  have hF : L ∘ F =ᵐ[μ] H := by
    filter_upwards [ae_all_iff.mpr (fun j : J => ae_stationarySHEPartition_pos ht R mR (q j))]
      with z hz
    funext i
    have hc : 0 < c z := exp_pos _
    have he : q (.inl ()) = u := by simp [q,w]
    change log (c z*P (q (.inr i)) z)-log (c z*P (q (.inl ())) z) =
      log (P (q (.inr i)) z)-log (P u z)
    rw [log_mul hc.ne' (hz _).ne',log_mul hc.ne' (hz _).ne',he]
    ring
  rw [Measure.map_congr hF] at hLog
  let Q (z : E) : WithLp 2 (J → ℝ) := WithLp.toLp 2 (fun j => log (P (q j) z)-log (P 0 z))
  let b (p : C(ℝ≥0,ℝ)) : WithLp 2 (J → ℝ) := WithLp.toLp 2 (fun j => p (q j)+α*(q j:ℝ))
  let M (v : WithLp 2 (J → ℝ)) (i : I) := v.ofLp (.inr i)-v.ofLp (.inl ())
  have mQ : Measurable Q := (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp
    (Measurable.of_eval fun j => (mP (q j)).log.sub (mP 0).log)
  have mb : Measurable b := (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp
    (Measurable.of_eval fun j => (ContinuousMap.measurable_eval (Y := ℝ) (q j)).add_const _)
  have mM : Measurable M := Measurable.of_eval fun i =>
    (PiLp.continuous_apply 2 (fun _ : J => ℝ) (.inr i)).measurable.sub
      (PiLp.continuous_apply 2 (fun _ : J => ℝ) (.inl ())).measurable
  have hQ : μ.map Q = brownianPathLaw.map b :=
    map_stationarySHE_logProfile_fdd α ht R mR
      (R.ae_continuous_and_holder.mono fun _ h => h.1) q
  have hB := congrArg (Measure.map M) hQ
  rw [Measure.map_map mM mQ,Measure.map_map mM mb] at hB
  have hM : M ∘ Q = H := by
    funext z i
    have he : q (.inl ()) = u := by simp [q,w]
    change (log (P (q (.inr i)) z)-log (P 0 z))-(log (P (q (.inl ())) z)-log (P 0 z)) = _
    unfold H
    rw [he]
    ring
  rw [hM] at hB
  let A (p : C(ℝ≥0,ℝ)) := twoSidedBrownianPath (shiftedBrownianPath u p,backwardRecenteringPath u p)
  let B (p : BrownianPathPair) := twoSidedBrownianPath (Prod.map id (stoppedBrownianPath u) p)
  let v (p : C(ℝ,ℝ)) i := p (y i)+α*y i
  have mA : Measurable A := measurable_twoSidedBrownianPath.comp
    ((measurable_shiftedBrownianPath u).prodMk (measurable_backwardRecenteringPath u))
  have mB : Measurable B := measurable_twoSidedBrownianPath.comp
    (measurable_id.prodMap (measurable_stoppedBrownianPath u))
  have mv : Measurable v := Measurable.of_eval fun i => (ContinuousMap.measurable_eval _).add_const _
  have hA : M ∘ b = v ∘ A := by
    funext p i
    have he : q (.inl ()) = u := by simp [q,w]
    have hx : -(u:ℝ) ≤ y i := by linarith [hy i]
    change p (q (.inr i))+α*(q (.inr i):ℝ) -
      (p (q (.inl ()) )+α*(q (.inl ()):ℝ)) = A p (y i)+α*y i
    unfold A
    rw [he,twoSidedBrownianPath_interior_branches_apply u p hx]
    simp only [q,w,Sum.elim_inr,Real.coe_toNNReal _ (hy i)]
    ring
  have hStop : v ∘ B = fun p i => twoSidedBrownianPath p (y i)+α*y i := by
    funext p i
    change B p (y i)+α*y i = _
    unfold B
    rw [twoSidedBrownianPath_stopped_apply u p (show -(u:ℝ) ≤ y i by linarith [hy i])]
  have hLaw : brownianPathLaw.map A = brownianPathPairLaw.map B := map_BrownianPath_interior_recentered u
  have h' := congrArg (Measure.map v) hLaw
  rw [Measure.map_map mv mA,Measure.map_map mv mB,hStop] at h'
  rw [hA] at hB
  exact hLog.trans (hB.trans h')

/-- On every finite set of spatial endpoints, the full-space SHE started
from an independent two-sided Brownian profile with drift has the same
Brownian law for its output log profile recentered at zero. -/
theorem map_twoSidedStationarySHE_logProfile_fdd
    {I : Type*} [Fintype I] {α t : ℝ} (ht : 0 < t)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mF : Measurable (Function.uncurry F.kernel))
    (mR : Measurable (Function.uncurry R.kernel)) (y : I → ℝ) :
    (brownianPathPairLaw.prod whiteNoiseLaw).map (fun z i =>
      log (twoSidedStationarySHEPartition ht F α (y i) z) -
        log (twoSidedStationarySHEPartition ht F α 0 z)) =
      brownianPathPairLaw.map (fun p i => twoSidedBrownianPath p (y i)+α*y i) := by
  classical
  let J := Unit ⊕ I
  let w : J → ℝ := Sum.elim (fun _ => 0) y
  let μ := brownianPathPairLaw.prod whiteNoiseLaw
  let X (n : ℕ) (z : BrownianPathPair × (NoiseTests → ℝ)) (j : J) :=
    shiftedStationarySHEPartition ht R n (w j) z
  let Z (z : BrownianPathPair × (NoiseTests → ℝ)) (j : J) :=
    twoSidedStationarySHEPartition ht F α (w j) z
  have mX (n : ℕ) : Measurable (X n) :=
    Measurable.of_eval fun j => measurable_shiftedStationarySHEPartition ht R mR n (w j)
  have mZ : Measurable Z :=
    Measurable.of_eval fun j => measurable_twoSidedStationarySHEPartition ht F mF α (w j)
  have hCoord (j : J) := integrable_and_tendsto_mean_abs_shiftedStationarySHEPartition_sub_full_zero
    ht D F R mF mR (w j)
  have hCoordInt (j : J) (n : ℕ) : Integrable (fun z => X n z j-Z z j) μ :=
    (hCoord j).1 n
  have hCoordLim (j : J) :
      Tendsto (fun n => ∫ z, ‖X n z j-Z z j‖ ∂μ) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs,Function.comp_def,X,Z,μ] using
      ((hCoord j).2.comp tendsto_natCast_atTop_atTop)
  let B (n : ℕ) (z : BrownianPathPair × (NoiseTests → ℝ)) :=
    ∑ j : J, ‖X n z j-Z z j‖
  have hB (n : ℕ) : Integrable (B n) μ := by
    exact integrable_finsetSum _ fun j _ => (hCoordInt j n).norm
  have hBound (n : ℕ) (z : BrownianPathPair × (NoiseTests → ℝ)) :
      ‖(X n-Z) z‖ ≤ B n z := by
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun j _ => norm_nonneg _))).2 ?_
    intro j
    exact Finset.single_le_sum (fun i _ => norm_nonneg (X n z i-Z z i)) (Finset.mem_univ j)
  have hInt (n : ℕ) : Integrable (X n-Z) μ :=
    (hB n).mono' ((mX n).sub mZ).aestronglyMeasurable
      (.of_forall (hBound n))
  have hMean : Tendsto (fun n => ∫ z, ‖(X n-Z) z‖ ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => integral_nonneg (fun _ => norm_nonneg _))
      (fun n => integral_mono (hInt n).norm (hB n) (hBound n))
    have he (n : ℕ) : (∫ z, B n z ∂μ) = ∑ j : J, ∫ z, ‖X n z j-Z z j‖ ∂μ :=
      integral_finsetSum _ fun j _ => (hCoordInt j n).norm
    simp_rw [he]
    simpa only [Finset.sum_const_zero] using (tendsto_finsetSum Finset.univ fun j _ => hCoordLim j)
  have hProb : TendstoInMeasure μ X atTop Z := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    have he (n : ℕ) : eLpNorm (X n-Z) 1 μ = ENNReal.ofReal (∫ z, ‖(X n-Z) z‖ ∂μ) := by
      rw [eLpNorm_one_eq_lintegral_eNorm (hInt n).aestronglyMeasurable,
        ofReal_integral_norm_eq_lintegral_eNorm (hInt n)]
    simp_rw [he]
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using ENNReal.continuous_ofReal.tendsto 0 |>.comp hMean
  let L (v : J → ℝ) (i : I) := log (v (.inr i))-log (v (.inl ()))
  have mL : Measurable L := Measurable.of_eval fun i =>
    (measurable_pi_apply _).log.sub (measurable_pi_apply _).log
  have hL : ∀ᵐ z ∂μ, ContinuousAt L (Z z) := by
    filter_upwards [ae_all_iff.mpr (fun j : J => ae_twoSidedStationarySHEPartition_pos ht F mF α (w j))]
      with z hz
    apply continuousAt_pi.mpr
    intro i
    have h (j : J) : ContinuousAt (fun v : J → ℝ => log (v j)) (Z z) :=
      ContinuousAt.comp (f := fun v : J → ℝ => v j) (continuousAt_log (hz j).ne')
        (continuous_apply j).continuousAt
    exact (h (.inr i)).sub (h (.inl ()))
  have hFull := tendstoInDistribution_comp_of_ae_continuousAt
    (hProb.tendstoInDistribution (fun n => (mX n).aemeasurable)) mL hL
  let H (p : BrownianPathPair) i := twoSidedBrownianPath p (y i)+α*y i
  have mH : Measurable H := Measurable.of_eval fun i =>
    ((ContinuousMap.measurable_eval _).comp measurable_twoSidedBrownianPath).add_const _
  have hPos : ∀ᶠ n : ℕ in atTop, ∀ i, 0 ≤ (n:ℝ)+y i := by
    apply Filter.eventually_all.mpr
    intro i
    exact (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-y i))).mono
      fun n hn => by linarith
  have hBrownian : TendstoInDistribution (fun n => L ∘ X n) atTop H
      (fun _ => μ) brownianPathPairLaw := by
    refine ⟨fun n => (mL.comp (mX n)).aemeasurable,mH.aemeasurable,?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [hPos] with n hn
    apply Subtype.ext
    change brownianPathPairLaw.map H = μ.map (L ∘ X n)
    exact map_shiftedStationarySHE_logProfile_eq_twoSidedBrownian ht R mR
      (n : ℝ≥0) y (fun i => by exact_mod_cast hn i) |>.symm
  exact tendstoInDistribution_unique (fun n => L ∘ X n) hFull hBrownian

end HalfSpaceKPZ.Polymer
