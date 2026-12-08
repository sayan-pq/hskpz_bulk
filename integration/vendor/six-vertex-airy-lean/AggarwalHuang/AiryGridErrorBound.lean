import AggarwalHuang.AiryRankGrid
import AggarwalHuang.HermiteGapLimit

/-!
# Airy correlation bounds for an occupancy approximation

The first factorial moment controls upper exits. Summing second
factorial moments over the cells gives a quantity of order the grid
width because the Airy kernel has a right tail.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory SixVertexJams.Airy
open scoped ENNReal Topology

noncomputable section

def verticalRegion (T : Finset ℝ) (S : Set ℝ) : Set (T × ℝ) :=
  Prod.snd ⁻¹' S

theorem measurableSet_verticalRegion (T : Finset ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet (verticalRegion T S) := measurable_snd hS

private theorem verticalRegion_eq_univ_prod (T : Finset ℝ) (S : Set ℝ) :
    verticalRegion T S = (Set.univ : Set T) ×ˢ S := by
  ext z
  simp [verticalRegion]

private theorem diagonal_weight_vertical_integral (t : ℝ) {S : Set ℝ}
    (c : ℝ) :
    (∫ z in verticalRegion ({t} : Finset ℝ) S, Real.exp (-(2*c)*z.2)
      ∂finiteTimeIntensity ({t} : Finset ℝ)) =
      ∫ x in S, Real.exp (-(2*c)*x) := by
  rw [verticalRegion_eq_univ_prod]
  unfold finiteTimeIntensity
  suffices (∫ z in (Set.univ : Set ({t} : Finset ℝ)) ×ˢ S,
    (fun _ : ({t} : Finset ℝ) => (1:ℝ)) z.1 * Real.exp (-(2*c)*z.2)
      ∂Measure.count.prod volume) = _ by simpa only [one_mul] using this
  have h := setIntegral_prod_mul (μ := (Measure.count : Measure ({t} : Finset ℝ)))
    (ν := (volume : Measure ℝ)) (fun _ => (1:ℝ)) (fun x => Real.exp (-(2*c)*x)) Set.univ S
  have hUniv : (Set.univ : Set ({t} : Finset ℝ)) =
      {⟨t, Finset.mem_singleton_self t⟩} := by
    ext z
    simp only [mem_univ, mem_singleton_iff, true_iff]
    exact Subtype.ext (Finset.mem_singleton.mp z.property)
  have hCount : (Measure.count : Measure ({t} : Finset ℝ)).real Set.univ = 1 := by
    rw [hUniv, count_real_singleton]
  simpa [hCount] using h

private theorem correlationIntegral_vertical_bound (t : ℝ) {S : Set ℝ}
    {c K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ x y : ℝ, |extendedKernel t x t y| ≤ K*Real.exp (-c*(x+y)))
    (hI : IntegrableOn (fun x : ℝ => Real.exp (-(2*c)*x)) S) (k : ℕ) :
    |regionCorrelationIntegral ({t} : Finset ℝ) (verticalRegion ({t} : Finset ℝ) S) k| ≤
      (Real.sqrt k*K)^k * (∫ x in S, Real.exp (-(2*c)*x))^k := by
  let T : Finset ℝ := {t}
  let A := verticalRegion T S
  let I := (finiteTimeIntensity T).restrict A
  let μ := Measure.pi fun _ : Fin k => I
  haveI : SigmaFinite (finiteTimeIntensity T) := by unfold finiteTimeIntensity; infer_instance
  haveI : SigmaFinite I := inferInstanceAs (SigmaFinite ((finiteTimeIntensity T).restrict A))
  let w := fun z : T × ℝ => Real.exp (-(2*c)*z.2)
  have hW : Integrable w I := by
    change IntegrableOn w A (finiteTimeIntensity T)
    unfold A
    rw [verticalRegion_eq_univ_prod]
    change Integrable w ((Measure.count.prod volume).restrict ((Set.univ : Set T) ×ˢ S))
    rw [← Measure.prod_restrict,Measure.restrict_univ]
    exact hI.comp_snd _
  let g (z : Fin k → T × ℝ) := (Real.sqrt k*K)^k * ∏ i, w (z i)
  have hg : Integrable g μ := (Integrable.fintype_prod fun _ : Fin k => hW).const_mul _
  have hDom (z : Fin k → T × ℝ) : ‖correlationDensity T k z‖ ≤ g z := by
    rw [Real.norm_eq_abs]
    have hT (i : Fin k) : (z i).1.val = t := Finset.mem_singleton.mp (z i).1.property
    have hEach (i j : Fin k) :
        |extendedKernel (z i).1.val (z i).2 (z j).1.val (z j).2| ≤
          K*Real.exp (-c*(z i).2)*Real.exp (-c*(z j).2) := by
      rw [hT i,hT j]
      refine (hB _ _).trans_eq ?_
      rw [mul_assoc,← Real.exp_add]
      congr 2
      ring
    have hD := abs_det_le_of_product_bound
      (fun i j : Fin k => extendedKernel (z i).1.val (z i).2 (z j).1.val (z j).2)
      (fun i => Real.exp (-c*(z i).2)) (fun _ => Real.exp_pos _) hK hEach
    have hPow (i : Fin k) : Real.exp (-c*(z i).2)^2 = w (z i) := by
      rw [pow_two,← Real.exp_add]
      unfold w
      congr 1
      ring
    change |Matrix.det (fun i j =>
      extendedKernel (z i).1.val (z i).2 (z j).1.val (z j).2)| ≤ g z
    simpa only [g, hPow] using hD
  have hInt : Integrable (correlationDensity T k) μ :=
    hg.mono' (measurable_correlationDensity T k).aestronglyMeasurable (ae_of_all _ hDom)
  change |regionCorrelationIntegral T A k| ≤ _
  unfold regionCorrelationIntegral
  rw [Measure.restrict_pi_pi,← Real.norm_eq_abs]
  calc
    _ ≤ ∫ z, ‖correlationDensity T k z‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, g z ∂μ := integral_mono_ae hInt.norm hg (ae_of_all _ hDom)
    _ = _ := by
      unfold g μ
      rw [integral_const_mul,integral_fintype_prod_eq_pow,Fintype.card_fin]
      have hE : (∫ z, w z ∂I) = ∫ x in S, Real.exp (-(2*c)*x) :=
        diagonal_weight_vertical_integral t c
      rw [hE]

/-- The limiting first moment beyond the covered height tends to zero. -/
theorem tendsto_airyGridUpper_first_zero (t a : ℝ) :
    Tendsto (fun d : ℕ => regionCorrelationIntegral ({t} : Finset ℝ)
      (verticalRegion ({t} : Finset ℝ) (Ioi (a+((d:ℝ)+1)))) 1) atTop (𝓝 0) := by
  obtain ⟨c,K,hc,hK,hB⟩ := exists_extendedKernel_exp_bound t t
  have hc' : -(2*c) < 0 := by linarith
  have hBnd (d : ℕ) :
      |regionCorrelationIntegral ({t} : Finset ℝ)
        (verticalRegion ({t} : Finset ℝ) (Ioi (a+((d:ℝ)+1)))) 1| ≤
        (K/(2*c))*Real.exp (-(2*c)*(a+((d:ℝ)+1))) := by
    have h := correlationIntegral_vertical_bound t hK hB
      (integrableOn_exp_mul_Ioi hc' (a+((d:ℝ)+1))) 1
    rw [integral_exp_mul_Ioi hc'] at h
    refine h.trans_eq ?_
    simp only [Nat.cast_one,Real.sqrt_one,one_mul,pow_one]
    ring
  refine squeeze_zero_norm (fun d => by simpa only [Real.norm_eq_abs] using hBnd d) ?_
  have ht : Tendsto (fun d : ℕ => a+((d:ℝ)+1)) atTop atTop :=
    tendsto_atTop_add_const_left _ a (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def,mul_zero] using
    ((Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop hc' ht)).const_mul (K/(2*c)))

/-- The sum of the limiting second factorial moments in the grid
cells goes to zero with the grid width. -/
theorem tendsto_airyGridSecond_sum_zero (t a : ℝ) :
    Tendsto (fun d : ℕ => ∑ i : Fin (AiryCells.cellCount d), regionCorrelationIntegral
      ({t} : Finset ℝ) (verticalRegion ({t} : Finset ℝ) (AiryCells.cell a d i)) 2)
      atTop (𝓝 0) := by
  obtain ⟨c,K,hc,hK,hB⟩ := exists_extendedKernel_exp_bound t t
  have hc' : -(2*c) < 0 := by linarith
  let f : ℝ → ℝ := fun x => Real.exp (-(2*c)*x)
  let V := ∫ x in Ioi a, f x
  have hf : IntegrableOn f (Ioi a) := integrableOn_exp_mul_Ioi hc' _
  have hN (x : ℝ) : 0 ≤ f x := Real.exp_nonneg _
  have hV : 0 ≤ V := integral_nonneg hN
  let B := (Real.sqrt (2:ℝ)*K)^2
  let W := f a
  have hW : 0 ≤ W := hN _
  have hB₀ : 0 ≤ B := sq_nonneg _
  refine squeeze_zero_norm (a := fun d : ℕ => (B*W*AiryCells.cellWidth d)*V) ?_ ?_
  · intro d
    let C (i : Fin (AiryCells.cellCount d)) := AiryCells.cell a d i
    let v (i : Fin (AiryCells.cellCount d)) := ∫ x in C i, f x
    have hv (i : Fin (AiryCells.cellCount d)) : 0 ≤ v i := integral_nonneg hN
    have hI (i : Fin (AiryCells.cellCount d)) : IntegrableOn f (C i) :=
      hf.mono_set (AiryCells.cell_subset_halfLine a d i)
    have hFirst (i : Fin (AiryCells.cellCount d)) : v i ≤ W*AiryCells.cellWidth d := by
      have hConst : IntegrableOn (fun _ : ℝ => W) (C i) := integrableOn_const (by
        rw [show (volume : Measure ℝ) (C i) = ENNReal.ofReal (AiryCells.cellWidth d)
          from AiryCells.cell_volume a d i]
        exact ENNReal.ofReal_ne_top)
      calc
        _ ≤ ∫ x in C i, W := setIntegral_mono_on (hI i) hConst
          (AiryCells.measurableSet_cell a d i) (fun _ hx => Real.exp_le_exp.mpr
            (mul_le_mul_of_nonpos_left (AiryCells.cell_subset_halfLine a d i hx).le hc'.le))
        _ = _ := by rw [setIntegral_const,smul_eq_mul,show (volume : Measure ℝ).real (C i) =
          AiryCells.cellWidth d from AiryCells.cell_measureReal a d i,mul_comm]
    have hUnion : (∑ i, v i) ≤ V := by
      have hS : (⋃ i ∈ (Finset.univ : Finset (Fin (AiryCells.cellCount d))), C i) ⊆ Ioi a := by
        simp only [Finset.mem_univ,iUnion_true,Set.iUnion_subset_iff]
        exact AiryCells.cell_subset_halfLine a d
      rw [← integral_biUnion_finset Finset.univ
        (fun i _ => AiryCells.measurableSet_cell a d i)
        (fun i _ j _ h => AiryCells.pairwise_disjoint_cells a d h)
        (fun i _ => hI i)]
      exact setIntegral_mono_set hf (ae_of_all _ hN) (ae_of_all _ fun _ h => hS h)
    have hEach (i : Fin (AiryCells.cellCount d)) :
        |regionCorrelationIntegral ({t} : Finset ℝ) (verticalRegion ({t} : Finset ℝ) (C i)) 2| ≤
          B*(W*AiryCells.cellWidth d*v i) := by
      refine (correlationIntegral_vertical_bound t hK hB
        (hI i) 2).trans ?_
      apply mul_le_mul_of_nonneg_left _ hB₀
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hFirst i) (hv i)
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun i _ => hEach i)).trans ?_)
    simp_rw [← mul_assoc]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hUnion
      (mul_nonneg (mul_nonneg hB₀ hW) (AiryCells.cellWidth_pos d).le)
  · simpa only [mul_zero,zero_mul] using ((AiryCells.cellWidth_tendsto.const_mul (B*W)).mul_const V)

end

end AggarwalHuang
