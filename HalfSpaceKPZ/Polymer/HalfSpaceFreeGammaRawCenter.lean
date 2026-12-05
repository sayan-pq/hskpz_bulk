module

public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaSoftOrder
public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaReversal

/-! # Parity centering of the free bridge from the Gibbs comparison -/

noncomputable section

public section

open MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The parity correction converts raw Gibbs heights into positions of the
centered alternating walk. The common shift may depend on the mesh. -/
@[expose] def zigzagCenterPositions (θ c : ℝ) (m : ℕ) (z : Fin m → ℝ) : Fin m → ℝ :=
  z + fun j ↦ c-(if (j.val+1)%2=0 then 0 else Real.log θ)

theorem measurePreserving_zigzagCenterPositions (θ c : ℝ) (m : ℕ) :
    MeasurePreserving (zigzagCenterPositions θ c m) volume volume :=
  measurePreserving_add_right volume _

theorem zigzagCenterPositions_apply (θ c : ℝ) (m : ℕ) (z : Fin m → ℝ) (j : Fin m) :
    zigzagCenterPositions θ c m z j = z j+c-(if (j.val+1)%2=0 then 0 else Real.log θ) := by
  unfold zigzagCenterPositions
  rw [Pi.add_apply]
  ring

private theorem freeGammaBridgeVertices_zigzagCenterPositions (θ a b c : ℝ) (m : ℕ)
    (hm : (m+1)%2=0) (z : Fin m → ℝ) (j : Fin (m+2)) :
    freeGammaBridgeVertices (a+c) (b+c) (zigzagCenterPositions θ c m z) j =
      zigzagPinnedHeights a b m z j.val+c-(if j.val%2=0 then 0 else Real.log θ) := by
  refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [freeGammaBridgeVertices,zigzagPinnedHeights_zero]
  refine Fin.lastCases ?_ (fun k ↦ ?_) j'
  · simp [freeGammaBridgeVertices,zigzagPinnedHeights_last,hm]
  · rw [←Fin.castSucc_succ,freeGammaBridgeVertices_castSucc]
    simp only [Fin.cons_succ,Fin.val_castSucc,Fin.val_succ,zigzagPinnedHeights_at]
    exact zigzagCenterPositions_apply θ c m z k

private theorem measurable_freeGammaBridgeVertex {m : ℕ} (a b : ℝ) (j : Fin (m+2)) :
    Measurable (fun z : Fin m → ℝ ↦ freeGammaBridgeVertices a b z j) := by
  refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [freeGammaBridgeVertices]
  refine Fin.lastCases ?_ (fun k ↦ ?_) j'
  · simp [freeGammaBridgeVertices]
  · simpa [freeGammaBridgeVertices] using (measurable_pi_apply k : Measurable (fun z : Fin m → ℝ ↦ z k))

/-- A raw fixed-endpoint free bridge on an even-to-even interval is exactly
the normalized centered free gamma bridge after parity correction. -/
theorem map_zigzagCenterPositions_zigzagPinnedPrefixLaw {θ : ℝ} (hθ : 0 < θ)
    (a b c : ℝ) (i m : ℕ) (hi : i%2=0) (hm : (m+1)%2=0) :
    (zigzagPinnedPrefixLaw θ a b i m 0).map (zigzagCenterPositions θ c m) =
      pinnedFreeGammaPositionLaw θ m true (a+c) (b+c)
        (ENNReal.ofReal (freeLogGammaBlockDensity θ ((m+1)/2) ((m+1)%2!=0) true (b-a))) := by
  let Z := zigzagEndpointMass θ b m i a
  let U (z : Fin m → ℝ) := ∏ j : Fin (m+1), centeredFreeLogGammaStepDensity θ
    (freeLogGammaOrientation true j.val)
    (freeGammaBridgeVertices (a+c) (b+c) z j.succ-freeGammaBridgeVertices (a+c) (b+c) z j.castSucc)
  have hZ : 0 < Z := (zigzagEndpointMass_bounds hθ b m i a).1
  have hU : Measurable U :=
    Finset.measurable_fun_prod _ fun j _ ↦ (measurable_centeredFreeLogGammaStepDensity _ _).comp
      ((measurable_freeGammaBridgeVertex _ _ _).sub (measurable_freeGammaBridgeVertex _ _ _))
  have hDensity (z : Fin m → ℝ) :
      zigzagPinnedEdgeDensity θ a b i m z = U (zigzagCenterPositions θ c m z) := by
    calc
      _ = zigzagLogGammaEdgeProduct θ (m+1) (fun j ↦ zigzagPinnedHeights a b m z j+c) := by
        unfold zigzagPinnedEdgeDensity zigzagLogGammaEdgeProduct zigzagIncrement
        apply Finset.prod_congr rfl
        intro j _
        have hsign : zigzagSign (i+j) = zigzagSign j := by
          simp [zigzagSign,Nat.add_mod i j 2,hi]
        rw [hsign]
        congr 2
        ring
      _ = _ := by
        rw [zigzagLogGammaEdgeProduct_eq_centered hθ]
        unfold U
        simp_rw [freeGammaBridgeVertices_zigzagCenterPositions θ a b c m hm,Fin.val_succ,Fin.val_castSucc]
        exact (Fin.prod_univ_eq_prod_range (fun j ↦ centeredFreeLogGammaStepDensity θ (freeLogGammaOrientation true j)
          ((zigzagPinnedHeights a b m z (j+1)+c-(if (j+1)%2=0 then 0 else Real.log θ))-
          (zigzagPinnedHeights a b m z j+c-(if j%2=0 then 0 else Real.log θ)))) (m+1)).symm
  have hMap := measurePreserving_zigzagCenterPositions θ c m
  have hRaw : zigzagPinnedPrefixLaw θ a b i m 0 =
      volume.withDensity ((fun z ↦ U z/ENNReal.ofReal Z) ∘ zigzagCenterPositions θ c m) := by
    unfold zigzagPinnedPrefixLaw
    congr 1
    funext z
    rw [Nat.add_zero,ENNReal.ofReal_div_of_pos hZ,←zigzagPinnedEdgeDensity_eq hθ,hDensity]
    rfl
  have hMapLaw : (zigzagPinnedPrefixLaw θ a b i m 0).map (zigzagCenterPositions θ c m) =
      volume.withDensity (fun z ↦ U z/ENNReal.ofReal Z) := by
    rw [hRaw]
    exact map_withDensity_of_comp hMap _ (hU.div_const _)
  have hMass : (∫⁻ z, U z)/ENNReal.ofReal Z = 1 := by
    have hProb := (zigzagPinnedPrefixLaw_probability_and_association hθ a b i m 0).1
    have h := congrArg (fun μ : Measure (Fin m → ℝ) ↦ μ univ) hMapLaw
    rw [Measure.map_apply hMap.measurable MeasurableSet.univ,preimage_univ,hProb.measure_univ,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
    simpa only [div_eq_mul_inv,lintegral_mul_const _ hU] using h.symm
  have hZeq : (∫⁻ z,U z) = ENNReal.ofReal Z := by
    calc
      _ = ((∫⁻ z,U z)/ENNReal.ofReal Z)*ENNReal.ofReal Z :=
        (ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hZ).ne' ENNReal.ofReal_ne_top).symm
      _ = _ := by rw [hMass,one_mul]
  have hBlock := pinnedFreeGammaPositionLaw_univ_one hθ (show 0 < m by omega) true (a+c) (b+c)
  rw [pinnedFreeGammaPositionLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hBlock
  simp only [div_one,show (b+c)-(a+c)=b-a by ring] at hBlock
  change (∫⁻ z,U z) = _ at hBlock
  rw [hMapLaw,pinnedFreeGammaPositionLaw,←hBlock,hZeq]

end HalfSpaceKPZ.Polymer
