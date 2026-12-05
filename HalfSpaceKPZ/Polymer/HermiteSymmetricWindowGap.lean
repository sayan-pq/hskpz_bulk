module

public import HalfSpaceKPZ.Polymer.CompactChainFredholm
public import HalfSpaceKPZ.Polymer.HermiteAiryApproximation
public import HalfSpaceKPZ.Polymer.HermiteOUCompactGaps

/-! # Compact-window Fredholm determinants for the actual OU maxima law -/

noncomputable section

public section

open Filter MeasureTheory Set Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The Fredholm gap of the finite Hermite chain on a symmetric spatial window. -/
@[expose] def hermiteSymmetricWindowGap (n k : ℕ) (r : ℕ → Ioo (0:ℝ) 1) (B : ℕ → ℝ)
    (m : ℕ) : ℝ :=
  let C := Icc (-(m:ℝ)) (m:ℝ)
  let G (i : Fin n) := gaussianHermiteFunction i.val
  gramFredholmDet
    ((compactLabelledMeasure k C).restrict (labelledSpatialGap (fun j ↦ Iic (B j))))
    (compactLabelledKernel k C (ouMehlerPropagator r) G G)

/-- The compact-window Fredholm determinant equals the actual lower-cut
scalar pairing divided by the full-window pairing once the top of the
window contains all prescribed thresholds. -/
theorem eventually_hermiteSymmetricWindowGap_eq_pairing (n k : ℕ) (r : ℕ → Ioo (0:ℝ) 1) (B : ℕ → ℝ) :
    ∀ᶠ m : ℕ in atTop, hermiteSymmetricWindowGap n k r B m =
      (hermiteCompactPairing n k r (fun j ↦ Icc (-(m:ℝ)) (min (B j) (m:ℝ)))).det /
        (hermiteCompactPairing n k r (fun _ ↦ Icc (-(m:ℝ)) (m:ℝ))).det := by
  filter_upwards [eventually_det_hermiteCompactPairing_symmetric_cut_pos n k r] with m hm
  have hS (j : ℕ) : Iic (B j) ∩ Icc (-(m:ℝ)) (m:ℝ) = Icc (-(m:ℝ)) (min (B j) (m:ℝ)) := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
    tauto
  have hm₀ : (0:ℝ) ≤ m := by positivity
  have hCne : (Icc (-(m:ℝ)) (m:ℝ)).Nonempty := ⟨0,neg_nonpos.mpr hm₀,hm₀⟩
  unfold hermiteSymmetricWindowGap
  rw [gramFredholmDet_compactLabelledKernel k isCompact_Icc
    hCne _ (fun _ ↦ measurableSet_Iic)
    (ouMehlerPropagator r) (fun j ↦ continuous_symmetricMehlerKernel (-Real.log (r j)))
    _ _ (fun _ ↦ continuous_gaussianHermiteFunction _) (fun _ ↦ continuous_gaussianHermiteFunction _) hm.ne']
  simp only [hermiteCompactPairing, hS]

/-- For fixed rank, the compact Fredholm gaps converge to the actual
finite-dimensional scaled OU maxima probability. -/
theorem tendsto_hermiteSymmetricWindowGap_maxima {k : ℕ} (n : ℕ)
    (t : Fin (k+1) → ℝ) (ht : StrictMono t) (b : Fin (k+1) → ℝ) :
    Tendsto (hermiteSymmetricWindowGap (n+1) k (hermiteSoftEdgeCorrelations n t ht)
      (fun j ↦ if hj : j < k+1 then hermiteSoftEdgePosition (n+1) (b ⟨j,hj⟩) else 0)) atTop
      (𝓝 ((hermiteSoftEdgeMaximaLaw n t ht).real (Iic b))) := by
  let r := hermiteSoftEdgeCorrelations n t ht
  let B (j : ℕ) := if hj : j < k+1 then hermiteSoftEdgePosition (n+1) (b ⟨j,hj⟩) else 0
  let Z := ∏ j : Fin k, ∏ i : Fin (n+1), (r j.val : ℝ)^i.val
  have hZ : 0 < Z := Finset.prod_pos fun j _ ↦ Finset.prod_pos fun i _ ↦ pow_pos (r j.val).property.1 _
  let Shift : ℝ := 2*√((n+1:ℕ):ℝ)
  let δ := hermiteSoftEdgeSpatialMesh (n+1)
  have hδ : 0 < δ := by unfold δ hermiteSoftEdgeSpatialMesh; positivity
  have h := tendsto_hermiteCompactPairing_noncollidingOUMaximaLaw n k r B Shift δ⁻¹ (inv_pos.mpr hδ)
  have hb : (fun j : Fin (k+1) ↦ δ⁻¹*(B j.val-Shift)) = b := by
    funext j
    have hj := j.isLt
    simp only [B, hj, ↓reduceDIte, hermiteSoftEdgePosition]
    change δ⁻¹*((Shift+δ*b j)-Shift) = _
    rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]
  rw [hb] at h
  change Tendsto _ atTop (𝓝 ((hermiteSoftEdgeMaximaLaw n t ht).real (Iic b))) at h
  have hQ := (h.mul_const Z).div (tendsto_det_hermiteCompactPairing_symmetric_cut (n+1) k r) hZ.ne'
  have hJ : ∀ᶠ m : ℕ in atTop, ∀ j, B j ≤ (m:ℝ) := by
    obtain ⟨L,hL⟩ := Finite.bddAbove_range (fun j : Fin (k+1) ↦ B j.val)
    obtain ⟨p,hp⟩ := exists_nat_ge (max L 0)
    filter_upwards [eventually_ge_atTop p] with m hm j
    by_cases hj : j < k+1
    · exact ((hL (mem_range_self ⟨j,hj⟩)).trans ((le_max_left _ _).trans hp)).trans (Nat.cast_le.mpr hm)
    · simp only [B,dite_eq_right hj]
      positivity
  have hR : Tendsto (fun m : ℕ ↦
      (hermiteCompactPairing (n+1) k r (fun j ↦ Icc (-(m:ℝ)) (B j))).det /
        (hermiteCompactPairing (n+1) k r (fun _ ↦ Icc (-(m:ℝ)) (m:ℝ))).det)
      atTop (𝓝 ((hermiteSoftEdgeMaximaLaw n t ht).real (Iic b))) := by
    change Tendsto (fun m : ℕ ↦
      (((hermiteCompactPairing (n+1) k r (fun j ↦ Icc (-(m:ℝ)) (B j))).det / Z) * Z) /
        (hermiteCompactPairing (n+1) k r (fun _ ↦ Icc (-(m:ℝ)) (m:ℝ))).det)
      atTop (𝓝 ((hermiteSoftEdgeMaximaLaw n t ht).real (Iic b) * Z / Z)) at hQ
    simpa only [div_mul_cancel₀ _ hZ.ne',mul_div_cancel_right₀ _ hZ.ne'] using hQ
  refine hR.congr' ?_
  filter_upwards [eventually_hermiteSymmetricWindowGap_eq_pairing (n+1) k r B,hJ] with m hm hB
  change _ = hermiteSymmetricWindowGap (n+1) k r B m
  rw [hm]
  simp only [min_eq_left (hB _)]

/-- The final cutoff removal identifies compact-window gaps with the
unbounded, scaled extended Hermite Fredholm determinant. -/
@[expose] def HermiteSymmetricWindowGapFredholmLimit {k : ℕ} (t : Fin (k+1) → ℝ) (ht : StrictMono t) : Prop :=
  ∀ b, ∀ᶠ n in atTop,
    Tendsto (hermiteSymmetricWindowGap (n+1) k (hermiteSoftEdgeCorrelations n t ht)
      (fun j ↦ if hj : j < k+1 then hermiteSoftEdgePosition (n+1) (b ⟨j,hj⟩) else 0)) atTop
      (𝓝 (gramFredholmDet (extendedAiryGapRegion b) (hermiteSoftEdgeKernel n t)))

/-- Only cutoff removal is needed to finish the finite-dimensional
multitime Hermite Fredholm identity. -/
theorem hermiteMultitimeGapIdentity_of_symmetricWindowGapFredholmLimit {k : ℕ}
    (t : Fin (k+1) → ℝ) (ht : StrictMono t) (h : HermiteSymmetricWindowGapFredholmLimit t ht) :
    HermiteMultitimeGapIdentity t ht := by
  intro b
  filter_upwards [h b] with n hn
  exact tendsto_nhds_unique (tendsto_hermiteSymmetricWindowGap_maxima n t ht b) hn

end HalfSpaceKPZ.Polymer
