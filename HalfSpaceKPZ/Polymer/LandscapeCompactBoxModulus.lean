module

public import HalfSpaceKPZ.Polymer.LandscapeFourCoordinateDyadicGrid
public import HalfSpaceKPZ.Polymer.DyadicCubeChaining

/-! # Uniform modulus on compact time-separated landscape boxes -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The affine parametrization of a time-separated endpoint box. The
coordinate order is starting space, starting time, terminal space, terminal
time. -/
@[expose] def landscapeEndpointBox (a w : Fin 4 → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hsep : a 1+w 1 < a 3)
    (u : UnitCube (Fin 4)) : SHEEndpointDomain univ :=
  ⟨((a 0+w 0*(u 0:ℝ),a 1+w 1*(u 1:ℝ)),(a 2+w 2*(u 2:ℝ),a 3+w 3*(u 3:ℝ))),
    mem_univ _,mem_univ _,by
      have h₁ := mul_le_mul_of_nonneg_left (u 1).property.2 (hw 1).1
      have h₃ := mul_nonneg (hw 3).1 (u 3).property.1
      linarith⟩

private theorem continuous_landscapeEndpointBox (a w : Fin 4 → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hsep : a 1+w 1 < a 3) :
    Continuous (landscapeEndpointBox a w hw hsep) := by
  unfold landscapeEndpointBox
  have h (i : Fin 4) : Continuous (fun u : UnitCube (Fin 4) => a i+w i*(u i:ℝ)) :=
    continuous_const.add (continuous_const.mul (continuous_subtypeVal.comp (continuous_apply i)))
  exact (((h 0).prodMk (h 1)).prodMk ((h 2).prodMk (h 3))).subtype_mk _

/-- With probability tending uniformly to one, the entire continuous
height field on a time-separated box has a modulus on all dyadic scales
finer than the chosen level. The failure probability at level `N` is
bounded by `C*2⁻ᴺ`, and the modulus at coordinate separation `2⁻ᴺ`
is bounded by `B*(2⁻ᴺ)^(1/16)`. -/
theorem exists_landscapeSHE_compactBox_modulus_of_crossoverLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) (hLaw : FullSHEAiryCrossoverLaw Z)
    (a w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hsep : a 1+w 1 < a 3) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ᶠ N : ℕ in atTop, ∀ {T : ℝ} (hT : 0 < T), 1 ≤ T →
      4 ≤ (T*(a 3-(a 1+w 1))/2)^(1/3:ℝ) →
      let H (u : UnitCube (Fin 4)) := landscapeSHEHeight Z hT (landscapeEndpointBox a w hw hsep u)
      whiteNoiseLaw {ω | ∃ u v : UnitCube (Fin 4),
        (∀ j, |(u j:ℝ)-(v j:ℝ)| ≤ 1/(2:ℝ)^N) ∧
        B/(((2:ℝ)^N)^(1/16:ℝ)) < |H u ω-H v ω|} ≤ C*(1/2:ℝ≥0∞)^N := by
  let lo := a 3-(a 1+w 1)
  let hi := a 3+w 3-a 1
  let R := |a 0|+|a 2|+2
  have hlo : 0 < lo := sub_pos.mpr hsep
  have hhi : 0 < hi := by unfold hi lo at *; linarith [(hw 1).1,(hw 3).1]
  have hR : 0 ≤ R := by unfold R; positivity
  obtain ⟨M,hM,C,hC,hGrid⟩ := exists_landscapeSHE_fourCoordinate_dyadicGrid_tail_of_crossoverLaw
    Z mZ hLaw hlo hhi hR
  let q := ((2:ℝ)^(1/16:ℝ))⁻¹
  have hq : 0 < q := by unfold q; positivity
  have hq₁ : q < 1 := inv_lt_one_of_one_lt₀ (one_lt_rpow (by norm_num) (by norm_num))
  have hqPow (n : ℕ) : q^n = 1/(((2:ℝ)^n)^(1/16:ℝ)) := by
    unfold q
    rw [inv_pow,← rpow_mul_natCast (by norm_num : (0:ℝ)≤2),
      ← rpow_natCast_mul (by norm_num : (0:ℝ)≤2),mul_comm (1/16:ℝ)]
    exact (one_div _).symm
  let B := M+2*(M*q/(1-q))
  let D := (1296:ℝ≥0∞)*C
  have hD : D ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hC
  refine ⟨B,by unfold B; positivity,2*D,ENNReal.mul_ne_top (by norm_num) hD,?_⟩
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 hGrid
  filter_upwards [eventually_ge_atTop N₀] with N hN
  intro T hT hT₁ hκ H
  let P := landscapeEndpointBox a w hw hsep
  have hCont : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun u => H u ω) := by
    have hE : Continuous (fun u => bulkRescaledEndpoints hT 0 (P u)) :=
      (continuous_bulkRescaledEndpoints hT 0).comp (continuous_landscapeEndpointBox a w hw hsep)
    filter_upwards [Z.ae_continuous_and_holder,Z.ae_pos_full] with ω hCω hp
    have hcent : Continuous (fun u : UnitCube (Fin 4) => T*((P u).val.2.2-(P u).val.1.2)/24) := by
      unfold P landscapeEndpointBox
      have h (i : Fin 4) : Continuous (fun u : UnitCube (Fin 4) => a i+w i*(u i:ℝ)) :=
        continuous_const.add (continuous_const.mul (continuous_subtypeVal.comp (continuous_apply i)))
      exact (continuous_const.mul ((h 3).sub (h 1))).div_const _
    exact (((hCω.1.comp hE).log (fun _ => (hp _).ne')).add hcent).div_const _
  let E (n : ℕ) := {ω | ∃ (i : DyadicCubeGrid (Fin 4) n) (c : Fin 4 → Fin 3), M*q^n <
    |H (dyadicCubePoint n (dyadicCubeNeighbor i c)) ω-H (dyadicCubePoint n i) ω|}
  have hE (n : ℕ) (hn : N ≤ n) : whiteNoiseLaw (E n) ≤ D*(1/2:ℝ≥0∞)^n := by
    let I := DyadicCubeGrid (Fin 4) n × (Fin 4 → Fin 3)
    have hCard : Fintype.card I ≤ 1296*2^(4*n) := by
      change Fintype.card ((Fin 4 → Fin (2^n+1)) × (Fin 4 → Fin 3)) ≤ _
      simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
      have h : 2^n+1 ≤ 2*2^n := by
        have hh : 0 < (2:ℕ)^n := by positivity
        omega
      calc
        _ ≤ (2*2^n)^4*3^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 4)
        _ = _ := by rw [mul_pow,← pow_mul,Nat.mul_comm n 4]; ring
    let e (j : I) := P (dyadicCubePoint n j.1)
    let f (j : I) := P (dyadicCubePoint n (dyadicCubeNeighbor j.1 j.2))
    have h := hN₀ n (hN.trans hn) hT hT₁ hκ 1296 hCard e f
    have hPair : ∀ j : I,
        let a₁ := (e j).val.1
        let b₁ := (e j).val.2
        let a₂ := (f j).val.1
        let b₂ := (f j).val.2
        |a₁.1| ≤ R ∧ |a₂.1| ≤ R ∧ |b₁.1| ≤ R ∧ |b₂.1| ≤ R ∧
        lo ≤ min b₁.2 b₂.2-max a₁.2 a₂.2 ∧ max b₁.2 b₂.2-min a₁.2 a₂.2 ≤ hi ∧
        |a₁.1-a₂.1| ≤ 1/(2:ℝ)^n ∧ |b₁.1-b₂.1| ≤ 1/(2:ℝ)^n ∧
        |a₁.2-a₂.2| ≤ 1/(2:ℝ)^n ∧ |b₁.2-b₂.2| ≤ 1/(2:ℝ)^n := by
      intro j
      let u := dyadicCubePoint n j.1
      let v := dyadicCubePoint n (dyadicCubeNeighbor j.1 j.2)
      let F (u : UnitCube (Fin 4)) (i : Fin 4) := a i+w i*(u i:ℝ)
      have hBox (u : UnitCube (Fin 4)) (i : Fin 4) :
          a i ≤ F u i ∧ F u i ≤ a i+w i := by
        have h₁ := mul_nonneg (hw i).1 (u i).property.1
        have h₂ := mul_le_mul_of_nonneg_left (u i).property.2 (hw i).1
        unfold F
        constructor <;> linarith
      have hB (u : UnitCube (Fin 4)) (i : Fin 4) : |F u i| ≤ |a i|+1 :=
        (abs_add_le _ _).trans (by
          rw [abs_of_nonneg (mul_nonneg (hw i).1 (u i).property.1)]
          have hω := mul_le_of_le_one_left (u i).property.1 (hw i).2
          exact add_le_add le_rfl (hω.trans (u i).property.2))
      have hD (i : Fin 4) : |F u i-F v i| ≤ 1/(2:ℝ)^n := by
        have he : F u i-F v i = w i*((u i:ℝ)-(v i:ℝ)) := by unfold F; ring
        rw [he,abs_mul,abs_of_nonneg (hw i).1,abs_sub_comm (u i:ℝ)]
        exact (mul_le_mul_of_nonneg_left (dyadicCubeNeighbor_close j.1 j.2 i) (hw i).1).trans
          (mul_le_of_le_one_left (by positivity) (hw i).2)
      have hLo : lo ≤ min (F u 3) (F v 3)-max (F u 1) (F v 1) := by
        have hmin := le_min (hBox u 3).1 (hBox v 3).1
        have hmax := max_le (hBox u 1).2 (hBox v 1).2
        unfold lo
        linarith
      have hHi : max (F u 3) (F v 3)-min (F u 1) (F v 1) ≤ hi := by
        have hmin := le_min (hBox u 1).1 (hBox v 1).1
        have hmax := max_le (hBox u 3).2 (hBox v 3).2
        unfold hi
        linarith
      exact ⟨(hB u 0).trans (by unfold R; linarith [abs_nonneg (a 2)]),
        (hB v 0).trans (by unfold R; linarith [abs_nonneg (a 2)]),
        (hB u 2).trans (by unfold R; linarith [abs_nonneg (a 0)]),
        (hB v 2).trans (by unfold R; linarith [abs_nonneg (a 0)]),
        hLo,hHi,hD 0,hD 2,hD 1,hD 3⟩
    have h' := h hPair
    have he : E n = {ω | ∃ i : I, M/(((2:ℝ)^n)^(1/16:ℝ)) <
      |H (dyadicCubePoint n (dyadicCubeNeighbor i.1 i.2)) ω-H (dyadicCubePoint n i.1) ω|} := by
      ext ω
      simp only [E,mem_ofPred_eq,hqPow,mul_one_div]
      constructor
      · rintro ⟨i,c,h⟩
        exact ⟨(i,c),h⟩
      · rintro ⟨⟨i,c⟩,h⟩
        exact ⟨i,c,h⟩
    rw [he]
    exact h'
  have hProb : whiteNoiseLaw {ω | ∃ u v : UnitCube (Fin 4),
      (∀ j, |(u j:ℝ)-(v j:ℝ)| ≤ 1/(2:ℝ)^N) ∧
      B/(((2:ℝ)^N)^(1/16:ℝ)) < |H u ω-H v ω|} ≤ whiteNoiseLaw (⋃ k : ℕ, E (N+k)) := by
    apply measure_mono_ae
    filter_upwards [hCont] with ω hω hBad
    by_contra hn
    obtain ⟨u,v,huv,huv'⟩ := hBad
    have hEdge (n : ℕ) (hn' : N ≤ n) (i : DyadicCubeGrid (Fin 4) n) (c : Fin 4 → Fin 3) :
        ‖H (dyadicCubePoint n (dyadicCubeNeighbor i c)) ω-H (dyadicCubePoint n i) ω‖ ≤ M*q^n := by
      rw [Real.norm_eq_abs]
      apply le_of_not_gt
      intro h
      have he : n = N+(n-N) := by omega
      apply hn
      refine mem_iUnion.mpr ⟨n-N,?_⟩
      rw [← he]
      exact ⟨i,c,h⟩
    have h := norm_cube_sub_le_of_dyadic_neighbors (fun z => H z ω) hω N hM.le hq.le hq₁ hEdge u v huv
    rw [Real.norm_eq_abs] at h
    have he : M*q^N+2*(M*q^(N+1)/(1-q)) = B/(((2:ℝ)^N)^(1/16:ℝ)) := by
      rw [pow_succ]
      have hq' := hqPow N
      rw [hq']
      unfold B
      ring
    exact (not_lt_of_ge (h.trans_eq he)) huv'
  refine hProb.trans ((measure_iUnion_le _).trans ((tsum_le_tsum fun k => hE (N+k) (by omega)).trans_eq ?_))
  simp_rw [pow_add,← mul_assoc]
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric,
    show (1-(1/2:ℝ≥0∞))⁻¹ = 2 by norm_num]
  ac_rfl

end HalfSpaceKPZ.Polymer
