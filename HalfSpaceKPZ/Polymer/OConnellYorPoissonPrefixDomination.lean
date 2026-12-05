module

public import HalfSpaceKPZ.Polymer.OConnellYorBinomialEnsemble
public import HalfSpaceKPZ.Polymer.OConnellYorVandermondeHarmonic
public import HalfSpaceKPZ.Polymer.OConnellYorPoissonMultiCutLimit

/-! # Uniform prefix domination for consecutive-pinned Poisson bridges -/

noncomputable section

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped Topology NNReal

namespace HalfSpaceKPZ.Polymer

private theorem oyPoissonNonintersectingTransition_consecutiveEnd {m : ℕ}
    {rate : ℝ≥0} (hR : 0 < rate) {d : ℝ} (hd : 0 < d) (k : ℕ)
    (c : OYParticleConfiguration m) (hc : ∀ i, c.level i ≤ k+(m-1)) :
    let r := ((rate:ℝ)*d).toNNReal
    oyPoissonNonintersectingTransition rate d c (oyConsecutiveParticleConfiguration m k) =
      (∏ i : Fin m, ((r:ℝ)^i.val)⁻¹) * (Matrix.vandermonde fun i : Fin m ↦ (c.level i:ℝ)).det *
        (∏ j : Fin m, (poissonMeasure r).real {k+(m-1)-c.level j}) := by
  intro r
  have hr : 0 < r := Real.toNNReal_pos.mpr (mul_pos (by exact_mod_cast hR) hd)
  change (Matrix.of fun i j : Fin m ↦ oyPoissonAtom r ((k+j.val:ℕ)-(c.level i:ℤ))).det = _
  rw [det_oyPoissonAtom_consecutiveEnd_reflect r k c.level hc,
    det_oyPoissonAtom_consecutiveStart hr (fun j ↦ k+(m-1)-c.level j.rev)]
  have hV : (Matrix.vandermonde fun i : Fin m ↦ ((k+(m-1)-c.level i.rev:ℕ):ℝ)).det =
      (Matrix.vandermonde fun i : Fin m ↦ (c.level i:ℝ)).det := by
    have he : (fun i : Fin m ↦ ((k+(m-1)-c.level i.rev:ℕ):ℝ)) =
        fun i ↦ ((k+(m-1):ℕ):ℝ)-(c.level i.rev:ℝ) := funext fun i ↦ Nat.cast_sub (hc i.rev)
    rw [he]
    exact det_vandermonde_reflect_reverse (fun i : Fin m ↦ (c.level i:ℝ)) ((k+(m-1):ℕ):ℝ)
  rw [hV]
  have hP : (∏ j : Fin m, (poissonMeasure r).real {k+(m-1)-c.level j.rev}) =
      ∏ j : Fin m, (poissonMeasure r).real {k+(m-1)-c.level j} :=
    Fintype.prod_equiv Fin.revPerm _ _ (fun _ ↦ rfl)
  rw [hP]

/-- A consecutive-pinned Poisson bridge stopped a fixed positive time before its pin has
a uniformly bounded terminal likelihood relative to the Vandermonde
weight, after the exact close-packed normalization. -/
theorem eventually_oyPoissonNonintersectingTransition_consecutiveEnd_le_vandermonde_pin_of_sub
    {m : ℕ} {t x ε : ℝ} {k : ℕ → ℕ} (ht : 0 < t) (hε : 0 < ε)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (u : ℝ), 0 ≤ u → u ≤ t-ε → ∀ (c : OYParticleConfiguration m),
        (∀ j, c.level j ≤ k N+(m-1)) →
        oyPoissonNonintersectingTransition (N:ℝ≥0) (t-u) c (oyConsecutiveParticleConfiguration m (k N)) ≤
          C*oyParticleVandermonde c *
            oyPoissonNonintersectingTransition (N:ℝ≥0) t (oyConsecutiveParticleConfiguration m 0)
              (oyConsecutiveParticleConfiguration m (k N)) := by
  obtain ⟨C,hC,hAtom⟩ := exists_poissonMeasure_real_singleton_le_inv_sqrt
  let a := oyConsecutiveParticleConfiguration m 0
  let b (N : ℕ) := oyConsecutiveParticleConfiguration m (k N)
  let J (N : ℕ) := ∏ i : Fin m, √(N:ℝ)*(N:ℝ)^i.val
  let D := oyGaussianConsecutiveNormalizer m t x / 2
  let E := (∏ i : Fin m, (ε^i.val)⁻¹) * (C/√ε)^m
  have hD : 0 < D := half_pos (oyGaussianConsecutiveNormalizer_pos m ht x)
  have hE : 0 < E := by unfold E; positivity
  refine ⟨E/D,div_pos hE hD,?_⟩
  have hJ : Tendsto (fun N ↦ J N*oyPoissonNonintersectingTransition (N:ℝ≥0) t a (b N))
      atTop (𝓝 (oyGaussianConsecutiveNormalizer m t x)) := by
    simpa only [J,a,b,oyConsecutiveParticleConfiguration,oyPoissonNonintersectingTransition,
      zero_add,NNReal.coe_natCast,oyGaussianConsecutiveNormalizer] using
      tendsto_det_oyPoissonAtom_consecutiveBlocks (m := m) ht hk hx
  filter_upwards [hJ.eventually_const_lt (half_lt_self (oyGaussianConsecutiveNormalizer_pos m ht x)),
    eventually_gt_atTop (0:ℕ)] with N hDen hN
  intro u _ hU c hc
  let d := t-u
  let r : ℝ≥0 := ((N:ℝ)*d).toNNReal
  let V := oyParticleVandermonde c
  let P := oyPoissonNonintersectingTransition (N:ℝ≥0) t a (b N)
  have hD' : ε ≤ d := by dsimp only [d]; linarith
  have hd : 0 < d := hε.trans_le hD'
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hJN : 0 < J N := by unfold J; positivity
  have hV : 0 < V := oyParticleVandermonde_pos c
  have hAtomN (j : Fin m) : √(N:ℝ)*(poissonMeasure r).real {k N+(m-1)-c.level j} ≤ C/√d := by
    have hr : 0 < r := Real.toNNReal_pos.mpr (mul_pos hn hd)
    have hm := mul_le_mul_of_nonneg_left (hAtom r (k N+(m-1)-c.level j) hr) (sqrt_nonneg (N:ℝ))
    have hsN := (sqrt_pos.mpr hn).ne'
    have hsD := (sqrt_pos.mpr hd).ne'
    have he : (r:ℝ) = (N:ℝ)*d := Real.coe_toNNReal _ (mul_pos hn hd).le
    rw [he,Real.sqrt_mul hn.le] at hm
    exact hm.trans_eq (by field_simp [hsN,hsD])
  have hScale : (∏ i : Fin m, (N:ℝ)^i.val) * (∏ i : Fin m, ((r:ℝ)^i.val)⁻¹) =
      ∏ i : Fin m, (d^i.val)⁻¹ := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [show (r:ℝ) = (N:ℝ)*d from Real.coe_toNNReal _ (mul_pos hn hd).le,mul_pow,mul_inv,
      ← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hn.ne'),one_mul]
  have hExit : oyPoissonNonintersectingTransition (N:ℝ≥0) d c (b N) =
      (∏ i : Fin m, ((r:ℝ)^i.val)⁻¹) * V * (∏ j : Fin m, (poissonMeasure r).real {k N+(m-1)-c.level j}) := by
    simpa only [NNReal.coe_natCast,b,V,r,oyParticleVandermonde] using
      oyPoissonNonintersectingTransition_consecutiveEnd (by exact_mod_cast hN : 0 < (N:ℝ≥0)) hd (k N) c hc
  have he : J N*oyPoissonNonintersectingTransition (N:ℝ≥0) d c (b N) =
      V*(∏ i : Fin m, (d^i.val)⁻¹)*(∏ j : Fin m, √(N:ℝ)*(poissonMeasure r).real {k N+(m-1)-c.level j}) := by
    rw [hExit]
    simp only [J,prod_mul_distrib,← hScale]
    ring
  have hUp : ∏ j : Fin m, √(N:ℝ)*(poissonMeasure r).real {k N+(m-1)-c.level j} ≤
      (C/√ε)^m := by
    rw [← Fin.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun j _ ↦ (hAtomN j).trans
      (div_le_div_of_nonneg_left hC.le (sqrt_pos.mpr hε) (sqrt_le_sqrt hD')))
  have hUp' : ∏ i : Fin m, (d^i.val)⁻¹ ≤ ∏ i : Fin m, (ε^i.val)⁻¹ := by
    apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
    intro i _
    exact inv_anti₀ (pow_pos hε _) (pow_le_pow_left₀ hε.le hD' _)
  apply (mul_le_mul_iff_of_pos_left hJN).mp
  change J N*oyPoissonNonintersectingTransition (N:ℝ≥0) d c (b N) ≤ J N*(E/D*V*P)
  rw [he]
  calc
    _ ≤ V*E := by
      unfold E
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hUp' hUp (prod_nonneg fun _ _ ↦ mul_nonneg (sqrt_nonneg _) ENNReal.toReal_nonneg)
          (by positivity)) hV.le
    _ = E/D*V*D := by field_simp [hD.ne']
    _ ≤ E/D*V*(J N*P) :=
      mul_le_mul_of_nonneg_left (le_of_lt hDen) (mul_nonneg (div_nonneg hE.le hD.le) hV.le)
    _ = _ := by ring


/-- Finite cylinder weight for the unpinned Poisson Vandermonde transform. -/
@[expose] def oyPoissonDysonCylinderMass {m r : ℕ} (rate : ℝ≥0)
    (q : Fin (r+1) → ℝ) (a : OYParticleConfiguration m) (c : Fin (r+1) → OYParticleConfiguration m) : ℝ :=
  oyPoissonDysonTransition rate (q 0) a (c 0) *
    (∏ j : Fin r, oyPoissonDysonTransition rate (q j.succ-q j.castSucc) (c j.castSucc) (c j.succ))

private theorem prod_consecutiveVandermondeRatio {m r : ℕ} (c : Fin (r+1) → OYParticleConfiguration m) :
    (∏ j : Fin r, oyParticleVandermonde (c j.succ) / oyParticleVandermonde (c j.castSucc)) =
      oyParticleVandermonde (c (Fin.last r)) / oyParticleVandermonde (c 0) := by
  induction r with
  | zero =>
    rw [Fin.prod_univ_zero,show Fin.last 0 = 0 from Fin.ext rfl,div_self (oyParticleVandermonde_pos _).ne']
  | succ r ih =>
    rw [Fin.prod_univ_castSucc]
    have h := ih (Fin.init c)
    simp only [Fin.init,Fin.castSucc_zero] at h
    simp only [Fin.succ_castSucc,Fin.succ_last,h]
    field_simp [(oyParticleVandermonde_pos _).ne']

theorem oyPoissonDysonCylinderMass_eq_killed_product {m r : ℕ} (rate : ℝ≥0)
    (q : Fin (r+1) → ℝ) (a : OYParticleConfiguration m) (c : Fin (r+1) → OYParticleConfiguration m) :
    oyPoissonDysonCylinderMass rate q a c =
      (oyPoissonNonintersectingTransition rate (q 0) a (c 0) *
        (∏ j : Fin r, oyPoissonNonintersectingTransition rate (q j.succ-q j.castSucc)
          (c j.castSucc) (c j.succ))) *
      (oyParticleVandermonde (c (Fin.last r)) / oyParticleVandermonde a) := by
  simp only [oyPoissonDysonCylinderMass,oyPoissonDysonTransition,prod_mul_distrib,prod_consecutiveVandermondeRatio]
  field_simp [(oyParticleVandermonde_pos _).ne']

/-- Every finite cylinder stopping strictly short of the terminal pin of a
Poisson bridge is uniformly dominated by the corresponding unpinned
Vandermonde-transformed cylinder. -/
theorem eventually_oyPoissonNonintersectingBridgeCylinderMass_le_dyson_of_sub {m : ℕ}
    {t x ε : ℝ} {k : ℕ → ℕ} (ht : 0 < t) (hε : 0 < ε)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (r : ℕ) (q : Fin (r+1) → ℝ) (c : Fin (r+1) → OYParticleConfiguration m),
        Monotone q → 0 ≤ q 0 → q (Fin.last r) ≤ t-ε → (∀ j, (c (Fin.last r)).level j ≤ k N+(m-1)) →
        oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) q t
          (oyConsecutiveParticleConfiguration m 0) (oyConsecutiveParticleConfiguration m (k N)) c ≤
        C*oyPoissonDysonCylinderMass (N:ℝ≥0) q (oyConsecutiveParticleConfiguration m 0) c := by
  let a := oyConsecutiveParticleConfiguration m 0
  obtain ⟨C,hC,hE⟩ :=
    eventually_oyPoissonNonintersectingTransition_consecutiveEnd_le_vandermonde_pin_of_sub (m := m) ht hε hk hx
  refine ⟨C*oyParticleVandermonde a,mul_pos hC (oyParticleVandermonde_pos a),?_⟩
  filter_upwards [hE,eventually_gt_atTop (0:ℕ)] with N hE hN
  intro r q c hq h₀ hT hB
  let d := c (Fin.last r)
  let b := oyConsecutiveParticleConfiguration m (k N)
  let rate : ℝ≥0 := N
  let P := oyPoissonNonintersectingTransition rate t a b
  let F := oyPoissonNonintersectingTransition rate (q 0) a (c 0) *
    (∏ j : Fin r, oyPoissonNonintersectingTransition rate (q j.succ-q j.castSucc)
      (c j.castSucc) (c j.succ))
  have hP : 0 < P := by
    have hr : 0 < rate := by dsimp only [rate]; exact_mod_cast hN
    have hab (i : Fin m) : a.level i ≤ b.level i := by simp [a,b,oyConsecutiveParticleConfiguration]
    simpa only [P,sub_zero] using (oyPoissonNonintersectingTransition_pos_iff hr ht a b).mpr hab
  have hF : 0 ≤ F := by
    unfold F
    apply mul_nonneg
    · simpa only [sub_zero] using oyPoissonNonintersectingTransition_nonneg rate h₀ a (c 0)
    · exact Finset.prod_nonneg fun j _ ↦ oyPoissonNonintersectingTransition_nonneg rate
        (hq j.castSucc_le_succ) (c j.castSucc) (c j.succ)
  have hExit := hE (q (Fin.last r)) (h₀.trans (hq (Fin.zero_le _))) hT d hB
  rw [oyPoissonDysonCylinderMass_eq_killed_product]
  change F*oyPoissonNonintersectingTransition rate (t-q (Fin.last r)) d b / P ≤
    C*oyParticleVandermonde a*(F*(oyParticleVandermonde d/oyParticleVandermonde a))
  calc
    _ ≤ F*(C*oyParticleVandermonde d*P)/P :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hExit hF) hP.le
    _ = _ := by field_simp [hP.ne',(oyParticleVandermonde_pos a).ne']

/-- Uniform prefix domination up to half of the pinning horizon. -/
theorem eventually_oyPoissonNonintersectingBridgeCylinderMass_le_dyson {m : ℕ}
    {t x : ℝ} {k : ℕ → ℕ} (ht : 0 < t)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (r : ℕ) (q : Fin (r+1) → ℝ) (c : Fin (r+1) → OYParticleConfiguration m),
        Monotone q → 0 ≤ q 0 → q (Fin.last r) ≤ t/2 → (∀ j, (c (Fin.last r)).level j ≤ k N+(m-1)) →
        oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) q t
          (oyConsecutiveParticleConfiguration m 0) (oyConsecutiveParticleConfiguration m (k N)) c ≤
        C*oyPoissonDysonCylinderMass (N:ℝ≥0) q (oyConsecutiveParticleConfiguration m 0) c := by
  simpa only [show t-t/2 = t/2 by ring] using
    eventually_oyPoissonNonintersectingBridgeCylinderMass_le_dyson_of_sub (m := m) ht (half_pos ht) hk hx

end HalfSpaceKPZ.Polymer
