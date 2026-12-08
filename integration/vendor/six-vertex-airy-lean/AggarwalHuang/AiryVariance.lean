import AggarwalHuang.AiryCounting
import AggarwalHuang.AiryNegativeEnergy
import AggarwalHuang.AiryProjection

/-!
# Airy count variance across its threshold

The diagonal projection identity turns the difference of two within-region
integrals into one nonnegative integral across the boundary.
-/

namespace AggarwalHuang

open MeasureTheory Set ProbabilityTheory SixVertexJams Airy LineEnsemble
open scoped ENNReal Interval

noncomputable section

private theorem integrableOn_airyKernel_sq_strip (s : ℝ) :
    IntegrableOn (fun z : ℝ × ℝ => airyKernel z.1 z.2 ^ 2) (Ioi s ×ˢ univ)
      (volume.prod volume) := by
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
  apply (integrable_prod_iff (measurable_airyKernel.pow_const 2).aestronglyMeasurable).2
  refine ⟨ae_of_all _ fun x => (integral_airyKernel_sq_eq_diag x).1, ?_⟩
  have h (x : ℝ) : (∫ y : ℝ, ‖airyKernel x y ^ 2‖) = airyKernel x x := by
    calc
      _ = ∫ y : ℝ, airyKernel x y ^ 2 := by
        apply integral_congr_ae
        filter_upwards with y
        exact Real.norm_of_nonneg (sq_nonneg _)
      _ = _ := (integral_airyKernel_sq_eq_diag x).2
  exact (airyKernel_integrableOn_Ioi_diag s).congr (ae_of_all _ fun x => (h x).symm)

theorem integrableOn_airyKernel_sq_crossing (s : ℝ) :
    IntegrableOn (fun z : ℝ × ℝ => airyKernel z.1 z.2 ^ 2) (Ioi s ×ˢ Iic s)
      (volume.prod volume) :=
  (integrableOn_airyKernel_sq_strip s).mono_set (Set.prod_mono_right (subset_univ _))

theorem airyCountAbove_variance_eq_crossing {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ)
    (t s : ℝ) :
    variance (fun L => (airyCountAbove t s L).toReal) μ =
      ∫ z in Ioi s ×ˢ Iic s, airyKernel z.1 z.2 ^ 2 ∂volume.prod volume := by
  let Q (z : ℝ × ℝ) := airyKernel z.1 z.2 ^ 2
  let V : Measure (ℝ × ℝ) := volume.prod volume
  have hStrip : IntegrableOn Q (Ioi s ×ˢ univ) V := integrableOn_airyKernel_sq_strip s
  have hFull :
      (∫ z in Ioi s ×ˢ univ, Q z ∂V) = ∫ x in Ioi s, airyKernel x x := by
    rw [setIntegral_prod _ hStrip]
    simp_rw [setIntegral_univ, Q, (integral_airyKernel_sq_eq_diag _).2]
  have hUnion : (Ioi s ×ˢ univ) = (Ioi s ×ˢ Iic s) ∪ (Ioi s ×ˢ Ioi s) := by
    rw [← prod_union, Iic_union_Ioi]
  have hDis : Disjoint (Ioi s ×ˢ Iic s) (Ioi s ×ˢ Ioi s) := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ hx hy
    exact (not_lt_of_ge (mem_Iic.mp hx.2)) (mem_Ioi.mp hy.2)
  have hSplit :
      (∫ z in Ioi s ×ˢ univ, Q z ∂V) =
        (∫ z in Ioi s ×ˢ Iic s, Q z ∂V) + ∫ z in Ioi s ×ˢ Ioi s, Q z ∂V := by
    rw [hUnion, setIntegral_union hDis (measurableSet_Ioi.prod measurableSet_Ioi)
      (integrableOn_airyKernel_sq_crossing s)
      (hStrip.mono_set (Set.prod_mono_right (subset_univ _)))]
  rw [airyCountAbove_variance hμ t s, ← hFull, hSplit]
  exact add_sub_cancel_right _ _

private theorem airyKernel_diag_nonneg (x : ℝ) : 0 ≤ airyKernel x x := by
  exact integral_nonneg fun _ => mul_self_nonneg _

private theorem airyKernel_sq_le_diag_mul (x y : ℝ) :
    airyKernel x y ^ 2 ≤ airyKernel x x * airyKernel y y := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  let f (u : ℝ) := ai (x + u)
  let g (u : ℝ) := ai (y + u)
  have hM (z : ℝ) : Measurable (fun u : ℝ => ai (z + u)) :=
    measurable_ai.comp (measurable_const.add measurable_id)
  have hLp (z : ℝ) : MemLp (fun u : ℝ => ai (z + u)) 2 ν := by
    apply (memLp_two_iff_integrable_sq (hM z).aestronglyMeasurable).2
    simpa only [pow_two] using! airyKernel_factor_integrable z z
  have hConj : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := ν) hConj
    (by simpa using hLp x) (by simpa using hLp y)
  have hAbs (z : ℝ) : (∫ u, ‖ai (z + u)‖ ^ (2 : ℝ) ∂ν) = airyKernel z z := by
    apply integral_congr_ae
    filter_upwards with u
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, pow_two]
  rw [hAbs x, hAbs y, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  have hNorm : |airyKernel x y| ≤ Real.sqrt (airyKernel x x) * Real.sqrt (airyKernel y y) := by
    refine (norm_integral_le_integral_norm (fun u => f u * g u)).trans_eq ?_ |>.trans h
    simp only [f, g, norm_mul]
    rfl
  have hSq := pow_le_pow_left₀ (abs_nonneg _) hNorm 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt (airyKernel_diag_nonneg x),
    Real.sq_sqrt (airyKernel_diag_nonneg y)] at hSq

private theorem airyKernel_sq_offDiag_bound {x y : ℝ} (hxy : x ≠ y) :
    airyKernel x y ^ 2 ≤
      2 * (ai x ^ 2 * aiPrime y ^ 2 + aiPrime x ^ 2 * ai y ^ 2) / (x - y) ^ 2 := by
  rw [airyKernel_offDiag hxy, div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  nlinarith only [sq_nonneg (ai x * aiPrime y + aiPrime x * ai y)]

private theorem airyKernel_sq_neg_neg_bound {M u v : ℝ} (hM : 0 ≤ M) (hu : 1 ≤ u) (huv : u < v)
    (h : ∀ w ≥ 1, ai (-w) ^ 2 ≤ M / Real.sqrt w ∧ aiPrime (-w) ^ 2 ≤ M * Real.sqrt w ∧
      airyKernel (-w) (-w) ≤ M * Real.sqrt w) :
    airyKernel (-u) (-v) ^ 2 ≤ 4 * M ^ 2 * (Real.sqrt v / Real.sqrt u) / (v - u) ^ 2 := by
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 (zero_lt_one.trans_le hu)
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.2 ((zero_lt_one.trans_le hu).trans huv)
  have hv : 1 ≤ v := hu.trans huv.le
  have hNum :
      ai (-u) ^ 2 * aiPrime (-v) ^ 2 + aiPrime (-u) ^ 2 * ai (-v) ^ 2 ≤
        2 * M ^ 2 * (Real.sqrt v / Real.sqrt u) := by
    have h₁ : ai (-u) ^ 2 * aiPrime (-v) ^ 2 ≤ (M / Real.sqrt u) * (M * Real.sqrt v) :=
      mul_le_mul (h u hu).1 (h v hv).2.1 (sq_nonneg _) (by positivity)
    have h₂ : aiPrime (-u) ^ 2 * ai (-v) ^ 2 ≤ (M * Real.sqrt u) * (M / Real.sqrt v) :=
      mul_le_mul (h u hu).2.1 (h v hv).1 (sq_nonneg _) (by positivity)
    have h₃ : Real.sqrt u / Real.sqrt v ≤ Real.sqrt v / Real.sqrt u := by
      have hs := Real.sqrt_le_sqrt huv.le
      exact (div_le_div_of_nonneg_right hs hsv.le).trans
        (div_le_div_of_nonneg_left hsv.le hsu hs)
    have hm := mul_le_mul_of_nonneg_left h₃ (sq_nonneg M)
    calc
      _ ≤ (M / Real.sqrt u) * (M * Real.sqrt v) + (M * Real.sqrt u) * (M / Real.sqrt v) :=
        add_le_add h₁ h₂
      _ = M ^ 2 * (Real.sqrt v / Real.sqrt u) + M ^ 2 * (Real.sqrt u / Real.sqrt v) := by ring
      _ ≤ M ^ 2 * (Real.sqrt v / Real.sqrt u) + M ^ 2 * (Real.sqrt v / Real.sqrt u) :=
        add_le_add_right hm _
      _ = _ := by ring
  have hB := airyKernel_sq_offDiag_bound (x := -u) (y := -v) (by linarith)
  rw [show -u - -v = v - u by ring] at hB
  refine hB.trans ?_
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [hNum]

private theorem airyKernel_sq_neg_neg_far {M u v : ℝ} (hM : 0 ≤ M) (hu : 1 ≤ u) (hvu : 2 * u ≤ v)
    (h : ∀ w ≥ 1, ai (-w) ^ 2 ≤ M / Real.sqrt w ∧ aiPrime (-w) ^ 2 ≤ M * Real.sqrt w ∧
      airyKernel (-w) (-w) ≤ M * Real.sqrt w) :
    airyKernel (-u) (-v) ^ 2 ≤ 16 * M ^ 2 / (Real.sqrt u * (v * Real.sqrt v)) := by
  have hu' : 0 < u := zero_lt_one.trans_le hu
  have huv : u < v := by linarith
  have hv : 0 < v := hu'.trans huv
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu'
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
  refine (airyKernel_sq_neg_neg_bound hM hu huv h).trans ?_
  have hDen : (v / 2) ^ 2 ≤ (v - u) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  calc
    _ ≤ 4 * M ^ 2 * (Real.sqrt v / Real.sqrt u) / (v / 2) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hDen
    _ = _ := by
      have hSq := Real.sq_sqrt hv.le
      generalize Real.sqrt v = sv at *
      rw [← hSq]
      field_simp
      ring

private theorem airyKernel_sq_neg_neg_near {M X u v : ℝ} (hM : 0 ≤ M) (hX : 2 ≤ X)
    (hu : X / 2 ≤ u) (huX : u < X) (hv : X ≤ v) (hvX : v ≤ 2 * X)
    (h : ∀ w ≥ 1, ai (-w) ^ 2 ≤ M / Real.sqrt w ∧ aiPrime (-w) ^ 2 ≤ M * Real.sqrt w ∧
      airyKernel (-w) (-w) ≤ M * Real.sqrt w) :
    airyKernel (-u) (-v) ^ 2 ≤ 8 * M ^ 2 * min X (1 / (v - u) ^ 2) := by
  have hu₁ : 1 ≤ u := by linarith
  have hv₁ : 1 ≤ v := by linarith
  have hV : 0 < v := zero_lt_one.trans_le hv₁
  have hU : 0 < u := zero_lt_one.trans_le hu₁
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hU
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.2 hV
  have hS : Real.sqrt v / Real.sqrt u ≤ 2 := by
    apply (div_le_iff₀ hsu).2
    have hvu : v ≤ 4 * u := by linarith
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      convert Real.sqrt_sq (show 0 ≤ (2 : ℝ) by norm_num) using 1
      norm_num
    calc
      _ ≤ Real.sqrt (4 * u) := Real.sqrt_le_sqrt hvu
      _ = _ := by rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), h4]
  have hDiag : airyKernel (-u) (-v) ^ 2 ≤ 8 * M ^ 2 * X := by
    have hh := (airyKernel_sq_le_diag_mul (-u) (-v)).trans
      (mul_le_mul (h u hu₁).2.2 (h v hv₁).2.2 (airyKernel_diag_nonneg _) (by positivity))
    have hSqrt : Real.sqrt u * Real.sqrt v ≤ 2 * X := by
      calc
        _ ≤ Real.sqrt (2 * X) * Real.sqrt (2 * X) :=
          mul_le_mul (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt hvX) hsv.le
            (Real.sqrt_nonneg _)
        _ = _ := by rw [← pow_two, Real.sq_sqrt (by linarith)]
    apply hh.trans
    nlinarith only [mul_le_mul_of_nonneg_left hSqrt (sq_nonneg M),
      mul_nonneg (sq_nonneg M) (show 0 ≤ X by linarith)]
  have hLocal : airyKernel (-u) (-v) ^ 2 ≤ 8 * M ^ 2 * (1 / (v - u) ^ 2) := by
    refine (airyKernel_sq_neg_neg_bound hM hu₁ (huX.trans_le hv) h).trans ?_
    rw [mul_one_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith only [mul_le_mul_of_nonneg_left hS (show 0 ≤ 4 * M ^ 2 by positivity)]
  rw [mul_min_of_nonneg _ _ (by positivity)]
  exact le_min hDiag hLocal

private theorem airyKernel_sq_right_neg_bound {M A x v : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hx : -1 ≤ x) (hv : 2 ≤ v)
    (h : ∀ w ≥ 1, ai (-w) ^ 2 ≤ M / Real.sqrt w ∧ aiPrime (-w) ^ 2 ≤ M * Real.sqrt w ∧
      airyKernel (-w) (-w) ≤ M * Real.sqrt w)
    (hExp : ∀ z : ℝ, ai z ^ 2 ≤ A * Real.exp (-2 * z) ∧ aiPrime z ^ 2 ≤ A * Real.exp (-2 * z)) :
    airyKernel x (-v) ^ 2 ≤ 16 * M * A * Real.exp (-2 * x) / (v * Real.sqrt v) := by
  have hv₁ : 1 ≤ v := by linarith
  have hv' : 0 < v := by linarith
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.2 hv'
  have hsq := Real.sq_sqrt hv'.le
  have hSne : x ≠ -v := by linarith
  have hAi : ai (-v) ^ 2 ≤ M * Real.sqrt v := by
    refine (h v hv₁).1.trans ?_
    apply (div_le_iff₀ hsv).2
    rw [mul_assoc, ← pow_two, hsq]
    exact le_mul_of_one_le_right hM hv₁
  have hNum :
      2 * (ai x ^ 2 * aiPrime (-v) ^ 2 + aiPrime x ^ 2 * ai (-v) ^ 2) ≤
        4 * (A * Real.exp (-2 * x)) * (M * Real.sqrt v) := by
    have h1 := mul_le_mul (hExp x).1 (h v hv₁).2.1 (sq_nonneg _) (by positivity)
    have h2 := mul_le_mul (hExp x).2 hAi (sq_nonneg _) (by positivity)
    linarith only [h1, h2, show
      4 * (A * Real.exp (-2 * x)) * (M * Real.sqrt v) =
        4 * (A * Real.exp (-2 * x) * (M * Real.sqrt v)) by ring]
  have hDen : (v / 2) ^ 2 ≤ (x - -v) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  calc
    _ ≤ _ := airyKernel_sq_offDiag_bound hSne
    _ ≤ 4 * (A * Real.exp (-2 * x)) * (M * Real.sqrt v) / (x - -v) ^ 2 :=
      div_le_div_of_nonneg_right hNum (sq_nonneg _)
    _ ≤ 4 * (A * Real.exp (-2 * x)) * (M * Real.sqrt v) / (v / 2) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hDen
    _ = _ := by
      generalize Real.sqrt v = sv at *
      rw [← hsq]
      field_simp
      ring

private theorem min_invSq_le_shifted {X s : ℝ} (hX : 0 < X) (hs : 0 < s) :
    min X (1 / s ^ 2) ≤ 4 / (s + 1 / Real.sqrt X) ^ 2 := by
  let c := 1 / Real.sqrt X
  have hc : 0 < c := by dsimp [c]; positivity
  have hcSq : X = 1 / c ^ 2 := by
    dsimp [c]
    rw [div_pow, one_pow, one_div_div, div_one, Real.sq_sqrt hX.le]
  have hAux {a : ℝ} (ha : 0 < a) (hle : s + c ≤ 2 * a) :
       1 / a ^ 2 ≤ 4 / (s + c) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ s + c) hle 2
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [h]
  by_cases hsc : s ≤ c
  · calc
      _ ≤ X := min_le_left _ _
      _ = 1 / c ^ 2 := hcSq
      _ ≤ _ := hAux hc (by linarith)
  · exact (min_le_right _ _).trans (hAux hs (by linarith))

private theorem ai_aiPrime_sq_exp_bounds :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ,
      ai x ^ 2 ≤ A * Real.exp (-2 * x) ∧ aiPrime x ^ 2 ≤ A * Real.exp (-2 * x) := by
  obtain ⟨C, hC, h⟩ := exists_ai_exp_bound zero_lt_one
  obtain ⟨D, hD, h'⟩ := exists_aiPrime_exp_bound
  have hGen {a B x : ℝ} (ha : |a| ≤ B * Real.exp (-x)) :
      a ^ 2 ≤ B ^ 2 * Real.exp (-2 * x) := by
    have hb := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs, mul_pow, ← Real.exp_nat_mul] at hb
    simpa only [Nat.cast_ofNat, ← neg_mul, mul_comm x (2 : ℝ), mul_neg] using hb
  refine ⟨max (C ^ 2) (D ^ 2), (sq_nonneg C).trans (le_max_left _ _), fun x => ?_⟩
  constructor
  · have hh : |ai x| ≤ C * Real.exp (-x) := by simpa only [neg_one_mul] using h x
    exact (hGen hh).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  · exact (hGen (h' x)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))

private theorem reflected_Iic_integral (g : ℝ → ℝ) (u s : ℝ) :
    (IntegrableOn (fun y => g (u - y)) (Iic s) ↔ IntegrableOn g (Ici (u - s))) ∧
      ((∫ y in Iic s, g (u - y)) = ∫ z in Ici (u - s), g z) := by
  let e := (Homeomorph.neg ℝ).trans (Homeomorph.addLeft u)
  have he (y : ℝ) : e y = u - y := by rfl
  have hPre : e ⁻¹' Ici (u - s) = Iic s := by
    ext y
    simp only [mem_preimage, he, mem_Ici, mem_Iic]
    constructor <;> intro h <;> linarith
  have hp : MeasurePreserving e (volume : Measure ℝ) volume :=
    (measurePreserving_add_left volume u).comp (Measure.measurePreserving_neg volume)
  constructor
  · have hi := hp.integrableOn_comp_preimage e.measurableEmbedding (f := g) (s := Ici (u - s))
    simpa only [hPre, Function.comp_def, he] using hi
  · have hi := hp.setIntegral_preimage_emb e.measurableEmbedding g (Ici (u - s))
    simpa only [hPre, he] using hi

private theorem airyVariance_far_slice {X : ℝ} (hX : 0 < X) :
    IntegrableOn (fun y => 1 / ((-y) * Real.sqrt (-y))) (Iic (-X)) ∧
      ((∫ y in Iic (-X), 1 / ((-y) * Real.sqrt (-y))) = 2 / Real.sqrt X) := by
  let f (z : ℝ) := 1 / (z * Real.sqrt z)
  have hR (z : ℝ) (hz : z ∈ Ioi X) : f z = z ^ (-(3 / 2 : ℝ)) := by
    have hp := hX.trans hz
    rw [Real.rpow_neg hp.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hp, Real.rpow_one, ← Real.sqrt_eq_rpow]
    exact one_div _
  have hInt : IntegrableOn f (Ioi X) :=
    (integrableOn_Ioi_rpow_of_lt (a := -(3 / 2 : ℝ)) (by norm_num) hX).congr_fun
      (fun z hz => (hR z hz).symm) measurableSet_Ioi
  have hExact : (∫ z in Ioi X, f z) = 2 / Real.sqrt X := by
    rw [setIntegral_congr_fun measurableSet_Ioi hR, integral_Ioi_rpow_of_lt (by norm_num) hX]
    rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num,
      Real.rpow_neg hX.le, ← Real.sqrt_eq_rpow]
    ring
  have h := reflected_Iic_integral f 0 (-X)
  simp only [zero_sub, neg_neg] at h
  refine ⟨h.1.mpr ((integrableOn_Ici_iff_integrableOn_Ioi (hb := enorm_ne_top)).2 hInt), ?_⟩
  exact h.2.trans (integral_Ici_eq_integral_Ioi.trans hExact)

private theorem airyVariance_near_slice {X c x : ℝ} (hc : 0 < c) (hx : -X < x) :
    IntegrableOn (fun y => 1 / (x - y + c) ^ 2) (Iic (-X)) ∧
      ((∫ y in Iic (-X), 1 / (x - y + c) ^ 2) = 1 / (x + X + c)) := by
  let a := x + X + c
  let f (z : ℝ) := 1 / z ^ 2
  have ha : 0 < a := by unfold a; linarith
  have hR (z : ℝ) (hz : z ∈ Ioi a) : f z = z ^ (-2 : ℝ) := by
    rw [Real.rpow_neg (ha.trans hz).le, Real.rpow_two]
    exact one_div _
  have hInt : IntegrableOn f (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) ha).congr_fun
      (fun z hz => (hR z hz).symm) measurableSet_Ioi
  have hExact : (∫ z in Ioi a, f z) = 1 / a := by
    rw [setIntegral_congr_fun measurableSet_Ioi hR, integral_Ioi_rpow_of_lt (by norm_num) ha]
    norm_num [one_div, Real.rpow_neg_one]
  have h := reflected_Iic_integral f (x + c) (-X)
  have hEq : x + c - -X = a := by unfold a; ring
  rw [hEq] at h
  have hF : (fun y => f (x + c - y)) = fun y => 1 / (x - y + c) ^ 2 := by
    funext y
    unfold f
    rw [show x + c - y = x - y + c by ring]
  rw [hF] at h
  refine ⟨h.1.mpr ((integrableOn_Ici_iff_integrableOn_Ioi (hb := enorm_ne_top)).2 hInt), ?_⟩
  exact h.2.trans (integral_Ici_eq_integral_Ioi.trans hExact)

private theorem airyVariance_outer_far {X : ℝ} (hX : 2 ≤ X) :
    IntegrableOn (fun x => 1 / Real.sqrt (-x)) (Ioo (-X) (-1)) ∧
      ((∫ x in Ioo (-X) (-1), 1 / Real.sqrt (-x)) ≤ 2 * Real.sqrt X) := by
  have hLe : -X ≤ -1 := by linarith
  let f (x : ℝ) := 1 / Real.sqrt (-x)
  have hNZ (x : ℝ) (hx : x ∈ Icc (-X) (-1)) : Real.sqrt (-x) ≠ 0 :=
    (Real.sqrt_pos.2 (by linarith [hx.2])).ne'
  have hC : ContinuousOn f (Icc (-X) (-1)) := by
    simp only [f, one_div]
    exact ((Real.continuous_sqrt.comp continuous_neg).continuousOn).inv₀ hNZ
  have hIt := hC.intervalIntegrable_of_Icc (μ := (volume : Measure ℝ)) hLe
  have hDeriv (x : ℝ) (hx : x ∈ uIcc (-X) (-1)) :
      HasDerivAt (fun y => -2 * Real.sqrt (-y)) (f x) x := by
    rw [uIcc_of_le hLe] at hx
    have hd := (Real.hasDerivAt_sqrt (x := -x) (by linarith [hx.2])).comp x ((hasDerivAt_id x).neg)
    convert hd.const_mul (-2 : ℝ) using 1
    · rfl
    try simp only [f, mul_neg, mul_one]
    have hs : 0 < Real.sqrt (-x) := Real.sqrt_pos.2 (by linarith [hx.2])
    field_simp
  have hCalc := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hIt
  rw [intervalIntegral.integral_of_le hLe, integral_Ioc_eq_integral_Ioo] at hCalc
  simp only [neg_neg, Real.sqrt_one, mul_one] at hCalc
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le hLe).1 hIt).mono_set Ioo_subset_Ioc_self, ?_⟩
  change (∫ x in Ioo (-X) (-1), f x) ≤ _
  rw [hCalc]
  linarith

private theorem airyVariance_outer_near {X : ℝ} (hX : 2 ≤ X) :
    let c := 1 / Real.sqrt X
    IntegrableOn (fun x => 1 / (x + X + c)) (Ioo (-X) (-1)) ∧
      ((∫ x in Ioo (-X) (-1), 1 / (x + X + c)) ≤ 1 + 2 * Real.log X) := by
  dsimp
  let c := 1 / Real.sqrt X
  have hX₁ : 1 ≤ X := by linarith
  have hxp : 0 < X := by linarith
  have hs : 0 < Real.sqrt X := Real.sqrt_pos.2 hxp
  have hc : 0 < c := by unfold c; positivity
  have hLe : -X ≤ -1 := by linarith
  let f (x : ℝ) := 1 / (x + X + c)
  have hDen {x : ℝ} (hx : x ∈ Icc (-X) (-1)) : 0 < x + X + c := by linarith [hx.1]
  have hC : ContinuousOn f (Icc (-X) (-1)) := by
    simp only [f, one_div]
    exact ((continuous_id.add continuous_const).add continuous_const).continuousOn.inv₀
      (fun _ hx => (hDen hx).ne')
  have hIt := hC.intervalIntegrable_of_Icc (μ := (volume : Measure ℝ)) hLe
  have hDeriv (x : ℝ) (hx : x ∈ uIcc (-X) (-1)) :
      HasDerivAt (fun y => Real.log (y + X + c)) (f x) x := by
    rw [uIcc_of_le hLe] at hx
    have h := (Real.hasDerivAt_log (hDen hx).ne').comp x (((hasDerivAt_id x).add_const X).add_const c)
    simpa only [f, Function.comp_def, id_eq, one_div, mul_one] using h
  have hCalc := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hIt
  rw [intervalIntegral.integral_of_le hLe, integral_Ioc_eq_integral_Ioo] at hCalc
  rw [neg_add_cancel, zero_add] at hCalc
  have hLogDiff : Real.log (-1 + X + c) - Real.log c ≤ 1 + 2 * Real.log X := by
    have hp : 0 < -1 + X + c := by linarith
    rw [← Real.log_div hp.ne' hc.ne']
    have hRatio : (-1 + X + c) / c ≤ 2 * X ^ 2 := by
      calc
        (-1 + X + c) / c ≤ (X + c) / c := div_le_div_of_nonneg_right (by linarith) hc.le
        _ = 1 + X * Real.sqrt X := by unfold c; field_simp; ring
        _ ≤ 2 * X ^ 2 := by
          have hsX : Real.sqrt X ≤ X := by
            calc
              _ ≤ Real.sqrt (X ^ 2) := Real.sqrt_le_sqrt
                (by nlinarith [mul_nonneg (sub_nonneg.mpr hX₁) hxp.le])
              _ = _ := Real.sqrt_sq hxp.le
          have hXX : 1 ≤ X ^ 2 := one_le_pow₀ hX₁
          nlinarith only [hXX, mul_le_mul_of_nonneg_left hsX hxp.le]
    apply (Real.log_le_log (div_pos hp hc) hRatio).trans
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity), Real.log_pow]
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    linarith
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le hLe).1 hIt).mono_set Ioo_subset_Ioc_self, ?_⟩
  change (∫ x in Ioo (-X) (-1), f x) ≤ _
  rw [hCalc]
  exact hLogDiff

private theorem airyKernel_sq_cross_integral_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X ≥ 2,
      (∫ z in Ioi (-X) ×ˢ Iic (-X), airyKernel z.1 z.2 ^ 2 ∂volume.prod volume) ≤
        C * (1 + Real.log X) := by
  obtain ⟨M, hM, hAi⟩ := ai_aiPrime_sq_negative_bounds
  obtain ⟨A, hA, hExp⟩ := ai_aiPrime_sq_exp_bounds
  refine ⟨96 * M ^ 2 + 16 * M * A * Real.exp 2, by positivity, fun X hX => ?_⟩
  let J (x : ℝ) := ∫ y in Iic (-X), airyKernel x y ^ 2
  let c := 1 / Real.sqrt X
  have hX₁ : 1 ≤ X := by linarith
  have hxp : 0 < X := by linarith
  have hs : 0 < Real.sqrt X := Real.sqrt_pos.2 hxp
  have hc : 0 < c := by unfold c; positivity
  have hs1 : 1 ≤ Real.sqrt X := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hX₁
  have hf := airyVariance_far_slice hxp
  have hJ : IntegrableOn J (Ioi (-X)) := by
    have hCross := integrableOn_airyKernel_sq_crossing (-X)
    rw [IntegrableOn, ← Measure.prod_restrict] at hCross
    exact hCross.integral_prod_left
  rw [setIntegral_prod _ (integrableOn_airyKernel_sq_crossing (-X))]
  change (∫ x in Ioi (-X), J x) ≤ _
  have hPosSub : Ici (-1 : ℝ) ⊆ Ioi (-X) := fun x hx => by
    rw [mem_Ioi]
    linarith [mem_Ici.mp hx]
  have hNegSub : Ioo (-X) (-1) ⊆ Ioi (-X) := Ioo_subset_Ioi_self
  have hJP := hJ.mono_set hPosSub
  have hJN := hJ.mono_set hNegSub
  have hUnion : Ioi (-X) = Ioo (-X) (-1) ∪ Ici (-1) := by
    ext x
    constructor
    · intro hx
      rcases lt_or_ge x (-1) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    · intro h
      rcases h with hn | hp
      · exact hNegSub hn
      · exact hPosSub hp
  have hDis : Disjoint (Ioo (-X) (-1)) (Ici (-1 : ℝ)) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact (not_lt_of_ge (mem_Ici.mp hy)) hx.2
  have hRight (x : ℝ) (hx : x ∈ Ici (-1 : ℝ)) :
      J x ≤ 32 * M * A * Real.exp (-2 * x) := by
    have hKInt : IntegrableOn (fun y => airyKernel x y ^ 2) (Iic (-X)) :=
      (integral_airyKernel_sq_eq_diag x).1.integrableOn
    let B := 16 * M * A * Real.exp (-2 * x)
    have hB : 0 ≤ B := by unfold B; positivity
    calc
      J x ≤ ∫ y in Iic (-X), B * (1 / ((-y) * Real.sqrt (-y))) := by
        apply setIntegral_mono_on hKInt (hf.1.const_mul B) measurableSet_Iic
        intro y hy
        have hy' : X ≤ -y := by linarith [mem_Iic.mp hy]
        have h := airyKernel_sq_right_neg_bound hM hA (mem_Ici.mp hx) (hX.trans hy') hAi hExp
        rw [neg_neg] at h
        simpa only [B, mul_one_div] using h
      _ = B * (2 / Real.sqrt X) := by rw [integral_const_mul, hf.2]
      _ ≤ B * 2 := mul_le_mul_of_nonneg_left (div_le_self (by norm_num) hs1) hB
      _ = _ := by unfold B; ring
  have hMiddle (x : ℝ) (hx : x ∈ Ioo (-X) (-1)) :
      J x ≤ (32 * M ^ 2 / Real.sqrt X) * (1 / Real.sqrt (-x)) +
        32 * M ^ 2 * (1 / (x + X + c)) := by
    have hKInt : IntegrableOn (fun y => airyKernel x y ^ 2) (Iic (-X)) :=
      (integral_airyKernel_sq_eq_diag x).1.integrableOn
    have hN := airyVariance_near_slice hc hx.1
    let F (y : ℝ) := (16 * M ^ 2 / Real.sqrt (-x)) * (1 / ((-y) * Real.sqrt (-y)))
    let G (y : ℝ) := 32 * M ^ 2 * (1 / (x - y + c) ^ 2)
    have hF : IntegrableOn F (Iic (-X)) := hf.1.const_mul _
    have hG : IntegrableOn G (Iic (-X)) := hN.1.const_mul _
    calc
      J x ≤ ∫ y in Iic (-X), F y + G y := by
        apply setIntegral_mono_on hKInt (hF.add hG) measurableSet_Iic
        intro y hy
        let u := -x
        let v := -y
        have hu : 1 ≤ u := by unfold u; linarith [hx.2]
        have huX : u < X := by unfold u; linarith [hx.1]
        have hv : X ≤ v := by unfold v; linarith [mem_Iic.mp hy]
        by_cases hFar : 2 * u ≤ v
        · have h : airyKernel x y ^ 2 ≤ 16 * M ^ 2 / (Real.sqrt u * (v * Real.sqrt v)) := by
            simpa only [u, v, neg_neg] using airyKernel_sq_neg_neg_far hM hu hFar hAi
          have hQ : 16 * M ^ 2 / (Real.sqrt u * (v * Real.sqrt v)) = F y := by
            unfold F u v
            rw [mul_one_div, div_div]
          rw [hQ] at h
          have hGy : 0 ≤ G y :=
            mul_nonneg (by positivity : 0 ≤ 32 * M ^ 2) (one_div_nonneg.mpr (sq_nonneg _))
          exact h.trans (le_add_of_nonneg_right hGy)
        · have huN : X / 2 ≤ u := by linarith [lt_of_not_ge hFar]
          have hvN : v ≤ 2 * X := by linarith [lt_of_not_ge hFar]
          have h : airyKernel x y ^ 2 ≤ 8 * M ^ 2 * min X (1 / (x - y) ^ 2) := by
            have hArg : v - u = x - y := by unfold v u; ring
            simpa only [hArg, u, v, neg_neg] using airyKernel_sq_neg_neg_near hM hX huN huX hv hvN hAi
          have hCap := min_invSq_le_shifted hxp (show 0 < x - y by linarith [hx.1, mem_Iic.mp hy])
          have hGle : airyKernel x y ^ 2 ≤ G y := by
            refine (h.trans (mul_le_mul_of_nonneg_left hCap (by positivity))).trans_eq ?_
            unfold G c
            ring
          have hxPos : 0 < -x := by linarith [hx.2]
          have hyPos : 0 < -y := by linarith [mem_Iic.mp hy]
          have hFy : 0 ≤ F y :=
            mul_nonneg (by positivity : 0 ≤ 16 * M ^ 2 / Real.sqrt (-x))
              (one_div_nonneg.mpr (mul_nonneg hyPos.le (Real.sqrt_nonneg _)))
          exact hGle.trans (le_add_of_nonneg_left hFy)
      _ = (16 * M ^ 2 / Real.sqrt (-x)) * (2 / Real.sqrt X) +
          (32 * M ^ 2) * (1 / (x + X + c)) := by
        rw [integral_add hF hG]
        unfold F G
        rw [integral_const_mul, hf.2, integral_const_mul, hN.2]
      _ = _ := by ring
  have hPosInt : IntegrableOn (fun x => Real.exp (-2 * x)) (Ici (-1)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (hb := enorm_ne_top)).2
      (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) (-1))
  have hJPos : (∫ x in Ici (-1 : ℝ), J x) ≤ 16 * M * A * Real.exp 2 := by
    calc
      _ ≤ ∫ x in Ici (-1 : ℝ), (32 * M * A) * Real.exp (-2 * x) :=
        setIntegral_mono_on hJP (hPosInt.const_mul _) measurableSet_Ici hRight
      _ = _ := by
        rw [integral_const_mul, integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0)]
        norm_num
        ring
  have hMidFar := airyVariance_outer_far hX
  have hMidNear := airyVariance_outer_near hX
  let F (x : ℝ) := (32 * M ^ 2 / Real.sqrt X) * (1 / Real.sqrt (-x))
  let G (x : ℝ) := 32 * M ^ 2 * (1 / (x + X + c))
  have hF : IntegrableOn F (Ioo (-X) (-1)) := hMidFar.1.const_mul _
  have hG : IntegrableOn G (Ioo (-X) (-1)) := hMidNear.1.const_mul _
  have hJNeg : (∫ x in Ioo (-X) (-1), J x) ≤ 64 * M ^ 2 + 32 * M ^ 2 * (1 + 2 * Real.log X) := by
    calc
      _ ≤ ∫ x in Ioo (-X) (-1), F x + G x :=
        setIntegral_mono_on hJN (hF.add hG) measurableSet_Ioo hMiddle
      _ ≤ (32 * M ^ 2 / Real.sqrt X) * (2 * Real.sqrt X) +
          32 * M ^ 2 * (1 + 2 * Real.log X) := by
        rw [integral_add hF hG]
        unfold F G
        rw [integral_const_mul, integral_const_mul]
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hMidFar.2 (by positivity)
        · exact mul_le_mul_of_nonneg_left hMidNear.2 (by positivity)
      _ = _ := by field_simp; ring
  rw [hUnion, setIntegral_union hDis measurableSet_Ici hJN hJP]
  refine (add_le_add hJNeg hJPos).trans ?_
  have hLog : 0 ≤ Real.log X := Real.log_nonneg hX₁
  nlinarith only [mul_nonneg (sq_nonneg M) hLog,
    mul_nonneg (mul_nonneg (mul_nonneg hM hA) (Real.exp_nonneg 2)) hLog]

/-- The variance of the fixed-time Airy count is at most logarithmic in the depth. -/
theorem airyCountAbove_variance_log_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ : Measure Ensemble}, IsStationaryAiryLaw μ → ∀ t X : ℝ, 2 ≤ X →
      variance (fun L => (airyCountAbove t (-X) L).toReal) μ ≤ C * (1 + Real.log X) := by
  obtain ⟨C, hC, h⟩ := airyKernel_sq_cross_integral_bound
  refine ⟨C, hC, fun {μ} hμ t X hX => ?_⟩
  rw [airyCountAbove_variance_eq_crossing hμ t]
  exact h X hX

end

end AggarwalHuang
