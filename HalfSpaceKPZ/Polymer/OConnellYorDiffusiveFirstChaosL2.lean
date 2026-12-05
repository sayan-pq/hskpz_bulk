module

public import HalfSpaceKPZ.Polymer.OConnellYorDiffusiveFirstChaos
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Data.Nat.Choose.Sum
import HalfSpaceKPZ.Heat.TimeIntegrability

/-! # Conservation of mass and the order-one diffusive convergence -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology InnerProductSpace

namespace HalfSpaceKPZ.Polymer

@[expose] noncomputable def oyDiffusiveSpatialCell (N j : ℕ) (q : ℝ) : Set ℝ :=
  {z | oyDiffusiveRank N z q = (j:ℤ)}

private theorem oyDiffusiveSpatialCell_eq (N j : ℕ) (q : ℝ) (hN : 0 < N) :
    oyDiffusiveSpatialCell N j q =
      Ico (((j:ℝ)-(N:ℝ)^2+(N:ℝ)*q)/√(N:ℝ))
        (((j:ℝ)+1-(N:ℝ)^2+(N:ℝ)*q)/√(N:ℝ)) := by
  have hRoot : 0 < √(N:ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr hN)
  ext z
  change ⌊(N:ℝ)^2+√(N:ℝ)*z-(N:ℝ)*q⌋ = (j:ℤ) ↔ _
  rw [Int.floor_eq_iff]
  simp only [Int.cast_natCast,mem_Ico,div_le_iff₀ hRoot,lt_div_iff₀ hRoot]
  constructor
  · rintro ⟨h₀,h₁⟩
    constructor <;> linarith
  · rintro ⟨h₀,h₁⟩
    constructor <;> linarith

theorem volume_oyDiffusiveSpatialCell (N j : ℕ) (q : ℝ) (hN : 0 < N) :
    volume (oyDiffusiveSpatialCell N j q) = ENNReal.ofReal (√(N:ℝ))⁻¹ := by
  rw [oyDiffusiveSpatialCell_eq N j q hN,Real.volume_Ico]
  congr 1
  ring

theorem measurableSet_oyDiffusiveSpatialCell (N j : ℕ) (q : ℝ) (hN : 0 < N) :
    MeasurableSet (oyDiffusiveSpatialCell N j q) := by
  rw [oyDiffusiveSpatialCell_eq N j q hN]
  exact measurableSet_Ico

private theorem oyDiffusiveFirstCoefficient_eq_cell_sum {N : ℕ} {t x y q : ℝ} (hq : q ∈ Ioo 0 t)
    (hBase : 0 ≤ oyDiffusiveRank N y t) (hRank : oyDiffusiveRank N y t ≤ oyDiffusiveRank N x 0)
    (z : ℝ) :
    oyDiffusiveFirstCoefficient N t x y (z,q) =
      ∑ m ∈ Finset.range (oyDiffusiveCount N 0 x t y+1),
        (√(N:ℝ)*oyBinomialBridgeMass m (oyDiffusiveCount N 0 x t y-m) q t) *
        (oyDiffusiveSpatialCell N ((oyDiffusiveRank N y t).toNat+
          (oyDiffusiveCount N 0 x t y-m)) q).indicator 1 z := by
  let B := oyDiffusiveRank N y t
  let A := oyDiffusiveRank N x 0
  let J := oyDiffusiveRank N z q
  let k := oyDiffusiveCount N 0 x t y
  have hk : k = (A-B).toNat := rfl
  have hcell (j : ℕ) (hj : j ≤ k)
      (hz : z ∈ oyDiffusiveSpatialCell N (B.toNat+(k-j)) q) :
      B ≤ J ∧ J ≤ A ∧ (A-J).toNat = j := by
    change J = ((B.toNat+(k-j):ℕ):ℤ) at hz
    omega
  by_cases hz : B ≤ J ∧ J ≤ A
  · let m := (A-J).toNat
    have hm : m ≤ k := by dsimp only [m]; omega
    have hJn : (J-B).toNat = k-m := by dsimp only [m]; omega
    have hMember : z ∈ oyDiffusiveSpatialCell N (B.toNat+(k-m)) q := by
      change J = ((B.toNat+(k-m):ℕ):ℤ)
      dsimp only [m]
      omega
    have hAdmissible : q ∈ Ioo 0 t ∧ 0 ≤ oyDiffusiveRank N y t ∧
        oyDiffusiveRank N y t ≤ oyDiffusiveRank N z q ∧
        oyDiffusiveRank N z q ≤ oyDiffusiveRank N x 0 := ⟨hq,hBase,hz.1,hz.2⟩
    unfold oyDiffusiveFirstCoefficient
    rw [ite_eq_left hAdmissible]
    change √(N:ℝ)*oyBinomialBridgeMass m (J-B).toNat q t =
      ∑ j ∈ Finset.range (k+1), (√(N:ℝ)*oyBinomialBridgeMass j (k-j) q t) *
        (oyDiffusiveSpatialCell N (B.toNat+(k-j)) q).indicator 1 z
    rw [hJn,Finset.sum_eq_single m,indicator_of_mem hMember]
    · simp
    · intro j hj hne
      have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hNot : z ∉ oyDiffusiveSpatialCell N (B.toNat+(k-j)) q := by
        intro hz'
        exact hne (hcell j hj' hz').2.2.symm
      rw [indicator_of_notMem hNot,mul_zero]
    · intro h
      exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).elim
  · have hNo : ¬(q ∈ Ioo 0 t ∧ 0 ≤ oyDiffusiveRank N y t ∧
        oyDiffusiveRank N y t ≤ oyDiffusiveRank N z q ∧
        oyDiffusiveRank N z q ≤ oyDiffusiveRank N x 0) := fun h ↦ hz h.2.2
    unfold oyDiffusiveFirstCoefficient
    rw [ite_eq_right hNo]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hNot : z ∉ oyDiffusiveSpatialCell N (B.toNat+(k-j)) q :=
      fun hz' ↦ hz ⟨(hcell j hj' hz').1,(hcell j hj' hz').2.1⟩
    rw [indicator_of_notMem hNot,mul_zero]

/-- The rescaled bridge coefficient is an integrable density of mass
exactly one in space at each interior time. -/
theorem integrable_integral_oyDiffusiveFirstCoefficient_space {N : ℕ} (hN : 0 < N)
    {t x y q : ℝ} (hq : q ∈ Ioo 0 t) (hBase : 0 ≤ oyDiffusiveRank N y t)
    (hRank : oyDiffusiveRank N y t ≤ oyDiffusiveRank N x 0) :
    Integrable (fun z : ℝ ↦ oyDiffusiveFirstCoefficient N t x y (z,q)) ∧
      (∫ z : ℝ, oyDiffusiveFirstCoefficient N t x y (z,q)) = 1 := by
  let k := oyDiffusiveCount N 0 x t y
  let B := (oyDiffusiveRank N y t).toNat
  let S (j : ℕ) := oyDiffusiveSpatialCell N (B+(k-j)) q
  have hCellMeas (j : ℕ) : MeasurableSet (S j) := measurableSet_oyDiffusiveSpatialCell N _ q hN
  have hCellVol (j : ℕ) : volume (S j) = ENNReal.ofReal (√(N:ℝ))⁻¹ :=
    volume_oyDiffusiveSpatialCell N _ q hN
  have hI (j : ℕ) : Integrable (fun z : ℝ ↦
      (√(N:ℝ)*oyBinomialBridgeMass j (k-j) q t)*(S j).indicator 1 z) :=
    ((integrableOn_const (C := (1:ℝ)) (μ := volume) (s := S j)
      (by rw [hCellVol]; exact ENNReal.ofReal_ne_top)).integrable_indicator (hCellMeas j)).const_mul _
  have hSum : (∑ j ∈ Finset.range (k+1), oyBinomialBridgeMass j (k-j) q t) = 1 := by
    calc
      _ = ((q/t)+((t-q)/t))^k := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [oyBinomialBridgeMass,Nat.add_sub_of_le hle]
        ring
      _ = 1 := by
        have ht : 0 < t := hq.1.trans hq.2
        rw [← add_div,show q+(t-q)=t by ring,div_self ht.ne',one_pow]
  simp_rw [oyDiffusiveFirstCoefficient_eq_cell_sum hq hBase hRank]
  refine ⟨integrable_finsetSum _ (fun j _ ↦ hI j),?_⟩
  rw [integral_finsetSum _ (fun j _ ↦ hI j)]
  rw [← hSum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  change (∫ z : ℝ, (√(N:ℝ)*oyBinomialBridgeMass j (k-j) q t)*(S j).indicator 1 z) = _
  rw [integral_const_mul,integral_indicator_one (hCellMeas j),measureReal_def,hCellVol,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hRoot : 0 < √(N:ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr hN)
  field_simp [hRoot.ne']

private theorem measurable_oyDiffusiveFirstCoefficient (N : ℕ) (t x y : ℝ) :
    Measurable (oyDiffusiveFirstCoefficient N t x y) := by
  have hRank : Measurable (fun p : ℝ × ℝ ↦ oyDiffusiveRank N p.1 p.2) :=
    Int.measurable_floor.comp (measurable_fst.comp (measurable_oyDiffusivePoint N))
  have hCountL : Measurable (fun p : ℝ × ℝ ↦ oyDiffusiveCount N 0 x p.2 p.1) :=
    (measurable_of_countable Int.toNat).comp (measurable_const.sub hRank)
  have hCountR : Measurable (fun p : ℝ × ℝ ↦ oyDiffusiveCount N p.2 p.1 t y) :=
    (measurable_of_countable Int.toNat).comp (hRank.sub measurable_const)
  have hChoose : Measurable (fun p : ℝ × ℝ ↦
      ((oyDiffusiveCount N 0 x p.2 p.1+oyDiffusiveCount N p.2 p.1 t y).choose
        (oyDiffusiveCount N 0 x p.2 p.1):ℝ)) :=
    (measurable_of_countable fun q : ℕ × ℕ ↦ ((q.1+q.2).choose q.1:ℝ)).comp
      (hCountL.prodMk hCountR)
  have hTime : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioo 0 t ∧ 0 ≤ oyDiffusiveRank N y t ∧
      oyDiffusiveRank N y t ≤ oyDiffusiveRank N p.1 p.2 ∧
      oyDiffusiveRank N p.1 p.2 ≤ oyDiffusiveRank N x 0} :=
    (measurableSet_Ioo.preimage measurable_snd).inter
      ((measurableSet_le (f := fun _ : ℝ × ℝ ↦ (0:ℤ)) (g := fun _ ↦ oyDiffusiveRank N y t)
        measurable_const measurable_const).inter ((measurableSet_le measurable_const hRank).inter
        (measurableSet_le hRank measurable_const)))
  unfold oyDiffusiveFirstCoefficient oyBinomialBridgeMass
  refine Measurable.ite hTime (Measurable.const_mul ?_ _) measurable_const
  exact ((hChoose.mul ((measurable_snd.div_const t).pow hCountL)).mul
    (((measurable_const.sub measurable_snd).div_const t).pow hCountR))

private theorem oyDiffusiveFirstCoefficient_nonneg (N : ℕ) (t x y : ℝ) (p : ℝ × ℝ) :
    0 ≤ oyDiffusiveFirstCoefficient N t x y p := by
  unfold oyDiffusiveFirstCoefficient
  split
  next h =>
    have hp := h.1.1.le
    have hq := sub_nonneg.mpr h.1.2.le
    have ht := (h.1.1.trans h.1.2).le
    unfold oyBinomialBridgeMass
    positivity
  next _ => exact le_rfl

private noncomputable def oyNormalizedSHEFirstCoefficient (t x y : ℝ) (p : ℝ × ℝ) : ℝ :=
  firstSHEIntegrand 0 x t y p/heatKernel t.toNNReal (y-x)

private theorem measurable_oyNormalizedSHEFirstCoefficient (t x y : ℝ) :
    Measurable (oyNormalizedSHEFirstCoefficient t x y) := by
  unfold oyNormalizedSHEFirstCoefficient firstSHEIntegrand
  refine Measurable.div_const (Measurable.ite (measurableSet_Ioo.preimage measurable_snd) ?_ measurable_const) _
  have hK : Measurable (fun p : ℝ × ℝ ↦
      heatKernel (p.2-0).toNNReal (p.1-x)) :=
    measurable_heatKernel.comp
      (((measurable_snd.sub_const 0).real_toNNReal).prodMk (measurable_fst.sub_const x))
  have hL : Measurable (fun p : ℝ × ℝ ↦
      heatKernel (t-p.2).toNNReal (y-p.1)) :=
    measurable_heatKernel.comp
      (((measurable_const.sub measurable_snd).real_toNNReal).prodMk
        (measurable_const.sub measurable_fst))
  exact hK.mul hL

private theorem oyNormalizedSHEFirstCoefficient_nonneg (t x y : ℝ) (p : ℝ × ℝ) :
    0 ≤ oyNormalizedSHEFirstCoefficient t x y p := by
  apply div_nonneg _ (heatKernel_nonneg ..)
  unfold firstSHEIntegrand
  split
  · exact mul_nonneg (heatKernel_nonneg ..) (heatKernel_nonneg ..)
  · exact le_rfl

private theorem integrable_integral_oyNormalizedSHEFirstCoefficient_space
    {t q : ℝ} (hq : q ∈ Ioo 0 t) (x y : ℝ) :
    Integrable (fun z : ℝ ↦ oyNormalizedSHEFirstCoefficient t x y (z,q)) ∧
      (∫ z : ℝ, oyNormalizedSHEFirstCoefficient t x y (z,q)) = 1 := by
  have ht := hq.1.trans hq.2
  have hPos := heatKernel_pos (Real.toNNReal_pos.mpr ht).ne' (y-x)
  have hL : q.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hq.1).ne'
  have hR : (t-q).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sub_pos.mpr hq.2)).ne'
  have hSum : q.toNNReal + (t-q).toNNReal = t.toNNReal := by
    rw [← Real.toNNReal_add hq.1.le (sub_nonneg.mpr hq.2.le)]
    congr 1
    ring
  simp only [oyNormalizedSHEFirstCoefficient,firstSHEIntegrand,ite_eq_left hq,sub_zero]
  refine ⟨(integrable_heatKernel_between hL hR x y).div_const _,?_⟩
  rw [integral_div,integral_heatKernel_between hL hR x y,hSum,div_self hPos.ne']

private noncomputable def oyDiffusiveTimeWeight (t : ℝ) (q : ℝ) : ℝ :=
  (Ioo 0 t).indicator (fun q ↦ (√q*√(t-q))⁻¹) q

private theorem oyDiffusiveTimeWeight_nonneg (t q : ℝ) : 0 ≤ oyDiffusiveTimeWeight t q := by
  by_cases h : q ∈ Ioo 0 t
  · rw [oyDiffusiveTimeWeight,indicator_of_mem h]
    positivity
  · rw [oyDiffusiveTimeWeight,indicator_of_notMem h]

private theorem integrable_oyDiffusiveTimeWeight {t : ℝ} (ht : 0 < t) :
    Integrable (oyDiffusiveTimeWeight t) := by
  have h := integrableOn_Ioo_inv_sqrt_mul_inv_sqrt ht
  simp only [sub_zero,← mul_inv] at h
  exact h.integrable_indicator measurableSet_Ioo

private theorem oyNormalizedSHEFirstCoefficient_le_timeWeight {t : ℝ} (x y : ℝ)
    (p : ℝ × ℝ) :
    oyNormalizedSHEFirstCoefficient t x y p ≤
      (heatKernel t.toNNReal (y-x))⁻¹*oyDiffusiveTimeWeight t p.2 := by
  have hK (a : ℝ) (ha : 0 < a) (z : ℝ) : heatKernel a.toNNReal z ≤ (√a)⁻¹ := by
    have h := heatKernel_le_inv_sqrt_of_time_ge (v := a.toNNReal) ha
      (Real.coe_toNNReal _ ha.le).ge z
    have hπ : a ≤ 2*Real.pi*a := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show (1:ℝ) ≤ 2*Real.pi by linarith [Real.two_le_pi]) ha.le
    exact h.trans (inv_anti₀ (Real.sqrt_pos.2 ha) (Real.sqrt_le_sqrt hπ))
  by_cases hq : p.2 ∈ Ioo 0 t
  · simp only [oyNormalizedSHEFirstCoefficient,firstSHEIntegrand,ite_eq_left hq,sub_zero,
      oyDiffusiveTimeWeight,indicator_of_mem hq]
    rw [mul_inv,div_eq_mul_inv,mul_comm (heatKernel t.toNNReal (y-x))⁻¹]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hK _ hq.1 _) (hK _ (sub_pos.mpr hq.2) _)
        (heatKernel_nonneg ..) (by positivity)) (inv_nonneg.mpr (heatKernel_nonneg ..))
  · simp [oyNormalizedSHEFirstCoefficient,firstSHEIntegrand,oyDiffusiveTimeWeight,hq]

theorem tendsto_integral_sq_sub_of_weighted_mass {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : ℕ → X → ℝ} {g w : X → ℝ} (mf : ∀ n, Measurable (f n))
    (mg : Measurable g) (mw : Measurable w) (hf₀ : ∀ n p, 0 ≤ f n p) (hg₀ : ∀ p, 0 ≤ g p)
    (hw₀ : ∀ p, 0 ≤ w p) (hWG : Integrable (fun p ↦ w p*g p) μ)
    (hMass : ∀ᶠ n in atTop, Integrable (fun p ↦ w p*f n p) μ ∧
      (∫ p, w p*f n p ∂μ) = ∫ p, w p*g p ∂μ)
    (hLim : ∀ p, Tendsto (fun n ↦ f n p) atTop (𝓝 (g p)))
    {C : ℝ} (hg : ∀ p, g p ≤ C*w p)
    (hf : ∀ᶠ n in atTop, ∀ p, f n p ≤ C*w p) :
    (∀ᶠ n in atTop, Integrable (fun p ↦ (f n p-g p)^2) μ) ∧
      Tendsto (fun n ↦ ∫ p, (f n p-g p)^2 ∂μ) atTop (𝓝 0) := by
  let F (n : ℕ) (p : X) := w p*f n p
  let G (p : X) := w p*g p
  let H (n : ℕ) (p : X) := min (F n p) (G p)
  have hF₀ (n : ℕ) (p : X) : 0 ≤ F n p := mul_nonneg (hw₀ p) (hf₀ n p)
  have hG₀ (p : X) : 0 ≤ G p := mul_nonneg (hw₀ p) (hg₀ p)
  have mm (n : ℕ) : Measurable (H n) := (mw.mul (mf n)).min (mw.mul mg)
  have hHB (n : ℕ) (p : X) : ‖H n p‖ ≤ G p := by
    rw [Real.norm_of_nonneg (le_min (hF₀ n p) (hG₀ p))]
    exact min_le_right _ _
  have hHI (n : ℕ) : Integrable (H n) μ :=
    hWG.mono' (mm n).aestronglyMeasurable (ae_of_all _ (hHB n))
  have hHlim : Tendsto (fun n ↦ ∫ p, H n p ∂μ) atTop (𝓝 (∫ p, G p ∂μ)) :=
    tendsto_integral_of_dominated_convergence G (fun n ↦ (mm n).aestronglyMeasurable)
      hWG (fun n ↦ ae_of_all _ (hHB n)) (ae_of_all _ fun p ↦ by
        have h := ((hLim p).const_mul (w p)).min (tendsto_const_nhds (x := G p))
        simpa only [F,G,H,min_self] using h)
  have hAbs (n : ℕ) (p : X) : w p*|f n p-g p| = F n p+G p-2*H n p := by
    unfold F G H
    rcases le_total (f n p) (g p) with he | he
    · rw [abs_of_nonpos (sub_nonpos.mpr he),min_eq_left (mul_le_mul_of_nonneg_left he (hw₀ p))]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr he),min_eq_right (mul_le_mul_of_nonneg_left he (hw₀ p))]
      ring
  have hTV : Tendsto (fun n ↦ ∫ p, w p*|f n p-g p| ∂μ) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := 2*(∫ p, G p ∂μ))).sub (hHlim.const_mul 2)
    simp only [sub_self] at h
    apply h.congr'
    filter_upwards [hMass] with n hn
    have hI : Integrable (F n) μ := hn.1
    have hGI : Integrable G μ := hWG
    have hAdd : Integrable (fun p ↦ F n p+G p) μ := hI.add hGI
    have hMul : Integrable (fun p ↦ 2*H n p) μ := (hHI n).const_mul 2
    simp_rw [hAbs n]
    rw [integral_sub hAdd hMul,integral_add hI hGI,
      integral_const_mul,show (∫ p, F n p ∂μ) = ∫ p, G p ∂μ from hn.2]
    ring
  have hWeighted : ∀ᶠ n in atTop, Integrable (fun p ↦ w p*|f n p-g p|) μ := by
    filter_upwards [hMass] with n hn
    exact ((hn.1.add hWG).sub ((hHI n).const_mul 2)).congr (ae_of_all _ fun p ↦ (hAbs n p).symm)
  have hSq (n : ℕ) (hn : ∀ p, f n p ≤ C*w p) (p : X) :
      (f n p-g p)^2 ≤ C*(w p*|f n p-g p|) := by
    have habs : |f n p-g p| ≤ C*w p := by
      rw [abs_le]
      exact ⟨by linarith [hf₀ n p,hg p],by linarith [hg₀ p,hn p]⟩
    calc
      _ = |f n p-g p| * |f n p-g p| := by rw [← pow_two,sq_abs]
      _ ≤ (C*w p)*|f n p-g p| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
      _ = _ := by ring
  have hSqI : ∀ᶠ n in atTop, Integrable (fun p ↦ (f n p-g p)^2) μ := by
    filter_upwards [hWeighted,hf] with n hI hn
    apply (hI.const_mul C).mono' (((mf n).sub mg).pow_const 2).aestronglyMeasurable
    exact ae_of_all _ fun p ↦ by
      change ‖(f n p-g p)^2‖ ≤ _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hSq n hn p
  refine ⟨hSqI,?_⟩
  have hUpper : Tendsto (fun n ↦ C*(∫ p, w p*|f n p-g p| ∂μ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hTV.const_mul C
  refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ hUpper
  filter_upwards [hSqI,hWeighted,hf] with n hI hw hn
  rw [← integral_const_mul]
  exact integral_mono hI (hw.const_mul C) (hSq n hn)

private theorem measurable_oyDiffusiveTimeWeight (t : ℝ) : Measurable (oyDiffusiveTimeWeight t) := by
  unfold oyDiffusiveTimeWeight
  exact ((Real.continuous_sqrt.measurable.mul
    (Real.continuous_sqrt.measurable.comp (measurable_const.sub measurable_id))).inv).indicator
    measurableSet_Ioo

private theorem integrable_weighted_of_spatial_mass_one {t : ℝ} (ht : 0 < t)
    {F : ℝ × ℝ → ℝ} (hM : Measurable F) (h₀ : ∀ p, 0 ≤ F p)
    (hMass : ∀ q ∈ Ioo 0 t, Integrable (fun z : ℝ ↦ F (z,q)) ∧
      (∫ z : ℝ, F (z,q)) = 1) :
    Integrable (fun p : ℝ × ℝ ↦ oyDiffusiveTimeWeight t p.2*F p) ∧
      (∫ p : ℝ × ℝ, oyDiffusiveTimeWeight t p.2*F p) = ∫ q : ℝ, oyDiffusiveTimeWeight t q := by
  let W := oyDiffusiveTimeWeight t
  let G (p : ℝ × ℝ) := W p.2 * F p
  have hW : Integrable W := integrable_oyDiffusiveTimeWeight ht
  have hWM : Measurable W := measurable_oyDiffusiveTimeWeight t
  have hOut (q : ℝ) (hq : q ∉ Ioo 0 t) : W q = 0 :=
    indicator_of_notMem hq _
  have hSecI (q : ℝ) : Integrable (fun z : ℝ ↦ G (z,q)) := by
    by_cases hq : q ∈ Ioo 0 t
    · exact (hMass q hq).1.const_mul (W q)
    · change Integrable (fun z : ℝ ↦ W q * F (z,q))
      simp only [hOut q hq,zero_mul]
      exact integrable_zero _ _ _
  have hSec (q : ℝ) : (∫ z : ℝ, G (z,q)) = W q := by
    change (∫ z : ℝ, W q * F (z,q)) = _
    rw [integral_const_mul]
    by_cases hq : q ∈ Ioo 0 t
    · rw [(hMass q hq).2,mul_one]
    · rw [hOut q hq,zero_mul]
  have hGM : Measurable G := (hWM.comp measurable_snd).mul hM
  have hI : Integrable G := by
    refine (integrable_prod_iff' hGM.aestronglyMeasurable).mpr
      ⟨ae_of_all _ hSecI,hW.congr (ae_of_all _ fun q ↦ ?_)⟩
    have hz (z : ℝ) : 0 ≤ G (z,q) := mul_nonneg (oyDiffusiveTimeWeight_nonneg t q) (h₀ _)
    simp_rw [fun z : ℝ ↦ Real.norm_of_nonneg (hz z)]
    exact (hSec q).symm
  exact ⟨hI,(integral_prod_symm G hI).trans (integral_congr_ae (ae_of_all _ hSec))⟩

theorem eventually_oyDiffusiveEndpointRanks {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧ 0 ≤ oyDiffusiveRank N y t ∧
      oyDiffusiveRank N y t ≤ oyDiffusiveRank N x 0 := by
  have hq : t/2 ∈ Ioo 0 t := ⟨by linarith,by linarith⟩
  have h₁ : 0 < (t/2).toNNReal := Real.toNNReal_pos.mpr hq.1
  have h₂ : 0 < (t-t/2).toNNReal := Real.toNNReal_pos.mpr (sub_pos.mpr hq.2)
  have hD : 0 < heatKernel t.toNNReal (y-x) := heatKernel_pos (Real.toNNReal_pos.mpr ht).ne' _
  have hPos : 0 < firstSHEIntegrand 0 x t y (0,t/2)/heatKernel t.toNNReal (y-x) := by
    simp only [firstSHEIntegrand,ite_eq_left hq,sub_zero]
    exact div_pos (mul_pos (heatKernel_pos h₁.ne' _) (heatKernel_pos h₂.ne' _)) hD
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_oyDiffusiveFirstCoefficient (x := x) (y := y) (z := 0) hq).eventually_const_lt hPos]
    with N hN hF
  unfold oyDiffusiveFirstCoefficient at hF
  split at hF
  next h => exact ⟨hN,h.2.1,h.2.2.1.trans h.2.2.2⟩
  next _ => exact (lt_irrefl _ hF).elim

private theorem tendsto_integral_sq_sub_oyDiffusiveFirstCoefficient {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    (∀ᶠ N : ℕ in atTop, Integrable (fun p : ℝ × ℝ ↦
      (oyDiffusiveFirstCoefficient N t x y p-oyNormalizedSHEFirstCoefficient t x y p)^2)) ∧
    Tendsto (fun N : ℕ ↦ ∫ p : ℝ × ℝ,
      (oyDiffusiveFirstCoefficient N t x y p-oyNormalizedSHEFirstCoefficient t x y p)^2)
      atTop (𝓝 0) := by
  let F (N : ℕ) := oyDiffusiveFirstCoefficient N t x y
  let G := oyNormalizedSHEFirstCoefficient t x y
  let W (p : ℝ × ℝ) := oyDiffusiveTimeWeight t p.2
  have hWM : Measurable W := (measurable_oyDiffusiveTimeWeight t).comp measurable_snd
  have hWF (N : ℕ) (p : ℝ × ℝ) (hq : p.2 ∉ Ioo 0 t) : F N p = 0 := by
    unfold F oyDiffusiveFirstCoefficient
    exact ite_eq_right (fun h ↦ hq h.1)
  have hWG (p : ℝ × ℝ) (hq : p.2 ∉ Ioo 0 t) : G p = 0 := by
    simp [G,oyNormalizedSHEFirstCoefficient,firstSHEIntegrand,hq]
  have hMF (N : ℕ) : Measurable (F N) := measurable_oyDiffusiveFirstCoefficient N t x y
  have hMG : Measurable G := measurable_oyNormalizedSHEFirstCoefficient t x y
  have hF₀ (N : ℕ) (p : ℝ × ℝ) : 0 ≤ F N p := oyDiffusiveFirstCoefficient_nonneg N t x y p
  have hG₀ (p : ℝ × ℝ) : 0 ≤ G p := oyNormalizedSHEFirstCoefficient_nonneg t x y p
  have ⟨hGI,hGM⟩ := integrable_weighted_of_spatial_mass_one ht hMG hG₀
    (fun _ hq ↦ integrable_integral_oyNormalizedSHEFirstCoefficient_space hq x y)
  have hMass : ∀ᶠ N in atTop, Integrable (fun p ↦ W p*F N p) ∧
      (∫ p, W p*F N p) = ∫ p, W p*G p := by
    filter_upwards [eventually_oyDiffusiveEndpointRanks ht x y] with N hRank
    have ⟨hI,hM⟩ := integrable_weighted_of_spatial_mass_one ht (hMF N) (hF₀ N)
      (fun _ hq ↦ integrable_integral_oyDiffusiveFirstCoefficient_space hRank.1 hq hRank.2.1 hRank.2.2)
    exact ⟨hI,hM.trans hGM.symm⟩
  have hLim (p : ℝ × ℝ) : Tendsto (fun N ↦ F N p) atTop (𝓝 (G p)) := by
    by_cases hq : p.2 ∈ Ioo 0 t
    · exact tendsto_oyDiffusiveFirstCoefficient hq
    · simp_rw [hWF _ _ hq,hWG _ hq]
      exact tendsto_const_nhds
  obtain ⟨C,hC,hB⟩ := exists_oyDiffusiveFirstCoefficient_uniform_bound ht x y
  let C₀ := max C (heatKernel t.toNNReal (y-x))⁻¹
  have hGb (p : ℝ × ℝ) : G p ≤ C₀*W p :=
    (oyNormalizedSHEFirstCoefficient_le_timeWeight x y p).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (oyDiffusiveTimeWeight_nonneg _ _))
  have hFb : ∀ᶠ N in atTop, ∀ p, F N p ≤ C₀*W p := by
    filter_upwards [hB] with N hN
    intro p
    by_cases hq : p.2 ∈ Ioo 0 t
    · exact ((hN p.1 p.2 hq).2.trans_eq (by
        simp only [W,oyDiffusiveTimeWeight,indicator_of_mem hq,div_eq_mul_inv])).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (oyDiffusiveTimeWeight_nonneg _ _))
    · rw [hWF _ _ hq]
      exact mul_nonneg (hC.le.trans (le_max_left _ _)) (oyDiffusiveTimeWeight_nonneg _ _)
  exact tendsto_integral_sq_sub_of_weighted_mass hMF hMG hWM hF₀ hG₀
    (fun _ ↦ oyDiffusiveTimeWeight_nonneg _ _) hGI hMass hLim hGb hFb

private theorem ae_oyActualDiffusiveFirstCoefficient_eq {N : ℕ} (hN : 0 < N)
    {t x y : ℝ} (ht : 0 < t) (hBase : 0 ≤ oyDiffusiveRank N y t)
    (hRank : oyDiffusiveRank N y t ≤ oyDiffusiveRank N x 0) :
    oyActualDiffusiveFirstCoefficient N t x y =ᵐ[(volume : Measure (ℝ × ℝ))]
      oyDiffusiveFirstCoefficient N t x y := by
  let b := (oyDiffusiveRank N y t).toNat
  let k := oyDiffusiveCount N 0 x t y
  let β := oyDiffusiveTemperature N
  have hTop : ((b+k:ℕ):ℤ) = oyDiffusiveRank N x 0 := by
    dsimp only [b,k,oyDiffusiveCount]
    omega
  have hBottom : (b:ℤ) = oyDiffusiveRank N y t := Int.toNat_of_nonneg hBase
  have hQP : QuasiMeasurePreserving (oyDiffusivePoint N) (volume : Measure (ℝ × ℝ)) volume :=
    ⟨(measurable_oyDiffusivePoint N).aemeasurable,
      by rw [map_volume_oyDiffusivePoint hN]; exact Measure.smul_absolutelyContinuous⟩
  have hTimeNe : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.2 ≠ t := by
    have hV : (volume : Measure (ℝ × ℝ)) ((univ : Set ℝ) ×ˢ {t}) = 0 := by
      change ((volume : Measure ℝ).prod volume) _ = 0
      rw [Measure.prod_prod,measure_singleton,mul_zero]
    rw [ae_iff]
    simp only [not_ne_iff]
    rw [show {a : ℝ × ℝ | a.2 = t} = (univ : Set ℝ) ×ˢ {t} by ext a; simp]
    exact hV
  filter_upwards [ae_oyActualDiffusiveFirstCoefficient_of_admissible hN ht x y,
    hQP.ae (ae_firstWienerCoefficient_oyWickPartitionL2_zero_of_outside β b k le_rfl ht),hTimeNe]
    with p hp hSupp hTime
  by_cases hq : p.2 ∈ Ioo 0 t
  · by_cases hLo : oyDiffusiveRank N y t ≤ oyDiffusiveRank N p.1 p.2
    · by_cases hHi : oyDiffusiveRank N p.1 p.2 ≤ oyDiffusiveRank N x 0
      · exact hp ⟨hq,hBase,hLo,hHi⟩
      · have hh : ((b+k:ℕ):ℤ) < ⌊(oyDiffusivePoint N p).1⌋ := by
          rw [hTop]
          exact lt_of_not_ge hHi
        have hZ := hSupp (Or.inr (Or.inr hh))
        change β*whiteNoiseIntegral.toContinuousLinearMap.adjoint
          (oyWickPartitionL2 β b k 0 t) (oyDiffusivePoint N p) = _
        rw [hZ,mul_zero]
        unfold oyDiffusiveFirstCoefficient
        rw [ite_eq_right fun h ↦ hHi h.2.2.2]
    · have hh : ⌊(oyDiffusivePoint N p).1⌋ < (b:ℤ) := by
        rw [hBottom]
        exact lt_of_not_ge hLo
      have hZ := hSupp (Or.inr (Or.inl hh))
      change β*whiteNoiseIntegral.toContinuousLinearMap.adjoint
        (oyWickPartitionL2 β b k 0 t) (oyDiffusivePoint N p) = _
      rw [hZ,mul_zero]
      unfold oyDiffusiveFirstCoefficient
      rw [ite_eq_right fun h ↦ hLo h.2.2.1]
  · have hh : (oyDiffusivePoint N p).2 ∉ Ioc 0 t := fun h ↦
      hq ⟨h.1,h.2.lt_of_ne hTime⟩
    have hZ := hSupp (Or.inl hh)
    change β*whiteNoiseIntegral.toContinuousLinearMap.adjoint
      (oyWickPartitionL2 β b k 0 t) (oyDiffusivePoint N p) = _
    rw [hZ,mul_zero]
    unfold oyDiffusiveFirstCoefficient
    rw [ite_eq_right fun h ↦ hq h.1]

private theorem memLp_oyDiffusiveNoisePullback (N : ℕ) (f : NoiseTests) :
    MemLp (fun p ↦ oyDiffusiveTemperature N*f (oyDiffusivePoint N p)) 2
      (volume : Measure (ℝ × ℝ)) := by
  by_cases h : N = 0
  · subst N
    simp [oyDiffusiveTemperature]
  · have hN : 0 < N := Nat.pos_of_ne_zero h
    let c := ENNReal.ofReal (√(N:ℝ))⁻¹
    have hm : MeasurePreserving (oyDiffusivePoint N) (volume : Measure (ℝ × ℝ)) (c • volume) :=
      ⟨measurable_oyDiffusivePoint N,map_volume_oyDiffusivePoint hN⟩
    have hF := (Lp.memLp f).smul_measure (c := c) ENNReal.ofReal_ne_top
    exact ((hF.comp_measurePreserving hm).const_smul (oyDiffusiveTemperature N))

/-- Pull back a unit-strip test along the single diffusive white-noise map
and multiply by the square-root Jacobian. -/
noncomputable def oyDiffusiveNoisePullback (N : ℕ) (f : NoiseTests) : NoiseTests :=
  (memLp_oyDiffusiveNoisePullback N f).toLp (fun p ↦ oyDiffusiveTemperature N*f (oyDiffusivePoint N p))

theorem coeFn_oyDiffusiveNoisePullback (N : ℕ) (f : NoiseTests) :
    ⇑(oyDiffusiveNoisePullback N f) =ᵐ[(volume : Measure (ℝ × ℝ))]
      fun p ↦ oyDiffusiveTemperature N*f (oyDiffusivePoint N p) :=
  (memLp_oyDiffusiveNoisePullback N f).coeFn_toLp

/-- The affine rescaling with its intensity preserves all Gaussian
covariances on the canonical white-noise space. -/
theorem inner_oyDiffusiveNoisePullback {N : ℕ} (hN : 0 < N) (f g : NoiseTests) :
    ⟪oyDiffusiveNoisePullback N f,oyDiffusiveNoisePullback N g⟫_ℝ = ⟪f,g⟫_ℝ := by
  let β := oyDiffusiveTemperature N
  have hRoot : 0 < √(N:ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr hN)
  rw [L2.inner_def,L2.inner_def]
  calc
    _ = β^2*(∫ z : ℝ × ℝ, ⟪f (oyDiffusivePoint N z),g (oyDiffusivePoint N z)⟫_ℝ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [coeFn_oyDiffusiveNoisePullback N f,coeFn_oyDiffusiveNoisePullback N g]
        with z hf hg
      simp only [hf,hg,Real.inner_apply,β]
      ring
    _ = _ := by
      have hm : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ ⟪f z,g z⟫_ℝ)
          ((volume : Measure (ℝ × ℝ)).map (oyDiffusivePoint N)) := by
        simp only [Real.inner_apply]
        exact ((Lp.stronglyMeasurable f).measurable.mul
          (Lp.stronglyMeasurable g).measurable).aestronglyMeasurable
      rw [← integral_map (measurable_oyDiffusivePoint N).aemeasurable hm,
        map_volume_oyDiffusivePoint hN,integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hRoot.le),smul_eq_mul,← mul_assoc,
        show β^2 = √(N:ℝ) from sq_oyDiffusiveTemperature N,mul_inv_cancel₀ hRoot.ne',one_mul]

/-- The simultaneous rescaling of every test preserves the full
white-noise cylinder law. -/
theorem map_whiteNoiseLaw_oyDiffusiveNoisePullback {N : ℕ} (hN : 0 < N) :
    whiteNoiseLaw.map (fun ω f ↦ ω (oyDiffusiveNoisePullback N f)) = whiteNoiseLaw :=
  GaussianField.map_coordinates (id : NoiseTests → NoiseTests) id (oyDiffusiveNoisePullback N)
    (inner_oyDiffusiveNoisePullback hN)

/-- The actual first-chaos coefficient in the rescaled spacetime test space. -/
noncomputable def oyActualDiffusiveFirstTest (N : ℕ) (t x y : ℝ) : NoiseTests :=
  oyDiffusiveNoisePullback N (whiteNoiseIntegral.toContinuousLinearMap.adjoint
    (oyWickPartitionL2 (oyDiffusiveTemperature N) (oyDiffusiveRank N y t).toNat
      (oyDiffusiveCount N 0 x t y) 0 t))

private theorem memLp_oyNormalizedSHEFirstCoefficient {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    MemLp (oyNormalizedSHEFirstCoefficient t x y) 2 (volume : Measure (ℝ × ℝ)) := by
  change MemLp (fun p ↦ firstSHEIntegrand 0 x t y p/heatKernel t.toNNReal (y-x)) 2 _
  simp only [div_eq_mul_inv]
  exact (memLp_firstSHEIntegrand 0 x t y ht).mul_const (heatKernel t.toNNReal (y-x))⁻¹

private noncomputable def oyNormalizedSHEFirstTest {t : ℝ} (ht : 0 < t) (x y : ℝ) : NoiseTests :=
  (memLp_oyNormalizedSHEFirstCoefficient ht x y).toLp (oyNormalizedSHEFirstCoefficient t x y)

/-- The entire actual first coefficient converges in the shared spacetime
test space to the normalized first SHE integrand. -/
theorem tendsto_oyActualDiffusiveFirstTest {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    Tendsto (fun N : ℕ ↦ oyActualDiffusiveFirstTest N t x y) atTop
      (𝓝 ((heatKernel t.toNNReal (y-x))⁻¹ •
        (memLp_firstSHEIntegrand 0 x t y ht).toLp (firstSHEIntegrand 0 x t y))) := by
  let G := oyNormalizedSHEFirstTest ht x y
  have hG : G = (heatKernel t.toNNReal (y-x))⁻¹ •
      (memLp_firstSHEIntegrand 0 x t y ht).toLp (firstSHEIntegrand 0 x t y) := by
    apply Lp.ext
    filter_upwards [(memLp_oyNormalizedSHEFirstCoefficient ht x y).coeFn_toLp,
      Lp.coeFn_smul (heatKernel t.toNNReal (y-x))⁻¹
        ((memLp_firstSHEIntegrand 0 x t y ht).toLp (firstSHEIntegrand 0 x t y)),
      (memLp_firstSHEIntegrand 0 x t y ht).coeFn_toLp] with z hz hz' hz''
    rw [show G z = _ from hz,hz',Pi.smul_apply,smul_eq_mul,hz'']
    unfold oyNormalizedSHEFirstCoefficient
    ring
  rw [← hG]
  have hSq : Tendsto (fun N : ℕ ↦ ‖oyActualDiffusiveFirstTest N t x y-G‖^2) atTop (𝓝 0) := by
    refine (tendsto_integral_sq_sub_oyDiffusiveFirstCoefficient ht x y).2.congr' ?_
    filter_upwards [eventually_oyDiffusiveEndpointRanks ht x y] with N hRank
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (oyActualDiffusiveFirstTest N t x y) G,
      coeFn_oyDiffusiveNoisePullback N (whiteNoiseIntegral.toContinuousLinearMap.adjoint
        (oyWickPartitionL2 (oyDiffusiveTemperature N) (oyDiffusiveRank N y t).toNat
          (oyDiffusiveCount N 0 x t y) 0 t)),
      ae_oyActualDiffusiveFirstCoefficient_eq hRank.1 ht hRank.2.1 hRank.2.2,
      (memLp_oyNormalizedSHEFirstCoefficient ht x y).coeFn_toLp] with z hz hF hA hZ
    have hTest : oyActualDiffusiveFirstTest N t x y z = oyDiffusiveFirstCoefficient N t x y z :=
      hF.trans hA
    rw [Real.inner_apply,hz,Pi.sub_apply,hTest,show G z = _ from hZ,pow_two]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hS : Tendsto (fun N : ℕ ↦ √(‖oyActualDiffusiveFirstTest N t x y-G‖^2)) atTop (𝓝 (√0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hSq
  simpa only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using hS

/-- Applying the same white-noise integral gives convergence of the
first-chaos random variables in the common probability-space `L²`. -/
theorem tendsto_whiteNoiseIntegral_oyActualDiffusiveFirstTest {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    Tendsto (fun N : ℕ ↦ whiteNoiseIntegral (oyActualDiffusiveFirstTest N t x y)) atTop
      (𝓝 ((heatKernel t.toNNReal (y-x))⁻¹ •
        whiteNoiseIntegral ((memLp_firstSHEIntegrand 0 x t y ht).toLp (firstSHEIntegrand 0 x t y)))) := by
  have h := whiteNoiseIntegral.continuous.continuousAt.tendsto.comp
    (tendsto_oyActualDiffusiveFirstTest ht x y)
  change Tendsto (fun N : ℕ ↦ whiteNoiseIntegral (oyActualDiffusiveFirstTest N t x y)) atTop
    (𝓝 (whiteNoiseIntegral ((heatKernel t.toNNReal (y-x))⁻¹ •
      (memLp_firstSHEIntegrand 0 x t y ht).toLp (firstSHEIntegrand 0 x t y)))) at h
  rw [map_smul] at h
  exact h

end HalfSpaceKPZ.Polymer
