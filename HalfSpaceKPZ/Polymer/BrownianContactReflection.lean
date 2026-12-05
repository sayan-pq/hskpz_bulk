module

public import HalfSpaceKPZ.Polymer.BrownianFuturePermutation
public import HalfSpaceKPZ.Probability.ReflectionPrinciple
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Brownian contact on a finite schedule of pairs

Each group of grid tests checks the same list of pairs. At the first
contact the gap can be controlled using the preceding test of that pair.
-/

noncomputable section

public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

variable {ι : Type*} {m : ℕ}

private def contactGap (x : ι → ℝ) (p : ι → C(ℝ≥0,ℝ))
    (left right : ι) (t : ℝ≥0) : ℝ := (x right+p right t)-(x left+p left t)

private theorem continuous_contactGap (x : ι → ℝ) (p : ι → C(ℝ≥0,ℝ)) (l r : ι) :
    Continuous (contactGap x p l r) :=
  (continuous_const.add (p r).continuous).sub (continuous_const.add (p l).continuous)

private def gridPair (hm : 0 < m) (j : ℕ) : Fin m := ⟨j % m,Nat.mod_lt _ hm⟩

private def contactTime (T : ℝ≥0) (n m j : ℕ) : ℝ≥0 := reflectionGrid T n (j/m)

private def contactGridSize (n m : ℕ) : ℕ := (2^n+1)*m

private theorem monotone_contactTime (T : ℝ≥0) (n m : ℕ) : Monotone (contactTime T n m) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.div_le_div_right hij) zero_le) zero_le

private theorem contactTime_le {T : ℝ≥0} {n j : ℕ} (hm : 0 < m)
    (hj : j < contactGridSize n m) : contactTime T n m j ≤ T := by
  have hb : j/m ≤ 2^n := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm).2 hj)
  have ht := monotone_contactTime T n 1 (show j/m ≤ 2^n from hb)
  simpa only [contactTime,Nat.div_one,reflectionGrid]
    using (ht.trans_eq (by simp [contactTime,reflectionGrid,mul_div_cancel_left₀ _ (by positivity :
      (2:ℝ≥0)^n ≠ 0)]))

private theorem contactTime_of_form (T : ℝ≥0) (n : ℕ) (hm : 0 < m) (k : ℕ) (a : Fin m) :
    contactTime T n m (m*k+a.val) = reflectionGrid T n k := by
  rw [contactTime,Nat.mul_add_div hm,Nat.div_eq_of_lt a.isLt,add_zero]

private theorem gridPair_of_form (hm : 0 < m) (k : ℕ) (a : Fin m) :
    gridPair hm (m*k+a.val) = a := by
  apply Fin.ext
  change (m*k+a.val)%m = a.val
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt a.isLt]

private def contactCut (x : ι → ℝ) (δ : ℝ) (T : ℝ≥0) (n : ℕ) (hm : 0 < m)
    (left right : Fin m → ι) (p : ι → C(ℝ≥0,ℝ)) : ℕ :=
  firstBrownianGridContact x δ (contactTime T n m) (left ∘ gridPair hm) (right ∘ gridPair hm)
    (contactGridSize n m) p

private theorem contactCut_eq_iff (x : ι → ℝ) (δ : ℝ) (T : ℝ≥0) (n : ℕ) (hm : 0 < m)
    (left right : Fin m → ι) (p : ι → C(ℝ≥0,ℝ)) (k : ℕ) :
    contactCut x δ T n hm left right p = k ↔
      (k = contactGridSize n m ∨ k < contactGridSize n m ∧
        contactGap x p (left (gridPair hm k)) (right (gridPair hm k)) (contactTime T n m k) < δ) ∧
      ∀ j < k, δ ≤
        contactGap x p (left (gridPair hm j)) (right (gridPair hm j)) (contactTime T n m j) := by
  simp only [contactCut,firstBrownianGridContact,firstGridTrigger_eq_iff,not_lt]
  rfl

private theorem exists_gridApprox {T s : ℝ≥0} (hT : 0 < T) (hs : s ≤ T) :
    ∃ k : ℕ → ℕ, (∀ n, k n ≤ 2^n) ∧ Tendsto (fun n ↦ reflectionGrid T n (k n)) atTop (𝓝 s) := by
  have hT' : 0 < (T:ℝ) := by exact_mod_cast hT
  let k (n : ℕ) := ⌊(s : ℝ) * 2 ^ n / (T : ℝ)⌋₊
  have hfloor (n : ℕ) : (k n : ℝ) ≤ (s : ℝ) * 2 ^ n / (T : ℝ) ∧
      (s : ℝ) * 2 ^ n / (T : ℝ) < (k n : ℝ) + 1 :=
    ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  refine ⟨k,fun n ↦ ?_,?_⟩
  · have h : ((k n : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
      refine (hfloor n).1.trans ((div_le_iff₀ hT').2 ?_)
      rw [mul_comm ((2 : ℝ) ^ n)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
    exact_mod_cast h
  · apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (g := fun n ↦ (T:ℝ)*(1/2:ℝ)^n) (fun _ ↦ dist_nonneg) (fun n ↦ ?_) ?_
    · have hgrid : (reflectionGrid T n (k n) : ℝ) ≤ s := by
        have hk := (le_div_iff₀ hT').1 (hfloor n).1
        exact (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)).2 hk
      change dist (↑(reflectionGrid T n (k n)) : ℝ) s ≤ (T : ℝ) * (1 / 2) ^ n
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hgrid),neg_sub,div_pow,one_pow]
      change (s : ℝ) - (k n : ℝ) * T / 2 ^ n ≤ (T : ℝ) * (1 / 2 ^ n)
      rw [mul_one_div, sub_div' (by positivity : (2 : ℝ) ^ n ≠ 0)]
      apply (div_le_div_iff_of_pos_right (by positivity : 0 < (2 : ℝ) ^ n)).2
      have hk := (div_lt_iff₀ hT').1 (hfloor n).2
      change (s : ℝ) * 2 ^ n - (k n : ℝ) * T ≤ (T : ℝ)
      linarith only [hk]
    · simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (T : ℝ)

private theorem eventually_contactCut_lt {x : ι → ℝ} {δ : ℝ} {T : ℝ≥0} (hT : 0 < T)
    {hm : 0 < m} {left right : Fin m → ι} {p : ι → C(ℝ≥0,ℝ)}
    (hit : ∃ a t, t ≤ T ∧ contactGap x p (left a) (right a) t < δ) :
    ∀ᶠ n in atTop, contactCut x δ T n hm left right p < contactGridSize n m := by
  obtain ⟨a,t,ht,hgap⟩ := hit
  obtain ⟨k,hk,hlim⟩ := exists_gridApprox hT ht
  have he := ((continuous_contactGap x p (left a) (right a)).continuousAt.tendsto.comp hlim).eventually
    (Iio_mem_nhds hgap)
  filter_upwards [he] with n hn
  let j := m*k n+a.val
  have hjN : j < contactGridSize n m := by
    unfold j contactGridSize
    calc
      m*k n+a.val < m*k n+m := Nat.add_lt_add_left a.isLt _
      _ = (k n+1)*m := by ring
      _ ≤ (2^n+1)*m := Nat.mul_le_mul_right m (Nat.succ_le_succ (hk n))
  have htrigger : contactGap x p (left (gridPair hm j)) (right (gridPair hm j)) (contactTime T n m j) < δ := by
    dsimp only [j]
    rw [gridPair_of_form,contactTime_of_form T n hm]
    exact hn
  have hcut := (contactCut_eq_iff x δ T n hm left right p _).1 rfl
  by_contra! h
  exact (not_lt_of_ge (hcut.2 j (hjN.trans_le h))) htrigger


private theorem dist_reflectionGrid_neighbors (T : ℝ≥0) (n k : ℕ) :
    dist (reflectionGrid T n (k+1)) (reflectionGrid T n k) = (T:ℝ)*(1/2:ℝ)^n := by
  change dist (↑(reflectionGrid T n (k+1)) : ℝ) (reflectionGrid T n k) = _
  rw [Real.dist_eq]
  change |((k+1 : ℕ):ℝ)*T/2^n-(k:ℝ)*T/2^n| = _
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_div,add_sub_cancel_left,
    abs_of_nonneg (by positivity : 0 ≤ (T:ℝ)/2^n),div_pow,one_pow,mul_one_div]

private theorem eventually_contactCut_gap_ge {x : ι → ℝ} {δ : ℝ} {T : ℝ≥0}
    {hm : 0 < m} {left right : Fin m → ι} {p : ι → C(ℝ≥0,ℝ)}
    (hinit : ∀ a, δ ≤ contactGap x p (left a) (right a) 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k, contactCut x δ T n hm left right p = k →
      k < contactGridSize n m → δ-ε <
        contactGap x p (left (gridPair hm k)) (right (gridPair hm k)) (contactTime T n m k) := by
  have hv (a : Fin m) : ∀ᶠ n in atTop, ∀ i,
      i+1 ≤ 2^n → dist (contactGap x p (left a) (right a) (reflectionGrid T n (i+1)))
        (contactGap x p (left a) (right a) (reflectionGrid T n i)) < ε := by
    obtain ⟨η,hη,huc⟩ := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous
      (s := Icc (0:ℝ≥0) T) (continuous_contactGap x p (left a) (right a)).continuousOn) ε hε
    have hlim : Tendsto (fun n : ℕ ↦ (T:ℝ)*(1/2:ℝ)^n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (T : ℝ)
    refine (hlim.eventually (Iio_mem_nhds hη)).mono fun n hn i hi ↦ ?_
    have hmem (a : ℕ) (ha : a ≤ 2^n) : reflectionGrid T n a ∈ Icc 0 T := by
      refine ⟨zero_le,?_⟩
      have h := contactTime_le (T := T) (n := n) (m := 1) (j := a) Nat.one_pos (by
        simpa [contactGridSize] using Nat.lt_succ_of_le ha)
      simpa only [contactTime,Nat.div_one] using h
    exact huc _ (hmem (i+1) hi) _ (hmem i (le_trans (Nat.le_succ _) hi)) (by
      rwa [dist_reflectionGrid_neighbors])
  filter_upwards [eventually_all.mpr hv] with n hn k hk hkN
  let a := gridPair hm k
  let b := k/m
  have hdecomp : k = m*b+a.val := (by
    simpa only [b,a,gridPair,add_comm] using (Nat.mod_add_div k m).symm)
  have hcut := (contactCut_eq_iff x δ T n hm left right p _).1 hk
  have htrigger := (hcut.1.resolve_left hkN.ne).2
  have hbne : b ≠ 0 := by
    intro hb
    have ht : contactTime T n m k = 0 := by simp [contactTime,show k/m = 0 from hb,reflectionGrid]
    rw [ht] at htrigger
    exact (not_lt_of_ge (hinit a)) htrigger
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hbne
  have hp : m*i+a.val < k := by
    rw [hdecomp,hi,Nat.mul_succ]
    omega
  have hprev := hcut.2 (m*i+a.val) hp
  rw [gridPair_of_form,contactTime_of_form T n hm] at hprev
  have hb' : k/m = i+1 := hi
  have hnow : contactTime T n m k = reflectionGrid T n (i+1) := by simp only [contactTime,hb']
  have hlast : i+1 ≤ 2^n := by
    rw [← hb']; exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm).2 hkN)
  have hd := hn a i hlast
  rw [Real.dist_eq,abs_lt] at hd
  rw [hnow]
  change δ-ε < contactGap x p (left a) (right a) (reflectionGrid T n (i+1))
  linarith only [hd.1,hprev]


/-- A chosen pair has a gap strictly below the cutoff over the observation interval. -/
@[expose] def brownianPairContact (x : ι → ℝ) (T : ℝ≥0) (δ : ℝ)
    (left right : Fin m → ι) : Set (ι → C(ℝ≥0,ℝ)) :=
  {p | ∃ a t, t ≤ T ∧ (x (right a)+p (right a) t)-(x (left a)+p (left a) t) < δ}

private def gridContact (x : ι → ℝ) (T : ℝ≥0) (δ : ℝ) (hm : 0 < m)
    (left right : Fin m → ι) (n : ℕ) : Set (ι → C(ℝ≥0,ℝ)) :=
  {p | contactCut x δ T n hm left right p < contactGridSize n m}

private theorem measurableSet_gridContact (x : ι → ℝ) (T : ℝ≥0) (δ : ℝ) (hm : 0 < m)
    (left right : Fin m → ι) (n : ℕ) : MeasurableSet (gridContact x T δ hm left right n) := by
  unfold gridContact contactCut firstBrownianGridContact
  let E (j : ℕ) (p : ι → C(ℝ≥0,ℝ)) := contactGap x p (left (gridPair hm j))
    (right (gridPair hm j)) (contactTime T n m j) < δ
  have hE (j : ℕ) : MeasurableSet {p | E j p} := by
    exact measurableSet_lt
      ((((ContinuousMap.measurable_eval _).comp (measurable_pi_apply (right (gridPair hm j)))).const_add _).sub
        (((ContinuousMap.measurable_eval _).comp (measurable_pi_apply (left (gridPair hm j)))).const_add _))
      measurable_const
  change MeasurableSet {p | firstGridTrigger E (contactGridSize n m) p < contactGridSize n m}
  have he : {p | firstGridTrigger E (contactGridSize n m) p < contactGridSize n m} =
      ⋃ j : {j : ℕ // j < contactGridSize n m}, {p | firstGridTrigger E (contactGridSize n m) p = j.val} := by
    ext p
    simp only [mem_ofPred_eq,mem_iUnion,Subtype.exists]
    exact ⟨fun h ↦ ⟨_,h,rfl⟩,fun ⟨j,hj,h⟩ ↦ h ▸ hj⟩
  rw [he]
  exact MeasurableSet.iUnion fun j ↦
    measurableSet_firstGridTrigger_eq E hE _ j.val

private theorem gridContact_subset (x : ι → ℝ) (T : ℝ≥0) (δ : ℝ) (hm : 0 < m)
    (left right : Fin m → ι) (n : ℕ) :
    gridContact x T δ hm left right n ⊆ brownianPairContact x T δ left right := by
  intro p hp
  let k := contactCut x δ T n hm left right p
  have hcut := (contactCut_eq_iff x δ T n hm left right p k).1 rfl
  change k < contactGridSize n m at hp
  exact ⟨gridPair hm k,contactTime T n m k,contactTime_le hm hp,(hcut.1.resolve_left hp.ne).2⟩

theorem measurableSet_brownianPairContact (x : ι → ℝ) {T : ℝ≥0} (hT : 0 < T) (δ : ℝ)
    (left right : Fin m → ι) : MeasurableSet (brownianPairContact x T δ left right) := by
  by_cases hm : 0 < m
  · have he : brownianPairContact x T δ left right = ⋃ n,gridContact x T δ hm left right n := by
      ext p
      constructor
      · intro hp
        exact mem_iUnion.mpr ((eventually_contactCut_lt hT (hm := hm) hp).exists)
      · intro hp
        obtain ⟨n,hn⟩ := mem_iUnion.mp hp
        exact gridContact_subset x T δ hm left right n hn
    rw [he]
    exact MeasurableSet.iUnion (measurableSet_gridContact x T δ hm left right)
  · have he : brownianPairContact x T δ left right = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro p ⟨a,_,_⟩
      exact hm (Nat.zero_lt_of_lt a.isLt)
    rw [he]
    exact MeasurableSet.empty

private def swapAtGridContact [DecidableEq ι] (x : ι → ℝ) (T : ℝ≥0) (δ : ℝ)
    (hm : 0 < m) (left right : Fin m → ι) (n : ℕ) (p : ι → C(ℝ≥0,ℝ)) : ι → C(ℝ≥0,ℝ) :=
  let k := contactCut x δ T n hm left right p
  if k = contactGridSize n m then id p else
    permuteBrownianFuture (contactTime T n m k)
      (Equiv.swap (left (gridPair hm k)) (right (gridPair hm k))) p

private theorem measurePreserving_swapAtGridContact [DecidableEq ι] [Fintype ι]
    (x : ι → ℝ) (T : ℝ≥0) (δ : ℝ) (hm : 0 < m) (left right : Fin m → ι) (n : ℕ) :
    MeasurePreserving (swapAtGridContact x T δ hm left right n)
      (Measure.pi fun _ : ι ↦ brownianPathLaw) (Measure.pi fun _ : ι ↦ brownianPathLaw) :=
  measurePreserving_permuteBrownianFuture_firstGridContact x δ (monotone_contactTime T n m)
    (left ∘ gridPair hm) (right ∘ gridPair hm) (contactGridSize n m)

private theorem contactCut_swapAtGridContact [DecidableEq ι] (x : ι → ℝ) (T : ℝ≥0) (δ : ℝ)
    (hm : 0 < m) (left right : Fin m → ι) (n : ℕ) (p : ι → C(ℝ≥0,ℝ)) :
    contactCut x δ T n hm left right (swapAtGridContact x T δ hm left right n p) =
      contactCut x δ T n hm left right p := by
  let k := contactCut x δ T n hm left right p
  change contactCut _ _ _ _ _ _ _ (swapAtGridContact x T δ hm left right n p) = k
  by_cases hk : k = contactGridSize n m
  · have he : swapAtGridContact x T δ hm left right n p = p := ite_eq_left hk
    rw [he]
  · have he : swapAtGridContact x T δ hm left right n p =
        permuteBrownianFuture (contactTime T n m k)
          (Equiv.swap (left (gridPair hm k)) (right (gridPair hm k))) p := ite_eq_right hk
    rw [he,contactCut_eq_iff]
    have h := (contactCut_eq_iff x δ T n hm left right p k).1 rfl
    have heq (j : ℕ) (hj : j ≤ k) :
        contactGap x (permuteBrownianFuture (contactTime T n m k)
          (Equiv.swap (left (gridPair hm k)) (right (gridPair hm k))) p)
          (left (gridPair hm j)) (right (gridPair hm j)) (contactTime T n m j) =
        contactGap x p (left (gridPair hm j)) (right (gridPair hm j)) (contactTime T n m j) := by
      simp only [contactGap,permuteBrownianFuture_apply_of_le (monotone_contactTime T n m hj)]
    rw [heq k le_rfl]
    exact ⟨h.1,fun j hj ↦ (heq j hj.le).symm ▸ h.2 j hj⟩


private def contactEndpoint (x : ι → ℝ) (T : ℝ≥0) (p : ι → C(ℝ≥0,ℝ)) : ι → ℝ :=
  fun i ↦ x i + p i T

private theorem measurable_contactEndpoint (x : ι → ℝ) (T : ℝ≥0) :
    Measurable (contactEndpoint x T) :=
  Measurable.of_eval fun i ↦
    ((ContinuousMap.measurable_eval T).comp (measurable_pi_apply i)).const_add _

private theorem dist_contactEndpoint_permuteBrownianFuture [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) {T t : ℝ≥0} (ht : t ≤ T) (l r : ι) (p : ι → C(ℝ≥0,ℝ)) :
    dist (contactEndpoint x T (permuteBrownianFuture t (Equiv.swap l r) p))
      (contactEndpoint x T p ∘ Equiv.swap l r) ≤ |contactGap x p l r t| := by
  apply (dist_pi_le_iff (abs_nonneg _)).2
  intro i
  rw [Real.dist_eq]
  change |(x i+permuteBrownianFuture t (Equiv.swap l r) p i T) -
    (x ((Equiv.swap l r) i)+p ((Equiv.swap l r) i) T)| ≤ _
  rw [permuteBrownianFuture_endpoint x ht,add_sub_cancel_left]
  by_cases hli : i = l
  · subst i
    rw [Equiv.swap_apply_left,contactGap,abs_sub_comm]
  · by_cases hri : i = r
    · subst i
      rw [Equiv.swap_apply_right,contactGap]
    · rw [Equiv.swap_apply_of_ne_of_ne hli hri,sub_self,abs_zero]
      exact abs_nonneg _

private theorem ae_zero_brownian_family [Fintype ι] :
    ∀ᵐ p ∂(Measure.pi fun _ : ι ↦ brownianPathLaw), ∀ i, p i 0 = 0 := by
  classical
  apply ae_all_iff.mpr
  intro i
  have h := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hm : (Measure.pi fun _ : ι ↦ brownianPathLaw).map (fun p ↦ p i) = brownianPathLaw := by
    rw [Measure.pi_map_eval]
    simp
  rw [← hm] at h
  exact (Measure.tendsto_ae_map (measurable_pi_apply i).aemeasurable).eventually h

private theorem abs_integral_le_of_eventually_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v : ℕ → Ω → ℝ) {B c : ℝ}
    (hc : 0 ≤ c) (mv : ∀ n, Measurable (v n)) (hv : ∀ n p, |v n p| ≤ B)
    (he : ∀ᵐ p ∂μ, ∀ᶠ n in atTop, |v n p| ≤ c)
    {a : ℝ} (hlim : Tendsto (fun n ↦ ∫ p, v n p ∂μ) atTop (𝓝 a)) : |a| ≤ c := by
  let err (n : ℕ) (p : Ω) := max (|v n p|-c) 0
  have mErr (n : ℕ) : Measurable (err n) := (((continuous_abs.measurable.comp (mv n)).sub_const _).max measurable_const)
  have hB : 0 ≤ B := by
    obtain ⟨p⟩ := nonempty_of_isProbabilityMeasure μ
    exact (abs_nonneg _).trans (hv 0 p)
  have hErr (n : ℕ) (p : Ω) : ‖err n p‖ ≤ B := by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith only [hv n p,hc]) hB
  have iErr (n : ℕ) : Integrable (err n) μ :=
    (integrable_const B).mono' (mErr n).aestronglyMeasurable (Eventually.of_forall (hErr n))
  have hZero : Tendsto (fun n ↦ ∫ p,err n p ∂μ) atTop (𝓝 0) := by
    have hI := tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ ↦ (0:ℝ))
      (fun _ ↦ B) (fun n ↦ (mErr n).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ Eventually.of_forall (hErr n)) (he.mono fun p hp ↦
        tendsto_const_nhds.congr' (hp.mono fun n hn ↦ (max_eq_right (sub_nonpos.mpr hn)).symm))
    simpa only [integral_zero] using hI
  apply le_of_tendsto_of_tendsto' hlim.abs (by simpa only [add_zero] using hZero.const_add c)
  intro n
  have hav : Integrable (fun p ↦ |v n p|) μ :=
    (integrable_const B).mono' (continuous_abs.measurable.comp (mv n)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by simpa only [Real.norm_eq_abs,abs_abs] using hv n p)
  calc
    |∫ p,v n p ∂μ| ≤ ∫ p,|v n p| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) (v n)
    _ ≤ ∫ p,c+err n p ∂μ := integral_mono hav ((integrable_const c).add (iErr n)) fun p ↦ by
      linarith only [le_max_left (|v n p|-c) 0]
    _ = c + ∫ p,err n p ∂μ := by
      rw [integral_add (integrable_const c) (iErr n)]
      simp

private theorem abs_integral_brownianPairContact_le [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) {T : ℝ≥0} (hT : 0 < T) {δ : ℝ} (hδ : 0 < δ)
    (left right : Fin m → ι)
    (hx : ∀ a,δ ≤ x (right a)-x (left a))
    {L : ℝ≥0} {f : (ι → ℝ) → ℝ} (hL : LipschitzWith L f) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ z, |f z| ≤ B) (hsign : ∀ a z, f (z ∘ Equiv.swap (left a) (right a)) = -f z) :
    |∫ p in brownianPairContact x T δ left right, f (contactEndpoint x T p)
        ∂(Measure.pi fun _ : ι ↦ brownianPathLaw)| ≤ (L:ℝ)*δ/2 := by
  by_cases hm : 0 < m
  swap
  · have he : brownianPairContact x T δ left right = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro p ⟨a,_,_⟩
      exact hm (Nat.zero_lt_of_lt a.isLt)
    rw [he]
    simpa using (show 0 ≤ (L:ℝ)*δ/2 by positivity)
  let μ := Measure.pi fun _ : ι ↦ brownianPathLaw
  let G := gridContact x T δ hm left right
  let F := swapAtGridContact x T δ hm left right
  let A := brownianPairContact x T δ left right
  let W := f ∘ contactEndpoint x T
  let I (n : ℕ) := (G n).indicator W
  let v (n : ℕ) (p : ι → C(ℝ≥0,ℝ)) := I n p + I n (F n p)
  have mF := measurePreserving_swapAtGridContact x T δ hm left right
  have mW : Measurable W := hL.continuous.measurable.comp (measurable_contactEndpoint x T)
  have mI (n : ℕ) : Measurable (I n) := mW.indicator (measurableSet_gridContact x T δ hm left right n)
  have hI (n : ℕ) (p : ι → C(ℝ≥0,ℝ)) : |I n p| ≤ B := by
    change |(G n).indicator W p| ≤ B
    by_cases hp : p ∈ G n
    · rw [indicator_of_mem hp]
      exact hbound _
    · rw [indicator_of_notMem hp,abs_zero]
      exact hB
  have hInt (n : ℕ) : Integrable (I n) μ :=
    (integrable_const B).mono' (mI n).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by simpa only [Real.norm_eq_abs] using hI n p)
  have hSum (n : ℕ) : ∫ p,v n p ∂μ = 2*(∫ p,I n p ∂μ) := by
    have hmap : μ.map (F n) = μ := (mF n).map_eq
    have hmI : AEStronglyMeasurable (I n) (μ.map (F n)) := (mI n).aestronglyMeasurable
    have heq := integral_map (mF n).measurable.aemeasurable hmI
    rw [hmap] at heq
    have hint' : Integrable (I n ∘ F n) μ := (mF n).integrable_comp_of_integrable (hInt n)
    change ∫ p,I n p + (I n ∘ F n) p ∂μ = _
    change (∫ p,I n p ∂μ) = ∫ p,(I n ∘ F n) p ∂μ at heq
    rw [integral_add (hInt n) hint',← heq]
    ring
  have hPoint (p : ι → C(ℝ≥0,ℝ)) : ∀ᶠ n in atTop, I n p = A.indicator W p := by
    change ∀ᶠ n in atTop, (G n).indicator W p = A.indicator W p
    by_cases hp : p ∈ A
    · exact (eventually_contactCut_lt hT (hm := hm) hp).mono fun n hn ↦ by
        rw [indicator_of_mem (show p ∈ G n from hn),indicator_of_mem hp]
    · exact Eventually.of_forall fun n ↦ by
        rw [indicator_of_notMem (fun h ↦ hp (gridContact_subset x T δ hm left right n h)),
          indicator_of_notMem hp]
  have hLim := tendsto_integral_of_dominated_convergence (μ := μ) (f := A.indicator W)
    (fun _ ↦ B) (fun n ↦ (mI n).aestronglyMeasurable) (integrable_const _)
    (fun n ↦ Eventually.of_forall fun p ↦ by simpa only [Real.norm_eq_abs] using hI n p)
    (Eventually.of_forall fun p ↦ tendsto_const_nhds.congr' ((hPoint p).mono fun _ h ↦ h.symm))
  have hVlim : Tendsto (fun n ↦ ∫ p,v n p ∂μ) atTop (𝓝 (2*(∫ p,A.indicator W p ∂μ))) :=
    (hLim.const_mul 2).congr (fun n ↦ (hSum n).symm)
  have he : ∀ᵐ p ∂μ, ∀ᶠ n in atTop, |v n p| ≤ (L:ℝ)*δ := by
    filter_upwards [ae_zero_brownian_family (ι := ι)] with p hp
    have hinit (a : Fin m) : δ ≤ contactGap x p (left a) (right a) 0 := by
      simpa only [contactGap,hp,add_zero] using hx a
    filter_upwards [eventually_contactCut_gap_ge (T := T) (hm := hm) hinit hδ] with n hn
    have hmem : F n p ∈ G n ↔ p ∈ G n := by
      change contactCut _ _ _ _ _ _ _ (F n p) < _ ↔ _
      rw [contactCut_swapAtGridContact]
      rfl
    by_cases hG : p ∈ G n
    · let k := contactCut x δ T n hm left right p
      have hk : k < contactGridSize n m := hG
      let a := gridPair hm k
      have hglo := hn k rfl hk
      have hghi := ((contactCut_eq_iff x δ T n hm left right p k).1 rfl).1.resolve_left hk.ne
      have hg : |contactGap x p (left a) (right a) (contactTime T n m k)| ≤ δ :=
        abs_le.mpr ⟨by linarith only [hglo,hδ],hghi.2.le⟩
      have hF : F n p = permuteBrownianFuture (contactTime T n m k)
          (Equiv.swap (left a) (right a)) p := ite_eq_right hk.ne
      have hd := dist_contactEndpoint_permuteBrownianFuture x (contactTime_le (T := T) hm hk)
        (left a) (right a) p
      have hd0 : dist (contactEndpoint x T (F n p))
          (contactEndpoint x T p ∘ Equiv.swap (left a) (right a)) ≤ δ := by
        rw [hF]
        exact hd.trans hg
      have hd' := (hL.dist_le_mul (contactEndpoint x T (F n p))
        (contactEndpoint x T p ∘ Equiv.swap (left a) (right a))).trans
          (mul_le_mul_of_nonneg_left hd0 L.coe_nonneg)
      rw [Real.dist_eq,hsign,sub_neg_eq_add,add_comm] at hd'
      simpa only [v,I,indicator_of_mem hG,indicator_of_mem (hmem.mpr hG),W,Function.comp_apply]
        using hd'
    · change |(G n).indicator W p+(G n).indicator W (F n p)| ≤ _
      rw [indicator_of_notMem hG,indicator_of_notMem (fun h ↦ hG (hmem.mp h)),add_zero,abs_zero]
      positivity
  have h := abs_integral_le_of_eventually_bound μ v (show 0 ≤ (L:ℝ)*δ by positivity)
    (fun n ↦ (mI n).add ((mI n).comp (mF n).measurable))
    (fun n p ↦ (abs_add_le ..).trans (add_le_add (hI n p) (hI n (F n p)))) he hVlim
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  rw [← integral_indicator (measurableSet_brownianPairContact x hT δ left right)]
  change |∫ p,A.indicator W p ∂μ| ≤ _
  linarith only [h]


/-- A selected pair reaches zero gap or crosses. This includes tangencies. -/
@[expose] def brownianPairCollision (x : ι → ℝ) (T : ℝ≥0) (left right : Fin m → ι) :
    Set (ι → C(ℝ≥0,ℝ)) :=
  {p | ∃ a t, t ≤ T ∧ (x (right a)+p (right a) t)-(x (left a)+p (left a) t) ≤ 0}

private def contactCutoff (n : ℕ) : ℝ := 1/(n+1)

private theorem contactCutoff_pos (n : ℕ) : 0 < contactCutoff n := by unfold contactCutoff; positivity

private theorem tendsto_contactCutoff : Tendsto contactCutoff atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem eventually_no_brownianPairContact {x : ι → ℝ} {T : ℝ≥0} {left right : Fin m → ι}
    {p : ι → C(ℝ≥0,ℝ)} (hp : p ∉ brownianPairCollision x T left right) :
    ∀ᶠ n in atTop, p ∉ brownianPairContact x T (contactCutoff n) left right := by
  have h (a : Fin m) : ∀ᶠ n in atTop, ∀ t ≤ T,
      contactCutoff n ≤ contactGap x p (left a) (right a) t := by
    obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (show (0:ℝ≥0) ≤ T from zero_le))
      (continuous_contactGap x p (left a) (right a)).continuousOn
    have hp' : 0 < contactGap x p (left a) (right a) s :=
      lt_of_not_ge fun h ↦ hp ⟨a,s,hs.2,h⟩
    exact (tendsto_contactCutoff.eventually (Iio_mem_nhds hp')).mono fun n hn t ht ↦
      (le_of_lt hn).trans (hmin ⟨zero_le,ht⟩)
  exact (eventually_all.mpr h).mono fun _ hn ⟨a,t,ht,hgap⟩ ↦ (not_lt_of_ge (hn a t ht)) hgap

private theorem brownianPairCollision_subset_contact (x : ι → ℝ) (T : ℝ≥0) (left right : Fin m → ι)
    {δ : ℝ} (hδ : 0 < δ) : brownianPairCollision x T left right ⊆ brownianPairContact x T δ left right := by
  rintro p ⟨a,t,ht,h⟩
  exact ⟨a,t,ht,h.trans_lt hδ⟩

theorem measurableSet_brownianPairCollision (x : ι → ℝ) {T : ℝ≥0} (hT : 0 < T)
    (left right : Fin m → ι) : MeasurableSet (brownianPairCollision x T left right) := by
  have he : brownianPairCollision x T left right =
      ⋂ n, brownianPairContact x T (contactCutoff n) left right := by
    ext p
    rw [mem_iInter]
    constructor
    · exact fun hp n ↦ brownianPairCollision_subset_contact x T left right (contactCutoff_pos n) hp
    · intro hp
      by_contra hn
      obtain ⟨n,hn⟩ := (eventually_no_brownianPairContact hn).exists
      exact hn (hp n)
  rw [he]
  exact MeasurableSet.iInter fun n ↦ measurableSet_brownianPairContact x hT _ left right

/-- Endpoint reflection for the collision event of independent Brownian motions.
Bounded Lipschitz endpoint tests that change sign under every selected pair
swap have integral zero on this event. The closed event includes first
contacts without requiring any separate assertion about tangencies. -/
theorem integral_brownianPairCollision_antisymmetric [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) {T : ℝ≥0} (hT : 0 < T) (left right : Fin m → ι)
    (hx : ∀ a,x (left a) < x (right a))
    {L : ℝ≥0} {f : (ι → ℝ) → ℝ} (hL : LipschitzWith L f) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ z, |f z| ≤ B) (hsign : ∀ a z, f (z ∘ Equiv.swap (left a) (right a)) = -f z) :
    ∫ p in brownianPairCollision x T left right, f (fun i ↦ x i+p i T)
      ∂(Measure.pi fun _ : ι ↦ brownianPathLaw) = 0 := by
  let μ := Measure.pi fun _ : ι ↦ brownianPathLaw
  let A := brownianPairCollision x T left right
  let W := f ∘ contactEndpoint x T
  let I (n : ℕ) := brownianPairContact x T (contactCutoff n) left right
  have mW : Measurable W := hL.continuous.measurable.comp (measurable_contactEndpoint x T)
  have mI (n : ℕ) : MeasurableSet (I n) := measurableSet_brownianPairContact x hT _ left right
  have hPt (p : ι → C(ℝ≥0,ℝ)) : ∀ᶠ n in atTop, (I n).indicator W p = A.indicator W p := by
    by_cases hp : p ∈ A
    · exact Eventually.of_forall fun n ↦ by
        rw [indicator_of_mem (brownianPairCollision_subset_contact x T left right (contactCutoff_pos n) hp),
          indicator_of_mem hp]
    · exact (eventually_no_brownianPairContact hp).mono fun n hn ↦ by
        rw [indicator_of_notMem (show p ∉ I n from hn),indicator_of_notMem hp]
  have hDom (n : ℕ) (p : ι → C(ℝ≥0,ℝ)) : ‖(I n).indicator W p‖ ≤ B := by
    by_cases hp : p ∈ I n
    · rw [indicator_of_mem hp,Real.norm_eq_abs]
      exact hbound _
    · rw [indicator_of_notMem hp,norm_zero]
      exact hB
  have hLim := tendsto_integral_of_dominated_convergence (μ := μ) (f := A.indicator W)
    (fun _ ↦ B) (fun n ↦ (mW.indicator (mI n)).aestronglyMeasurable) (integrable_const _)
    (fun n ↦ Eventually.of_forall (hDom n))
    (Eventually.of_forall fun p ↦ tendsto_const_nhds.congr' ((hPt p).mono fun _ h ↦ h.symm))
  have hInit : ∀ᶠ n in atTop, ∀ a, contactCutoff n ≤ x (right a)-x (left a) := by
    refine eventually_all.mpr fun a ↦ ?_
    exact (tendsto_contactCutoff.eventually (Iio_mem_nhds (sub_pos.mpr (hx a)))).mono fun _ h ↦ h.le
  have hbound' : ∀ᶠ n in atTop, |∫ p,(I n).indicator W p ∂μ| ≤ (L:ℝ)*contactCutoff n/2 := by
    filter_upwards [hInit] with n hn
    rw [integral_indicator (mI n)]
    exact abs_integral_brownianPairContact_le x hT (contactCutoff_pos n) left right hn hL hB hbound hsign
  have hle := le_of_tendsto_of_tendsto hLim.abs
    (by simpa only [mul_zero,zero_div] using (tendsto_contactCutoff.const_mul (L:ℝ)).div_const 2) hbound'
  change (∫ p in A,W p ∂μ) = 0
  rw [← integral_indicator (measurableSet_brownianPairCollision x hT left right)]
  exact abs_nonpos_iff.mp hle

end HalfSpaceKPZ.Polymer
