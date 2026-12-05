module

public import HalfSpaceKPZ.Polymer.BrownianDysonKernel
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Deletion tails for each fixed rank of an interlacing row -/

noncomputable section
public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem vandermonde_raise_coordinate_le {n : ℕ} {x : Fin (n+1) → ℝ}
    (hx : StrictMono x) {y : Fin n → ℝ} (hy : y ∈ gelfandTsetlinInterlacingRow x)
    (i : Fin n) {a : ℝ} (ha : 0 ≤ a) (hai : a < x i.succ-y i) :
    let q := y+(fun j ↦ if j=i then a/2 else 0)
    let D := x (Fin.last n)-x 0
    (Matrix.vandermonde y).det ≤
      (2:ℝ)^(n-1-i.val)*Real.exp (-((i.val:ℝ)*a/(2*D)))*(Matrix.vandermonde q).det := by
  classical
  intro q D
  let B := Real.exp (-(a/(2*D)))
  let M (j : Fin n) := if j=i then (2:ℝ)^(n-1-i.val) else if j < i then B else 1
  let Y (j : Fin n) := ∏ l ∈ Finset.Ioi j, (y l-y j)
  let Q (j : Fin n) := ∏ l ∈ Finset.Ioi j, (q l-q j)
  have strictY := strictMono_of_mem_gelfandTsetlinInterlacingRow hy
  let : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  have hD : 0 < D := sub_pos.mpr (hx (Fin.last_pos' (n := n)))
  have hi : q i = y i+a/2 := by simp [q]
  have hj (j : Fin n) (hne : j ≠ i) : q j = y j := by simp [q,hne]
  have yPos {j l : Fin n} (h : j < l) : 0 ≤ y l-y j := (sub_pos.mpr (strictY h)).le
  have up {l : Fin n} (hl : i < l) : y l-y i ≤ 2*(q l-q i) := by
    have hX := (hx.monotone (Fin.succ_le_castSucc_iff.mpr hl)).trans_lt (hy l (mem_univ _)).1
    rw [hi,hj l hl.ne.symm]
    linarith only [hX,hai]
  have low {j : Fin n} (hl : j < i) : y i-y j ≤ B*(q i-q j) := by
    rw [hi,hj j hl.ne]
    have hX := (hx.monotone (Fin.zero_le j.castSucc)).trans (hy j (mem_univ _)).1.le
    have hI := hx.monotone (Fin.le_last i.succ)
    have hRange : y i+a/2-y j ≤ D := by dsimp only [D]; linarith only [hX,hI,hai,ha]
    have hA : 0 ≤ y i+a/2-y j := by linarith only [yPos hl,ha]
    have hFrac : (a/(2*D))*(y i+a/2-y j) ≤ a/2 := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity)).mpr
      calc
        a*(y i+a/2-y j) ≤ a*D := mul_le_mul_of_nonneg_left hRange ha
        _ = (a/2)*(2*D) := by ring
    calc
      y i-y j ≤ (-(a/(2*D))+1)*(y i+a/2-y j) := by
        rw [add_mul,one_mul,neg_mul]
        linarith only [hFrac]
      _ ≤ B*(y i+a/2-y j) := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hA
  have hRow (j : Fin n) : Y j ≤ M j*Q j := by
    by_cases hji : j=i
    · subst j
      have h := Finset.prod_le_prod₀ (s := Finset.Ioi i)
        (fun l hl ↦ yPos (Finset.mem_Ioi.mp hl))
        (fun l hl ↦ up (Finset.mem_Ioi.mp hl))
      rw [Finset.prod_mul_distrib,Finset.prod_const,Fin.card_Ioi] at h
      simpa only [Y,M,Q,ite_true] using h
    · by_cases hlt : j < i
      · let L := (Finset.Ioi j).erase i
        have hIns : insert i L = Finset.Ioi j := Finset.insert_erase (Finset.mem_Ioi.mpr hlt)
        have hErase : i ∉ L := Finset.notMem_erase _ _
        have hQ : (∏ l ∈ L, (q l-q j)) = ∏ l ∈ L, (y l-y j) := by
          apply Finset.prod_congr rfl
          intro l hl
          rw [hj l (Finset.ne_of_mem_erase hl),hj j hji]
        have hPos : 0 ≤ ∏ l ∈ L, (y l-y j) := Finset.prod_nonneg
          fun l hl ↦ yPos (Finset.mem_Ioi.mp (Finset.mem_of_mem_erase hl))
        simp only [Y,M,Q,hji,ite_false,hlt,ite_true]
        rw [← hIns,Finset.prod_insert hErase,Finset.prod_insert hErase,hQ,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (low hlt) hPos
      · have hQ : Q j = Y j := by
          apply Finset.prod_congr rfl
          intro l hl
          have hne : l ≠ i := fun h ↦ hlt (h ▸ Finset.mem_Ioi.mp hl)
          rw [hj l hne,hj j hji]
        simp [M,hji,hlt,hQ]
  have hProd : (∏ j, Y j) ≤ ∏ j, M j*Q j := by
    apply Finset.prod_le_prod₀
    · intro j _
      exact Finset.prod_nonneg fun l hl ↦ yPos (Finset.mem_Ioi.mp hl)
    · exact fun j _ ↦ hRow j
  rw [Finset.prod_mul_distrib] at hProd
  have hM (j : Fin n) :
      M j = (if j=i then (2:ℝ)^(n-1-i.val) else 1)*(if j < i then B else 1) := by
    by_cases hji : j=i
    · subst j
      simp [M]
    · simp [M,hji]
  have hB : (∏ j : Fin n, if j < i then B else 1) = Real.exp (-((i.val:ℝ)*a/(2*D))) := by
    have hFilter : Finset.univ.filter (fun j : Fin n ↦ j < i) = Finset.Iio i := by
      ext j
      simp
    rw [Finset.prod_ite,Finset.prod_const_one,mul_one,hFilter]
    rw [Finset.prod_const,Fin.card_Iio]
    dsimp only [B]
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  have hMProd : (∏ j : Fin n, M j) =
      (2:ℝ)^(n-1-i.val)*Real.exp (-((i.val:ℝ)*a/(2*D))) := by
    simp_rw [hM]
    rw [Finset.prod_mul_distrib,Finset.prod_ite_eq_of_mem' _ _ _ (Finset.mem_univ _),hB]
  rw [hMProd] at hProd
  simpa only [Matrix.det_vandermonde,Y,Q] using hProd

/-- The gap above any hidden rank has an exponential upper tail. The
decay comes from the lower Vandermonde factors and the prefactor depends
only on the number of hidden ranks above it. -/
theorem gelfandTsetlinRowKernel_coordinateGap_tail_le {n : ℕ} {x : Fin (n+1) → ℝ}
    (hx : StrictMono x) (i : Fin n) {a : ℝ} (ha : 0 ≤ a) :
    gelfandTsetlinRowKernel n x {y | a < x i.succ-y i} ≤
      ENNReal.ofReal ((2:ℝ)^(n-1-i.val)*
        Real.exp (-((i.val:ℝ)*a/(2*(x (Fin.last n)-x 0))))) := by
  classical
  let S := gelfandTsetlinInterlacingRow x
  let E : Set (Fin n → ℝ) := {y | a < x i.succ-y i}
  let b : Fin n → ℝ := fun j ↦ if j=i then a/2 else 0
  let T (y : Fin n → ℝ) := y+b
  let D := x (Fin.last n)-x 0
  let B := (2:ℝ)^(n-1-i.val)*Real.exp (-((i.val:ℝ)*a/(2*D)))
  let F := gelfandTsetlinLinkDensity x
  have mE : MeasurableSet E :=
    measurableSet_lt measurable_const (measurable_const.sub (measurable_pi_apply i))
  have mF : Measurable F := (measurable_gelfandTsetlinLinkDensity n).comp
    (measurable_const.prodMk measurable_id)
  have hB : 0 ≤ B := by positivity
  have hMap : MeasurePreserving T volume volume := measurePreserving_add_right volume b
  have mT : MeasurableEmbedding T := (MeasurableEquiv.addRight b).measurableEmbedding
  have hDom (y : Fin n → ℝ) (hy : y ∈ E) : F y ≤ ENNReal.ofReal B * F (T y) := by
    by_cases hS : y ∈ S
    · have hTS : T y ∈ S := by
        intro j hj
        by_cases hji : j=i
        · subst j
          change y i+b i ∈ Ioo (x i.castSucc) (x i.succ)
          have hl := (hS i hj).1
          change a < x i.succ-y i at hy
          simp only [b,ite_true,mem_Ioo]
          exact ⟨by linarith only [hl,ha], by linarith only [hy,ha]⟩
        · simpa only [T,Pi.add_apply,b,ite_eq_right hji,add_zero] using hS j hj
      change y ∈ gelfandTsetlinInterlacingRow x at hS
      change T y ∈ gelfandTsetlinInterlacingRow x at hTS
      simp only [F,gelfandTsetlinLinkDensity,ite_eq_left hS,ite_eq_left hTS]
      rw [← ENNReal.ofReal_mul hB]
      apply ENNReal.ofReal_le_ofReal
      have h := vandermonde_raise_coordinate_le hx hS i ha hy
      have hX : 0 < (Matrix.vandermonde x).det := by
        rw [Matrix.det_vandermonde]
        exact Finset.prod_pos fun j _ ↦ Finset.prod_pos fun l hl ↦ sub_pos.mpr (hx (Finset.mem_Ioi.mp hl))
      unfold gelfandTsetlinRowDensity
      rw [← mul_div_assoc,mul_left_comm B]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) hX.le
    · simp [F,gelfandTsetlinLinkDensity,show y ∉ gelfandTsetlinInterlacingRow x from hS]
  rw [gelfandTsetlinRowKernel_apply_of_strictMono hx,withDensity_apply _ mE]
  change (∫⁻ y in E, F y) ≤ ENNReal.ofReal B
  calc
    _ ≤ ∫⁻ y in E, ENNReal.ofReal B * F (T y) := lintegral_mono_ae
      ((ae_restrict_iff' mE).mpr (ae_of_all _ hDom))
    _ = ENNReal.ofReal B * ∫⁻ y in T '' E, F y := by
      change (∫⁻ y in E, ENNReal.ofReal B * (F ∘ T) y) = _
      rw [lintegral_const_mul _ (mF.comp mT.measurable)]
      congr 1
      exact hMap.setLIntegral_comp_emb mT F E
    _ ≤ ENNReal.ofReal B * ∫⁻ y, F y := by gcongr; exact Measure.restrict_le_self
    _ = _ := by rw [show (∫⁻ y, F y) = 1 from lintegral_gelfandTsetlinLinkDensity hx,mul_one]

end HalfSpaceKPZ.Polymer
