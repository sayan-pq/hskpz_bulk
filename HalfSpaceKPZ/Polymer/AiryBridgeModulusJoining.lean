module

public import HalfSpaceKPZ.Probability.DyadicCriticalModulus
import Mathlib.Algebra.Order.Floor.Ring

/-! # Passing from local bridge moduli to a full window -/

noncomputable section
public section

open Real Set

namespace HalfSpaceKPZ.Polymer

/-- Brownian modulus on a window with an upper bound on its duration. -/
@[expose] def airyWindowModulus (H r : ℝ) : ℝ :=
  sqrt (r*(1+log (H/r)))

theorem sqrt_le_airyWindowModulus {H r : ℝ} (hr : 0 ≤ r) (hrH : r ≤ H) :
    sqrt r ≤ airyWindowModulus H r := by
  rcases hr.eq_or_lt with h|h
  · simp [← h,airyWindowModulus]
  have hLog := log_nonneg ((le_div_iff₀ h).mpr (by simpa only [one_mul] using hrH))
  apply sqrt_le_sqrt
  nlinarith only [mul_nonneg hr hLog]

theorem airyWindowModulus_mono {H x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyH : y ≤ H) :
    airyWindowModulus H x ≤ airyWindowModulus H y := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,airyWindowModulus]
  have hy := h.trans_le hxy
  have hH := hy.trans_le hyH
  have hLog := log_nonneg ((le_div_iff₀ hy).mpr (by simpa only [one_mul] using hyH))
  have hSplit : log (H/x) = log (H/y)+log (y/x) := by
    rw [← log_mul (div_ne_zero hH.ne' hy.ne') (div_ne_zero hy.ne' h.ne')]
    congr 1
    field_simp
  have hSmall := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy h)) hx
  rw [mul_sub, mul_one, show x*(y/x) = y by field_simp] at hSmall
  apply sqrt_le_sqrt
  rw [hSplit]
  nlinarith only [hSmall,mul_nonneg (sub_nonneg.mpr hxy) hLog]

/-- A rescaled unit-interval modulus gives the same bound in physical time. -/
theorem sqrt_mul_unitModulus_le {H T x : ℝ} (hHT : T ≤ H) (hT : 0 < T) (hx : 0 ≤ x) :
    sqrt T*sqrt (x*(1-log x)) ≤ airyWindowModulus H (T*x) := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,airyWindowModulus]
  have hTx : 0 < T*x := mul_pos hT h
  have hLog : log (1/x) ≤ log (H/(T*x)) := by
    apply log_le_log (one_div_pos.mpr h)
    apply (div_le_div_iff₀ h hTx).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hHT hx]
  rw [one_div,log_inv] at hLog
  rw [← sqrt_mul hT.le]
  apply sqrt_le_sqrt
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hTx.le

private theorem uniformMesh_cover (m : ℕ) {T s : ℝ} (hT : 0 < T)
    (hs : s ∈ Icc 0 (((m+1:ℕ):ℝ)*T)) :
    ∃ r : Fin (m+1), (r.val:ℝ)*T ≤ s ∧ s ≤ ((r.val:ℝ)+1)*T := by
  let x := s/T
  have hx₀ : 0 ≤ x := div_nonneg hs.1 hT.le
  have hx₁ : x ≤ (m+1:ℕ) := (div_le_iff₀ hT).mpr hs.2
  let r : Fin (m+1) := ⟨min m ⌊x⌋₊,Nat.lt_succ_of_le (min_le_left _ _)⟩
  have hL : (r.val:ℝ) ≤ x :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hx₀)
  have hU : x ≤ (r.val:ℝ)+1 := by
    by_cases h : m ≤ ⌊x⌋₊
    · simpa only [r,min_eq_left h,Nat.cast_add,Nat.cast_one] using hx₁
    · exact (Nat.lt_floor_add_one x).le.trans_eq (by rw [show r.val = ⌊x⌋₊ from min_eq_right (le_of_not_ge h)])
  exact ⟨r,(le_div_iff₀ hT).mp hL,(div_le_iff₀ hT).mp hU⟩

/-- Affine interpolation of the endpoint values on a slab. -/
@[expose] def airySlabChord (T a b u : ℝ) : ℝ :=
  a+u/T*(b-a)

/-- Removing the chord on every slab yields a global modulus once the grid
values are close to a Lipschitz reference function. -/
theorem airyWindow_dist_le_of_slab_moduli (m : ℕ) {T H E L B : ℝ}
    (hT : 0 < T) (hD : ((m+1:ℕ):ℝ)*T ≤ H)
    (hE : 0 ≤ E) (hL : 0 ≤ L) (hB : 0 ≤ B) (f g : ℝ → ℝ)
    (hPin : ∀ j : Fin (m+2), |f ((j.val:ℝ)*T)-g ((j.val:ℝ)*T)| ≤ E)
    (hLip : ∀ s ∈ Icc (0:ℝ) (((m+1:ℕ):ℝ)*T), ∀ t ∈ Icc (0:ℝ) (((m+1:ℕ):ℝ)*T),
      dist (g s) (g t) ≤ L*dist s t)
    (hSlab : ∀ (j : Fin (m+1)) (u v : ℝ), u ∈ Icc 0 T → v ∈ Icc 0 T →
      let a := (j.val:ℝ)*T
      let b := ((j.val:ℝ)+1)*T
      dist (f (a+u)-airySlabChord T (f a) (f b) u)
        (f (a+v)-airySlabChord T (f a) (f b) v) ≤ B*airyWindowModulus H (dist u v)) :
    ∀ s ∈ Icc (0:ℝ) (((m+1:ℕ):ℝ)*T), ∀ t ∈ Icc (0:ℝ) (((m+1:ℕ):ℝ)*T),
      dist (f s) (f t) ≤ 3*(L*sqrt H+2*E/sqrt T+B)*airyWindowModulus H (dist s t) := by
  let D : ℝ := ((m+1:ℕ):ℝ)*T
  let K := L*sqrt H+2*E/sqrt T+B
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hTH : T ≤ H := by
    have hz : (1:ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ m+1 by omega)
    exact (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hz hT.le : T ≤ D).trans hD
  have hTimes (j : Fin (m+2)) : (j.val:ℝ)*T ∈ Icc (0:ℝ) D := by
    refine ⟨by positivity, mul_le_mul_of_nonneg_right ?_ hT.le⟩
    exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hDP (x y : ℝ) (hx : x ∈ Icc (0:ℝ) D) (hy : y ∈ Icc (0:ℝ) D) : dist x y ≤ H := by
    rw [Real.dist_eq,abs_le]
    exact ⟨by linarith only [hx.1,hy.2,hD], by linarith only [hy.1,hx.2,hD]⟩
  have hRoot (z : ℝ) (h₀ : 0 ≤ z) (h₁ : z ≤ H) :
      z ≤ sqrt H * airyWindowModulus H z := by
    conv_lhs => rw [← mul_self_sqrt h₀]
    exact mul_le_mul (sqrt_le_sqrt h₁) (sqrt_le_airyWindowModulus h₀ h₁)
      (sqrt_nonneg _) (sqrt_nonneg _)
  have hRootT (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ T) :
      x/T ≤ airyWindowModulus H x/sqrt T := by
    have hPos := sqrt_pos.mpr hT
    calc
      x/T = (sqrt x/sqrt T)*(sqrt x/sqrt T) := by
        rw [div_mul_div_comm,mul_self_sqrt hx₀,mul_self_sqrt hT.le]
      _ ≤ airyWindowModulus H x/sqrt T := by
        refine (mul_le_of_le_one_right (by positivity) ((div_le_one hPos).mpr (sqrt_le_sqrt hx₁))).trans ?_
        exact div_le_div_of_nonneg_right (sqrt_le_airyWindowModulus hx₀ (hx₁.trans hTH)) hPos.le
  have hPinDist (j l : Fin (m+2)) :
      dist (f ((j.val:ℝ)*T)) (f ((l.val:ℝ)*T)) ≤ 2*E+L*dist ((j.val:ℝ)*T) ((l.val:ℝ)*T) := by
    let a := (j.val:ℝ)*T
    let b := (l.val:ℝ)*T
    have h₀ : dist (f a) (g a) ≤ E := by simpa only [Real.dist_eq] using hPin j
    have h₁ : dist (g b) (f b) ≤ E := by rw [dist_comm,Real.dist_eq]; exact hPin l
    calc
      _ ≤ dist (f a) (g a) + (dist (g a) (g b)+dist (g b) (f b)) :=
        (dist_triangle (f a) (g a) (f b)).trans
          (add_le_add_right (dist_triangle (g a) (g b) (f b)) (dist (f a) (g a)))
      _ ≤ _ := by linarith only [h₀,h₁,hLip a (hTimes j) b (hTimes l)]
  have hWithin (j : Fin (m+1)) (u v : ℝ) (hu : u ∈ Icc 0 T) (hv : v ∈ Icc 0 T) :
      dist (f ((j.val:ℝ)*T+u)) (f ((j.val:ℝ)*T+v)) ≤ K*airyWindowModulus H (dist u v) := by
    let a := (j.val:ℝ)*T
    let b := ((j.val:ℝ)+1)*T
    have hPins : dist (f b) (f a) ≤ 2*E+L*T := by
      have h := hPinDist j.succ j.castSucc
      simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_succ] at h
      change dist (f b) (f a) ≤ 2*E+L*dist b a at h
      simpa only [Real.dist_eq, show b-a = T by dsimp [a,b]; ring, abs_of_pos hT] using h
    have hUv : dist u v ≤ T := by
      rw [Real.dist_eq,abs_le]
      exact ⟨by linarith [hu.1,hv.2],by linarith [hu.2,hv.1]⟩
    have hChord : dist (airySlabChord T (f a) (f b) u) (airySlabChord T (f a) (f b) v) =
        (dist u v/T)*dist (f b) (f a) := by
      simp only [Real.dist_eq,airySlabChord]
      rw [show f a+u/T*(f b-f a)-(f a+v/T*(f b-f a)) = ((u-v)/T)*(f b-f a) by ring,
        abs_mul,abs_div,abs_of_pos hT]
    have hDH : dist u v ≤ H := hUv.trans hTH
    have hG := hSlab j u v hu hv
    dsimp only at hG
    change dist (f (a+u)-airySlabChord T (f a) (f b) u)
      (f (a+v)-airySlabChord T (f a) (f b) v) ≤ _ at hG
    calc
      _ ≤ dist (f (a+u)-airySlabChord T (f a) (f b) u)
          (f (a+v)-airySlabChord T (f a) (f b) v) +
          dist (airySlabChord T (f a) (f b) u) (airySlabChord T (f a) (f b) v) := by
        rw [Real.dist_eq,Real.dist_eq,Real.dist_eq, show f (a+u)-f (a+v) =
          (f (a+u)-airySlabChord T (f a) (f b) u-(f (a+v)-airySlabChord T (f a) (f b) v))+
          (airySlabChord T (f a) (f b) u-airySlabChord T (f a) (f b) v) by ring]
        exact abs_add_le _ _
      _ ≤ B*airyWindowModulus H (dist u v)+(dist u v/T)*(2*E+L*T) := by
        rw [hChord]
        exact add_le_add hG (mul_le_mul_of_nonneg_left hPins (by positivity))
      _ ≤ _ := by
        have h₁ := mul_le_mul_of_nonneg_left (hRootT _ dist_nonneg hUv) (show 0 ≤ 2*E by positivity)
        have h₂ := mul_le_mul_of_nonneg_left (hRoot _ dist_nonneg hDH) hL
        have he : dist u v/T*(2*E+L*T) = 2*E*(dist u v/T)+L*dist u v := by
          field_simp
        rw [he]
        unfold K
        linarith only [h₁,h₂,
          show 2*E/sqrt T*airyWindowModulus H (dist u v) =
            2*E*(airyWindowModulus H (dist u v)/sqrt T) by ring,
          show (L*sqrt H+2*E/sqrt T+B)*airyWindowModulus H (dist u v) =
            L*(sqrt H*airyWindowModulus H (dist u v))+
              (2*E/sqrt T)*airyWindowModulus H (dist u v)+B*airyWindowModulus H (dist u v) by ring]
  intro s hs t ht
  wlog hst : s ≤ t generalizing s t
  · simpa only [dist_comm] using this t ht s hs (le_of_not_ge hst)
  obtain ⟨j,hj₀,hj₁⟩ := uniformMesh_cover m hT hs
  obtain ⟨l,hl₀,hl₁⟩ := uniformMesh_cover m hT ht
  have hH := hDP s t hs ht
  have hLocal (r : Fin (m+1)) (x y : ℝ) (hx₀ : (r.val:ℝ)*T ≤ x) (hx₁ : x ≤ ((r.val:ℝ)+1)*T)
      (hy₀ : (r.val:ℝ)*T ≤ y) (hy₁ : y ≤ ((r.val:ℝ)+1)*T) (hxy : dist x y ≤ dist s t) :
      dist (f x) (f y) ≤ K*airyWindowModulus H (dist s t) := by
    let a := (r.val:ℝ)*T
    have hx : x-a ∈ Icc (0:ℝ) T := ⟨by linarith,by dsimp [a]; nlinarith only [hx₁]⟩
    have hy : y-a ∈ Icc (0:ℝ) T := ⟨by linarith,by dsimp [a]; nlinarith only [hy₁]⟩
    have h := hWithin r (x-a) (y-a) hx hy
    change dist (f (a+(x-a))) (f (a+(y-a))) ≤ K*airyWindowModulus H (dist (x-a) (y-a)) at h
    rw [add_sub_cancel,add_sub_cancel,dist_sub_right] at h
    exact h.trans (mul_le_mul_of_nonneg_left (airyWindowModulus_mono dist_nonneg hxy hH) hK)
  by_cases hjl : j < l
  · let a := ((j.val:ℝ)+1)*T
    let b := (l.val:ℝ)*T
    have hab : a ≤ b := mul_le_mul_of_nonneg_right (by
      exact_mod_cast (show j.val+1 ≤ l.val from hjl)) hT.le
    have ha := hLocal j s a hj₀ hj₁ (by dsimp [a]; nlinarith) le_rfl (by
      rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hj₁),abs_of_nonpos (sub_nonpos.mpr hst)]
      linarith only [hab,hl₀])
    have hb := hLocal l b t le_rfl (by dsimp [b]; nlinarith) hl₀ hl₁ (by
      rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hl₀),abs_of_nonpos (sub_nonpos.mpr hst)]
      linarith only [hab,hj₁])
    have hp : dist (f a) (f b) ≤ K*airyWindowModulus H (dist s t) := by
      by_cases he : j.val+1 = l.val
      · have hEq : a = b := by dsimp [a,b]; exact congrArg (·*T) (by exact_mod_cast he)
        rw [hEq,dist_self]
        exact mul_nonneg hK (sqrt_nonneg _)
      have hGap : T ≤ dist a b := by
        have hlt : (j.val:ℝ)+2 ≤ (l.val:ℝ) := by
          exact_mod_cast (show j.val+2 ≤ l.val by
            have hh : j.val < l.val := hjl
            omega)
        rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hab)]
        dsimp [a,b]
        nlinarith only [mul_le_mul_of_nonneg_right hlt hT.le]
      have hxy : dist a b ≤ dist s t := by
        rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hab),abs_of_nonpos (sub_nonpos.mpr hst)]
        linarith only [hj₁,hl₀]
      have hp := hPinDist j.succ l.castSucc
      simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_succ] at hp
      change dist (f a) (f b) ≤ 2*E+L*dist a b at hp
      have h₁ : 1 ≤ airyWindowModulus H (dist s t)/sqrt T :=
        (le_div_iff₀ (sqrt_pos.mpr hT)).mpr (by
          simpa only [one_mul] using (sqrt_le_sqrt (hGap.trans hxy)).trans (sqrt_le_airyWindowModulus dist_nonneg hH))
      have h₂ := mul_le_mul_of_nonneg_left ((hxy.trans (hRoot _ dist_nonneg hH))) hL
      have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*E by positivity)
      refine hp.trans ?_
      unfold K
      rw [add_mul,add_mul,show 2*E/sqrt T*airyWindowModulus H (dist s t) =
        2*E*(airyWindowModulus H (dist s t)/sqrt T) by ring]
      simp only [mul_one] at h₃
      have h' := add_le_add h₃ h₂
      rw [← mul_assoc,add_comm (2*E*_) _] at h'
      exact h'.trans (le_add_of_nonneg_right (mul_nonneg hB (sqrt_nonneg _)))
    change _ ≤ 3*K*airyWindowModulus H (dist s t)
    exact ((dist_triangle (f s) (f a) (f t)).trans (add_le_add_right (dist_triangle (f a) (f b) (f t)) _)).trans
      (by linarith only [ha,hb,hp])
  · have hlj : l ≤ j := le_of_not_gt hjl
    have hsub : ((l.val:ℝ)+1)*T ≤ ((j.val:ℝ)+1)*T :=
      mul_le_mul_of_nonneg_right (by gcongr; exact_mod_cast (show l.val ≤ j.val from hlj)) hT.le
    have hloc := hLocal j s t hj₀ hj₁ (hj₀.trans hst) (hl₁.trans hsub) le_rfl
    change _ ≤ 3*K*airyWindowModulus H (dist s t)
    exact hloc.trans (by
      have h : 0 ≤ K*airyWindowModulus H (dist s t) := by unfold airyWindowModulus; positivity
      linarith)

end HalfSpaceKPZ.Polymer
