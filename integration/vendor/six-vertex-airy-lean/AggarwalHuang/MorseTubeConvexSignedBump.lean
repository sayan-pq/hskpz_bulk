import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # A signed interior bump preserving the exact left Morse-tube budgets -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 1800000

def morseTubeBumpSign (z : ℂ) : ℝ := if 0 ≤ z.im then 1 else -1
def morseTubeBumpWeight (t : ℝ) : ℝ := t*(1-t)/100
def morseTubeBumpWeightDeriv (t : ℝ) : ℝ := (1-2*t)/100
def morseTubeBumpLinear (r : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  ((1-t:ℝ):ℂ)*(-(r:ℂ))+(t:ℂ)*z
def morseTubeBumpAux (r : ℝ) (z : ℂ) : ℂ :=
  ((-r/2:ℝ):ℂ)+((morseTubeBumpSign z*r/2:ℝ):ℂ)*I
def morseTubeConvexSignedBump (r : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  ((1-morseTubeBumpWeight t:ℝ):ℂ)*morseTubeBumpLinear r z t+
    (morseTubeBumpWeight t:ℂ)*morseTubeBumpAux r z
def morseTubeConvexSignedBumpDeriv (r : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  ((1-morseTubeBumpWeight t:ℝ):ℂ)*(z+(r:ℂ))+
    (morseTubeBumpWeightDeriv t:ℂ)*(morseTubeBumpAux r z-morseTubeBumpLinear r z t)

@[simp] theorem morseTubeConvexSignedBump_zero (r : ℝ) (z : ℂ) : morseTubeConvexSignedBump r z 0=-(r:ℂ) := by
  simp [morseTubeConvexSignedBump,morseTubeBumpWeight,morseTubeBumpLinear]
@[simp] theorem morseTubeConvexSignedBump_one (r : ℝ) (z : ℂ) : morseTubeConvexSignedBump r z 1=z := by
  simp [morseTubeConvexSignedBump,morseTubeBumpWeight,morseTubeBumpLinear]

theorem hasDerivAt_morseTubeConvexSignedBump (r : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (morseTubeConvexSignedBump r z) (morseTubeConvexSignedBumpDeriv r z t) t := by
  have hW : HasDerivAt morseTubeBumpWeight (morseTubeBumpWeightDeriv t) t := by
    convert ((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)).div_const 100 using 1
    · funext u
      simp only [morseTubeBumpWeight, Pi.mul_apply, id_eq]
      try ring
    dsimp only [morseTubeBumpWeight,morseTubeBumpWeightDeriv,id_eq]
    ring
  have hL : HasDerivAt (morseTubeBumpLinear r z) (z+(r:ℂ)) t := by
    convert ((((hasDerivAt_id t).const_sub 1).ofReal_comp).mul_const (-(r:ℂ))).add
      ((hasDerivAt_id t).ofReal_comp.mul_const z) using 1
    · funext u
      simp only [morseTubeBumpLinear, Pi.add_apply, id_eq]
      try push_cast
      try ring
    try dsimp only [morseTubeBumpLinear,id_eq]
    push_cast
    ring
  have h := (((hW.const_sub 1).ofReal_comp).mul hL).add
    (hW.ofReal_comp.mul_const (morseTubeBumpAux r z))
  convert h using 1
  · rfl
  try dsimp only [morseTubeConvexSignedBump,morseTubeConvexSignedBumpDeriv]
  push_cast
  ring

theorem morseTubeConvexSignedBump_tube_bounds {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hzRe : z.re ≤ -r/8) (hzNorm : ‖z‖ ≤ 2*r) :
    (∀ t ∈ Icc (0:ℝ) 1,
      (morseTubeConvexSignedBump r z t).re ≤ -r/8 ∧
      ‖morseTubeConvexSignedBump r z t‖ ≤ 2*r ∧
      ‖morseTubeConvexSignedBumpDeriv r z t‖ ≤ 4*r) ∧
    (∀ t ∈ Ioo (0:ℝ) 1,morseTubeBumpSign z*(morseTubeConvexSignedBump r z t).im > 0) := by
  let σ := morseTubeBumpSign z
  have hσ : σ=1 ∨ σ= -1 := by dsimp only [σ,morseTubeBumpSign];split_ifs <;> simp
  have hσAbs : |σ|=1 := by rcases hσ with h|h <;> rw [h] <;> norm_num
  have hσSq : σ^2=1 := by rcases hσ with h|h <;> rw [h] <;> norm_num
  have hσIm : 0 ≤ σ*z.im := by
    dsimp only [σ,morseTubeBumpSign]
    split_ifs with h
    · simpa only [one_mul] using h
    · simp only [neg_one_mul]
      exact neg_nonneg.mpr (le_of_not_ge h)
  have hAuxRe : (morseTubeBumpAux r z).re=-r/2 := by simp [morseTubeBumpAux]
  have hAuxIm : (morseTubeBumpAux r z).im=σ*r/2 := by simp [morseTubeBumpAux,σ]
  have hAuxNorm : ‖morseTubeBumpAux r z‖ ≤ r := by
    have h := Complex.norm_le_abs_re_add_abs_im (morseTubeBumpAux r z)
    rw [hAuxRe,hAuxIm,abs_div,abs_neg,abs_of_pos hr,abs_div,abs_mul,hσAbs,one_mul,
      abs_of_pos hr] at h
    norm_num at h
    linarith only [h]
  have hWeight (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      0 ≤ morseTubeBumpWeight t ∧ morseTubeBumpWeight t ≤ 1/100 ∧
      |morseTubeBumpWeightDeriv t| ≤ 1/100 := by
    have h0 : 0 ≤ t*(1-t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    have h1 : t*(1-t) ≤ 1 := by nlinarith only [ht.2,sq_nonneg t]
    refine ⟨div_nonneg h0 (by norm_num),?_,?_⟩
    · exact (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<100)).mpr h1
    · dsimp only [morseTubeBumpWeightDeriv]
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<100)]
      apply (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<100)).mpr
      exact abs_le.mpr ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
  have hLinear (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      (morseTubeBumpLinear r z t).re ≤ -r/8 ∧ ‖morseTubeBumpLinear r z t‖ ≤ 2*r := by
    have ht0 : 0 ≤ 1-t := sub_nonneg.mpr ht.2
    constructor
    · have h := mul_le_mul_of_nonneg_left hzRe ht.1
      simp only [morseTubeBumpLinear,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,Complex.neg_re,Complex.neg_im,zero_mul,sub_zero] at *
      nlinarith only [h,ht.1,ht.2,hr]
    · calc
        ‖morseTubeBumpLinear r z t‖ ≤ ‖((1-t:ℝ):ℂ)*(-(r:ℂ))‖+‖(t:ℂ)*z‖ := norm_add_le _ _
        _ = (1-t)*r+t*‖z‖ := by
          rw [norm_mul,norm_mul,norm_neg,Complex.norm_real,Complex.norm_real,Complex.norm_real,
            Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht0,abs_of_pos hr,abs_of_nonneg ht.1]
        _ ≤ (1-t)*r+t*(2*r) := add_le_add_right (mul_le_mul_of_nonneg_left hzNorm ht.1) _
        _ ≤ 2*r := by nlinarith only [ht.2,hr]
  constructor
  · intro t ht
    obtain ⟨hw0,hw1,hwd⟩ := hWeight t ht
    have hwOne : 0 ≤ 1-morseTubeBumpWeight t := by linarith only [hw1]
    obtain ⟨hLRe,hLNorm⟩ := hLinear t ht
    have hNorm : ‖morseTubeConvexSignedBump r z t‖ ≤ 2*r := by
      calc
        _ ≤ ‖((1-morseTubeBumpWeight t:ℝ):ℂ)*morseTubeBumpLinear r z t‖+
          ‖(morseTubeBumpWeight t:ℂ)*morseTubeBumpAux r z‖ := norm_add_le _ _
        _ = (1-morseTubeBumpWeight t)*‖morseTubeBumpLinear r z t‖+
            morseTubeBumpWeight t*‖morseTubeBumpAux r z‖ := by
          rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
            abs_of_nonneg hwOne,abs_of_nonneg hw0]
        _ ≤ (1-morseTubeBumpWeight t)*(2*r)+morseTubeBumpWeight t*(2*r) := add_le_add
          (mul_le_mul_of_nonneg_left hLNorm hwOne) (mul_le_mul_of_nonneg_left (hAuxNorm.trans (by linarith only [hr])) hw0)
        _ = _ := by ring
    have hRe : (morseTubeConvexSignedBump r z t).re ≤ -r/8 := by
      have h := add_le_add (mul_le_mul_of_nonneg_left hLRe hwOne)
        (mul_le_mul_of_nonneg_left (show (morseTubeBumpAux r z).re ≤ -r/8 from by rw [hAuxRe];linarith only [hr]) hw0)
      simp only [morseTubeConvexSignedBump,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero]
      convert h using 1
      ring
    have hDeriv : ‖morseTubeConvexSignedBumpDeriv r z t‖ ≤ 4*r := by
      have hZR : ‖z+(r:ℂ)‖ ≤ 3*r := by
        have h := norm_add_le z (r:ℂ)
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at h
        linarith only [h,hzNorm]
      have hAL : ‖morseTubeBumpAux r z-morseTubeBumpLinear r z t‖ ≤ 3*r :=
        (norm_sub_le _ _).trans (by linarith only [hAuxNorm,hLNorm])
      calc
        _ ≤ ‖((1-morseTubeBumpWeight t:ℝ):ℂ)*(z+(r:ℂ))‖+
          ‖(morseTubeBumpWeightDeriv t:ℂ)*(morseTubeBumpAux r z-morseTubeBumpLinear r z t)‖ := norm_add_le _ _
        _ = (1-morseTubeBumpWeight t)*‖z+(r:ℂ)‖+
          |morseTubeBumpWeightDeriv t| * ‖morseTubeBumpAux r z-morseTubeBumpLinear r z t‖ := by
          rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hwOne]
        _ ≤ 1*(3*r)+(1/100)*(3*r) := add_le_add
          (mul_le_mul (by linarith only [hw0]) hZR (norm_nonneg _) (by norm_num))
          (mul_le_mul hwd hAL (norm_nonneg _) (by norm_num))
        _ ≤ _ := by linarith only [hr]
    exact ⟨hRe,hNorm,hDeriv⟩
  · intro t ht
    have htC : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
    obtain ⟨hw0,hw1,_⟩ := hWeight t htC
    have hwPos : 0 < morseTubeBumpWeight t := div_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) (by norm_num)
    have hFirst : 0 ≤ (1-morseTubeBumpWeight t)*t*(σ*z.im) :=
      mul_nonneg (mul_nonneg (by linarith only [hw1]) ht.1.le) hσIm
    have hIm : σ*(morseTubeConvexSignedBump r z t).im=
        (1-morseTubeBumpWeight t)*t*(σ*z.im)+morseTubeBumpWeight t*r/2 := by
      dsimp only [morseTubeConvexSignedBump]
      simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul]
      rw [show (morseTubeBumpLinear r z t).im=t*z.im by simp [morseTubeBumpLinear],hAuxIm]
      calc
        _ = (1-morseTubeBumpWeight t)*t*(σ*z.im)+morseTubeBumpWeight t*σ^2*r/2 := by ring
        _ = _ := by rw [hσSq];ring
    change 0 < σ*(morseTubeConvexSignedBump r z t).im
    rw [hIm]
    have hSecond : 0 < morseTubeBumpWeight t*r/2 := by positivity
    linarith only [hFirst,hSecond]

theorem continuous_morseTubeConvexSignedBump (r : ℝ) (z : ℂ) :
    Continuous (morseTubeConvexSignedBump r z) :=
  continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_morseTubeConvexSignedBump r z t).continuousAt)

theorem continuous_morseTubeConvexSignedBumpDeriv (r : ℝ) (z : ℂ) :
    Continuous (morseTubeConvexSignedBumpDeriv r z) := by
  unfold morseTubeConvexSignedBumpDeriv morseTubeBumpWeight morseTubeBumpWeightDeriv morseTubeBumpLinear
  fun_prop

theorem morseTubeConvexSignedBump_im_ne_zero {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hzRe : z.re ≤ -r/8) (hzNorm : ‖z‖ ≤ 2*r) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (morseTubeConvexSignedBump r z t).im ≠ 0 := by
  have h := (morseTubeConvexSignedBump_tube_bounds hr hzRe hzNorm).2 t ht
  intro he
  rw [he,mul_zero] at h
  exact (lt_irrefl (0:ℝ)) h

end
end AggarwalHuang
