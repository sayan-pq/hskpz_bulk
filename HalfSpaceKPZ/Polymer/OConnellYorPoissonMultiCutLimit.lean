module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonInteriorLimit

/-! # Local limit at finitely many cuts of the pinned nonintersecting bridge -/

noncomputable section

public section

open Filter Finset Real
open scoped Topology NNReal

namespace HalfSpaceKPZ.Polymer

/-- Cylinder mass of a pinned nonintersecting Poisson bridge at the listed
interior times, in increasing order. -/
@[expose] def oyPoissonNonintersectingBridgeCylinderMass {m r : ℕ} (rate : ℝ≥0)
    (u : Fin (r+1) → ℝ) (t : ℝ) (a b : OYParticleConfiguration m)
    (c : Fin (r+1) → OYParticleConfiguration m) : ℝ :=
  oyPoissonNonintersectingTransition rate (u 0) a (c 0) *
    (∏ j : Fin r, oyPoissonNonintersectingTransition rate (u j.succ-u j.castSucc)
      (c j.castSucc) (c j.succ)) *
    oyPoissonNonintersectingTransition rate (t-u (Fin.last r)) (c (Fin.last r)) b /
    oyPoissonNonintersectingTransition rate t a b

/-- The coalescing deterministic bridge cylinder limit at any finite number
of strictly ordered interior time cuts. -/
theorem tendsto_oyPoissonNonintersectingBridgeCylinderMass_consecutiveBlocks {m r : ℕ}
    {t x : ℝ} {k : ℕ → ℕ} (u : Fin (r+1) → ℝ) (hu : StrictMono u) (h₀ : 0 < u 0)
    (hT : u (Fin.last r) < t) (b : ℕ → Fin (r+1) → OYParticleConfiguration m)
    (z : Fin (r+1) → Fin m → ℝ)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x))
    (hb : ∀ i j, Tendsto (fun N : ℕ ↦ ((b N i).level j:ℝ)/N) atTop (𝓝 (u i)))
    (hz : ∀ i j, Tendsto (fun N : ℕ ↦ (((b N i).level j:ℝ)-(N:ℝ)*u i)/√(N:ℝ)) atTop (𝓝 (z i j))) :
    Tendsto (fun N : ℕ ↦ (√(N:ℝ))^(m*(r+1))*
      oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) u t
        (oyConsecutiveParticleConfiguration m 0) (oyConsecutiveParticleConfiguration m (k N)) (b N)) atTop
      (𝓝 (oyGaussianEntranceDensity (u 0) (z 0) *
        (∏ j : Fin r, oyGaussianTransition (u j.succ-u j.castSucc) (z j.castSucc) (z j.succ)) *
        oyGaussianEntranceDensity (t-u (Fin.last r)) (fun i ↦ x-z (Fin.last r) i.rev) /
        oyGaussianConsecutiveNormalizer m t x)) := by
  let a := oyConsecutiveParticleConfiguration m 0
  let d (N : ℕ) := oyConsecutiveParticleConfiguration m (k N)
  let A (N : ℕ) := oyPoissonNonintersectingTransition (N:ℝ≥0) (u 0) a (b N 0)
  let B (N : ℕ) := oyPoissonNonintersectingTransition (N:ℝ≥0) (t-u (Fin.last r)) (b N (Fin.last r)) (d N)
  let C (N : ℕ) := oyPoissonNonintersectingTransition (N:ℝ≥0) t a (d N)
  let P (N : ℕ) (j : Fin r) := oyPoissonNonintersectingTransition (N:ℝ≥0) (u j.succ-u j.castSucc)
    (b N j.castSucc) (b N j.succ)
  let H (N : ℕ) := ∏ i : Fin m, √(N:ℝ)*(√(N:ℝ))^i.val
  let J (N : ℕ) := ∏ i : Fin m, √(N:ℝ)*(N:ℝ)^i.val
  let R (N : ℕ) := (√(N:ℝ))^m
  have ht := (h₀.trans_le (hu.monotone (Fin.zero_le (Fin.last r)))).trans hT
  have hA : Tendsto (fun N ↦ H N*A N) atTop (𝓝 (oyGaussianEntranceDensity (u 0) (z 0))) := by
    simpa only [A,H,a,oyPoissonNonintersectingTransition,oyConsecutiveParticleConfiguration,zero_add,
      NNReal.coe_natCast,oyGaussianEntranceDensity] using
      tendsto_det_oyPoissonAtom_consecutiveStart h₀ (z 0) (hb 0) (hz 0)
  have hB : Tendsto (fun N ↦ H N*B N) atTop
      (𝓝 (oyGaussianEntranceDensity (t-u (Fin.last r)) (fun i ↦ x-z (Fin.last r) i.rev))) := by
    simpa only [B,H,d,oyPoissonNonintersectingTransition,oyConsecutiveParticleConfiguration,
      NNReal.coe_natCast,oyGaussianEntranceDensity] using
      tendsto_det_oyPoissonAtom_consecutiveEnd hT (z (Fin.last r)) hk hx (hb (Fin.last r)) (hz (Fin.last r))
  have hC : Tendsto (fun N ↦ J N*C N) atTop (𝓝 (oyGaussianConsecutiveNormalizer m t x)) := by
    simpa only [C,J,a,d,oyPoissonNonintersectingTransition,oyConsecutiveParticleConfiguration,
      zero_add,NNReal.coe_natCast,oyGaussianConsecutiveNormalizer] using
      tendsto_det_oyPoissonAtom_consecutiveBlocks (m := m) ht hk hx
  have hP : Tendsto (fun N ↦ ∏ j : Fin r, R N*P N j) atTop
      (𝓝 (∏ j : Fin r, oyGaussianTransition (u j.succ-u j.castSucc) (z j.castSucc) (z j.succ))) := by
    apply tendsto_finsetProd
    intro j _
    exact tendsto_oyPoissonNonintersectingTransition_of_times (hu j.castSucc_lt_succ) _ _ _ _
      (hb j.castSucc) (hb j.succ) (hz j.castSucc) (hz j.succ)
  have hDen := oyGaussianConsecutiveNormalizer_pos m ht x
  refine (((hA.mul hP).mul hB).div hC hDen.ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hS : 0 < √(N:ℝ) := sqrt_pos.mpr hn
  have hJJ : J N ≠ 0 := (prod_pos (fun i _ ↦ mul_pos hS (pow_pos hn i.val))).ne'
  have hH : H N*H N = R N*J N := oyPoissonConsecutiveScale_mul_self m N
  change (H N*A N*(∏ j : Fin r, R N*P N j)*(H N*B N))/(J N*C N) =
    (√(N:ℝ))^(m*(r+1))*(A N*(∏ j : Fin r, P N j)*B N/C N)
  rw [prod_mul_distrib,Fin.prod_const,show (√(N:ℝ))^(m*(r+1)) = (R N)^r*R N by simp only [R,pow_mul,pow_succ]]
  rw [show H N*A N*((R N)^r*(∏ j : Fin r, P N j))*(H N*B N) =
      (H N*H N)*((R N)^r*(A N*(∏ j : Fin r, P N j)*B N)) by ring,hH]
  rw [show (R N*J N)*((R N)^r*(A N*(∏ j : Fin r, P N j)*B N)) =
      ((R N)^r*R N)*(J N*(A N*(∏ j : Fin r, P N j)*B N)) by ring,
    mul_div_assoc,mul_div_mul_left _ _ hJJ]

end HalfSpaceKPZ.Polymer
