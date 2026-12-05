module

public import HalfSpaceKPZ.Polymer.TropicalPoissonClockLimit
public import HalfSpaceKPZ.Polymer.TropicalPoissonWordConcatenation

/-! # Exact independent laws of grouped microscopic word bins -/

noncomputable section
public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped Classical NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

variable {d : ℕ}

private abbrev μ (d : ℕ) := (tropicalPoissonClockLaw d : Measure (ℕ → TropicalWord d))

/-- All chronological letters through the first `k` microscopic bins. -/
@[expose] def tropicalChronologicalLetters (ω : ℕ → TropicalWord d) : ℕ → List (Fin (d+1))
  | 0 => []
  | k+1 => tropicalChronologicalLetters ω k ++ List.ofFn (ω k).letters

@[expose] def emptyTropicalWord : TropicalWord d := ⟨0,Fin.elim0⟩

/-- Chronological concatenation of `n` microscopic bins starting with `a`. -/
@[expose] def tropicalPoissonBlockWord (a : ℕ) : ℕ → (ℕ → TropicalWord d) → TropicalWord d
  | 0,_ => emptyTropicalWord
  | n+1,ω => (tropicalPoissonBlockWord a n ω).append (ω (a+n))

/-- The global prefix at the end of a block is the old prefix followed by
all the letters from that block. -/
theorem tropicalChronologicalLetters_add (ω : ℕ → TropicalWord d) (a n : ℕ) :
    tropicalChronologicalLetters ω (a+n) = tropicalChronologicalLetters ω a ++
      List.ofFn (tropicalPoissonBlockWord a n ω).letters := by
  induction n with
  | zero => simp [tropicalPoissonBlockWord,emptyTropicalWord]
  | succ n ih =>
    change tropicalChronologicalLetters ω ((a+n)+1) = _
    rw [tropicalChronologicalLetters,tropicalPoissonBlockWord,
      TropicalWord.ofFn_append,ih,List.append_assoc]

private theorem tropicalPoissonBlockWord_congr (a n : ℕ) {ω ω' : ℕ → TropicalWord d}
    (h : ∀ q ∈ Finset.Ico a (a+n), ω q = ω' q) :
    tropicalPoissonBlockWord a n ω = tropicalPoissonBlockWord a n ω' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tropicalPoissonBlockWord,tropicalPoissonBlockWord]
    congr 1
    · exact ih (fun q hq ↦ h q (Finset.Ico_subset_Ico_right (by omega) hq))
    · exact h _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)

private def tropicalPoissonBlockFold (a n : ℕ) (u : ↥(Finset.Ico a (a+n)) → TropicalWord d) : TropicalWord d :=
  tropicalPoissonBlockWord a n (fun q ↦ if h : q ∈ Finset.Ico a (a+n) then u ⟨q,h⟩ else emptyTropicalWord)

private theorem tropicalPoissonBlockFold_apply (a n : ℕ) (ω : ℕ → TropicalWord d) :
    tropicalPoissonBlockFold a n (fun q ↦ ω q.val) = tropicalPoissonBlockWord a n ω :=
  tropicalPoissonBlockWord_congr a n fun q hq ↦ by simp [hq]

theorem measurable_tropicalPoissonBlockWord (a n : ℕ) : Measurable (tropicalPoissonBlockWord (d := d) a n) := by
  let g (ω : ℕ → TropicalWord d) (j : ↥(Finset.Ico a (a+n))) := ω j.val
  have mg : Measurable g := Measurable.of_eval fun j ↦ measurable_pi_apply j.val
  have h : Measurable (tropicalPoissonBlockFold (d := d) a n) := Measurable.of_discrete
  rw [← show tropicalPoissonBlockFold a n ∘ g = tropicalPoissonBlockWord a n from
    funext (tropicalPoissonBlockFold_apply a n)]
  exact h.comp mg

private theorem independent_tropicalClockWords : iIndepFun (fun k (ω : ℕ → TropicalWord d) ↦ ω k) (μ d) :=
  iIndepFun_infinitePi (P := fun _ : ℕ ↦ tropicalPoissonWordLaw d ((d+1:ℕ):ℝ≥0))
    (X := fun _ ω ↦ ω) (fun _ ↦ measurable_id)

private theorem tropicalPoissonWordLaw_zero : tropicalPoissonWordLaw d 0 = Measure.dirac emptyTropicalWord := by
  have hp0 : poissonMeasure 0 = Measure.dirac 0 := by
    apply Measure.ext_of_singleton
    intro n
    cases n <;> simp [poissonMeasure_singleton]
  ext S hS : 1
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  let F : TropicalWord d → ℝ := S.indicator fun _ ↦ 1
  have hF (w : TropicalWord d) : F w ∈ Icc (0:ℝ) 1 := by by_cases h : w ∈ S <;> simp [F,h]
  have h := integral_tropicalPoissonWordLaw 0 F hF
  rw [hp0,tsum_eq_single 0] at h
  · have hSum : (∑ w : Fin 0 → Fin (d+1), F ⟨0,w⟩) = F emptyTropicalWord := by
      rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin (d+1))]
      · rfl
      · exact fun w _ hne ↦ (hne (Subsingleton.elim _ _)).elim
      · exact fun hnot ↦ (hnot (mem_univ _)).elim
    have h' : (∫ w, F w ∂tropicalPoissonWordLaw d 0) = F emptyTropicalWord := by
      simpa only [measureReal_def,Measure.dirac_apply_of_mem (Set.mem_singleton _),
        ENNReal.toReal_one,one_mul,pow_zero,div_one,hSum] using h
    by_cases hmem : emptyTropicalWord ∈ S
    · simpa [F,hmem,integral_indicator hS,Measure.dirac_apply_of_mem hmem,measureReal_def] using h'
    · simpa [F,hmem,integral_indicator hS,Measure.dirac_apply' _ hS,measureReal_def] using h'
  · intro n hn
    rw [measureReal_def,Measure.dirac_apply' _ (measurableSet_singleton _),
      indicator_of_notMem (Set.notMem_singleton_iff.mpr hn.symm)]
    simp

/-- A consecutive block of `n` independent microscopic words gives the same
ordered letter law at `n` times the alphabet’s total intensity. -/
theorem hasLaw_tropicalPoissonBlockWord (a n : ℕ) :
    HasLaw (tropicalPoissonBlockWord a n) (tropicalPoissonWordLaw d (((d+1:ℕ):ℝ≥0)*(n:ℝ≥0)))
      (tropicalPoissonClockLaw d : Measure (ℕ → TropicalWord d)) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,tropicalPoissonWordLaw_zero,tropicalPoissonBlockWord]
    exact ⟨aemeasurable_const,by simp⟩
  | succ n ih =>
    have hDis : Disjoint (Finset.Ico a (a+n)) ({a+n} : Finset ℕ) :=
      Finset.disjoint_singleton_right.mpr (fun h ↦ (Finset.mem_Ico.mp h).2.false)
    have hi := (independent_tropicalClockWords (d := d)).indepFun_finset (Finset.Ico a (a+n)) {a+n} hDis
      (fun k ↦ measurable_pi_apply k)
    let v : ↥({a+n} : Finset ℕ) := ⟨a+n,mem_singleton_self _⟩
    have mv : Measurable (fun z : ↥({a+n} : Finset ℕ) → TropicalWord d ↦ z v) := measurable_pi_apply v
    have mf : Measurable (tropicalPoissonBlockFold (d := d) a n) := Measurable.of_discrete
    have hi' := hi.comp mf mv
    have he : IndepFun (tropicalPoissonBlockWord a n) (fun ω : ℕ → TropicalWord d ↦ ω (a+n)) (μ d) := by
      have heq : (tropicalPoissonBlockFold a n ∘ fun ω : ℕ → TropicalWord d ↦
          fun p : ↥(Finset.Ico a (a+n)) ↦ ω p.val) = tropicalPoissonBlockWord a n :=
        funext (tropicalPoissonBlockFold_apply a n)
      rw [← heq]
      exact hi'
    have hbin : HasLaw (fun ω : ℕ → TropicalWord d ↦ ω (a+n)) (tropicalPoissonWordLaw d ((d+1:ℕ):ℝ≥0)) (μ d) :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ tropicalPoissonWordLaw d ((d+1:ℕ):ℝ≥0)) (a+n)).hasLaw
    have hPair := (indepFun_iff_hasLaw_prodMk_prod ih hbin).mp he
    have hApp : HasLaw (fun p : TropicalWord d × TropicalWord d ↦ p.1.append p.2)
        (tropicalPoissonWordLaw d (((d+1:ℕ):ℝ≥0)*(n:ℝ≥0)+((d+1:ℕ):ℝ≥0)))
        ((tropicalPoissonWordLaw d (((d+1:ℕ):ℝ≥0)*(n:ℝ≥0))).prod (tropicalPoissonWordLaw d ((d+1:ℕ):ℝ≥0))) :=
      ⟨Measurable.of_discrete.aemeasurable,map_tropicalPoissonWordLaw_append d _ _⟩
    simpa only [tropicalPoissonBlockWord,Nat.cast_succ,mul_add,mul_one,Function.comp_def] using hApp.comp hPair

/-- All the consecutive blocks determined by a finite microscopic grid
are independent Poisson words, with means proportional to the gaps. -/
theorem hasLaw_tropicalPoissonBlockWords {r : ℕ} (k : Fin (r+1) → ℕ) (hk : Monotone k) :
    HasLaw (fun ω (j : Fin r) ↦ tropicalPoissonBlockWord (k j.castSucc) (k j.succ-k j.castSucc) ω)
      (Measure.pi fun j : Fin r ↦ tropicalPoissonWordLaw d (((d+1:ℕ):ℝ≥0)*((k j.succ-k j.castSucc:ℕ):ℝ≥0)))
      (tropicalPoissonClockLaw d : Measure (ℕ → TropicalWord d)) := by
  let a (j : Fin r) := k j.castSucc
  let n (j : Fin r) := k j.succ-a j
  let S (j : Fin r) := Finset.Ico (a j) (a j+n j)
  have hR (j : Fin r) : a j+n j = k j.succ := Nat.add_sub_of_le (hk (Fin.castSucc_le_succ j))
  let J := Σ j : Fin r, ↥(S j)
  let e (p : J) : ℕ := p.2.val
  have he : Function.Injective e := by
    rintro ⟨i,p⟩ ⟨j,q⟩ h
    have hp := Finset.mem_Ico.mp p.property
    have hq := Finset.mem_Ico.mp q.property
    have heq : p.val = q.val := h
    have hOrder {i j : Fin r} (hij : i < j) : k i.succ ≤ a j :=
      hk (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hij)))
    have hij : i=j := by
      rcases lt_trichotomy i j with hLT | hEQ | hGT
      · have h₀ := hOrder hLT
        rw [hR] at hp
        omega
      · exact hEQ
      · have h₀ := hOrder hGT
        rw [hR] at hq
        omega
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext heq)
  let P := tropicalPoissonWordLaw d ((d+1:ℕ):ℝ≥0)
  let F (ω : ℕ → TropicalWord d) (p : J) := ω (e p)
  let G (ω : ℕ → TropicalWord d) (j : Fin r) (p : S j) := ω p.val
  let c (x : J → TropicalWord d) (j : Fin r) (p : S j) := x ⟨j,p⟩
  have mF : Measurable F := Measurable.of_eval fun p ↦ measurable_pi_apply (e p)
  have mc : Measurable c := Measurable.of_eval fun j ↦ Measurable.of_eval fun p ↦ measurable_pi_apply (⟨j,p⟩ : J)
  have mG : Measurable G := mc.comp mF
  have hF : (μ d).map F = Measure.pi (fun _ : J ↦ P) := by
    have h := (independent_tropicalClockWords (d := d)).precomp he
    have h' : (μ d).map F = Measure.pi (fun p : J ↦ (μ d).map (fun ω ↦ ω (e p))) :=
      h.map_fun_eq_pi_map (fun p ↦ (measurable_pi_apply (e p)).aemeasurable)
    rw [h']
    exact congrArg Measure.pi (funext fun p ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ P) (e p))
  have hG : (μ d).map G = Measure.pi (fun j : Fin r ↦ Measure.pi (fun _ : S j ↦ P)) := by
    change (μ d).map (c ∘ F) = _
    rw [← Measure.map_map mc mF,hF]
    apply Measure.ext_of_singleton
    intro z
    have hPre : c ⁻¹' {z} = {fun p : J ↦ z p.1 p.2} := by
      ext f
      simp only [Set.mem_preimage,Set.mem_singleton_iff]
      constructor
      · intro h
        funext p
        exact congrFun (congrFun h p.1) p.2
      · intro h
        funext j p
        exact congrFun h ⟨j,p⟩
    rw [Measure.map_apply mc (measurableSet_singleton _),hPre,Measure.pi_singleton,Fintype.prod_sigma]
    simp only [Measure.pi_singleton]
  let H (j : Fin r) := tropicalPoissonBlockFold (d := d) (a j) (n j)
  have mH (j : Fin r) : Measurable (H j) := Measurable.of_discrete
  have hH (j : Fin r) : (Measure.pi (fun _ : S j ↦ P)).map (H j) =
      tropicalPoissonWordLaw d (((d+1:ℕ):ℝ≥0)*((n j:ℕ):ℝ≥0)) := by
    let g (ω : ℕ → TropicalWord d) (p : S j) := ω p.val
    have mg : Measurable g := Measurable.of_eval fun p ↦ measurable_pi_apply p.val
    have hmap : (μ d).map g = Measure.pi (fun _ : S j ↦ P) := by
      have h := (independent_tropicalClockWords (d := d)).precomp
        (show Function.Injective (fun p : S j ↦ p.val) from Subtype.val_injective)
      have he : (μ d).map g = Measure.pi (fun p : S j ↦ (μ d).map (fun ω ↦ ω p.val)) :=
        h.map_fun_eq_pi_map (fun p ↦ (measurable_pi_apply p.val).aemeasurable)
      rw [he]
      exact congrArg Measure.pi (funext fun p ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ P) p.val)
    rw [← hmap,Measure.map_map (mH j) mg]
    have he : H j ∘ g = tropicalPoissonBlockWord (a j) (n j) := funext fun ω ↦
      tropicalPoissonBlockFold_apply (a j) (n j) ω
    rw [he]
    exact (hasLaw_tropicalPoissonBlockWord (a j) (n j)).map_eq
  let T (y : (j : Fin r) → S j → TropicalWord d) (j : Fin r) := H j (y j)
  have mT : Measurable T := Measurable.of_eval fun j ↦ (mH j).comp (measurable_pi_apply j)
  have hEq : T ∘ G = fun ω (j : Fin r) ↦ tropicalPoissonBlockWord (a j) (n j) ω :=
    funext fun ω ↦ funext fun j ↦ tropicalPoissonBlockFold_apply (a j) (n j) ω
  refine ⟨(Measurable.of_eval fun j ↦ measurable_tropicalPoissonBlockWord (a j) (n j)).aemeasurable,?_⟩
  rw [← hEq,← Measure.map_map mT mG,hG]
  change (Measure.pi (fun j : Fin r ↦ Measure.pi (fun _ : S j ↦ P))).map (fun y j ↦ H j (y j)) = _
  rw [Measure.pi_map_pi (fun j ↦ (mH j).aemeasurable)]
  simp_rw [hH]
  rfl

end HalfSpaceKPZ.Polymer
