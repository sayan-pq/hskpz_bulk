module

public import HalfSpaceKPZ.Polymer.TropicalRankThreeChronologicalWords
public import HalfSpaceKPZ.Polymer.TropicalRankThreeWordConcatenation

/-! # Exact independent laws of grouped microscopic word bins -/

noncomputable section
public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped Classical NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

private abbrev μ := (rankThreePoissonClockProductLaw : Measure (ℕ → RankThreeWord))

@[expose] def emptyRankThreeWord : RankThreeWord := ⟨0,Fin.elim0⟩

/-- Chronological concatenation of `n` microscopic bins starting with `a`. -/
@[expose] def rankThreePoissonBlockWord (a : ℕ) : ℕ → (ℕ → RankThreeWord) → RankThreeWord
  | 0,_ => emptyRankThreeWord
  | n+1,ω => (rankThreePoissonBlockWord a n ω).append (ω (a+n))

/-- The global prefix at the end of a block is the old prefix followed by
all the letters from that block. -/
theorem rankThreeChronologicalLetters_add (ω : ℕ → RankThreeWord) (a n : ℕ) :
    rankThreeChronologicalLetters ω (a+n) = rankThreeChronologicalLetters ω a ++
      List.ofFn (rankThreePoissonBlockWord a n ω).letters := by
  induction n with
  | zero => simp [rankThreePoissonBlockWord,emptyRankThreeWord]
  | succ n ih =>
    rw [Nat.add_succ,rankThreeChronologicalLetters,rankThreePoissonBlockWord,
      RankThreeWord.ofFn_append,ih,List.append_assoc]

private theorem rankThreePoissonBlockWord_congr (a n : ℕ) {ω ω' : ℕ → RankThreeWord}
    (h : ∀ q ∈ Finset.Ico a (a+n), ω q = ω' q) :
    rankThreePoissonBlockWord a n ω = rankThreePoissonBlockWord a n ω' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rankThreePoissonBlockWord,rankThreePoissonBlockWord]
    congr 1
    · exact ih (fun q hq ↦ h q (Finset.Ico_subset_Ico_right (by omega) hq))
    · exact h _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)

private def rankThreePoissonBlockFold (a n : ℕ) (u : ↥(Finset.Ico a (a+n)) → RankThreeWord) : RankThreeWord :=
  rankThreePoissonBlockWord a n (fun q ↦ if h : q ∈ Finset.Ico a (a+n) then u ⟨q,h⟩ else emptyRankThreeWord)

private theorem rankThreePoissonBlockFold_apply (a n : ℕ) (ω : ℕ → RankThreeWord) :
    rankThreePoissonBlockFold a n (fun q ↦ ω q.val) = rankThreePoissonBlockWord a n ω :=
  rankThreePoissonBlockWord_congr a n fun q hq ↦ by simp [hq]

theorem measurable_rankThreePoissonBlockWord (a n : ℕ) : Measurable (rankThreePoissonBlockWord a n) := by
  let g (ω : ℕ → RankThreeWord) (j : ↥(Finset.Ico a (a+n))) := ω j.val
  have mg : Measurable g := Measurable.of_eval fun j ↦ measurable_pi_apply j.val
  have h : Measurable (rankThreePoissonBlockFold a n) := Measurable.of_discrete
  rw [← show rankThreePoissonBlockFold a n ∘ g = rankThreePoissonBlockWord a n from
    funext (rankThreePoissonBlockFold_apply a n)]
  exact h.comp mg

private theorem independent_rankThreeClockWords : iIndepFun (fun k (ω : ℕ → RankThreeWord) ↦ ω k) μ :=
  iIndepFun_infinitePi (P := fun _ : ℕ ↦ rankThreePoissonWordLaw 3)
    (X := fun _ ω ↦ ω) (fun _ ↦ measurable_id)

private theorem rankThreePoissonWordLaw_zero : rankThreePoissonWordLaw 0 = Measure.dirac emptyRankThreeWord := by
  have hp0 : poissonMeasure 0 = Measure.dirac 0 := by
    apply Measure.ext_of_singleton
    intro n
    cases n <;> simp [poissonMeasure_singleton]
  ext S hS : 1
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  let F : RankThreeWord → ℝ := S.indicator fun _ ↦ 1
  have hF (w : RankThreeWord) : F w ∈ Icc (0:ℝ) 1 := by by_cases h : w ∈ S <;> simp [F,h]
  have h := integral_rankThreePoissonWordLaw 0 F hF
  rw [hp0,tsum_eq_single 0] at h
  · have hSum : (∑ w : Fin 0 → Fin 3, F ⟨0,w⟩) = F emptyRankThreeWord := by
      rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin 3)]
      · rfl
      · exact fun w _ hne ↦ (hne (Subsingleton.elim _ _)).elim
      · exact fun hnot ↦ (hnot (mem_univ _)).elim
    have h' : (∫ w, F w ∂rankThreePoissonWordLaw 0) = F emptyRankThreeWord := by
      simpa only [measureReal_def,Measure.dirac_apply_of_mem (Set.mem_singleton _),
        ENNReal.toReal_one,one_mul,pow_zero,div_one,hSum] using h
    by_cases hmem : emptyRankThreeWord ∈ S
    · simpa [F,hmem,integral_indicator hS,Measure.dirac_apply_of_mem hmem,measureReal_def] using h'
    · simpa [F,hmem,integral_indicator hS,Measure.dirac_apply' _ hS,measureReal_def] using h'
  · intro n hn
    rw [measureReal_def,Measure.dirac_apply' _ (measurableSet_singleton _),
      indicator_of_notMem (Set.notMem_singleton_iff.mpr hn.symm)]
    simp

/-- A consecutive block of `n` independent rate-three words is a single
word of intensity `3n`. -/
theorem hasLaw_rankThreePoissonBlockWord (a n : ℕ) :
    HasLaw (rankThreePoissonBlockWord a n) (rankThreePoissonWordLaw (3*(n:ℝ≥0)))
      (rankThreePoissonClockProductLaw : Measure (ℕ → RankThreeWord)) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,rankThreePoissonWordLaw_zero,rankThreePoissonBlockWord]
    exact ⟨aemeasurable_const,by simp⟩
  | succ n ih =>
    have hDis : Disjoint (Finset.Ico a (a+n)) ({a+n} : Finset ℕ) :=
      Finset.disjoint_singleton_right.mpr (fun h ↦ (Finset.mem_Ico.mp h).2.false)
    have hi := independent_rankThreeClockWords.indepFun_finset (Finset.Ico a (a+n)) {a+n} hDis
      (fun k ↦ measurable_pi_apply k)
    let v : ↥({a+n} : Finset ℕ) := ⟨a+n,mem_singleton_self _⟩
    have mv : Measurable (fun z : ↥({a+n} : Finset ℕ) → RankThreeWord ↦ z v) := measurable_pi_apply v
    have mf : Measurable (rankThreePoissonBlockFold a n) := Measurable.of_discrete
    have hi' := hi.comp mf mv
    have he : IndepFun (rankThreePoissonBlockWord a n) (fun ω : ℕ → RankThreeWord ↦ ω (a+n)) μ := by
      have heq : (rankThreePoissonBlockFold a n ∘ fun ω : ℕ → RankThreeWord ↦
          fun p : ↥(Finset.Ico a (a+n)) ↦ ω p.val) = rankThreePoissonBlockWord a n :=
        funext (rankThreePoissonBlockFold_apply a n)
      rw [← heq]
      exact hi'
    have hbin : HasLaw (fun ω : ℕ → RankThreeWord ↦ ω (a+n)) (rankThreePoissonWordLaw 3) μ :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ rankThreePoissonWordLaw 3) (a+n)).hasLaw
    have hPair := (indepFun_iff_hasLaw_prodMk_prod ih hbin).mp he
    have hApp : HasLaw (fun p : RankThreeWord × RankThreeWord ↦ p.1.append p.2)
        (rankThreePoissonWordLaw (3*(n:ℝ≥0)+3))
        ((rankThreePoissonWordLaw (3*(n:ℝ≥0))).prod (rankThreePoissonWordLaw 3)) :=
      ⟨Measurable.of_discrete.aemeasurable,map_rankThreePoissonWordLaw_append _ _⟩
    simpa only [rankThreePoissonBlockWord,Nat.cast_succ,mul_add,mul_one,Function.comp_def] using hApp.comp hPair

/-- All the consecutive blocks determined by a finite microscopic grid
are independent Poisson words, with means proportional to the gaps. -/
theorem hasLaw_rankThreePoissonBlockWords {r : ℕ} (k : Fin (r+1) → ℕ) (hk : Monotone k) :
    HasLaw (fun ω (j : Fin r) ↦ rankThreePoissonBlockWord (k j.castSucc) (k j.succ-k j.castSucc) ω)
      (Measure.pi fun j : Fin r ↦ rankThreePoissonWordLaw (3*((k j.succ-k j.castSucc:ℕ):ℝ≥0)))
      (rankThreePoissonClockProductLaw : Measure (ℕ → RankThreeWord)) := by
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
  let P := rankThreePoissonWordLaw 3
  let F (ω : ℕ → RankThreeWord) (p : J) := ω (e p)
  let G (ω : ℕ → RankThreeWord) (j : Fin r) (p : S j) := ω p.val
  let c (x : J → RankThreeWord) (j : Fin r) (p : S j) := x ⟨j,p⟩
  have mF : Measurable F := Measurable.of_eval fun p ↦ measurable_pi_apply (e p)
  have mc : Measurable c := Measurable.of_eval fun j ↦ Measurable.of_eval fun p ↦ measurable_pi_apply (⟨j,p⟩ : J)
  have mG : Measurable G := mc.comp mF
  have hF : μ.map F = Measure.pi (fun _ : J ↦ P) := by
    have h := independent_rankThreeClockWords.precomp he
    have h' : μ.map F = Measure.pi (fun p : J ↦ μ.map (fun ω ↦ ω (e p))) :=
      h.map_fun_eq_pi_map (fun p ↦ (measurable_pi_apply (e p)).aemeasurable)
    rw [h']
    exact congrArg Measure.pi (funext fun p ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ P) (e p))
  have hG : μ.map G = Measure.pi (fun j : Fin r ↦ Measure.pi (fun _ : S j ↦ P)) := by
    change μ.map (c ∘ F) = _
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
  let H (j : Fin r) := rankThreePoissonBlockFold (a j) (n j)
  have mH (j : Fin r) : Measurable (H j) := Measurable.of_discrete
  have hH (j : Fin r) : (Measure.pi (fun _ : S j ↦ P)).map (H j) =
      rankThreePoissonWordLaw (3*((n j:ℕ):ℝ≥0)) := by
    let g (ω : ℕ → RankThreeWord) (p : S j) := ω p.val
    have mg : Measurable g := Measurable.of_eval fun p ↦ measurable_pi_apply p.val
    have hmap : μ.map g = Measure.pi (fun _ : S j ↦ P) := by
      have h := independent_rankThreeClockWords.precomp
        (show Function.Injective (fun p : S j ↦ p.val) from Subtype.val_injective)
      have he : μ.map g = Measure.pi (fun p : S j ↦ μ.map (fun ω ↦ ω p.val)) :=
        h.map_fun_eq_pi_map (fun p ↦ (measurable_pi_apply p.val).aemeasurable)
      rw [he]
      exact congrArg Measure.pi (funext fun p ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ P) p.val)
    rw [← hmap,Measure.map_map (mH j) mg]
    have he : H j ∘ g = rankThreePoissonBlockWord (a j) (n j) := funext fun ω ↦
      rankThreePoissonBlockFold_apply (a j) (n j) ω
    rw [he]
    exact (hasLaw_rankThreePoissonBlockWord (a j) (n j)).map_eq
  let T (y : (j : Fin r) → S j → RankThreeWord) (j : Fin r) := H j (y j)
  have mT : Measurable T := Measurable.of_eval fun j ↦ (mH j).comp (measurable_pi_apply j)
  have hEq : T ∘ G = fun ω (j : Fin r) ↦ rankThreePoissonBlockWord (a j) (n j) ω :=
    funext fun ω ↦ funext fun j ↦ rankThreePoissonBlockFold_apply (a j) (n j) ω
  refine ⟨(Measurable.of_eval fun j ↦ measurable_rankThreePoissonBlockWord (a j) (n j)).aemeasurable,?_⟩
  rw [← hEq,← Measure.map_map mT mG,hG]
  change (Measure.pi (fun j : Fin r ↦ Measure.pi (fun _ : S j ↦ P))).map (fun y j ↦ H j (y j)) = _
  rw [Measure.pi_map_pi (fun j ↦ (mH j).aemeasurable)]
  simp_rw [hH]
  rfl

end HalfSpaceKPZ.Polymer
