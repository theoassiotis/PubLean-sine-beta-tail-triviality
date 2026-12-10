module

public import SineBetaTailTriviality.CriticalCollisionCutoff
public import SineBetaTailTriviality.PairDensity
public import SineBetaTailTriviality.Dirichlet
public import SineBetaTailTriviality.LocalizedTranslation
public import SineBetaTailTriviality.SectorGradient
public import SineBetaDLR.ConfigurationBorel
public import Mathlib.Algebra.BigOperators.Option
import Mathlib.Logic.Equiv.Option
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators CompactlySupported ContDiff ENNReal

namespace SineBetaTailTriviality

open SineBetaDLR

noncomputable local instance criticalGapEnergyVagueTopology : TopologicalSpace Configuration :=
  Configuration.vagueTopology

/-- The source pair statistic on a labelled sector. Different labels count
even when they occupy the same site, as required for collision admissibility. -/
noncomputable def collisionPairStatistic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ℝ → ℝ → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else w (x i) (x j)

/-- The pair-statistic kernel in Assiotis–Suzuki 2607.22333v1, equation (2.4). -/
noncomputable def collisionPairKernel (bump h : ℝ → ℝ) (x y : ℝ) : ℝ :=
  bump x * bump y * h (x - y)

theorem collisionPairKernel_symm (bump : ℝ → ℝ) {h : ℝ → ℝ} (hh : Function.Even h)
    (x y : ℝ) : collisionPairKernel bump h x y = collisionPairKernel bump h y x := by
  have he : h (y - x) = h (x - y) := by simpa only [neg_sub] using hh (x - y)
  simp only [collisionPairKernel, he, mul_comm (bump x) (bump y)]

/-- Each fixed finite-volume sector is smooth, with collisions retained in
the domain of the finite sum. -/
theorem contDiff_collisionPairStatistic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ℝ → ℝ → ℝ} (hw : ContDiff ℝ ∞ (Function.uncurry w)) :
    ContDiff ℝ ∞ (collisionPairStatistic (ι := ι) w) := by
  unfold collisionPairStatistic
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  by_cases hij : i = j
  · simpa only [hij, ite_true] using (contDiff_const (c := (0 : ℝ)))
  · simp only [hij, ite_false]
    exact hw.comp ((contDiff_apply ℝ (fun _ : ι => ℝ) i).prodMk (contDiff_apply ℝ (fun _ : ι => ℝ) j))

theorem contDiff_collisionPairKernel {bump h : ℝ → ℝ}
    (hBump : ContDiff ℝ ∞ bump) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (Function.uncurry (collisionPairKernel bump h)) :=
  ((hBump.comp contDiff_fst).mul (hBump.comp contDiff_snd)).mul
    (hh.comp (contDiff_fst.sub contDiff_snd))

/-- Inserting the moving label into a fixed finite background contributes its
two ordered interactions with each of the remaining labels. -/
theorem collisionPairStatistic_option {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ℝ → ℝ → ℝ} (hw : ∀ x y, w x y = w y x) (u : ι → ℝ) (t : ℝ) :
    collisionPairStatistic w (fun o : Option ι => o.elim t u) =
      collisionPairStatistic w u + 2 * ∑ j, w t (u j) := by
  simp [collisionPairStatistic, Fintype.sum_option, Finset.sum_add_distrib, hw (y := t),
    two_mul, add_assoc, add_comm]

/-- First derivative of the marked term in equation (2.8), with the mark
represented by `Option.none` and every other coordinate fixed. -/
theorem hasDerivAt_collisionPairStatistic_option {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w dw : ℝ → ℝ → ℝ} (hw : ∀ x y, w x y = w y x) (u : ι → ℝ) (t : ℝ)
    (hD : ∀ j, HasDerivAt (fun r => w r (u j)) (dw t (u j)) t) :
    HasDerivAt (fun r => collisionPairStatistic w (fun o : Option ι => o.elim r u))
      (2 * ∑ j, dw t (u j)) t := by
  simp_rw [collisionPairStatistic_option hw u]
  have hSum := HasDerivAt.sum (u := Finset.univ) (fun j _ => hD j)
  simpa only [Finset.sum_apply] using (hSum.const_mul 2).const_add (collisionPairStatistic w u)

theorem collisionPairStatistic_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (w : ℝ → ℝ → ℝ) (u : κ → ℝ) :
    collisionPairStatistic w (u ∘ e) = collisionPairStatistic w u := by
  unfold collisionPairStatistic
  simp only [Function.comp_apply, ← e.injective.eq_iff]
  calc
    _ = ∑ i : ι, ∑ j : κ, if e i = j then 0 else w (u (e i)) (u j) := by
      apply Finset.sum_congr rfl
      intro i _
      exact e.sum_comp (fun j => if e i = j then 0 else w (u (e i)) (u j))
    _ = _ := e.sum_comp (fun i => ∑ j : κ, if i = j then 0 else w (u i) (u j))

/-- Marked derivative in a sector at an arbitrary label. The sum ranges only over the other labels. -/
theorem hasDerivAt_collisionPairStatistic_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w dw : ℝ → ℝ → ℝ} (hw : ∀ x y, w x y = w y x) (u : ι → ℝ) (i : ι)
    (hD : ∀ j : {j // j ≠ i}, HasDerivAt (fun r => w r (u j)) (dw (u i) (u j)) (u i)) :
    HasDerivAt (fun r => collisionPairStatistic w (Function.update u i r))
      (2 * ∑ j : {j // j ≠ i}, dw (u i) (u j)) (u i) := by
  let e := Equiv.optionSubtypeNe i
  have hEq (r : ℝ) : collisionPairStatistic w (Function.update u i r) =
      collisionPairStatistic w (fun j : Option {j // j ≠ i} => j.elim r fun j => u j) := by
    rw [← collisionPairStatistic_equiv e]
    congr 1
    funext j
    cases j with
    | none => simp [e]
    | some j =>
      change Function.update u i r (e (some j)) = u j
      rw [show e (some j) = j from Equiv.optionSubtypeNe_some i j]
      exact Function.update_of_ne j.property _ _
  simp_rw [hEq]
  exact hasDerivAt_collisionPairStatistic_option hw (fun j : {j // j ≠ i} => u j) (u i) hD

/-- Derivative of a single marked interaction. -/
theorem hasDerivAt_collisionPairKernel {bump h : ℝ → ℝ} {x y : ℝ}
    (hBump : DifferentiableAt ℝ bump x) (hh : DifferentiableAt ℝ h (x - y)) :
    HasDerivAt (fun t => collisionPairKernel bump h t y)
      (deriv bump x * bump y * h (x - y) + bump x * bump y * deriv h (x - y)) x := by
  have hDeriv := (hBump.hasDerivAt.mul_const (bump y)).mul
    (hh.hasDerivAt.comp x ((hasDerivAt_id x).sub_const y))
  have hFun : ((fun r => bump r * bump y) * (h ∘ fun r => id r - y)) =
      (fun r => collisionPairKernel bump h r y) := rfl
  rw [hFun] at hDeriv
  simpa only [Function.comp_apply, id_eq, mul_one] using hDeriv

/-- Algebraic expansion of one marked square into ordered pair and triple
contributions in Assiotis–Suzuki 2607.22333v1, equation (2.9). -/
theorem sum_neighbor_square_expansion {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℝ) :
    (∑ j ∈ s, a j) ^ 2 =
      (∑ j ∈ s, a j ^ 2) + ∑ j ∈ s, ∑ k ∈ s.erase j, a j * a k := by
  classical
  rw [pow_two, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_two, add_comm, Finset.sum_erase_add _ _ hj]

/-- Pointwise pre-energy estimate for a finite sector, with the diagonal part
counting two distinct labels and the cross term counting three distinct labels. -/
theorem sum_marked_energy_le_pair_add_triple {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ℝ) (a : ι → ι → ℝ) {C : ℝ}
    (hGrad : ∀ i, |g i| ≤ C * ∑ j ∈ Finset.univ.erase i, a i j) :
    (∑ i, |g i| ^ 2) ≤ C ^ 2 *
      ((∑ i, ∑ j ∈ Finset.univ.erase i, a i j ^ 2) +
        ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j, a i j * a i k) := by
  have h (i : ι) : |g i| ^ 2 ≤ C ^ 2 * ((∑ j ∈ Finset.univ.erase i, a i j ^ 2) +
      ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j, a i j * a i k) := by
    rw [← sum_neighbor_square_expansion, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hGrad i) 2
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => h i)

/-- The factorial pair integral is the product integral with the diagonal
contribution from identical labels subtracted once, including at collisions. -/
noncomputable def configurationCollisionPairStatistic (w : ℝ → ℝ → ℝ)
    (γ : Configuration) : ℝ :=
  (∫ x, ∫ y, w x y ∂γ.measure ∂γ.measure) - ∫ x, w x x ∂γ.measure

theorem configurationCollisionPairStatistic_ofTuple {n : ℕ} (w : ℝ → ℝ → ℝ)
    (x : Fin n → ℝ) : configurationCollisionPairStatistic w (Configuration.ofTuple x) =
      collisionPairStatistic w x := by
  simp only [configurationCollisionPairStatistic, Configuration.integral_ofTuple,
    collisionPairStatistic, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h (j : Fin n) : (if i = j then 0 else w (x i) (x j)) =
      w (x i) (x j) - if i = j then w (x i) (x i) else 0 := by
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  simp_rw [h, Finset.sum_sub_distrib]
  simp

theorem configurationCollisionPairStatistic_restrict (w : ℝ → ℝ → ℝ) (γ : Configuration)
    {s : Set ℝ} (hs : MeasurableSet s) (hw : ∀ x y, w x y ≠ 0 → x ∈ s ∧ y ∈ s) :
    configurationCollisionPairStatistic w (γ.restrict s hs) =
      configurationCollisionPairStatistic w γ := by
  unfold configurationCollisionPairStatistic
  change (∫ x in s, ∫ y in s, w x y ∂γ.measure ∂γ.measure) -
    (∫ x in s, w x x ∂γ.measure) = _
  have hInner (x : ℝ) : (∫ y in s, w x y ∂γ.measure) = ∫ y, w x y ∂γ.measure := by
    rw [← integral_indicator hs, Set.indicator_eq_self.mpr]
    exact fun y hy => (hw x y hy).2
  simp_rw [hInner]
  congr 1
  · rw [← integral_indicator hs, Set.indicator_eq_self.mpr]
    intro x hx
    by_contra hn
    exact hx (by simp [show ∀ y, w x y = 0 from fun y => by
      by_contra H; exact hn (hw x y H).1])
  · rw [← integral_indicator hs, Set.indicator_eq_self.mpr]
    exact fun x hx => (hw x x hx).1

/-- Vague continuity of the actual multiplicity-aware pair statistic. -/
theorem continuous_configurationCollisionPairStatistic
    {w : ℝ → ℝ → ℝ} (hw : Continuous (Function.uncurry w))
    (hws : HasCompactSupport (Function.uncurry w)) :
    Continuous (configurationCollisionPairStatistic w) := by
  let f : C_c(ℝ × ℝ, ℝ) := ⟨⟨Function.uncurry w, hw⟩, hws⟩
  have hPair : Continuous (fun γ : Configuration => ∫ x, ∫ y, w x y ∂γ.measure ∂γ.measure) :=
    continuous_iff_continuousAt.mpr fun γ => tendsto_product_counting_integral
      (γs := id) (γ := γ) tendsto_id f
  let d := fun x : ℝ => w x x
  have hD : Continuous d := hw.comp (continuous_id.prodMk continuous_id)
  have hKD : HasCompactSupport d := by
    apply HasCompactSupport.of_support_subset_isCompact (hws.image continuous_fst)
    intro x hx
    exact ⟨(x, x), subset_tsupport (Function.uncurry w) hx, rfl⟩
  exact hPair.sub (Configuration.continuous_integral_test d hD hKD)

/-- The local pair test has a finite label representation in any bounded window
containing the support of both kernel arguments. -/
theorem configurationCollisionPairStatistic_eq_restrictedTuple
    (w : ℝ → ℝ → ℝ) (γ : Configuration) {s : Set ℝ} (hs : MeasurableSet s)
    (hb : Bornology.IsBounded s) (hw : ∀ x y, w x y ≠ 0 → x ∈ s ∧ y ∈ s) :
    ∃ u : Fin (γ.count s) → s,
      Configuration.ofTuple (fun i => (u i : ℝ)) = γ.restrict s hs ∧
      configurationCollisionPairStatistic w γ = collisionPairStatistic w (fun i => (u i : ℝ)) := by
  obtain ⟨u, hu⟩ := Configuration.exists_tuple_of_mem_fibre hs (γ.restrict_fibre hs hb)
  refine ⟨u, hu, ?_⟩
  rw [← configurationCollisionPairStatistic_restrict w γ hs hw, ← hu,
    configurationCollisionPairStatistic_ofTuple]

theorem collisionPairStatistic_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ℝ → ℝ → ℝ} (hw : ∀ x y, 0 ≤ w x y) (u : ι → ℝ) :
    0 ≤ collisionPairStatistic w u := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact le_rfl
  · exact hw _ _

theorem configurationCollisionPairStatistic_nonneg {w : ℝ → ℝ → ℝ}
    (hNonneg : ∀ x y, 0 ≤ w x y) (γ : Configuration) {s : Set ℝ}
    (hs : MeasurableSet s) (hb : Bornology.IsBounded s)
    (hw : ∀ x y, w x y ≠ 0 → x ∈ s ∧ y ∈ s) :
    0 ≤ configurationCollisionPairStatistic w γ := by
  obtain ⟨u, _, hu⟩ := configurationCollisionPairStatistic_eq_restrictedTuple w γ hs hb hw
  rw [hu]
  exact collisionPairStatistic_nonneg hNonneg _

private theorem exists_distinct_labels_of_collision {n : ℕ} (u : Fin n → ℝ) {x : ℝ}
    (hx : 2 ≤ (Configuration.ofTuple u).measure {x}) :
    ∃ i j, i ≠ j ∧ u i = x ∧ u j = x := by
  classical
  have h : (2 : ℝ≥0∞) ≤ ∑ i, if u i = x then 1 else 0 := by
    change (2 : ℝ≥0∞) ≤ (∑ i, Measure.dirac (u i)) {x} at hx
    simpa only [Measure.finsetSum_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator, Set.mem_singleton_iff, Pi.one_apply] using hx
  by_contra! hOnly
  by_cases hExists : ∃ i, u i = x
  · obtain ⟨i, hi⟩ := hExists
    have hTerm (j : Fin n) : (if u j = x then (1 : ℝ≥0∞) else 0) = if j = i then 1 else 0 := by
      by_cases hj : j = i
      · simp [hj, hi]
      · simp [hj, hOnly i j (Ne.symm hj) hi]
    simp_rw [hTerm] at h
    simp at h
  · push Not at hExists
    simp [hExists] at h

/-- The ordered pair statistic counts at least two unit contributions at an
actual doubled site. This verifies the pointwise part of Lemma 2.2. -/
theorem two_le_configurationCollisionPairStatistic_of_collision
    {w : ℝ → ℝ → ℝ} (hNonneg : ∀ x y, 0 ≤ w x y) (γ : Configuration)
    {s : Set ℝ} (hs : MeasurableSet s) (hb : Bornology.IsBounded s)
    (hw : ∀ x y, w x y ≠ 0 → x ∈ s ∧ y ∈ s) {x : ℝ} (hx : x ∈ s)
    (hCollision : 2 ≤ γ.measure {x}) (hKernel : w x x = 1) :
    2 ≤ configurationCollisionPairStatistic w γ := by
  classical
  obtain ⟨u, hu, hStat⟩ := configurationCollisionPairStatistic_eq_restrictedTuple w γ hs hb hw
  have hMass : 2 ≤ (Configuration.ofTuple (fun i => (u i : ℝ))).measure {x} := by
    rw [hu]
    change 2 ≤ γ.measure.restrict s {x}
    rw [Measure.restrict_apply (measurableSet_singleton _), Set.singleton_inter_of_mem hx]
    exact hCollision
  obtain ⟨i, j, hne, hi, hj⟩ := exists_distinct_labels_of_collision (fun i => (u i : ℝ)) hMass
  rw [hStat]
  let a := fun k l => if k = l then 0 else w (u k : ℝ) (u l : ℝ)
  have hA (k l : Fin (γ.count s)) : 0 ≤ a k l := by
    by_cases h : k = l <;> simp [a, h, hNonneg]
  have hI : 1 ≤ ∑ l, a i l := by
    have h := Finset.single_le_sum (fun l _ => hA i l) (Finset.mem_univ j)
    simpa [a, hne, hi, hj, hKernel] using h
  have hJ : 1 ≤ ∑ l, a j l := by
    have h := Finset.single_le_sum (fun l _ => hA j l) (Finset.mem_univ i)
    simpa [a, hne.symm, hi, hj, hKernel] using h
  change 2 ≤ ∑ k, ∑ l, a k l
  calc
    2 ≤ (∑ l, a i l) + ∑ l, a j l := by linarith
    _ = ∑ k ∈ ({i,j} : Finset _), ∑ l, a k l := by rw [Finset.sum_pair hne]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ =>
      Finset.sum_nonneg fun l _ => hA k l)

/-- A fixed smooth saturation satisfying the companion paper's (2.3). -/
noncomputable def collisionPairSaturation (s : ℝ) : ℝ := Real.smoothTransition (2 * s - 1)

theorem contDiff_collisionPairSaturation : ContDiff ℝ ∞ collisionPairSaturation := by
  have hId : ContDiff ℝ ∞ (id : ℝ → ℝ) := contDiff_id
  exact Real.smoothTransition.contDiff.comp (((contDiff_const (c := (2 : ℝ))).mul hId).sub contDiff_const)

theorem exists_pos_bound_collisionPairSaturation_deriv :
    ∃ C : ℝ, 0 < C ∧ ∀ x, |deriv collisionPairSaturation x| ≤ C := by
  obtain ⟨K, hK, hB⟩ := exists_pos_bound_smoothTransition_deriv
  refine ⟨K * 2, mul_pos hK (by norm_num), fun x => ?_⟩
  have hSmooth : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
  have hInner : HasDerivAt (fun z : ℝ => 2 * z - 1) 2 x := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const 1
  have he : deriv collisionPairSaturation x = deriv Real.smoothTransition (2 * x - 1) * 2 :=
    ((hSmooth (2 * x - 1)).hasDerivAt.comp x hInner).deriv
  rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_right (hB _) (by norm_num)

/-- The bounded configuration cutoff from the companion paper's (2.5). -/
noncomputable def configurationCollisionPairCutoff (w : ℝ → ℝ → ℝ) (γ : Configuration) : ℝ :=
  collisionPairSaturation (configurationCollisionPairStatistic w γ)

theorem configurationCollisionPairCutoff_nonneg (w : ℝ → ℝ → ℝ) (γ : Configuration) :
    0 ≤ configurationCollisionPairCutoff w γ := Real.smoothTransition.nonneg _

theorem continuous_configurationCollisionPairCutoff
    {w : ℝ → ℝ → ℝ} (hw : Continuous (Function.uncurry w))
    (hws : HasCompactSupport (Function.uncurry w)) :
    Continuous (configurationCollisionPairCutoff w) :=
  Real.smoothTransition.continuous.comp
    (((continuous_configurationCollisionPairStatistic hw hws).const_mul 2).sub continuous_const)

/-- The pointwise L² estimate before applying the second factorial identity in (2.6). -/
theorem configurationCollisionPairCutoff_sq_le {w : ℝ → ℝ → ℝ} {γ : Configuration}
    (hStat : 0 ≤ configurationCollisionPairStatistic w γ) :
    configurationCollisionPairCutoff w γ ^ 2 ≤ 2 * configurationCollisionPairStatistic w γ := by
  by_cases h : configurationCollisionPairStatistic w γ ≤ 1 / 2
  · have hz : configurationCollisionPairCutoff w γ = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hz]
    simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hStat
  · have hm : configurationCollisionPairCutoff w γ ≤ 1 := Real.smoothTransition.le_one _
    have hp := configurationCollisionPairCutoff_nonneg w γ
    have hs := pow_le_pow_left₀ hp hm 2
    linarith

/-- The cutoff has an open half-superlevel neighborhood of any collision set
where the diagonal kernel equals one. -/
theorem configurationCollisionPairCutoff_open_and_covers
    {w : ℝ → ℝ → ℝ} (hwC : Continuous (Function.uncurry w))
    (hws : HasCompactSupport (Function.uncurry w)) (hNonneg : ∀ x y, 0 ≤ w x y)
    {J s : Set ℝ} (hJ : J ⊆ s) (hs : MeasurableSet s) (hb : Bornology.IsBounded s)
    (hw : ∀ x y, w x y ≠ 0 → x ∈ s ∧ y ∈ s) (hDiag : ∀ x ∈ J, w x x = 1) :
    IsOpen {γ | (1 / 2 : ℝ) < configurationCollisionPairCutoff w γ} ∧
    {γ | ∃ x ∈ J, 2 ≤ γ.measure {x}} ⊆ {γ | (1 / 2 : ℝ) < configurationCollisionPairCutoff w γ} := by
  refine ⟨isOpen_lt continuous_const (continuous_configurationCollisionPairCutoff hwC hws), ?_⟩
  rintro γ ⟨x, hx, hγ⟩
  have h := two_le_configurationCollisionPairStatistic_of_collision hNonneg γ hs hb hw (hJ hx)
    hγ (hDiag x hx)
  have he : configurationCollisionPairCutoff w γ = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  change (1 / 2 : ℝ) < configurationCollisionPairCutoff w γ
  rw [he]
  norm_num

private theorem Configuration.ofTuple_append_eq_add {m n : ℕ} (u : Fin m → ℝ) (x : Fin n → ℝ) :
    Configuration.ofTuple (Fin.append u x) = (Configuration.ofTuple u).add (Configuration.ofTuple x) := by
  apply Configuration.ext_measure
  change (∑ i : Fin (m + n), Measure.dirac (Fin.append u x i)) =
    (∑ i : Fin m, Measure.dirac (u i)) + ∑ i : Fin n, Measure.dirac (x i)
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- The cutoff satisfies the exact bounded, locally measurable, smooth sector
core definition. The fixed background can have arbitrary multiplicities. -/
theorem smoothLocal_configurationCollisionPairCutoff {w : ℝ → ℝ → ℝ}
    (hwC : ContDiff ℝ ∞ (Function.uncurry w)) (hws : HasCompactSupport (Function.uncurry w))
    {r : ℝ} (hr : 0 < r) (hw : ∀ x y, w x y ≠ 0 → x ∈ Ioo (-r) r ∧ y ∈ Ioo (-r) r) :
    SmoothLocal (configurationCollisionPairCutoff w) := by
  refine ⟨(Metric.isBounded_Icc (0 : ℝ) 1).subset ?_, ⟨r, hr, ?_⟩, ?_⟩
  · rintro _ ⟨γ, rfl⟩
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · have hrestrict : @Measurable Configuration Configuration (regionSigma (Ioo (-r) r))
        Configuration.instMeasurableSpace (fun γ => γ.restrict (Ioo (-r) r) measurableSet_Ioo) := by
      rw [regionSigma_eq_comap measurableSet_Ioo]
      exact measurable_iff_comap_le.mpr le_rfl
    have hEq : configurationCollisionPairCutoff w = configurationCollisionPairCutoff w ∘
        (fun γ => γ.restrict (Ioo (-r) r) measurableSet_Ioo) := by
      funext γ
      unfold configurationCollisionPairCutoff
      rw [Function.comp_apply, configurationCollisionPairStatistic_restrict w γ measurableSet_Ioo hw]
    rw [hEq]
    exact (continuous_configurationCollisionPairCutoff hwC.continuous hws).measurable.comp hrestrict
  · intro s _ η _ n
    let I := Ioo (-r) r
    have hI : MeasurableSet I := measurableSet_Ioo
    have hIB : Bornology.IsBounded I := Metric.isBounded_Ioo _ _
    obtain ⟨v, hv⟩ := Configuration.exists_tuple_of_mem_fibre hI (η.restrict_fibre hI hIB)
    let u : Fin (η.count I) → ℝ := fun i => v i
    have hApp (x : Fin n → ℝ) : ((η.add (Configuration.ofTuple x)).restrict I hI) =
        (Configuration.ofTuple (Fin.append u x)).restrict I hI := by
      apply Configuration.ext_measure
      rw [Configuration.ofTuple_append_eq_add, show Configuration.ofTuple u = η.restrict I hI from hv]
      change (η.measure + (Configuration.ofTuple x).measure).restrict I =
        (η.measure.restrict I + (Configuration.ofTuple x).measure).restrict I
      rw [Measure.restrict_add, Measure.restrict_add, Measure.restrict_restrict hI, inter_self]
    have hEq : (fun x : Fin n → ℝ => configurationCollisionPairCutoff w (η.add (Configuration.ofTuple x))) =
        fun x => collisionPairSaturation (collisionPairStatistic w (Fin.append u x)) := by
      funext x
      unfold configurationCollisionPairCutoff
      congr 1
      rw [← configurationCollisionPairStatistic_restrict w (η.add (Configuration.ofTuple x)) hI hw,
        hApp, configurationCollisionPairStatistic_restrict w _ hI hw,
        configurationCollisionPairStatistic_ofTuple]
    have hAppend : ContDiff ℝ ∞ (fun x : Fin n → ℝ => Fin.append u x) := by
      apply contDiff_pi.2
      intro i
      induction i using Fin.addCases with
      | left j => simpa only [Fin.append_left] using (contDiff_const (c := u j))
      | right j => simpa only [Fin.append_right] using (contDiff_apply ℝ (fun _ : Fin n => ℝ) j)
    rw [hEq]
    exact (contDiff_collisionPairSaturation.comp
      ((contDiff_collisionPairStatistic hwC).comp hAppend)).contDiffOn

/-- The checked source cutoff gives a core test once its marked energy is finite. -/
noncomputable def configurationCollisionPairCore (P : PointProcess) {w : ℝ → ℝ → ℝ}
    (hwC : ContDiff ℝ ∞ (Function.uncurry w)) (hws : HasCompactSupport (Function.uncurry w))
    {r : ℝ} (hr : 0 < r) (hw : ∀ x y, w x y ≠ 0 → x ∈ Ioo (-r) r ∧ y ∈ Ioo (-r) r)
    (hEnergy : preEnergy P (configurationCollisionPairCutoff w) < ⊤) : CoreFunction P where
  toFun := configurationCollisionPairCutoff w
  smoothLocal := smoothLocal_configurationCollisionPairCutoff hwC hws hr hw
  memL2 := by
    apply MemLp.of_bound (continuous_configurationCollisionPairCutoff hwC.continuous hws).measurable.aestronglyMeasurable 1
    exact ae_of_all _ fun γ => by
      rw [Real.norm_of_nonneg (configurationCollisionPairCutoff_nonneg w γ)]
      exact Real.smoothTransition.le_one _
  finiteEnergy := hEnergy

/-- The statistic of a sector depends only on its interior labels whenever
both arguments of the kernel vanish outside the window. -/
theorem configurationCollisionPairStatistic_add_ofTuple_of_outside {w : ℝ → ℝ → ℝ}
    {s : Set ℝ} (hs : MeasurableSet s) (hw : ∀ x y, w x y ≠ 0 → x ∈ s ∧ y ∈ s)
    (η : Configuration) (hη : η.measure s = 0) {n : ℕ} (x : Fin n → ℝ) :
    configurationCollisionPairStatistic w (η.add (Configuration.ofTuple x)) =
      collisionPairStatistic w x := by
  have hRestrict : (η.add (Configuration.ofTuple x)).restrict s hs = (Configuration.ofTuple x).restrict s hs := by
    apply Configuration.ext_measure
    change (η.measure + (Configuration.ofTuple x).measure).restrict s =
      (Configuration.ofTuple x).measure.restrict s
    rw [Measure.restrict_add, Measure.restrict_eq_zero.2 hη, zero_add]
  rw [← configurationCollisionPairStatistic_restrict w (η.add (Configuration.ofTuple x)) hs hw,
    hRestrict, configurationCollisionPairStatistic_restrict w _ hs hw,
    configurationCollisionPairStatistic_ofTuple]

/-- Derivative of the actual configuration cutoff for a mark in a finite
sector. This is the chain-rule transition in equations (2.8) and (2.10). -/
theorem particleGradient_configurationCollisionPairCutoff_sector {w dw : ℝ → ℝ → ℝ}
    {s : Set ℝ} (hs : MeasurableSet s) (hw : ∀ x y, w x y ≠ 0 → x ∈ s ∧ y ∈ s)
    (hwSymm : ∀ x y, w x y = w y x) (η : Configuration) (hη : η.measure s = 0)
    {n : ℕ} (x : Fin n → ℝ) (i : Fin n)
    (hD : ∀ j : {j // j ≠ i}, HasDerivAt (fun r => w r (x j)) (dw (x i) (x j)) (x i)) :
    particleGradient (configurationCollisionPairCutoff w) (η.add (Configuration.ofTuple x)) (x i) =
      deriv collisionPairSaturation (collisionPairStatistic w x) *
        (2 * ∑ j : {j // j ≠ i}, dw (x i) (x j)) := by
  rw [particleGradient_eq_sector_deriv]
  simp only [configurationCollisionPairCutoff,
    configurationCollisionPairStatistic_add_ofTuple_of_outside hs hw η hη]
  have hSat := contDiff_collisionPairSaturation.differentiable (by simp)
  have hInner := hasDerivAt_collisionPairStatistic_update hwSymm x i hD
  have h := (hSat (collisionPairStatistic w (Function.update x i (x i)))).hasDerivAt.comp (x i) hInner
  simpa only [Function.update_eq_self, Function.comp_def] using h.deriv

end SineBetaTailTriviality

end
