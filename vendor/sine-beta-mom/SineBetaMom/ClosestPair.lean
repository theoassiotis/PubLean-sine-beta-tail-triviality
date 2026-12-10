module

public import SineBetaMom.Szego
public import SineBetaMom.ChordGeometry
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SineBetaMom

private noncomputable def chord (x y : ℝ) : ℝ := ‖unitPoint x - unitPoint y‖

private theorem chord_nonneg (x y : ℝ) : 0 ≤ chord x y := norm_nonneg _

private theorem chord_symm (x y : ℝ) : chord x y = chord y x := norm_sub_rev _ _

private theorem chord_triangle (x y z : ℝ) : chord x z ≤ chord x y + chord y z :=
  by simpa only [chord, dist_eq_norm] using dist_triangle (unitPoint x) (unitPoint y) (unitPoint z)

private theorem chord_le_two (x y : ℝ) : chord x y ≤ 2 := by
  unfold chord
  simpa [one_add_one_eq_two] using norm_sub_le (unitPoint x) (unitPoint y)

private theorem chord_le_arc (x y : ℝ) : chord x y ≤ scaledArc 1 x y := by
  simpa [scaledChord, chord] using scaledChord_le_scaledArc (N := 1) (by decide) x y

private theorem cutoff_pos {N : ℕ} (hN : 0 < N) (d : ℝ) :
    0 < truncatedReciprocal N d :=
  div_pos (Nat.cast_pos.mpr hN) (zero_lt_one.trans_le (le_max_left _ _))

private theorem cutoff_eq_inv_max {N : ℕ} (hN : 0 < N) (d : ℝ) :
    truncatedReciprocal N d = (max (N : ℝ)⁻¹ d)⁻¹ := by
  have h : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [truncatedReciprocal, show max 1 ((N : ℝ) * d) = N * max (N : ℝ)⁻¹ d by
    rw [mul_max_of_nonneg _ _ h.le, mul_inv_cancel₀ h.ne']]
  rw [div_mul_eq_div_div, div_self h.ne', one_div]

/-- The reciprocal cutoff increases with the positive rank, even at coincidence. -/
theorem truncatedReciprocal_mono_rank {j N : ℕ} (hj : 0 < j) (hjN : j ≤ N) (d : ℝ) :
    truncatedReciprocal j d ≤ truncatedReciprocal N d := by
  have hN : 0 < N := hj.trans_le hjN
  rw [cutoff_eq_inv_max hj, cutoff_eq_inv_max hN]
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  exact inv_anti₀ ((inv_pos.mpr hN').trans_le (le_max_left _ _))
    (max_le_max_right d (inv_anti₀ hj' (Nat.cast_le.mpr hjN)))

private theorem cutoff_le_two_mul {N : ℕ} (hN : 0 < N) {d e : ℝ} (hde : e ≤ 2 * d) :
    truncatedReciprocal N d ≤ 2 * truncatedReciprocal N e := by
  rw [cutoff_eq_inv_max hN, cutoff_eq_inv_max hN,
    inv_eq_one_div (max (N : ℝ)⁻¹ d), inv_eq_one_div (max (N : ℝ)⁻¹ e), ← mul_div_assoc]
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpos (t : ℝ) : 0 < max (N : ℝ)⁻¹ t :=
    (inv_pos.mpr hN').trans_le (le_max_left _ _)
  rw [div_le_div_iff₀ (hpos d) (hpos e), one_mul, mul_one]
  exact max_le (by linarith [le_max_left (N : ℝ)⁻¹ d, (hpos d).le])
    (hde.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))

/-- The stopping rank in the closest-pair step of §3.5. At a collision the
cutoff is the full rank. -/
private noncomputable def closestRank (N : ℕ) (d : ℝ) : ℕ :=
  if d = 0 then N else min N ⌈d⁻¹⌉₊

private theorem closestRank_properties {N : ℕ} (hN : 0 < N) {d : ℝ} (hd : 0 ≤ d)
    (hd₂ : d ≤ 2) :
    0 < closestRank N d ∧ closestRank N d ≤ N ∧
      (closestRank N d < N → 1 ≤ (closestRank N d : ℝ) * d) ∧
      (closestRank N d : ℝ) ≤ 3 * truncatedReciprocal N d := by
  rcases hd.eq_or_lt with heq | hd
  · subst d
    simp [closestRank, hN, show (N : ℝ) ≤ 3 * N by linarith [Nat.cast_nonneg (α := ℝ) N]]
  have hceil : 0 < ⌈d⁻¹⌉₊ := Nat.ceil_pos.mpr (inv_pos.mpr hd)
  have hcut : (⌈d⁻¹⌉₊ : ℝ) ≤ 3 * d⁻¹ := by
    have h₁ : (1 : ℝ) ≤ 2 * d⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hd]
      simpa using hd₂
    linarith [(Nat.ceil_lt_add_one (inv_nonneg.mpr hd.le)).le]
  rw [closestRank, ite_eq_right hd.ne', truncatedReciprocal_eq_min hN hd]
  refine ⟨lt_min hN hceil, min_le_left _ _, ?_, ?_⟩
  · intro h
    have hc : ⌈d⁻¹⌉₊ ≤ N := by omega
    rw [min_eq_right hc]
    exact (inv_le_iff_one_le_mul₀ hd).mp (Nat.le_ceil _)
  · push_cast
    rcases le_total (N : ℝ) d⁻¹ with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by linarith [Nat.cast_nonneg (α := ℝ) N])
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans hcut

private noncomputable def orderedPairProduct {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (f : ι → ι → ℝ) : ℝ :=
  ∏ i ∈ s, ∏ j ∈ s, if i < j then f i j else 1

private theorem orderedPairProduct_nonneg {ι : Type*} [LinearOrder ι]
    (s : Finset ι) {f : ι → ι → ℝ} (h : ∀ i j, 0 ≤ f i j) : 0 ≤ orderedPairProduct s f := by
  apply Finset.prod_nonneg
  intro i _
  exact Finset.prod_nonneg fun j _ => by split <;> first | exact h i j | exact zero_le_one

private theorem orderedPairProduct_le {ι : Type*} [LinearOrder ι]
    (s : Finset ι) {f g : ι → ι → ℝ} (h : ∀ i j, 0 ≤ f i j)
    (hle : ∀ i ∈ s, ∀ j ∈ s, f i j ≤ g i j) :
    orderedPairProduct s f ≤ orderedPairProduct s g := by
  apply Finset.prod_le_prod₀
  · intro i _
    exact Finset.prod_nonneg fun j _ => by split <;> first | exact h i j | exact zero_le_one
  · intro i hi
    apply Finset.prod_le_prod₀
    · intro j _
      split <;> first | exact h i j | exact zero_le_one
    · intro j hj
      split <;> first | exact hle i hi j hj | exact le_rfl

private theorem orderedPairProduct_insert {ι : Type*} [LinearOrder ι]
    {s : Finset ι} {a : ι} (ha : a ∉ s) {f : ι → ι → ℝ}
    (hsymm : ∀ i j, f i j = f j i) :
    orderedPairProduct (insert a s) f =
      (∏ i ∈ s, f a i) * orderedPairProduct s f := by
  unfold orderedPairProduct
  simp only [Finset.prod_insert ha, lt_irrefl, ite_false, one_mul, Finset.prod_mul_distrib]
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hne : a ≠ i := fun h => ha (h ▸ hi)
  rcases hne.lt_or_gt with h | h
  · simp [h, h.asymm]
  · simp [h, h.asymm, hsymm i a]

private theorem exists_closest_pair {ι : Type*} [LinearOrder ι] (s : Finset ι)
    (hs : 2 ≤ s.card) (x : ι → ℝ) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → chord (x a) (x b) ≤ chord (x i) (x j) := by
  have hs' : s.offDiag.Nonempty := by
    obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp hs
    exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hne⟩⟩
  obtain ⟨⟨a, b⟩, hab, hmin⟩ :=
    s.offDiag.exists_min_image (fun p => chord (x p.1) (x p.2)) hs'
  obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
  exact ⟨a, ha, b, hb, hne, fun i hi j hj hij => hmin (i, j) (Finset.mem_offDiag.mpr ⟨hi, hj, hij⟩)⟩

/-- On the unit circle, the deterministic Szegő recurrence gives a rankwise bound. -/
theorem norm_szegoRev_le_pow {α : ℕ → ℂ} (hα : ∀ n, ‖α n‖ ≤ 1)
    (θ : ℝ) (n : ℕ) : ‖szegoRev α n (unitPoint θ)‖ ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [szegoRev_succ, pow_succ']
    calc
      _ ≤ ‖szegoRev α n (unitPoint θ)‖ +
          ‖unitPoint θ * α n * szegoPhi α n (unitPoint θ)‖ := norm_sub_le _ _
      _ = (1 + ‖α n‖) * ‖szegoRev α n (unitPoint θ)‖ := by
        rw [norm_mul, norm_mul, norm_unitPoint, one_mul,
          norm_szegoPhi_eq_rev_on_circle α (norm_unitPoint θ) n]
        ring
      _ ≤ 2 * (2 : ℝ) ^ n := mul_le_mul (by linarith [hα n]) ih (norm_nonneg _) (by norm_num)

private theorem continuous_szegoPair_coeff (n : ℕ) (z : ℂ) :
    Continuous (fun α : ℕ → ℂ => szegoPair α z n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact ((continuous_const.mul ih.fst).sub ((continuous_apply n).star.mul ih.snd)).prodMk
      (ih.snd.sub ((continuous_const.mul (continuous_apply n)).mul ih.fst))

private noncomputable def szegoProductOn {Ω ι : Type*} (α : Ω → ℕ → ℂ) (n : ℕ)
    (s : Finset ι) (r x : ι → ℝ) (ω : Ω) : ℝ :=
  ∏ i ∈ s, ‖szegoRev (α ω) n (unitPoint (x i))‖ ^ (r i)

private noncomputable def szegoMomentOn {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α : Ω → ℕ → ℂ) (n : ℕ) (s : Finset ι) (r x : ι → ℝ) : ℝ :=
  ∫ ω, szegoProductOn α n s r x ω ∂P

private theorem szegoProductOn_nonneg {Ω ι : Type*} (α : Ω → ℕ → ℂ) (n : ℕ)
    (s : Finset ι) (r x : ι → ℝ) (ω : Ω) : 0 ≤ szegoProductOn α n s r x ω :=
  Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _

private theorem szegoProductOn_integrable {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {α : Ω → ℕ → ℂ} (hα : Measurable α)
    (hαbound : ∀ᵐ ω ∂P, ∀ n, ‖α ω n‖ ≤ 1) (n : ℕ) (s : Finset ι) {r : ι → ℝ}
    (hr : ∀ i ∈ s, 0 ≤ r i) (x : ι → ℝ) :
    Integrable (szegoProductOn α n s r x) P := by
  have hm : Measurable (szegoProductOn α n s r x) := by
    apply Finset.measurable_prod
    intro i _
    exact (((continuous_szegoPair_coeff n (unitPoint (x i))).snd.measurable.comp hα).norm).pow
      measurable_const
  refine Integrable.of_bound hm.aestronglyMeasurable (∏ i ∈ s, ((2 : ℝ) ^ n) ^ r i) ?_
  filter_upwards [hαbound] with ω hω
  rw [Real.norm_of_nonneg (szegoProductOn_nonneg α n s r x ω)]
  apply Finset.prod_le_prod₀
  · exact fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  · intro i hi
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_szegoRev_le_pow hω _ _) (hr i hi)

private theorem prod_le_add_of_merge {a b r q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hq : 0 ≤ q) :
    a ^ r * b ^ q ≤ a ^ (r + q) + b ^ (r + q) := by
  calc
    _ ≤ (max a b) ^ r * (max a b) ^ q :=
      mul_le_mul (Real.rpow_le_rpow ha (le_max_left _ _) hr)
        (Real.rpow_le_rpow hb (le_max_right _ _) hq) (Real.rpow_nonneg hb _)
        (Real.rpow_nonneg (ha.trans (le_max_left _ _)) _)
    _ = (max a b) ^ (r + q) := (Real.rpow_add_of_nonneg (ha.trans (le_max_left _ _)) hr hq).symm
    _ ≤ _ := by
      rcases le_total a b with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (Real.rpow_nonneg ha _)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)

private def mergedExponents {ι : Type*} [DecidableEq ι] (r : ι → ℝ) (a b : ι) : ι → ℝ :=
  Function.update r a (r a + r b)

private theorem mergedExponents_nonneg {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {a b : ι} (ha : a ∈ s) (hb : b ∈ s) {r : ι → ℝ} (hr : ∀ i ∈ s, 0 ≤ r i) :
    ∀ i ∈ s.erase b, 0 ≤ mergedExponents r a b i := by
  intro i hi
  by_cases h : i = a
  · subst i
    simpa [mergedExponents] using add_nonneg (hr a ha) (hr b hb)
  · simpa [mergedExponents, h] using hr i (Finset.mem_of_mem_erase hi)

private theorem szegoMomentOn_le_merged {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P] {α : Ω → ℕ → ℂ} (hα : Measurable α)
    (hαbound : ∀ᵐ ω ∂P, ∀ n, ‖α ω n‖ ≤ 1) (n : ℕ) {s : Finset ι} {a b : ι}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) {r : ι → ℝ} (hr : ∀ i ∈ s, 0 ≤ r i)
    (x : ι → ℝ) :
    szegoMomentOn P α n s r x ≤
      szegoMomentOn P α n (s.erase b) (mergedExponents r a b) x +
      szegoMomentOn P α n (s.erase a) (mergedExponents r b a) x := by
  let t := (s.erase b).erase a
  have ha' : a ∈ s.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
  have hErase : (s.erase a).erase b = t := by
    ext i
    simp only [t, Finset.mem_erase, and_left_comm]
  have hi₁ := szegoProductOn_integrable hα hαbound n (s.erase b)
    (mergedExponents_nonneg ha hb hr) x
  have hi₂ := szegoProductOn_integrable hα hαbound n (s.erase a)
    (mergedExponents_nonneg hb ha hr) x
  unfold szegoMomentOn
  rw [← integral_add hi₁ hi₂]
  apply integral_mono_ae (szegoProductOn_integrable hα hαbound n s hr x) (hi₁.add hi₂)
  filter_upwards with ω
  let v (i : ι) := ‖szegoRev (α ω) n (unitPoint (x i))‖
  have hv (i : ι) : 0 ≤ v i := norm_nonneg _
  have hvprod : 0 ≤ ∏ i ∈ t, v i ^ (r i) :=
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hv i) _
  have hmerge (p q : ι) (hpq : p ≠ q) (hp : p ∈ s)
      (he : (s.erase q).erase p = t) :
      (∏ i ∈ s.erase q, v i ^ mergedExponents r p q i) =
        v p ^ (r p + r q) * ∏ i ∈ t, v i ^ r i := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hpq, hp⟩), he]
    simp only [mergedExponents, Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have hp' : i ≠ p := Finset.ne_of_mem_erase (he ▸ hi)
    rw [Function.update_of_ne hp']
  change (∏ i ∈ s, v i ^ r i) ≤
    (∏ i ∈ s.erase b, v i ^ mergedExponents r a b i) +
      (∏ i ∈ s.erase a, v i ^ mergedExponents r b a i)
  rw [← Finset.mul_prod_erase _ _ hb, ← Finset.mul_prod_erase _ _ ha',
    hmerge a b hab ha rfl, hmerge b a hab.symm hb hErase, ← add_mul]
  rw [mul_left_comm, ← mul_assoc, add_comm (r b)]
  exact mul_le_mul_of_nonneg_right (prod_le_add_of_merge (hv a) (hv b) (hr a ha) (hr b hb)) hvprod

private noncomputable def szegoGrowthPower {ι : Type*} (β : ℝ) (s : Finset ι)
    (r : ι → ℝ) : ℝ :=
  (∑ i ∈ s, (r i) ^ (2 : ℕ)) / (2 * β)

private noncomputable def pairPower {ι : Type*} (β : ℝ) (r : ι → ℝ) (i j : ι) : ℝ :=
  r i * r j / β

private noncomputable def cutoffPair {ι : Type*} (β : ℝ) (N : ℕ) (r x : ι → ℝ)
    (i j : ι) : ℝ :=
  truncatedReciprocal N (chord (x i) (x j)) ^ pairPower β r i j

private theorem cutoffPair_symm {ι : Type*} (β : ℝ) (N : ℕ) (r x : ι → ℝ) (i j : ι) :
    cutoffPair β N r x i j = cutoffPair β N r x j i := by
  rw [cutoffPair, cutoffPair, chord_symm (x i) (x j), pairPower, pairPower, mul_comm (r i)]

private theorem cutoffPair_nonneg {ι : Type*} {N : ℕ} (hN : 0 < N) (β : ℝ)
    (r x : ι → ℝ) (i j : ι) : 0 ≤ cutoffPair β N r x i j :=
  Real.rpow_nonneg (cutoff_pos hN _).le _

private noncomputable def szegoEnvelope {ι : Type*} [LinearOrder ι]
    (β : ℝ) (N : ℕ) (s : Finset ι) (r x : ι → ℝ) : ℝ :=
  orderedPairProduct s (cutoffPair β N r x)

private theorem szegoEnvelope_nonneg {ι : Type*} [LinearOrder ι] {N : ℕ} (hN : 0 < N)
    (β : ℝ) (s : Finset ι) (r x : ι → ℝ) : 0 ≤ szegoEnvelope β N s r x :=
  orderedPairProduct_nonneg s (cutoffPair_nonneg hN β r x)

private theorem szegoGrowthPower_merged {ι : Type*} [DecidableEq ι] {β : ℝ}
    (hβ : 0 < β) {s : Finset ι} {r : ι → ℝ} {a b : ι}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    szegoGrowthPower β (s.erase b) (mergedExponents r a b) =
      szegoGrowthPower β s r + pairPower β r a b := by
  have ha' : a ∈ s.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
  have hRest :
      (∑ i ∈ (s.erase b).erase a, (mergedExponents r a b i) ^ (2 : ℕ)) =
        ∑ i ∈ (s.erase b).erase a, (r i) ^ (2 : ℕ) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mergedExponents, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  unfold szegoGrowthPower pairPower
  rw [← Finset.add_sum_erase _ _ hb, ← Finset.add_sum_erase _ (fun i => (r i) ^ (2 : ℕ)) ha',
    ← Finset.add_sum_erase _ (fun i => (mergedExponents r a b i) ^ (2 : ℕ)) ha',
    hRest, mergedExponents, Function.update_self]
  field_simp [hβ.ne']
  ring

private theorem szegoEnvelope_merged_le {ι : Type*} [LinearOrder ι] {β : ℝ}
    (hβ : 0 < β) {j N : ℕ} (hj : 0 < j) (hjN : j ≤ N) {s : Finset ι}
    {a b : ι} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) {r : ι → ℝ}
    (hr : ∀ i ∈ s, 0 ≤ r i) (x : ι → ℝ)
    (hnear : ∀ i ∈ (s.erase b).erase a, chord (x a) (x b) ≤ chord (x a) (x i)) :
    szegoEnvelope β j (s.erase b) (mergedExponents r a b) x * cutoffPair β N r x a b ≤
      (2 : ℝ) ^ (∑ i ∈ (s.erase b).erase a, pairPower β r b i) *
        szegoEnvelope β N s r x := by
  let t := (s.erase b).erase a
  let r' := mergedExponents r a b
  let E j s r := szegoEnvelope β j s r x
  let Q j r := cutoffPair β j r x
  have hN := hj.trans_le hjN
  have ha' : a ∈ s.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
  have haT : a ∉ t := Finset.notMem_erase a _
  have hsub : t ⊆ s := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hT (i : ι) (hi : i ∈ t) : r' i = r i :=
    Function.update_of_ne (Finset.ne_of_mem_erase hi) ..
  have hexp (i : ι) (hi : i ∈ t) :
      pairPower β r' a i = pairPower β r a i + pairPower β r b i := by
    rw [pairPower, hT i hi]
    simp only [pairPower, r', mergedExponents, Function.update_self]
    ring
  have hnonneg (k : ℕ) (hk : 0 < k) (f : ι → ℝ) (i l : ι) : 0 ≤ Q k f i l :=
    cutoffPair_nonneg hk β f x i l
  have hinsert (k : ℕ) (f : ι → ℝ) :
      E k (s.erase b) f = (∏ i ∈ t, Q k f a i) * E k t f := by
    have hIns : insert a t = s.erase b := Finset.insert_erase ha'
    change orderedPairProduct (s.erase b) (Q k f) = _
    rw [← hIns, orderedPairProduct_insert haT (cutoffPair_symm β k f x)]
    rfl
  have hAll :
      E N s r = (Q N r a b * (∏ i ∈ t, Q N r b i)) *
        ((∏ i ∈ t, Q N r a i) * E N t r) := by
    have hIns : insert b (s.erase b) = s := Finset.insert_erase hb
    change orderedPairProduct s (Q N r) = _
    rw [← hIns, orderedPairProduct_insert (Finset.notMem_erase b _) (cutoffPair_symm β N r x)]
    have hPr : (∏ i ∈ s.erase b, Q N r b i) =
        Q N r a b * ∏ i ∈ t, Q N r b i := by
      rw [← Finset.mul_prod_erase _ _ ha']
      change cutoffPair β N r x b a * _ = cutoffPair β N r x a b * _
      rw [cutoffPair_symm β N r x b a]
    rw [hPr]
    exact congrArg (fun v => (Q N r a b * (∏ i ∈ t, Q N r b i)) * v) (hinsert N r)
  have hRest : E j t r' ≤ E N t r := by
    change orderedPairProduct t (Q j r') ≤ orderedPairProduct t (Q N r)
    apply orderedPairProduct_le t (hnonneg j hj r')
    intro i hi l hl
    change truncatedReciprocal j (chord (x i) (x l)) ^ pairPower β r' i l ≤ _
    have heq : pairPower β r' i l = pairPower β r i l := by
      simp [pairPower, hT i hi, hT l hl]
    rw [heq]
    exact Real.rpow_le_rpow (cutoff_pos hj _).le (truncatedReciprocal_mono_rank hj hjN _)
      (div_nonneg (mul_nonneg (hr i (hsub hi)) (hr l (hsub hl))) hβ.le)
  have hCross :
      (∏ i ∈ t, Q j r' a i) ≤
        (2 : ℝ) ^ (∑ i ∈ t, pairPower β r b i) *
          ((∏ i ∈ t, Q N r a i) * ∏ i ∈ t, Q N r b i) := by
    rw [Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀ (fun i _ => hnonneg j hj r' a i)
    intro i hi
    have hda : chord (x b) (x i) ≤ 2 * chord (x a) (x i) := by
      have htri := chord_triangle (x b) (x a) (x i)
      rw [chord_symm (x b) (x a)] at htri
      linarith [hnear i hi]
    let d := chord (x a) (x i)
    let d' := chord (x b) (x i)
    let u := pairPower β r a i
    let v := pairPower β r b i
    have hu : 0 ≤ u := div_nonneg (mul_nonneg (hr a ha) (hr i (hsub hi))) hβ.le
    have hv : 0 ≤ v := div_nonneg (mul_nonneg (hr b hb) (hr i (hsub hi))) hβ.le
    change truncatedReciprocal j d ^ pairPower β r' a i ≤
      (2 : ℝ) ^ v * (truncatedReciprocal N d ^ u * truncatedReciprocal N d' ^ v)
    rw [hexp i hi, Real.rpow_add (cutoff_pos hj d)]
    calc
      _ ≤ truncatedReciprocal N d ^ u * (2 * truncatedReciprocal N d') ^ v :=
        mul_le_mul
          (Real.rpow_le_rpow (cutoff_pos hj d).le (truncatedReciprocal_mono_rank hj hjN d) hu)
          (Real.rpow_le_rpow (cutoff_pos hj d).le
            ((truncatedReciprocal_mono_rank hj hjN d).trans (cutoff_le_two_mul hN hda)) hv)
          (Real.rpow_nonneg (cutoff_pos hj d).le _) (Real.rpow_nonneg (cutoff_pos hN d).le _)
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (cutoff_pos hN d').le]
        ac_rfl
  change E j (s.erase b) r' * Q N r a b ≤ (2 : ℝ) ^ (∑ i ∈ t, pairPower β r b i) * E N s r
  rw [hinsert j r', hAll]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul hCross hRest (szegoEnvelope_nonneg hj β t r' x) ?_)
    (hnonneg N hN r a b)).trans_eq ?_
  · exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (mul_nonneg (Finset.prod_nonneg fun i _ => hnonneg N hN r a i)
        (Finset.prod_nonneg fun i _ => hnonneg N hN r b i))
  · ac_rfl

private noncomputable def mergeLoss {ι : Type*} [DecidableEq ι] (β : ℝ)
    (s : Finset ι) (r : ι → ℝ) (a b : ι) : ℝ :=
  (3 : ℝ) ^ pairPower β r a b *
    (2 : ℝ) ^ (∑ i ∈ (s.erase b).erase a, pairPower β r b i)

private theorem mergeLoss_pos {ι : Type*} [DecidableEq ι] (β : ℝ)
    (s : Finset ι) (r : ι → ℝ) (a b : ι) : 0 < mergeLoss β s r a b :=
  mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)

private theorem scaled_merged_envelope_le {ι : Type*} [LinearOrder ι] {β : ℝ}
    (hβ : 0 < β) {j N : ℕ} (hj : 0 < j) (hjN : j ≤ N) {s : Finset ι}
    {a b : ι} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) {r : ι → ℝ}
    (hr : ∀ i ∈ s, 0 ≤ r i) (x : ι → ℝ)
    (hnear : ∀ i ∈ (s.erase b).erase a, chord (x a) (x b) ≤ chord (x a) (x i))
    (hjCut : (j : ℝ) ≤ 3 * truncatedReciprocal N (chord (x a) (x b))) :
    ((N : ℝ) / j) ^ szegoGrowthPower β s r *
      (j : ℝ) ^ szegoGrowthPower β (s.erase b) (mergedExponents r a b) *
      szegoEnvelope β j (s.erase b) (mergedExponents r a b) x ≤
    mergeLoss β s r a b * (N : ℝ) ^ szegoGrowthPower β s r * szegoEnvelope β N s r x := by
  let q := pairPower β r a b
  let u := szegoGrowthPower β s r
  let d := chord (x a) (x b)
  let E := szegoEnvelope β j (s.erase b) (mergedExponents r a b) x
  let D := szegoEnvelope β N s r x
  have hN : 0 < N := hj.trans_le hjN
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpow : ((N : ℝ) / j) ^ u * (j : ℝ) ^ (u + q) =
      (N : ℝ) ^ u * (j : ℝ) ^ q := by
    rw [Real.div_rpow hN'.le hj'.le, Real.rpow_add hj']
    field_simp [(Real.rpow_pos_of_pos hj' u).ne']
  have hE : 0 ≤ E := szegoEnvelope_nonneg hj _ _ _ _
  have hq : 0 ≤ q := div_nonneg (mul_nonneg (hr a ha) (hr b hb)) hβ.le
  rw [szegoGrowthPower_merged hβ ha hb hab]
  change ((N : ℝ) / j) ^ u * (j : ℝ) ^ (u + q) * E ≤
    mergeLoss β s r a b * (N : ℝ) ^ u * D
  rw [hpow, mul_assoc]
  have hscale : (j : ℝ) ^ q ≤ (3 * truncatedReciprocal N d) ^ q :=
    Real.rpow_le_rpow hj'.le hjCut hq
  calc
    _ ≤ (N : ℝ) ^ u * ((3 * truncatedReciprocal N d) ^ q * E) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hscale hE) (Real.rpow_nonneg hN'.le _)
    _ = (N : ℝ) ^ u * ((3 : ℝ) ^ q * (E * cutoffPair β N r x a b)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (cutoff_pos hN d).le]
      change _ * (_ * truncatedReciprocal N d ^ q * E) =
        _ * (_ * (E * truncatedReciprocal N d ^ q))
      ac_rfl
    _ ≤ (N : ℝ) ^ u * ((3 : ℝ) ^ q *
        ((2 : ℝ) ^ (∑ i ∈ (s.erase b).erase a, pairPower β r b i) * D)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (szegoEnvelope_merged_le hβ hj hjN ha hb hab hr x hnear)
        (Real.rpow_nonneg (by norm_num) _)) (Real.rpow_nonneg hN'.le _)
    _ = _ := by unfold mergeLoss; change _ = (3 : ℝ) ^ q * _ * _ * _; ac_rfl

/-- The unconditioned moment growth consequence of Proposition 3.4. The
pairwise condition is the source's arc separation threshold, written without
taking the reciprocal of a possibly zero minimum. -/
def SzegoMomentGrowth {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α : Ω → ℕ → ℂ) (β : ℝ) : Prop :=
  ∀ (p : ℕ) (r : Fin p → ℝ), 2 ≤ p → (∀ i, 0 ≤ r i) →
    ∃ K : ℝ, 0 < K ∧ ∀ j N : ℕ, 0 < j → j ≤ N → ∀ x : Fin p → ℝ,
      (∀ i l, i ≠ l → 1 ≤ (j : ℝ) * scaledArc 1 (x i) (x l)) →
      (∫ ω, (∏ i, ‖szegoRev (α ω) N (unitPoint (x i))‖ ^ r i) ∂P) ≤
        K * ((N : ℝ) / j) ^ ((∑ i, (r i) ^ (2 : ℕ)) / (2 * β)) *
          (∫ ω, (∏ i, ‖szegoRev (α ω) j (unitPoint (x i))‖ ^ r i) ∂P)

/-- The single-point seed in the proof of Proposition 3.5. -/
def SzegoMomentSeed {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α : Ω → ℕ → ℂ) (β : ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 0 < N → ∀ x : ℝ,
    (∫ ω, ‖szegoRev (α ω) N (unitPoint x)‖ ^ r ∂P) ≤
      K * (N : ℝ) ^ (r ^ (2 : ℕ) / (2 * β))

/-- Proposition 3.5 in the nonnegative moment exponents r = 2s. -/
def SzegoSharpMomentEstimate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α : Ω → ℕ → ℂ) (β : ℝ) : Prop :=
  ∀ (p : ℕ) (r : Fin p → ℝ), (∀ i, 0 ≤ r i) →
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 0 < N → ∀ x : Fin p → ℝ,
      (∫ ω, (∏ i, ‖szegoRev (α ω) N (unitPoint (x i))‖ ^ r i) ∂P) ≤
        K * (N : ℝ) ^ ((∑ i, (r i) ^ (2 : ℕ)) / (2 * β)) *
          pairProduct (fun i l =>
            truncatedReciprocal N ‖unitPoint (x i) - unitPoint (x l)‖ ^ (r i * r l / β))

private theorem prod_equiv_finset {ι M : Type*} [CommMonoid M] (s : Finset ι) (f : ι → M) :
    (∏ i : Fin s.card, f (s.equivFin.symm i)) = ∏ i ∈ s, f i := by
  rw [← Finset.prod_attach s f]
  exact Fintype.prod_equiv s.equivFin.symm (fun i => f (s.equivFin.symm i))
    (fun i : s => f i) (fun _ => rfl)

private theorem sum_equiv_finset {ι M : Type*} [AddCommMonoid M] (s : Finset ι) (f : ι → M) :
    (∑ i : Fin s.card, f (s.equivFin.symm i)) = ∑ i ∈ s, f i := by
  rw [← Finset.sum_attach s f]
  exact Fintype.sum_equiv s.equivFin.symm (fun i => f (s.equivFin.symm i))
    (fun i : s => f i) (fun _ => rfl)

private theorem szegoMomentGrowth_on {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : Ω → ℕ → ℂ} {β : ℝ} (hGrowth : SzegoMomentGrowth P α β)
    (s : Finset ι) (hs : 2 ≤ s.card) {r : ι → ℝ} (hr : ∀ i ∈ s, 0 ≤ r i) :
    ∃ K : ℝ, 0 < K ∧ ∀ j N : ℕ, 0 < j → j ≤ N → ∀ x : ι → ℝ,
      (∀ i ∈ s, ∀ l ∈ s, i ≠ l → 1 ≤ (j : ℝ) * scaledArc 1 (x i) (x l)) →
      szegoMomentOn P α N s r x ≤
        K * ((N : ℝ) / j) ^ szegoGrowthPower β s r * szegoMomentOn P α j s r x := by
  let e := s.equivFin.symm
  obtain ⟨K, hK, hG⟩ := hGrowth s.card (fun i => r (e i)) hs (fun i => hr _ (e i).property)
  refine ⟨K, hK, ?_⟩
  intro j N hj hjN x hx
  have h := hG j N hj hjN (fun i => x (e i)) (fun i l hil =>
    hx _ (e i).property _ (e l).property (fun h => hil (e.injective (Subtype.ext h))))
  have hProd (n : ℕ) :
      (∫ ω, (∏ i : Fin s.card, ‖szegoRev (α ω) n (unitPoint (x (e i)))‖ ^ r (e i)) ∂P) =
        szegoMomentOn P α n s r x := by
    apply integral_congr_ae
    filter_upwards with ω
    exact prod_equiv_finset s (fun i => ‖szegoRev (α ω) n (unitPoint (x i))‖ ^ r i)
  have hSum : (∑ i : Fin s.card, (r (e i)) ^ (2 : ℕ)) = ∑ i ∈ s, (r i) ^ (2 : ℕ) :=
    sum_equiv_finset s (fun i => (r i) ^ (2 : ℕ))
  rw [hProd N, hProd j, hSum] at h
  exact h

private theorem szegoEstimateOn {Ω ι : Type*} [MeasurableSpace Ω] [LinearOrder ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : Ω → ℕ → ℂ} (hα : Measurable α)
    (hαbound : ∀ᵐ ω ∂P, ∀ n, ‖α ω n‖ ≤ 1) {β : ℝ} (hβ : 0 < β)
    (hSeed : SzegoMomentSeed P α β) (hGrowth : SzegoMomentGrowth P α β)
    (s : Finset ι) (r : ι → ℝ) (hr : ∀ i ∈ s, 0 ≤ r i) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 0 < N → ∀ x : ι → ℝ,
      szegoMomentOn P α N s r x ≤
        K * (N : ℝ) ^ szegoGrowthPower β s r * szegoEnvelope β N s r x := by
  classical
  induction s using Finset.strongInductionOn generalizing r with
  | _ s ih =>
    by_cases hLarge : 2 ≤ s.card
    · obtain ⟨K, _, hGrowthOn⟩ := szegoMomentGrowth_on hGrowth s hLarge hr
      let Pairs := ↥s.offDiag
      have hPair (p : Pairs) := Finset.mem_offDiag.mp p.property
      have hConstants (p : Pairs) :
          ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 0 < N → ∀ x : ι → ℝ,
            szegoMomentOn P α N (s.erase p.val.2) (mergedExponents r p.val.1 p.val.2) x ≤
              D * (N : ℝ) ^ szegoGrowthPower β (s.erase p.val.2) (mergedExponents r p.val.1 p.val.2) *
                szegoEnvelope β N (s.erase p.val.2) (mergedExponents r p.val.1 p.val.2) x :=
        ih _ (Finset.erase_ssubset (hPair p).2.1) _
          (mergedExponents_nonneg (hPair p).1 (hPair p).2.1 hr)
      choose D hD hBound using hConstants
      let L (p : Pairs) := D p * mergeLoss β s r p.val.1 p.val.2
      have hL (p : Pairs) : 0 < L p := mul_pos (hD p) (mergeLoss_pos _ _ _ _ _)
      -- Choose one constant before the angles determine the closest pair.
      let W := ∑ p : Pairs, L p
      have hW : 0 < W := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hLarge
        let p : Pairs := ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩
        exact Finset.sum_pos' (fun i _ => (hL i).le) ⟨p, Finset.mem_univ p, hL p⟩
      have hK' : 0 < max 1 K := zero_lt_one.trans_le (le_max_left _ _)
      refine ⟨max 1 K * (2 * W), mul_pos hK' (mul_pos (by norm_num) hW), ?_⟩
      intro N hN x
      obtain ⟨a, ha, b, hb, hab, hclosest⟩ := exists_closest_pair s hLarge x
      let d := chord (x a) (x b)
      let j := closestRank N d
      obtain ⟨hj, hjN, hjSep, hjCut⟩ :=
        closestRank_properties hN (chord_nonneg (x a) (x b)) (chord_le_two (x a) (x b))
      let u := szegoGrowthPower β s r
      let G := ((N : ℝ) / j) ^ u
      let A := (N : ℝ) ^ u * szegoEnvelope β N s r x
      have hG : 0 ≤ G := Real.rpow_nonneg (by positivity) _
      have hA : 0 ≤ A := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)
        (szegoEnvelope_nonneg hN _ _ _ _)
      have hM : 0 ≤ szegoMomentOn P α j s r x :=
        integral_nonneg (szegoProductOn_nonneg α j s r x)
      have hStep : szegoMomentOn P α N s r x ≤ max 1 K * G * szegoMomentOn P α j s r x := by
        rcases hjN.eq_or_lt with h | h
        · have hNreal : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
          have h' : j = N := h
          have hG1 : G = 1 := by simp [G, h', hNreal]
          rw [hG1, mul_one, h']
          exact le_mul_of_one_le_left (integral_nonneg (szegoProductOn_nonneg α N s r x))
            (le_max_left _ _)
        · have hSep (i : ι) (hi : i ∈ s) (l : ι) (hl : l ∈ s) (hil : i ≠ l) :
              1 ≤ (j : ℝ) * scaledArc 1 (x i) (x l) :=
            (hjSep h).trans (mul_le_mul_of_nonneg_left
              ((hclosest i hi l hl hil).trans (chord_le_arc (x i) (x l))) (Nat.cast_nonneg j))
          exact (hGrowthOn j N hj hjN x hSep).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hG) hM)
      have hBranch (p : Pairs) (hp : chord (x p.val.1) (x p.val.2) = d) :
          G * szegoMomentOn P α j (s.erase p.val.2) (mergedExponents r p.val.1 p.val.2) x ≤
            L p * A := by
        let t := s.erase p.val.2
        let r' := mergedExponents r p.val.1 p.val.2
        have hsl : G * (j : ℝ) ^ szegoGrowthPower β t r' * szegoEnvelope β j t r' x ≤
            mergeLoss β s r p.val.1 p.val.2 * (N : ℝ) ^ u * szegoEnvelope β N s r x :=
          scaled_merged_envelope_le hβ hj hjN (hPair p).1 (hPair p).2.1 (hPair p).2.2 hr x
            (fun i hi => hp.symm ▸ hclosest _ (hPair p).1 _
              (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi).symm)
            (hp.symm ▸ hjCut)
        calc
          _ ≤ G * (D p * (j : ℝ) ^ szegoGrowthPower β t r' * szegoEnvelope β j t r' x) :=
            mul_le_mul_of_nonneg_left (hBound p j hj x) hG
          _ = D p * (G * (j : ℝ) ^ szegoGrowthPower β t r' * szegoEnvelope β j t r' x) := by ring
          _ ≤ D p * (mergeLoss β s r p.val.1 p.val.2 * (N : ℝ) ^ u * szegoEnvelope β N s r x) :=
            mul_le_mul_of_nonneg_left hsl (hD p).le
          _ = _ := by dsimp [L, A]; ring
      let p : Pairs := ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩
      let q : Pairs := ⟨(b, a), Finset.mem_offDiag.mpr ⟨hb, ha, hab.symm⟩⟩
      have hB₁ : G * szegoMomentOn P α j (s.erase b) (mergedExponents r a b) x ≤ W * A :=
        (hBranch p rfl).trans (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun i _ => (hL i).le) (Finset.mem_univ p)) hA)
      have hB₂ : G * szegoMomentOn P α j (s.erase a) (mergedExponents r b a) x ≤ W * A :=
        (hBranch q (chord_symm (x b) (x a))).trans (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun i _ => (hL i).le) (Finset.mem_univ q)) hA)
      have hMerge := szegoMomentOn_le_merged hα hαbound j ha hb hab hr x
      calc
        _ ≤ max 1 K * G * szegoMomentOn P α j s r x := hStep
        _ ≤ max 1 K * G * _ :=
          mul_le_mul_of_nonneg_left hMerge (mul_nonneg hK'.le hG)
        _ = max 1 K *
            (G * szegoMomentOn P α j (s.erase b) (mergedExponents r a b) x +
             G * szegoMomentOn P α j (s.erase a) (mergedExponents r b a) x) := by ring
        _ ≤ max 1 K * (W * A + W * A) := mul_le_mul_of_nonneg_left (add_le_add hB₁ hB₂) hK'.le
        _ = _ := by dsimp [A, u]; ring
    · by_cases hEmpty : s = ∅
      · subst s
        refine ⟨1, zero_lt_one, ?_⟩
        intro N hN x
        simp [szegoMomentOn, szegoProductOn, szegoGrowthPower, szegoEnvelope, orderedPairProduct]
      have hSingleton : s.card = 1 := by
        have hPos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)
        omega
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hSingleton
      obtain ⟨K, hK, hs⟩ := hSeed (r a) (hr a (Finset.mem_singleton_self a))
      refine ⟨K, hK, ?_⟩
      intro N hN x
      simpa [szegoMomentOn, szegoProductOn, szegoGrowthPower, szegoEnvelope, orderedPairProduct]
        using hs N hN (x a)

/-- The closest-pair induction in §3.5. The unconditioned growth from
Proposition 3.4 and the one-point seed are the only moment-estimate inputs. -/
theorem szegoSharpMomentEstimate_of_seed_growth {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α : Ω → ℕ → ℂ} (hα : Measurable α)
    (hαbound : ∀ᵐ ω ∂P, ∀ n, ‖α ω n‖ ≤ 1) {β : ℝ} (hβ : 0 < β)
    (hSeed : SzegoMomentSeed P α β) (hGrowth : SzegoMomentGrowth P α β) :
    SzegoSharpMomentEstimate P α β := by
  intro p r hr
  exact szegoEstimateOn hα hαbound hβ hSeed hGrowth (Finset.univ : Finset (Fin p)) r (fun i _ => hr i)

end SineBetaMom

end
