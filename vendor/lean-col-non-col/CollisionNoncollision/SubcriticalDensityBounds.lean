module

public import CollisionNoncollision.Statements
public import Mathlib.Topology.Bases
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Conditional density lower bounds in Assiotis–Suzuki,
arXiv:2607.22333v1, §4. External DLR, rigidity and sector-mass statements are
not asserted here. Compact positivity is converted into a measurable exterior
level set using countably many evaluations. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology BigOperators

noncomputable section

/-- Compact positivity yields a uniform positive lower bound on a measurable
positive-mass exterior subset. Only countably many fibre evaluations define
that subset, so no unproved measurability of an infimum is used. -/
theorem exists_uniform_positive_level
    {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [MeasurableSpace X]
    [CompactSpace X] [SecondCountableTopology X] [Nonempty X]
    {ν : Measure Ω} {G : Set Ω} (hG : MeasurableSet G) (hGpos : 0 < ν G)
    (H : Ω → X → ℝ) (hHm : Measurable (fun p : Ω × X => H p.1 p.2))
    (hH : ∀ᵐ η ∂ν.restrict G, Continuous (H η) ∧ ∀ x, 0 < H η x) :
    ∃ (E : Set Ω) (c : ℝ), MeasurableSet E ∧ E ⊆ G ∧ 0 < ν E ∧ 0 < c ∧
      ∀ᵐ η ∂ν.restrict E, ∀ x, c ≤ H η x := by
  let d := TopologicalSpace.denseSeq X
  let c := fun n : ℕ => 1 / ((n : ℝ) + 1)
  let E := fun n : ℕ => G ∩ {η | ∀ j : ℕ, c n ≤ H η (d j)}
  have hEval (x : X) : Measurable (fun η => H η x) :=
    hHm.comp (measurable_id.prodMk measurable_const)
  have hE (n : ℕ) : MeasurableSet (E n) := by
    apply hG.inter
    have he : {η | ∀ j : ℕ, c n ≤ H η (d j)} = ⋂ j : ℕ, {η | c n ≤ H η (d j)} := by
      ext η
      simp
    rw [he]
    exact MeasurableSet.iInter fun j => measurableSet_le measurable_const (hEval (d j))
  have hgood : ∀ᵐ η ∂ν, η ∈ G → Continuous (H η) ∧ ∀ x, 0 < H η x :=
    (ae_restrict_iff' hG).mp hH
  have hcover : G ≤ᵐ[ν] ⋃ n : ℕ, E n := by
    filter_upwards [hgood] with η hη hηG
    obtain ⟨hc, hp⟩ := hη hηG
    obtain ⟨x, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hp x)
    apply mem_iUnion.mpr
    refine ⟨n, hηG, fun j => ?_⟩
    exact hn.le.trans (hmin (mem_univ (d j)))
  have hU : 0 < ν (⋃ n : ℕ, E n) := hGpos.trans_le (measure_mono_ae hcover)
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null hU.ne'
  refine ⟨E n, c n, hE n, inter_subset_left, hn, by dsimp [c]; positivity, ?_⟩
  apply (ae_restrict_iff' (hE n)).mpr
  filter_upwards [hgood] with η hη hηE x
  have hc := (hη hηE.1).1
  exact (TopologicalSpace.denseRange_denseSeq X).induction_on x
    (isClosed_le continuous_const hc) (fun j => hηE.2 j)

/-- One factor per unordered pair of *labels*, recursively adding the first
coordinate. Equal positions are allowed and then give the expected zero factor. -/
def labelledVandermonde (β : ℝ) : {n : ℕ} → Tuple n → ℝ
  | 0, _ => 1
  | n + 1, x => (∏ j : Fin n, |x 0 - x j.succ| ^ β) *
      labelledVandermonde β (Fin.tail x)

/-- The recursive labelled product is exactly the usual Vandermonde product
over all pairs `i < j`, with each pair appearing once. -/
theorem labelledVandermonde_eq_prod (β : ℝ) {n : ℕ} (x : Tuple n) :
    labelledVandermonde β x =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), |x i - x j| ^ β := by
  induction n with
  | zero => simp [labelledVandermonde]
  | succ n ih =>
    rw [labelledVandermonde, ih (Fin.tail x)]
    simp only [Finset.prod_filter, Fin.prod_univ_succ, Fin.tail,
      Fin.succ_lt_succ_iff, Fin.succ_pos, not_lt_zero, ite_true, ite_false, one_mul]

theorem labelledVandermonde_nonneg (β : ℝ) {n : ℕ} (x : Tuple n) :
    0 ≤ labelledVandermonde β x := by
  induction n with
  | zero => simp [labelledVandermonde]
  | succ n ih =>
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
      (ih (Fin.tail x))

/-- Uniform separation bounds all remaining Vandermonde factors from below. -/
theorem labelledVandermonde_ge {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    {n : ℕ} (x : Tuple n) (hsep : ∀ i j : Fin n, i ≠ j → δ ≤ |x i - x j|) :
    (δ ^ β) ^ (n.choose 2) ≤ labelledVandermonde β x := by
  induction n with
  | zero => simp [labelledVandermonde]
  | succ n ih =>
    have htail : ∀ i j : Fin n, i ≠ j → δ ≤ |Fin.tail x i - Fin.tail x j| := by
      intro i j hij
      exact hsep i.succ j.succ (fun h => hij (Fin.succ_injective _ h))
    have hprod : (δ ^ β) ^ n ≤ ∏ j : Fin n, |x 0 - x j.succ| ^ β := by
      calc
        _ = ∏ _j : Fin n, δ ^ β := by simp
        _ ≤ _ := Finset.prod_le_prod₀
          (fun _ _ => Real.rpow_nonneg hδ _) (fun j _ =>
            Real.rpow_le_rpow hδ (hsep 0 j.succ (Fin.succ_ne_zero j).symm) hβ)
    have hp := mul_le_mul hprod (ih (Fin.tail x) htail)
      (pow_nonneg (Real.rpow_nonneg hδ _) _) (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    simpa only [labelledVandermonde, ← pow_add, Nat.choose_succ_succ,
      Nat.choose_one_right] using hp

/-- Expanding the first two labels isolates the possibly colliding pair. -/
theorem labelledVandermonde_pairWithRemainder {k : ℕ} (β x y : ℝ) (z : Tuple k) :
    labelledVandermonde β (pairWithRemainder x y z) =
      |x - y| ^ β *
        (∏ j : Fin k, |x - z j| ^ β * |y - z j| ^ β) * labelledVandermonde β z := by
  simp only [labelledVandermonde, pairWithRemainder, Fin.cons_zero, Fin.cons_succ,
    Fin.tail_cons, Fin.prod_univ_succ, Finset.prod_mul_distrib]
  ring

/-- All pair factors except the collision factor have a uniform positive lower
bound on a separated labelled box. -/
theorem pairVandermonde_lowerBound {k : ℕ} {β δ x y : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (z : Tuple k) (hx : ∀ j, δ ≤ |x - z j|) (hy : ∀ j, δ ≤ |y - z j|)
    (hz : ∀ i j : Fin k, i ≠ j → δ ≤ |z i - z j|) :
    |x - y| ^ β * (δ ^ β) ^ (2 * k + k.choose 2) ≤
      labelledVandermonde β (pairWithRemainder x y z) := by
  have hp : (δ ^ β) ^ (2 * k) ≤ ∏ j : Fin k, |x - z j| ^ β * |y - z j| ^ β := by
    calc
      _ = ∏ _j : Fin k, (δ ^ β) * (δ ^ β) := by simp [← pow_two, ← pow_mul, Nat.mul_comm]
      _ ≤ _ := Finset.prod_le_prod₀
        (fun _ _ => mul_nonneg (Real.rpow_nonneg hδ _) (Real.rpow_nonneg hδ _))
        (fun j _ => mul_le_mul (Real.rpow_le_rpow hδ (hx j) hβ)
          (Real.rpow_le_rpow hδ (hy j) hβ) (Real.rpow_nonneg hδ _)
          (Real.rpow_nonneg (abs_nonneg _) _))
  have hr := labelledVandermonde_ge hβ hδ z hz
  rw [labelledVandermonde_pairWithRemainder, pow_add]
  have hm := mul_le_mul hp hr (pow_nonneg (Real.rpow_nonneg hδ _) _)
    (Finset.prod_nonneg fun _ _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _))
  have hh := mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg (abs_nonneg (x-y)) β)
  simpa only [mul_assoc] using hh

/-- A compact product of labelled intervals, with the standard one-point
zero-dimensional convention when `k = 0`. -/
def labelledBox {k : ℕ} (l u : Fin k → ℝ) : Set (Tuple k) :=
  Set.pi univ (fun i => Icc (l i) (u i))

theorem isCompact_labelledBox {k : ℕ} (l u : Fin k → ℝ) : IsCompact (labelledBox l u) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem volume_labelledBox_pos {k : ℕ} {l u : Fin k → ℝ} (hlu : ∀ i, l i < u i) :
    0 < (volume : Measure (Tuple k)) (labelledBox l u) := by
  rw [labelledBox, volume_pi_pi]
  apply pos_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [Real.volume_Icc]
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hlu i))).ne'

@[simp] theorem labelledBox_zero (l u : Fin 0 → ℝ) : labelledBox l u = univ := by
  ext z
  simp [labelledBox]

/-- Equally spaced compact boxes to the right of the collision interval. -/
def separatedBoxRadius (b r : ℝ) (k : ℕ) : ℝ := (r - b) / (4 * ((k : ℝ) + 1))

def separatedBoxCenter (b r : ℝ) {k : ℕ} (i : Fin k) : ℝ :=
  b + 4 * separatedBoxRadius b r k * ((i.val : ℝ) + 1)

def separatedLabelledBox (b r : ℝ) (k : ℕ) : Set (Tuple k) :=
  labelledBox (fun i => separatedBoxCenter b r i - separatedBoxRadius b r k)
    (fun i => separatedBoxCenter b r i + separatedBoxRadius b r k)

theorem separatedBoxRadius_pos {b r : ℝ} (hbr : b < r) (k : ℕ) :
    0 < separatedBoxRadius b r k := by unfold separatedBoxRadius; positivity

private theorem radius_identity (b r : ℝ) (k : ℕ) :
    4 * separatedBoxRadius b r k * ((k : ℝ) + 1) = r - b := by
  unfold separatedBoxRadius
  field_simp

/-- The explicit boxes lie strictly inside the outer window. -/
theorem separatedLabelledBox_subset_window {b r : ℝ} (hleft : -r < b) (hbr : b < r)
    (k : ℕ) : separatedLabelledBox b r k ⊆ windowTuples r k := by
  intro z hz i _
  have hi := hz i (mem_univ i)
  have hδ := separatedBoxRadius_pos hbr k
  have hid : (i.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast i.isLt
  have hi0 : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_left hid (show 0 ≤ 4 * separatedBoxRadius b r k by positivity)
  have he := radius_identity b r k
  dsimp [separatedBoxCenter] at hi
  exact ⟨by linarith [hi.1, mul_nonneg hδ.le hi0], by nlinarith [hi.2]⟩

/-- The boxes remain uniformly separated from every point of the closed
collision interval ending at `b`. -/
theorem separatedLabelledBox_away_from_interval {b r x : ℝ} (hbr : b < r)
    (hx : x ≤ b) {k : ℕ} {z : Tuple k} (hz : z ∈ separatedLabelledBox b r k) (i : Fin k) :
    separatedBoxRadius b r k ≤ |x - z i| := by
  have hi := (hz i (mem_univ i)).1
  have hδ := separatedBoxRadius_pos hbr k
  have hi0 : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hm := mul_nonneg (show 0 ≤ 4 * separatedBoxRadius b r k by positivity) hi0
  dsimp [separatedBoxCenter] at hi
  have ha : separatedBoxRadius b r k ≤ z i - x := by nlinarith
  exact ha.trans (by simpa only [abs_sub_comm x (z i)] using le_abs_self (z i - x))

/-- Distinct labels in the explicit product box have uniformly separated positions. -/
theorem separatedLabelledBox_separated {b r : ℝ} (hbr : b < r)
    {k : ℕ} {z : Tuple k} (hz : z ∈ separatedLabelledBox b r k) :
    ∀ i j : Fin k, i ≠ j → separatedBoxRadius b r k ≤ |z i - z j| := by
  have hδ := separatedBoxRadius_pos hbr k
  have hordered : ∀ i j : Fin k, i.val < j.val →
      separatedBoxRadius b r k ≤ |z i - z j| := by
    intro i j hij
    have hi := (hz i (mem_univ i)).2
    have hj := (hz j (mem_univ j)).1
    have hij' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hij
    have hm := mul_le_mul_of_nonneg_left hij'
      (show 0 ≤ 4 * separatedBoxRadius b r k by positivity)
    dsimp [separatedBoxCenter] at hi hj
    have ha : separatedBoxRadius b r k ≤ z j - z i := by nlinarith
    exact ha.trans (by simpa only [abs_sub_comm (z i) (z j)] using le_abs_self (z j - z i))
  intro i j hij
  have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hval with h | h
  · exact hordered i j h
  · simpa only [abs_sub_comm] using hordered j i h

/-- Positive-volume compact boxes exist at every finite number of remaining
labels, including the unique empty tuple. -/
theorem separatedLabelledBox_properties {b r : ℝ} (hleft : -r < b) (hbr : b < r) (k : ℕ) :
    IsCompact (separatedLabelledBox b r k) ∧
      0 < (volume : Measure (Tuple k)) (separatedLabelledBox b r k) ∧
      separatedLabelledBox b r k ⊆ windowTuples r k ∧
      (k = 0 → separatedLabelledBox b r k = univ) := by
  refine ⟨isCompact_labelledBox _ _, volume_labelledBox_pos (fun _ => ?_),
    separatedLabelledBox_subset_window hleft hbr k, ?_⟩
  · linarith [separatedBoxRadius_pos hbr k]
  · intro hk
    subst k
    exact labelledBox_zero _ _

/-- Exact source exponent for all noncolliding pair factors. -/
theorem pairVandermonde_lowerBound_rpow {k : ℕ} {β δ x y : ℝ}
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (z : Tuple k)
    (hx : ∀ j, δ ≤ |x - z j|) (hy : ∀ j, δ ≤ |y - z j|)
    (hz : ∀ i j : Fin k, i ≠ j → δ ≤ |z i - z j|) :
    |x - y| ^ β * δ ^ (β * ((2 * k + k.choose 2 : ℕ) : ℝ)) ≤
      labelledVandermonde β (pairWithRemainder x y z) := by
  rw [Real.rpow_mul hδ, Real.rpow_natCast]
  exact pairVandermonde_lowerBound hβ hδ z hx hy hz

/-- The paper's sector density is `n!` times the labelled probability density;
the factorial is retained in the resulting uniform lower constant. -/
theorem normalizedDensity_lowerBound {k : ℕ} {β δ c x y p : ℝ}
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hc : 0 ≤ c) (z : Tuple k) (H : ℝ) (hH : c ≤ H)
    (hx : ∀ j, δ ≤ |x - z j|) (hy : ∀ j, δ ≤ |y - z j|)
    (hz : ∀ i j : Fin k, i ≠ j → δ ≤ |z i - z j|)
    (hp : p = ((k + 2).factorial : ℝ) * labelledVandermonde β (pairWithRemainder x y z) * H) :
    (((k + 2).factorial : ℝ) * c * δ ^ (β * ((2 * k + k.choose 2 : ℕ) : ℝ))) * |x - y| ^ β ≤ p := by
  have hv := pairVandermonde_lowerBound_rpow hβ hδ z hx hy hz
  have hbase : 0 ≤ |x - y| ^ β * δ ^ (β * ((2 * k + k.choose 2 : ℕ) : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hδ _)
  have hm := mul_le_mul hv hH hc (labelledVandermonde_nonneg β _)
  have hf : 0 ≤ ((k + 2).factorial : ℝ) := Nat.cast_nonneg _
  have hh := mul_le_mul_of_nonneg_left hm hf
  rw [hp]
  nlinarith only [hh]

/-- The compact two-particle collision box with the remaining labels frozen in `K`. -/
def collisionLabelledBox (a b : ℝ) {k : ℕ} (K : Set (Tuple k)) : Set (Tuple (k + 2)) :=
  (fun w : (ℝ × ℝ) × Tuple k => pairWithRemainder w.1.1 w.1.2 w.2) ''
    ((Icc a b ×ˢ Icc a b) ×ˢ K)

private theorem continuous_pairWithRemainder_map (k : ℕ) :
    Continuous (fun w : (ℝ × ℝ) × Tuple k => pairWithRemainder w.1.1 w.1.2 w.2) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_fst.comp continuous_fst
  · refine Fin.cases ?_ (fun j => ?_) j
    · exact continuous_snd.comp continuous_fst
    · exact (continuous_apply j).comp continuous_snd

theorem isCompact_collisionLabelledBox (a b : ℝ) {k : ℕ} {K : Set (Tuple k)}
    (hK : IsCompact K) : IsCompact (collisionLabelledBox a b K) :=
  ((isCompact_Icc.prod isCompact_Icc).prod hK).image (continuous_pairWithRemainder_map k)

/-- Assemble the conditional compact-factor and separated-box inputs into the
actual `LocalCollisionLowerBound` statement. External DLR/rigidity inputs stay
explicit in `hFactor`, `hGpos` and `hGoutside`. -/
theorem localCollisionLowerBound_of_compact_factor
    (μ : Law) (p : SectorDensities) {r a b β δ : ℝ} {k : ℕ}
    (hr : 0 < r) (hab : a < b) (hJ : Ioo a b ⊆ window r)
    (hβ : 0 ≤ β) (hβ1 : β < 1) (hδ : 0 < δ)
    {K : Set (Tuple k)} (hKwindow : K ⊆ windowTuples r k) (hK : IsCompact K)
    (hKzero : k = 0 → K = univ) (hKpos : 0 < (volume : Measure (Tuple k)) K)
    (hSepJ : ∀ x ∈ Icc a b, ∀ z ∈ K, ∀ j, δ ≤ |x - z j|)
    (hSepK : ∀ z ∈ K, ∀ i j : Fin k, i ≠ j → δ ≤ |z i - z j|)
    {G : Set Configuration} (hG : MeasurableSet G)
    (hGoutside : G ⊆ {η | η.measure (window r) = 0})
    (hGpos : 0 < exteriorLaw μ r G)
    (H : Configuration × Tuple (k + 2) → ℝ) (hHm : Measurable H)
    (hFactor : ∀ᵐ η ∂(exteriorLaw μ r).restrict G,
      ContinuousOn (fun q => H (η, q)) (collisionLabelledBox a b K) ∧
      (∀ q ∈ collisionLabelledBox a b K, 0 < H (η, q)) ∧
      ∀ q ∈ collisionLabelledBox a b K,
        (p r (k + 2) (η, q) : ℝ) =
          ((k + 2).factorial : ℝ) * labelledVandermonde β q * H (η, q)) :
    LocalCollisionLowerBound μ p := by
  let T := collisionLabelledBox a b K
  have hTc : IsCompact T := isCompact_collisionLabelledBox a b hK
  have hKn : K.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, measure_empty] at hKpos
    exact hKpos.false
  have hTn : T.Nonempty := by
    obtain ⟨z, hz⟩ := hKn
    exact ⟨pairWithRemainder a a z, ⟨((a, a), z), ⟨⟨⟨le_rfl, hab.le⟩, ⟨le_rfl, hab.le⟩⟩, hz⟩, rfl⟩⟩
  let : CompactSpace T := isCompact_iff_compactSpace.mp hTc
  let : Nonempty T := hTn.to_subtype
  have hHTm : Measurable (fun w : Configuration × T => H (w.1, w.2.val)) :=
    hHm.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
  have hHT : ∀ᵐ η ∂(exteriorLaw μ r).restrict G,
      Continuous (fun q : T => H (η, q.val)) ∧ ∀ q : T, 0 < H (η, q.val) := by
    filter_upwards [hFactor] with η hη
    exact ⟨hη.1.comp_continuous continuous_subtype_val (fun q => q.property),
      fun q => hη.2.1 q.val q.property⟩
  obtain ⟨E, c, hEm, hEG, hEpos, hc, hEc⟩ :=
    exists_uniform_positive_level hG hGpos (fun η (q : T) => H (η, q.val)) hHTm hHT
  let cstar := ((k + 2).factorial : ℝ) * c * δ ^ (β * ((2 * k + k.choose 2 : ℕ) : ℝ))
  have hcstar : 0 < cstar := by
    dsimp [cstar]
    exact mul_pos (mul_pos (by exact_mod_cast Nat.factorial_pos (k + 2)) hc)
      (Real.rpow_pos_of_pos hδ _)
  refine ⟨r, a, b, k, E, K, β, cstar, hr, hab, hJ, hEm, hEG.trans hGoutside,
    hEpos, hKwindow, hK, hKzero, hKpos, hβ, hβ1, hcstar, ?_⟩
  have hDensity : ∀ᵐ η ∂(exteriorLaw μ r).restrict E,
      ∀ q ∈ T, (p r (k + 2) (η, q) : ℝ) =
        ((k + 2).factorial : ℝ) * labelledVandermonde β q * H (η, q) := by
    apply (ae_restrict_iff' hEm).mpr
    filter_upwards [(ae_restrict_iff' hG).mp hFactor] with η hη hηE
    exact (hη (hEG hηE)).2.2
  filter_upwards [hEc, hDensity] with η hηc hηd
  have hS : MeasurableSet
      ((Set.pi univ (fun _ : Fin 2 => Ioo a b)) ×ˢ K) :=
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).prod hK.measurableSet
  filter_upwards [ae_restrict_mem hS] with w hw
  have hx : w.1 0 ∈ Icc a b := ⟨(hw.1 0 (mem_univ _)).1.le, (hw.1 0 (mem_univ _)).2.le⟩
  have hy : w.1 1 ∈ Icc a b := ⟨(hw.1 1 (mem_univ _)).1.le, (hw.1 1 (mem_univ _)).2.le⟩
  have hq : pairWithRemainder (w.1 0) (w.1 1) w.2 ∈ T :=
    ⟨((w.1 0, w.1 1), w.2), ⟨⟨hx, hy⟩, hw.2⟩, rfl⟩
  exact normalizedDensity_lowerBound hβ hδ.le hc.le w.2 _ (hηc ⟨_, hq⟩)
    (hSepJ _ hx _ hw.2) (hSepJ _ hy _ hw.2) (hSepK _ hw.2) (hηd _ hq)

/-- The same assembly with the explicit positive-volume separated boxes, so
no independent box-existence hypothesis remains. Only the exterior factor
and sector-density inputs are conditional. -/
theorem localCollisionLowerBound_of_separated_factor
    (μ : Law) (p : SectorDensities) {r a b β : ℝ} (k : ℕ)
    (hr : 0 < r) (hab : a < b) (hleft : -r < a) (hright : b < r)
    (hβ : 0 ≤ β) (hβ1 : β < 1)
    {G : Set Configuration} (hG : MeasurableSet G)
    (hGoutside : G ⊆ {η | η.measure (window r) = 0})
    (hGpos : 0 < exteriorLaw μ r G)
    (H : Configuration × Tuple (k + 2) → ℝ) (hHm : Measurable H)
    (hFactor : ∀ᵐ η ∂(exteriorLaw μ r).restrict G,
      ContinuousOn (fun q => H (η, q))
        (collisionLabelledBox a b (separatedLabelledBox b r k)) ∧
      (∀ q ∈ collisionLabelledBox a b (separatedLabelledBox b r k), 0 < H (η, q)) ∧
      ∀ q ∈ collisionLabelledBox a b (separatedLabelledBox b r k),
        (p r (k + 2) (η, q) : ℝ) =
          ((k + 2).factorial : ℝ) * labelledVandermonde β q * H (η, q)) :
    LocalCollisionLowerBound μ p := by
  obtain ⟨hK, hKpos, hKwindow, hKzero⟩ :=
    separatedLabelledBox_properties (hleft.trans hab) hright k
  apply localCollisionLowerBound_of_compact_factor μ p hr hab
    (fun x hx => ⟨hleft.trans hx.1, hx.2.trans hright⟩) hβ hβ1
    (separatedBoxRadius_pos hright k) hKwindow hK hKzero hKpos
    (fun x hx z hz j => separatedLabelledBox_away_from_interval hright hx.2 hz j)
    (fun z hz => separatedLabelledBox_separated hright hz)
    hG hGoutside hGpos H hHm hFactor

end
end CollisionNoncollision
