module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace SineBetaDLR.StripBoundaryAveraging

noncomputable section

/-- A horizontal boundary shell, open at its inner boundary and closed at its outer boundary. -/
def shell (r w : ℝ) : Set ℝ := {x | r - w < |x| ∧ |x| ≤ r + w}

theorem measurableSet_shell (r w : ℝ) : MeasurableSet (shell r w) :=
  (measurableSet_lt measurable_const continuous_abs.measurable).inter
    (measurableSet_le continuous_abs.measurable measurable_const)

/-- Shells with centers spaced by twice their width are disjoint, including their endpoints. -/
theorem shell_pairwiseDisjoint (R : ℝ) {w : ℝ} (hw : 0 < w) :
    Pairwise (fun i j : ℕ => Disjoint (shell (R + 2 * w * i) w)
      (shell (R + 2 * w * j) w)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hij | hji
  · have hstep : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have hsep : R + 2 * w * i + w ≤ R + 2 * w * j - w := by nlinarith
    exact (not_lt_of_ge (hxi.2.trans hsep)) hxj.1
  · have hstep : (j : ℝ) + 1 ≤ i := by exact_mod_cast hji
    have hsep : R + 2 * w * j + w ≤ R + 2 * w * i - w := by nlinarith
    exact (not_lt_of_ge (hxj.2.trans hsep)) hxi.1

/-- Finite shell packing and pigeonhole, without any local finiteness assumption. -/
theorem exists_shell_le_of_packing (ν : Measure ℝ) (R : ℝ) {w : ℝ} (hw : 0 < w)
    (n : ℕ) (K : ℝ≥0∞)
    (hbound : ν (Icc (-(R + 2 * w * n + w)) (R + 2 * w * n + w)) ≤
      (n + 1 : ℕ) * K) :
    ∃ j ≤ n, ν (shell (R + 2 * w * j) w) ≤ K := by
  classical
  let X := Finset.range (n + 1)
  have hdisj : PairwiseDisjoint (X : Set ℕ) (fun j => shell (R + 2 * w * j) w) :=
    fun i _ j _ hij => shell_pairwiseDisjoint R hw hij
  have hsub : (⋃ j ∈ X, shell (R + 2 * w * j) w) ⊆
      Icc (-(R + 2 * w * n + w)) (R + 2 * w * n + w) := by
    intro x hx
    obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp hx
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hjn' : (j : ℝ) ≤ n := by exact_mod_cast hjn
    have hupper : |x| ≤ R + 2 * w * n + w := by
      have := hx.2
      nlinarith
    exact abs_le.mp hupper
  have hsum : ∑ j ∈ X, ν (shell (R + 2 * w * j) w) ≤ ∑ _j ∈ X, K := by
    rw [← measure_biUnion_finset hdisj (fun j _ => measurableSet_shell _ _)]
    calc
      _ ≤ ν (Icc (-(R + 2 * w * n + w)) (R + 2 * w * n + w)) := measure_mono hsub
      _ ≤ (n + 1 : ℕ) * K := hbound
      _ = _ := by simp [X, nsmul_eq_mul]
  obtain ⟨j, hj, hjK⟩ := ENNReal.exists_le_of_sum_le (show X.Nonempty by simp [X]) hsum
  exact ⟨j, Nat.le_of_lt_succ (Finset.mem_range.mp hj), hjK⟩

/-- A constant independent of the large radius. -/
def shellBound (C w δ : ℝ) : ℝ := 2 * C * w * (2 + δ) / δ

/-- A good boundary radius in a prescribed multiplicative window. The only mass
estimate needed is at the explicitly displayed enclosing radius. -/
theorem exists_good_radius (ν : Measure ℝ) {C w δ R : ℝ}
    (hC : 0 ≤ C) (hw : 0 < w) (hδ : 0 < δ) (hR : w ≤ R)
    (hν : ν (Icc (-(R + 2 * w * ⌊δ * R / (2 * w)⌋₊ + w))
        (R + 2 * w * ⌊δ * R / (2 * w)⌋₊ + w)) ≤
      ENNReal.ofReal (C * (R + 2 * w * ⌊δ * R / (2 * w)⌋₊ + w))) :
    ∃ r ∈ Icc R ((1 + δ) * R), ν (shell r w) ≤ ENNReal.ofReal (shellBound C w δ) := by
  let n : ℕ := ⌊δ * R / (2 * w)⌋₊
  have hRpos : 0 < R := hw.trans_le hR
  have hn : 2 * w * (n : ℝ) ≤ δ * R := by
    have hf := Nat.floor_le (show 0 ≤ δ * R / (2 * w) by positivity)
    simpa only [n, mul_comm] using (le_div_iff₀ (by positivity : 0 < 2 * w)).mp hf
  have hn' : δ * R < 2 * w * ((n : ℝ) + 1) := by
    have hf := Nat.lt_floor_add_one (δ * R / (2 * w))
    have := (div_lt_iff₀ (by positivity : 0 < 2 * w)).mp hf
    nlinarith
  have hS : R + 2 * w * (n : ℝ) + w ≤ (2 + δ) * R := by nlinarith
  have hRbound : R ≤ ((n : ℝ) + 1) * (2 * w / δ) := by
    rw [← mul_div_assoc]
    have : R * δ ≤ ((n : ℝ) + 1) * (2 * w) := by nlinarith
    exact (le_div_iff₀ hδ).mpr this
  have hreal : C * (R + 2 * w * (n : ℝ) + w) ≤
      ((n : ℝ) + 1) * shellBound C w δ := by
    calc
      _ ≤ C * ((2 + δ) * R) := mul_le_mul_of_nonneg_left hS hC
      _ = (C * (2 + δ)) * R := by ring
      _ ≤ (C * (2 + δ)) * (((n : ℝ) + 1) * (2 * w / δ)) :=
        mul_le_mul_of_nonneg_left hRbound (by positivity)
      _ = _ := by unfold shellBound; ring
  have hmass : ν (Icc (-(R + 2 * w * (n : ℝ) + w)) (R + 2 * w * (n : ℝ) + w)) ≤
      (n + 1 : ℕ) * ENNReal.ofReal (shellBound C w δ) := by
    calc
      _ ≤ ENNReal.ofReal (C * (R + 2 * w * (n : ℝ) + w)) := hν
      _ ≤ ENNReal.ofReal (((n : ℝ) + 1) * shellBound C w δ) := ENNReal.ofReal_le_ofReal hreal
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity)]
        congr 1
        exact_mod_cast ENNReal.ofReal_natCast (n + 1)
  obtain ⟨j, hj, hjmass⟩ := exists_shell_le_of_packing ν R hw n
    (ENNReal.ofReal (shellBound C w δ)) hmass
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  refine ⟨R + 2 * w * j, ⟨?_, ?_⟩, hjmass⟩
  · have : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    nlinarith
  · nlinarith

/-- Eventual linear growth of symmetric masses supplies a good radius in every
sufficiently large multiplicative window. Local finiteness follows where needed
from the displayed mass bound and is not an extra premise. -/
theorem eventually_exists_good_radius (ν : Measure ℝ) {C w δ : ℝ}
    (hC : 0 ≤ C) (hw : 0 < w) (hδ : 0 < δ)
    (hgrowth : ∀ᶠ S : ℝ in atTop, ν (Icc (-S) S) ≤ ENNReal.ofReal (C * S)) :
    ∀ᶠ R : ℝ in atTop, ∃ r ∈ Icc R ((1 + δ) * R),
      ν (shell r w) ≤ ENNReal.ofReal (shellBound C w δ) := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp hgrowth
  filter_upwards [eventually_ge_atTop (max A w)] with R hR
  have hRA : A ≤ R := (le_max_left A w).trans hR
  have hRw : w ≤ R := (le_max_right A w).trans hR
  apply exists_good_radius ν hC hw hδ hRw
  apply hA
  have : 0 ≤ (⌊δ * R / (2 * w)⌋₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Monotonicity fills the gaps between the selected good radii. -/
theorem eventually_le_affine_of_good_radius {f : ℝ → ℝ} (hf : Monotone f)
    {A B δ : ℝ} (hA : 0 ≤ A)
    (hgood : ∀ᶠ R : ℝ in atTop, ∃ r ∈ Icc R ((1 + δ) * R), f r ≤ A * r + B) :
    ∀ᶠ R : ℝ in atTop, f R ≤ A * (1 + δ) * R + B := by
  filter_upwards [hgood] with R hR
  obtain ⟨r, hr, hfr⟩ := hR
  calc
    f R ≤ f r := hf hr.1
    _ ≤ A * r + B := hfr
    _ ≤ A * (1 + δ) * R + B := by nlinarith [mul_le_mul_of_nonneg_left hr.2 hA]

/-- An eventual affine upper bound gives the corresponding upper bound for the
limsup of normalized nonnegative masses. -/
theorem limsup_div_le_of_eventually_affine {f : ℝ → ℝ}
    (hf : ∀ R : ℝ, 0 ≤ f R) {A B : ℝ}
    (hbound : ∀ᶠ R : ℝ in atTop, f R ≤ A * R + B) :
    limsup (fun R : ℝ => f R / R) atTop ≤ A := by
  have hcb : IsCoboundedUnder (· ≤ ·) atTop (fun R : ℝ => f R / R) := by
    apply IsCoboundedUnder.of_frequently_ge (a := 0)
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact div_nonneg (hf R) (by linarith)
  apply le_of_forall_pos_le_add
  intro ε hε
  apply limsup_le_of_le hcb
  filter_upwards [hbound, eventually_ge_atTop (max 1 (B / ε))] with R hR hlarge
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlarge)
  have hBR : B ≤ ε * R := by
    have := (div_le_iff₀ hε).mp ((le_max_right (1 : ℝ) (B / ε)).trans hlarge)
    nlinarith
  apply (div_le_iff₀ hRpos).mpr
  nlinarith

/-- Good radii in arbitrarily thin multiplicative windows suffice for the full
limsup. The additive error may depend on the window width, but not on the radius. -/
theorem limsup_div_le_of_good_radius {f : ℝ → ℝ}
    (hf : Monotone f) (hf_nonneg : ∀ R : ℝ, 0 ≤ f R) {A : ℝ} (hA : 0 ≤ A)
    (hgood : ∀ δ : ℝ, 0 < δ → ∃ B : ℝ,
      ∀ᶠ R : ℝ in atTop, ∃ r ∈ Icc R ((1 + δ) * R), f r ≤ A * r + B) :
    limsup (fun R : ℝ => f R / R) atTop ≤ A := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ : ℝ := ε / (A + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨B, hB⟩ := hgood δ hδ
  have hlim : limsup (fun R : ℝ => f R / R) atTop ≤ A * (1 + δ) :=
    limsup_div_le_of_eventually_affine hf_nonneg (eventually_le_affine_of_good_radius hf hA hB)
  apply hlim.trans
  have hδε : δ * (A + 1) = ε := div_mul_cancel₀ ε (by linarith : A + 1 ≠ 0)
  nlinarith

/-- Combining shell selection with a comparison valid at good shells. This
form records explicitly how the boundary averaging removes a restriction on
the radii in a normalized mass estimate. -/
theorem limsup_div_le_of_shell_comparison (ν : Measure ℝ) {C w A : ℝ}
    (hC : 0 ≤ C) (hw : 0 < w) (hA : 0 ≤ A)
    (hgrowth : ∀ᶠ S : ℝ in atTop, ν (Icc (-S) S) ≤ ENNReal.ofReal (C * S))
    {f : ℝ → ℝ} (hf : Monotone f) (hf_nonneg : ∀ R : ℝ, 0 ≤ f R)
    (hcomparison : ∀ δ : ℝ, 0 < δ → ∃ B : ℝ,
      ∀ᶠ r : ℝ in atTop,
        ν (shell r w) ≤ ENNReal.ofReal (shellBound C w δ) → f r ≤ A * r + B) :
    limsup (fun R : ℝ => f R / R) atTop ≤ A := by
  apply limsup_div_le_of_good_radius hf hf_nonneg hA
  intro δ hδ
  obtain ⟨B, hB⟩ := hcomparison δ hδ
  obtain ⟨T, hT⟩ := eventually_atTop.mp hB
  refine ⟨B, ?_⟩
  filter_upwards [eventually_exists_good_radius ν hC hw hδ hgrowth,
    eventually_ge_atTop T] with R hR hRT
  obtain ⟨r, hr, hmass⟩ := hR
  exact ⟨r, hr, hT r (hRT.trans hr.1) hmass⟩

end
end SineBetaDLR.StripBoundaryAveraging

end
