module

public import CollisionNoncollision.PairSectorChart
public import CollisionNoncollision.WeightedDiagonal
import all CollisionNoncollision.DiagonalCoordinates -- explicit bounds on the compact pair strip
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Localization of pair-sector approximants for the weighted diagonal
estimate. The cutoff is one on a neighborhood of the compact inner box,
so both values and full Fréchet derivatives are preserved there. -/

@[expose] public section

namespace CollisionNoncollision

open Filter Set Function
open scoped Topology ContDiff

noncomputable section

/-- Multiplying a locally smooth function by a smooth cutoff whose closed
support stays in its open smoothness region gives a globally smooth function. -/
theorem contDiff_mul_of_tsupport_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {f χ : E → ℝ}
    (hf : ContDiffOn ℝ 1 f U) (hχ : ContDiff ℝ 1 χ) (hχU : tsupport χ ⊆ U) :
    ContDiff ℝ 1 (fun x => χ x * f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.mul ((hf x hx).contDiffAt (hU.mem_nhds hx))
  · have hxχ : x ∉ tsupport χ := fun h => hx (hχU h)
    have hz : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hxχ
    have hc : ContDiffAt ℝ 1 (fun _ : E => (0 : ℝ)) x := contDiffAt_const
    apply hc.congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    simp only [Pi.zero_apply] at hy
    simp only [hy, zero_mul]

/-- A scalar plateau with a squared argument, avoiding nonsmooth absolute
values in its definition. -/
def pairAxisCutoff (s t x : ℝ) : ℝ :=
  1 - Real.smoothTransition ((x ^ 2 - s ^ 2) / (t ^ 2 - s ^ 2))

theorem pairAxisCutoff_contDiff (s t : ℝ) : ContDiff ℝ ∞ (pairAxisCutoff s t) := by
  unfold pairAxisCutoff
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).sub contDiff_const).div_const _))

theorem pairAxisCutoff_eq_one {s t x : ℝ} (hs : 0 ≤ s) (hst : s < t) (hx : |x| ≤ s) :
    pairAxisCutoff s t x = 1 := by
  have hden : 0 < t ^ 2 - s ^ 2 := by nlinarith
  unfold pairAxisCutoff
  rw [Real.smoothTransition.zero_of_nonpos, sub_zero]
  apply div_nonpos_of_nonpos_of_nonneg _ hden.le
  have hsq := (sq_le_sq₀ (abs_nonneg x) hs).2 hx
  nlinarith [sq_abs x]

theorem pairAxisCutoff_eq_zero {s t x : ℝ} (hs : 0 ≤ s) (hst : s < t) (hx : t ≤ |x|) :
    pairAxisCutoff s t x = 0 := by
  have hden : 0 < t ^ 2 - s ^ 2 := by nlinarith
  unfold pairAxisCutoff
  rw [Real.smoothTransition.one_of_one_le, sub_self]
  apply (le_div_iff₀ hden).2
  have hsq := (sq_le_sq₀ (by linarith : 0 ≤ t) (abs_nonneg x)).2 hx
  nlinarith [sq_abs x]

/-- Product cutoff for the two distinguished labels. -/
def pairBoxCutoff (s t : ℝ) (q : Tuple 2) : ℝ :=
  pairAxisCutoff s t (q 0) * pairAxisCutoff s t (q 1)

theorem pairBoxCutoff_contDiff (s t : ℝ) : ContDiff ℝ ∞ (pairBoxCutoff s t) :=
  ((pairAxisCutoff_contDiff s t).comp (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0)).mul
    ((pairAxisCutoff_contDiff s t).comp (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1))

theorem pairBoxCutoff_tsupport_subset {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    tsupport (pairBoxCutoff s t) ⊆ {q : Tuple 2 | |q 0| ≤ t ∧ |q 1| ≤ t} := by
  apply closure_minimal
  · intro q hq
    have hprod : pairAxisCutoff s t (q 0) ≠ 0 ∧ pairAxisCutoff s t (q 1) ≠ 0 :=
      mul_ne_zero_iff.1 hq
    constructor
    · by_contra hh
      exact hprod.1 (pairAxisCutoff_eq_zero hs hst (le_of_lt (lt_of_not_ge hh)))
    · by_contra hh
      exact hprod.2 (pairAxisCutoff_eq_zero hs hst (le_of_lt (lt_of_not_ge hh)))
  · exact (isClosed_le (continuous_apply 0).abs continuous_const).inter
      (isClosed_le (continuous_apply 1).abs continuous_const)

/-- A globally C¹ extension preserving the function and its full derivative
on a closed inner box. The original function need only be C¹ in the larger
open box. -/
theorem exists_pair_C1_extension {s r : ℝ} (hs : 0 ≤ s) (hsr : s < r)
    {f : Tuple 2 → ℝ}
    (hf : ContDiffOn ℝ 1 f {q : Tuple 2 | |q 0| < r ∧ |q 1| < r}) :
    ∃ g : Tuple 2 → ℝ, ContDiff ℝ 1 g ∧
      ∀ q : Tuple 2, (|q 0| ≤ s ∧ |q 1| ≤ s) →
        g q = f q ∧ fderiv ℝ g q = fderiv ℝ f q := by
  let s' : ℝ := (s + r) / 2
  let t : ℝ := (s + 3 * r) / 4
  have hs' : 0 ≤ s' := by dsimp [s']; linarith
  have hss' : s < s' := by dsimp [s']; linarith
  have hs't : s' < t := by dsimp [s', t]; linarith
  have htr : t < r := by dsimp [t]; linarith
  let χ := pairBoxCutoff s' t
  let g := fun q : Tuple 2 => χ q * f q
  have hχU : tsupport χ ⊆ {q : Tuple 2 | |q 0| < r ∧ |q 1| < r} := by
    intro q hq
    have hh := pairBoxCutoff_tsupport_subset hs' hs't hq
    exact ⟨hh.1.trans_lt htr, hh.2.trans_lt htr⟩
  have hg : ContDiff ℝ 1 g := contDiff_mul_of_tsupport_subset
    ((isOpen_lt (continuous_apply 0).abs continuous_const).inter
      (isOpen_lt (continuous_apply 1).abs continuous_const)) hf
    ((pairBoxCutoff_contDiff s' t).of_le (by simp)) hχU
  refine ⟨g, hg, ?_⟩
  intro q hq
  have hnear : ∀ᶠ p : Tuple 2 in 𝓝 q, |p 0| < s' ∧ |p 1| < s' :=
    ((isOpen_lt (continuous_apply 0).abs continuous_const).inter
      (isOpen_lt (continuous_apply 1).abs continuous_const)).mem_nhds
      ⟨hq.1.trans_lt hss', hq.2.trans_lt hss'⟩
  have heq : g =ᶠ[𝓝 q] f := by
    filter_upwards [hnear] with p hp
    dsimp [g, χ, pairBoxCutoff]
    rw [pairAxisCutoff_eq_one hs' hs't hp.1.le, pairAxisCutoff_eq_one hs' hs't hp.2.le,
      one_mul, one_mul]
  exact ⟨heq.eq_of_nhds, heq.fderiv_eq⟩

/-- The fixed-remainder pair chart is an affine smooth map. -/
theorem contDiff_pairWithRemainder_fixed {k : ℕ} (z : Tuple k) :
    ContDiff ℝ ∞ (fun q : Tuple 2 => pairWithRemainder (q 0) (q 1) z) := by
  apply contDiff_pi.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change ContDiff ℝ ∞ (fun q : Tuple 2 => q 0)
    exact contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0
  · refine Fin.cases ?_ (fun l => ?_) j
    · change ContDiff ℝ ∞ (fun q : Tuple 2 => q 1)
      exact contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1
    · change ContDiff ℝ ∞ (fun _ : Tuple 2 => z l)
      exact contDiff_const

/-- Actual sector representatives are smooth in the two distinguished
labels with all remaining labels frozen inside the window. -/
theorem sectorPair_contDiffOn {k : ℕ} {r : ℝ} (hr : 0 < r) {f : Configuration → ℝ}
    (hf : IsLocalSmooth f) (η : Configuration) {z : Tuple k} (hz : z ∈ windowTuples r k) :
    ContDiffOn ℝ ∞ (fun q : Tuple 2 =>
      sectorRep r η f (pairWithRemainder (q 0) (q 1) z))
      {q : Tuple 2 | |q 0| < r ∧ |q 1| < r} := by
  apply (hf.2.2 r hr η (k + 2)).comp (contDiff_pairWithRemainder_fixed z).contDiffOn
  intro q hq
  apply pairWithRemainder_mem_windowTuples.2
  refine ⟨?_, hz⟩
  intro i _
  fin_cases i
  · exact abs_lt.1 hq.1
  · exact abs_lt.1 hq.2

/-- Local-to-global C¹ extension for the actual pair-sector function,
preserving its value and its full pair-coordinate derivative on the
compact inner box. -/
theorem exists_sectorPair_C1_extension {k : ℕ} {s r : ℝ}
    (hs : 0 ≤ s) (hsr : s < r) {f : Configuration → ℝ} (hf : IsLocalSmooth f)
    (η : Configuration) {z : Tuple k} (hz : z ∈ windowTuples r k) :
    ∃ g : Tuple 2 → ℝ, ContDiff ℝ 1 g ∧
      ∀ q : Tuple 2, (|q 0| ≤ s ∧ |q 1| ≤ s) →
        g q = sectorRep r η f (pairWithRemainder (q 0) (q 1) z) ∧
        fderiv ℝ g q = fderiv ℝ
          (fun p : Tuple 2 => sectorRep r η f (pairWithRemainder (p 0) (p 1) z)) q := by
  exact exists_pair_C1_extension hs hsr
    ((sectorPair_contDiffOn (by linarith : 0 < r) hf η hz).of_le (by simp))

/-- Linear part of the fixed-remainder pair insertion. -/
def pairAxesLinear (k : ℕ) : Tuple 2 →L[ℝ] Tuple (k + 2) :=
  ContinuousLinearMap.pi (Fin.cases (ContinuousLinearMap.proj (0 : Fin 2))
    (fun j => Fin.cases (ContinuousLinearMap.proj (1 : Fin 2)) (fun _ => 0) j))

theorem hasFDerivAt_pairWithRemainder_fixed {k : ℕ} (z : Tuple k) (q : Tuple 2) :
    HasFDerivAt (fun p : Tuple 2 => pairWithRemainder (p 0) (p 1) z) (pairAxesLinear k) q := by
  apply hasFDerivAt_pi.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hasFDerivAt_apply 0 q
  · refine Fin.cases ?_ (fun l => ?_) j
    · exact hasFDerivAt_apply 1 q
    · change HasFDerivAt (fun _ : Tuple 2 => z l) (0 : Tuple 2 →L[ℝ] ℝ) q
      exact hasFDerivAt_const (𝕜 := ℝ) (z l) q

@[simp] theorem pairAxesLinear_first (k : ℕ) :
    pairAxesLinear k (Pi.single (0 : Fin 2) 1) = Pi.single (0 : Fin (k + 2)) 1 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [pairAxesLinear]
  · refine Fin.cases ?_ (fun l => ?_) j
    · change (Pi.single (0 : Fin 2) (1 : ℝ) : Tuple 2) 1 = 0
      simp
    · simp [pairAxesLinear]

@[simp] theorem pairAxesLinear_second (k : ℕ) :
    pairAxesLinear k (Pi.single (1 : Fin 2) 1) = Pi.single (1 : Fin (k + 2)) 1 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [pairAxesLinear]
  · refine Fin.cases ?_ (fun l => ?_) j
    · change (Pi.single (1 : Fin 2) (1 : ℝ) : Tuple 2) 1 = 1
      simp
    · simp [pairAxesLinear, Fin.succ_succ_ne_one]

/-- Chain rule for the first distinguished label. -/
theorem fderiv_pairWithRemainder_first {k : ℕ} {F : Tuple (k + 2) → ℝ}
    {z : Tuple k} {q : Tuple 2}
    (hF : DifferentiableAt ℝ F (pairWithRemainder (q 0) (q 1) z)) :
    fderiv ℝ (fun p : Tuple 2 => F (pairWithRemainder (p 0) (p 1) z)) q (Pi.single 0 1) =
      fderiv ℝ F (pairWithRemainder (q 0) (q 1) z) (Pi.single 0 1) := by
  have hh := hF.hasFDerivAt.comp q (hasFDerivAt_pairWithRemainder_fixed z q)
  have he := congrArg (fun L : Tuple 2 →L[ℝ] ℝ => L (Pi.single 0 1)) hh.fderiv
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, pairAxesLinear_first] using he

/-- Chain rule for the second distinguished label. -/
theorem fderiv_pairWithRemainder_second {k : ℕ} {F : Tuple (k + 2) → ℝ}
    {z : Tuple k} {q : Tuple 2}
    (hF : DifferentiableAt ℝ F (pairWithRemainder (q 0) (q 1) z)) :
    fderiv ℝ (fun p : Tuple 2 => F (pairWithRemainder (p 0) (p 1) z)) q (Pi.single 1 1) =
      fderiv ℝ F (pairWithRemainder (q 0) (q 1) z) (Pi.single 1 1) := by
  have hh := hF.hasFDerivAt.comp q (hasFDerivAt_pairWithRemainder_fixed z q)
  have he := congrArg (fun L : Tuple 2 →L[ℝ] ℝ => L (Pi.single 1 1)) hh.fderiv
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, pairAxesLinear_second] using he

/-- The first pair-coordinate derivative is exactly sector label zero. -/
theorem sectorPair_fderiv_first {k : ℕ} {r : ℝ} (hr : 0 < r) {f : Configuration → ℝ}
    (hf : IsLocalSmooth f) (η : Configuration) {z : Tuple k} (hz : z ∈ windowTuples r k)
    {q : Tuple 2} (hq : |q 0| < r ∧ |q 1| < r) :
    fderiv ℝ (fun p : Tuple 2 => sectorRep r η f (pairWithRemainder (p 0) (p 1) z)) q
      (Pi.single 0 1) = sectorPartial r f (0 : Fin (k + 2)) (η, pairWithRemainder (q 0) (q 1) z) := by
  have hqw : q ∈ windowTuples r 2 := by
    intro i _
    fin_cases i
    · exact abs_lt.1 hq.1
    · exact abs_lt.1 hq.2
  have hx := pairWithRemainder_mem_windowTuples.2 ⟨hqw, hz⟩
  rw [sectorPartial, ite_eq_left hx]
  exact fderiv_pairWithRemainder_first (differentiableAt_sectorRep hf hr η hx)

/-- The second pair-coordinate derivative is exactly sector label one. -/
theorem sectorPair_fderiv_second {k : ℕ} {r : ℝ} (hr : 0 < r) {f : Configuration → ℝ}
    (hf : IsLocalSmooth f) (η : Configuration) {z : Tuple k} (hz : z ∈ windowTuples r k)
    {q : Tuple 2} (hq : |q 0| < r ∧ |q 1| < r) :
    fderiv ℝ (fun p : Tuple 2 => sectorRep r η f (pairWithRemainder (p 0) (p 1) z)) q
      (Pi.single 1 1) = sectorPartial r f (1 : Fin (k + 2)) (η, pairWithRemainder (q 0) (q 1) z) := by
  have hqw : q ∈ windowTuples r 2 := by
    intro i _
    fin_cases i
    · exact abs_lt.1 hq.1
    · exact abs_lt.1 hq.2
  have hx := pairWithRemainder_mem_windowTuples.2 ⟨hqw, hz⟩
  rw [sectorPartial, ite_eq_left hx]
  exact fderiv_pairWithRemainder_second (differentiableAt_sectorRep hf hr η hx)

/-- The actual sector pair function admits a global C¹ extension preserving
its value and both distinguished sector derivatives on the inner box. -/
theorem exists_sectorPair_C1_extension_sectorPartial {k : ℕ} {s r : ℝ}
    (hs : 0 ≤ s) (hsr : s < r) {f : Configuration → ℝ} (hf : IsLocalSmooth f)
    (η : Configuration) {z : Tuple k} (hz : z ∈ windowTuples r k) :
    ∃ g : Tuple 2 → ℝ, ContDiff ℝ 1 g ∧
      ∀ q : Tuple 2, (|q 0| ≤ s ∧ |q 1| ≤ s) →
        g q = sectorRep r η f (pairWithRemainder (q 0) (q 1) z) ∧
        fderiv ℝ g q (Pi.single 0 1) =
          sectorPartial r f (0 : Fin (k + 2)) (η, pairWithRemainder (q 0) (q 1) z) ∧
        fderiv ℝ g q (Pi.single 1 1) =
          sectorPartial r f (1 : Fin (k + 2)) (η, pairWithRemainder (q 0) (q 1) z) := by
  obtain ⟨g, hg, heq⟩ := exists_sectorPair_C1_extension hs hsr hf η hz
  refine ⟨g, hg, ?_⟩
  intro q hq
  have hh := heq q hq
  have hqr : |q 0| < r ∧ |q 1| < r := ⟨hq.1.trans_lt hsr, hq.2.trans_lt hsr⟩
  refine ⟨hh.1, ?_, ?_⟩
  · rw [hh.2]
    exact sectorPair_fderiv_first (by linarith) hf η hz hqr
  · rw [hh.2]
    exact sectorPair_fderiv_second (by linarith) hf η hz hqr

/-- The compact diagonal strip has a closed inner-box bound strictly
inside the sector window, with the radius constructed from its margins. -/
theorem exists_innerBox_for_diagonalStrip {a b R r : ℝ} (hr : 0 < r)
    (hl : -r < a - R) (hu : b + R < r) :
    ∃ s : ℝ, 0 ≤ s ∧ s < r ∧ ∀ q : Tuple 2,
      q ∈ diagonalPairCenter ⁻¹' (Icc a b ×ˢ Icc (-R) R) →
      |q 0| ≤ s ∧ |q 1| ≤ s := by
  let s : ℝ := max 0 (max (R - a) (b + R))
  have hs : 0 ≤ s := le_max_left _ _
  have hsr : s < r := max_lt hr (max_lt (by linarith) hu)
  have hslo : R - a ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have hshi : b + R ≤ s := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨s, hs, hsr, ?_⟩
  intro q hq
  have he0 : q 0 = (diagonalPairCenter q).1 + (diagonalPairCenter q).2 := by
    have hh : diagonalPairUncenter (diagonalPairCenter q) 0 =
        (diagonalPairCenter q).1 + (diagonalPairCenter q).2 := by rfl
    simpa only [diagonalPairUncenter_center] using hh
  have he1 : q 1 = (diagonalPairCenter q).1 - (diagonalPairCenter q).2 := by
    have hh : diagonalPairUncenter (diagonalPairCenter q) 1 =
        (diagonalPairCenter q).1 - (diagonalPairCenter q).2 := by rfl
    simpa only [diagonalPairUncenter_center] using hh
  constructor
  · apply abs_le.2
    rw [he0]
    constructor <;> linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
  · apply abs_le.2
    rw [he1]
    constructor <;> linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]

/-- The source-facing extension on the actual compact midpoint strip.
Both values and the first two labelled sector derivatives are preserved.
The extension is taken after fixing exterior and remaining coordinates. -/
theorem exists_sectorPair_C1_extension_on_strip {k : ℕ} {a b R r : ℝ}
    (hr : 0 < r) (hl : -r < a - R) (hu : b + R < r)
    {f : Configuration → ℝ} (hf : IsLocalSmooth f)
    (η : Configuration) {z : Tuple k} (hz : z ∈ windowTuples r k) :
    ∃ g : Tuple 2 → ℝ, ContDiff ℝ 1 g ∧
      ∀ q ∈ diagonalPairCenter ⁻¹' (Icc a b ×ˢ Icc (-R) R),
        g q = sectorRep r η f (pairWithRemainder (q 0) (q 1) z) ∧
        fderiv ℝ g q (Pi.single 0 1) =
          sectorPartial r f (0 : Fin (k + 2)) (η, pairWithRemainder (q 0) (q 1) z) ∧
        fderiv ℝ g q (Pi.single 1 1) =
          sectorPartial r f (1 : Fin (k + 2)) (η, pairWithRemainder (q 0) (q 1) z) := by
  obtain ⟨s, hs, hsr, hbox⟩ := exists_innerBox_for_diagonalStrip hr hl hu
  obtain ⟨g, hg, heq⟩ := exists_sectorPair_C1_extension_sectorPartial hs hsr hf η hz
  exact ⟨g, hg, fun q hq => heq q (hbox q hq)⟩

/-- A whole smooth-core approximating sequence can be localized with the
same strip, exterior configuration, and frozen remainder. -/
theorem exists_sectorPair_C1_extensions_on_strip {k : ℕ} {a b R r : ℝ}
    (hr : 0 < r) (hl : -r < a - R) (hu : b + R < r)
    {f : ℕ → Configuration → ℝ} (hf : ∀ n, IsLocalSmooth (f n))
    (η : Configuration) {z : Tuple k} (hz : z ∈ windowTuples r k) :
    ∃ g : ℕ → Tuple 2 → ℝ, (∀ n, ContDiff ℝ 1 (g n)) ∧
      ∀ n q, q ∈ diagonalPairCenter ⁻¹' (Icc a b ×ˢ Icc (-R) R) →
        g n q = sectorRep r η (f n) (pairWithRemainder (q 0) (q 1) z) ∧
        fderiv ℝ (g n) q (Pi.single 0 1) =
          sectorPartial r (f n) (0 : Fin (k + 2)) (η, pairWithRemainder (q 0) (q 1) z) ∧
        fderiv ℝ (g n) q (Pi.single 1 1) =
          sectorPartial r (f n) (1 : Fin (k + 2)) (η, pairWithRemainder (q 0) (q 1) z) := by
  choose g hg heq using fun n => exists_sectorPair_C1_extension_on_strip hr hl hu (hf n) η hz
  exact ⟨g, hg, heq⟩

end
end CollisionNoncollision
