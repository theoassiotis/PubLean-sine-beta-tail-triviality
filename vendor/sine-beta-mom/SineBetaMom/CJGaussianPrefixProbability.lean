module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- The absolute maximum over a finite mesh, including its initial point. -/
noncomputable def cjGaussianPrefixAbs (k : ℕ) (f : ℕ → ℝ) : ℝ :=
  (Finset.range (k+1)).sup' Finset.nonempty_range_add_one (fun j => |f j|)

theorem abs_le_cjGaussianPrefixAbs {k j : ℕ} (hj : j ≤ k) (f : ℕ → ℝ) :
    |f j| ≤ cjGaussianPrefixAbs k f :=
  Finset.le_sup' (fun j => |f j|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem cjGaussianPrefixAbs_nonneg (k : ℕ) (f : ℕ → ℝ) : 0 ≤ cjGaussianPrefixAbs k f :=
  (abs_nonneg (f 0)).trans (abs_le_cjGaussianPrefixAbs (Nat.zero_le k) f)

theorem le_cjGaussianPrefixAbs_iff {ε : ℝ} {k : ℕ} {f : ℕ → ℝ} :
    ε ≤ cjGaussianPrefixAbs k f ↔ ∃ j ≤ k, ε ≤ |f j| := by
  simp only [cjGaussianPrefixAbs, Finset.le_sup'_iff, Finset.mem_range, Nat.lt_succ_iff]

theorem measurable_cjGaussianPrefixAbs {Ω : Type*} [MeasurableSpace Ω] (k : ℕ)
    {f : ℕ → Ω → ℝ} (hf : ∀ j ≤ k, Measurable (f j)) :
    Measurable (fun ω => cjGaussianPrefixAbs k (fun j => f j ω)) := by
  unfold cjGaussianPrefixAbs
  let F (j : ℕ) (ω : Ω) := |f j ω|
  rw [show (fun ω => (Finset.range (k+1)).sup' Finset.nonempty_range_add_one (fun j => |f j ω|)) =
      (Finset.range (k+1)).sup' Finset.nonempty_range_add_one F from
    funext fun ω => (Finset.sup'_apply Finset.nonempty_range_add_one F ω).symm]
  apply Finset.measurable_sup' Finset.nonempty_range_add_one
  intro j hj
  simpa only [F, Real.norm_eq_abs] using (hf j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).norm

theorem tendstoInMeasure_cjGaussianPrefixAbs_zero_iff {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {l : Filter I} (k : I → ℕ) (f : I → ℕ → Ω → ℝ) :
    TendstoInMeasure μ (fun i ω => cjGaussianPrefixAbs (k i) (fun j => f i j ω)) l (fun _ => 0) ↔
    ∀ ε > 0, Tendsto (fun i => μ {ω | ∃ j ≤ k i, ε ≤ |f i j ω|}) l (𝓝 0) := by
  rw [tendstoInMeasure_iff_norm]
  simp only [sub_zero, Real.norm_eq_abs, abs_of_nonneg (cjGaussianPrefixAbs_nonneg _ _),
    le_cjGaussianPrefixAbs_iff]

theorem tendstoInMeasure_measurePreserving_comp {I A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {l : Filter I} {F : A → B} (hF : MeasurePreserving F μ ν)
    {f : I → B → ℝ} {g : B → ℝ} (hf : ∀ᶠ i in l, Measurable (f i)) (hg : Measurable g)
    (h : TendstoInMeasure ν f l g) : TendstoInMeasure μ (fun i => f i ∘ F) l (g ∘ F) := by
  rw [tendstoInMeasure_iff_norm] at h ⊢
  intro ε hε
  refine (h ε hε).congr' ?_
  filter_upwards [hf] with i hi
  have hSet : MeasurableSet {b : B | ε ≤ ‖f i b - g b‖} :=
    measurableSet_le measurable_const (hi.sub hg).norm
  exact (hF.measure_preimage hSet.nullMeasurableSet).symm

theorem tendstoInMeasure_measurePreserving_pullback {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {F : A → B} (hF : MeasurePreserving F μ ν)
    {f : ℕ → B → ℝ} (h : TendstoInMeasure ν f atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n a => f n (F a)) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm] at h ⊢
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε) (fun _ => zero_le)
  intro n
  let s : Set B := {b | ε ≤ ‖f n b - 0‖}
  change μ (F ⁻¹' s) ≤ ν s
  calc
    μ (F ⁻¹' s) ≤ μ (F ⁻¹' toMeasurable ν s) := measure_mono (preimage_mono (subset_toMeasurable ν s))
    _ = ν (toMeasurable ν s) := hF.measure_preimage (measurableSet_toMeasurable ν s).nullMeasurableSet
    _ = ν s := measure_toMeasurable s

theorem tendstoInMeasure_zero_add_real {I Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {l : Filter I} {f g : I → Ω → ℝ}
    (hf : TendstoInMeasure μ f l (fun _ => 0)) (hg : TendstoInMeasure μ g l (fun _ => 0)) :
    TendstoInMeasure μ (fun i ω => f i ω + g i ω) l (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  simp only [sub_zero, Real.norm_eq_abs] at hf hg ⊢
  intro ε hε
  have hε₂ : 0 < ε / 2 := by linarith
  have ht := (hf (ε/2) hε₂).add (hg (ε/2) hε₂)
  rw [add_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
  intro i
  refine (measure_mono (t := {ω | ε/2 ≤ |f i ω|} ∪ {ω | ε/2 ≤ |g i ω|}) ?_).trans
    (measure_union_le _ _)
  intro ω hω
  by_contra hBad
  change ¬ (ε/2 ≤ |f i ω| ∨ ε/2 ≤ |g i ω|) at hBad
  have h1 := lt_of_not_ge (fun h => hBad (Or.inl h))
  have h2 := lt_of_not_ge (fun h => hBad (Or.inr h))
  have hTri := abs_add_le (f i ω) (g i ω)
  change ε ≤ |f i ω + g i ω| at hω
  linarith

theorem tendstoInMeasure_zero_of_abs_eventually_le {I Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {l : Filter I} {f g : I → Ω → ℝ}
    (hg : TendstoInMeasure μ g l (fun _ => 0))
    (hle : ∀ᶠ i in l, ∀ᵐ ω ∂μ, |f i ω| ≤ |g i ω|) :
    TendstoInMeasure μ f l (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm] at hg ⊢
  simp only [sub_zero, Real.norm_eq_abs] at hg ⊢
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hg ε hε)
    (Eventually.of_forall fun _ => zero_le)
  exact hle.mono fun i hi => measure_mono_ae (hi.mono fun _ hω h => h.trans hω)

end SineBetaMom

end
