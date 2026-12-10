module

public import CollisionNoncollision.RationalMarkovPast
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Deterministic Markov identities for every event in the exact rational past. -/
@[expose] public section
namespace CollisionNoncollision
open MeasureTheory ProbabilityTheory Set Function Filter
open scoped Classical ProbabilityTheory ENNReal NNReal
noncomputable section
variable {E : Type*} [MeasurableSpace E]

def rationalPastCylinderSets (r : ℚ≥0) : Set (Set (ℚ≥0 → E)) :=
  {A | ∃ B ∈ measurableCylinders (fun _ : Iic r => E), rationalPastMap r ⁻¹' B = A}

theorem isPiSystem_rationalPastCylinderSets (r : ℚ≥0) :
    IsPiSystem (rationalPastCylinderSets (E := E) r) :=
  isPiSystem_measurableCylinders.comap (rationalPastMap r)

theorem rationalPastFiltration_eq_generateFrom (r : ℚ≥0) :
    rationalPastFiltration (E := E) r = MeasurableSpace.generateFrom (rationalPastCylinderSets r) := by
  unfold rationalPastFiltration
  rw [← generateFrom_measurableCylinders, MeasurableSpace.comap_generateFrom]
  rfl

variable [StandardBorelSpace E] [Nonempty E]

/-- Unit-bounded nonnegative tests obey exact deterministic restart on every
past-measurable event, at every initial state. -/
theorem lintegral_rationalMarkovKernel_past_unit (K : ℚ≥0 → Kernel E E)
    [∀ t, IsMarkovKernel (K t)] (hK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s)
    (r : ℚ≥0) {s : ℚ≥0} (hs : 0 < s) (x : E) {f : E → ℝ≥0∞}
    (hf : Measurable f) (hf1 : ∀ y, f y ≤ 1) {A : Set (ℚ≥0 → E)}
    (hA : MeasurableSet[rationalPastFiltration r] A) :
    (∫⁻ ω in A, f (ω (r + s)) ∂rationalMarkovKernel K hK x) =
      ∫⁻ ω in A, (∫⁻ y, f y ∂K s (ω r)) ∂rationalMarkovKernel K hK x := by
  let P := rationalMarkovKernel K hK x
  let F (ω : ℚ≥0 → E) := f (ω (r + s))
  let G (ω : ℚ≥0 → E) := ∫⁻ y, f y ∂K s (ω r)
  have hF : Measurable F := hf.comp (measurable_pi_apply _)
  have hG : Measurable G := hf.lintegral_kernel.comp (measurable_pi_apply r)
  have hF1 (ω : ℚ≥0 → E) : F ω ≤ 1 := hf1 _
  have hG1 (ω : ℚ≥0 → E) : G ω ≤ 1 := by
    calc
      _ ≤ ∫⁻ _ : E, (1 : ℝ≥0∞) ∂K s (ω r) := lintegral_mono hf1
      _ = 1 := by simp
  have hGfinite (B : Set (ℚ≥0 → E)) : (∫⁻ ω in B, G ω ∂P) ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    calc
      _ ≤ ∫⁻ _ : ℚ≥0 → E, (1 : ℝ≥0∞) ∂P :=
        (lintegral_mono' Measure.restrict_le_self le_rfl).trans (lintegral_mono hG1)
      _ = 1 := by simp [P]
  have hUniv : (∫⁻ ω, F ω ∂P) = ∫⁻ ω, G ω ∂P := by
    have hh := lintegral_rationalMarkovKernel_finite_past K hK r hs x (∅ : Finset (Iic r))
      (F := fun _ => 1) measurable_const hf
    simpa only [one_mul] using hh
  change (∫⁻ ω in A, F ω ∂P) = ∫⁻ ω in A, G ω ∂P
  refine MeasurableSpace.induction_on_inter (m := rationalPastFiltration (E := E) r)
    (C := fun B _ => (∫⁻ ω in B, F ω ∂P) = ∫⁻ ω in B, G ω ∂P)
    (rationalPastFiltration_eq_generateFrom r) (isPiSystem_rationalPastCylinderSets r)
    ?_ ?_ ?_ ?_ A hA
  · simp
  · intro B hB
    obtain ⟨C, hC, rfl⟩ := hB
    obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders C).mp hC
    have hBglobal : MeasurableSet (rationalPastMap (E := E) r ⁻¹' cylinder I S) :=
      (measurable_rationalPastMap r) hS.cylinder
    rw [← lintegral_indicator hBglobal, ← lintegral_indicator hBglobal]
    have hh := lintegral_rationalMarkovKernel_finite_past K hK r hs x I
      (F := S.indicator 1) (measurable_const.indicator hS) hf
    convert hh using 1 <;> apply lintegral_congr <;> intro ω
    · by_cases hω : (fun i : I => ω i.val.val) ∈ S
      · rw [indicator_of_mem (show ω ∈ rationalPastMap r ⁻¹' cylinder I S from hω), indicator_of_mem hω]
        exact (one_mul _).symm
      · rw [indicator_of_notMem (show ω ∉ rationalPastMap r ⁻¹' cylinder I S from hω), indicator_of_notMem hω, zero_mul]
    · by_cases hω : (fun i : I => ω i.val.val) ∈ S
      · rw [indicator_of_mem (show ω ∈ rationalPastMap r ⁻¹' cylinder I S from hω), indicator_of_mem hω]
        exact (one_mul _).symm
      · rw [indicator_of_notMem (show ω ∉ rationalPastMap r ⁻¹' cylinder I S from hω), indicator_of_notMem hω, zero_mul]
  · intro B hB ih
    have hBm := rationalPastFiltration_le r B hB
    apply (ENNReal.add_right_inj (hGfinite B)).mp
    calc
      _ = ∫⁻ ω, F ω ∂P := by rw [← ih]; exact lintegral_add_compl F hBm
      _ = ∫⁻ ω, G ω ∂P := hUniv
      _ = _ := (lintegral_add_compl G hBm).symm
  · intro B hd hB ih
    have hBm (n : ℕ) : MeasurableSet (B n) := rationalPastFiltration_le r (B n) (hB n)
    rw [lintegral_iUnion hBm hd, lintegral_iUnion hBm hd]
    exact tsum_congr ih

/-- Exact deterministic Markov identity for arbitrary nonnegative measurable tests,
with no boundedness or integrability hypothesis. -/
theorem lintegral_rationalMarkovKernel_past_pos (K : ℚ≥0 → Kernel E E)
    [∀ t, IsMarkovKernel (K t)] (hK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s)
    (r : ℚ≥0) {s : ℚ≥0} (hs : 0 < s) (x : E) {f : E → ℝ≥0∞}
    (hf : Measurable f) {A : Set (ℚ≥0 → E)}
    (hA : MeasurableSet[rationalPastFiltration r] A) :
    (∫⁻ ω in A, f (ω (r + s)) ∂rationalMarkovKernel K hK x) =
      ∫⁻ ω in A, (∫⁻ y, f y ∂K s (ω r)) ∂rationalMarkovKernel K hK x := by
  refine Measurable.ennreal_induction
    (motive := fun f => (∫⁻ ω in A, f (ω (r + s)) ∂rationalMarkovKernel K hK x) =
      ∫⁻ ω in A, (∫⁻ y, f y ∂K s (ω r)) ∂rationalMarkovKernel K hK x) ?_ ?_ ?_ hf
  · intro c B hB
    let g : E → ℝ≥0∞ := B.indicator 1
    have hgm : Measurable g := measurable_const.indicator hB
    have hg1 (y : E) : g y ≤ 1 := by
      by_cases hy : y ∈ B <;> simp [g, hy]
    have hh := lintegral_rationalMarkovKernel_past_unit K hK r hs x hgm hg1 hA
    have heq : B.indicator (fun _ => c) = (fun y => c * g y) := by
      funext y
      by_cases hy : y ∈ B <;> simp [g, hy]
    rw [heq]
    simp_rw [lintegral_const_mul c hgm]
    have hMF : Measurable (fun ω : ℚ≥0 → E => g (ω (r + s))) := hgm.comp (measurable_pi_apply _)
    have hMG : Measurable (fun ω : ℚ≥0 → E => ∫⁻ y, g y ∂K s (ω r)) :=
      hgm.lintegral_kernel.comp (measurable_pi_apply r)
    rw [lintegral_const_mul c hMF, lintegral_const_mul c hMG, hh]
  · intro f g _ hfm hgm ihf ihg
    have hMF : Measurable (fun ω : ℚ≥0 → E => f (ω (r + s))) := hfm.comp (measurable_pi_apply _)
    have hMG : Measurable (fun ω : ℚ≥0 → E => ∫⁻ y, f y ∂K s (ω r)) :=
      hfm.lintegral_kernel.comp (measurable_pi_apply r)
    change (∫⁻ ω in A, f (ω (r + s)) + g (ω (r + s)) ∂rationalMarkovKernel K hK x) =
      ∫⁻ ω in A, (∫⁻ y, f y + g y ∂K s (ω r)) ∂rationalMarkovKernel K hK x
    have hInner (ω : ℚ≥0 → E) : (∫⁻ y, f y + g y ∂K s (ω r)) =
      (∫⁻ y, f y ∂K s (ω r)) + ∫⁻ y, g y ∂K s (ω r) := lintegral_add_left hfm g
    simp_rw [hInner]
    rw [lintegral_add_left hMF, lintegral_add_left hMG, ihf, ihg]
  · intro f hfm hm ih
    change (∫⁻ ω in A, (⨆ n, f n (ω (r + s))) ∂rationalMarkovKernel K hK x) =
      ∫⁻ ω in A, (∫⁻ y, (⨆ n, f n y) ∂K s (ω r)) ∂rationalMarkovKernel K hK x
    have hInner (ω : ℚ≥0 → E) : (∫⁻ y, (⨆ n, f n y) ∂K s (ω r)) =
        ⨆ n, ∫⁻ y, f n y ∂K s (ω r) := lintegral_iSup hfm hm
    simp_rw [hInner]
    have hMF (n : ℕ) : Measurable (fun ω : ℚ≥0 → E => f n (ω (r + s))) :=
      (hfm n).comp (measurable_pi_apply _)
    have hMG (n : ℕ) : Measurable (fun ω : ℚ≥0 → E => ∫⁻ y, f n y ∂K s (ω r)) :=
      (hfm n).lintegral_kernel.comp (measurable_pi_apply r)
    rw [lintegral_iSup hMF (fun n m hnm ω => hm hnm (ω (r + s))),
      lintegral_iSup hMG (fun n m hnm ω => lintegral_mono (hm hnm))]
    exact iSup_congr ih

/-- Including increment zero requires the actual zero-time identity kernel. -/
theorem lintegral_rationalMarkovKernel_past (K : ℚ≥0 → Kernel E E)
    [∀ t, IsMarkovKernel (K t)] (hK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s)
    (h0 : K 0 = Kernel.id) (r s : ℚ≥0) (x : E) {f : E → ℝ≥0∞}
    (hf : Measurable f) {A : Set (ℚ≥0 → E)}
    (hA : MeasurableSet[rationalPastFiltration r] A) :
    (∫⁻ ω in A, f (ω (r + s)) ∂rationalMarkovKernel K hK x) =
      ∫⁻ ω in A, (∫⁻ y, f y ∂K s (ω r)) ∂rationalMarkovKernel K hK x := by
  rcases eq_or_lt_of_le (show (0 : ℚ≥0) ≤ s from zero_le) with hs | hs
  · subst s
    simp only [add_zero, h0, Kernel.id_apply, lintegral_dirac]
  · exact lintegral_rationalMarkovKernel_past_pos K hK r hs x hf hA

/-- Bounded nonnegative real adapter for the exact rational past identity. -/
theorem integral_rationalMarkovKernel_past_of_mem_Icc (K : ℚ≥0 → Kernel E E)
    [∀ t, IsMarkovKernel (K t)] (hK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s)
    (h0 : K 0 = Kernel.id) (r s : ℚ≥0) (x : E) {f : E → ℝ} (hf : Measurable f)
    {C : ℝ} (hfb : ∀ y, f y ∈ Icc (0 : ℝ) C) {A : Set (ℚ≥0 → E)}
    (hA : MeasurableSet[rationalPastFiltration r] A) :
    (∫ ω in A, f (ω (r + s)) ∂rationalMarkovKernel K hK x) =
      ∫ ω in A, (∫ y, f y ∂K s (ω r)) ∂rationalMarkovKernel K hK x := by
  have hC : 0 ≤ C := (hfb x).1.trans (hfb x).2
  have hInt (z : E) : Integrable f (K s z) :=
    Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hfb y).1]
      exact (hfb y).2)
  have hInner (z : E) : ENNReal.ofReal (∫ y, f y ∂K s z) = ∫⁻ y, ENNReal.ofReal (f y) ∂K s z :=
    ofReal_integral_eq_lintegral_ofReal (hInt z) (Eventually.of_forall fun y => (hfb y).1)
  have h := lintegral_rationalMarkovKernel_past K hK h0 r s x hf.ennreal_ofReal hA
  simp_rw [← hInner] at h
  have hGm : Measurable (fun z => ∫ y, f y ∂K s z) := hf.stronglyMeasurable.integral_kernel.measurable
  have hLeft : (∫ ω in A, f (ω (r + s)) ∂rationalMarkovKernel K hK x) =
      (∫⁻ ω in A, ENNReal.ofReal (f (ω (r + s))) ∂rationalMarkovKernel K hK x).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω => (hfb (ω (r + s))).1)
      ((hf.comp (measurable_pi_apply _)).aestronglyMeasurable)
  have hRight : (∫ ω in A, (∫ y, f y ∂K s (ω r)) ∂rationalMarkovKernel K hK x) =
      (∫⁻ ω in A, ENNReal.ofReal (∫ y, f y ∂K s (ω r)) ∂rationalMarkovKernel K hK x).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω => integral_nonneg (fun y => (hfb y).1))
      ((hGm.comp (measurable_pi_apply r)).aestronglyMeasurable)
  exact hLeft.trans ((congrArg ENNReal.toReal h).trans hRight.symm)

end
end CollisionNoncollision
