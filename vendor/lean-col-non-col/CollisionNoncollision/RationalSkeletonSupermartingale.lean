module

public import CollisionNoncollision.RationalMarkovPastEvents
public import CollisionNoncollision.RationalFormTransition
public import CollisionNoncollision.RationalSupermartingale

/-! Actual discounted observables on the exact rational Markov skeleton. -/

@[expose] public section
namespace CollisionNoncollision
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section

def rationalSkeletonFiltration (E : Type*) [MeasurableSpace E] :
    Filtration ℚ≥0 (inferInstance : MeasurableSpace (ℚ≥0 → E)) :=
  ⟨rationalPastFiltration, rationalPastFiltration_mono, rationalPastFiltration_le⟩

theorem measurable_rationalPast_coordinate {E : Type*} [MeasurableSpace E] (r : ℚ≥0) :
    @Measurable (ℚ≥0 → E) E (rationalPastFiltration r) _ (fun ω => ω r) :=
  (measurable_pi_apply (⟨r, by simp⟩ : Iic r)).comp (comap_measurable (rationalPastMap r))

def discountedSkeletonObservable {E : Type*} (a : ℝ) (e : E → ℝ)
    (q : ℚ≥0) (ω : ℚ≥0 → E) : ℝ := Real.exp (-a * (q : ℝ)) * e (ω q)

theorem integral_kernel_mem_Icc {E : Type*} [MeasurableSpace E] {ν : Measure E}
    [IsProbabilityMeasure ν] {e : E → ℝ} (hem : Measurable e) {C : ℝ}
    (he01 : ∀ x, e x ∈ Icc (0 : ℝ) C) : (∫ x, e x ∂ν) ∈ Icc (0 : ℝ) C := by
  have hi : Integrable e ν := Integrable.of_bound hem.aestronglyMeasurable C
    (Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (he01 x).1] using (he01 x).2)
  refine ⟨integral_nonneg fun x => (he01 x).1, ?_⟩
  calc
    _ ≤ ∫ _ : E, C ∂ν := integral_mono hi (integrable_const _) (fun x => (he01 x).2)
    _ = C := by simp

theorem supermartingale_discounted_rationalSkeleton_of_ae_excessive
    {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (K : ℚ≥0 → Kernel E E) [∀ q, IsMarkovKernel (K q)]
    (hCK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s) (h0 : K 0 = Kernel.id)
    (x : E) (a : ℝ) {e : E → ℝ} (hem : Measurable e) {C : ℝ}
    (he01 : ∀ x, e x ∈ Icc (0 : ℝ) C)
    (hEx : ∀ r s : ℚ≥0, ∀ᵐ ω ∂rationalMarkovKernel K hCK x,
      Real.exp (-a * (s : ℝ)) * (∫ y, e y ∂K s (ω r)) ≤ e (ω r)) :
    Supermartingale (discountedSkeletonObservable a e) (rationalSkeletonFiltration E)
      (rationalMarkovKernel K hCK x) := by
  let L := rationalMarkovKernel K hCK x
  let Y := discountedSkeletonObservable a e
  have hMeas (q : ℚ≥0) : @Measurable (ℚ≥0 → E) ℝ (rationalPastFiltration q) _ (Y q) :=
    measurable_const.mul (hem.comp (measurable_rationalPast_coordinate q))
  have hInt (q : ℚ≥0) : Integrable (Y q) L := by
    apply Integrable.of_bound ((hMeas q).mono (rationalPastFiltration_le q) le_rfl).aestronglyMeasurable
      (Real.exp (-a * (q : ℝ)) * C)
    exact Eventually.of_forall fun ω => by
      change ‖Real.exp (-a * (q : ℝ)) * e (ω q)‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (he01 (ω q)).1]
      exact mul_le_mul_of_nonneg_left (he01 (ω q)).2 (Real.exp_pos _).le
  have hSet (r t : ℚ≥0) (hrt : r ≤ t) (A : Set (ℚ≥0 → E))
      (hA : MeasurableSet[rationalPastFiltration r] A) :
      (∫ ω in A, Y t ω ∂L) ≤ ∫ ω in A, Y r ω ∂L := by
    let s := t - r
    have hts : t = r + s := (add_tsub_cancel_of_le hrt).symm
    have hMarkov := integral_rationalMarkovKernel_past_of_mem_Icc K hCK h0 r s x hem he01 hA
    have hInner (z : E) : (∫ y, e y ∂K s z) ∈ Icc (0 : ℝ) C := integral_kernel_mem_Icc hem he01
    have hInnerM : Measurable (fun ω : ℚ≥0 → E => ∫ y, e y ∂K s (ω r)) :=
      hem.stronglyMeasurable.integral_kernel.measurable.comp (measurable_pi_apply r)
    have hInnerI : Integrable (fun ω : ℚ≥0 → E => ∫ y, e y ∂K s (ω r)) L :=
      Integrable.of_bound hInnerM.aestronglyMeasurable C (Eventually.of_forall fun ω => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hInner _).1] using (hInner _).2)
    have hIneq : (fun ω => Real.exp (-a * (t : ℝ)) * (∫ y, e y ∂K s (ω r))) ≤ᵐ[L] Y r := by
      filter_upwards [hEx r s] with ω hω
      have hExp : Real.exp (-a * (t : ℝ)) = Real.exp (-a * (r : ℝ)) * Real.exp (-a * (s : ℝ)) := by
        rw [hts, NNRat.cast_add, ← Real.exp_add]
        congr 1
        ring
      change Real.exp (-a * (t : ℝ)) * _ ≤ Real.exp (-a * (r : ℝ)) * e (ω r)
      rw [hExp, mul_assoc]
      exact mul_le_mul_of_nonneg_left hω (Real.exp_pos _).le
    calc
      _ = Real.exp (-a * (t : ℝ)) * ∫ ω in A, e (ω t) ∂L := integral_const_mul _ _
      _ = Real.exp (-a * (t : ℝ)) * ∫ ω in A, (∫ y, e y ∂K s (ω r)) ∂L := by
        rw [hts]
        exact congrArg (Real.exp (-a * ((r + s : ℚ≥0) : ℝ)) * ·) hMarkov
      _ = ∫ ω in A, Real.exp (-a * (t : ℝ)) * (∫ y, e y ∂K s (ω r)) ∂L := (integral_const_mul _ _).symm
      _ ≤ _ := integral_mono_ae (hInnerI.const_mul _).integrableOn (hInt r).integrableOn
        (ae_restrict_of_ae hIneq)
  have hNeg : Submartingale (-Y) (rationalSkeletonFiltration E) L :=
    submartingale_of_setIntegral_le (fun q => (hMeas q).stronglyMeasurable.neg) (fun q => (hInt q).neg)
      (fun r t hrt A hA => by
        change (∫ ω in A, -(Y r ω) ∂L) ≤ ∫ ω in A, -(Y t ω) ∂L
        simpa only [integral_neg, neg_le_neg_iff] using hSet r t hrt A hA)
  simpa only [neg_neg] using hNeg.neg

end
end CollisionNoncollision
end
