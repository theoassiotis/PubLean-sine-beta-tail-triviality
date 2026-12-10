module

public import CollisionNoncollision.ExceptionalCapacity
public import CollisionNoncollision.CompactNest
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

                                                                           
                                                                            

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology

noncomputable section

/-- The outer-capacity upper bound for an actual closed-domain admissible test. -/
theorem capacity_le_closed_test {μ : Law} {A O : Set Configuration} {f : Configuration → ℝ}
    (hO : IsOpen O) (hA : A ⊆ O) (hf : ClosedDomain μ f)
    (hadm : ∀ᵐ θ ∂(μ : Measure Configuration).restrict O, 1 ≤ f θ) :
    capacity μ A ≤ formNormSq μ f :=
  (iInf_le_of_le O (iInf_le_of_le ⟨hO, hA⟩ le_rfl)).trans
    (iInf_le_of_le f (iInf_le_of_le ⟨hf, hadm⟩ le_rfl))

/-- Every set outside an actual form nest has outer 1-capacity zero.
No closability assumption is required for this direction. -/
theorem FormExceptional.capacity_eq_zero {μ : Law} {A : Set Configuration}
    (hA : FormExceptional μ A) : capacity μ A = 0 := by
  obtain ⟨F, hF, hAF⟩ := hA
  by_contra hne
  have hpos : 0 < capacity μ A := pos_iff_ne_zero.mpr hne
  obtain ⟨g, ⟨n, hgn⟩, hgd, hcost⟩ := hF.2.2 (fun _ => 1) (closedDomain_const μ 1)
    (capacity μ A) hpos
  have hO : IsOpen (F n)ᶜ := (hF.2.1 n).isOpen_compl
  have hsub : A ⊆ (F n)ᶜ := fun θ hθ hθF => hAF hθ (mem_iUnion.mpr ⟨n, hθF⟩)
  have hadm : ∀ᵐ θ ∂(μ : Measure Configuration).restrict (F n)ᶜ,
      1 ≤ ((fun _ : Configuration => (1 : ℝ)) - g) θ := by
    apply (ae_restrict_iff' hO.measurableSet).mpr
    filter_upwards [hgn] with θ hθ hθF
    change 1 ≤ 1 - g θ
    rw [hθ hθF]
    norm_num
  have hdiff : ClosedDomain μ ((fun _ : Configuration => (1 : ℝ)) - g) :=
    (closedDomain_const μ 1).sub hgd
  exact (lt_irrefl (capacity μ A)) ((capacity_le_closed_test hO hsub hdiff hadm).trans_lt hcost)

                                                                              
theorem IsNest.capacity_compl_iUnion_eq_zero {μ : Law} {F : ℕ → Set Configuration}
    (hF : IsNest μ F) : capacity μ (⋃ n, F n)ᶜ = 0 :=
  (show FormExceptional μ (⋃ n, F n)ᶜ from ⟨F, hF, Subset.rfl⟩).capacity_eq_zero

/-- Form-exceptional sets are also null under the reference law. -/
theorem FormExceptional.measure_eq_zero {μ : Law} {A : Set Configuration}
    (hA : FormExceptional μ A) : (μ : Measure Configuration) A = 0 :=
  le_antisymm ((measure_le_capacity μ A).trans_eq hA.capacity_eq_zero) bot_le

/-- A nest covers capacity-quasi-every configuration. -/
theorem IsNest.quasiEverywhere_mem_iUnion {μ : Law} {F : ℕ → Set Configuration}
    (hF : IsNest μ F) : QuasiEverywhere μ (fun θ => θ ∈ ⋃ n, F n) :=
  hF.capacity_compl_iUnion_eq_zero


/-- A capacity-null set admits an increasing closed exhaustion avoiding it,
whose open complements have capacity tending to zero. The additional
form-density assertion needed to make this an `IsNest` is separate. -/
theorem exists_closed_capacity_exhaustion {μ : Law} (hclos : Closable μ)
    {A : Set Configuration} (hA : capacity μ A = 0) :
    ∃ F : ℕ → Set Configuration, Monotone F ∧ (∀ n, IsClosed (F n)) ∧
      A ⊆ (⋃ n, F n)ᶜ ∧ Tendsto (fun n => capacity μ (F n)ᶜ) atTop (𝓝 0) := by
  choose O u hO hsub hdom h01 hadm hcost using fun n : ℕ =>
    exists_unitClip_test_of_capacity_eq_zero hclos hA
      (ENNReal.ofReal_pos.mpr (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))
  let F := accumulate (fun n => (O n)ᶜ)
  have hclosed : ∀ n, IsClosed (F n) := by
    intro n
    induction n with
    | zero => simpa [F, accumulate] using (hO 0).isClosed_compl
    | succ n ih =>
      rw [show F (n + 1) = F n ∪ (O (n + 1))ᶜ from accumulate_succ _ n]
      exact ih.union (hO (n + 1)).isClosed_compl
  refine ⟨F, monotone_accumulate, hclosed, ?_, ?_⟩
  · intro θ hθ hθF
    obtain ⟨n, hn⟩ := mem_iUnion.mp hθF
    obtain ⟨j, _, hj⟩ := mem_accumulate.mp hn
    exact hj (hsub j hθ)
  · have hbound (n : ℕ) : capacity μ (F n)ᶜ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      have hFn : (F n)ᶜ ⊆ O n := by
        intro θ hθ
        by_contra hn
        exact hθ (subset_accumulate hn)
      exact (capacity_le_closed_test (hO n) hFn (hdom n) (hadm n)).trans (hcost n).le
    have ht := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simp only [ENNReal.ofReal_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · exact Eventually.of_forall fun _ => bot_le
    · exact Eventually.of_forall hbound


/-- The smooth clipping approximants already take values in the unit interval. -/
theorem smoothClip_mem_Icc {ε : ℝ} (hε : 0 < ε) (x : ℝ) : smoothClip ε x ∈ Icc (0 : ℝ) 1 := by
  have hder (y : ℝ) : deriv (smoothPositive ε) y ∈ Icc (0 : ℝ) 1 := by
    have harg : 0 < y ^ 2 + ε ^ 2 := by positivity
    have hr : |y / Real.sqrt (y ^ 2 + ε ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr harg)]
      exact (div_le_one₀ (Real.sqrt_pos.mpr harg)).mpr (Real.abs_le_sqrt (by nlinarith [sq_nonneg ε]))
    rw [(hasDerivAt_smoothPositive hε y).deriv]
    exact ⟨by linarith [(abs_le.mp hr).1], by linarith [(abs_le.mp hr).2]⟩
  have hdiff := (contDiff_smoothPositive hε).differentiable (by simp)
  have hmono : Monotone (smoothPositive ε) := monotone_of_deriv_nonneg hdiff fun y => (hder y).1
  have hLip : LipschitzWith 1 (smoothPositive ε) := lipschitzWith_of_nnnorm_deriv_le hdiff fun y => by
    apply NNReal.coe_le_coe.mp
    simpa only [coe_nnnorm, Real.norm_eq_abs, NNReal.coe_one, abs_of_nonneg (hder y).1] using (hder y).2
  constructor
  · exact sub_nonneg.mpr (hmono (by linarith : x - 1 ≤ x))
  · have hh := hLip.norm_sub_le x (x - 1)
    have hh' : |smoothClip ε x| ≤ 1 := by simpa [smoothClip] using hh
    exact (le_abs_self _).trans hh'


private theorem mass_eq_norm {μ : Law} {f : Configuration → ℝ}
    (hf : MemLp f 2 (μ : Measure Configuration)) :
    l2DistanceSq μ f 0 = ENNReal.ofReal (‖hf.toLp f‖ ^ 2) := by
  simp only [l2DistanceSq, Pi.zero_apply, sub_zero]
  rw [← Lp.edist_toLp_zero f hf, edist_dist, dist_zero_right,
    ← ENNReal.ofReal_pow (norm_nonneg _)]

private theorem mass_tendsto_of_approximates {μ : Law} (u : ℕ → Core μ)
    {f : Configuration → ℝ} (hf : MemLp f 2 (μ : Measure Configuration))
    (hu : ApproximatesL2 μ u f) :
    Tendsto (fun n => l2DistanceSq μ (u n).val 0) atTop (𝓝 (l2DistanceSq μ f 0)) := by
  let v : ℕ → EnergyCore μ := fun n => EnergyCore.ofCore (u n)
  have hLp := (approximatesL2_iff_coreToL2_tendsto v hf).mp hu
  have ht := ENNReal.tendsto_ofReal ((hLp.norm).pow (2 : ℕ))
  have hnorm (n : ℕ) : ENNReal.ofReal (‖coreToL2 μ (v n)‖ ^ 2) = l2DistanceSq μ (u n).val 0 := by
    change ENNReal.ofReal (‖(u n).property.2.1.toLp (u n).val‖ ^ 2) = _
    exact (mass_eq_norm (u n).property.2.1).symm
  simpa only [hnorm, mass_eq_norm hf] using ht

private theorem l2DistanceSq_mul_zero_le {μ : Law} {f g : Configuration → ℝ}
    (hf : AEStronglyMeasurable f (μ : Measure Configuration))
    (hg : AEStronglyMeasurable g (μ : Measure Configuration)) {M : ℝ}
    (hM : ∀ θ, |f θ| ≤ M) :
    l2DistanceSq μ (f * g) 0 ≤ ENNReal.ofReal (M ^ 2) * l2DistanceSq μ g 0 := by
  rw [l2DistanceSq_zero_eq_lintegral μ (hf.mul hg),
    l2DistanceSq_zero_eq_lintegral μ hg, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro θ
  simp only [Pi.mul_apply, Real.enorm_eq_ofReal_abs, abs_mul,
    ENNReal.ofReal_mul (abs_nonneg (f θ)), mul_pow]
  apply mul_le_mul' _ le_rfl
  rw [← ENNReal.ofReal_pow (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hM θ) 2)

private theorem ApproximatesL2.mul_core {μ : Law} {f : Configuration → ℝ} (hf : IsCore μ f)
    {u : ℕ → Core μ} {g : Configuration → ℝ} (hg : MemLp g 2 (μ : Measure Configuration))
    (hu : ApproximatesL2 μ u g) :
    ApproximatesL2 μ (fun n => ⟨f * (u n).val, hf.mul (u n).property⟩) (f * g) := by
  obtain ⟨M, hM⟩ := hf.1.2.1
  have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (M ^ 2)) hu (Or.inr ENNReal.ofReal_ne_top)
  simp only [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => bot_le
  · apply Eventually.of_forall
    intro n
    have heq : l2DistanceSq μ (f * (u n).val) (f * g) =
        l2DistanceSq μ (f * ((u n).val - g)) 0 := by
      unfold l2DistanceSq
      congr 2
      funext θ
      change f θ * (u n).val θ - f θ * g θ = f θ * ((u n).val θ - g θ) - 0
      ring
    rw [heq]
    have hh := l2DistanceSq_mul_zero_le (measurable_of_isLocal hf.1.1).aestronglyMeasurable
      ((u n).property.2.1.aestronglyMeasurable.sub hg.aestronglyMeasurable) hM
    simpa only [l2DistanceSq, Pi.zero_apply, Pi.sub_apply, sub_zero] using hh

private theorem preEnergy_mul_unit_core_le {μ : Law} {f u : Configuration → ℝ}
    (hf : IsCore μ f) (hu : IsCore μ u) (hu01 : ∀ θ, u θ ∈ Icc (0 : ℝ) 1)
    {M : ℝ} (hM : ∀ θ, |f θ| ≤ M) (R : ℕ) :
    preEnergy μ (f * u) ≤ 2 * (ENNReal.ofReal (M ^ 2) * preEnergy μ u +
      (R : ℝ≥0∞) * l2DistanceSq μ u 0 +
      ∫⁻ θ, highEnergyPart (squareField f) R θ ∂(μ : Measure Configuration)) := by
  have hA : (∫⁻ θ, ENNReal.ofReal (f θ ^ 2) * squareField u θ ∂(μ : Measure Configuration)) ≤
      ENNReal.ofReal (M ^ 2) * preEnergy μ u := by
    refine (lintegral_mono (g := fun θ => ENNReal.ofReal (M ^ 2) * squareField u θ) fun θ => ?_).trans_eq ?_
    · apply mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hM θ) 2
    · exact lintegral_const_mul _ (measurable_squareField hu.1)
  have hB := weighted_lintegral_le_of_l2 (μ := μ) (squareField f) (measurable_of_isLocal hu.1.1) hu01 R
  exact (preEnergy_mul_le_weighted hf.1 hu.1).trans
    ((mul_le_mul' le_rfl (add_le_add hA hB)).trans_eq (by rw [add_assoc]))


private theorem exists_mul_unit_witness {μ : Law} {f g : Configuration → ℝ}
    (hf : IsCore μ f) {e : ℝ≥0∞} (hg : HasClosedEnergy μ g e)
    (hg01 : ∀ θ, g θ ∈ Icc (0 : ℝ) 1) {M : ℝ} (hM : ∀ θ, |f θ| ≤ M)
    (R : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d ≤ 2 * (ENNReal.ofReal (M ^ 2) * (e + ENNReal.ofReal δ) +
      (R : ℝ≥0∞) * (l2DistanceSq μ g 0 + ENNReal.ofReal δ) +
      ∫⁻ θ, highEnergyPart (squareField f) R θ ∂(μ : Measure Configuration)),
      HasClosedEnergy μ (f * g) d := by
  obtain ⟨hgLp, hefin, u, huf, _, hE⟩ := hg
  let w := smoothClipCore μ u
  have hclip : unitClip ∘ g = g := by funext θ; exact unitClip_of_mem_Icc (hg01 θ)
  have hw : ApproximatesL2 μ w g := by simpa only [hclip] using huf.smoothClipCore hgLp
  have hwMass := mass_tendsto_of_approximates w hgLp hw
  have hLfin : l2DistanceSq μ g 0 < ⊤ := by rw [mass_eq_norm hgLp]; exact ENNReal.ofReal_lt_top
  have hEevent : ∀ᶠ n in atTop, preEnergy μ (u n).val < e + ENNReal.ofReal δ := hE (Iio_mem_nhds (ENNReal.lt_add_right hefin.ne (ENNReal.ofReal_pos.mpr hδ).ne'))
  have hLevent : ∀ᶠ n in atTop, l2DistanceSq μ (w n).val 0 < l2DistanceSq μ g 0 + ENNReal.ofReal δ := hwMass (Iio_mem_nhds (ENNReal.lt_add_right hLfin.ne (ENNReal.ofReal_pos.mpr hδ).ne'))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hEevent.and hLevent)
  let z : ℕ → Core μ := fun n =>
    ⟨f * (w (n + N)).val, hf.mul (w (n + N)).property⟩
  have hprodLp : MemLp (f * g) 2 (μ : Measure Configuration) :=
    hgLp.of_le_mul ((measurable_of_isLocal hf.1.1).aestronglyMeasurable.mul hgLp.aestronglyMeasurable)
      (Eventually.of_forall fun θ => by
        change |f θ * g θ| ≤ M * |g θ|
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hM θ) (abs_nonneg _))
  have hz : ApproximatesL2 μ z (f * g) :=
    ApproximatesL2.mul_core hf hgLp (hw.comp (tendsto_add_atTop_nat N))
  have hTailFin : (∫⁻ θ, highEnergyPart (squareField f) R θ ∂(μ : Measure Configuration)) < ⊤ := by
    apply (lintegral_mono (g := squareField f) fun θ => ?_).trans_lt hf.2.2
    unfold highEnergyPart
    split <;> simp
  have hC : 2 * (ENNReal.ofReal (M ^ 2) * (e + ENNReal.ofReal δ) +
      (R : ℝ≥0∞) * (l2DistanceSq μ g 0 + ENNReal.ofReal δ) +
      ∫⁻ θ, highEnergyPart (squareField f) R θ ∂(μ : Measure Configuration)) ≠ ⊤ := by finiteness
  apply HasClosedEnergy.of_tendsto_of_bound hprodLp z hz hC
  intro n
  have hn := hN (n + N) (Nat.le_add_left N n)
  have hEb := (preEnergy_smoothClipCore_le μ u (n + N)).trans hn.1.le
  have hLb := hn.2.le
  have h01 : ∀ θ, (w (n + N)).val θ ∈ Icc (0 : ℝ) 1 :=
    fun θ => smoothClip_mem_Icc (by positivity) _
  exact (preEnergy_mul_unit_core_le hf (w (n + N)).property h01 hM R).trans
    (mul_le_mul' le_rfl (add_le_add (add_le_add (mul_le_mul' le_rfl hEb)
      (mul_le_mul' le_rfl hLb)) le_rfl))

/-- Multiplication of a core function by a unit-bounded closed-domain
function stays in the actual closed domain. -/
theorem ClosedDomain.mul_core_unit {μ : Law} {f g : Configuration → ℝ}
    (hg : ClosedDomain μ g) (hf : IsCore μ f) (hg01 : ∀ θ, g θ ∈ Icc (0 : ℝ) 1) :
    ClosedDomain μ (f * g) := by
  obtain ⟨e, he⟩ := hg
  obtain ⟨M, hM⟩ := hf.1.2.1
  obtain ⟨d, _, hd⟩ := exists_mul_unit_witness hf he hg01 hM 0 zero_lt_one
  exact ⟨d, hd⟩

/-- Closed-domain version of the bounded multiplier estimate, retaining the
high-energy tail needed for localization on sets of small capacity. -/
theorem closedEnergy_mul_core_unit_le {μ : Law} (hclos : Closable μ)
    {f g : Configuration → ℝ} (hf : IsCore μ f) (hg : ClosedDomain μ g)
    (hg01 : ∀ θ, g θ ∈ Icc (0 : ℝ) 1) {M : ℝ} (hM : ∀ θ, |f θ| ≤ M) (R : ℕ) :
    closedEnergy μ (f * g) ≤ 2 * (ENNReal.ofReal (M ^ 2) * closedEnergy μ g +
      (R : ℝ≥0∞) * l2DistanceSq μ g 0 +
      ∫⁻ θ, highEnergyPart (squareField f) R θ ∂(μ : Measure Configuration)) := by
  obtain ⟨e, he⟩ := hg
  have hbound (δ : ℝ) (hδ : 0 < δ) := exists_mul_unit_witness hf he hg01 hM R hδ
  have hbound' (δ : ℝ) (hδ : 0 < δ) :
      closedEnergy μ (f * g) ≤ 2 * (ENNReal.ofReal (M ^ 2) * (e + ENNReal.ofReal δ) +
        (R : ℝ≥0∞) * (l2DistanceSq μ g 0 + ENNReal.ofReal δ) +
        ∫⁻ θ, highEnergyPart (squareField f) R θ ∂(μ : Measure Configuration)) := by
    obtain ⟨d, hd, hde⟩ := hbound δ hδ
    rwa [closedEnergy_eq_of_hasClosedEnergy hclos hde]
  have htδ := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simp only [ENNReal.ofReal_zero] at htδ
  have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (M ^ 2))
    ((tendsto_const_nhds (x := e)).add htδ) (Or.inr ENNReal.ofReal_ne_top)
  have h2 := ENNReal.Tendsto.const_mul (a := (R : ℝ≥0∞))
    ((tendsto_const_nhds (x := l2DistanceSq μ g 0)).add htδ) (Or.inr (by finiteness))
  have ht := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞))
    ((h1.add h2).add (tendsto_const_nhds (x :=
      ∫⁻ θ, highEnergyPart (squareField f) R θ ∂(μ : Measure Configuration)))) (Or.inr (by norm_num))
  simp only [add_zero, ← closedEnergy_eq_of_hasClosedEnergy hclos he] at ht
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
  exact Eventually.of_forall fun n => by
    simpa only [closedEnergy_eq_of_hasClosedEnergy hclos he] using hbound' _ (by positivity :
      (0 : ℝ) < 1 / ((n : ℝ) + 1))


/-- Bounded closed tests with vanishing graph norm localize every core
function with vanishing graph-norm cost. -/
theorem formNormSq_mul_core_tendsto_zero {μ : Law} (hclos : Closable μ)
    {f : Configuration → ℝ} (hf : IsCore μ f) (u : ℕ → Configuration → ℝ)
    (hu : ∀ n, ClosedDomain μ (u n)) (hu01 : ∀ n θ, u n θ ∈ Icc (0 : ℝ) 1)
    (hcost : Tendsto (fun n => formNormSq μ (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => formNormSq μ (f * u n)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hf.1.2.1
  have hE : Tendsto (fun n => closedEnergy μ (u n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcost
    · exact Eventually.of_forall fun _ => bot_le
    · exact Eventually.of_forall fun _ => le_self_add
  have hL : Tendsto (fun n => l2DistanceSq μ (u n) 0) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcost
    · exact Eventually.of_forall fun _ => bot_le
    · exact Eventually.of_forall fun _ => le_add_self
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hε4 : 0 < ε / 4 := ENNReal.div_pos_iff.mpr ⟨hε.ne', by norm_num⟩
  obtain ⟨R, hR⟩ := exists_lintegral_highEnergyPart_lt (measurable_squareField hf.1) hf.2.2 hε4
  let T := ∫⁻ θ, highEnergyPart (squareField f) R θ ∂(μ : Measure Configuration)
  have hT : 2 * T < ε := by
    have hh := ENNReal.mul_lt_mul_left (a := (4 : ℝ≥0∞)) (by norm_num) (by norm_num) hR
    have hh' : 4 * T < ε := by
      simpa only [mul_comm, ENNReal.mul_div_cancel (by norm_num : (4 : ℝ≥0∞) ≠ 0)
        (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)] using hh
    exact (mul_le_mul_left (by norm_num : (2 : ℝ≥0∞) ≤ 4) T).trans_lt hh'
  have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (M ^ 2)) hE (Or.inr ENNReal.ofReal_ne_top)
  have h2 := ENNReal.Tendsto.const_mul (a := (R : ℝ≥0∞)) hL (Or.inr (by finiteness))
  have h3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (M ^ 2)) hL (Or.inr ENNReal.ofReal_ne_top)
  have ht := (ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞))
    ((h1.add h2).add (tendsto_const_nhds (x := T))) (Or.inr (by norm_num))).add h3
  simp only [mul_zero, zero_add, add_zero] at ht
  have hevent := ht (Iio_mem_nhds hT)
  filter_upwards [hevent] with n hn
  have hmul := closedEnergy_mul_core_unit_le hclos hf (hu n) (hu01 n) hM R
  have hmass := l2DistanceSq_mul_zero_le (measurable_of_isLocal hf.1.1).aestronglyMeasurable
    (hu n).choose_spec.1.aestronglyMeasurable hM
  exact ((add_le_add hmul hmass).trans hn.le : formNormSq μ (f * u n) ≤ ε)

/-- Bounded domain tests equal to one off closed sets exhibit a form
nest whenever their form-norm cost tends to zero. -/
theorem isNest_of_unit_form_tests {μ : Law} (hclos : Closable μ)
    {F : ℕ → Set Configuration} (hmono : Monotone F) (hclosed : ∀ n, IsClosed (F n))
    (u : ℕ → Configuration → ℝ) (hdom : ∀ n, ClosedDomain μ (u n))
    (h01 : ∀ n θ, u n θ ∈ Icc (0 : ℝ) 1)
    (hone : ∀ n, ∀ᵐ θ ∂(μ : Measure Configuration), θ ∉ F n → u n θ = 1)
    (hcost : Tendsto (fun n => formNormSq μ (u n)) atTop (𝓝 0)) : IsNest μ F := by
  refine ⟨hmono, hclosed, ?_⟩
  intro f hf ε hε
  have hε4 : 0 < ε / 4 := ENNReal.div_pos_iff.mpr ⟨hε.ne', by norm_num⟩
  obtain ⟨f₀, hf₀, hf₀d, hsmall⟩ := formDense_core hclos f hf (ε / 4) hε4
  have hmul := formNormSq_mul_core_tendsto_zero hclos hf₀ u hdom h01 hcost
  have hmulevent : ∀ᶠ n in atTop, formNormSq μ (f₀ * u n) < ε / 4 := hmul (Iio_mem_nhds hε4)
  obtain ⟨n, hn⟩ := hmulevent.exists
  let g := f₀ - f₀ * u n
  have hprod : ClosedDomain μ (f₀ * u n) := (hdom n).mul_core_unit hf₀ (h01 n)
  have hgd : ClosedDomain μ g := hf₀d.sub hprod
  have hsupp : ∀ᵐ θ ∂(μ : Measure Configuration), θ ∉ F n → g θ = 0 := by
    filter_upwards [hone n] with θ hθ hθF
    change f₀ θ - f₀ θ * u n θ = 0
    rw [hθ hθF, mul_one, sub_self]
  refine ⟨g, ⟨n, hsupp⟩, hgd, ?_⟩
  have heq : f - g = (f - f₀) + f₀ * u n := by funext θ; dsimp [g]; ring
  rw [heq]
  have hb := formNormSq_add_le hclos (hf.sub hf₀d) hprod
  have h1 := ENNReal.mul_lt_mul_left (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hsmall
  have h2 := ENNReal.mul_lt_mul_left (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hn
  have hstrict := ENNReal.add_lt_add h1 h2
  have halg : (ε / 4) * 2 + (ε / 4) * 2 = ε := by
    rw [← mul_add]
    norm_num only [show (2 : ℝ≥0∞) + 2 = 4 by norm_num]
    rw [mul_comm, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  rw [halg] at hstrict
  exact hb.trans_lt (by simpa only [mul_comm] using hstrict)

/-- A capacity-null set is exceptional for an actual form nest. The form
localization uses bounded closed-domain tests and the original Leibniz rule. -/
theorem formExceptional_of_capacity_eq_zero {μ : Law} (hclos : Closable μ)
    {A : Set Configuration} (hA : capacity μ A = 0) : FormExceptional μ A := by
  choose O u hO hsub hdom h01 hadm hcost using fun n : ℕ =>
    exists_unitClip_test_of_capacity_eq_zero hclos hA
      (ENNReal.ofReal_pos.mpr (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))
  have huCost : Tendsto (fun n => formNormSq μ (u n)) atTop (𝓝 0) := by
    have ht := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simp only [ENNReal.ofReal_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · exact Eventually.of_forall fun _ => bot_le
    · exact Eventually.of_forall fun n => (hcost n).le
  let F := accumulate (fun n => (O n)ᶜ)
  have hclosed : ∀ n, IsClosed (F n) := by
    intro n
    induction n with
    | zero => simpa [F, accumulate] using (hO 0).isClosed_compl
    | succ n ih =>
      rw [show F (n + 1) = F n ∪ (O (n + 1))ᶜ from accumulate_succ _ n]
      exact ih.union (hO (n + 1)).isClosed_compl
  refine ⟨F, isNest_of_unit_form_tests hclos monotone_accumulate hclosed u hdom h01 ?_ huCost, ?_⟩
  · intro n
    have hadm' := (ae_restrict_iff' (hO n).measurableSet).mp (hadm n)
    filter_upwards [hadm'] with θ hθ hθF
    have hθO : θ ∈ O n := by
      by_contra hh
      exact hθF (subset_accumulate hh)
    exact le_antisymm (h01 n θ).2 (hθ hθO)
  · intro θ hθ hθF
    obtain ⟨n, hn⟩ := mem_iUnion.mp hθF
    obtain ⟨j, _, hj⟩ := mem_accumulate.mp hn
    exact hj (hsub j hθ)

                                                                          
                                                                     
theorem formExceptional_iff_capacity_eq_zero {μ : Law} (hclos : Closable μ)
    (A : Set Configuration) : FormExceptional μ A ↔ capacity μ A = 0 :=
  ⟨FormExceptional.capacity_eq_zero, formExceptional_of_capacity_eq_zero hclos⟩


/-- Quasi-continuous versions equal almost everywhere agree outside an
arbitrary set of capacity zero. The proof retains the actual two nests. -/
theorem QuasiContinuous.quasiEverywhere_eq_of_ae_eq {μ : Law} (hclos : Closable μ)
    {f g : Configuration → ℝ} (hf : QuasiContinuous μ f) (hg : QuasiContinuous μ g)
    (hfg : f =ᵐ[(μ : Measure Configuration)] g) :
    QuasiEverywhere μ (fun θ => f θ = g θ) := by
  obtain ⟨F, hF, hfF⟩ := hf
  obtain ⟨G, hG, hgG⟩ := hg
  let B (nm : ℕ × ℕ) := F nm.1 ∩ G nm.2 ∩ {θ | f θ ≠ g θ}
  have hB (nm : ℕ × ℕ) : capacity μ (B nm) = 0 := by
    by_contra hne
    have hε : 0 < capacity μ (B nm) := pos_iff_ne_zero.mpr hne
    have hε4 : 0 < capacity μ (B nm) / 4 := ENNReal.div_pos_iff.mpr ⟨hε.ne', by norm_num⟩
    obtain ⟨a, ⟨k, hak⟩, had, hacost⟩ := hF.2.2 (fun _ => 1) (closedDomain_const μ 1) _ hε4
    obtain ⟨b, ⟨l, hbl⟩, hbd, hbcost⟩ := hG.2.2 (fun _ => 1) (closedDomain_const μ 1) _ hε4
    let p := unitClip ∘ ((fun _ : Configuration => (1 : ℝ)) - a)
    let q := unitClip ∘ ((fun _ : Configuration => (1 : ℝ)) - b)
    have hpd : ClosedDomain μ p := ((closedDomain_const μ 1).sub had).unitClip
    have hqd : ClosedDomain μ q := ((closedDomain_const μ 1).sub hbd).unitClip
    have hpCost : formNormSq μ p < capacity μ (B nm) / 4 :=
      (formNormSq_unitClip_le hclos ((closedDomain_const μ 1).sub had)).trans_lt hacost
    have hqCost : formNormSq μ q < capacity μ (B nm) / 4 :=
      (formNormSq_unitClip_le hclos ((closedDomain_const μ 1).sub hbd)).trans_lt hbcost
    let S := F (max nm.1 k) ∩ G (max nm.2 l)
    have hCont : ContinuousOn (f - g) S :=
      ((hfF _).mono inter_subset_left).sub ((hgG _).mono inter_subset_right)
    obtain ⟨O, hO, hOS⟩ := continuousOn_iff'.mp hCont ({0}ᶜ)
      (isClosed_singleton.isOpen_compl : IsOpen ({0}ᶜ : Set ℝ))
    have hsub : B nm ⊆ O := by
      intro θ hθ
      have hθS : θ ∈ S := ⟨hF.1 (le_max_left _ _) hθ.1.1, hG.1 (le_max_left _ _) hθ.1.2⟩
      have hθleft : θ ∈ (f - g) ⁻¹' ({0}ᶜ : Set ℝ) ∩ S :=
        ⟨by simpa only [mem_preimage, mem_compl_iff, mem_singleton_iff, mem_ofPred_eq, Pi.sub_apply, sub_eq_zero] using hθ.2, hθS⟩
      exact (hOS ▸ hθleft).1
    have hadm : ∀ᵐ θ ∂(μ : Measure Configuration).restrict O, 1 ≤ (p + q) θ := by
      apply (ae_restrict_iff' hO.measurableSet).mpr
      filter_upwards [hfg, hak, hbl] with θ hθfg hθa hθb hθO
      have hnotS : θ ∉ S := by
        intro hθS
        have hleft : θ ∈ (f - g) ⁻¹' ({0}ᶜ : Set ℝ) ∩ S := hOS.symm ▸ ⟨hθO, hθS⟩
        have hne : f θ - g θ ≠ 0 := hleft.1
        exact hne (sub_eq_zero.mpr hθfg)
      by_cases hθF : θ ∈ F (max nm.1 k)
      · have hθG : θ ∉ G (max nm.2 l) := fun hh => hnotS ⟨hθF, hh⟩
        have hbzero := hθb (fun hh => hθG (hG.1 (le_max_right _ _) hh))
        have hq : q θ = 1 := by simp [q, hbzero, unitClip]
        change 1 ≤ p θ + q θ
        rw [hq]
        exact le_add_of_nonneg_left (unitClip_nonneg _)
      · have hazero := hθa (fun hh => hθF (hF.1 (le_max_right _ _) hh))
        have hp : p θ = 1 := by simp [p, hazero, unitClip]
        change 1 ≤ p θ + q θ
        rw [hp]
        exact le_add_of_nonneg_right (unitClip_nonneg _)
    have hbound := capacity_le_closed_test hO hsub (hpd.add hqd) hadm
    have hnorm := formNormSq_add_le hclos hpd hqd
    have h1 := ENNReal.mul_lt_mul_left (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hpCost
    have h2 := ENNReal.mul_lt_mul_left (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hqCost
    have hs := ENNReal.add_lt_add h1 h2
    have halg : (capacity μ (B nm) / 4) * 2 + (capacity μ (B nm) / 4) * 2 = capacity μ (B nm) := by
      rw [← mul_add]
      norm_num only [show (2 : ℝ≥0∞) + 2 = 4 by norm_num]
      rw [mul_comm, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    rw [halg] at hs
    exact (lt_irrefl (capacity μ (B nm)))
      (hbound.trans_lt (hnorm.trans_lt (by simpa only [mul_comm] using hs)))
  have hNull : capacity μ ((⋃ n, F n)ᶜ ∪ (⋃ n, G n)ᶜ ∪ ⋃ nm, B nm) = 0 :=
    capacity_union_eq_zero hclos
      (capacity_union_eq_zero hclos hF.capacity_compl_iUnion_eq_zero hG.capacity_compl_iUnion_eq_zero)
      (capacity_iUnion_eq_zero_countable hclos B hB)
  have hsubset : {θ | f θ ≠ g θ} ⊆ (⋃ n, F n)ᶜ ∪ (⋃ n, G n)ᶜ ∪ ⋃ nm, B nm := by
    intro θ hθ
    by_cases hθF : θ ∈ ⋃ n, F n
    · by_cases hθG : θ ∈ ⋃ n, G n
      · obtain ⟨n, hn⟩ := mem_iUnion.mp hθF
        obtain ⟨m, hm⟩ := mem_iUnion.mp hθG
        exact Or.inr (mem_iUnion.mpr ⟨(n, m), ⟨⟨hn, hm⟩, hθ⟩⟩)
      · exact Or.inl (Or.inr hθG)
    · exact Or.inl (Or.inl hθF)
  exact le_antisymm ((capacity_mono μ hsubset).trans_eq hNull) bot_le

end
end CollisionNoncollision
