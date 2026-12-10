module

public import CollisionNoncollision.Form

/-! Elementary consequences of the form and capacity definitions in §1.1.
The constant function is the recurrence test used after (3.8). -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

@[simp] theorem preEnergy_const (μ : Law) (c : ℝ) :
    preEnergy μ (fun _ => c) = 0 := by
  have h (r : ℝ) (θ : Configuration) :
      sectorRep r θ (fun _ => c) (n := θ.count (window r)) = fun _ => c := rfl
  simp [preEnergy, squareField, windowSquare, h]

theorem isCore_const (μ : Law) (c : ℝ) : IsCore μ (fun _ => c) := by
  refine ⟨⟨⟨1, zero_lt_one, measurable_const⟩, ⟨|c|, fun _ => le_rfl⟩,
    fun _ _ _ _ => contDiffOn_const⟩, memLp_const c, ?_⟩
  simp

theorem hasClosedEnergy_of_isCore {μ : Law} {f : Configuration → ℝ} (hf : IsCore μ f) :
    HasClosedEnergy μ f (preEnergy μ f) := by
  let u : ℕ → Core μ := fun _ => ⟨f, hf⟩
  refine ⟨hf.2.1, hf.2.2, u, ?_, ?_, ?_⟩
  · simp [ApproximatesL2, l2DistanceSq, u]
  · intro ε hε
    exact ⟨0, fun _ _ _ _ => by simpa [u] using hε⟩
  · simp [u]

theorem hasClosedEnergy_const (μ : Law) (c : ℝ) :
    HasClosedEnergy μ (fun _ => c) 0 := by
  simpa using hasClosedEnergy_of_isCore (isCore_const μ c)

theorem closedDomain_const (μ : Law) (c : ℝ) : ClosedDomain μ (fun _ => c) :=
  ⟨0, hasClosedEnergy_const μ c⟩

@[simp] theorem closedEnergy_const (μ : Law) (c : ℝ) :
    closedEnergy μ (fun _ => c) = 0 := by
  apply le_antisymm _ bot_le
  exact iInf_le (fun e : {e : ℝ≥0∞ // HasClosedEnergy μ (fun _ => c) e} => e.val)
    ⟨0, hasClosedEnergy_const μ c⟩

theorem l2DistanceSq_zero_eq_lintegral (μ : Law) {f : Configuration → ℝ}
    (hf : AEStronglyMeasurable f (μ : Measure Configuration)) :
    l2DistanceSq μ f 0 = ∫⁻ θ, ‖f θ‖ₑ ^ (2 : ℕ) ∂(μ : Measure Configuration) := by
  simpa [l2DistanceSq, ENNReal.rpow_ofNat] using
    (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hf)

/-- Every capacity-zero set is also null under the initial law. -/
theorem measure_le_capacity (μ : Law) (A : Set Configuration) :
    (μ : Measure Configuration) A ≤ capacity μ A := by
  unfold capacity openCapacity
  refine le_iInf fun O => le_iInf fun hO => le_iInf fun u => le_iInf fun hu => ?_
  have hmem : MemLp u 2 (μ : Measure Configuration) := hu.1.choose_spec.1
  have hpow : ∀ᵐ θ ∂((μ : Measure Configuration).restrict O),
      (1 : ℝ≥0∞) ≤ ‖u θ‖ₑ ^ (2 : ℕ) := by
    filter_upwards [hu.2] with θ hθ
    apply one_le_pow₀
    have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (u θ) := by
      simpa using ENNReal.ofReal_le_ofReal hθ
    exact hone.trans (Real.ofReal_le_enorm _)
  calc
    (μ : Measure Configuration) A ≤ (μ : Measure Configuration) O := measure_mono hO.2
    _ = ∫⁻ _θ in O, (1 : ℝ≥0∞) ∂(μ : Measure Configuration) := by simp
    _ ≤ ∫⁻ θ in O, ‖u θ‖ₑ ^ (2 : ℕ) ∂(μ : Measure Configuration) := lintegral_mono_ae hpow
    _ ≤ ∫⁻ θ, ‖u θ‖ₑ ^ (2 : ℕ) ∂(μ : Measure Configuration) :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = l2DistanceSq μ u 0 := (l2DistanceSq_zero_eq_lintegral μ hmem.aestronglyMeasurable).symm
    _ ≤ formNormSq μ u := le_add_self

theorem ae_of_quasiEverywhere {μ : Law} {p : Configuration → Prop}
    (hp : QuasiEverywhere μ p) : ∀ᵐ θ ∂(μ : Measure Configuration), p θ :=
  ae_iff.mpr (le_antisymm ((measure_le_capacity μ _).trans_eq hp) bot_le)

theorem capacity_mono (μ : Law) {A B : Set Configuration} (h : A ⊆ B) :
    capacity μ A ≤ capacity μ B := by
  unfold capacity
  refine le_iInf fun O => le_iInf fun hO => ?_
  exact iInf_le_of_le O (iInf_le_of_le ⟨hO.1, h.trans hO.2⟩ le_rfl)

/-- The upper capacity bound used in (2.14), for an actual admissible core test. -/
theorem capacity_le_core_test {μ : Law} {A O : Set Configuration} {f : Configuration → ℝ}
    (hO : IsOpen O) (hA : A ⊆ O) (hf : IsCore μ f)
    (htest : ∀ᵐ θ ∂((μ : Measure Configuration).restrict O), 1 ≤ f θ) :
    capacity μ A ≤ preEnergy μ f + l2DistanceSq μ f 0 := by
  have hclosed := hasClosedEnergy_of_isCore hf
  calc
    capacity μ A ≤ openCapacity μ O :=
      iInf_le_of_le O (iInf_le_of_le ⟨hO, hA⟩ le_rfl)
    _ ≤ formNormSq μ f := iInf_le_of_le f (iInf_le_of_le ⟨⟨_, hclosed⟩, htest⟩ le_rfl)
    _ ≤ _ := add_le_add_left
      (iInf_le (fun e : {e : ℝ≥0∞ // HasClosedEnergy μ f e} => e.val) ⟨_, hclosed⟩) _

/-- The final variational step of Proposition 2.3. Both estimates on the
concrete source test functions are separate inputs. -/
theorem capacity_eq_zero_of_cutoff_sequence (μ : Law) {A : Set Configuration}
    (O : ℕ → Set Configuration) (f : ℕ → Core μ)
    (hO : ∀ n, IsOpen (O n) ∧ A ⊆ O n)
    (hadm : ∀ n, ∀ᵐ θ ∂((μ : Measure Configuration).restrict (O n)), 1 ≤ (f n).val θ)
    (hE : Tendsto (fun n => preEnergy μ (f n).val) atTop (𝓝 0))
    (hL : Tendsto (fun n => l2DistanceSq μ (f n).val 0) atTop (𝓝 0)) : capacity μ A = 0 := by
  have hlim : Tendsto (fun n => preEnergy μ (f n).val + l2DistanceSq μ (f n).val 0)
      atTop (𝓝 0) := by simpa only [zero_add] using hE.add hL
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Eventually.of_forall fun n => capacity_le_core_test (hO n).1 (hO n).2 (f n).property (hadm n)))
    bot_le

end

end CollisionNoncollision

end
