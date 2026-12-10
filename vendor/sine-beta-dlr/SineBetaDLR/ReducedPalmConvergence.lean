module

public import SineBetaDLR.CampbellRootExpectation
public import SineBetaDLR.CircularPalmCountMoment
public import SineBetaDLR.EnergyUnitIntensity
public import SineBetaDLR.VagueLocalConvergence
public import SineBetaDLR.WeakConvergenceSquareMoment
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology CompactlySupported BoundedContinuousFunction

namespace SineBetaDLR

noncomputable section

local instance instVagueTopologyPalmConvergence : TopologicalSpace Configuration := Configuration.vagueTopology

private theorem tendsto_integral_of_weak_configurations
    {Pn : ℕ → PointProcess} {P : PointProcess} (hweak : Tendsto Pn atTop (𝓝 P))
    (f : Configuration → ℝ) (hf : Continuous f) (hBound : Bornology.IsBounded (range f)) :
    Tendsto (fun n => ∫ γ, f γ ∂(Pn n : Measure Configuration)) atTop
      (𝓝 (∫ γ, f γ ∂(P : Measure Configuration))) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hBound
  let F : Configuration →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ (2 * M)
    (fun x y => (dist_le_norm_add_norm _ _).trans
      (by change ‖f x‖ + ‖f y‖ ≤ 2 * M
          linarith [hM _ (mem_range_self x), hM _ (mem_range_self y)]))
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak F

/-- Uniform local count-square control on the tail of an unrooted sequence
upgrades weak convergence to convergence of the weighted Campbell observable. -/
theorem integrable_and_tendsto_campbellRootObservable_of_count_sq
    {Pn : ℕ → PointProcess} {P : PointProcess} (hweak : Tendsto Pn atTop (𝓝 P))
    (hCount : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      (∫⁻ γ, ENNReal.ofReal ((γ.count (Icc (-(m : ℝ)) (m : ℝ)) : ℝ) ^ 2)
        ∂(Pn n : Measure Configuration)) ≤ ENNReal.ofReal C)
    (χ : ℝ →C_c ℝ) (F : Configuration →ᵇ ℝ) :
    Integrable (Configuration.campbellRootObservable χ F) (P : Measure Configuration) ∧
    Tendsto (fun n => ∫ γ, Configuration.campbellRootObservable χ F γ
        ∂(Pn n : Measure Configuration)) atTop
      (𝓝 (∫ γ, Configuration.campbellRootObservable χ F γ ∂(P : Measure Configuration))) := by
  let H := Configuration.campbellRootObservable χ F
  obtain ⟨m, hbox⟩ := Configuration.exists_box_sq_campbellRootObservable_le χ F
  obtain ⟨C, hC, hTail⟩ := hCount m
  obtain ⟨N, hN⟩ := eventually_atTop.mp hTail
  let Qn := fun n : ℕ => Pn (n+N)
  have hw : Tendsto Qn atTop (𝓝 P) := hweak.comp (tendsto_add_atTop_nat N)
  let K := (‖χ.toBoundedContinuousFunction‖ * ‖F‖)^2
  have hK : 0 ≤ K := sq_nonneg _
  let u := fun γ : Configuration => ENNReal.ofReal ((γ.count (Icc (-(m : ℝ)) (m : ℝ)) : ℝ) ^ 2)
  have hu : Measurable u :=
    (((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (Configuration.measurable_count measurableSet_Icc)).pow_const 2).ennreal_ofReal
  have hb (n : ℕ) : (∫⁻ γ, ENNReal.ofReal (H γ ^ 2) ∂(Qn n : Measure Configuration)) ≤
      ENNReal.ofReal (K * C) := by
    calc
      _ ≤ ∫⁻ γ, ENNReal.ofReal K * u γ ∂(Qn n : Measure Configuration) := by
        apply lintegral_mono
        intro γ
        dsimp only [u]
        rw [← ENNReal.ofReal_mul hK]
        exact ENNReal.ofReal_le_ofReal (hbox γ)
      _ = ENNReal.ofReal K * (∫⁻ γ, u γ ∂(Qn n : Measure Configuration)) :=
        lintegral_const_mul _ hu
      _ ≤ ENNReal.ofReal K * ENNReal.ofReal C :=
        mul_le_mul_right (hN (n+N) (Nat.le_add_left N n)) _
      _ = _ := (ENNReal.ofReal_mul hK).symm
  have hH : Continuous H := Configuration.continuous_campbellRootObservable χ F
  have hm : Measurable H := Configuration.measurable_campbellRootObservable χ F
  let : ∀ n, IsProbabilityMeasure (Qn n : Measure Configuration) := fun _ => inferInstance
  have h := integrable_and_tendsto_integral_of_weak_lintegral_square_bound
    (fun n => (Qn n : Measure Configuration)) (P : Measure Configuration)
    (fun g hg _ hBg => tendsto_integral_of_weak_configurations hw g hg hBg)
    H hH hm (mul_nonneg hK hC) hb
  exact ⟨h.2.1, (tendsto_add_atTop_iff_nat N).mp h.2.2.2.2⟩

/-- The weighted-root argument for weak reduced Palm convergence under
local second moments. The unrooted laws and the limit have unit intensity. -/
theorem tendsto_reducedPalm_of_count_sq
    {Pn : ℕ → PointProcess} {P : PointProcess} (hweak : Tendsto Pn atTop (𝓝 P))
    (hS : ∀ n, IsStationary (Pn n)) (hI : ∀ n, UnitIntensity (Pn n))
    (hSP : IsStationary P) (hIP : UnitIntensity P)
    (hCount : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      (∫⁻ γ, ENNReal.ofReal ((γ.count (Icc (-(m : ℝ)) (m : ℝ)) : ℝ) ^ 2)
        ∂(Pn n : Measure Configuration)) ≤ ENNReal.ofReal C) :
    Tendsto (fun n => reducedPalm (Pn n) (hI n)) atTop (𝓝 (reducedPalm P hIP)) := by
  obtain ⟨χ, _, hχ⟩ := exists_normalized_rootWeight
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  have h := (integrable_and_tendsto_campbellRootObservable_of_count_sq hweak hCount χ F).2
  have hP := integral_campbellRootObservable_of_integral_eq_one hSP hIP χ hχ F
  have hn (n : ℕ) := integral_campbellRootObservable_of_integral_eq_one (hS n) (hI n) χ hχ F
  rw [hP] at h
  exact h.congr hn

theorem IsSineBeta.tendsto_periodicCircular_reducedPalm_of_count_sq
    {β : ℝ} (hβ : 0 < β) {P : PointProcess} (hP : IsSineBeta β P) (hIP : UnitIntensity P)
    (hCount : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      (∫⁻ γ, ENNReal.ofReal ((γ.count (Icc (-(m : ℝ)) (m : ℝ)) : ℝ) ^ 2)
        ∂(periodicCircularProcess β hβ (n+1) (Nat.succ_pos n) : Measure Configuration))
        ≤ ENNReal.ofReal C) :
    Tendsto (fun n => reducedPalm (periodicCircularProcess β hβ (n+1) (Nat.succ_pos n))
      (periodicCircularProcess_unitIntensity β hβ (n+1) (Nat.succ_pos n)))
      atTop (𝓝 (reducedPalm P hIP)) :=
  tendsto_reducedPalm_of_count_sq (hP.tendsto_periodicCircularProcess hβ)
    (fun n => periodicCircularProcess_stationary β hβ (n+1) (Nat.succ_pos n))
    (fun n => periodicCircularProcess_unitIntensity β hβ (n+1) (Nat.succ_pos n))
    (hP.isStationary hβ) hIP hCount

/-- The circular comparison in Lemma 5.2 needs only the linear circular
arc-count variance once the weak-limit law has unit intensity. -/
theorem IsSineBeta.tendsto_periodicCircular_reducedPalm {β : ℝ} (hβ : 0 < β)
    {P : PointProcess} (hP : IsSineBeta β P) (hIP : UnitIntensity P)
    (hVar : LinearCircularArcCountBound β) :
    Tendsto (fun n => reducedPalm (periodicCircularProcess β hβ (n+1) (Nat.succ_pos n))
      (periodicCircularProcess_unitIntensity β hβ (n+1) (Nat.succ_pos n)))
      atTop (𝓝 (reducedPalm P hIP)) :=
  hP.tendsto_periodicCircular_reducedPalm_of_count_sq hβ hIP
    (fun m => hVar.eventually_periodic_square_count_bound hβ (by positivity : 0 ≤ (m : ℝ)))

theorem IsSineBeta.tendsto_periodicCircular_reducedPalm_of_finiteEnergy
    {q β : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2) (hβ : 0 < β)
    {P : PointProcess} (hP : IsSineBeta β P) (hE : processEnergy q P < ⊤)
    (hVar : LinearCircularArcCountBound β) :
    Tendsto (fun n => reducedPalm (periodicCircularProcess β hβ (n+1) (Nat.succ_pos n))
      (periodicCircularProcess_unitIntensity β hβ (n+1) (Nat.succ_pos n)))
      atTop (𝓝 (reducedPalm P
        (unitIntensity_of_stationary_processEnergy_lt_top hq hq₂ P (hP.isStationary hβ) hE))) :=
  hP.tendsto_periodicCircular_reducedPalm hβ _ hVar

end
end SineBetaDLR
end
