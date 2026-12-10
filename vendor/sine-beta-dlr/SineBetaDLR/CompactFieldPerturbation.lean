module

public import SineBetaDLR.EnergyStrip
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR
noncomputable section

/-- The weak condition used here concerns divergence only; no curl or
gradient condition is imposed on a compact perturbation. -/
def WeaklyDivergenceFree (V : Plane → Plane) : Prop :=
  ∀ φ : Plane → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
    (∫ X, fderiv ℝ φ X (V X)) = 0

theorem LocallyLq.add_compact {q : ℝ} {E V : Plane → Plane}
    (hE : LocallyLq q E) (hV : Continuous V) (hc : HasCompactSupport V) :
    LocallyLq q (fun X => E X + V X) := by
  intro R hR
  exact (hE R hR).add ((hV.memLp_of_hasCompactSupport hc).mono_measure
    (Measure.restrict_le_self (μ := (volume : Measure Plane))))

theorem DivergenceCompatible.add_compact {γ : Configuration} {q : ℝ} {E V : Plane → Plane}
    (hq : 1 ≤ q) (hE : LocallyLq q E) (hD : DivergenceCompatible γ E)
    (hV : Continuous V) (hc : HasCompactSupport V) (hZ : WeaklyDivergenceFree V) :
    DivergenceCompatible γ (fun X => E X + V X) := by
  have hLV : LocallyLq q V := fun _ _ =>
    (hV.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  intro φ hφ hφc
  simp only [map_add]
  rw [integral_add (integrable_divergencePairing hq hE (hφ.of_le (by norm_num)) hφc)
    (integrable_divergencePairing hq hLV (hφ.of_le (by norm_num)) hφc),
    hD φ hφ hφc, hZ φ hφ hφc, add_zero]

private theorem stripEnergy_eq_real_integral {γ : Configuration} {E : Plane → Plane}
    {ε R : ℝ} (hR : 0 < R)
    (hI : Integrable (fun X => ‖truncatedField γ E ε X‖ ^ 2) (volume.restrict (strip R))) :
    stripEnergy γ E ε R =
      (((2 * R)⁻¹ * (2 * Real.pi)⁻¹ *
        (∫ X in strip R, ‖truncatedField γ E ε X‖ ^ 2) + Real.log ε : ℝ) : EReal) := by
  unfold stripEnergy
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * R)⁻¹ * (2 * Real.pi)⁻¹),
    EReal.coe_ennreal_ofReal,
    max_eq_left (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)),
    EReal.coe_add]

private theorem limsup_add_real_zero {u : ℝ → EReal} {d : ℝ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) :
    limsup (fun R => u R + (d R : EReal)) atTop = limsup u atTop := by
  have ht : Tendsto (fun R => (d R : EReal)) atTop (𝓝 (0 : EReal)) :=
    EReal.tendsto_coe.mpr hd
  apply le_antisymm
  · have h := EReal.limsup_add_le (u := u) (v := fun R => (d R : EReal))
      (Or.inr (by rw [ht.limsup_eq]; simp)) (Or.inr (by rw [ht.limsup_eq]; simp))
    simpa only [Pi.add_def, ht.limsup_eq, add_zero] using h
  · have h := EReal.le_limsup_add (u := u) (v := fun R => (d R : EReal)) (f := atTop)
    simpa only [Pi.add_def, ht.liminf_eq, add_zero] using h

/-- A compact perturbation changes every finite-cutoff strip integral by one
fixed real number once the strip contains its support. -/
theorem eventually_stripEnergy_add_compact {γ : Configuration} {q ε : ℝ}
    {E V : Plane → Plane} (hq : 1 ≤ q) (hq₂ : q < 2)
    (hE : LocallyLq q E) (hV : Continuous V) (hc : HasCompactSupport V)
    (hf : cutoffEnergy γ E ε < ⊤) :
    ∃ C : ℝ, ∀ᶠ R : ℝ in atTop,
      stripEnergy γ (fun X => E X + V X) ε R =
        stripEnergy γ E ε R + ((C / R : ℝ) : EReal) := by
  let T := truncatedField γ E ε
  have hm : AEStronglyMeasurable T volume :=
    ((hE.truncatedField (zero_lt_one.trans_le hq) hq₂).locallyIntegrable hq).aestronglyMeasurable
  have hT (R : ℝ) : MemLp T 2 (volume.restrict (strip R)) :=
    memLp_two_truncatedField_in_strip_of_cutoff_lt_top hm hf
  have hV₂ : MemLp V 2 volume := hV.memLp_of_hasCompactSupport hc
  let H := fun X => ‖T X + V X‖ ^ 2 - ‖T X‖ ^ 2
  obtain ⟨r, hr, hSupport⟩ := hc.isBounded.subset_closedBall_lt (0 : ℝ) (0 : Plane)
  have hsH : Function.support H ⊆ strip r := by
    intro X hX
    by_contra hx
    have hv : V X = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hx (closedBall_subset_strip le_rfl (hSupport h)))
    exact hX (by simp [H, hv])
  have hInt (R : ℝ) : Integrable (fun X => ‖T X‖ ^ 2) (volume.restrict (strip R)) :=
    (memLp_two_iff_integrable_sq_norm (hT R).aestronglyMeasurable).mp (hT R)
  have hIntAdd (R : ℝ) : Integrable (fun X => ‖T X + V X‖ ^ 2)
      (volume.restrict (strip R)) :=
    (memLp_two_iff_integrable_sq_norm ((hT R).add
      (hV₂.mono_measure Measure.restrict_le_self)).aestronglyMeasurable).mp
      ((hT R).add (hV₂.mono_measure Measure.restrict_le_self))
  have hH : Integrable H volume :=
    (integrableOn_iff_integrable_of_support_subset hsH).mp ((hIntAdd r).sub (hInt r))
  let C := (2 : ℝ)⁻¹ * (2 * Real.pi)⁻¹ * ∫ X, H X
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop r, eventually_gt_atTop (0 : ℝ)] with R hR hrR
  have hTr : truncatedField γ (fun X => E X + V X) ε = fun X => T X + V X := by
    funext X
    dsimp [T, truncatedField]
    abel
  have hDiff : (∫ X in strip R, ‖T X + V X‖ ^ 2) -
      (∫ X in strip R, ‖T X‖ ^ 2) = ∫ X, H X := by
    rw [← integral_sub (hIntAdd R) (hInt R)]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun X hx =>
      by
        by_contra hn
        exact hx (strip_mono hR (hsH hn))
  rw [stripEnergy_eq_real_integral hrR (by simpa only [hTr] using hIntAdd R),
    stripEnergy_eq_real_integral hrR (hInt R), ← EReal.coe_add]
  apply congrArg (fun x : ℝ => (x : EReal))
  rw [hTr]
  change (2 * R)⁻¹ * (2 * Real.pi)⁻¹ * (∫ X in strip R, ‖T X + V X‖ ^ 2) + Real.log ε = _
  dsimp only [C]
  rw [← hDiff]
  field_simp
  ring

theorem cutoffEnergy_add_compact_of_lt_top {γ : Configuration} {q ε : ℝ}
    {E V : Plane → Plane} (hq : 1 ≤ q) (hq₂ : q < 2)
    (hE : LocallyLq q E) (hV : Continuous V) (hc : HasCompactSupport V)
    (hf : cutoffEnergy γ E ε < ⊤) :
    cutoffEnergy γ (fun X => E X + V X) ε = cutoffEnergy γ E ε := by
  obtain ⟨C, hC⟩ := eventually_stripEnergy_add_compact hq hq₂ hE hV hc hf
  unfold cutoffEnergy
  rw [limsup_congr hC]
  exact limsup_add_real_zero (tendsto_const_nhds.div_atTop tendsto_id)

/-- Compact continuous perturbations preserve every cutoff limsup, including
infinite values. The reverse perturbation rules out turning an infinite value
into a finite one. No divergence assumption is needed for this equality. -/
theorem cutoffEnergy_add_compact {γ : Configuration} {q : ℝ}
    {E V : Plane → Plane} (hq : 1 ≤ q) (hq₂ : q < 2)
    (hE : LocallyLq q E) (hV : Continuous V) (hc : HasCompactSupport V) (ε : ℝ) :
    cutoffEnergy γ (fun X => E X + V X) ε = cutoffEnergy γ E ε := by
  by_cases hf : cutoffEnergy γ E ε < ⊤
  · exact cutoffEnergy_add_compact_of_lt_top hq hq₂ hE hV hc hf
  · have htop : cutoffEnergy γ E ε = ⊤ := top_le_iff.mp (not_lt.mp hf)
    by_cases hg : cutoffEnergy γ (fun X => E X + V X) ε < ⊤
    · have hr := cutoffEnergy_add_compact_of_lt_top hq hq₂
        (hE.add_compact hV hc) hV.neg hc.neg hg
      have he : (fun X => (E X + V X) + -V X) = E := by
        funext X
        abel
      change cutoffEnergy γ (fun X => (E X + V X) + -V X) ε = _ at hr
      rw [he, htop] at hr
      exact False.elim (hg.ne hr.symm)
    · exact (top_le_iff.mp (not_lt.mp hg)).trans htop.symm

/-- The complete cutoff limit is unchanged; this concerns the actual field
energy value, rather than merely an inequality for the configuration infimum. -/
theorem IsFieldEnergy.add_compact {γ : Configuration} {q : ℝ} {E V : Plane → Plane}
    {e : EReal} (h : IsFieldEnergy γ E e) (hq : 1 ≤ q) (hq₂ : q < 2)
    (hE : LocallyLq q E) (hV : Continuous V) (hc : HasCompactSupport V) :
    IsFieldEnergy γ (fun X => E X + V X) e := by
  unfold IsFieldEnergy at h ⊢
  have he : cutoffEnergy γ (fun X => E X + V X) = cutoffEnergy γ E :=
    funext (cutoffEnergy_add_compact hq hq₂ hE hV hc)
  rw [he]
  exact h

/-- Nonzero means nonzero as a volume-a.e. field class; compact support would
preclude being pointwise nonzero almost everywhere on the whole plane. -/
theorem add_compact_not_ae_eq {E V : Plane → Plane}
    (hV : ¬ V =ᵐ[volume] (fun _ => 0)) :
    ¬ (fun X => E X + V X) =ᵐ[volume] E := by
  intro h
  apply hV
  filter_upwards [h] with X hX
  exact add_left_cancel (show E X + V X = E X + 0 by simpa only [add_zero] using hX)

/-- A nonzero compactly supported smooth divergence-free perturbation gives a
distinct compatible field with the same exact cutoff energies and field-energy
limit. Thus these divergence-only conditions cannot imply uniqueness of the
field representative or of its a.e. class. This theorem assumes the displayed
perturbation; it does not construct one. -/
theorem exists_distinct_field_same_energy_of_compact_perturbation
    {γ : Configuration} {q : ℝ} {E V : Plane → Plane} {e : EReal}
    (hq : 1 ≤ q) (hq₂ : q < 2) (hE : LocallyLq q E)
    (hD : DivergenceCompatible γ E) (he : IsFieldEnergy γ E e)
    (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (hc : HasCompactSupport V) (hZ : WeaklyDivergenceFree V)
    (hNonzero : ¬ V =ᵐ[volume] (fun _ => 0)) :
    ∃ F : Plane → Plane, LocallyLq q F ∧ DivergenceCompatible γ F ∧
      (∀ ε : ℝ, cutoffEnergy γ F ε = cutoffEnergy γ E ε) ∧
      IsFieldEnergy γ F e ∧ ¬ F =ᵐ[volume] E := by
  exact ⟨(fun X => E X + V X), hE.add_compact hV.continuous hc,
    hD.add_compact hq hE hV.continuous hc hZ,
    cutoffEnergy_add_compact hq hq₂ hE hV.continuous hc,
    he.add_compact hq hq₂ hE hV.continuous hc, add_compact_not_ae_eq hNonzero⟩

end
end SineBetaDLR
end
