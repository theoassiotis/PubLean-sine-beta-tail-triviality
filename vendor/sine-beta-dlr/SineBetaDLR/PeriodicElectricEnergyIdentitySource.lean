module

public import SineBetaDLR.PeriodicElectricEnergyIdentityCircle
public import SineBetaDLR.AnnularChargeBounds

/-! # Exact finite part of the periodic electric charge pairing -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical BigOperators Topology Interval

namespace SineBetaDLR
noncomputable section

private theorem periodicElectric_onAxis_sub (x a : ℝ) : onAxis x - onAxis a = onAxis (x - a) := by
  ext i
  fin_cases i <;> simp [onAxis]

private theorem integrable_periodicElectricPotential_axis {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) :
    IntegrableOn (fun x : ℝ => periodicElectricPotential u (x : ℂ)) (Ico 0 (N : ℝ)) := by
  have hEven (x y : ℝ) : periodicLogSineKernel (N : ℝ) (x - y) =
      periodicLogSineKernel (N : ℝ) (y - x) := by
    rw [← periodicLogSineKernel_even (N : ℝ) (y - x), neg_sub]
  simp_rw [periodicElectricPotential_on_axis, hEven _ (u _)]
  apply integrable_finsetSum
  intro i _
  have hV := periodicLogSineKernel_intervalIntegrable (N : ℝ) (Nat.cast_pos.mpr hN) (u i-N) (u i)
  have hI : IntervalIntegrable (fun x => periodicLogSineKernel (N : ℝ) (u i - x)) volume 0 (N : ℝ) := by
    have h := hV.comp_sub_left (u i)
    simpa only [sub_sub_cancel, sub_self] using h.symm
  exact hI.1.congr_set_ae (Ico_ae_eq_Icc.trans Ioc_ae_eq_Icc.symm)

private theorem integrable_axis_translated_truncation {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    Integrable (fun x => truncationPotential ε (onAxis x - onAxis a)) := by
  simp_rw [periodicElectric_onAxis_sub]
  exact (integrable_axis_truncationPotential hε).comp_sub_right a

private theorem integral_axis_truncation_on_cell {N : ℕ} {u : Fin N → ℝ} {ε : ℝ}
    (hε : PeriodicElectricSmallCutoff u ε) (i : Fin N) :
    (∫ x in Ico 0 (N : ℝ), truncationPotential ε (onAxis x - onAxis (u i))) = 2 * ε := by
  simp_rw [periodicElectric_onAxis_sub]
  have hZero (x : ℝ) (hx : x ∉ Ico 0 (N : ℝ)) : truncationPotential ε (onAxis (x - u i)) = 0 := by
    apply truncationPotential_eq_zero_of_le hε.positive
    rw [norm_onAxis]
    have hr : x < 0 ∨ (N : ℝ) ≤ x := by
      by_cases h0 : 0 ≤ x
      · exact Or.inr (le_of_not_gt (fun h => hx ⟨h0, h⟩))
      · exact Or.inl (lt_of_not_ge h0)
    rcases hr with hleft | hright
    · linarith [neg_abs_le (x-u i), hε.left i]
    · linarith [le_abs_self (x-u i), hε.right i]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hZero,
    integral_sub_right_eq_self (f := fun x => truncationPotential ε (onAxis x)),
    integral_axis_truncationPotential hε.positive]

/-- The unsmeared potential has zero axis mean. The subtracted cutoff each
has axis integral `2ε` because its support stays inside the cell. -/
theorem integral_periodicElectricCellTruncatedPotential_axis {N : ℕ} (hN : 0 < N)
    {u : Fin N → ℝ} {ε : ℝ} (hε : PeriodicElectricSmallCutoff u ε) :
    (∫ x in Ico 0 (N : ℝ), periodicElectricCellTruncatedPotential u ε (onAxis x)) =
      -2 * (N : ℝ) * ε := by
  simp_rw [periodicElectricCellTruncatedPotential, planeToComplex_onAxis]
  have hP := integrable_periodicElectricPotential_axis hN u
  have hI (i : Fin N) : IntegrableOn (fun x => truncationPotential ε (onAxis x - onAxis (u i)))
      (Ico 0 (N : ℝ)) := (integrable_axis_translated_truncation hε.positive (u i)).integrableOn
  rw [integral_sub hP (integrable_finsetSum _ (fun i _ => hI i)),
    integral_periodicElectricPotential_on_axis hN u,
    integral_finsetSum _ (fun i _ => hI i)]
  simp_rw [integral_axis_truncation_on_cell hε]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem periodicElectric_pair_sum {N : ℕ} (u : Fin N → ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, if j = i then 0 else periodicLogSineKernel (N : ℝ) (u i - u j)) =
      2 * periodicHamiltonianValue (N : ℝ) u := by
  have hp (i j : Fin N) : (if j = i then 0 else periodicLogSineKernel (N : ℝ) (u i - u j)) =
      (if i < j then periodicLogSineKernel (N : ℝ) (u i - u j) else 0) +
        (if j < i then periodicLogSineKernel (N : ℝ) (u j - u i) else 0) := by
    have he : periodicLogSineKernel (N : ℝ) (u j - u i) =
        periodicLogSineKernel (N : ℝ) (u i - u j) := by
      rw [← neg_sub (u i) (u j), periodicLogSineKernel_even]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne', h.not_gt]
    · simp
    · simp [h, h.ne, h.not_gt, he]
  simp_rw [hp, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j : Fin N =>
    if j < i then periodicLogSineKernel (N : ℝ) (u j - u i) else 0)]
  change periodicHamiltonianValue (N : ℝ) u + periodicHamiltonianValue (N : ℝ) u = _
  ring

/-- The source functional for the one-cell smeared divergence equation. -/
def periodicElectricCellSourcePairing {N : ℕ} (u : Fin N → ℝ) (ε : ℝ) : ℝ :=
  (∑ i, smearedChargeTest ε (periodicElectricCellTruncatedPotential u ε) (u i)) -
    ∫ x in Ico 0 (N : ℝ), periodicElectricCellTruncatedPotential u ε (onAxis x)

/-- The exact finite part of electric self-pairing, including its linear
cutoff correction. The correction comprises the circle and axis integrals. -/
theorem periodicElectricCellSourcePairing_eq {N : ℕ} (hN : 0 < N) {u : Fin N → ℝ}
    {ε : ℝ} (hε : PeriodicElectricSmallCutoff u ε) :
    periodicElectricCellSourcePairing u ε =
      periodicEnergyValue N u - (N : ℝ) * Real.log ε + 4 * (N : ℝ) * ε := by
  unfold periodicElectricCellSourcePairing
  rw [integral_periodicElectricCellTruncatedPotential_axis hN hε,
    periodicEnergyValue_eq_two_hamiltonian N hN]
  simp_rw [periodicElectricCellTruncatedPotential_smeared hN hε, Finset.sum_add_distrib,
    periodicElectric_pair_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Every simple interior row permits all sufficiently small positive cutoffs. -/
theorem eventually_periodicElectricSmallCutoff {N : ℕ} (u : Fin N → ℝ)
    (hMem : ∀ i, u i ∈ Ioo 0 (N : ℝ)) (hInj : Function.Injective u) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), PeriodicElectricSmallCutoff u ε := by
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hl : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ i, ε < u i :=
    eventually_all.mpr (fun i => eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (hMem i).1))
  have hr : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ i, u i + ε < (N : ℝ) := by
    apply eventually_all.mpr
    intro i
    have ht : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < (N : ℝ) - u i :=
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (sub_pos.mpr (hMem i).2))
    filter_upwards [ht] with ε hε
    linarith
  have hs : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 2 * ε < |u i - u j| := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · simp [hij]
    · have hg : 0 < |u i - u j| := abs_pos.mpr (sub_ne_zero.mpr (fun he => hij (hInj he)))
      have ht : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < |u i - u j| / 2 :=
        eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (half_pos hg))
      filter_upwards [ht] with ε hε _
      linarith
  filter_upwards [hp, hl, hr, hs] with ε hp' hl' hr' hs'
  exact ⟨hp', hl', hr', hs'⟩

/-- One half-open planar period. Vertical boundaries are null for area. -/
def periodicElectricCell (N : ℕ) : Set Plane := {X | X 0 ∈ Ico 0 (N : ℝ)}

/-- Once the cell weak equation may be tested with the truncated potential,
the renormalised energy identity follows with its explicit cutoff error. -/
theorem periodicElectricCellEnergy_eq_of_pairing {N : ℕ} (hN : 0 < N) {u : Fin N → ℝ}
    {ε : ℝ} (hε : PeriodicElectricSmallCutoff u ε) {Eε : Plane → Plane}
    (hPairing : (2 * Real.pi)⁻¹ * (∫ X in periodicElectricCell N, ‖Eε X‖ ^ 2) =
      periodicElectricCellSourcePairing u ε) :
    (2 * Real.pi)⁻¹ * (∫ X in periodicElectricCell N, ‖Eε X‖ ^ 2) + (N : ℝ) * Real.log ε =
      periodicEnergyValue N u + 4 * (N : ℝ) * ε := by
  rw [hPairing, periodicElectricCellSourcePairing_eq hN hε]
  ring

end
end SineBetaDLR
end
