module

public import SineBetaDLR.DLRFiniteCircularResamplingLimit

/-! # From single-particle exterior potentials to a whole-fibre move -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR
noncomputable section

local instance : TopologicalSpace Configuration := Configuration.vagueTopology

/-- A single-particle log-sine interaction with the exterior in the current
fundamental cell. A constant may be subtracted without changing a fixed-count move. -/
def finiteCircularExteriorRow (N : ℕ) (Λ : Window) (ξ : Configuration) (x : ℝ) : ℝ :=
  ∫ y in circularCell N \ Λ.carrier, periodicLogSineKernel (N : ℝ) (x-y) ∂ξ.measure

/-- Integrate the potential difference between an interior and the reference
with the same observed count. -/
def finiteCircularReferenceMove (Λ : Window) (X : Configuration) (V : ℝ → ℝ)
    (η : Configuration) : ℝ :=
  (∫ x in Λ.carrier, V x ∂η.measure) - ∫ x in Λ.carrier, V x ∂X.measure

private theorem abs_setIntegral_le_count_mul (Λ : Window) {η : Configuration} {j : ℕ}
    (hη : η ∈ Configuration.fibre Λ.carrier j) (f : ℝ → ℝ) (δ : ℝ)
    (h : ∀ x ∈ Λ.carrier, |f x| ≤ δ) :
    |∫ x in Λ.carrier, f x ∂η.measure| ≤ (j : ℝ) * δ := by
  have hCount : η.measure.real Λ.carrier = (j : ℝ) := by simp [Measure.real, hη.2]
  calc
    _ ≤ ∫ x in Λ.carrier, |f x| ∂η.measure := abs_integral_le_integral_abs
    _ ≤ ∫ x in Λ.carrier, δ ∂η.measure :=
      setIntegral_mono_on (η.integrable_restrict_bounded Λ.measurable Λ.bounded _)
        (η.integrable_restrict_bounded Λ.measurable Λ.bounded _) Λ.measurable h
    _ = _ := by rw [setIntegral_const, smul_eq_mul, hCount]

/-- Uniform convergence of single-particle potentials, up to an arbitrary row
constant, gives uniform convergence of the anchored move on the matched fibre. -/
theorem finiteCircularExteriorMove_uniform_of_rows (Λ : Window) {r : ℕ → Configuration} {j : ℕ}
    (hr : r j ∈ Configuration.fibre Λ.carrier j) {size : ℕ → ℕ} {γN : ℕ → Configuration}
    (hCount : ∀ᶠ n in atTop, (γN n).count Λ.carrier = j) {c : ℕ → ℝ} {V : ℝ → ℝ}
    (hRows : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Λ.carrier,
      |finiteCircularExteriorRow (size n) Λ (exteriorCountDatum Λ (γN n)).1 x - c n - V x| < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ η ∈ Configuration.fibre Λ.carrier j,
      |finiteCircularExteriorMove (size n) Λ r (exteriorCountDatum Λ (γN n)) η -
        finiteCircularReferenceMove Λ (r j) V η| < ε := by
  intro ε hε
  let δ := ε / (1 + 2 * (j : ℝ))
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [hCount, hRows δ hδ] with n hn hRow η hη
  let d := exteriorCountDatum Λ (γN n)
  let W := finiteCircularExteriorRow (size n) Λ d.1
  let e := fun x => W x - c n - V x
  have hc : d.2 = j := hn
  have hErr (A : Configuration) (hA : A ∈ Configuration.fibre Λ.carrier j) :
      |∫ x in Λ.carrier, e x ∂A.measure| ≤ (j : ℝ) * δ :=
    abs_setIntegral_le_count_mul Λ hA e δ (fun x hx => (hRow x hx).le)
  have hInt (A : Configuration) (hA : A ∈ Configuration.fibre Λ.carrier j) :
      (∫ x in Λ.carrier, e x ∂A.measure) = (∫ x in Λ.carrier, W x ∂A.measure) -
        (j : ℝ) * c n - ∫ x in Λ.carrier, V x ∂A.measure := by
    have hCountA : A.measure.real Λ.carrier = (j : ℝ) := by simp [Measure.real, hA.2]
    unfold e
    rw [integral_sub (A.integrable_restrict_bounded Λ.measurable Λ.bounded _)
      (A.integrable_restrict_bounded Λ.measurable Λ.bounded _),
      integral_sub (A.integrable_restrict_bounded Λ.measurable Λ.bounded _)
        (A.integrable_restrict_bounded Λ.measurable Λ.bounded _),
      setIntegral_const, smul_eq_mul, hCountA]
  have hDiff : finiteCircularExteriorMove (size n) Λ r d η -
      finiteCircularReferenceMove Λ (r j) V η =
      (∫ x in Λ.carrier, e x ∂η.measure) - ∫ x in Λ.carrier, e x ∂(r j).measure := by
    rw [hInt η hη, hInt (r j) hr, finiteCircularExteriorMove, finiteCircularReferenceMove, hc]
    unfold finiteCircularInteraction W finiteCircularExteriorRow
    ring
  change |finiteCircularExteriorMove (size n) Λ r d η - finiteCircularReferenceMove Λ (r j) V η| < ε
  rw [hDiff]
  calc
    _ ≤ |∫ x in Λ.carrier, e x ∂η.measure| + |∫ x in Λ.carrier, e x ∂(r j).measure| := abs_sub _ _
    _ ≤ (j : ℝ) * δ + (j : ℝ) * δ := add_le_add (hErr η hη) (hErr (r j) hr)
    _ < ε := by
      dsimp only [δ]
      rw [← add_mul, ← mul_div_assoc]
      apply (div_lt_iff₀ (by positivity : 0 < 1 + 2 * (j : ℝ))).mpr
      linarith

/-- Pathwise canonical resampling follows directly from uniform convergence of
gauged single-particle exterior potentials and their limiting representation. -/
theorem tendsto_finiteCircular_resampling_of_canonical_rows {β : ℝ} (hβ : 0 < β)
    (Λ : Window) {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre Λ.carrier j)
    {size : ℕ → ℕ} (hSize : Tendsto size atTop atTop) {γN : ℕ → Configuration}
    {γ : Configuration} {M : Configuration → ℝ} (hM : IsMoveLimit Λ γ M)
    (hCount : ∀ᶠ n in atTop, (γN n).count Λ.carrier = γ.count Λ.carrier)
    (hExt : Tendsto (fun n => (γN n).restrict Λ.carrierᶜ Λ.measurable.compl) atTop
      (𝓝 (γ.restrict Λ.carrierᶜ Λ.measurable.compl)))
    {c : ℕ → ℝ} {V : ℝ → ℝ}
    (hRows : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Λ.carrier,
      |finiteCircularExteriorRow (size n) Λ (exteriorCountDatum Λ (γN n)).1 x - c n - V x| < ε)
    (hRepresent : ∀ η ∈ Configuration.fibre Λ.carrier (γ.count Λ.carrier),
      finiteCircularReferenceMove Λ (r (γ.count Λ.carrier)) V η =
        M η - M (r (γ.count Λ.carrier)))
    {F : Configuration → ℝ} (hFm : Measurable F) (hF : Continuous F)
    (hBound : Bornology.IsBounded (range F)) :
    Tendsto (fun n => ∫ η, F (η.add ((γN n).restrict Λ.carrierᶜ Λ.measurable.compl))
        ∂finiteCircularInteriorKernel β (size n) Λ r (γN n)) atTop
      (𝓝 (∫ η, F (η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl))
        ∂windowDescentInteriorKernel β Λ r γ)) := by
  apply tendsto_finiteCircular_resampling_of_canonical_move hβ Λ hr hSize hM hCount hExt _ hFm hF hBound
  intro ε hε
  filter_upwards [finiteCircularExteriorMove_uniform_of_rows Λ (hr _) hCount hRows ε hε] with n hn η hη
  rw [← hRepresent η hη]
  exact hn η hη

end
end SineBetaDLR
end
