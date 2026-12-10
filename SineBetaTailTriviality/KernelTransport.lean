module

public import Mathlib.Probability.Kernel.RadonNikodym
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Tactic

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SineBetaTailTriviality

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A jointly measurable conditional density restricted to its exterior fiber is measurable. -/
theorem measurable_diagonalDensity {q : Y → X → ℝ≥0∞}
    (hq : Measurable (fun p : Y × X => q p.1 p.2))
    {ε : X → Y} (hε : Measurable ε) : Measurable (fun x => q (ε x) x) :=
  hq.comp (hε.prodMk measurable_id)

/-- Conditional density identities glue to a global density identity when the conditioning
coordinate can be recovered almost surely from each conditional measure. -/
theorem bind_eq_withDensity_of_fiber {μ : Measure Y} {κ η : Kernel Y X}
    {ε : X → Y} (hε : Measurable ε) {q : Y → X → ℝ≥0∞}
    (hq : Measurable (fun p : Y × X => q p.1 p.2))
    (hsupport : ∀ᵐ y ∂μ, ∀ᵐ x ∂κ y, ε x = y)
    (hfiber : ∀ᵐ y ∂μ, η y = (κ y).withDensity (q y)) :
    μ.bind η = (μ.bind κ).withDensity (fun x => q (ε x) x) := by
  have hd := measurable_diagonalDensity hq hε
  ext s hs
  rw [Measure.bind_apply hs η.aemeasurable, withDensity_apply _ hs,
    ← lintegral_indicator hs,
    Measure.lintegral_bind κ.aemeasurable (hd.indicator hs).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hsupport, hfiber] with y hy hfy
  rw [hfy, withDensity_apply _ hs, lintegral_indicator hs]
  apply setLIntegral_congr_fun_ae hs
  filter_upwards [hy] with x hx
  intro _
  rw [hx]

/-- Almost everywhere equality of measurable conditional ratios remains true after selecting
the exterior coordinate of the sampled point. -/
theorem ae_diagonalDensity_eq_of_fiber {μ : Measure Y} {κ : Kernel Y X}
    {ε : X → Y} (hε : Measurable ε) {q r : Y → X → ℝ≥0∞}
    (hq : Measurable (fun p : Y × X => q p.1 p.2))
    (hr : Measurable (fun p : Y × X => r p.1 p.2))
    (hsupport : ∀ᵐ y ∂μ, ∀ᵐ x ∂κ y, ε x = y)
    (heq : ∀ᵐ y ∂μ, q y =ᵐ[κ y] r y) :
    (fun x => q (ε x) x) =ᵐ[μ.bind κ] (fun x => r (ε x) x) := by
  apply Measure.ae_comp_of_ae_ae
    (measurableSet_eq_fun (measurable_diagonalDensity hq hε) (measurable_diagonalDensity hr hε))
  filter_upwards [hsupport, heq] with y hy hqy
  filter_upwards [hy, hqy] with x hx hqx
  simpa only [hx] using hqx

section KernelRN

variable [MeasurableSpace.CountableOrCountablyGenerated Y X]

/-- The global density obtained by evaluating a kernel Radon--Nikodym derivative on the
recovered exterior coordinate. -/
noncomputable def kernelTransportDensity (κ η : Kernel Y X) (ε : X → Y) (x : X) : ℝ≥0∞ :=
  Kernel.rnDeriv η κ (ε x) x

theorem measurable_kernelTransportDensity (κ η : Kernel Y X)
    {ε : X → Y} (hε : Measurable ε) : Measurable (kernelTransportDensity κ η ε) :=
  measurable_diagonalDensity (Kernel.measurable_rnDeriv η κ) hε

/-- A measurable global candidate for the conditional density agrees with the canonical
glued density if it agrees almost everywhere in each conditional measure. -/
theorem kernelTransportDensity_ae_eq_of_fiber {μ : Measure Y} {κ η : Kernel Y X}
    {ε : X → Y} (hε : Measurable ε) {w : X → ℝ≥0∞} (hw : Measurable w)
    (hsupport : ∀ᵐ y ∂μ, ∀ᵐ x ∂κ y, ε x = y)
    (heq : ∀ᵐ y ∂μ, Kernel.rnDeriv η κ y =ᵐ[κ y] w) :
    kernelTransportDensity κ η ε =ᵐ[μ.bind κ] w := by
  apply Measure.ae_comp_of_ae_ae
    (measurableSet_eq_fun (measurable_kernelTransportDensity κ η hε) hw)
  filter_upwards [hsupport, heq] with y hy hqy
  filter_upwards [hy, hqy] with x hx hqx
  simpa only [kernelTransportDensity, hx] using hqx

/-- Kernel Radon--Nikodym derivatives glue without choosing another density version. -/
theorem bind_eq_withDensity_kernelRN {μ : Measure Y} {κ η : Kernel Y X}
    [IsFiniteKernel κ] [IsFiniteKernel η]
    {ε : X → Y} (hε : Measurable ε)
    (hsupport : ∀ᵐ y ∂μ, ∀ᵐ x ∂κ y, ε x = y)
    (hac : ∀ᵐ y ∂μ, η y ≪ κ y) :
    μ.bind η = (μ.bind κ).withDensity (kernelTransportDensity κ η ε) := by
  apply bind_eq_withDensity_of_fiber hε (Kernel.measurable_rnDeriv η κ) hsupport
  filter_upwards [hac] with y hy
  have he := Kernel.withDensity_rnDeriv_eq hy
  rw [Kernel.withDensity_apply _ (Kernel.measurable_rnDeriv η κ)] at he
  exact he.symm

/-- The kernel-derived density is a version of the global Radon--Nikodym derivative. -/
theorem kernelTransportDensity_ae_eq_rnDeriv {μ : Measure Y} [IsFiniteMeasure μ]
    {κ η : Kernel Y X} [IsFiniteKernel κ] [IsFiniteKernel η]
    {ε : X → Y} (hε : Measurable ε)
    (hsupport : ∀ᵐ y ∂μ, ∀ᵐ x ∂κ y, ε x = y)
    (hac : ∀ᵐ y ∂μ, η y ≪ κ y) :
    kernelTransportDensity κ η ε =ᵐ[μ.bind κ] (μ.bind η).rnDeriv (μ.bind κ) := by
  rw [bind_eq_withDensity_kernelRN hε hsupport hac]
  exact (Measure.rnDeriv_withDensity _ (measurable_kernelTransportDensity κ η hε)).symm

/-- The global change of variables formula in v1 Lemma 2.1. -/
theorem map_bind_eq_withDensity_kernelRN {μ : Measure Y} {κ : Kernel Y X}
    [IsMarkovKernel κ] {ε : X → Y} (hε : Measurable ε)
    {T : X → X} (hT : Measurable T)
    (hsupport : ∀ᵐ y ∂μ, ∀ᵐ x ∂κ y, ε x = y)
    (hac : ∀ᵐ y ∂μ, (κ.map T) y ≪ κ y) :
    (μ.bind κ).map T =
      (μ.bind κ).withDensity (kernelTransportDensity κ (κ.map T) ε) := by
  rw [Measure.map_comp μ κ hT]
  exact bind_eq_withDensity_kernelRN hε hsupport hac

/-- Identification of the global derivative with a measurable weight specified by its
almost everywhere conditional density ratios. -/
theorem map_bind_rnDeriv_ae_eq_of_fiber {μ : Measure Y} [IsFiniteMeasure μ]
    {κ : Kernel Y X} [IsMarkovKernel κ] {ε : X → Y} (hε : Measurable ε)
    {T : X → X} (hT : Measurable T) {w : X → ℝ≥0∞} (hw : Measurable w)
    (hsupport : ∀ᵐ y ∂μ, ∀ᵐ x ∂κ y, ε x = y)
    (hac : ∀ᵐ y ∂μ, (κ.map T) y ≪ κ y)
    (heq : ∀ᵐ y ∂μ, Kernel.rnDeriv (κ.map T) κ y =ᵐ[κ y] w) :
    ((μ.bind κ).map T).rnDeriv (μ.bind κ) =ᵐ[μ.bind κ] w := by
  rw [Measure.map_comp μ κ hT]
  exact (kernelTransportDensity_ae_eq_rnDeriv hε hsupport hac).symm.trans
    (kernelTransportDensity_ae_eq_of_fiber hε hw hsupport heq)

/-- The transported law is absolutely continuous with respect to the original law. -/
theorem map_bind_absolutelyContinuous {μ : Measure Y} {κ : Kernel Y X}
    [IsMarkovKernel κ] {ε : X → Y} (hε : Measurable ε)
    {T : X → X} (hT : Measurable T)
    (hsupport : ∀ᵐ y ∂μ, ∀ᵐ x ∂κ y, ε x = y)
    (hac : ∀ᵐ y ∂μ, (κ.map T) y ≪ κ y) :
    (μ.bind κ).map T ≪ μ.bind κ := by
  rw [map_bind_eq_withDensity_kernelRN hε hT hsupport hac]
  exact withDensity_absolutelyContinuous _ _

end KernelRN

end SineBetaTailTriviality
end
