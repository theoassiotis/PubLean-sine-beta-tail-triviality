module

public import SineBetaDLR.CanonicalDLR

@[expose] public section

open MeasureTheory Set
open scoped Classical ENNReal

namespace SineBetaDLR

noncomputable section

/-- The convention from Sections 1.3 and 3 gives an empty interval at zero. -/
def box (L : ℝ) : Set ℝ :=
  if 0 < L then Icc 0 L else ∅

def Configuration.empty : Configuration :=
  Configuration.ofTuple (n := 0) Fin.elim0

def Configuration.dilate (a : ℝ) (ha : 0 < a) (γ : Configuration) : Configuration where
  measure := γ.measure.map (fun x => a * x)
  naturalMass s hs hb := by
    have hf : Measurable (fun x : ℝ => a * x) := measurable_id.const_mul a
    rw [Measure.map_apply hf hs]
    apply γ.naturalMass _ (hf hs)
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
    refine isBounded_iff_forall_norm_le.mpr ⟨C / a, fun x hx => ?_⟩
    have hax : a * x ∈ s := hx
    have h := hC (a * x) hax
    apply (le_div_iff₀ ha).mpr
    simpa [norm_mul, Real.norm_eq_abs, abs_of_pos ha, mul_comm a] using h

def intervalPotential (L u : ℝ) : ℝ :=
  ∫ v in box L, logKernel (u - v)

def backgroundEnergy (L : ℝ) : ℝ :=
  ∫ u in box L, intervalPotential L u

/-- Definition 2.3. The atomic term counts ordered pairs. Since `g(0)=0`,
the removed diagonal contributes zero for the simple configurations. -/
def intrinsicEnergy (L : ℝ) (η : Configuration) : EReal :=
  if η ∈ Configuration.Inside (box L) ∧ η.Simple then
    ((∫ u, ∫ v, logKernel (u - v) ∂η.measure ∂η.measure) -
      2 * (∫ u, intervalPotential L u ∂η.measure) + backgroundEnergy L : ℝ)
  else ⊤

def dilationStatistic (L : ℝ) (ζ : Configuration) : ℝ :=
  (∫ u, intervalPotential L u ∂ζ.measure) - backgroundEnergy L

/-- Lemma 3.1, positive-count sector. -/
def lemma_3_1_positive : Prop :=
  ∀ (L : ℝ) (hL : 0 < L) (n : ℕ) (hn : 0 < n) (ζ : Configuration),
    ζ ∈ Configuration.fibre (box n) n → ζ.Simple →
    let D := (n : ℝ) - L
    let a := L / (n : ℝ)
    let η := ζ.dilate a (div_pos hL (Nat.cast_pos.mpr hn))
    intrinsicEnergy L η + ((D ^ 2 * Real.log L : ℝ) : EReal) =
      intrinsicEnergy n ζ +
        ((2 * D / (n : ℝ) * dilationStatistic n ζ +
          (3 / 2 : ℝ) * D ^ 2 + (n : ℝ) * Real.log a : ℝ) : EReal)

/-- Section 3's empty configuration convention and its direct energy identity. -/
def lemma_3_1_empty : Prop :=
  intrinsicEnergy 0 Configuration.empty = 0 ∧
  dilationStatistic 0 Configuration.empty = 0 ∧
  ∀ L : ℝ, 0 < L →
    intrinsicEnergy L Configuration.empty + ((L ^ 2 * Real.log L : ℝ) : EReal) =
      (((3 / 2 : ℝ) * L ^ 2 : ℝ) : EReal)

end

end SineBetaDLR

end
