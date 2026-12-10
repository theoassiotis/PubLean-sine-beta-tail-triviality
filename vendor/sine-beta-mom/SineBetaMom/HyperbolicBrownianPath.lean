module

public import SineBetaMom.HyperbolicLimitPath
public import SineBetaMom.BrownianGrowthHolder
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace SineBetaMom

/-- Real extension of a nonnegative-time Brownian path, used only at
nonnegative physical times in the limiting hyperbolic path. -/
def extendOneSidedPath (p : OneSidedRealPath) (u : ℝ) : ℝ := p u.toNNReal

theorem continuous_extendOneSidedPath (p : OneSidedRealPath) : Continuous (extendOneSidedPath p) :=
  p.continuous.comp continuous_real_toNNReal

theorem tendsto_div_extendOneSidedPath {p : OneSidedRealPath}
    (h : Tendsto (fun u : ℝ≥0 => p u / (u:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun u : ℝ => extendOneSidedPath p u / u) atTop (𝓝 0) := by
  have hT : Tendsto Real.toNNReal atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b:ℝ)] with u hu
    exact (Real.le_toNNReal_iff_coe_le ((NNReal.coe_nonneg b).trans hu)).mpr hu
  refine (h.comp hT).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  rw [Function.comp_apply, Real.coe_toNNReal _ hu]
  rfl

private theorem holder_extendOneSidedPath {p : OneSidedRealPath}
    (h : ∀ α : ℝ≥0, (α:ℝ) < 1/2 → ∀ T : ℝ≥0,
      ∃ C : ℝ≥0, HolderOnWith C α (fun u => p u) (Iic T)) :
    ∀ ρ : ℝ, 0 < ρ → ρ < 1/2 → ∀ L ≥ 0,
      ∃ C ≥ 0, ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
        |extendOneSidedPath p s-extendOneSidedPath p t| ≤ C*|s-t|^ρ := by
  intro ρ hρ hρ₂ L hL
  obtain ⟨C,hC⟩ := h ρ.toNNReal (by rwa [Real.coe_toNNReal _ hρ.le]) L.toNNReal
  refine ⟨C, C.coe_nonneg, fun s hs t ht => ?_⟩
  have hs' : s.toNNReal ∈ Iic L.toNNReal := Real.toNNReal_mono hs.2
  have ht' : t.toNNReal ∈ Iic L.toNNReal := Real.toNNReal_mono ht.2
  have h' := hC.dist_le hs' ht'
  change dist (p s.toNNReal) (p t.toNNReal) ≤ (C:ℝ) *
    dist (s.toNNReal:ℝ) (t.toNNReal:ℝ) ^ (ρ.toNNReal:ℝ) at h'
  simpa only [extendOneSidedPath, Real.dist_eq, Real.coe_toNNReal _ hs.1, Real.coe_toNNReal _ ht.1,
    Real.coe_toNNReal _ hρ.le] using h'

/-- The Brownian hyperbolic limit satisfies the exact endpoint estimates on
one full-measure event, with every permissible fixed choice of exponent. -/
theorem ae_diracPathBounds_hyperbolicBrownian {μ ν : Measure OneSidedRealPath}
    (hμ : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    (hν : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) ν)
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) :
    ∀ᵐ p ∂μ.prod ν, ∀ η : ℝ, 0 < η → η < hyperbolicDecayRate β δ →
      ∃ κ ≥ 1, DiracPathBounds (hyperbolicLimitPath β δ
        (extendOneSidedPath p.1) (extendOneSidedPath p.2)) 0
        (hyperbolicDecayRate β δ-η) (hyperbolicDecayRate β δ+η)
        (hyperbolicDecayRate β δ-η) κ := by
  have hA : ∀ᵐ p ∂μ.prod ν, Tendsto (fun u : ℝ≥0 => p.1 u/(u:ℝ)) atTop (𝓝 0) :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae (ae_oneSidedBrownian_sublinear hμ)
  have hB : ∀ᵐ p ∂μ.prod ν, ∀ α : ℝ≥0, (α:ℝ) < 1/2 → ∀ T : ℝ≥0,
      ∃ C : ℝ≥0, HolderOnWith C α (fun u => p.2 u) (Iic T) :=
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae (ae_oneSidedBrownian_holderOn_all hν)
  filter_upwards [hA,hB] with p hp hq
  intro η hη hη'
  exact exists_diracPathBounds_hyperbolicLimit hβ hδ hη hη' (continuous_extendOneSidedPath p.1)
    (tendsto_div_extendOneSidedPath hp) (holder_extendOneSidedPath hq)

end SineBetaMom

end
