module

public import SineBetaDLR.AboveTangentTriangularInterval
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace SineBetaDLR

noncomputable section

variable {X : Type*} [TopologicalSpace X]

private theorem continuous_densityPrimitive_parametric {a b : ℝ} {f : X → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    Continuous (fun p : X × ℝ => intervalDensityPrimitive a b (f p.1) p.2) := by
  apply intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ := volume) (f := fun z t => intervalDensityExtension a b (f z) t)
  change Continuous (fun p : X × ℝ => f p.1 (max a (min b p.2)))
  exact hf.comp (continuous_fst.prodMk (continuous_const.max (continuous_const.min continuous_snd)))

/-- The scalar rearrangements are jointly continuous in a continuous family of
strictly positive source and target densities. -/
theorem continuous_densityTransport_parametric {a b : ℝ} {f g : X → ℝ → ℝ}
    (hab : a ≤ b) (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hfp : ∀ p x, x ∈ Icc a b → 0 < f p x) (hgp : ∀ p x, x ∈ Icc a b → 0 < g p x) :
    Continuous (fun p : X × ℝ => intervalDensityTransport hab (hf.uncurry_left p.1).continuousOn
      (hg.uncurry_left p.1).continuousOn (hfp p.1) (hgp p.1) p.2) := by
  let T := fun p : X × ℝ => intervalDensityTransport hab (hf.uncurry_left p.1).continuousOn
    (hg.uncurry_left p.1).continuousOn (hfp p.1) (hgp p.1) p.2
  let F := fun p : X × ℝ => intervalDensityPrimitive a b (f p.1) p.2
  let G := fun p : X × ℝ => intervalDensityPrimitive a b (g p.1) p.2
  have hF : Continuous F := continuous_densityPrimitive_parametric hf
  have hG : Continuous G := continuous_densityPrimitive_parametric hg
  have hG₁ (z : ℝ) : Continuous (fun p : X × ℝ => G (p.1, z)) :=
    hG.comp (continuous_fst.prodMk continuous_const)
  have hEq (p : X × ℝ) : G (p.1, T p) = F p :=
    intervalDensityTransport_equation p.2
  have hMono (p : X) : StrictMono (fun z : ℝ => G (p, z)) :=
    strictMono_intervalDensityPrimitive hab (hg.uncurry_left p).continuousOn (hgp p)
  change Continuous T
  rw [continuous_iff_continuousAt]
  intro p
  apply tendsto_order.mpr
  constructor
  · intro z hz
    have het : G (p.1, z) < F p := hEq p ▸ hMono p.1 hz
    have hOpen := (isOpen_lt (hG₁ z) hF).mem_nhds het
    filter_upwards [hOpen] with w hw
    change G (w.1, z) < F w at hw
    rw [← hEq] at hw
    exact (hMono w.1).lt_iff_lt.mp hw
  · intro z hz
    have het : F p < G (p.1, z) := hEq p ▸ hMono p.1 hz
    have hOpen := (isOpen_lt hF (hG₁ z)).mem_nhds het
    filter_upwards [hOpen] with w hw
    change F w < G (w.1, z) at hw
    rw [← hEq] at hw
    exact (hMono w.1).lt_iff_lt.mp hw

end

end SineBetaDLR

end
