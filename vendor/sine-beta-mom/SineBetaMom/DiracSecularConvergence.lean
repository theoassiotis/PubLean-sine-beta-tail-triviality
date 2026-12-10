module

public import SineBetaMom.CompactSpectrumStabilityDirac
public import SineBetaMom.DiracResolventConvergence

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace SineBetaMom

/-- The normalized resolvent product for a path satisfying Li–Valkó's
deterministic bounds. The bounds yield a square-integrable kernel. -/
noncomputable def diracSecularOfPathBounds {P : DiracPath} {N : ℕ} {c₁ c₂ c₃ κ : ℝ}
    (hκ : 0 < κ) (hc₁ : -1 < c₁) (hc₃ : 0 < c₃)
    (h13 : c₁ > c₂ - 2) (h23 : c₃ > c₂ - 1) (hP : DiracPathBounds P N c₁ c₂ c₃ κ)
    (hx : Measurable P.x) (hy : Measurable P.y) : ℂ → ℂ :=
  diracResolventSecular P hx hy (integrable_diracResolventKernel_sq hκ hc₁ hc₃ h13 h23 hP hx hy)

/-- Li–Valkó's deterministic path estimates give compact-open convergence of
the trace-normalized resolvent products. Finite sizes are indexed from one. -/
theorem tendstoLocallyUniformly_diracSecularOfPathBounds {P : ℕ → DiracPath} {Q : DiracPath}
    {c₁ c₂ c₃ κ : ℝ} (hκ : 0 < κ) (hc₁ : -1 < c₁) (hc₃ : 0 < c₃)
    (h13 : c₁ > c₂ - 2) (h23 : c₃ > c₂ - 1)
    (hP : ∀ N, 0 < N → DiracPathBounds (P N) N c₁ c₂ c₃ κ)
    (hQ : DiracPathBounds Q 0 c₁ c₂ c₃ κ)
    (hXP : ∀ n, Measurable (P n).x) (hYP : ∀ n, Measurable (P n).y)
    (hXQ : Measurable Q.x) (hYQ : Measurable Q.y)
    (hX : ∀ t ∈ Ico (0 : ℝ) 1, Tendsto (fun n => (P n).x t) atTop (𝓝 (Q.x t)))
    (hY : ∀ t ∈ Ico (0 : ℝ) 1, Tendsto (fun n => (P n).y t) atTop (𝓝 (Q.y t))) :
    TendstoLocallyUniformly
      (fun n : ℕ =>
        diracSecularOfPathBounds hκ hc₁ hc₃ h13 h23
          (hP (n+1) (Nat.succ_pos n)) (hXP (n+1)) (hYP (n+1)))
      (diracSecularOfPathBounds hκ hc₁ hc₃ h13 h23 hQ hXQ hYQ) atTop := by
  obtain ⟨hKernel, hTrace⟩ :=
    diracResolventKernel_integralTrace_convergence hκ hc₁ hc₃ h13 h23 hP hQ hXP hYP hXQ hYQ hX hY
  exact tendstoLocallyUniformly_diracResolventSecular
    (P := fun n => P (n+1)) (fun n => hXP (n+1)) (fun n => hYP (n+1)) hXQ hYQ
    (fun n => integrable_diracResolventKernel_sq hκ hc₁ hc₃ h13 h23
      (hP (n+1) (Nat.succ_pos n)) (hXP (n+1)) (hYP (n+1)))
    (integrable_diracResolventKernel_sq hκ hc₁ hc₃ h13 h23 hQ hXQ hYQ)
    (hKernel.comp (tendsto_add_atTop_nat 1)) (hTrace.comp (tendsto_add_atTop_nat 1))

end SineBetaMom

end
