module

public import SineBetaTailTriviality.CompactDeformation

@[expose] public section

open Set
open scoped NNReal

namespace SineBetaTailTriviality

/-- The best Lipschitz constant of a real function. For a Lipschitz function,
the infimum is attained. -/
noncomputable def leastLipschitzBound (φ : ℝ → ℝ) : ℝ≥0 :=
  sInf {K : ℝ≥0 | LipschitzWith K φ}

theorem leastLipschitzBound_le {φ : ℝ → ℝ} {K : ℝ≥0} (hK : LipschitzWith K φ) :
    leastLipschitzBound φ ≤ K :=
  csInf_le' (show K ∈ {L : ℝ≥0 | LipschitzWith L φ} from hK)

theorem lipschitzWith_leastLipschitzBound {φ : ℝ → ℝ} {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith (leastLipschitzBound φ) φ := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases hxy : x = y
  · subst y
    simp
  have hPos : 0 < dist x y := dist_pos.mpr hxy
  let q := dist (φ x) (φ y) / dist x y
  have hq : 0 ≤ q := div_nonneg dist_nonneg hPos.le
  have h : q.toNNReal ≤ leastLipschitzBound φ := by
    apply le_csInf ⟨K, hK⟩
    intro L hL
    change LipschitzWith L φ at hL
    have hqL : q ≤ (L : ℝ) := (div_le_iff₀ hPos).2 (hL.dist_le_mul x y)
    exact NNReal.coe_le_coe.mp (by rwa [Real.coe_toNNReal _ hq])
  have h' := NNReal.coe_le_coe.mpr h
  rw [Real.coe_toNNReal _ hq] at h'
  exact (div_le_iff₀ hPos).1 h'

theorem isLeast_lipschitzBounds {φ : ℝ → ℝ} {K : ℝ≥0} (hK : LipschitzWith K φ) :
    IsLeast {L : ℝ≥0 | LipschitzWith L φ} (leastLipschitzBound φ) :=
  ⟨lipschitzWith_leastLipschitzBound hK, fun _ hL => leastLipschitzBound_le hL⟩

theorem lipschitzWith_iff_leastLipschitzBound_le {φ : ℝ → ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K φ) (L : ℝ≥0) :
    LipschitzWith L φ ↔ leastLipschitzBound φ ≤ L :=
  ⟨leastLipschitzBound_le, (lipschitzWith_leastLipschitzBound hK).weaken⟩

/-- Equip a compactly supported function with its best Lipschitz constant,
regardless of the bound initially supplied as evidence of Lipschitz continuity. -/
noncomputable def CompactLipschitzDeformation.ofCompactSupportLeast (φ : ℝ → ℝ) {K : ℝ≥0}
    (hφ : HasCompactSupport φ) (hK : LipschitzWith K φ) : CompactLipschitzDeformation :=
  CompactLipschitzDeformation.ofCompactSupport φ (leastLipschitzBound φ) hφ
    (lipschitzWith_leastLipschitzBound hK)

@[simp] theorem CompactLipschitzDeformation.ofCompactSupportLeast_toFun (φ : ℝ → ℝ)
    {K : ℝ≥0} (hφ : HasCompactSupport φ) (hK : LipschitzWith K φ) :
    (CompactLipschitzDeformation.ofCompactSupportLeast φ hφ hK).toFun = φ := rfl

@[simp] theorem CompactLipschitzDeformation.ofCompactSupportLeast_lip (φ : ℝ → ℝ)
    {K : ℝ≥0} (hφ : HasCompactSupport φ) (hK : LipschitzWith K φ) :
    (CompactLipschitzDeformation.ofCompactSupportLeast φ hφ hK).lip = leastLipschitzBound φ := rfl

end SineBetaTailTriviality

end
