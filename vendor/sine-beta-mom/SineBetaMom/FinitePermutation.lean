module

public import SineBetaMom.FiniteLaws
public import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace SineBetaMom

private def orderedPairIndices (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter (fun ij => ij.1 < ij.2)

private theorem pairProduct_eq_prod_orderedPairIndices {N : ℕ} (f : Fin N → Fin N → ℝ) :
    pairProduct f = ∏ p ∈ orderedPairIndices N, f p.1 p.2 := by
  rw [orderedPairIndices, Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
  rfl

private def sortPair {N : ℕ} (p : Fin N × Fin N) : Fin N × Fin N :=
  (min p.1 p.2, max p.1 p.2)

private theorem sortPair_of_le {N : ℕ} {a b : Fin N} (hab : a ≤ b) :
    sortPair (a,b) = (a,b) := by simp [sortPair, min_eq_left hab, max_eq_right hab]

private theorem sortPair_of_ge {N : ℕ} {a b : Fin N} (hab : b ≤ a) :
    sortPair (a,b) = (b,a) := by simp [sortPair, min_eq_right hab, max_eq_left hab]

private theorem sortPair_lt {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    (sortPair (a,b)).1 < (sortPair (a,b)).2 := by
  rcases lt_or_gt_of_ne hab with h | h
  · simpa [sortPair_of_le h.le] using h
  · simpa [sortPair_of_ge h.le] using h

private def permuteOrderedPair {N : ℕ} (σ : Equiv.Perm (Fin N)) (p : Fin N × Fin N) :
    Fin N × Fin N := sortPair (σ p.1, σ p.2)

private theorem permuteOrderedPair_mem {N : ℕ} (σ : Equiv.Perm (Fin N)) {p : Fin N × Fin N}
    (hp : p ∈ orderedPairIndices N) : permuteOrderedPair σ p ∈ orderedPairIndices N := by
  have h : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sortPair_lt (fun hh => h.ne (σ.injective hh))⟩

private theorem permuteOrderedPair_inv {N : ℕ} (σ : Equiv.Perm (Fin N)) {p : Fin N × Fin N}
    (hp : p ∈ orderedPairIndices N) : permuteOrderedPair σ.symm (permuteOrderedPair σ p) = p := by
  obtain ⟨a,b⟩ := p
  have h : a < b := (Finset.mem_filter.mp hp).2
  have he : σ a ≠ σ b := fun hh => h.ne (σ.injective hh)
  unfold permuteOrderedPair
  rcases lt_or_gt_of_ne he with hσ | hσ
  · rw [sortPair_of_le hσ.le]
    simpa using (sortPair_of_le h.le)
  · rw [sortPair_of_ge hσ.le]
    simpa using (sortPair_of_ge h.le)

/-- Symmetric pair products are invariant under relabelling. -/
theorem pairProduct_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (f : Fin N → Fin N → ℝ)
    (hf : ∀ i j, f i j = f j i) :
    pairProduct (fun i j => f (σ i) (σ j)) = pairProduct f := by
  simp only [pairProduct_eq_prod_orderedPairIndices]
  refine Finset.prod_bij (fun p _ => permuteOrderedPair σ p)
    (fun _ hp => permuteOrderedPair_mem σ hp) ?_ ?_ ?_
  · intro a ha b hb hab
    simpa [permuteOrderedPair_inv σ ha, permuteOrderedPair_inv σ hb] using
      congrArg (permuteOrderedPair σ.symm) hab
  · intro b hb
    exact ⟨permuteOrderedPair σ.symm b, permuteOrderedPair_mem σ.symm hb, by
      simpa using permuteOrderedPair_inv σ.symm hb⟩
  · intro p hp
    unfold permuteOrderedPair
    by_cases h : σ p.1 ≤ σ p.2
    · rw [sortPair_of_le h]
    · rw [sortPair_of_ge (le_of_not_ge h)]
      exact hf _ _

theorem circularWeight_perm {N : ℕ} (β : ℝ) (σ : Equiv.Perm (Fin N)) (θ : Angles N) :
    circularWeight β (θ ∘ σ) = circularWeight β θ := by
  unfold circularWeight
  exact pairProduct_perm σ (fun i j => ‖unitPoint (θ i) - unitPoint (θ j)‖ ^ β)
    (fun i j => by rw [norm_sub_rev])

theorem measurePreserving_permuteAngles {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun θ : Angles N => θ ∘ σ) (anglesVolume N) (anglesVolume N) := by
  have h := measurePreserving_piCongrLeft (fun _ => angleVolume) σ.symm
  unfold anglesVolume
  convert h using 1
  funext θ i
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

/-- The finite circular law is exchangeable in its labels. -/
theorem measurePreserving_permuteCircularLaw {β : ℝ} (hβ : 0 ≤ β) {N : ℕ}
    (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun θ : Angles N => θ ∘ σ) (circularLaw β N) (circularLaw β N) := by
  let ρ (θ : Angles N) := ENNReal.ofReal (circularWeight β θ / circularZ β N)
  have hρ : Measurable ρ := ((continuous_circularWeight hβ N).measurable.div_const _).ennreal_ofReal
  have h := measurePreserving_permuteAngles σ
  have hp : ρ ∘ (fun θ : Angles N => θ ∘ σ) = ρ := by
    funext θ
    change ENNReal.ofReal (circularWeight β (θ ∘ σ) / circularZ β N) = _
    rw [circularWeight_perm]
  exact ⟨h.measurable, by
    change ((anglesVolume N).withDensity ρ).map (fun θ => θ ∘ σ) = (anglesVolume N).withDensity ρ
    ext A hA
    rw [Measure.map_apply h.measurable hA, withDensity_apply _ (h.measurable hA),
      withDensity_apply _ hA]
    have hh := h.setLIntegral_comp_preimage hA hρ
    change (∫⁻ θ in (fun θ : Angles N => θ ∘ σ) ⁻¹' A,
      (ρ ∘ fun θ : Angles N => θ ∘ σ) θ ∂anglesVolume N) = _ at hh
    rwa [hp] at hh⟩

end SineBetaMom

end
