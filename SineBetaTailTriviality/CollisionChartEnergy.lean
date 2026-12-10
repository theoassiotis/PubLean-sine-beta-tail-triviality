module

public import SineBetaTailTriviality.CollisionTubeMeasure
public import SineBetaTailTriviality.ParticleEnergyMeasurable
public import SineBetaTailTriviality.SectorGradient
public import SineBetaTailTriviality.Diffusion
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

noncomputable section

local instance collisionChartVagueTopology : TopologicalSpace Configuration := Configuration.vagueTopology

/-- The full configuration along a one-sided gap slice. -/
def collisionSliceConfiguration {m : ℕ} (ξ : Configuration) (z : ℝ) (u : Fin m → ℝ)
    (t : ℝ) : Configuration :=
  ξ.add (Configuration.ofTuple (collisionTubeTuple m z t u))

theorem collisionTubeTuple_one (m : ℕ) (z t : ℝ) (u : Fin m → ℝ) :
    collisionTubeTuple m z t u 1 = z + t := by
  rw [show (1 : Fin (m + 2)) = (0 : Fin (m + 1)).succ by apply Fin.ext; simp]
  rfl

theorem collisionTubeTuple_eq_update (m : ℕ) (z s t : ℝ) (u : Fin m → ℝ) :
    collisionTubeTuple m z s u = Function.update (collisionTubeTuple m z t u) 1 (z + s) := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · rw [Function.update_of_ne (by simp)]
    rfl
  · rw [show (0 : Fin (m + 1)).succ = (1 : Fin (m + 2)) by apply Fin.ext; simp,
      Function.update_self, collisionTubeTuple_one]
  · rw [Function.update_of_ne (by
      intro h
      have hv := congrArg Fin.val h
      simp at hv)]
    rfl

theorem measurable_collisionSliceConfiguration (m : ℕ) :
    Measurable (fun p : (Configuration × (ℝ × (Fin m → ℝ))) × ℝ =>
      collisionSliceConfiguration p.1.1 p.1.2.1 p.1.2.2 p.2) :=
  Configuration.measurable_add.comp (measurable_fst.fst.prodMk
    ((Configuration.measurable_ofTuple (m + 2)).comp
      ((continuous_collisionTubeTuple m).measurable.comp
        ((measurable_fst.snd.fst.prodMk measurable_snd).prodMk measurable_fst.snd.snd))))

private theorem continuous_add_fixed_configuration (ξ : Configuration) :
    Continuous (fun η : Configuration => ξ.add η) := by
  apply continuous_iInf_rng.mpr
  intro f
  apply continuous_induced_rng.mpr
  have h : (fun η : Configuration => ∫ x, f.val x ∂(ξ.add η).measure) =
      fun η : Configuration => (∫ x, f.val x ∂ξ.measure) + ∫ x, f.val x ∂η.measure := by
    funext η
    exact integral_add_measure (f.property.1.integrable_of_hasCompactSupport f.property.2)
      (f.property.1.integrable_of_hasCompactSupport f.property.2)
  change Continuous (fun η : Configuration => ∫ x, f.val x ∂(ξ.add η).measure)
  rw [h]
  exact continuous_const.add (Configuration.continuous_integral_test f.val f.property.1 f.property.2)

theorem continuous_collisionSliceConfiguration {m : ℕ} (ξ : Configuration) (z : ℝ)
    (u : Fin m → ℝ) : Continuous (collisionSliceConfiguration ξ z u) :=
  (continuous_add_fixed_configuration ξ).comp ((Configuration.continuous_ofTuple _).comp
    ((continuous_collisionTubeTuple m).comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)))

theorem collisionSliceConfiguration_zero_mem {m : ℕ} (ξ : Configuration) (z : ℝ)
    (u : Fin m → ℝ) : collisionSliceConfiguration ξ z u 0 ∈ collisionSet := by
  refine ⟨z, ?_⟩
  change 2 ≤ (ξ.measure + ∑ i, Measure.dirac (collisionTubeTuple m z 0 u i)) {z}
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h₀ : collisionTubeTuple m z 0 u 0 = z := rfl
  have h₁ : collisionTubeTuple m z 0 u (0 : Fin (m + 1)).succ = z := by
    rw [show (0 : Fin (m + 1)).succ = (1 : Fin (m + 2)) by apply Fin.ext; simp,
      collisionTubeTuple_one, add_zero]
  simp only [h₀, h₁, Measure.add_apply, Measure.dirac_apply_of_mem (mem_singleton z)]
  calc
    2 = (1 : ℝ≥0∞) + 1 := by norm_num
    _ ≤ ξ.measure {z} + (1 + (1 + _)) := by
      exact (add_le_add le_rfl (le_add_right le_rfl)).trans (le_add_of_nonneg_left bot_le)

/-- Every open neighborhood of the collision set contains an initial segment of each slice. -/
theorem exists_collisionSlice_Icc_subset {O : Set Configuration} (hO : IsOpen O)
    (hCover : collisionSet ⊆ O) {d : ℝ} (hd : 0 < d) {m : ℕ}
    (ξ : Configuration) (z : ℝ) (u : Fin m → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ d ∧ ∀ t ∈ Icc 0 δ, collisionSliceConfiguration ξ z u t ∈ O := by
  have hNear : collisionSliceConfiguration ξ z u ⁻¹' O ∈ 𝓝 (0 : ℝ) :=
    (hO.preimage (continuous_collisionSliceConfiguration ξ z u)).mem_nhds
      (hCover (collisionSliceConfiguration_zero_mem ξ z u))
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  refine ⟨min d (r / 2), lt_min hd (by positivity), min_le_left _ _, ?_⟩
  intro t ht
  apply hBall
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  exact (ht.2.trans (min_le_right _ _)).trans_lt (by linarith)

theorem collisionSlice_smoothLocal {F : Configuration → ℝ} (hF : SmoothLocal F)
    {s d : ℝ} (hs : 0 < s) {m : ℕ} (ξ : Configuration)
    (hξ : ξ ∈ Configuration.Inside (Ioo (-s) s)ᶜ) (z : ℝ) (u : Fin m → ℝ)
    (hInside : ∀ t ∈ Icc 0 d, ∀ i, collisionTubeTuple m z t u i ∈ Ioo (-s) s) :
    (∀ t ∈ Icc 0 d, HasDerivAt (fun t => F (collisionSliceConfiguration ξ z u t))
      (particleGradient F (collisionSliceConfiguration ξ z u t) (z + t)) t) ∧
    ContinuousOn (fun t => particleGradient F (collisionSliceConfiguration ξ z u t) (z + t))
      (Icc 0 d) := by
  let U : Set (Fin (m + 2) → ℝ) := {x | ∀ i, x i ∈ Ioo (-s) s}
  let g := fun x : Fin (m + 2) → ℝ => F (ξ.add (Configuration.ofTuple x))
  let x := fun t => collisionTubeTuple m z t u
  let b : Fin (m + 2) → ℝ := Pi.single 1 1
  have hU : IsOpen U := by
    rw [show U = Set.univ.pi (fun _ => Ioo (-s) s) by ext v; simp [U]]
    exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  have hG : ContDiffOn ℝ ∞ g U := hF.2.2 s hs ξ hξ (m + 2)
  have hX (t : ℝ) : HasDerivAt x b t := by
    have hAdd : HasDerivAt (fun w : ℝ => z + w) 1 t := (hasDerivAt_id t).const_add z
    have ha := (hasDerivAt_update (x t) (1 : Fin (m + 2)) (z + t)).scomp t
      hAdd
    have heq : (Function.update (x t) (1 : Fin (m + 2)) ∘ fun w : ℝ => z + w) = x :=
      funext (fun w => (collisionTubeTuple_eq_update m z w t u).symm)
    simpa only [heq, one_smul] using ha
  have hDeriv (t : ℝ) (ht : t ∈ Icc 0 d) :
      particleGradient F (collisionSliceConfiguration ξ z u t) (z + t) =
        fderiv ℝ g (x t) b := by
    rw [← collisionTubeTuple_one m z t u]
    exact particleGradient_eq_sector_fderiv_of_smoothLocal hF hs ξ hξ _ (hInside t ht) _
  constructor
  · intro t ht
    rw [hDeriv t ht]
    have hDiff := (hG.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hInside t ht))
    exact hDiff.hasFDerivAt.comp_hasDerivAt t (hX t)
  · apply ContinuousOn.congr
      (((hG.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const).comp
        (fun t ht => (hX t).continuousAt.continuousWithinAt) hInside)
    exact hDeriv

/-- The slice uses one labelled particle, so its square derivative is bounded by the full counting energy. -/
theorem collisionSlice_particleEnergy_le (F : Configuration → ℝ) {m : ℕ}
    (ξ : Configuration) (z : ℝ) (u : Fin m → ℝ) (t : ℝ) :
    ENNReal.ofReal (particleGradient F (collisionSliceConfiguration ξ z u t) (z + t) ^ 2) ≤
      ∫⁻ y, ENNReal.ofReal (|particleGradient F (collisionSliceConfiguration ξ z u t) y| ^ 2)
        ∂(collisionSliceConfiguration ξ z u t).measure := by
  let x := collisionTubeTuple m z t u
  let G := fun i => ENNReal.ofReal (|deriv (fun y =>
    F (ξ.add (Configuration.ofTuple (Function.update x i y)))) (x i)| ^ 2)
  have h := (Finset.single_le_sum (f := G) (fun _ _ => zero_le) (Finset.mem_univ 1)).trans
    (sector_gradient_energy_le F ξ x)
  rw [show G 1 = ENNReal.ofReal (particleGradient F (collisionSliceConfiguration ξ z u t) (z + t) ^ 2) by
    dsimp only [G]
    rw [← particleGradient_eq_sector_deriv, sq_abs, show x 1 = z + t from collisionTubeTuple_one m z t u]
    rfl] at h
  exact h

end

end SineBetaTailTriviality

end
