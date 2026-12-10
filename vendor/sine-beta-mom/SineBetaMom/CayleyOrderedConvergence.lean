module

public import SineBetaMom.CayleyOrderedLaw
public import SineBetaMom.CayleyConvergence
public import SineBetaMom.JacobiOperatorTransport
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- Label every row on one product extension, then take the principal
representatives of its Cayley angles. -/
noncomputable def cayleyOrderedArrayAngles {Ω : Type*} (row : (N : ℕ) → Ω → CayleyOrderedRow N)
    (N : ℕ) (p : Ω × ((n : ℕ) → AngleLabelChoice n)) : Angles N :=
  fun j => principalAngle (cayleyAngle (restoreCayleyLabels N (row N p.1, p.2 N) j))

private theorem differentiable_cayleyScaledCharacteristic {N : ℕ} (u : Angles N) :
    Differentiable ℂ (cayleyScaledCharacteristic u) := by
  unfold cayleyScaledCharacteristic
  fun_prop

/-- A compact-uniform limit of the ordered real row polynomials gives exact
finite circular Jacobi marginals and the centred limit at half the argument.
Only the row laws and almost-sure polynomial convergence are used. -/
theorem cayleyOrderedArray_finiteLaw_and_locallyUniform {β δ : ℝ}
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (row : (N : ℕ) → Ω → CayleyOrderedRow N)
    (hRows : ∀ N, 0 < N → MeasurePreserving (row N) ν (cayleyOrderedLaw β δ N))
    {f : Ω → ℂ → ℂ}
    (hLim : ∀ᵐ ω ∂ν, TendstoLocallyUniformly
      (fun N : ℕ => cayleyScaledCharacteristic (row N ω).val) (f ω) atTop) :
    (∀ N, 0 < N → MeasurePreserving (cayleyOrderedArrayAngles row N)
      (ν.prod angleLabelSequenceLaw) (jacobiLaw β δ N)) ∧
    ∀ᵐ p ∂ν.prod angleLabelSequenceLaw, TendstoLocallyUniformly
      (fun N : ℕ => centredQ (cayleyOrderedArrayAngles row N p))
      (fun z => f p.1 (z / 2)) atTop := by
  refine ⟨fun N hN => measurePreserving_orderedCayleyToJacobiAtRank hβ hδ (hRows N hN), ?_⟩
  have hProj : MeasurePreserving
      (Prod.fst : Ω × ((n : ℕ) → AngleLabelChoice n) → Ω)
      (ν.prod angleLabelSequenceLaw) ν := measurePreserving_fst
  filter_upwards [hProj.quasiMeasurePreserving.ae hLim] with p hp
  change TendstoLocallyUniformly (fun N : ℕ => cayleyScaledCharacteristic (row N p.1).val)
    (f p.1) atTop at hp
  have hf : Continuous (f p.1) := (differentiableOn_univ.mp <|
    (hp.tendstoLocallyUniformlyOn (s := univ)).differentiableOn
      (Eventually.of_forall fun N => (differentiable_cayleyScaledCharacteristic
        (row N p.1).val).differentiableOn) isOpen_univ).continuous
  let u (N : ℕ) := restoreCayleyLabels N (row N p.1, p.2 N)
  have hU : (fun N : ℕ => cayleyScaledCharacteristic (u N)) =
      fun N => cayleyScaledCharacteristic (row N p.1).val := by
    funext N z
    exact cayleyScaledCharacteristic_restoreCayleyLabels (row N p.1, p.2 N) z
  exact tendstoLocallyUniformly_centredQ_of_cayley hf (hU ▸ hp)

/-- Construct a secular operator reference from an ordered Cayley array.
The supplied points, zeros and genus-one representation are in the
secular coordinate scale, where the limiting function is `f(z/2)`. -/
theorem exists_jacobiOperatorReference_of_orderedCayleyRows {β δ : ℝ}
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (row : (N : ℕ) → Ω → CayleyOrderedRow N)
    (hRows : ∀ N, 0 < N → MeasurePreserving (row N) ν (cayleyOrderedLaw β δ N))
    (points : Ω → Set ℝ)
    (hCounts : ∀ a b : ℚ, Measurable
      (fun ω => (points ω ∩ Ioo (a : ℝ) (b : ℝ)).encard.toENNReal))
    (hLocal : ∀ᵐ ω ∂ν, ∀ R : ℝ, (points ω ∩ Icc (-R) R).Finite)
    (f : Ω → ℂ → ℂ)
    (hLim : ∀ᵐ ω ∂ν, TendstoLocallyUniformly
      (fun N : ℕ => cayleyScaledCharacteristic (row N ω).val) (f ω) atTop)
    (hZeros : ∀ᵐ ω ∂ν, (fun z : ℂ => f ω (z / 2)) ⁻¹' {0} = Complex.ofReal '' points ω)
    (hDet : ∀ᵐ ω ∂ν, ∃ γ : ℝ, ∀ z : ℂ, f ω (z / 2) =
      Complex.exp (-(γ : ℂ)*z) * ∏' x : points ω, genusOneFactor (x : ℝ) z) :
    ∃ R : JacobiOperatorReference β δ, R.law.map R.rationalCounts =
      ν.map (fun ω (ab : ℚ × ℚ) =>
        (points ω ∩ Ioo (ab.1 : ℝ) (ab.2 : ℝ)).encard.toENNReal) := by
  let U := (N : ℕ) → AngleLabelChoice N
  let law := ν.prod angleLabelSequenceLaw
  let angles := cayleyOrderedArrayAngles row
  have hRef : MeasurePreserving (Prod.fst : Ω × U → Ω) law ν := measurePreserving_fst
  obtain ⟨hLabels, hClim⟩ := cayleyOrderedArray_finiteLaw_and_locallyUniform hβ hδ ν row hRows hLim
  have hAngles (N : ℕ) : Measurable (angles N) := by
    cases N with
    | zero => exact measurable_of_subsingleton_codomain _
    | succ n => exact (hLabels (n+1) (Nat.succ_pos _)).measurable
  obtain ⟨ξ, hMeas, hEntire, hEq, hLimξ⟩ :=
    exists_measurable_entire_centredQLimit_version angles hAngles hClim
  let R : JacobiOperatorReference β δ := {
    Sample := Ω × U
    space := inferInstance
    standardBorel := inferInstance
    law := law
    probability := inferInstance
    angles := angles
    finiteLaw := hLabels
    points := points ∘ Prod.fst
    rationalCountsMeasurable := fun a b => (hCounts a b).comp measurable_fst
    locallyFinite := hRef.quasiMeasurePreserving.ae hLocal
    secular := ξ
    jointlyMeasurable := hMeas
    entire := hEntire
    locallyUniform := hLimξ
    zeros := by
      filter_upwards [hEq, hRef.quasiMeasurePreserving.ae hZeros] with p hp hz
      change (fun z : ℂ => f p.1 (z / 2)) ⁻¹' {0} = Complex.ofReal '' points p.1 at hz
      rw [hp]
      exact hz
    determinant := by
      filter_upwards [hEq, hRef.quasiMeasurePreserving.ae hDet] with p hp hz
      change ∃ γ : ℝ, ∀ z : ℂ, f p.1 (z / 2) =
        Complex.exp (-(γ : ℂ)*z) * ∏' x : points p.1, genusOneFactor (x : ℝ) z at hz
      rw [hp]
      exact hz }
  refine ⟨R, ?_⟩
  let O (ω : Ω) (ab : ℚ × ℚ) := (points ω ∩ Ioo (ab.1 : ℝ) (ab.2 : ℝ)).encard.toENNReal
  have hO : Measurable O := Measurable.of_eval fun ab => hCounts ab.1 ab.2
  change law.map (O ∘ Prod.fst) = ν.map O
  rw [← Measure.map_map hO measurable_fst, hRef.map_eq]

/-- Convert a zero in the native Cayley normalization to the secular scale. -/
def cayleySecularCoordinate (x : ℝ) : ℝ := 2 * x

private theorem cayleySecularCoordinate_injective : Function.Injective cayleySecularCoordinate := by
  intro x y h
  unfold cayleySecularCoordinate at h
  linarith

/-- The zeros of the secular function are twice the native Cayley-polynomial zeros. -/
def cayleySecularPoints (points : Set ℝ) : Set ℝ := cayleySecularCoordinate '' points

private theorem cayleySecularPoints_encard_Ioo (points : Set ℝ) (a b : ℝ) :
    (cayleySecularPoints points ∩ Ioo a b).encard =
      (points ∩ Ioo (a / 2) (b / 2)).encard := by
  unfold cayleySecularPoints
  have h : cayleySecularCoordinate ⁻¹' Ioo a b = Ioo (a / 2) (b / 2) := by
    ext x
    simp only [mem_preimage, mem_Ioo, cayleySecularCoordinate]
    constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith
  rw [← image_inter_preimage, h, cayleySecularCoordinate_injective.encard_image]

private theorem cayleySecularPoints_locallyFinite {points : Set ℝ}
    (h : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite) :
    ∀ R : ℝ, (cayleySecularPoints points ∩ Icc (-R) R).Finite := by
  intro R
  unfold cayleySecularPoints
  have hPre : cayleySecularCoordinate ⁻¹' Icc (-R) R = Icc (-(R / 2)) (R / 2) := by
    ext x
    simp only [mem_preimage, mem_Icc, cayleySecularCoordinate]
    constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith
  rw [← image_inter_preimage, hPre]
  exact (h (R / 2)).image _

private theorem cayleySecularPoints_zeroSet {points : Set ℝ} {f : ℂ → ℂ}
    (h : f ⁻¹' {0} = Complex.ofReal '' points) :
    (fun z : ℂ => f (z / 2)) ⁻¹' {0} = Complex.ofReal '' cayleySecularPoints points := by
  ext z
  change f (z / 2) = 0 ↔ z ∈ Complex.ofReal '' cayleySecularPoints points
  constructor
  · intro hz
    have hy : z / 2 ∈ f ⁻¹' {0} := hz
    rw [h] at hy
    obtain ⟨x, hx, he⟩ := hy
    refine ⟨cayleySecularCoordinate x, mem_image_of_mem cayleySecularCoordinate hx, ?_⟩
    simp only [cayleySecularCoordinate, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [he]
    ring
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    have hz : (x : ℂ) ∈ f ⁻¹' {0} := h ▸ mem_image_of_mem Complex.ofReal hx
    have he : (↑(cayleySecularCoordinate x) : ℂ) / 2 = (x : ℂ) := by
      simp only [cayleySecularCoordinate, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    rw [he]
    exact hz

private theorem genusOneFactor_cayleySecularCoordinate (x : ℝ) (z : ℂ) :
    genusOneFactor (cayleySecularCoordinate x) z = genusOneFactor x (z / 2) := by
  simp only [genusOneFactor, cayleySecularCoordinate, Complex.ofReal_mul, Complex.ofReal_ofNat, div_div]

private theorem cayleySecularPoints_genusOne {points : Set ℝ} {f : ℂ → ℂ}
    (h : ∃ γ : ℝ, ∀ z : ℂ, f z =
      Complex.exp (-(γ : ℂ) * z) * ∏' x : points, genusOneFactor (x : ℝ) z) :
    ∃ γ : ℝ, ∀ z : ℂ, f (z / 2) =
      Complex.exp (-(γ : ℂ) * z) * ∏' x : cayleySecularPoints points, genusOneFactor (x : ℝ) z := by
  obtain ⟨γ, hγ⟩ := h
  refine ⟨γ / 2, fun z => ?_⟩
  rw [hγ, show -(γ : ℂ) * (z / 2) = -((γ / 2 : ℝ) : ℂ) * z by
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
    ring]
  congr 1
  let e := Equiv.Set.image cayleySecularCoordinate points cayleySecularCoordinate_injective
  calc
    (∏' x : points, genusOneFactor (x : ℝ) (z / 2)) =
        ∏' x : points, genusOneFactor ((e x).val : ℝ) z := by
      apply tprod_congr
      intro x
      change _ = genusOneFactor (cayleySecularCoordinate x.val) z
      exact (genusOneFactor_cayleySecularCoordinate x.val z).symm
    _ = ∏' x : cayleySecularPoints points, genusOneFactor (x : ℝ) z :=
      e.tprod_eq (fun x => genusOneFactor x.val z)

/-- In the native normalization the limiting points are indexed by zeros
of `f`. Their doubled coordinates and halved exponential parameter are
transported to the centred secular normalization. -/
theorem exists_jacobiOperatorReference_of_nativeCayleyRows {β δ : ℝ}
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (row : (N : ℕ) → Ω → CayleyOrderedRow N)
    (hRows : ∀ N, 0 < N → MeasurePreserving (row N) ν (cayleyOrderedLaw β δ N))
    (points : Ω → Set ℝ)
    (hCounts : ∀ a b : ℚ, Measurable
      (fun ω => (points ω ∩ Ioo (a : ℝ) (b : ℝ)).encard.toENNReal))
    (hLocal : ∀ᵐ ω ∂ν, ∀ R : ℝ, (points ω ∩ Icc (-R) R).Finite)
    (f : Ω → ℂ → ℂ)
    (hLim : ∀ᵐ ω ∂ν, TendstoLocallyUniformly
      (fun N : ℕ => cayleyScaledCharacteristic (row N ω).val) (f ω) atTop)
    (hZeros : ∀ᵐ ω ∂ν, f ω ⁻¹' {0} = Complex.ofReal '' points ω)
    (hDet : ∀ᵐ ω ∂ν, ∃ γ : ℝ, ∀ z : ℂ, f ω z =
      Complex.exp (-(γ : ℂ) * z) * ∏' x : points ω, genusOneFactor (x : ℝ) z) :
    ∃ R : JacobiOperatorReference β δ, R.law.map R.rationalCounts =
      ν.map (fun ω (ab : ℚ × ℚ) =>
        (points ω ∩ Ioo ((ab.1 : ℝ) / 2) ((ab.2 : ℝ) / 2)).encard.toENNReal) := by
  have hCounts' (a b : ℚ) : Measurable (fun ω =>
      (cayleySecularPoints (points ω) ∩ Ioo (a : ℝ) (b : ℝ)).encard.toENNReal) := by
    simp_rw [cayleySecularPoints_encard_Ioo]
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hCounts (a / 2) (b / 2)
  obtain ⟨R, hR⟩ := exists_jacobiOperatorReference_of_orderedCayleyRows hβ hδ ν row hRows
    (fun ω => cayleySecularPoints (points ω)) hCounts'
    (hLocal.mono fun _ h => cayleySecularPoints_locallyFinite h) f hLim
    (hZeros.mono fun _ h => cayleySecularPoints_zeroSet h)
    (hDet.mono fun _ h => cayleySecularPoints_genusOne h)
  exact ⟨R, by simpa only [cayleySecularPoints_encard_Ioo] using hR⟩

end SineBetaMom

end
