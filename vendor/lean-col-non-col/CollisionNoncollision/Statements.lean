module

public import CollisionNoncollision.Diffusion
public import SineBetaDLR.MainStatement
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Semicontinuity.Basic

                                                                               
                                                                       

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

def pairTuple (x y : ℝ) : Tuple 2 := ![x, y]

def tripleTuple (x y z : ℝ) : Tuple 3 := ![x, y, z]

def diameter3 (x y z : ℝ) : ℝ :=
  max |x - y| (max |x - z| |y - z|)

/-- Assumption 1.1, with one pair of local constants per interval. -/
def Assumption11 (μ : Law) : Prop :=
  Closable μ ∧
    ∃ (ρ₂ : Tuple 2 → ℝ≥0) (ρ₃ : Tuple 3 → ℝ≥0),
      IsCorrelation μ 2 ρ₂ ∧ IsCorrelation μ 3 ρ₃ ∧
      ∀ a b : ℝ, a < b → ∃ (C α : ℝ), 0 < α ∧
        (∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, |x - y| ≤ 1 →
          (ρ₂ (pairTuple x y) : ℝ) ≤ C * |x - y|) ∧
        ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, ∀ z ∈ Ioo a b, diameter3 x y z ≤ 1 →
          (ρ₃ (tripleTuple x y z) : ℝ) ≤ C * diameter3 x y z ^ α

def exteriorLaw (μ : Law) (r : ℝ) : Measure Configuration :=
  (μ : Measure Configuration).map (exterior r)

def splitLaw (μ : Law) (r : ℝ) : Measure (Configuration × Configuration) :=
  (μ : Measure Configuration).map (fun θ => (exterior r θ, interior r θ))

instance (μ : Law) (r : ℝ) : IsFiniteMeasure (splitLaw μ r) := by
  unfold splitLaw
  infer_instance

/-- Regular conditional law of the inside given the outside. The outside is embedded by
extension by zero on the window. -/
def insideGivenOutside (μ : Law) (r : ℝ) :
    ProbabilityTheory.Kernel Configuration Configuration :=
  (splitLaw μ r).condKernel

abbrev Density (n : ℕ) := Configuration × Tuple n → ℝ≥0

def windowVolume (r : ℝ) (n : ℕ) : Measure (Tuple n) :=
  volume.restrict (windowTuples r n)

/-- Formula (1.9), as equality of finite measures. The density carries the full sector
mass, with the factor `1/n!` used exactly once. -/
def IsSectorDensity (μ : Law) (r : ℝ) (n : ℕ) (p : Density n) : Prop :=
  Measurable p ∧ ∀ᵐ η ∂(exteriorLaw μ r),
    let pη := fun x : Tuple n => p (η, x)
    Symmetric pη ∧
    Bornology.IsBounded (pη '' windowTuples r n) ∧
    LowerSemicontinuousOn pη (windowTuples r n) ∧
    (insideGivenOutside μ r η).restrict (insideSector r n) =
      (↑(n.factorial) : ℝ≥0∞)⁻¹ •
        (((windowVolume r n).withDensity (fun x => (pη x : ℝ≥0∞))).map
          SineBetaDLR.Configuration.ofTuple)

def pairWithRemainder {k : ℕ} (x y : ℝ) (z : Tuple k) : Tuple (k + 2) :=
  Fin.cons x (Fin.cons y z)

abbrev SectorDensities := ℝ → (∀ n : ℕ, Density n)

/-- Assumption 1.3(1). -/
def SectorRegularity (μ : Law) (p : SectorDensities) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ n : ℕ, IsSectorDensity μ r n (p r n)

/-- Assumption 1.3(2). -/
def LocalCollisionLowerBound (μ : Law) (p : SectorDensities) : Prop :=
  ∃ (r a b : ℝ) (k : ℕ) (G : Set Configuration) (K : Set (Tuple k)) (β c : ℝ),
      0 < r ∧ a < b ∧ Ioo a b ⊆ window r ∧ MeasurableSet G ∧
      G ⊆ {η | η.measure (window r) = 0} ∧ 0 < exteriorLaw μ r G ∧
      K ⊆ windowTuples r k ∧ IsCompact K ∧ (k = 0 → K = univ) ∧
      0 < (volume : Measure (Tuple k)) K ∧ 0 ≤ β ∧ β < 1 ∧ 0 < c ∧
      ∀ᵐ η ∂((exteriorLaw μ r).restrict G),
        ∀ᵐ w ∂((volume : Measure (Tuple 2 × Tuple k)).restrict
          ((Set.pi univ (fun _ : Fin 2 => Ioo a b)) ×ˢ K)),
          c * |w.1 0 - w.1 1| ^ β ≤ (p r (k + 2) (η, pairWithRemainder (w.1 0) (w.1 1) w.2) : ℝ)

/-- Assumption 1.3, including the unconditional sector regularity requirement. -/
def Assumption13 (μ : Law) : Prop :=
  ∃ p : SectorDensities, SectorRegularity μ p ∧ LocalCollisionLowerBound μ p

/-- Theorem 1.2. The capacity conclusion uses closability and Assumption 1.1's bounds. -/
def Theorem12 : Prop :=
  ∀ μ : Law, Assumption11 μ →
    capacity μ collision = 0 ∧
      (QuasiRegular μ →
        Nonempty (ProperlyAssociatedDiffusion μ) ∧
          ∀ X : ProperlyAssociatedDiffusion μ,
            QuasiEverywhere μ (fun γ => hitProbability X collision γ = 0))

/-- Theorem 1.4. Assumption 1.3 supplies closability through Lemma 3.1. -/
def Theorem14 : Prop :=
  ∀ μ : Law, Assumption13 μ →
    Closable μ ∧ 0 < capacity μ collision ∧
      (QuasiRegular μ →
        Nonempty (ProperlyAssociatedDiffusion μ) ∧
          ∀ X : ProperlyAssociatedDiffusion μ,
            0 < mixedHitProbability X collision ∧
              (Irreducible μ →
                QuasiEverywhere μ (fun γ => hitProbability X collision γ = 1)))

/-- Theorem 1.5, for the unit-intensity circular weak-limit law. -/
def Theorem15 : Prop :=
  ∀ (β : ℝ) (μ : Law), 0 < β → SineBetaDLR.IsSineBeta β μ →
    Closable μ ∧ QuasiRegular μ ∧ Nonempty (ProperlyAssociatedDiffusion μ) ∧
    (capacity μ collision = 0 ↔ 1 ≤ β) ∧
    ((β < 1) → 0 < capacity μ collision) ∧
    ∀ X : ProperlyAssociatedDiffusion μ,
      (QuasiEverywhere μ (fun γ => hitProbability X collision γ = 0) ↔ 1 ≤ β) ∧
        ((β < 1) → 0 < mixedHitProbability X collision)

end

end CollisionNoncollision

end
