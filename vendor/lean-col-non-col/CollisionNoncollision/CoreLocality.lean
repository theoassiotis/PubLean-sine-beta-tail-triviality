module

public import CollisionNoncollision.ContinuousCore
public import CollisionNoncollision.CoreEnergyHilbert
public import Mathlib.Analysis.Calculus.FDeriv.Congr

                                                                           
                                                                           

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology ContDiff

noncomputable section

/-- Tuple insertion with the exterior held fixed is vaguely continuous. -/
theorem continuous_sectorInsertion (r : ℝ) (θ : Configuration) (n : ℕ) :
    Continuous (fun x : Tuple n => (exterior r θ).add (SineBetaDLR.Configuration.ofTuple x)) :=
  continuous_configurationAdd.comp
    (continuous_const.prodMk (SineBetaDLR.Configuration.continuous_ofTuple n))

/-- A configuration function locally constant at the chart center has zero
Fréchet derivative in every frozen-exterior chart through that center. -/
theorem fderiv_sectorRep_eq_zero_of_eventually_constant {f : Configuration → ℝ}
    {θ : Configuration} {c : ℝ} (hlocal : f =ᶠ[𝓝 θ] (fun _ => c)) (r : ℝ) :
    fderiv ℝ (sectorRep r θ f) (windowCoordinates r θ) = 0 := by
  let x := windowCoordinates r θ
  let ι := fun y : Tuple (θ.count (window r)) =>
    (exterior r θ).add (SineBetaDLR.Configuration.ofTuple y)
  have hx : ι x = θ := by
    dsimp only [ι, x]
    rw [(windowCoordinates_spec r θ).1, exterior_add_interior]
  have ht : Tendsto ι (𝓝 x) (𝓝 θ) := by
    have ht₀ : Tendsto ι (𝓝 x) (𝓝 (ι x)) := (continuous_sectorInsertion r θ _).tendsto x
    simpa only [hx] using ht₀
  have hrep : sectorRep r θ f =ᶠ[𝓝 x] (fun _ => c) := hlocal.comp_tendsto ht
  rw [hrep.fderiv_eq]
  exact (hasFDerivAt_const c x).fderiv

/-- Each original window polarization vanishes when the first function is
constant near the topological support of the second. -/
theorem windowSquare_add_eq_sub_of_constant_on_open
    {f g : Configuration → ℝ} (hf : IsLocalSmooth f) (hg : IsLocalSmooth g)
    {U : Set Configuration} (hU : IsOpen U) (hSupp : tsupport g ⊆ U)
    {c : ℝ} (hconst : EqOn f (fun _ => c) U) {r : ℝ} (hr : 0 < r) (θ : Configuration) :
    windowSquare r (f + g) θ = windowSquare r (f - g) θ := by
  let x := windowCoordinates r θ
  have hx := (windowCoordinates_spec r θ).2
  have hdf := differentiableAt_sectorRep hf hr θ hx
  have hdg := differentiableAt_sectorRep hg hr θ hx
  have hzero : fderiv ℝ (sectorRep r θ f) x = 0 ∨ fderiv ℝ (sectorRep r θ g) x = 0 := by
    by_cases hθ : θ ∈ U
    · left
      apply fderiv_sectorRep_eq_zero_of_eventually_constant (r := r)
      filter_upwards [hU.mem_nhds hθ] with η hη
      exact hconst hη
    · right
      have hnot : θ ∉ tsupport g := fun hh => hθ (hSupp hh)
      exact fderiv_sectorRep_eq_zero_of_eventually_constant
        (notMem_tsupport_iff_eventuallyEq.mp hnot) r
  change ENNReal.ofReal (1 / 2 * ∑ i,
      (fderiv ℝ (sectorRep r θ (f + g)) x (Pi.single i 1)) ^ 2) =
    ENNReal.ofReal (1 / 2 * ∑ i,
      (fderiv ℝ (sectorRep r θ (f - g)) x (Pi.single i 1)) ^ 2)
  rw [sectorRep_add, sectorRep_sub, fderiv_add hdf hdg, fderiv_sub hdf hdg]
  rcases hzero with hzero | hzero
  · change fderiv ℝ (sectorRep r θ f) (windowCoordinates r θ) = 0 at hzero
    simp only [hzero, zero_add, zero_sub, neg_apply, neg_sq]
  · change fderiv ℝ (sectorRep r θ g) (windowCoordinates r θ) = 0 at hzero
    simp only [hzero, add_zero, sub_zero]

/-- The intrinsic square fields retain the same pointwise locality. -/
theorem squareField_add_eq_sub_of_constant_on_open
    {f g : Configuration → ℝ} (hf : IsLocalSmooth f) (hg : IsLocalSmooth g)
    {U : Set Configuration} (hU : IsOpen U) (hSupp : tsupport g ⊆ U)
    {c : ℝ} (hconst : EqOn f (fun _ => c) U) (θ : Configuration) :
    squareField (f + g) θ = squareField (f - g) θ := by
  unfold squareField
  congr 1
  funext n
  exact windowSquare_add_eq_sub_of_constant_on_open hf hg hU hSupp hconst (by positivity) θ

/-- The original pre-energy polarization is zero, before taking the closure. -/
theorem preEnergy_add_eq_sub_of_constant_on_open (μ : Law)
    {f g : Configuration → ℝ} (hf : IsLocalSmooth f) (hg : IsLocalSmooth g)
    {U : Set Configuration} (hU : IsOpen U) (hSupp : tsupport g ⊆ U)
    {c : ℝ} (hconst : EqOn f (fun _ => c) U) :
    preEnergy μ (f + g) = preEnergy μ (f - g) :=
  lintegral_congr (squareField_add_eq_sub_of_constant_on_open hf hg hU hSupp hconst)

                                                                                       
theorem energyBilinear_eq_zero_of_core_constant_on_open {μ : Law} (hclos : Closable μ)
    {f g : Configuration → ℝ} (hf : IsCore μ f) (hg : IsCore μ g)
    {U : Set Configuration} (hU : IsOpen U) (hSupp : tsupport g ⊆ U)
    {c : ℝ} (hconst : EqOn f (fun _ => c) U) : energyBilinear μ f g = 0 := by
  rw [energyBilinear, closedEnergy_eq_of_hasClosedEnergy hclos (hasClosedEnergy_of_isCore (hf.add hg)),
    closedEnergy_eq_of_hasClosedEnergy hclos (hasClosedEnergy_of_isCore (hf.sub hg)),
    preEnergy_add_eq_sub_of_constant_on_open μ hf.1 hg.1 hU hSupp hconst, sub_self, zero_div]


/-- Local constancy annihilates the intrinsic square field pointwise. -/
theorem squareField_eq_zero_of_eventually_constant {f : Configuration → ℝ}
    {θ : Configuration} {c : ℝ} (hlocal : f =ᶠ[𝓝 θ] (fun _ => c)) : squareField f θ = 0 := by
  have hw (r : ℝ) : windowSquare r f θ = 0 := by
    dsimp only [windowSquare]
    rw [fderiv_sectorRep_eq_zero_of_eventually_constant hlocal r]
    simp
  simp only [squareField, hw, iSup_const]

/-- Disjoint topological supports give zero pairing on the actual smooth core. -/
theorem energyBilinear_eq_zero_of_core_disjoint_tsupport {μ : Law} (hclos : Closable μ)
    {f g : Configuration → ℝ} (hf : IsCore μ f) (hg : IsCore μ g)
    (hdisj : Disjoint (tsupport f) (tsupport g)) : energyBilinear μ f g = 0 := by
  apply energyBilinear_eq_zero_of_core_constant_on_open hclos hf hg (isClosed_tsupport f).isOpen_compl
    (fun θ hθ => (Set.disjoint_left.mp hdisj.symm) hθ) (c := 0)
  intro θ hθ
  exact (notMem_tsupport_iff_eventuallyEq.mp hθ).eq_of_nhds

end
end CollisionNoncollision
