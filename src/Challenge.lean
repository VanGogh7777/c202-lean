/-
Copyright (c) 2026 Mark Gladden and AbPh contributors.
Released under Apache 2.0 as described in LICENSE.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Int.Interval
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Topology.Order.Compact

public import Mathlib.Data.Nat.Multiplicity
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers

@[expose] public section

namespace U1.OpenFace

abbrev Bit := ZMod 2

end U1.OpenFace

namespace U1.Chi
open Finset U1.OpenFace

abbrev F₂ := ZMod 2

variable {A I H : Type*} [AddCommGroup A] [Module (ZMod 2) A] [Fintype I] [DecidableEq I] [Fintype H]
noncomputable section
/-- The *actual* finite span cut from a possibly infinite-dimensional ambient label space. -/
def labSpan (v : I → A) (b : A) := Submodule.span (ZMod 2) (insert b (Set.range v))
instance spanFinite (v : I → A) (b : A) : Module.Finite (ZMod 2) (labSpan v b) :=
  Module.Finite.span_of_finite _ ((Set.finite_range v).insert b)

abbrev RF := RatFunc (ZMod 2)
abbrev Site := ℤ × ℤ × ℤ
/-- Distinct sites in the integer cube with at least one boundary coordinate. -/
def sites (R : ℕ) : Finset Site :=
  let line := Finset.Icc (-(R:ℤ)) (R:ℤ)
  (line ×ˢ line ×ˢ line).filter fun p =>
    p.1.natAbs=R ∨ p.2.1.natAbs=R ∨ p.2.2.natAbs=R
/-- Canonical Laurent site labels with t, t+1 and t²+t+1 in the rational-function field. -/
def siteM (p : Site) : RF :=
  let t : RF := RatFunc.X
  t^p.1 * (t+1)^p.2.1 * (t^2+t+1)^p.2.2

/-- The complete original finite observation packet: center plus distinct shell. -/
def cubicPredictionPacket (R : ℕ) : Finset Site := insert 0 (sites R)

def cubicPacketCenter (R : ℕ) : ↥(cubicPredictionPacket R) := ⟨0,mem_insert_self _ _⟩

def cubicPacketShell (R : ℕ) (p : ↥(sites R)) : ↥(cubicPredictionPacket R) :=
  ⟨p.val,mem_insert_of_mem p.property⟩


/-- Clean ground labels on a finite physical observation packet. -/
abbrev CubicGroundDual (O : Finset Site) :=
  Module.Dual F₂ (labSpan (fun p : ↥O => siteM p.val) 1)

theorem cubicGroundDualFinite (O : Finset Site) : Finite (CubicGroundDual O) :=
  Module.finite_of_finite F₂

noncomputable instance cubicGroundDual_fintype (O : Finset Site) :
    Fintype (CubicGroundDual O) :=
  @Fintype.ofFinite _ (cubicGroundDualFinite O)

/-- Explicit extension of a finite native binary character; the choice cannot
change any of its sampled labels or the designated center. -/
def cubicHaarExtend (O : Finset Site) (l : CubicGroundDual O) : RF→+Bit :=
  let V := labSpan (fun p : ↥O => siteM p.val) 1
  let W := (Submodule.exists_isCompl V).choose
  (l.comp (V.projectionOnto W (Submodule.exists_isCompl V).choose_spec)).toAddMonoidHom


end
end U1.Chi

namespace C202
open Finset Filter
open scoped Topology
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev Bit := ZMod 2
abbrev Site := ℤ × ℤ × ℤ
abbrev Label := RatFunc Bit

abbrev sites := U1.Chi.sites
abbrev label := U1.Chi.siteM

abbrev TorusSite (N : ℕ) := ZMod N × ZMod N × ZMod N
abbrev Spin (N : ℕ) := TorusSite N → Bit
abbrev Check (N : ℕ) := Bool × TorusSite N

def reduceSite (N : ℕ) (p : Site) : TorusSite N := (p.1, p.2.1, p.2.2)

/-- The two actual violation fields, one for each interaction. -/
def syndrome (N : ℕ) (s : Spin N) : Spin N × Spin N :=
  ((fun t => s t + s (t + reduceSite N (1,0,0)) + s (t + reduceSite N (0,1,0))),
   (fun t => s t + s (t + reduceSite N (1,1,0)) + s (t + reduceSite N (0,0,1))))

/-- Six typed coefficients at a compatibility equation, on the actual torus. -/
def incidence (N : ℕ) (p : TorusSite N) : List (Check N) :=
  [(false,p), (false,p - reduceSite N (1,1,0)), (false,p - reduceSite N (0,0,1)),
   (true,p), (true,p - reduceSite N (1,0,0)), (true,p - reduceSite N (0,1,0))]

def adjacent (N : ℕ) (a b : Check N) : Prop :=
  ∃ p : TorusSite N, a ∈ incidence N p ∧ b ∈ incidence N p

def connected (N : ℕ) (U : Finset (Check N)) : Prop :=
  U.Nonempty ∧ ∀ a ∈ U, ∀ b ∈ U,
    Relation.ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ adjacent N x y) a b

def conflict (N : ℕ) (A B : Finset (Check N)) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, adjacent N a b

def bitmap (N : ℕ) (U : Finset (Check N)) : Spin N × Spin N :=
  ((fun p => if (false,-p) ∈ U then 1 else 0),
   (fun p => if (true,-p) ∈ U then 1 else 0))

/-- A species is connected, realizable by the original syndrome and strictly below the cutoff. -/
abbrev Species (N : ℕ) (cutoff : ℕ) :=
  {U : Finset (Check N) // U.card < cutoff ∧ connected N U ∧
    bitmap N U ∈ Set.range (syndrome N)}

instance speciesFintype (N cutoff : ℕ) [NeZero N] : Fintype (Species N cutoff) :=
  Fintype.ofFinite _

def short (R : ℕ) (p : Site) : Prop :=
  (-(R : ℤ) ≤ p.1 ∧ p.1 ≤ R) ∧
  (-(R : ℤ) ≤ p.2.1 ∧ p.2.1 ≤ R) ∧
  (-(R : ℤ) ≤ p.2.2 ∧ p.2.2 ≤ R)

def root (N cutoff : ℕ) (U : Species N cutoff) : Check N :=
  U.property.2.1.1.choose

/-- Locality binds the fill to the occupied root of the selected contour. -/
def localFill (N cutoff : ℕ) (U : Species N cutoff) (s : Spin N) : Prop :=
  syndrome N s = bitmap N U.val ∧
    ∀ p, s p ≠ 0 → ∃ d : Site, short U.val.card d ∧ -p = (root N cutoff U).2 + reduceSite N d

def fill (N cutoff : ℕ) (U : Species N cutoff) : Spin N :=
  if h : ∃ s, localFill N cutoff U s then h.choose else 0

/-- An unnormalized term of the finite repulsive contour gas. -/
def gasWeight (N cutoff : ℕ) (u : ℝ) (G : Finset (Species N cutoff)) : ℝ :=
  if ∀ U ∈ G, ∀ V ∈ G, U ≠ V → ¬conflict N U.val V.val then
    ∏ U ∈ G, u^U.val.card
  else 0

def gasMass (N cutoff : ℕ) [NeZero N] (u : ℝ) (G : Finset (Species N cutoff)) : ℝ :=
  gasWeight N cutoff u G / ∑ A : Finset (Species N cutoff), gasWeight N cutoff u A

def period (j : ℕ) : ℕ := 2^(j+4)-1

theorem period_ne_zero (j : ℕ) : period j ≠ 0 :=
  Nat.ne_of_gt (Nat.sub_pos_of_lt
    (Nat.lt_of_le_of_lt (Nat.le_add_left 1 (j+3)) (Nat.lt_two_pow_self (n := j+4))))

instance periodNeZero (j : ℕ) : NeZero (period j) :=
  ⟨period_ne_zero j⟩

def cutoff (N : ℕ) : ℕ := Nat.findGreatest (fun l => l^3 ≤ N) N

/-- The finite observation of the sum of actual local fills at the selected period. -/
def thermalExpectation {W : Type*} (u : ℝ) (q : W → Site) (f : (W → Bit) → ℝ)
    (j : ℕ) : ℝ :=
  let N := period j
  let e := cutoff N
  ∑ G : Finset (Species N e), gasMass N e u G *
    f (fun w => (∑ U ∈ G, fill N e U) (reduceSite N (q w)))

/-- The atom of the selected local heat law. Its convergence is asserted separately. -/
def heat {W : Type*} (u : ℝ) (q : W → Site) (v : W → Bit) : ℝ :=
  limUnder atTop (thermalExpectation u q fun y => if y = v then 1 else 0)

def bitSign (v : Bit) : ℝ := if v = 0 then 1 else -1

def magnetization (u : ℝ) : ℝ :=
  letI : DecidableEq Unit := Classical.decEq _
  ∑ x : Unit → Bit, heat u (fun _ : Unit => (0 : Site)) x * bitSign (x ())

abbrev Shell (R : ℕ) := ↥(sites R)
abbrev Word (R : ℕ) := Shell R → Bit

abbrev packet := U1.Chi.cubicPredictionPacket
abbrev center := U1.Chi.cubicPacketCenter
abbrev shellIndex := U1.Chi.cubicPacketShell
abbrev Phase (R : ℕ) := ↥(packet R) → Bit
abbrev Ground := U1.Chi.CubicGroundDual
abbrev extendGround := U1.Chi.cubicHaarExtend

def boolSign (b : Bool) : ℝ := if b then -1 else 1
def detectorAtom (δ : ℝ) (b : Bool) : ℝ := (1 + δ * boolSign b) / 2
def flipBit (b : Bool) : Bit := if b then 1 else 0

def signalWord (R : ℕ) (τ : Phase R) (g : Ground (packet R)) : Word R :=
  fun p => extendGround (packet R) g (label p.val) + τ (shellIndex R p)

def detectedWord (R : ℕ) (τ : Phase R) (g : Ground (packet R)) (e : Shell R → Bool) : Word R :=
  fun p => signalWord R τ g p + flipBit (e p)

def targetBit (R : ℕ) (τ : Phase R) (g : Ground (packet R)) : Bit :=
  extendGround (packet R) g 1 + τ (center R)

def latentMass (R : ℕ) (u δ : ℝ) (τ : Phase R × (Ground (packet R) × (Shell R → Bool))) : ℝ :=
  heat u (fun p : ↥(packet R) => p.val) τ.1 *
    ((1 / (Fintype.card (Ground (packet R)) : ℝ)) * ∏ p, detectorAtom δ (τ.2.2 p))

/-- The center mistake probability for a fixed decision that receives only the detector word. -/
def decisionRisk (R : ℕ) (u δ : ℝ) (D : Word R → Bit) : ℝ := by
  classical
  exact ∑ τ : Phase R × (Ground (packet R) × (Shell R → Bool)),
    if D (detectedWord R τ.1 τ.2.1 τ.2.2) ≠ targetBit R τ.1 τ.2.1 then latentMass R u δ τ else 0

def bayesRisk (R : ℕ) (u δ : ℝ) : ℝ := sInf (Set.range (decisionRisk R u δ))

def admissible (R : ℕ) (u e : ℝ) : Set ℝ :=
  (fun δ : ℝ => δ^2) '' (Set.Icc 0 1 ∩ {δ | bayesRisk R u δ ≤ e})

/-- Signed coordinates on the negative y face excluding both horizontal boundary lines. -/
def inOpenNegativeFace (R : ℕ) (p : Site) : Prop :=
  p.2.1 = -(R : ℤ) ∧ -(R : ℤ) < p.1 ∧ p.1 < R ∧ -(R : ℤ) < p.2.2 ∧ p.2.2 < R

abbrev OpenFaceWord (R : ℕ) := {p : Shell R // inOpenNegativeFace R p.val} → Bit

def observeOpenFace (R : ℕ) (y : Word R) : OpenFaceWord R := fun p => y p.val

def sideLength (r : ℕ) : ℝ := 2 * ((r : ℝ) + 1) + 1
def biasScale (r : ℕ) (α : ℝ) : ℝ := (192 * Real.exp 1 * sideLength r) * α

/-- The physical conditional joint law of the noisy shell and center, for fixed heat. -/
def conditionalAtom (R : ℕ) (δ : ℝ) (τ : Phase R) (sample : Word R × Bit) : ℝ :=
  (∑ g : Ground (packet R),
    if targetBit R τ g = sample.2 then
      ∏ p, detectorAtom δ (Bool.xor (decide (signalWord R τ g p ≠ 0)) (decide (sample.1 p ≠ 0)))
    else 0) / Fintype.card (Ground (packet R))

def fairCenterAndWord (R : ℕ) : ℝ := (∏ _p : Shell R, (1/2 : ℝ)) / 2

def conditionalPearson (R : ℕ) (δ : ℝ) (τ : Phase R) : ℝ :=
  ∑ y : Word R × Bit, (conditionalAtom R δ τ y - fairCenterAndWord R)^2 / fairCenterAndWord R

def jointPearson (R : ℕ) (u δ : ℝ) : ℝ :=
  ∑ a : Phase R × (Word R × Bit),
    let h := heat u (fun p : ↥(packet R) => p.val) a.1
    (h * conditionalAtom R δ a.1 a.2 - h * fairCenterAndWord R)^2 / (h * fairCenterAndWord R)

end
end C202

namespace C202
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

def physicalSign (v : Bit) : ℝ := if v = 1 then -1 else 1

/-- The original two-interaction spin Hamiltonian on the actual periodic lattice. -/
def hamiltonian (N : ℕ) [NeZero N] (J : ℝ) (s : Spin N) : ℝ :=
  (-J) * ∑ t : TorusSite N,
    (physicalSign (s t) * physicalSign (s (t + reduceSite N (1,0,0))) *
      physicalSign (s (t + reduceSite N (0,1,0))) +
     physicalSign (s t) * physicalSign (s (t + reduceSite N (1,1,0))) *
      physicalSign (s (t + reduceSite N (0,0,1))))

def finiteGibbsMass (N : ℕ) [NeZero N] (J β : ℝ) (s : Spin N) : ℝ :=
  Real.exp (-β*hamiltonian N J s) / ∑ t : Spin N, Real.exp (-β*hamiltonian N J t)

def gibbsCylinder (N : ℕ) [NeZero N] (J β : ℝ) (O : Finset Site) (v : ↥O → Bit) : ℝ :=
  ∑ q : Spin N, finiteGibbsMass N J β q *
    (if (fun i : ↥O => q (reduceSite N i.val)) = v then 1 else 0)

/-- Selected local spin mass before the detector, as thermal correction plus uniform ground. -/
def selectedSpinCylinder (u : ℝ) (O : Finset Site) (v : ↥O → Bit) : ℝ :=
  ∑ g : Ground O, (1 / (Fintype.card (Ground O) : ℝ)) *
    heat u Subtype.val (v - fun i => extendGround O g (label i.val))

end
end C202

namespace U1.Chi

/-- Indices of one complete face of the radius-R integer cube. -/
abbrev OppositePanelIndex (R : ℕ) := Fin (2 * R + 1) × Fin (2 * R + 1)

/-- Lower z-panel, enumerated southwestward from the northeast corner. -/
def lowerPanelSite (R : ℕ) (i j : Fin (2 * R + 1)) : Site :=
  ((R : ℤ) - (i : ℕ), (R : ℤ) - (j : ℕ), -(R : ℤ))

/-- Upper z-panel, enumerated northeastward from the southwest corner. -/
def upperPanelSite (R : ℕ) (i j : Fin (2 * R + 1)) : Site :=
  (-(R : ℤ) + (i : ℕ), -(R : ℤ) + (j : ℕ), (R : ℤ))

/-- The actual two-panel observation map into the original lattice. -/
def oppositePanelNativeSite (R : ℕ) : OppositePanelIndex R ⊕ OppositePanelIndex R → Site :=
  Sum.elim (fun i => lowerPanelSite R i.1 i.2) (fun i => upperPanelSite R i.1 i.2)

/-- The finite physical observation set for the two opposite panels. -/
def oppositePanelNativeSites (R : ℕ) : Finset Site := by
  classical
  exact Finset.univ.image (oppositePanelNativeSite R)

end U1.Chi

namespace U1.N5

open Finset MeasureTheory TopologicalSpace
open scoped ENNReal NNReal PadicInt

noncomputable section

instance dyadicMeasurableSpace : MeasurableSpace ℤ_[2] := borel _

instance dyadicBorelSpace : BorelSpace ℤ_[2] := ⟨rfl⟩

/-- The compact normalization set for the additive Haar probability. -/
def dyadicUniv : PositiveCompacts ℤ_[2] where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp

/-- Additive Haar on the compact two-adic integers, normalized on the whole group. -/
def dyadicHaarProbability : ProbabilityMeasure ℤ_[2] :=
  ⟨Measure.addHaarMeasure dyadicUniv, ⟨Measure.addHaarMeasure_self⟩⟩

/-- The uniform empirical law on the radii 1 through N+1, with repetitions retained. -/
def radiusEmpiricalMeasure {Ω : Type*} [MeasurableSpace Ω] (x : ℕ → Ω) (N : ℕ) :
    ProbabilityMeasure Ω := by
  refine ⟨((N+1 : ℕ) : ℝ≥0∞)⁻¹ • (∑ i ∈ range (N+1), Measure.dirac (x (i+1))), ⟨?_⟩⟩
  rw [smul_apply, smul_eq_mul, sum_apply]
  simp only [measure_univ, sum_const, card_range, Nat.cast_add, Nat.cast_one, nsmul_eq_mul,
    mul_one]
  apply ENNReal.inv_mul_cancel <;> simp

/-- Upper box dimension, in its polynomial-covering formulation. It is the infimum of
the nonnegative exponents d for which the number of closed balls of radius r needed
to cover the set is O(r^(-d)) as r tends to zero through positive values. For nonempty
compact sets this is the usual upper limit of log N(r) / log (1/r). -/
def upperBoxDimension (A : Set ℝ) : ℝ≥0∞ :=
  ⨅ (d : ℝ≥0) (_ : ∃ K : ℝ, 0 < K ∧ ∃ r₀ : ℝ≥0, 0 < r₀ ∧
      ∀ r : ℝ≥0, 0 < r → r ≤ r₀ → ∃ N : ℕ,
        Metric.externalCoveringNumber r A ≤ (N : ℕ∞) ∧
          (N : ℝ) ≤ K * (r : ℝ) ^ (-(d : ℝ))),
    (d : ℝ≥0∞)

end
end U1.N5

namespace C202

open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The distinct physical sites on the planes z = -R and z = R. -/
abbrev PanelSites := U1.Chi.oppositePanelNativeSites
abbrev PanelWord (R : ℕ) := ↥(PanelSites R) → Bit
abbrev PanelPacket (R : ℕ) := insert 0 (PanelSites R)
abbrev PanelLatent (R : ℕ) :=
  (↥(PanelPacket R) → Bit) × (Ground (PanelPacket R) × (↥(PanelSites R) → Bool))

/-- Actual lower and upper noisy z-panel readings, with one binary channel per site. -/
def panelReading (R : ℕ) (z : PanelLatent R) (p : ↥(PanelSites R)) : Bit :=
  extendGround (PanelPacket R) z.2.1 (label p.val) +
    z.1 ⟨p.val, mem_insert_of_mem p.property⟩ + flipBit (z.2.2 p)

def panelTarget (R : ℕ) (z : PanelLatent R) : Bit :=
  extendGround (PanelPacket R) z.2.1 1 + z.1 ⟨0, mem_insert_self _ _⟩

def panelLatentMass (R : ℕ) (u δ : ℝ) (z : PanelLatent R) : ℝ :=
  heat u (fun p : ↥(PanelPacket R) => p.val) z.1 *
    ((1 / (Fintype.card (Ground (PanelPacket R)) : ℝ)) * ∏ p, detectorAtom δ (z.2.2 p))

/-- Error in predicting the physical center from the two noisy opposite panels alone. -/
def oppositePanelDecisionRisk (R : ℕ) (u δ : ℝ) (D : PanelWord R → Bit) : ℝ := by
  classical
  exact ∑ z : PanelLatent R, if D (panelReading R z) ≠ panelTarget R z then
    panelLatentMass R u δ z else 0

def oppositePanelRisk (R : ℕ) (u δ : ℝ) : ℝ :=
  sInf (Set.range (oppositePanelDecisionRisk R u δ))

end
end C202

namespace C202

open Filter MeasureTheory U1.N5
open scoped Topology PadicInt

/-- The finite heat cylinders converge and the unconditioned periodic Gibbs spin cylinders
have the selected ground-plus-thermal local law for the actual Hamiltonian. -/
theorem selectedPhysicalLaw {W : Type*} [Fintype W] (J β : ℝ)
    (hs : 629856 * Real.exp (-2*β*J) < 1) (q : W → Site) (v : W → Bit)
    (O : Finset Site) (b : ↥O → Bit) :
    let u := Real.exp (-2*β*J)
    Tendsto (thermalExpectation u q fun y => if y = v then 1 else 0) atTop (𝓝 (heat u q v)) ∧
      Tendsto (fun j => gibbsCylinder (period j) J β O b) atTop (𝓝 (selectedSpinCylinder u O b)) := by
  sorry

/-- Explicit weak-channel converse for the physical shell-only Bayes decision. -/
theorem weakPrediction (r : ℕ) (u δ : ℝ) (hu : 0 ≤ u) (hs : 629856*u < 1)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) {a₀ : ℝ} (ha : biasScale r (δ^2) ≤ a₀) (ha₁ : a₀ < 1) :
    0 ≤ 1/2 - bayesRisk (r+1) u δ ∧
      1/2 - bayesRisk (r+1) u δ ≤ Real.sqrt (16/sideLength r * (a₀/(1-a₀)^2))/2 := by
  sorry

/-- The actual shell-only risk tends to chance and the heat-retaining joint law smooths. -/
theorem weakLimits (u : ℝ) (hu : 0 ≤ u) (hs : 629856*u < 1)
    (δ : ℕ → ℝ) (hδ₀ : ∀ r, 0 ≤ δ r) (hδ₁ : ∀ r, δ r ≤ 1)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : a₀ < 1)
    (ha : ∀ᶠ r in atTop, biasScale r ((δ r)^2) ≤ a₀) :
    Tendsto (fun r => bayesRisk (r+1) u (δ r)) atTop (𝓝 (1/2 : ℝ)) ∧
      Tendsto (fun r => jointPearson (r+1) u (δ r)) atTop (𝓝 0) := by
  sorry

/-- For every physical heat pattern the conditional target-and-shell divergence is the same. -/
theorem conditionalPatternIndependence (r : ℕ) (δ : ℝ) (hδ : |δ| ≤ 1)
    (τ₁ τ₂ : Phase (r+1)) :
    conditionalPearson (r+1) δ τ₁ = conditionalPearson (r+1) δ τ₂ := by
  sorry

/-- Matching strong-channel limit and achievability by a decision on the open negative face. -/
theorem strongPrediction (u B : ℝ) (hu : 0 ≤ u) (hs : 629856*u < 1)
    (hAct : 157464*(u*Real.exp (8*3*B)) ≤ 1/9) (hB : 131072 ≤ B)
    (δ : ℕ → ℝ) (hδ₀ : ∀ R, 0 ≤ δ R) (hδ₁ : ∀ R, δ R ≤ 1)
    (hScale : ∀ᶠ R : ℕ in atTop, 52428800 ≤ (δ R)^2*(R : ℝ)) :
    Tendsto (fun R => bayesRisk R u (δ R)) atTop (𝓝 ((1-magnetization u)/2)) ∧
      ∃ D : ∀ R, OpenFaceWord R → Bit,
        Tendsto (fun R => decisionRisk R u (δ R) (D R ∘ observeOpenFace R)) atTop
          (𝓝 ((1-magnetization u)/2)) := by
  sorry

/-- The least admissible squared bias is attained and bounded above and below at inverse radius. -/
theorem inverseRadiusThreshold (u B : ℝ) (hu : 0 ≤ u) (hs : 629856*u < 1)
    (hAct : 157464*(u*Real.exp (8*3*B)) ≤ 1/9) (hB : 131072 ≤ B)
    {e : ℝ} (heq : (1-magnetization u)/2 < e) (he : e < 1/2) :
    (∀ᶠ r : ℕ in atTop, ∃ α : ℝ, IsLeast (admissible (r+1) u e) α ∧
      (1/(1152*Real.exp 1))/((r : ℝ)+1) ≤ α ∧ α ≤ 52428800/((r : ℝ)+1)) ∧
    (fun r : ℕ => sInf (admissible (r+1) u e)) =Θ[atTop] (fun r : ℕ => 1/((r : ℝ)+1)) := by
  sorry

/-- The actual two opposite z-panels at fixed detector bias have one continuous
two-adic risk profile, whose normalized Haar pushforward is the singular weak limit
of the empirical laws. The same profile determines the minimizing germ. -/
theorem oppositePanelProfileLaw (u δ : ℝ) (hu : 0 ≤ u) (hs : 629856*u < 1)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ f : ℤ_[2] → ℝ,
      let q := (1-magnetization u)/2
      let μ : ProbabilityMeasure ℝ := dyadicHaarProbability.map f
      Continuous f ∧
      (∀ a, f a ∈ Set.Icc q (1/2)) ∧ f 0 = q ∧ (∀ a ≠ 0, q < f a) ∧
      (∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (a b : ℤ_[2]),
        PadicInt.toZModPow s a = PadicInt.toZModPow s b →
        |f a - f b| ≤ C / ((2 : ℝ)^s)^(k+1)) ∧
      Tendsto (fun R : ℕ => oppositePanelRisk R u δ - f (R : ℤ_[2])) atTop (𝓝 0) ∧
      Tendsto (radiusEmpiricalMeasure (fun R => oppositePanelRisk R u δ)) atTop (𝓝 μ) ∧
      (μ : Measure ℝ).support = Set.range f ∧ (Set.range f).Infinite ∧
      upperBoxDimension (Set.range f) = 0 ∧ volume (Set.range f) = 0 ∧
      (μ : Measure ℝ) ⟂ₘ (volume : Measure ℝ) ∧
      q ∈ (μ : Measure ℝ).support ∧ (μ : Measure ℝ) {q} = 0 ∧
      (∀ R : ℕ → ℕ, Tendsto R atTop atTop →
        (Tendsto (fun n => oppositePanelRisk (R n) u δ) atTop (𝓝 q) ↔
          Tendsto (fun n => (2 : ℕ)^multiplicity 2 (R n)) atTop atTop)) := by
  sorry

end C202
