module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
Rolling-width functions of planar strictly convex bodies (MathOverflow 291143).

For a planar convex body `K` of unit perimeter rolling without slipping along a horizontal
line, the height of its horizontal upper support line as a function of rolled arc length `x`
defines the 1-periodic rolling-width function `f(x)`. This module establishes the universal
Cauchy-sine integral representation on general and cornered strictly convex bodies, the
intrinsic `C^2_+` curvature-involution differential characterization and open-cone isowidth
fiber parameterization, congruence rigidity versus localized odd-harmonic non-uniqueness,
sharp range, multiplicity, mixed-area, Fisher-harmonic, and `L^p` functional inequalities
(global circle maximization for `0 < p <= 2`, sharp local threshold `p = 7`, and subcritical
global symmetry breaking for `p >= 13 / 2`), the antipodal trough-curvature obstruction
with smooth decoy refutation, and the combined characterization synthesis.
-/

@[expose] public section

namespace Mathoverflow291143

/-- The Euclidean plane `R^2`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)
/-- The point of `Plane` with Cartesian coordinates `(x, y)`. -/
noncomputable def planePoint (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]
/-- The outward unit normal vector `(cos theta, sin theta)` at angle `theta`. -/
noncomputable def unitNormal (θ : ℝ) : Plane :=
  planePoint (Real.cos θ) (Real.sin θ)
/-- The counterclockwise unit tangent vector `(-sin theta, cos theta)` at angle `theta`. -/
noncomputable def unitTangent (θ : ℝ) : Plane :=
  planePoint (-Real.sin θ) (Real.cos θ)
/-- Counterclockwise Euclidean rotation of `Plane` by angle `phi`. -/
noncomputable def rotatePlane (φ : ℝ) (p : Plane) : Plane :=
  planePoint (Real.cos φ * p 0 - Real.sin φ * p 1) (Real.sin φ * p 0 + Real.cos φ * p 1)
/-- A compact strictly convex planar body in `Plane` (compact, convex, nonempty
interior, and strictly convex). -/
def IsStrictlyConvexBody (K : Set Plane) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ StrictConvex ℝ K
/-- The directional support function `h_K(theta) = sup_{p in K} <p, unitNormal theta>`. -/
noncomputable def supportFun (K : Set Plane) (θ : ℝ) : ℝ :=
  sSup ((fun p : Plane => @inner ℝ Plane _ p (unitNormal θ)) '' K)
/-- The directional width `w_K(theta) = h_K(theta) + h_K(theta + pi)` between
parallel supporting lines orthogonal to `unitNormal theta`. -/
noncomputable def widthFun (K : Set Plane) (θ : ℝ) : ℝ :=
  supportFun K θ + supportFun K (θ + Real.pi)
/-- A curve `gamma : R -> Plane` selecting at each angle `theta` a boundary point
of `K` achieving the support value `supportFun K theta`. -/
def IsSupportCurve (K : Set Plane) (γ : ℝ → Plane) : Prop :=
  ∀ θ : ℝ, γ θ ∈ K ∧ @inner ℝ Plane _ (γ θ) (unitNormal θ) = supportFun K θ
/-- Smoothness (`C^1` boundary regularity) of a planar convex body `K`: every
boundary point of `K` has a unique outward supporting unit normal modulo `2 * pi`. -/
def IsSmoothBoundary (K : Set Plane) : Prop :=
  ∀ p ∈ frontier K, ∀ θ₁ θ₂ : ℝ,
    @inner ℝ Plane _ p (unitNormal θ₁) = supportFun K θ₁ →
    @inner ℝ Plane _ p (unitNormal θ₂) = supportFun K θ₂ →
    ∃ k : ℤ, θ₂ = θ₁ + (k : ℝ) * (2 * Real.pi)
/-- Signed cumulative arc length along a support curve `gamma` from base angle
`theta_0` to angle `theta`, measured by total metric variation. -/
noncomputable def signedArcLength (γ : ℝ → Plane) (θ₀ θ : ℝ) : ℝ :=
  if θ₀ ≤ θ then (eVariationOn γ (Set.Icc θ₀ θ)).toReal
  else -(eVariationOn γ (Set.Icc θ θ₀)).toReal
/-- Unit-perimeter condition on `K`: `K` admits a support curve whose total
variation over `[0, 2 * pi]` equals `1`. -/
def HasUnitPerimeter (K : Set Plane) : Prop :=
  ∃ γ : ℝ → Plane, IsSupportCurve K γ ∧ eVariationOn γ (Set.Icc 0 (2 * Real.pi)) = 1
/-- Two-dimensional Lebesgue area of a planar set `K`. -/
noncomputable def planarArea (K : Set Plane) : ℝ :=
  (MeasureTheory.volume K).toReal
/-- The central symmetrization `(1 / 2) (K - K)` (normalized difference body) of `K`. -/
noncomputable def centralSymmetrization (K : Set Plane) : Set Plane :=
  (fun q : Plane × Plane => ((1 / 2 : ℝ) • (q.1 - q.2))) '' (K ×ˢ K)
/-- Central symmetry of `K` with respect to some center `c` in `Plane`. -/
def IsCentrallySymmetric (K : Set Plane) : Prop :=
  ∃ c : Plane, ∀ p : Plane, p ∈ K ↔ (2 : ℝ) • c - p ∈ K
/-- Euclidean congruence of planar sets under a full (possibly orientation-reversing)
isometry of `Plane`. -/
def AreEuclideanCongruent (K₁ K₂ : Set Plane) : Prop :=
  ∃ e : Plane ≃ᵢ Plane, e '' K₁ = K₂
/-- The planar convex set cut out as the intersection of supporting half-planes
`<p, unitNormal theta> <= h(theta)` over all `theta`. -/
noncomputable def bodyFromSupport (h : ℝ → ℝ) : Set Plane :=
  {p : Plane | ∀ θ : ℝ, @inner ℝ Plane _ p (unitNormal θ) ≤ h θ}
/-- Predicate that `f : R -> R` is the rolling width function of a smooth
strictly convex unit-perimeter planar body `K`. -/
def IsRollingWidthOf (K : Set Plane) (f : ℝ → ℝ) : Prop :=
  IsStrictlyConvexBody K ∧ IsSmoothBoundary K ∧ HasUnitPerimeter K ∧
    ∃ (γ : ℝ → Plane) (θ₀ : ℝ), IsSupportCurve K γ ∧
      ∀ θ : ℝ, f (signedArcLength γ θ₀ θ) = widthFun K θ
/-- Predicate that `f : R -> R` is realizable as the rolling width function of
some smooth strictly convex unit-perimeter planar body. -/
def IsRollingWidthFunction (f : ℝ → ℝ) : Prop :=
  ∃ K : Set Plane, IsRollingWidthOf K f
/-- Multi-valued rolling width relation of a general (possibly cornered)
strictly convex unit-perimeter body `K`, recording at each contact abscissa `x`
the set of heights swept as `K` touches or pivots at `(x, 0)`. -/
def IsCornerRollingProfileOf (K : Set Plane) (F : ℝ → Set ℝ) : Prop :=
  IsStrictlyConvexBody K ∧ HasUnitPerimeter K ∧
    ∃ (γ : ℝ → Plane) (θ₀ : ℝ), IsSupportCurve K γ ∧
      ∀ x : ℝ, F x = {y : ℝ | ∃ θ : ℝ, signedArcLength γ θ₀ θ = x ∧ widthFun K θ = y}
/-- Predicate that a general (possibly cornered) strictly convex unit-perimeter
body `K` has a single-valued rolling width function `f : R -> R`. -/
def IsSingleValuedRollingWidthOf (K : Set Plane) (f : ℝ → ℝ) : Prop :=
  IsStrictlyConvexBody K ∧ HasUnitPerimeter K ∧
    ∃ (γ : ℝ → Plane) (θ₀ : ℝ), IsSupportCurve K γ ∧
      ∀ θ : ℝ, f (signedArcLength γ θ₀ θ) = widthFun K θ
/-- The Cauchy-sine width integral `(1 / 2) * integral_{0}^{1} |sin (Theta y - theta)| dy`
associated to an arc-length normal-angle profile `Theta`. -/
noncomputable def cauchySineWidth (Θ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ y in (0 : ℝ)..1, |Real.sin (Θ y - θ)|
/-- Admissible continuous arc-length normal-angle profiles `Theta : R -> R` for
smooth strictly convex unit-perimeter planar bodies: continuous, strictly
increasing, degree-one quasi-periodic (`Theta (x + 1) = Theta x + 2 * pi`), and
satisfying Euclidean boundary closure. -/
def IsAdmissibleAngleProfile (Θ : ℝ → ℝ) : Prop :=
  Continuous Θ ∧ StrictMono Θ ∧ (∀ x : ℝ, Θ (x + 1) = Θ x + 2 * Real.pi) ∧
    (∫ x in (0 : ℝ)..1, Real.cos (Θ x)) = 0 ∧ (∫ x in (0 : ℝ)..1, Real.sin (Θ x)) = 0
/-- Admissible (possibly discontinuous) arc-length normal-angle profiles
`Theta : R -> R` for general strictly convex unit-perimeter planar bodies with
corners. -/
def IsCornerAngleProfile (Θ : ℝ → ℝ) : Prop :=
  StrictMono Θ ∧ (∀ x : ℝ, Θ (x + 1) = Θ x + 2 * Real.pi) ∧
    (∫ x in (0 : ℝ)..1, Real.cos (Θ x)) = 0 ∧ (∫ x in (0 : ℝ)..1, Real.sin (Θ x)) = 0
/-- Left limit `sup_{y < x} Theta(y)` of a monotone angle profile at `x`. -/
noncomputable def leftAngle (Θ : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup (Θ '' Set.Iio x)
/-- Right limit `inf_{y > x} Theta(y)` of a monotone angle profile at `x`. -/
noncomputable def rightAngle (Θ : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf (Θ '' Set.Ioi x)
/-- A `C^2_+` unit-perimeter planar convex body: a compact strictly convex
unit-perimeter body whose support function is `C^2` with strictly positive
radius of curvature `h(theta) + h''(theta) > 0` everywhere. -/
def IsC2PlusBody (K : Set Plane) : Prop :=
  IsStrictlyConvexBody K ∧ HasUnitPerimeter K ∧ ContDiff ℝ 2 (supportFun K) ∧
    ∀ θ : ℝ, 0 < supportFun K θ + deriv (deriv (supportFun K)) θ
/-- Predicate that `f : R -> R` is the rolling width function of a `C^2_+`
unit-perimeter planar convex body. -/
def IsC2PlusRollingWidth (f : ℝ → ℝ) : Prop :=
  ∃ K : Set Plane, IsC2PlusBody K ∧ IsRollingWidthOf K f
/-- A `C^1` orientation-preserving fixed-point-free circle involution lifted to
`R`: `x < tau x < x + 1`, `tau (tau x) = x + 1`, and `tau'(x) > 0`. -/
def IsCircleInvolution (τ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 τ ∧ (∀ x : ℝ, x < τ x ∧ τ x < x + 1) ∧
    (∀ x : ℝ, τ (τ x) = x + 1) ∧ ∀ x : ℝ, 0 < deriv τ x
/-- The intrinsic arc-length curvature-involution differential system governing
`C^2_+` rolling width functions `(f, kappa, tau)` on `R / Z`. -/
def SatisfiesCurvatureInvolutionSystem (f κ τ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ Function.Periodic f 1 ∧ (∀ x : ℝ, 0 < f x) ∧
    Continuous κ ∧ Function.Periodic κ 1 ∧ (∀ x : ℝ, 0 < κ x) ∧
    IsCircleInvolution τ ∧ ContDiff ℝ 1 (fun x : ℝ => deriv f x / κ x) ∧
    (∀ x : ℝ, f (τ x) = f x) ∧ (∀ x : ℝ, deriv τ x = κ x / κ (τ x)) ∧
    (∀ x : ℝ, deriv (fun t : ℝ => deriv f t / κ t) x + f x * κ x = 1 + deriv τ x) ∧
    (∫ x in (0 : ℝ)..1, κ x) = 2 * Real.pi ∧
    (∫ x in (0 : ℝ)..1, Real.cos (∫ t in (0 : ℝ)..x, κ t)) = 0 ∧
    (∫ x in (0 : ℝ)..1, Real.sin (∫ t in (0 : ℝ)..x, κ t)) = 0
/-- Admissible `pi`-antiperiodic radius-of-curvature perturbations `psi` inside
the isowidth fiber of a `C^2` width function `w`. -/
def IsIsowidthPerturbation (w ψ : ℝ → ℝ) : Prop :=
  Continuous ψ ∧ (∀ θ : ℝ, ψ (θ + Real.pi) = -ψ θ) ∧
    (∫ θ in (0 : ℝ)..Real.pi, ψ θ * Real.cos θ) = 0 ∧
    (∫ θ in (0 : ℝ)..Real.pi, ψ θ * Real.sin θ) = 0 ∧
    ∀ θ : ℝ, |ψ θ| < (1 / 2 : ℝ) * (w θ + deriv (deriv w) θ)
/-- Equivalence of two rolling width functions modulo shift and orientation
reversal of the rolling abscissa (`x |-> x + x_0` or `x |-> -x + x_0`). -/
def SameRollingProfile (f₁ f₂ : ℝ → ℝ) : Prop :=
  ∃ x₀ : ℝ, (∀ x : ℝ, f₂ x = f₁ (x + x₀)) ∨ ∀ x : ℝ, f₂ x = f₁ (-x + x₀)
/-- A `1`-periodic function `f : R -> R` admitting a finite partition of a
fundamental period into non-degenerate closed intervals on each of which `f` is
strictly increasing or strictly decreasing. -/
def IsPiecewiseStrictlyMonotonePeriodic (f : ℝ → ℝ) : Prop :=
  Function.Periodic f 1 ∧ ∃ (m : ℕ) (t : Fin (m + 1) → ℝ),
    0 < m ∧ StrictMono t ∧ t (Fin.last m) = t 0 + 1 ∧
      ∀ j : Fin m, StrictMonoOn f (Set.Icc (t j.castSucc) (t j.succ)) ∨
        StrictAntiOn f (Set.Icc (t j.castSucc) (t j.succ))
section
open Real Function Metric intervalIntegral
open Real (pi)
open Set hiding pi
open Filter hiding pi
open MeasureTheory (volume ae_iff IntegrableOn Measure measure_union_null lintegral_indicator
  ae_restrict_mem ae_restrict_of_ae ae_restrict_of_forall_mem restrict_Ioo_eq_restrict_Ioc
  ofReal_integral_eq_lintegral_ofReal integrableOn_const measure_mono measure_mono_null)
open Finset (mem_range mem_filter sum_congr mul_sum sum_le_sum sum_range_sub sum_range_succ
  sum_nonneg sum_add_distrib sum_sub_distrib sum_Ico_succ_top sum_range_add_sum_Ico sum_const
  card_range card_le_card card_pair card_image_of_injective one_lt_card range_mono
  orderEmbOfFin_mem range_orderEmbOfFin)
open ENNReal (ofReal toReal_ofReal ofReal_le_ofReal ofReal_lt_ofReal_iff ofReal_le_ofReal_iff
  ofReal_one ofReal_mul ofReal_add_le ofReal_sum_of_nonneg ofReal_toReal ofReal_coe_nnreal
  toReal_mono toReal_one toReal_mul measurable_ofReal)
open Int (floor_le lt_floor_add_one floor_eq_iff sub_one_lt_floor fract_nonneg fract_lt_one)
private noncomputable abbrev Ax := planePoint
private noncomputable abbrev uT := unitTangent
private abbrev Aj := bodyFromSupport
private abbrev AH := IsRollingWidthOf
private abbrev AQ := IsCentrallySymmetric
private abbrev AW := IsStrictlyConvexBody
private abbrev AS := IsSupportCurve
private abbrev Ba := HasUnitPerimeter
private abbrev AY := AreEuclideanCongruent
private noncomputable abbrev B6 := planarArea
private abbrev B5 := centralSymmetrization
private abbrev Av {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) (μ : Measure ℝ) (a b : ℝ) :=
 IntervalIntegrable f μ a b
private abbrev A1 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) :=
 Continuous f
private abbrev Aa {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (f' : E)
 (x : ℝ) := HasDerivAt f f' x
private abbrev AR {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :=
 Differentiable ℝ f
private abbrev Ab {α : Type*} (f : ℝ → α) (c : ℝ) := Periodic f c
private lemma AG {x : ℝ} (h1 : 0 ≤ x) (h2 : x ≤ pi) : 0 ≤ sin x :=
 sin_nonneg_of_nonneg_of_le_pi h1 h2
private lemma AV {x : ℝ} (h1 : 0 < x) (h2 : x < pi) : 0 < sin x := sin_pos_of_pos_of_lt_pi h1 h2
private lemma Ae {a b : ℝ} (h : a ≤ b) {c : ℝ} (hc : 0 ≤ c) : c * a ≤ c * b :=
 mul_le_mul_of_nonneg_left h hc
private lemma AJ {a b : ℝ} (h : a ≤ b) {c : ℝ} (hc : 0 ≤ c) : a * c ≤ b * c :=
 mul_le_mul_of_nonneg_right h hc
private lemma AP : A1 (abs : ℝ → ℝ) := continuous_abs
private lemma Ar (x y : ℝ) : dist x y = |x - y| := Real.dist_eq x y
private lemma AK (x : ℝ) : ‖x‖ = |x| := Real.norm_eq_abs x
private lemma Am {E : Type*} [SeminormedAddCommGroup E] (u v : E) : dist u v = ‖u - v‖ :=
 dist_eq_norm u v
private lemma B1 (x y : ℝ) : x • y = x * y := smul_eq_mul x y
private lemma Ag (x : ℝ) : 0 ≤ x ^ 2 := sq_nonneg x
private lemma AA {x : ℝ} (h : 0 ≤ x) : |x| = x := abs_of_nonneg h
private lemma An {x : ℝ} (h : 0 < x) : |x| = x := abs_of_pos h
private lemma Ap {α : Type*} [LinearOrder α] (a b : α) : min a b ≤ a := min_le_left a b
private lemma At {α : Type*} [LinearOrder α] (a b : α) : min a b ≤ b := min_le_right a b
private lemma Aw (x : ℝ) : Aa id 1 x := hasDerivAt_id x
private lemma Az (x : ℝ) : Aa sin (cos x) x := hasDerivAt_sin x
private lemma Ay (x : ℝ) : Aa cos (-sin x) x := hasDerivAt_cos x
private lemma AI {X : Type*} [TopologicalSpace X] {s : Set X} : interior s ⊆ s := interior_subset
private lemma AE {G : Type*} [AddGroup G] (a b : G) : a - b + b = a := sub_add_cancel a b
private lemma AO {G : Type*} [AddCommGroup G] (a b : G) : a + b - a = b := add_sub_cancel_left a b
private lemma AB {E : Type*} [SeminormedAddCommGroup E] (u : E) : 0 ≤ ‖u‖ := norm_nonneg u
private lemma A5 : 0 < pi := pi_pos
private lemma Au : 0 < 2 * pi := two_pi_pos
private lemma AN : pi ≠ 0 := pi_ne_zero
private abbrev SP := Set Plane
private lemma Z4 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {y : Y} :
 A1 (fun _ : X => y) := continuous_const
private lemma ZE : (0 : ℝ) ≤ 1 := zero_le_one
private lemma Z0 : (0 : ℝ) < 1 := zero_lt_one
private lemma ZD {G : Type*} [AddGroup G] (a : G) : a - 0 = a := sub_zero a
private lemma ZF {G : Type*} [AddZeroClass G] (a : G) : 0 + a = a := zero_add a
private lemma Zr {M : Type*} [MulOneClass M] (a : M) : a * 1 = a := mul_one a
private lemma Zt {a b : ℝ} (h : 0 ≤ a) (k : 0 ≤ b) : 0 ≤ a * b := mul_nonneg h k
private lemma Zb {a b : ℝ} (h : 0 ≤ a) (k : 0 ≤ b) : 0 ≤ a / b := div_nonneg h k
private lemma Zu {a b : ℝ} (h : 0 < a) (k : 0 < b) : 0 < a * b := mul_pos h k
private lemma Zc {a b : ℝ} (h : 0 < a) (k : 0 < b) : 0 < a / b := div_pos h k
private lemma Zg {a : ℝ} (h : 0 < a) : 0 < a / 2 := half_pos h
private lemma Zo {α : Type*} [PartialOrder α] {a b : α} (h : a ≤ b) (k : b ≤ a) : a = b :=
 le_antisymm h k
private lemma Zd {α : Type*} [PartialOrder α] {a b : α} (h : a ≤ b) : a = b ∨ a < b :=
 eq_or_lt_of_le h
private lemma Zq {α : Type*} [PartialOrder α] {a b : α} (h : a ≤ b) (k : a ≠ b) : a < b :=
 lt_of_le_of_ne h k
private lemma Zs {α : Type*} [LinearOrder α] (a b : α) : a ≤ max a b := le_max_left a b
private lemma Zy (x : ℝ) : |sin x| ≤ 1 := abs_sin_le_one x
private lemma Z2 (x : ℝ) : |cos x| ≤ 1 := abs_cos_le_one x
private lemma Z1 (x : ℝ) : 0 ≤ |x| := abs_nonneg x
private lemma Zp (x : ℝ) : x < Int.floor x + 1 := lt_floor_add_one x
private lemma Zz (x : ℝ) : sin x ^ 2 + cos x ^ 2 = 1 := sin_sq_add_cos_sq x
private lemma ZB (x : ℝ) : sin (x + pi) = -sin x := sin_add_pi x
private lemma ZC (x : ℝ) : sin (x + 2 * pi) = sin x := sin_add_two_pi x
private lemma Z7 (x : ℝ) : cos (x + pi) = -cos x := cos_add_pi x
private lemma Z8 (x : ℝ) : cos (x + 2 * pi) = cos x := cos_add_two_pi x
private lemma Zl (u v w : Plane) : inner ℝ (u - v) w = inner ℝ u w - inner ℝ v w :=
 inner_sub_left u v w
private lemma Zh (u v w : Plane) : inner ℝ (u + v) w = inner ℝ u w + inner ℝ v w :=
 inner_add_left u v w
private lemma Zi (r : ℝ) (u v : Plane) : inner ℝ (r • u) v = r * inner ℝ u v :=
 inner_smul_left u v r
private lemma Zk (u v : Plane) (r : ℝ) : inner ℝ u (r • v) = r * inner ℝ u v :=
 inner_smul_right u v r
private lemma Zj (u v : Plane) : inner ℝ u (-v) = -inner ℝ u v := inner_neg_right u v
private lemma Z9 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
 [NormedSpace ℝ F] {n : WithTop ℕ∞} {c : F} : ContDiff ℝ n (fun _ : E => c) := contDiff_const
private lemma Ze {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {a b : E}
 {x : ℝ} (h : Aa f a x) (e : a = b) : Aa f b x := HasDerivAt.congr_deriv h e
private lemma Zf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {x : ℝ}
 (h : DifferentiableAt ℝ f x) : Aa f (deriv f x) x := h.hasDerivAt
private lemma Z6 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {s : Set X}
 (h : A1 f) : ContinuousOn f s := h.continuousOn
private lemma Z3 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {x : X}
 (h : A1 f) : ContinuousAt f x := h.continuousAt
private lemma Zv {α β : Type*} [PartialOrder α] [Preorder β] {f : α → β} (h : StrictMono f) :
 Monotone f := StrictMono.monotone h
private lemma Za {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {n : WithTop ℕ∞}
 (h : ContDiff ℝ n f) (hn : n ≠ 0) : AR f := h.differentiable hn
private lemma Z5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {n : WithTop ℕ∞}
 (h : ContDiff ℝ n f) (hn : 1 ≤ n) : A1 (deriv f) := h.continuous_deriv hn
private lemma Zm {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (h : A1 f) (a b : ℝ) :
 Av f volume a b := h.intervalIntegrable a b
private lemma Aq {a b : ℝ} : 0 ≤ a - b ↔ b ≤ a := sub_nonneg
private lemma Ao {a b : ℝ} : 0 < a - b ↔ b < a := sub_pos
private lemma B0 {a : ℝ} : 0 ≤ a⁻¹ ↔ 0 ≤ a := inv_nonneg
private lemma B4 (x : ℝ) : cos x ^ 2 + sin x ^ 2 = 1 := cos_sq_add_sin_sq x
private lemma As : A1 sin := continuous_sin
private lemma AF : A1 cos := continuous_cos
private lemma B7 {x : ℝ} (h : 0 < x) (y : ℝ) : 0 < x ^ y := rpow_pos_of_pos h y
private lemma Bh {x : ℝ} (h : 0 ≤ x) (y : ℝ) : 0 ≤ x ^ y := rpow_nonneg h y
private lemma B2 {a b : ℝ} {f : ℝ → ℝ} (h : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
 Icc (f a) (f b) ⊆ f '' Icc a b := intermediate_value_Icc h hf
private lemma Bj {a b : ℝ} {f : ℝ → ℝ} (h : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
 Icc (f b) (f a) ⊆ f '' Icc a b := intermediate_value_Icc' h hf
private lemma A8 {f g : ℝ → ℝ} {a b : ℝ} (hf : Av f volume a b) (hg : Av g volume a b) :
 (∫ x in a..b, f x + g x) = (∫ x in a..b, f x) + ∫ x in a..b, g x := integral_add hf hg
private lemma A9 {f g : ℝ → ℝ} {a b : ℝ} (hf : Av f volume a b) (hg : Av g volume a b) :
 (∫ x in a..b, f x - g x) = (∫ x in a..b, f x) - ∫ x in a..b, g x := integral_sub hf hg
private lemma A4 {f : ℝ → ℝ} {a b c : ℝ} (h1 : Av f volume a b) (h2 : Av f volume b c) :
 (∫ x in a..b, f x) + (∫ x in b..c, f x) = ∫ x in a..c, f x :=
 integral_add_adjacent_intervals h1 h2
private lemma A6 {f g : ℝ → ℝ} {a b : ℝ} (h : a ≤ b) (hf : Av f volume a b)
 (hg : Av g volume a b) (hfg : ∀ x ∈ Icc a b, f x ≤ g x) :
 (∫ x in a..b, f x) ≤ ∫ x in a..b, g x := integral_mono_on h hf hg hfg
private lemma Ah {f f' : ℝ → ℝ} {a b : ℝ} (hd : ∀ x ∈ uIcc a b, Aa f (f' x) x)
 (hi : Av f' volume a b) : (∫ x in a..b, f' x) = f b - f a :=
 integral_eq_sub_of_hasDerivAt hd hi
private lemma A0 (r : ℝ) (f : ℝ → ℝ) {a b : ℝ} :
 (∫ x in a..b, r * f x) = r * ∫ x in a..b, f x := integral_const_mul r f
private lemma Ac (r : ℝ) (f : ℝ → ℝ) {a b : ℝ} :
 (∫ x in a..b, f x * r) = (∫ x in a..b, f x) * r := integral_mul_const r f
private lemma A2 {f g : ℝ → ℝ} {a b : ℝ} (h : EqOn f g (uIcc a b)) :
 (∫ x in a..b, f x) = ∫ x in a..b, g x := integral_congr h
private lemma Ad (c : ℝ) {a b : ℝ} : (∫ _ in a..b, c) = (b - a) * c := integral_const c
private lemma Af (f : ℝ → ℝ) (d : ℝ) {a b : ℝ} :
 (∫ x in a..b, f (x + d)) = ∫ x in a + d..b + d, f x := integral_comp_add_right f d
private lemma AM (f : ℝ → ℝ) (d : ℝ) {a b : ℝ} :
 (∫ x in a..b, f (d - x)) = ∫ x in d - b..d - a, f x := integral_comp_sub_left f d
private lemma Ak {f : ℝ → ℝ} {a b : ℝ} (h : a ≤ b) (hf : ∀ x ∈ Icc a b, 0 ≤ f x) :
 0 ≤ ∫ x in a..b, f x := integral_nonneg h hf
private lemma AD {f : ℝ → ℝ} {a b : ℝ} (hf : Av f volume a b)
 (hm : StronglyMeasurableAtFilter f (nhds b) volume) (hc : ContinuousAt f b) :
 Aa (fun u => ∫ x in a..u, f x) (f b) b := integral_hasDerivAt_right hf hm hc
private lemma A7 {f : ℝ → ℝ} {a b : ℝ} (h : A1 f) : Av f volume a b := h.intervalIntegrable a b
private lemma A3 {f : ℝ → ℝ} {a b : ℝ} (h : A1 f := by fun_prop) : Av f volume a b :=
  h.intervalIntegrable a b
private abbrev Al := Finset.range
private lemma Ai {c a b : ℝ} : Av (fun _ => c) volume a b := intervalIntegrable_const
private lemma P3 (x y : ℝ) : Ax x y 0 = x := rfl
private lemma P2 (x y : ℝ) : Ax x y 1 = y := rfl
private lemma Pd (p q : Plane) : inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
 rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [mul_comm]
private lemma Pm (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
 rw [← real_inner_self_eq_norm_sq, Pd]; ring
private lemma Pk {p q : Plane} (t : p 0 = q 0) (u : p 1 = q 1) : p = q := by
 ext i; fin_cases i
 · exact t
 · exact u
private lemma Pz (t : ℝ) : ‖unitNormal t‖ = 1 := by
 have u : ‖unitNormal t‖ ^ 2 = 1 := by rw [Pm]; simp [unitNormal, planePoint, cos_sq_add_sin_sq]
 nlinarith [AB (unitNormal t)]
private lemma Qs (t : ℝ) : ‖uT t‖ = 1 := by
 have u : ‖uT t‖ ^ 2 = 1 := by
  rw [Pm]; simp only [unitTangent, P3, P2]; linarith [sin_sq_add_cos_sq t]
 nlinarith [AB (uT t)]
private lemma Pa (t : ℝ) : unitNormal (t + pi) = -unitNormal t := by
 refine Pk ?_ ?_ <;>
  simp [unitNormal, planePoint, cos_add_pi, sin_add_pi]
private lemma Qb (t : ℝ) : unitNormal (t + 2 * pi) = unitNormal t := by
 refine Pk ?_ ?_ <;>
  simp [unitNormal, planePoint, cos_add_two_pi, sin_add_two_pi]
private lemma W5 : Ab unitNormal (2 * pi) := Qb
private lemma Pq (t : ℝ) : inner ℝ (unitNormal t) (unitNormal t) = 1 := by
 rw [Pd]; simp only [unitNormal, P3, P2]; linarith [B4 t]
private lemma Qu (t : ℝ) : inner ℝ (uT t) (uT t) = 1 := by
 rw [Pd]; simp only [unitTangent, P3, P2]; linarith [sin_sq_add_cos_sq t]
private lemma W3 (t : ℝ) : inner ℝ (unitNormal t) (uT t) = 0 := by
 rw [Pd]; simp only [unitNormal, unitTangent, P3, P2]; ring
private lemma Pb (t u : ℝ) : inner ℝ (uT t) (unitNormal u) = -sin (t - u) := by
 rw [Pd, sin_sub]; simp only [unitTangent, unitNormal, P3, P2]; ring
private lemma Wr (t u : ℝ) : inner ℝ (uT t) (uT u) = cos (t - u) := by
 rw [Pd, cos_sub]; simp only [unitTangent, P3, P2]; ring
private lemma Qc (v : Plane) (t : ℝ) : ‖v‖ ^ 2 = (inner ℝ v (unitNormal t)) ^ 2 +
 (inner ℝ v (uT t)) ^ 2 := by
 rw [Pm, Pd, Pd]; simp only [unitNormal, unitTangent, P3, P2]
 linear_combination (v 0 ^ 2 + v 1 ^ 2) * (B4 t).symm
private lemma Qd (t u : ℝ) : ‖unitNormal t - unitNormal u‖ ≤ |t - u| := by
 have e : ‖unitNormal t - unitNormal u‖ ^ 2 ≤ |t - u| ^ 2 := by
  rw [Pm]; simp only [PiLp.sub_apply, unitNormal, P3, P2]; have h1 := abs_cos_sub_cos_le t u
  have h2 := abs_sin_sub_sin_le t u
  have h3 : (cos t - cos u) ^ 2 + (sin t - sin u) ^ 2 = 4 * sin ((t - u) / 2) ^ 2 := by
   have c : cos (t - u) = cos t * cos u + sin t * sin u := cos_sub t u
   have z : cos (t - u) = 1 - 2 * sin ((t - u) / 2) ^ 2 := by
    have := cos_two_mul ((t - u) / 2); have d := Zz ((t - u) / 2)
    have v : 2 * ((t - u) / 2) = t - u := (by ring); rw [v] at this; linarith
   linarith [B4 t, B4 u]
  have b : |sin ((t - u) / 2)| ≤ |(t - u) / 2| := abs_sin_le_abs
  have a : sin ((t - u) / 2) ^ 2 ≤ ((t - u) / 2) ^ 2 := by
   rw [← sq_abs (sin _), ← sq_abs ((t - u) / 2)]; exact pow_le_pow_left₀ (Z1 _) b 2
  rw [sq_abs]; linarith
 nlinarith [AB (unitNormal t - unitNormal u), Z1 (t - u)]
private lemma Qq (t u : ℝ) : ‖uT t - uT u‖ ≤ |t - u| := by
 have v : ‖uT t - uT u‖ = ‖unitNormal t - unitNormal u‖ := by
  have z : ‖uT t - uT u‖ ^ 2 = ‖unitNormal t - unitNormal u‖ ^ 2 := by
   rw [Pm, Pm]; simp only [PiLp.sub_apply, unitTangent, unitNormal, P3, P2]; ring
  nlinarith [norm_nonneg (uT t - uT u), AB (unitNormal t - unitNormal u)]
 rw [v]; exact Qd t u
private lemma Y1 (φ : ℝ) (p : Plane) : ‖rotatePlane φ p‖ = ‖p‖ := by
 have t : ‖rotatePlane φ p‖ ^ 2 = ‖p‖ ^ 2 := by
  rw [Pm, Pm]; simp only [rotatePlane, P3, P2]; linear_combination (p 0 ^ 2 + p 1 ^ 2) * B4 φ
 nlinarith [AB (rotatePlane φ p), AB p]
private lemma Y2 (φ : ℝ) (p q : Plane) :
 rotatePlane φ (p - q) = rotatePlane φ p - rotatePlane φ q := by
 refine Pk ?_ ?_ <;> {
  simp only [rotatePlane, P3, P2, PiLp.sub_apply]; ring
 }
private lemma Vr (φ t : ℝ) (p : Plane) :
 rotatePlane φ (rotatePlane t p) = rotatePlane (φ + t) p := by
 refine Pk ?_ ?_ <;> {
   simp only [rotatePlane, P3, P2, cos_add, sin_add]; ring
 }
private lemma Wh (p : Plane) : rotatePlane 0 p = p := by
  refine Pk ?_ ?_ <;> simp [rotatePlane, planePoint]
private noncomputable def Y6 (φ : ℝ) : Plane ≃ᵢ Plane where
  toFun := rotatePlane φ
  invFun := rotatePlane (-φ)
  left_inv p := by rw [Vr, neg_add_cancel, Wh]
  right_inv p := by rw [Vr, add_neg_cancel, Wh]
  isometry_toFun := Isometry.of_dist_eq fun p q => by rw [Am, Am, ← Y2, Y1]
private noncomputable def Py (p : Plane) : Plane := Ax (p 0) (-p 1)
private noncomputable def Pg : Plane ≃ᵢ Plane where
  toFun := Py
  invFun := Py
  left_inv p := by refine Pk ?_ ?_ <;> simp [Py, planePoint]
  right_inv p := by refine Pk ?_ ?_ <;> simp [Py, planePoint]
  isometry_toFun := Isometry.of_dist_eq fun p q => by
    rw [Am, Am]; have t : ‖Py p - Py q‖ ^ 2 = ‖p - q‖ ^ 2 := by
      rw [Pm, Pm]; simp only [Py, PiLp.sub_apply, P3, P2]; ring
    nlinarith [AB (Py p - Py q), AB (p - q)]
private lemma Vk {K : SP} (hK : IsCompact K) (t : ℝ) :
 BddAbove ((fun p : Plane => inner ℝ p (unitNormal t)) '' K) :=
 (hK.image (continuous_id.inner Z4)).bddAbove
private lemma P5 {K : SP} (u : IsCompact K) {p : Plane}
 (v : p ∈ K) (t : ℝ) : inner ℝ p (unitNormal t) ≤ supportFun K t :=
 le_csSup (Vk u t) ⟨p, v, rfl⟩
private lemma Pe {K : SP} (hK : IsCompact K) (hne : K.Nonempty)
 (t : ℝ) : ∃ p ∈ K, inner ℝ p (unitNormal t) = supportFun K t :=
 (hK.image (continuous_id.inner Z4)).sSup_mem (hne.image _)
private lemma P9 (K : Set Plane) : Ab (supportFun K) (2 * pi) := fun θ => by simp [supportFun, Qb]
private lemma Q5 (K : Set Plane) : Ab (widthFun K) pi := fun t => by
 unfold widthFun; have h : t + pi + pi = t + 2 * pi := (by ring); rw [h, P9 K t, add_comm]
private lemma Ww {K : SP} (hK : IsCompact K) (b : K.Nonempty) :
 ∃ R : ℝ, 0 ≤ R ∧ ∀ t u : ℝ, |supportFun K t - supportFun K u| ≤ R * |t - u| := by
 obtain ⟨R, d⟩ := hK.isBounded.subset_closedBall (0 : Plane)
 refine ⟨max R 0, le_max_right _ _, fun t u => abs_le.mpr ⟨?_, ?_⟩⟩
 · obtain ⟨p, a, c⟩ := Pe hK b u
   have v : ‖p‖ ≤ max R 0 := le_trans (by simpa using d a) (le_max_left _ _)
   have z : inner ℝ p (unitNormal u) - inner ℝ p (unitNormal t) ≤ max R 0 * |t - u| := by
    rw [← inner_sub_right]
    calc inner ℝ p (unitNormal u - unitNormal t)
        ≤ ‖p‖ * ‖unitNormal u - unitNormal t‖ := real_inner_le_norm _ _
     _ ≤ max R 0 * |u - t| := mul_le_mul v (Qd u t) (AB _) (le_max_right _ _)
     _ = max R 0 * |t - u| := by rw [abs_sub_comm]
   linarith [P5 hK a t]
 · obtain ⟨p, a, c⟩ := Pe hK b t
   have v : ‖p‖ ≤ max R 0 := le_trans (by simpa using d a) (le_max_left _ _)
   have z : inner ℝ p (unitNormal t) - inner ℝ p (unitNormal u) ≤ max R 0 * |t - u| := by
    rw [← inner_sub_right]
    calc inner ℝ p (unitNormal t - unitNormal u)
        ≤ ‖p‖ * ‖unitNormal t - unitNormal u‖ := real_inner_le_norm _ _
     _ ≤ max R 0 * |t - u| := mul_le_mul v (Qd t u) (AB _) (le_max_right _ _)
   linarith [P5 hK a u]
private lemma Qg {K : SP} (c : IsCompact K) (a : K.Nonempty) : A1 (supportFun K) := by
 obtain ⟨R, _, d⟩ := Ww c a; refine Metric.continuous_iff.mpr fun v u b => ?_
 refine ⟨u / (|R| + 1), Zc b (by positivity), fun z t => ?_⟩
 rw [Ar] at t ⊢
 calc |supportFun K z - supportFun K v|
     ≤ R * |z - v| := d z v
  _ ≤ (|R| + 1) * |z - v| := AJ (by linarith [le_abs_self R]) (Z1 _)
  _ < (|R| + 1) * (u / (|R| + 1)) := mul_lt_mul_of_pos_left t (by positivity)
  _ = u := mul_div_cancel₀ u (by positivity)
private lemma Pw {K : SP} (b : IsCompact K)
 (v : (interior K).Nonempty) (u : ℝ) : 0 < widthFun K u := by
 obtain ⟨c, e⟩ := v; obtain ⟨r, d, t⟩ := Metric.isOpen_iff.mp isOpen_interior c e
 have g : c + (r / 2) • unitNormal u ∈ K := AI (t (by
  rw [mem_ball, Am, AO, norm_smul, Pz, AK, An (Zg d)]
  linarith))
 have h : c - (r / 2) • unitNormal u ∈ K := AI (t (by
  rw [mem_ball, Am, sub_sub_cancel_left, norm_neg, norm_smul, Pz, AK, An (Zg d)]
  linarith))
 have z := P5 b g u; have a := P5 b h (u + pi)
 rw [Pa, Zj, Zl, Zi, Pq] at a
 rw [inner_add_left, inner_smul_left, Pq] at z; simp only [conj_trivial, mul_one] at z a
 unfold widthFun; linarith
/-- Horizontal-line rolling kinematics: when a compact nonempty planar body `K`
is rotated by `-(theta + pi / 2)` and translated so that a point `p_0 in K`
achieving `supportFun K theta` is placed at `(x, 0)` on the horizontal axis, the
placed body lies in the closed upper half-plane, touches the horizontal axis at
`(x, 0)`, and the supremum of the vertical coordinates of its points equals
`widthFun K theta`. -/
theorem rolling_height_eq_widthFun {K : Set Plane} (hK : IsCompact K) {p₀ : Plane}
    (hp₀ : p₀ ∈ K) {θ : ℝ}
    (hsupp : @inner ℝ Plane _ p₀ (unitNormal θ) = supportFun K θ) (x : ℝ) :
    let place : Plane → Plane := fun p =>
      rotatePlane (-(θ + Real.pi / 2)) (p - p₀) + planePoint x 0
    place p₀ = planePoint x 0 ∧
      (∀ q ∈ place '' K, 0 ≤ q 1) ∧
      sSup ((fun q : Plane => q 1) '' (place '' K)) = widthFun K θ := by
 intro place
 have u : ∀ p : Plane, (place p) 1 = supportFun K θ - inner ℝ p (unitNormal θ) := fun p => by
  simp only [place, rotatePlane, PiLp.add_apply, PiLp.sub_apply, P2, add_zero]
  have d : sin (-(θ + pi / 2)) = -cos θ := by rw [sin_neg, sin_add_pi_div_two]
  have c : cos (-(θ + pi / 2)) = -sin θ := by rw [cos_neg, cos_add_pi_div_two]
  rw [d, c, ← hsupp, Pd, Pd]; simp only [unitNormal, P3, P2]; ring
 refine ⟨?_, ?_, ?_⟩
 · refine Pk ?_ ?_ <;> simp [place, rotatePlane, planePoint]
 · rintro _ ⟨p, hp, rfl⟩; rw [u p]; linarith [P5 hK hp θ]
 · have z : (fun q : Plane => q 1) '' (place '' K) = (fun t => supportFun K θ + t) ''
         ((fun p : Plane => inner ℝ p (unitNormal (θ + pi))) '' K) := by
     ext y
     simp only [Set.mem_image, exists_exists_and_eq_and]
     refine ⟨fun ⟨p, hp, hy⟩ => ⟨p, hp, ?_⟩, fun ⟨p, hp, hy⟩ => ⟨p, hp, ?_⟩⟩
     · rw [u p] at hy; rw [Pa, Zj]; linarith
     · rw [u p]; rw [Pa, Zj] at hy; linarith
   rw [z]; obtain ⟨q, b, a⟩ := Pe hK ⟨p₀, hp₀⟩ (θ + pi); refine Zo ?_ ?_
   · refine csSup_le ⟨supportFun K θ + inner ℝ q (unitNormal (θ + pi)), ⟨_, ⟨q, b, rfl⟩, rfl⟩⟩ ?_
     rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; unfold widthFun; linarith [P5 hK hp (θ + pi)]
   · have v : BddAbove ((fun t => supportFun K θ + t) ''
         ((fun p : Plane => inner ℝ p (unitNormal (θ + pi))) '' K)) :=
       Monotone.map_bddAbove (fun _ _ hab => add_le_add_right hab _) (Vk hK (θ + pi))
     unfold widthFun; rw [← a]; exact le_csSup v ⟨_, ⟨q, b, rfl⟩, rfl⟩
private lemma V2 {K : SP} (a : IsCompact K) {p : Plane}
 (b : p ∈ K) {v : ℝ} (hs : inner ℝ p (unitNormal v) = supportFun K v) :
 p ∈ frontier K := by
 refine ⟨subset_closure b, fun u => ?_⟩
 obtain ⟨r, d, t⟩ := Metric.isOpen_iff.mp isOpen_interior p u
 have c : p + (r / 2) • unitNormal v ∈ K := AI (t (by
  rw [mem_ball, Am, AO, norm_smul, Pz, AK, An (Zg d)]
  linarith))
 have z := P5 a c v; rw [inner_add_left, inner_smul_left, Pq, conj_trivial, mul_one, hs] at z
 linarith
private lemma Pp {K : SP} (d : AW K) {p q : Plane} (e : p ∈ K) (g : q ∈ K) {z : ℝ}
 (b : inner ℝ p (unitNormal z) = supportFun K z)
 (c : inner ℝ q (unitNormal z) = supportFun K z) : p = q := by
 by_contra hne
 have t : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q ∈ interior K :=
  d.2.2.2 e g hne (by norm_num) (by norm_num) (by norm_num)
 have u : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q ∈ K := AI t
 have v : inner ℝ ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) (unitNormal z) = supportFun K z := by
  rw [Zh, Zi, Zi, b, c]; simp
  ring
 have a := V2 d.1 u v; exact a.2 t
private lemma Ve {K : SP} (w : AW K) {l : ℝ → Plane} (d : AS K l) : A1 l := by
 have B : K.Nonempty := w.2.2.1.mono AI; have h : A1 (supportFun K) := Qg w.1 B
 refine continuous_iff_continuousAt.mpr ?_
 intro t; by_contra hnot
 rw [Metric.continuousAt_iff] at hnot; push Not at hnot; obtain ⟨F, E, c⟩ := hnot
 have o : ∀ n : ℕ, ∃ v : ℝ, dist v t < 1 / ((n : ℝ) + 1) ∧ F ≤ dist (l v) (l t) :=
  fun n => c (1 / ((n : ℝ) + 1)) (by positivity)
 choose v r s using o; have j : Tendsto v atTop (nhds t) := Metric.tendsto_atTop.mpr fun y m => by
  obtain ⟨N, x⟩ := exists_nat_gt (1 / y); refine ⟨N, fun n hn => lt_trans (r n) ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  have A : 1 / y < (n : ℝ) + 1 := by have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
  have := (div_lt_iff₀ m).mp A; linarith
 obtain ⟨q, C, a, i, u⟩ := w.1.isSeqCompact fun n => (d (v n)).1
 have b : Tendsto (v ∘ a) atTop (nhds t) := j.comp i.tendsto_atTop
 have D : Tendsto (fun n => unitNormal (v (a n))) atTop (nhds (unitNormal t)) := by
  refine Metric.tendsto_atTop.mpr fun y m => ?_
  obtain ⟨N, x⟩ := Metric.tendsto_atTop.mp b y m
  exact ⟨N, fun n hn => lt_of_le_of_lt
   (by rw [Am]; simpa only [Ar, comp_apply] using Qd (v (a n)) t) (x n hn)⟩
 have k : Tendsto (fun n => inner ℝ (l (v (a n))) (unitNormal (v (a n))))
  atTop (nhds (inner ℝ q (unitNormal t))) :=
  Tendsto.inner u D
 have z : Tendsto (fun n => supportFun K (v (a n))) atTop
  (nhds (supportFun K t)) := (h.continuousAt.tendsto).comp b
 have e : (fun n => inner ℝ (l (v (a n))) (unitNormal (v (a n)))) =
  fun n => supportFun K (v (a n)) := funext fun n => (d (v (a n))).2
 rw [e] at k; have g : inner ℝ q (unitNormal t) = supportFun K t := tendsto_nhds_unique k z
 have p : q = l t := Pp w C (d t).1 g (d t).2; rw [p] at u
 obtain ⟨N, x⟩ := Metric.tendsto_atTop.mp u F E; exact not_lt_of_ge (s (a N)) (x N (le_refl N))
private lemma Vq {K : Set Plane} (z : AW K) {v : ℝ → Plane} (t : AS K v) : Ab v (2 * pi) :=
 fun u => Pp z (t (u + 2 * pi)).1 (t u).1 (t (u + 2 * pi)).2 (by rw [Qb, P9]; exact (t u).2)
private lemma Va {K : SP} (k : AW K) {p : Plane} (s : p ∈ frontier K) :
 ∃ e : ℝ, inner ℝ p (unitNormal e) = supportFun K e := by
 obtain ⟨c, C⟩ := k.2.2.1; have B : Disjoint (interior K) {p} := disjoint_singleton_right.mpr s.2
 obtain ⟨f, z⟩ := geometric_hahn_banach_open_point k.2.1.interior isOpen_interior s.2
 have h : f ≠ 0 := by intro d; have := z c C; simp [d] at this
 let v : Plane := Ax (f (Ax 1 0)) (f (Ax 0 1))
 have g : ∀ q : Plane, f q = inner ℝ v q := fun q => by
  have w : q = q 0 • Ax 1 0 + q 1 • Ax 0 1 := by refine Pk ?_ ?_ <;> simp [planePoint]
  conv_lhs => rw [w]
  rw [map_add, map_smul, map_smul, Pd]; simp only [v, P3, P2, smul_eq_mul]; ring
 have j : v ≠ 0 := fun d => h (by ext q; simp [g, d])
 have a : 0 < ‖v‖ := norm_pos_iff.mpr j; let u : Plane := (‖v‖⁻¹) • v
 have o : u 0 ^ 2 + u 1 ^ 2 = 1 := by
  rw [← Pm, norm_smul, AK, abs_inv, abs_norm, inv_mul_cancel₀ (ne_of_gt a), one_pow]
 have b : ∃ e : ℝ, unitNormal e = u := by
  have d : |u 0| ≤ 1 := (by nlinarith [Ag (u 1), sq_abs (u 0)]); rcases le_total 0 (u 1) with r | r
  · refine ⟨arccos (u 0), Pk ?_ ?_⟩
    · simp [unitNormal, planePoint, cos_arccos (abs_le.mp d).1 (abs_le.mp d).2]
    · simp only [unitNormal, P2, sin_arccos]; have : 1 - u 0 ^ 2 = u 1 ^ 2 := by linarith
      rw [this, sqrt_sq r]
  · refine ⟨-arccos (u 0), Pk ?_ ?_⟩
    · simp [unitNormal, planePoint, cos_neg, cos_arccos (abs_le.mp d).1 (abs_le.mp d).2]
    · simp only [unitNormal, P2, sin_neg, sin_arccos]
      have : 1 - u 0 ^ 2 = (-u 1) ^ 2 := (by linarith); rw [this, sqrt_sq (by linarith), neg_neg]
 obtain ⟨e, A⟩ := b; refine ⟨e, Zo (P5 k.1 (k.1.isClosed.closure_eq ▸ s.1) e) ?_⟩
 refine csSup_le ⟨inner ℝ p (unitNormal e), p, k.1.isClosed.closure_eq ▸ s.1, rfl⟩ ?_
 rintro _ ⟨q, w, rfl⟩; have l : f q ≤ f p := by
  have n : ∀ t : ℝ, 0 < t → t < 1 → f ((1 - t) • c + t • q) < f p := fun t ht0 ht1 => by
   have D := z _ (k.2.1.add_smul_sub_mem_interior
    w C ⟨Ao.mpr ht1, by linarith⟩)
   have y : q + (1 - t) • (c - q) = (1 - t) • c + t • q := by ext i; simp; ring
   rwa [y] at D
  have m : Tendsto (fun t : ℝ => f ((1 - t) • c + t • q))
   (nhdsWithin 1 (Ioo 0 1)) (nhds (f q)) := by
   have x : A1 fun t : ℝ => f ((1 - t) • c + t • q) :=
    f.continuous.comp (((continuous_const.sub continuous_id).smul Z4).add (continuous_id.smul Z4))
   have r : f ((1 - (1 : ℝ)) • c + (1 : ℝ) • q) = f q := by simp
   exact r ▸ x.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have E : (nhdsWithin (1 : ℝ) (Ioo 0 1)).NeBot :=
   mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; norm_num)
  exact le_of_tendsto m (eventually_of_mem self_mem_nhdsWithin
   fun t ht => le_of_lt (n t ht.1 ht.2))
 rw [g, g] at l; rw [A]; simp only [u, Zk, real_inner_comm v]
 exact mul_le_mul_of_nonneg_left l (inv_nonneg.mpr (le_of_lt a))
private lemma Qn {K : SP} (U : IsCompact K)
 {z : ℝ → Plane} (j : AS K z) {c : Plane} {r R : ℝ}
 (F : 0 < r) (hR : 0 < R)
 (B : closedBall c r ⊆ K) (l : K ⊆ closedBall c R)
 {t u : ℝ} (X : t ≤ u) (w : u - t ≤ r / (2 * R)) :
 ‖z u - z t‖ ≤ (2 * R / r) * ((inner ℝ (z u - c) (uT u) -
  inner ℝ (z t - c) (uT t)) + R * (u - t)) := by
 set v := u - t; have g : 0 ≤ v := Aq.mpr X; have y : v ≤ 1 / 2 := by
  have h8 : r ≤ R := by
   have A : c + r • unitNormal 0 ∈ closedBall c R := l (B (by
    rw [mem_closedBall, Am, AO, norm_smul, Pz, AK, An F, Zr]))
   rw [mem_closedBall, Am, AO, norm_smul, Pz, AK, An F, Zr] at A; exact A
  calc v ≤ r / (2 * R) := w
    _ ≤ R / (2 * R) := by gcongr
    _ = 1 / 2 := by field_simp
 have hR1 : ‖z t - c‖ ≤ R := by simpa [mem_closedBall, Am] using l (j t).1
 have h4 : ‖z u - c‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using l (j u).1
 have O (G : ℝ) : r ≤ inner ℝ (z G - c) (unitNormal G) := by
  have A : c + r • unitNormal G ∈ K := B (by
   rw [mem_closedBall, Am, AO, norm_smul, Pz, AK, An F, Zr])
  have h6 := P5 U A G
  rw [← (j G).2, inner_add_left, inner_smul_left, Pq, conj_trivial, mul_one] at h6
  rw [inner_sub_left]; linarith
 set m := z u - z t; set a := inner ℝ m (unitNormal t); set b := inner ℝ m (uT t)
 have D : a ≤ 0 := by simp only [a, m, Zl, (j t).2]; linarith [P5 U (j u).1 t]
 have L : inner ℝ m (unitNormal u) = a * cos v + b * sin v := by
  have hu : unitNormal u = cos v • unitNormal t + sin v • uT t := by
   have C : u = t + v := (by simp [v]); rw [C]
   refine Pk ?_ ?_ <;> {
    simp only [unitNormal, unitTangent, P3, P2, PiLp.add_apply, PiLp.smul_apply, B1, cos_add,
     sin_add]
    ring
   }
  rw [hu, inner_add_right, Zk, Zk]; ring
 have hb : 0 ≤ a * cos v + b * sin v := by
  rw [← L]; simp only [m, Zl, (j u).2]; linarith [P5 U (j t).1 u]
 have n : 0 < cos v :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
 have e : 0 ≤ sin v := AG g (by linarith [pi_gt_three])
 have s : sin v ≤ v := by have := abs_sin_le_abs (x := v); rwa [AA e, AA g] at this
 have d : 0 ≤ b := by
  rcases Zd g with h0 | hpos
  · have : u = t := (by linarith); simp [b, m, this]
  · have ha : 0 < sin v := AV hpos (by linarith [pi_gt_three])
    have hac : a * cos v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg D n.le
    have : 0 ≤ b * sin v := (by linarith); exact nonneg_of_mul_nonneg_left this ha
 have p : 1 / 2 ≤ cos v := by
  have h7 : v ≤ pi / 3 := by linarith [pi_gt_three]
  calc (1 / 2 : ℝ) = cos (pi / 3) := cos_pi_div_three.symm
    _ ≤ cos v := cos_le_cos_of_nonneg_of_le_pi g (by linarith [A5]) h7
 have T : -a ≤ 2 * v * b := by
  have h1 : (-a) * (1 / 2) ≤ (-a) * cos v := Ae p (by linarith)
  have h2 : b * sin v ≤ b * v := Ae s d; linarith
 have o : ‖m‖ ≤ 2 * b := by
  have hsq : ‖m‖ ^ 2 ≤ (2 * b) ^ 2 := by
   rw [Qc m t]; have ha2 : a ^ 2 ≤ (2 * v * b) ^ 2 := by nlinarith
   have h3 : 2 * v ≤ 1 := (by linarith); have J : 2 * v * b ≤ 1 * b := AJ h3 d
   have : (2 * v * b) ^ 2 ≤ b ^ 2 := by simpa using pow_le_pow_left₀ (by positivity) J 2
   nlinarith
  nlinarith [AB m]
 have hd : inner ℝ (z u - c) (uT u) - inner ℝ (z t - c) (uT t) =
  b + inner ℝ (z u - c) (uT u - uT t) := by
  have N : z u - c = (z t - c) + m := by simp [m]
  calc inner ℝ (z u - c) (uT u) -
        inner ℝ (z t - c) (uT t)
   = inner ℝ (z u - c) (uT t) + inner ℝ (z u - c) (uT u - uT t) -
    inner ℝ (z t - c) (uT t) := by rw [← inner_add_right, add_sub_cancel]
    _ = b + inner ℝ (z u - c) (uT u - uT t) := by rw [N, Zh]; ring
 have H : uT u - uT t = -sin v • unitNormal t + (cos v - 1) • uT t := by
  have C : u = t + v := (by simp [v]); rw [C]
  refine Pk ?_ ?_ <;> {
   simp only [unitTangent, unitNormal, P3, P2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, B1,
    sin_add, cos_add]
   ring
  }
 have S : 0 ≤ 1 - cos v ∧ 1 - cos v ≤ v ^ 2 := by
  refine ⟨by linarith [cos_le_one v], ?_⟩
  have hsc := Zz (v / 2); have hc2 : cos v = 1 - 2 * sin (v / 2) ^ 2 := by
   have h := cos_two_mul (v / 2); have h5 : 2 * (v / 2) = v := (by ring); rw [h5] at h; linarith
  have h9 : |sin (v / 2)| ≤ |v / 2| := abs_sin_le_abs; have hc : sin (v / 2) ^ 2 ≤ (v / 2) ^ 2 := by
   rw [← sq_abs (sin _), ← sq_abs (v / 2)]; exact pow_le_pow_left₀ (Z1 _) h9 2
  nlinarith
 have k : |inner ℝ (z u - c) (uT u - uT t)| ≤ R * v := by
  calc |inner ℝ (z u - c) (uT u - uT t)|
      ≤ ‖z u - c‖ * ‖uT u - uT t‖ := abs_real_inner_le_norm _ _
   _ ≤ R * |u - t| := mul_le_mul h4 (Qq u t) (AB _) (le_of_lt hR)
   _ = R * v := by rw [AA g]
 have E : b ≤ (inner ℝ (z u - c) (uT u) - inner ℝ (z t - c) (uT t)) + R * v := by
  linarith [(abs_le.mp k).1]
 have M : (2 : ℝ) ≤ 2 * R / r := by
  have h8 : r ≤ R := by
   have A : c + r • unitNormal 0 ∈ closedBall c R := l (B (by
    rw [mem_closedBall, Am, AO, norm_smul, Pz, AK, An F, Zr]))
   rw [mem_closedBall, Am, AO, norm_smul, Pz, AK, An F, Zr] at A; exact A
  rw [le_div_iff₀ F]; linarith
 have q : 0 ≤ (inner ℝ (z u - c) (uT u) - inner ℝ (z t - c) (uT t)) + R * v := d.trans E
 calc ‖m‖ ≤ 2 * b := o
   _ ≤ 2 * ((inner ℝ (z u - c) (uT u) - inner ℝ (z t - c) (uT t)) + R * v) := by linarith
   _ ≤ (2 * R / r) * ((inner ℝ (z u - c) (uT u) - inner ℝ (z t - c) (uT t)) + R * v) := AJ M q
private lemma Pn {K : SP} (S : AW K) {d : ℝ → Plane} (h4 : AS K d) (a b : ℝ) :
 BoundedVariationOn d (Icc a b) := by
 rcases lt_or_ge b a with hba | hab
 · simp [BoundedVariationOn, Icc_eq_empty (not_le.mpr hba)]
 obtain ⟨c, hc⟩ := S.2.2.1; obtain ⟨r, hr, H⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
 have X : closedBall c (r / 2) ⊆ K := fun p hp =>
  AI (H (mem_ball.mpr ((mem_closedBall.mp hp).trans_lt (half_lt_self hr))))
 obtain ⟨j, o⟩ := S.1.isBounded.subset_closedBall c; let R : ℝ := max j 1 + r
 have hR : 0 < R := (by positivity); have G : K ⊆ closedBall c R := fun p hp =>
   closedBall_subset_closedBall (by dsimp [R]; linarith [le_max_left j 1]) (o hp)
 let t : ℝ := (r / 2) / (2 * R); have h : 0 < t := by positivity
 have z : ∀ u v : ℝ, u ≤ v → v - u ≤ t → BoundedVariationOn d (Icc u v) := fun u v e B => by
  let g : ℝ → ℝ := fun T => inner ℝ (d T - c) (uT T) + R * T
  have l : ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, x ≤ y →
   ‖d y - d x‖ ≤ (2 * R / (r / 2)) * (g y - g x) := fun x hx y hy hxy => by
   have J : g y - g x = (inner ℝ (d y - c) (uT y) - inner ℝ (d x - c) (uT x)) + R * (y - x) := by
    simp only [g]; ring
   rw [J]; exact Qn S.1 h4 (Zg hr) hR X G hxy (by linarith [hx.1, hy.2])
  have m : MonotoneOn g (Icc u v) := fun x hx y hy hxy => by
   have O : 0 ≤ (2 * R / (r / 2)) * (g y - g x) := le_trans (AB _) (l x hx y hy hxy)
   have q : 0 < 2 * R / (r / 2) := (by positivity); have := nonneg_of_mul_nonneg_right O q
   linarith
  let C : NNReal := ⟨2 * R / (r / 2), by positivity⟩
  let M : ENNReal := ofReal ((C : ℝ) * (g v - g u)); have h2 : eVariationOn d (Icc u v) ≤ M := by
   refine iSup_le fun ⟨n, ⟨f, hfm, hfs⟩⟩ => ?_
   calc ∑ i ∈ Al n, edist (d (f (i + 1))) (d (f i))
       ≤ ∑ i ∈ Al n, ofReal ((C : ℝ) * (g (f (i + 1)) - g (f i))) := sum_le_sum fun i _ => by
           rw [edist_dist, Am]
           exact ofReal_le_ofReal (l _ (hfs i) _ (hfs (i + 1)) (hfm (Nat.le_succ i)))
    _ = ofReal ((C : ℝ) * (g (f n) - g (f 0))) := by
     have h3 : ∀ i ∈ Al n, 0 ≤ (C : ℝ) * (g (f (i + 1)) - g (f i)) := fun i _ =>
      Zt C.2 (Aq.mpr (m (hfs i) (hfs (i + 1)) (hfm (Nat.le_succ i))))
     rw [← ofReal_sum_of_nonneg h3, ← mul_sum, sum_range_sub (fun k => g (f k))]
    _ ≤ M := ofReal_le_ofReal (Ae (sub_le_sub (m (hfs n) ⟨e, le_refl v⟩ (hfs n).2)
     (m ⟨le_refl u, e⟩ (hfs 0) (hfs 0).1)) C.2)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
 obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / t); have A : 0 < N := Nat.pos_of_ne_zero fun O => by
  simp [O] at hN
  linarith [Zb (Aq.mpr hab) (le_of_lt h)]
 have L : (b - a) / (N : ℝ) ≤ t := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr A)]; have := (div_lt_iff₀ h).mp hN
  linarith [mul_comm (N : ℝ) t]
 have F : ∀ k : ℕ, k ≤ N → BoundedVariationOn d (Icc a (a + (k : ℝ) * ((b - a) / (N : ℝ)))) := by
  intro k; induction k with
  | zero =>
   intro _; simp [BoundedVariationOn]
  | succ k ih =>
   intro hk; have h1 := ih (Nat.le_of_succ_le hk); set u := a + (k : ℝ) * ((b - a) / (N : ℝ))
   set v := a + ((k + 1 : ℕ) : ℝ) * ((b - a) / (N : ℝ)); have e : u ≤ v := by
    simp only [u, v, Nat.cast_succ]; nlinarith [div_nonneg (Aq.mpr hab) (Nat.cast_nonneg N)]
   have U : a ≤ u := by
    simp only [u]
    nlinarith [Zb (Aq.mpr hab) (Nat.cast_nonneg (α := ℝ) N), Nat.cast_nonneg (α := ℝ) k]
   have B : v - u ≤ t := by
    have : v - u = (b - a) / (N : ℝ) := by simp only [u, v, Nat.cast_succ]; ring
    linarith
   have w : eVariationOn d (Icc a v) = eVariationOn d (Icc a u) + eVariationOn d (Icc u v) := by
    simpa using (eVariationOn.Icc_add_Icc d (s := Set.univ) U e (Set.mem_univ u)).symm
   rw [BoundedVariationOn, w]; exact ENNReal.add_ne_top.mpr ⟨h1, z u v e B⟩
 have E := F N (le_refl N); have D : a + (N : ℝ) * ((b - a) / (N : ℝ)) = b := by
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt A))]; ring
 rwa [D] at E
private lemma V3 {t : ℝ → Plane} {a b c : ℝ} (u : a ≤ b) (v : b ≤ c) : eVariationOn t (Icc a c) =
 eVariationOn t (Icc a b) + eVariationOn t (Icc b c) :=
 by simpa using (eVariationOn.Icc_add_Icc t (s := Set.univ) u v (Set.mem_univ b)).symm
private lemma Pj {e : ℝ → Plane}
 (h : ∀ a b : ℝ, BoundedVariationOn e (Icc a b)) (t v u : ℝ) (g : v ≤ u) :
 signedArcLength e t u - signedArcLength e t v = (eVariationOn e (Icc v u)).toReal := by
 have z : ∀ a b c : ℝ, a ≤ b → b ≤ c → (eVariationOn e (Icc a c)).toReal =
  (eVariationOn e (Icc a b)).toReal + (eVariationOn e (Icc b c)).toReal :=
  fun a b c h1 d => by rw [V3 h1 d, ENNReal.toReal_add (h a b) (h b c)]
 unfold signedArcLength; by_cases h1 : t ≤ v
 · have d : t ≤ u := h1.trans g; rw [if_pos h1, if_pos d, z t v u h1 g]; ring
 · push Not at h1; by_cases d : t ≤ u
   · rw [if_neg (not_le.mpr h1), if_pos d, z v t u (le_of_lt h1) d]; ring
   · push Not at d; rw [if_neg (not_le.mpr h1), if_neg (not_le.mpr d), z v u t g (le_of_lt d)]; ring
private lemma Qz {u : ℝ → Plane} {T : ℝ} (z : Ab u T) (a b : ℝ) :
 eVariationOn u (Icc (a + T) (b + T)) = eVariationOn u (Icc a b) := by
 have c : eVariationOn (fun t => u (t + T)) (Icc a b) = eVariationOn u (Icc a b) := by
  have : (fun t => u (t + T)) = u := funext z; rw [this]
 rw [← c]; have v : (fun t => t + T) '' Icc a b = Icc (a + T) (b + T) := by
  ext x; refine ⟨?_, ?_⟩
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx1, hx2⟩; exact ⟨x - T, ⟨by linarith, by linarith⟩, by ring⟩
 rw [← v]
 exact (eVariationOn.comp_eq_of_monotoneOn u (fun t => t + T)
  (fun x _ y _ hxy => by linarith)).symm
private lemma Wm {z : ℝ → Plane} {T : ℝ} (h : 0 < T) (d : Ab z T) (c : ℝ) :
 eVariationOn z (Icc c (c + T)) = eVariationOn z (Icc 0 T) := by
 let k : ℤ := Int.floor (c / T); have j : (k : ℝ) * T ≤ c := by
  have := floor_le (c / T); rwa [le_div_iff₀ h] at this
 have l : c ≤ (k : ℝ) * T + T := by
  have := le_of_lt (Zp (c / T)); rw [div_le_iff₀ h] at this; linarith
 have v : ∀ m : ℤ, ∀ a b : ℝ, eVariationOn z (Icc (a + (m : ℝ) * T) (b + (m : ℝ) * T)) =
  eVariationOn z (Icc a b) := fun m a b =>
  Qz (d.int_mul m) a b
 set u := c - (k : ℝ) * T; have g : 0 ≤ u := by simp [u]; linarith
 have e : u ≤ T := by simp [u]; linarith
 calc eVariationOn z (Icc c (c + T))
     = eVariationOn z (Icc (u + (k : ℝ) * T) ((u + T) + (k : ℝ) * T)) := by
         congr 1; ext t; simp only [mem_Icc, u]
         exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
           fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
   _ = eVariationOn z (Icc u (u + T)) := v k u (u + T)
   _ = eVariationOn z (Icc u T) + eVariationOn z (Icc T (u + T)) := V3 e (by linarith)
   _ = eVariationOn z (Icc u T) + eVariationOn z (Icc 0 u) := by
         congr 1
         have := Qz d 0 u; simpa [zero_add] using this
   _ = eVariationOn z (Icc 0 u) + eVariationOn z (Icc u T) := add_comm _ _
   _ = eVariationOn z (Icc 0 T) := (V3 g e).symm
private lemma Vg {K : SP} (T : AW K) {d : ℝ → Plane} (N : AS K d) (w : ℝ) :
 A1 (signedArcLength d w) := by
 have L : A1 d := Ve T N; have M : ∀ a b : ℝ, BoundedVariationOn d (Icc a b) := Pn T N
 have O : ∀ a : ℝ, ∀ j : ℝ, 0 < j → ∃ z : ℝ, 0 < z ∧
  (eVariationOn d (Icc a (a + z))).toReal < j := fun a j A => by
  obtain ⟨c, hc⟩ := T.2.2.1; obtain ⟨r, hr, H⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  have h1 : closedBall c (r / 2) ⊆ K := fun p hp =>
   AI (H (mem_ball.mpr ((mem_closedBall.mp hp).trans_lt (half_lt_self hr))))
  obtain ⟨m, q⟩ := T.1.isBounded.subset_closedBall c; let R : ℝ := max m 1 + r
  have hR : 0 < R := (by positivity); have G : K ⊆ closedBall c R := fun p hp =>
    closedBall_subset_closedBall (by dsimp [R]; linarith [le_max_left m 1]) (q hp)
  let g : ℝ → ℝ := fun U => inner ℝ (d U - c) (uT U) + R * U; have h : A1 g := by
   refine Continuous.add (Continuous.inner (L.sub Z4) ?_) (continuous_const.mul continuous_id)
   refine Metric.continuous_iff.mpr fun t η h3 => ⟨η, h3, fun s hs => lt_of_le_of_lt
    (by rw [Am, Ar]; exact Qq s t) hs⟩
  let C : ℝ := 2 * R / (r / 2); have B : 0 < C := by positivity
  obtain ⟨u, v, F⟩ := Metric.continuousAt_iff.mp (Z3 h) (j / (2 * C)) (by positivity)
  let z : ℝ := min (u / 2) ((r / 2) / (2 * R)); have D : 0 < z := lt_min (Zg v) (by positivity)
  refine ⟨z, D, ?_⟩
  have o : ∀ x ∈ Icc a (a + z), ∀ y ∈ Icc a (a + z), x ≤ y →
   ‖d y - d x‖ ≤ C * (g y - g x) := fun x hx y hy hxy => by
   have h0 : g y - g x = (inner ℝ (d y - c) (uT y) -
    inner ℝ (d x - c) (uT x)) + R * (y - x) := by
    simp only [g]; ring
   rw [h0]; exact Qn T.1 N (Zg hr) hR h1 G hxy ((sub_le_sub hy.2 hx.1).trans ((add_sub_cancel_left a
    z).trans_le (At _ _)))
  have l : MonotoneOn g (Icc a (a + z)) := fun x hx y hy hxy => by
   have := le_trans (AB _) (o x hx y hy hxy); exact Aq.mp (nonneg_of_mul_nonneg_right this B)
  have J : eVariationOn d (Icc a (a + z)) ≤ ofReal (C * (g (a + z) - g a)) := by
   refine iSup_le fun ⟨n, ⟨f, hfm, hfs⟩⟩ => ?_
   calc ∑ i ∈ Al n, edist (d (f (i + 1))) (d (f i))
       ≤ ∑ i ∈ Al n, ofReal (C * (g (f (i + 1)) - g (f i))) := sum_le_sum fun i _ => by
           rw [edist_dist, Am]
           exact ofReal_le_ofReal (o _ (hfs i) _ (hfs (i + 1)) (hfm (Nat.le_succ i)))
    _ = ofReal (C * (g (f n) - g (f 0))) := by
     rw [← ofReal_sum_of_nonneg fun i _ => Zt (le_of_lt B)
      (Aq.mpr (l (hfs i) (hfs (i + 1)) (hfm (Nat.le_succ i)))),
      ← mul_sum, sum_range_sub (fun k => g (f k))]
    _ ≤ ofReal (C * (g (a + z) - g a)) := ofReal_le_ofReal (Ae
     (sub_le_sub (l (hfs n) ⟨le_add_of_nonneg_right D.le, le_rfl⟩ (hfs n).2)
       (l ⟨le_rfl, le_add_of_nonneg_right D.le⟩ (hfs 0) (hfs 0).1)) (le_of_lt B))
  have E : g (a + z) - g a < j / (2 * C) := by
   have hd : dist (a + z) a < u := by
    rw [Ar, AO, An D]; exact lt_of_le_of_lt (Ap _ _) (half_lt_self v)
   exact lt_of_le_of_lt (le_abs_self _) (by simpa [Ar] using F hd)
  have h2 : 0 ≤ C * (g (a + z) - g a) :=
   Zt B.le (Aq.mpr (l ⟨le_rfl, le_add_of_nonneg_right D.le⟩
     ⟨le_add_of_nonneg_right D.le, le_rfl⟩ (le_add_of_nonneg_right D.le)))
  calc (eVariationOn d (Icc a (a + z))).toReal
      ≤ (ofReal (C * (g (a + z) - g a))).toReal := toReal_mono ENNReal.ofReal_ne_top J
   _ = C * (g (a + z) - g a) := toReal_ofReal h2
   _ < C * (j / (2 * C)) := mul_lt_mul_of_pos_left E B
   _ = j / 2 := by field_simp
   _ < j := half_lt_self A
 have h4 : ∀ a : ℝ, ∀ j : ℝ, 0 < j → ∃ z : ℝ, 0 < z ∧
  (eVariationOn d (Icc (a - z) a)).toReal < j := fun a j A => by
  obtain ⟨c, hc⟩ := T.2.2.1; obtain ⟨r, hr, H⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  have h1 : closedBall c (r / 2) ⊆ K := fun p hp =>
   AI (H (mem_ball.mpr ((mem_closedBall.mp hp).trans_lt (half_lt_self hr))))
  obtain ⟨m, q⟩ := T.1.isBounded.subset_closedBall c; let R : ℝ := max m 1 + r
  have hR : 0 < R := (by positivity); have G : K ⊆ closedBall c R := fun p hp =>
    closedBall_subset_closedBall (by dsimp [R]; linarith [le_max_left m 1]) (q hp)
  let g : ℝ → ℝ := fun U => inner ℝ (d U - c) (uT U) + R * U; have h : A1 g := by
   refine Continuous.add (Continuous.inner (L.sub Z4) ?_) (continuous_const.mul continuous_id)
   refine Metric.continuous_iff.mpr fun t η h3 => ⟨η, h3, fun s hs => lt_of_le_of_lt
    (by rw [Am, Ar]; exact Qq s t) hs⟩
  let C : ℝ := 2 * R / (r / 2); have B : 0 < C := by positivity
  obtain ⟨u, v, F⟩ := Metric.continuousAt_iff.mp (Z3 h) (j / (2 * C)) (by positivity)
  let z : ℝ := min (u / 2) ((r / 2) / (2 * R)); have D : 0 < z := lt_min (Zg v) (by positivity)
  refine ⟨z, D, ?_⟩
  have o : ∀ x ∈ Icc (a - z) a, ∀ y ∈ Icc (a - z) a, x ≤ y →
   ‖d y - d x‖ ≤ C * (g y - g x) := fun x hx y hy hxy => by
   have h0 : g y - g x = (inner ℝ (d y - c) (uT y) -
    inner ℝ (d x - c) (uT x)) + R * (y - x) := by
    simp only [g]; ring
   rw [h0]; exact Qn T.1 N (Zg hr) hR h1 G hxy ((sub_le_sub hy.2 hx.1).trans ((sub_sub_cancel a
    z).trans_le (At _ _)))
  have l : MonotoneOn g (Icc (a - z) a) := fun x hx y hy hxy => by
   have := le_trans (AB _) (o x hx y hy hxy); exact Aq.mp (nonneg_of_mul_nonneg_right this B)
  have J : eVariationOn d (Icc (a - z) a) ≤ ofReal (C * (g a - g (a - z))) := by
   refine iSup_le fun ⟨n, ⟨f, hfm, hfs⟩⟩ => ?_
   calc ∑ i ∈ Al n, edist (d (f (i + 1))) (d (f i))
       ≤ ∑ i ∈ Al n, ofReal (C * (g (f (i + 1)) - g (f i))) := sum_le_sum fun i _ => by
           rw [edist_dist, Am]
           exact ofReal_le_ofReal (o _ (hfs i) _ (hfs (i + 1)) (hfm (Nat.le_succ i)))
    _ = ofReal (C * (g (f n) - g (f 0))) := by
     rw [← ofReal_sum_of_nonneg fun i _ => Zt (le_of_lt B)
      (Aq.mpr (l (hfs i) (hfs (i + 1)) (hfm (Nat.le_succ i)))),
      ← mul_sum, sum_range_sub (fun k => g (f k))]
    _ ≤ ofReal (C * (g a - g (a - z))) := ofReal_le_ofReal (Ae
     (sub_le_sub (l (hfs n) ⟨sub_le_self a D.le, le_rfl⟩ (hfs n).2)
       (l ⟨le_rfl, sub_le_self a D.le⟩ (hfs 0) (hfs 0).1)) (le_of_lt B))
  have E : g a - g (a - z) < j / (2 * C) := by
   have hd : dist (a - z) a < u := by
    rw [Ar, sub_sub_cancel_left, abs_neg, An D]; exact lt_of_le_of_lt (Ap _ _) (half_lt_self v)
   have := F hd; rw [Ar, abs_sub_comm] at this; exact lt_of_le_of_lt (le_abs_self _) this
  have h2 : 0 ≤ C * (g a - g (a - z)) :=
   Zt B.le (Aq.mpr (l ⟨le_rfl, sub_le_self a D.le⟩
     ⟨sub_le_self a D.le, le_rfl⟩ (sub_le_self a D.le)))
  calc (eVariationOn d (Icc (a - z) a)).toReal
      ≤ (ofReal (C * (g a - g (a - z)))).toReal := toReal_mono ENNReal.ofReal_ne_top J
   _ = C * (g a - g (a - z)) := toReal_ofReal h2
   _ < C * (j / (2 * C)) := mul_lt_mul_of_pos_left E B
   _ = j / 2 := by field_simp
   _ < j := half_lt_self A
 refine Metric.continuous_iff.mpr fun a j A => ?_
 obtain ⟨u, v, h6⟩ := O a j A; obtain ⟨e, S, h5⟩ := h4 a j A
 refine ⟨min u e, lt_min v S, fun b hb => ?_⟩
 rw [Ar] at hb ⊢; rcases le_total a b with hab | hba
 · rw [Pj M w a b hab, AA ENNReal.toReal_nonneg]
   have X : b ≤ a + u := by linarith [(abs_lt.mp hb).2, Ap u e]
   exact lt_of_le_of_lt (toReal_mono (M a (a + u))
    (eVariationOn.mono d (Icc_subset_Icc_right X))) h6
 · rw [abs_sub_comm, Pj M w b a hba, AA ENNReal.toReal_nonneg]
   have X : a - e ≤ b := by linarith [(abs_lt.mp hb).1, At u e]
   exact lt_of_le_of_lt (toReal_mono (M (a - e) a) (eVariationOn.mono d (Icc_subset_Icc_left X))) h5
/-- Every compact strictly convex planar body `K` admits a unique support curve
`gamma`; moreover `gamma` is continuous, `2 * pi`-periodic, parametrizes the
entire boundary `frontier K`, has finite strictly positive variation on
`[0, 2 * pi]`, and its signed cumulative arc length is continuous and monotone
(and shifts by `+1` per `2 * pi` period when `HasUnitPerimeter K`). -/
theorem strictlyConvexBody_supportCurve_unique {K : Set Plane} (hK : IsStrictlyConvexBody K) :
    (∃! γ : ℝ → Plane, IsSupportCurve K γ) ∧
      ∀ γ : ℝ → Plane, IsSupportCurve K γ →
        Continuous γ ∧ Function.Periodic γ (2 * Real.pi) ∧
          Set.range γ = frontier K ∧
          0 < (eVariationOn γ (Set.Icc 0 (2 * Real.pi))).toReal ∧
          BoundedVariationOn γ (Set.Icc 0 (2 * Real.pi)) ∧
          ∀ θ₀ : ℝ, Continuous (signedArcLength γ θ₀) ∧
            Monotone (signedArcLength γ θ₀) ∧
            signedArcLength γ θ₀ θ₀ = 0 ∧
            (HasUnitPerimeter K →
              ∀ θ : ℝ, signedArcLength γ θ₀ (θ + 2 * Real.pi) =
                signedArcLength γ θ₀ θ + 1) := by
 have r : K.Nonempty := hK.2.2.1.mono AI
 have q : ∀ θ : ℝ, ∃ p : Plane, p ∈ K ∧ inner ℝ p (unitNormal θ) = supportFun K θ :=
  fun θ => Pe hK.1 r θ
 choose d z using q
 have c : ∀ u v : ℝ → Plane, AS K u → AS K v → u = v := fun u v o l => funext fun θ =>
  Pp hK (o θ).1 (l θ).1 (o θ).2 (l θ).2
 refine ⟨⟨d, z, fun γ t => c γ d t z⟩, fun γ t => ?_⟩
 have e := Pn hK t; have j := Vq hK t; have m : 0 < (eVariationOn γ (Icc 0 (2 * pi))).toReal := by
  have A : 0 < widthFun K 0 := Pw hK.1 hK.2.2.1 0; have g : γ 0 ≠ γ pi := by
   intro k; have o := (t 0).2; have l := (t (0 + pi)).2; rw [Pa, Zj] at l
   rw [ZF, ← k, o] at l; unfold widthFun at A; rw [ZF] at A; linarith
  have x : edist (γ pi) (γ 0) ≤ eVariationOn γ (Icc 0 (2 * pi)) :=
   eVariationOn.edist_le γ ⟨le_of_lt A5, by linarith [A5]⟩
     ⟨le_refl 0, by linarith [A5]⟩
  rw [edist_dist] at x; exact lt_of_lt_of_le (dist_pos.mpr g.symm)
   (by simpa [toReal_ofReal dist_nonneg] using toReal_mono (e 0 (2 * pi)) x)
 refine ⟨Ve hK t, j, ?_, m, e 0 (2 * pi), fun θ₀ => ?_⟩
 · ext p; refine ⟨?_, fun y => ?_⟩
   · rintro ⟨θ, rfl⟩; exact V2 hK.1 (t θ).1 (t θ).2
   · obtain ⟨θ, w⟩ := Va hK y; exact ⟨θ, Pp hK (t θ).1 (hK.1.isClosed.closure_eq ▸ y.1) (t θ).2 w⟩
 · refine ⟨Vg hK t θ₀, fun a b hab => ?_, ?_, fun B θ => ?_⟩
   · have := Pj e θ₀ a b hab; linarith [ENNReal.toReal_nonneg (a := eVariationOn γ (Icc a b))]
   · simp [signedArcLength]
   · obtain ⟨u, h, s⟩ := B; have k := c γ u t h; subst k
     have n := Pj e θ₀ θ (θ + 2 * pi) (by linarith [A5])
     rw [Wm (by positivity) j θ, s, toReal_one] at n
     linarith
/-- A compact strictly convex planar body `K` has a smooth boundary (unique
supporting line at each boundary point) if and only if the cumulative arc length
along its support curve is strictly increasing. -/
theorem smoothBoundary_iff_strictMono_arcLength {K : Set Plane} (hK : IsStrictlyConvexBody K)
    {γ : ℝ → Plane} (hγ : IsSupportCurve K γ) (θ₀ : ℝ) :
    IsSmoothBoundary K ↔ StrictMono (signedArcLength γ θ₀) := by
 have r := Pn hK hγ; have h0 := Vq hK hγ; refine ⟨fun S a b hab => ?_, fun x p hp t u e y => ?_⟩
 · let c : ℝ := min b (a + pi); have M : a < c := lt_min hab (by linarith [A5])
   have N : c ≤ b := Ap _ _; have hca : c - a ≤ pi := by simp only [c]; linarith [At b (a + pi)]
   have R : γ c ≠ γ a := by
     intro s; obtain ⟨k, hk⟩ := S (γ a) (V2 hK.1 (hγ a).1 (hγ a).2) a c
       (hγ a).2 (by rw [← s]; exact (hγ c).2)
     have O : (0 : ℝ) < (k : ℝ) := by
       have : 0 < (k : ℝ) * (2 * pi) := by linarith
       exact pos_of_mul_pos_left this (by positivity)
     have X : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Int.lt_iff_add_one_le.mp
       (by exact_mod_cast O : (0 : ℤ) < k))
     nlinarith [A5]
   have o := Pj r θ₀ a b hab.le; have hd : edist (γ c) (γ a) ≤ eVariationOn γ (Icc a b) :=
     eVariationOn.edist_le γ ⟨M.le, N⟩ ⟨le_refl a, hab.le⟩
   rw [edist_dist] at hd
   have h4 : 0 < (eVariationOn γ (Icc a b)).toReal := lt_of_lt_of_le (dist_pos.mpr R)
       (by simpa [toReal_ofReal dist_nonneg] using toReal_mono (r a b) hd)
   linarith
 · let k : ℤ := Int.floor ((u - t) / (2 * pi)); let d : ℝ := u - (k : ℝ) * (2 * pi)
   have G : t ≤ d := by
    have := (le_div_iff₀ (show (0 : ℝ) < 2 * pi by positivity)).mp (floor_le ((u - t) / (2 * pi)))
    simp only [d]; linarith
   have H : d < t + 2 * pi := by
    have := (div_lt_iff₀ (show (0 : ℝ) < 2 * pi by positivity)).mp
      (Zp ((u - t) / (2 * pi)))
    simp only [d]; linarith
   rcases Zd G with s | hlt
   · exact ⟨k, by simp only [d] at s; linarith⟩
   · exfalso
     have w : p ∈ K := hK.1.isClosed.closure_eq ▸ hp.1
     have h : inner ℝ p (unitNormal d) = supportFun K d := by
      have J : unitNormal d = unitNormal u := by
       have L : u = d + (k : ℝ) * (2 * pi) := (by simp [d]); rw [L]; exact (W5.int_mul k d).symm
      rw [J, y]; simp [supportFun, J]
     have l : ∀ v z : ℝ, v < z → z - v < pi → inner ℝ p (unitNormal v) = supportFun K v →
      inner ℝ p (unitNormal z) = supportFun K z → False :=
      fun v z m hlen T U => by
       have F : 0 < sin (z - v) := AV (by linarith) hlen
       have j : ∀ g ∈ Icc v z, γ g = p := fun g ⟨h1, L⟩ => by
        have J : sin (z - v) • unitNormal g =
         sin (z - g) • unitNormal v + sin (g - v) • unitNormal z := by
         refine Pk ?_ ?_ <;> {
          simp only [unitNormal, P3, P2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sin_sub]
          ring
         }
        have hs1 : 0 ≤ sin (z - g) := AG (by linarith) (by linarith)
        have hs2 : 0 ≤ sin (g - v) := AG (by linarith) (by linarith)
        have D : inner ℝ p (unitNormal g) = supportFun K g := by
         refine Zo (P5 hK.1 w g) (csSup_le ⟨_, p, w, rfl⟩ ?_)
         rintro _ ⟨q, hq, rfl⟩; have C : sin (z - v) * inner ℝ q (unitNormal g) ≤
          sin (z - v) * inner ℝ p (unitNormal g) := by
          rw [← real_inner_smul_right, ← real_inner_smul_right, J, inner_add_right, inner_add_right,
           Zk, Zk,
           Zk, Zk, T, U]
          nlinarith [P5 hK.1 hq v, P5 hK.1 hq z]
         exact le_of_mul_le_mul_left C F
        exact Pp hK (hγ g).1 w (hγ g).2 D
       have A : eVariationOn γ (Icc v z) = 0 := by
        refine Zo (iSup_le fun ⟨n, ⟨f, _, hfs⟩⟩ => ?_) bot_le
        refine Finset.sum_nonpos fun i _ => ?_
        rw [j _ (hfs (i + 1)), j _ (hfs i), edist_self]
       have o := Pj r θ₀ v z m.le; rw [A, ENNReal.toReal_zero] at o; linarith [x m]
     rcases lt_trichotomy (d - t) pi with h1 | L | h3
     · exact l t d hlt h1 e h
     · have B : d = t + pi := (by linarith); rw [B] at h
       have hw : 0 < widthFun K t := Pw hK.1 hK.2.2.1 t; rw [Pa, Zj, e] at h
       unfold widthFun at hw; linarith
     · have E : inner ℝ p (unitNormal (t + 2 * pi)) = supportFun K (t + 2 * pi) := by
         rw [Qb, P9, e]
       exact l d (t + 2 * pi) H (by linarith) h E
private lemma Vu (c : Plane) {r : ℝ} (q : 0 < r) {a b : ℝ} (C : a ≤ b) :
    eVariationOn (fun H : ℝ => c + r • unitNormal H) (Icc a b) = ofReal (r * (b - a)) := by
  let t : ℝ → Plane := fun H => c + r • unitNormal H; refine Zo ?_ ?_
  · refine iSup_le fun ⟨n, ⟨f, m, o⟩⟩ => ?_
    calc ∑ i ∈ Al n, edist (t (f (i + 1))) (t (f i))
        ≤ ∑ i ∈ Al n, ofReal (r * (f (i + 1) - f i)) := sum_le_sum fun i _ => by
            rw [edist_dist, Am]; refine ofReal_le_ofReal ?_
            have d : t (f (i + 1)) - t (f i) = r • (unitNormal (f (i + 1)) - unitNormal (f i)) := by
              simp [t, smul_sub]
            rw [d, norm_smul, AK, An q]
            exact Ae (le_trans (Qd _ _) (le_of_eq (AA (Aq.mpr (m (Nat.le_succ i)))))) q.le
      _ = ofReal (r * (f n - f 0)) := by
          rw [← ofReal_sum_of_nonneg fun i _ => Zt q.le (Aq.mpr (m (Nat.le_succ i))), ← mul_sum,
            sum_range_sub f]
      _ ≤ ofReal (r * (b - a)) := ofReal_le_ofReal (Ae (sub_le_sub (o n).2 (o 0).1) q.le)
  · rcases Zd C with rfl | hlt
    · simp
    refine ENNReal.le_of_forall_pos_le_add fun u R _ => ?_
    have X : 0 < min (u : ℝ) 1 := lt_min (by exact_mod_cast R) Z0
    let v : ℝ := min 1 (sqrt (6 * min (u : ℝ) 1 / (r * (b - a))))
    have z : 0 < v := lt_min Z0 (sqrt_pos.mpr (by positivity))
    obtain ⟨N, S⟩ := exists_nat_gt ((b - a) / v); have w : 0 < N := Nat.pos_of_ne_zero fun h0 => by
      simp [h0] at S
      linarith [Zc (Ao.mpr hlt) z]
    let h : ℝ := (b - a) / (N : ℝ); have G : 0 < h := Zc (Ao.mpr hlt) (Nat.cast_pos.mpr w)
    have e : h < v := by
      simp only [h]; rw [div_lt_iff₀ (Nat.cast_pos.mpr w)]; have := (div_lt_iff₀ z).mp S
      linarith [mul_comm (N : ℝ) v]
    have B : h ≤ 1 := e.le.trans (Ap _ _); have y : h ^ 2 ≤ 6 * min (u : ℝ) 1 / (r * (b - a)) := by
      calc h ^ 2 ≤ (sqrt (6 * min (u : ℝ) 1 / (r * (b - a)))) ^ 2 :=
            pow_le_pow_left₀ G.le (e.le.trans (At _ _)) 2
        _ = 6 * min (u : ℝ) 1 / (r * (b - a)) := sq_sqrt (by positivity)
    let f : ℕ → ℝ := fun k => a + (min k N : ℕ) * h; have m : Monotone f := fun i j hij => by
      simp only [f]; exact add_le_add_right (AJ (Nat.cast_le.mpr (min_le_min_right N hij)) G.le) a
    have o : ∀ i : ℕ, f i ∈ Icc a b := fun i => by
      simp only [f, mem_Icc]; have T : ((min i N : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (At _ _)
      refine ⟨le_add_of_nonneg_right (Zt (Nat.cast_nonneg _) G.le), ?_⟩
      calc a + ((min i N : ℕ) : ℝ) * h ≤ a + (N : ℝ) * h := by nlinarith
        _ = b := by simp only [h]; rw [mul_div_cancel₀ _ (by positivity)]; ring
    have l : ∑ i ∈ Al N, edist (t (f (i + 1))) (t (f i)) ≤
        eVariationOn t (Icc a b) := le_iSup_of_le ⟨N, ⟨f, m, o⟩⟩ le_rfl
    have p : ‖unitNormal h - unitNormal 0‖ = 2 * sin (h / 2) := by
      have O : ‖unitNormal h - unitNormal 0‖ ^ 2 = (2 * sin (h / 2)) ^ 2 := by
        rw [Pm]; simp only [PiLp.sub_apply, unitNormal, P3, P2, cos_zero, sin_zero, sub_zero]
        have L := cos_two_mul (h / 2); have M : 2 * (h / 2) = h := (by ring); rw [M] at L
        linarith [Zz h, Zz (h / 2)]
      have hs0 : 0 ≤ sin (h / 2) := AG (by linarith) (by linarith [pi_gt_three])
      nlinarith [AB (unitNormal h - unitNormal 0)]
    have g : ∀ i ∈ Al N, ofReal (r * (2 * (h / 2 - (h / 2) ^ 3 / 6))) ≤
          edist (t (f (i + 1))) (t (f i)) := fun i T => by
      have s : i < N := mem_range.mp T; rw [edist_dist, Am]; refine ofReal_le_ofReal ?_
      have x : f (i + 1) - f i = h := by
        have h1 : min (i + 1) N = i + 1 := min_eq_left (Nat.succ_le_of_lt s)
        have h2 : min i N = i := min_eq_left (le_of_lt s)
        simp only [f, h1, h2, Nat.cast_add, Nat.cast_one]; ring
      have A : ‖t (f (i + 1)) - t (f i)‖ = r * ‖unitNormal h - unitNormal 0‖ := by
        have d : t (f (i + 1)) - t (f i) =
            r • (unitNormal (f (i + 1)) - unitNormal (f i)) := by simp [t, smul_sub]
        rw [d, norm_smul, AK, An q]; congr 1
        have O : ‖unitNormal (f (i + 1)) - unitNormal (f i)‖ ^ 2 =
            ‖unitNormal h - unitNormal 0‖ ^ 2 := by
          rw [Pm, Pm]; have K := cos_sub (f (i + 1)) (f i); rw [x] at K
          simp only [PiLp.sub_apply, unitNormal, P3, P2, cos_zero, sin_zero, sub_zero]
          linarith [cos_sq_add_sin_sq (f (i + 1)), cos_sq_add_sin_sq (f i), cos_sq_add_sin_sq h]
        nlinarith [norm_nonneg (unitNormal (f (i + 1)) - unitNormal (f i)),
          norm_nonneg (unitNormal h - unitNormal 0)]
      rw [A, p]; exact Ae (by linarith [sin_gt_sub_cube (Zg G)]) q.le
    have F : ofReal (r * (b - a) - min (u : ℝ) 1) ≤
        ∑ i ∈ Al N, edist (t (f (i + 1))) (t (f i)) := by
      calc ofReal (r * (b - a) - min (u : ℝ) 1)
          ≤ ofReal ((N : ℝ) * (r * (2 * (h / 2 - (h / 2) ^ 3 / 6)))) := by
            refine ofReal_le_ofReal ?_
            have J : (N : ℝ) * h = b - a :=
              mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt w))
            have U : r * (b - a) * h ^ 2 / 24 ≤ min (u : ℝ) 1 := by
              have := Ae y (Zt q.le (Aq.mpr C))
              rw [mul_div_cancel₀ _ (ne_of_gt (Zu q (Ao.mpr hlt)))] at this; linarith
            have E : (N : ℝ) * (r * (2 * (h / 2 - (h / 2) ^ 3 / 6))) =
                r * ((N : ℝ) * h) - r * ((N : ℝ) * h) * h ^ 2 / 24 := by ring
            rw [E, J]; linarith
        _ ≤ ∑ _i ∈ Al N, ofReal (r * (2 * (h / 2 - (h / 2) ^ 3 / 6))) := by
            by_cases hnn : 0 ≤ r * (2 * (h / 2 - (h / 2) ^ 3 / 6))
            · rw [← ofReal_sum_of_nonneg fun _ _ => hnn, sum_const, card_range, nsmul_eq_mul]
            · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
                (Nat.cast_nonneg N) (le_of_not_ge hnn))]
              exact bot_le
        _ ≤ ∑ i ∈ Al N, edist (t (f (i + 1))) (t (f i)) := sum_le_sum g
    have D : ofReal (r * (b - a)) ≤ ofReal (r * (b - a) - min (u : ℝ) 1) + (u : ENNReal) := by
      calc ofReal (r * (b - a))
          ≤ ofReal ((r * (b - a) - min (u : ℝ) 1) + min (u : ℝ) 1) := by rw [AE]
        _ ≤ ofReal (r * (b - a) - min (u : ℝ) 1) + ofReal (min (u : ℝ) 1) := ofReal_add_le
        _ ≤ ofReal (r * (b - a) - min (u : ℝ) 1) + (u : ENNReal) := by
            gcongr
            calc ofReal (min (u : ℝ) 1) ≤ ofReal (u : ℝ) :=
                  ofReal_le_ofReal (Ap _ _)
              _ = (u : ENNReal) := ofReal_coe_nnreal
    exact D.trans (add_le_add_left (F.trans l) _)
/-- The unit-perimeter Euclidean disk `Metric.closedBall c (1 / (2 * pi))` is a
centrally symmetric `C^2_+` unit-perimeter planar body whose rolling width
function is identically `1 / pi`. -/
theorem rollingWidth_euclideanCircle (c : Plane) :
    let K : Set Plane := Metric.closedBall c (1 / (2 * Real.pi))
    IsC2PlusBody K ∧ IsCentrallySymmetric K ∧
      IsRollingWidthOf K (fun _ : ℝ => 1 / Real.pi) := by
 intro K; set r : ℝ := 1 / (2 * pi); have m : 0 < r := by positivity
 have j : StrictConvex ℝ K := by
  intro p x q B L a b R S e; rw [interior_closedBall c (ne_of_gt m), mem_ball, Am]
  have hp' : ‖p - c‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (AB _) (by rwa [mem_closedBall, Am] at x) 2
  have hq' : ‖q - c‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (AB _) (by rwa [mem_closedBall, Am] at B) 2
  have g : a • p + b • q - c = a • (p - c) + b • (q - c) := by
   calc a • p + b • q - c = a • p + b • q - (a + b) • c := by rw [e, one_smul]
     _ = a • (p - c) + b • (q - c) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hne : 0 < ‖p - q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr L))
  have O : ‖a • (p - c) + b • (q - c)‖ ^ 2 =
   a * ‖p - c‖ ^ 2 + b * ‖q - c‖ ^ 2 - a * b * ‖p - q‖ ^ 2 := by
   have l : p - q = (p - c) - (q - c) := (by abel); rw [l, Pm, Pm, Pm, Pm]
   simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
   have n : b = 1 - a := (by linarith); rw [n]; ring
  rw [g]; have X : ‖a • (p - c) + b • (q - c)‖ ^ 2 < r ^ 2 := by
   have w : 0 < a * b := Zu R S
   calc ‖a • (p - c) + b • (q - c)‖ ^ 2
       < a * r ^ 2 + b * r ^ 2 := by nlinarith
     _ = r ^ 2 := by linear_combination r ^ 2 * e
  nlinarith [AB (a • (p - c) + b • (q - c))]
 have z : AW K := ⟨isCompact_closedBall c r, convex_closedBall c r,
  ⟨c, by rw [interior_closedBall c (ne_of_gt m)]; exact mem_ball_self m⟩, j⟩
 have d (u : ℝ) : supportFun K u = inner ℝ c (unitNormal u) + r := by
  let p : Plane := c + r • unitNormal u
  have x : p ∈ K := by rw [mem_closedBall, Am, AO, norm_smul, Pz, AK, An m, Zr]
  have o : inner ℝ p (unitNormal u) = inner ℝ c (unitNormal u) + r := by
   rw [inner_add_left, inner_smul_left, Pq, conj_trivial, mul_one]
  refine Zo (csSup_le ⟨_, p, x, rfl⟩ ?_) (o ▸ P5 z.1 x u)
  rintro _ ⟨q, B, rfl⟩; have M : ‖q - c‖ ≤ r := by rwa [mem_closedBall, Am] at B
  have : inner ℝ (q - c) (unitNormal u) ≤ r := by
   calc inner ℝ (q - c) (unitNormal u)
       ≤ ‖q - c‖ * ‖unitNormal u‖ := real_inner_le_norm _ _
    _ = ‖q - c‖ := by rw [Pz, Zr]
    _ ≤ r := M
  rw [Zl] at this; linarith
 let C : ℝ → Plane := fun u => c + r • unitNormal u
 have k : AS K C := fun u => ⟨by rw [mem_closedBall, Am, AO, norm_smul, Pz, AK, An m,
         Zr],
  by rw [d u, inner_add_left, inner_smul_left, Pq, conj_trivial, mul_one]⟩
 have h : Ba K := ⟨C, k, by
  rw [Vu c m (by positivity)]
  have : r * (2 * pi - 0) = 1 := by
   simp only [r, sub_zero]; exact one_div_mul_cancel (by positivity)
  rw [this, ofReal_one]⟩
 have N : IsSmoothBoundary K := by
  rw [smoothBoundary_iff_strictMono_arcLength z k 0]; intro a b e; have D := Pn z k
  have g := Pj D 0 a b e.le; rw [Vu c m e.le, toReal_ofReal (Zt m.le (Aq.mpr e.le))] at g
  nlinarith
 have v : supportFun K = fun u => c 0 * cos u + c 1 * sin u + r := by
  ext u; rw [d u, Pd]; simp [unitNormal, planePoint]
 have E : ContDiff ℝ 2 (supportFun K) := by
  rw [v]; exact (((contDiff_const.mul contDiff_cos).add (contDiff_const.mul contDiff_sin)).add Z9)
 have F : deriv (supportFun K) = fun u => -(c 0 * sin u) + c 1 * cos u := by
  ext u; rw [v]
  have T : Aa (fun t => c 0 * cos t + c 1 * sin t + r) (-(c 0 * sin u) + c 1 * cos u) u := by
   have y := (Ay u).const_mul (c 0); have A := (Az u).const_mul (c 1)
   simpa [mul_neg] using (y.add A).add_const r
  exact T.deriv
 have G (u : ℝ) : 0 < supportFun K u + deriv (deriv (supportFun K)) u := by
  have H : Aa (deriv (supportFun K)) (-(c 0 * cos u) - c 1 * sin u) u := by
   rw [F]; have y := ((Az u).const_mul (c 0)).neg; have A := (Ay u).const_mul (c 1)
   have J : -(c 0 * cos u) + c 1 * -sin u = -(c 0 * cos u) - c 1 * sin u := (by ring); rw [← J]
   exact y.add A
  rw [H.deriv, v]; linarith
 have s : AQ K := ⟨c, fun p => by
  simp only [K, mem_closedBall, Am]; have : (2 : ℝ) • c - p - c = -(p - c) := by ext i; simp; ring
  rw [this, norm_neg]⟩
 have U (u : ℝ) : widthFun K u = 1 / pi := by
  unfold widthFun; rw [d u, d (u + pi), Pa, Zj]; simp only [r]; ring
 exact ⟨⟨z, h, E, G⟩, s, ⟨z, N, h, C, 0, k, fun u => (U u).symm⟩⟩
private abbrev AX := IsAdmissibleAngleProfile
private abbrev AL := IsCornerAngleProfile
private noncomputable abbrev AT := leftAngle
private noncomputable abbrev AU := rightAngle
private lemma Vl {K : SP} (o : IsCompact K)
 (hconv : Convex ℝ K) (j : (interior K).Nonempty) {p : Plane} (s : p ∈ frontier K) :
 ∃ b : ℝ, inner ℝ p (unitNormal b) = supportFun K b := by
 obtain ⟨c, r⟩ := j
 obtain ⟨f, a⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior s.2
 let v : Plane := Ax (f (Ax 1 0)) (f (Ax 0 1)); have d : ∀ q, f q = inner ℝ v q := fun q => by
  conv_lhs => rw [show q = q 0 • Ax 1 0 + q 1 • Ax 0 1 from
   Pk (by simp [planePoint]) (by simp [planePoint])]
  simp only [map_add, map_smul, Pd, v, P3, P2, smul_eq_mul]; ring
 have m : 0 < ‖v‖ := norm_pos_iff.mpr fun w => by have := a c r; simp [d, w] at this
 let u := ‖v‖⁻¹ • v; have A : u 0 ^ 2 + u 1 ^ 2 = 1 := by
  rw [← Pm, norm_smul, AK, abs_inv, abs_norm, inv_mul_cancel₀ m.ne', one_pow]
 have z : -1 ≤ u 0 ∧ u 0 ≤ 1 := abs_le.mp (by nlinarith [Ag (u 1), sq_abs (u 0)])
 obtain ⟨b, n⟩ : ∃ b, unitNormal b = u := (le_total 0 (u 1)).elim (fun h => ⟨arccos (u 0),
  Pk (by simp [unitNormal, planePoint, cos_arccos z.1 z.2])
    (by simp [unitNormal, planePoint, sin_arccos, show 1 - u 0 ^ 2 = u 1 ^ 2 by
          linarith, sqrt_sq h])⟩)
  (fun h => ⟨-arccos (u 0), Pk (by simp [unitNormal, planePoint, cos_arccos z.1 z.2])
      (by simp only [unitNormal, P2, sin_neg, sin_arccos, show 1 - u 0 ^ 2 = (-u 1) ^ 2 by
          linarith]; rw [sqrt_sq (by linarith), neg_neg])⟩)
 have g : p ∈ K := o.isClosed.closure_eq ▸ s.1
 refine ⟨b, Zo (P5 o g b) (csSup_le ⟨_, p, g, rfl⟩ ?_)⟩
 rintro _ ⟨q, hq, rfl⟩; have y : (nhdsWithin (1 : ℝ) (Ioo 0 1)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; norm_num)
 have k : Tendsto (fun t : ℝ => f ((1 - t) • c + t • q))
  (nhdsWithin 1 (Ioo 0 1)) (nhds (f q)) := by
  have l : A1 fun t : ℝ => f ((1 - t) • c + t • q) := by fun_prop
  simpa using (Z3 l (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
 have e : f q ≤ f p := le_of_tendsto k
  (eventually_of_mem self_mem_nhdsWithin fun t ht => le_of_lt (by
   simpa only [show q + (1 - t) • (c - q) = (1 - t) • c + t • q by ext; simp; ring] using
     a _ (hconv.add_smul_sub_mem_interior hq r ⟨Ao.mpr ht.2, by linarith [ht.1]⟩)))
 rw [d, d] at e; simp only [n, u, Zk, real_inner_comm v]
 exact mul_le_mul_of_nonneg_left e (by positivity)
private lemma Vd {K : SP} (c : IsCompact K)
 (u : Convex ℝ K) (v : (interior K).Nonempty) {e : ℝ → Plane}
 (z : ∀ t : ℝ, e t ∈ K ∧ ∀ p ∈ K, inner ℝ p (unitNormal t) = supportFun K t →
  p = e t) : AW K ∧ AS K e := by
 refine ⟨⟨c, u, v, fun p d q hq hpq a b ha hb hab => ?_⟩, fun t => by
  obtain ⟨p, d, h⟩ := Pe c (v.mono AI) t
  exact ⟨(z t).1, (z t).2 p d h ▸ h⟩⟩
 by_contra hn
 obtain ⟨t, g⟩ := Vl c u v ⟨subset_closure (u d hq ha.le hb.le hab), hn⟩
 simp only [inner_add_left, inner_smul_left, conj_trivial] at g
 have h1 := P5 c d t; have h2 := P5 c hq t
 have h3 : (a + b) * supportFun K t = supportFun K t := by rw [hab, one_mul]
 exact hpq (((z t).2 p d (by nlinarith)).trans ((z t).2 q hq (by nlinarith)).symm)
private lemma Pc {Θ g : ℝ → ℝ} (e : Monotone Θ) (hg : A1 g)
 {M : ℝ} (u : ∀ t : ℝ, |g t| ≤ M) (a b : ℝ) :
 Av (fun y => g (Θ y)) volume a b :=
 IntegrableOn.intervalIntegrable ((integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)).mono'
  (hg.measurable.comp e.measurable).aestronglyMeasurable
  (Eventually.of_forall fun y => by rw [AK]; exact u _))
private lemma P4 {f : ℝ → ℝ} {T : ℝ} (v : Ab f T) (t : ∀ a b : ℝ, Av f volume a b) (a : ℝ) :
 (∫ x in a..a + T, f x) = ∫ x in 0..T, f x := by
 have u := Af f T (a := 0) (b := a); rw [ZF, A2 fun x _ => v x] at u
 linarith [A4 (t a T) (t T (a + T)), A4 (t 0 a) (t a T)]
private lemma Vj {f : ℝ → ℝ} {a b : ℝ} (t : a ≤ b)
 (h : ∀ y ∈ Ioo a b, 0 ≤ f y) : 0 ≤ ∫ y in a..b, f y := by
 rw [integral_of_le t]; refine MeasureTheory.integral_nonneg_of_ae ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioc,
  ae_restrict_of_ae (ae_iff.mpr (by simp) : ∀ᵐ y, y ≠ b)]
  with y hy hne using h y ⟨hy.1, Zq hy.2 hne⟩
private lemma Vs {Θ : ℝ → ℝ} (d : Monotone Θ) {a b α : ℝ} (n : a < b)
 (h : ∀ y ∈ Ioo a b, 0 < Θ y - α ∧ Θ y - α < pi) :
 0 < ∫ y in a..b, sin (Θ y - α) := by
 let u := a + (b - a) / 4; let v := a + 3 * (b - a) / 4
 have e := (h u ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩).1
 have j := (h v ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩).2
 have c : Θ u - α ≤ Θ v - α := sub_le_sub_right (d (by dsimp [u, v]; linarith)) α
 let m := min (sin (Θ u - α)) (sin (Θ v - α))
 have o : 0 < m := lt_min (AV e (c.trans_lt j)) (AV (e.trans_le c) j)
 have z : ∀ p q, Av (fun y => sin (Θ y - α)) volume p q :=
  Pc (g := fun t => sin (t - α)) d (by fun_prop) fun _ => Zy _
 have h1 : 0 ≤ ∫ y in a..u, sin (Θ y - α) := Vj (by dsimp [u]; linarith)
   fun y hy => (AV (h y ⟨hy.1, by dsimp [u] at hy; linarith [hy.2]⟩).1
     (h y ⟨hy.1, by dsimp [u] at hy; linarith [hy.2]⟩).2).le
 have h3 : 0 ≤ ∫ y in v..b, sin (Θ y - α) := Vj (by dsimp [v]; linarith)
   fun y hy => (AV (h y ⟨by dsimp [v] at hy; linarith [hy.1], hy.2⟩).1
     (h y ⟨by dsimp [v] at hy; linarith [hy.1], hy.2⟩).2).le
 have k := A6 (by dsimp [u, v]; linarith) Ai (z u v) (f := fun _ => m) fun y hy => by
  have l : Θ u - α ≤ Θ y - α := sub_le_sub_right (d hy.1) α
  have hr : Θ y - α ≤ Θ v - α := sub_le_sub_right (d hy.2) α
  rcases le_or_gt (Θ y - α) (pi / 2) with hh | hh
  · exact (Ap _ _).trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith) hh l)
  · rw [← sin_pi_sub (Θ y - α)]
    exact (At _ _).trans (sin_pi_sub (Θ v - α) ▸
     sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith))
 rw [Ad] at k; rw [← A4 (z a u) (z u b), ← A4 (z u v) (z v b)]
 nlinarith [show 0 < v - u by dsimp [u, v]; linarith]
private lemma V7 {Θ : ℝ → ℝ} (u : AL Θ) {g : ℝ → ℝ} (b : A1 g) (v : Ab g (2 * pi)) {M : ℝ}
 (z : ∀ t : ℝ, |g t| ≤ M) (a : ℝ) :
 (∫ y in a..a + 1, g (Θ y)) = ∫ y in 0..1, g (Θ y) :=
 P4 (fun y => by simp [u.2.1 y, v (Θ y)]) (Pc u.1.monotone b z) a
private lemma Vc {Θ : ℝ → ℝ} (u : AL Θ) (α a : ℝ) : (∫ y in a..a + 1, sin (Θ y - α)) = 0 := by
 rw [V7 u (g := fun t => sin (t - α)) (by fun_prop)
     (fun t => by simp [sub_eq_add_neg, add_right_comm t, sin_add_two_pi])
     (fun _ => Zy _) a,
  show (fun y => sin (Θ y - α)) = fun y => cos α * sin (Θ y) - sin α * cos (Θ y) from
   funext fun y => by rw [sin_sub]; ring,
  A9 ((Pc u.1.monotone As Zy 0 1).const_mul _) ((Pc u.1.monotone AF Z2 0 1).const_mul _),
  A0, A0, u.2.2.1, u.2.2.2]
 ring
private lemma Wz {Θ : ℝ → ℝ} (t : AL Θ) (α a : ℝ) : (∫ y in a..a + 1, cos (Θ y - α)) = 0 := by
 simpa [show ∀ y, Θ y - (α - pi / 2) = (Θ y - α) + pi / 2 from fun _ => by ring,
   sin_add_pi_div_two] using Vc t (α - pi / 2) a
private lemma Wg {Θ : ℝ → ℝ} (t : AL Θ) (k : ℤ) (x : ℝ) :
 Θ (x + (k : ℝ)) = Θ x + (k : ℝ) * (2 * pi) := by
 induction k using Int.induction_on with
 | zero => simp
 | succ n ih =>
  push_cast; rw [← add_assoc, t.2.1, show Θ (x + (n : ℝ)) = _ by exact_mod_cast ih]; ring
 | pred n ih =>
  have v := t.2.1 (x + (-(n : ℝ) - 1))
  have u : Θ (x - n) = Θ x - n * (2 * pi) := by simpa [sub_eq_add_neg] using ih
  rw [show x + (-(n : ℝ) - 1) + 1 = x - n by ring, u] at v
  push_cast at v ⊢; linarith
private lemma Q6 {Θ : ℝ → ℝ} (t : AL Θ) (x : ℝ) : AT Θ x ≤ Θ x ∧ Θ x ≤ AU Θ x ∧
 (∀ y < x, Θ y < AT Θ x) ∧ (∀ y > x, AU Θ x < Θ y) ∧
 AT Θ (x + 1) = AT Θ x + 2 * pi ∧
 AU Θ (x + 1) = AU Θ x + 2 * pi ∧
 AU Θ x - AT Θ x < pi := by
 have c : ∀ z, BddAbove (Θ '' Iio z) := fun z =>
  ⟨Θ z, by rintro _ ⟨y, hy, rfl⟩; exact (t.1 hy).le⟩
 have d : ∀ z, BddBelow (Θ '' Ioi z) := fun z =>
  ⟨Θ z, by rintro _ ⟨y, hy, rfl⟩; exact (t.1 hy).le⟩
 have u (z) : (Θ '' Iio z).Nonempty := ⟨_, z - 1, mem_Iio.mpr (by linarith), rfl⟩
 have v (z) : (Θ '' Ioi z).Nonempty := ⟨_, z + 1, mem_Ioi.mpr (by linarith), rfl⟩
 have a : ∀ y < x, Θ y < AT Θ x := fun y hy => (t.1 (show y < (y + x) / 2 by linarith)).trans_le
     (le_csSup (c x) ⟨(y + x) / 2, mem_Iio.mpr (by linarith), rfl⟩)
 have b : ∀ y > x, AU Θ x < Θ y := fun y hy =>
  (csInf_le (d x) ⟨(x + y) / 2, mem_Ioi.mpr (by linarith), rfl⟩).trans_lt (t.1 (by linarith))
 refine ⟨csSup_le (u x) (by rintro _ ⟨y, hy, rfl⟩; exact (t.1 hy).le),
   le_csInf (v x) (by rintro _ ⟨y, hy, rfl⟩; exact (t.1 hy).le), a, b,
   Zo (csSup_le (u _) (by
       rintro _ ⟨y, hy : y < x + 1, rfl⟩; have := t.2.1 (y - 1); rw [AE] at this
       linarith [a (y - 1) (by linarith)]))
     (by have : AT Θ x ≤ AT Θ (x + 1) - 2 * pi := csSup_le (u x) (by
           rintro _ ⟨y, hy : y < x, rfl⟩; have : Θ (y + 1) ≤ AT Θ (x + 1) :=
             le_csSup (c (x + 1)) ⟨y + 1, mem_Iio.mpr (by linarith), rfl⟩
           linarith [t.2.1 y])
         linarith),
   Zo (by
       have : AU Θ (x + 1) - 2 * pi ≤ AU Θ x := le_csInf (v x) (by
         rintro _ ⟨y, hy : x < y, rfl⟩; have : AU Θ (x + 1) ≤ Θ (y + 1) :=
           csInf_le (d (x + 1)) ⟨y + 1, mem_Ioi.mpr (by linarith), rfl⟩
         linarith [t.2.1 y])
       linarith)
     (le_csInf (v _) (by
       rintro _ ⟨y, hy : x + 1 < y, rfl⟩; have := t.2.1 (y - 1); rw [AE] at this
       linarith [b (y - 1) (by linarith)])),
   not_le.mp fun e => (Vc t (AU Θ x) x).not_gt (Vs t.1.monotone (by linarith) fun y hy =>
       ⟨Ao.mpr (b y hy.1), by
         have := t.2.1 (y - 1); rw [AE] at this
         linarith [a (y - 1) (by linarith [hy.2])]⟩)⟩
private noncomputable def P6 (Θ : ℝ → ℝ) (x : ℝ) : Plane :=
 Ax (∫ y in 0..x, -sin (Θ y)) (∫ y in 0..x, cos (Θ y))
private lemma Pu {Θ : ℝ → ℝ} (t : AL Θ) (a b : ℝ) (v : Plane) : inner ℝ (P6 Θ b - P6 Θ a) v =
 ∫ y in a..b, inner ℝ (uT (Θ y)) v := by
 have c : ∀ u w, Av (fun y => -sin (Θ y)) volume u w :=
  fun u w => (Pc t.1.monotone As Zy u w).neg
 have z := fun u w => Pc t.1.monotone AF Z2 u w
 rw [Pd, show (fun y => inner ℝ (uT (Θ y)) v) = fun y => (-sin (Θ y)) * v 0 + cos (Θ y) * v 1 from
  funext fun _ => by simp [Pd, unitTangent, planePoint],
   intervalIntegral.integral_add ((c a b).mul_const (v 0)) ((z a b).mul_const (v 1)),
   Ac, Ac]
 have d := A4 (c 0 a) (c a b); have e := A4 (z 0 a) (z a b)
 simp only [P6, PiLp.sub_apply, P3, P2] at *; rw [← d, ← e]; ring
private lemma Qw {Θ : ℝ → ℝ} (t : AL Θ) : Ab (P6 Θ) 1 := fun x => sub_eq_zero.mp (Pk
 (by have h := Pu t x (x + 1) (Ax 1 0)
     have u := Vc t 0 x; simp only [sub_zero] at u
     simpa [Pd, unitTangent, planePoint, u] using h)
 (by have h := Pu t x (x + 1) (Ax 0 1)
     have u := Wz t 0 x; simp only [sub_zero] at u
     simpa [Pd, unitTangent, planePoint, u] using h))
private lemma Vi {Θ : ℝ → ℝ} (u : AL Θ) (a b : ℝ) : ‖P6 Θ b - P6 Θ a‖ ≤ |b - a| := by
 set w := P6 Θ b - P6 Θ a; by_cases hw : w = 0; · simp [hw]
 have t : 0 < ‖w‖ := norm_pos_iff.mpr hw
 have v := norm_integral_le_of_norm_le_const (C := ‖w‖) (a := a) (b := b)
  (f := fun y => inner ℝ (uT (Θ y)) w) fun y _ => by
   simpa [AK, Qs] using abs_real_inner_le_norm (uT (Θ y)) w
 rw [← Pu u a b w, real_inner_self_eq_norm_sq, AK, AA (Ag _), sq] at v
 exact le_of_mul_le_mul_left v t
private lemma Wl {Θ : ℝ → ℝ} (v : AL Θ) {a b : ℝ} (B : a ≤ b) :
 eVariationOn (P6 Θ) (Icc a b) = ofReal (b - a) := by
 let e := P6 Θ
 refine Zo (iSup_le fun ⟨n, ⟨f, c, d⟩⟩ =>
  ((sum_le_sum (g := fun i => ofReal (f (i + 1) - f i)) fun i _ => by
   rw [edist_dist, Am]
   exact ofReal_le_ofReal ((Vi v _ _).trans_eq (AA (Aq.mpr (c (Nat.le_succ i)))))).trans_eq
   (by rw [← ofReal_sum_of_nonneg fun i _ => Aq.mpr (c (Nat.le_succ i)),
         sum_range_sub f])).trans
   (ofReal_le_ofReal (sub_le_sub (d n).2 (d 0).1))) ?_
 rcases eq_or_lt_of_le B with rfl | hlt; · simp
 refine ENNReal.le_of_forall_pos_le_add fun z G _ => ?_
 have w : (0 : ℝ) < z := (by exact_mod_cast G); have o : 0 < b - a := Ao.mpr hlt
 let u := min (1 / 2) (sqrt ((z : ℝ) / (2 * (b - a + 1))))
 have l : 0 < u := lt_min (by norm_num) (sqrt_pos.mpr (by positivity))
 have J : u ^ 2 * (b - a) ≤ (z : ℝ) / 2 := (AJ ((pow_le_pow_left₀ l.le (At _ _) 2).trans_eq
  (sq_sqrt (by positivity))) o.le).trans
  (by rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
 have X : 0 < Θ b - Θ a := Ao.mpr (v.1 hlt)
 obtain ⟨N, H⟩ := exists_nat_gt (2 * (Θ b - Θ a) * (b - a) / (u * z))
 have A : 0 < N := Nat.pos_of_ne_zero fun K => by
  simp [K] at H; linarith [show 0 < 2 * (Θ b - Θ a) * (b - a) / (u * z) by positivity]
 let h := (b - a) / N; have L : 0 < h := Zc o (Nat.cast_pos.mpr A)
 have p : (N : ℝ) * h = b - a := mul_div_cancel₀ _ (by positivity)
 let f : ℕ → ℝ := fun k => a + ((min k N : ℕ) : ℝ) * h
 have c : Monotone f := fun i j hij => add_le_add_right
  (AJ (Nat.cast_le.mpr (min_le_min_right N hij)) L.le) a
 have d (i) : f i ∈ Icc a b := ⟨le_add_of_nonneg_right (by positivity),
   by have : ((min i N : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr (At _ _); nlinarith⟩
 have m : ∀ i ∈ Al N,
  (1 - u ^ 2) * h - (h / u) * (Θ (f (i + 1)) - Θ (f i)) ≤ ‖e (f (i + 1)) - e (f i)‖ :=
  fun i hi => by
   have q : i < N := mem_range.mp hi; have D : f (i + 1) - f i = h := by
    simp only [f, min_eq_left (Nat.succ_le_of_lt q), min_eq_left q.le]; push_cast; ring
   rcases le_or_gt (Θ (f (i + 1)) - Θ (f i)) u with hsm | hlg
   · have F := A6 (a := f i) (b := f (i + 1)) (by linarith)
       Ai (Pc (g := fun t => cos (t - Θ (f i)))
         v.1.monotone (by fun_prop) (fun _ => Z2 _) _ _)
       (f := fun _ => 1 - u ^ 2) (g := fun y => cos (Θ y - Θ (f i))) fun y hy => by
         have R := Aq.mpr (v.1.monotone hy.1)
         have S : Θ y - Θ (f i) ≤ u := by linarith [v.1.monotone hy.2]
         have C := cos_two_mul ((Θ y - Θ (f i)) / 2)
         rw [show 2 * ((Θ y - Θ (f i)) / 2) = Θ y - Θ (f i) by ring] at C
         have M := pow_le_pow_left₀ (Z1 _) (abs_sin_le_abs (x := (Θ y - Θ (f i)) / 2)) 2
         rw [sq_abs, sq_abs] at M; nlinarith [Zz ((Θ y - Θ (f i)) / 2)]
     rw [Ad, D, mul_comm] at F; have E := Pu v (f i) (f (i + 1)) (uT (Θ (f i)))
     simp_rw [Wr] at E
     have O : inner ℝ (e (f (i + 1)) - e (f i)) (uT (Θ (f i))) ≤ ‖e (f (i + 1)) - e (f i)‖ :=
       (real_inner_le_norm _ _).trans_eq (by simp [Qs])
     have U : 0 ≤ (h / u) * (Θ (f (i + 1)) - Θ (f i)) :=
       mul_nonneg (by positivity) (Aq.mpr (v.1.monotone (c (Nat.le_succ i))))
     linarith
   · have : h < (h / u) * (Θ (f (i + 1)) - Θ (f i)) := by
       rw [div_mul_eq_mul_div, lt_div_iff₀ l]; nlinarith
     exact (by nlinarith [Ag u] : _ ≤ (0 : ℝ)).trans (AB _)
 have r := sum_le_sum m
 rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum,
   sum_range_sub (fun k => Θ (f k)), show f N = b by simp [f, p],
   show f 0 = a by simp [f], show (N : ℝ) * ((1 - u ^ 2) * h) = (1 - u ^ 2) * (b - a) by
     linear_combination (1 - u ^ 2) * p] at r
 have T : (h / u) * (Θ b - Θ a) ≤ (z : ℝ) / 2 := by
  rw [div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [(div_lt_iff₀ (Zu l w)).mp H]
 have s : ofReal (b - a - z) ≤ eVariationOn e (Icc a b) :=
  ((ofReal_le_ofReal (by linarith)).trans_eq (by
    rw [ofReal_sum_of_nonneg fun _ _ => AB _]
    exact sum_congr rfl fun _ _ => by rw [edist_dist, Am])).trans
    (eVariationOn.sum_le c d)
 calc ofReal (b - a) = ofReal ((b - a - z) + z) := by rw [AE]
   _ ≤ ofReal (b - a - z) + z := by rw [← ofReal_coe_nnreal]; exact ofReal_add_le
   _ ≤ _ := add_le_add_left s _
private noncomputable def P0 (Θ : ℝ → ℝ) (t : ℝ) : ℝ := sSup {x : ℝ | Θ x ≤ t}
private lemma Px {Θ : ℝ → ℝ} (v : AL Θ) : Monotone (P0 Θ) ∧ A1 (P0 Θ) ∧
 (∀ t : ℝ, P0 Θ (t + 2 * pi) = P0 Θ t + 1) ∧
 (∀ t y : ℝ, y < P0 Θ t → Θ y < t) ∧
 (∀ t y : ℝ, P0 Θ t < y → t < Θ y) ∧
 (∀ t x : ℝ, P0 Θ t = x ↔ AT Θ x ≤ t ∧ t ≤ AU Θ x) := by
 have u (t) : {x : ℝ | Θ x ≤ t}.Nonempty ∧ BddAbove {x : ℝ | Θ x ≤ t} := by
  obtain ⟨k, hk⟩ := exists_nat_gt (|t - Θ 0| / (2 * pi) + 1)
  have B := (div_lt_iff₀ Au).mp (show |t - Θ 0| / (2 * pi) < k by linarith)
  have p : Θ (-(k : ℝ)) ≤ t := by
   have := Wg v (-(k : ℤ)) 0; simp at this
   linarith [neg_abs_le (t - Θ 0)]
  have o : t < Θ k := by
   have := Wg v (k : ℤ) 0; simp at this
   linarith [le_abs_self (t - Θ 0), A5]
  exact ⟨⟨-k, p⟩, ⟨k, fun x (n : Θ x ≤ t) => not_lt.mp fun h => (o.trans (v.1 h)).not_ge n⟩⟩
 have d : ∀ t y, y < P0 Θ t → Θ y < t := fun t y hy => by
  obtain ⟨z, l, C⟩ := exists_lt_of_lt_csSup (u t).1 (show (y + P0 Θ t) / 2 < P0 Θ t by linarith)
  exact (v.1 (by linarith)).trans_le l
 have e : ∀ t y, P0 Θ t < y → t < Θ y := fun t y hy =>
  not_le.mp fun h => hy.not_ge (le_csSup (u t).2 h)
 refine ⟨fun a b h => csSup_le_csSup (u b).2 (u a).1 fun _ n => n.trans h,
   Metric.continuous_iff.mpr fun t c D => ?_, fun t => le_antisymm
     (csSup_le (u _).1 fun z (l : Θ z ≤ _) => by
       have r := v.2.1 (z - 1); rw [AE] at r
       have : z - 1 ≤ P0 Θ t := le_csSup (u t).2 (show Θ (z - 1) ≤ t by linarith)
       linarith)
     (by have : P0 Θ t ≤ P0 Θ (t + 2 * pi) - 1 := csSup_le (u t).1 fun z (l : Θ z ≤ t) => by
             have : z + 1 ≤ P0 Θ (t + 2 * pi) :=
               le_csSup (u (t + 2 * pi)).2 (show Θ (z + 1) ≤ _ by rw [v.2.1]; linarith)
             linarith
         linarith),
   d, e, fun t x => ?_⟩
 · set x := P0 Θ t
   have h1 := d t (x - c / 2) (by linarith); have h2 := e t (x + c / 2) (by linarith)
   refine ⟨min (t - Θ (x - c / 2)) (Θ (x + c / 2) - t), lt_min (by linarith) (by linarith),
     fun g j => ?_⟩
   rw [Ar, abs_lt] at j ⊢
   have q : x - c / 2 ≤ P0 Θ g := le_csSup (u g).2 (show Θ _ ≤ g by
    linarith [j.1, Ap (t - Θ (x - c / 2)) (Θ (x + c / 2) - t)])
   have s : P0 Θ g ≤ x + c / 2 := csSup_le (u g).1 fun z (l : Θ z ≤ g) =>
    not_lt.mp fun h => not_lt_of_ge l ((show g < Θ (x + c / 2) by
     linarith [j.2, At (t - Θ (x - c / 2)) (Θ (x + c / 2) - t)]).trans (v.1 h))
   constructor <;> linarith
 · have m := Q6 v x
   refine ⟨?_, fun ⟨q, s⟩ => Zo (not_lt.mp fun h => by
    have w := d t ((x + P0 Θ t) / 2) (by linarith)
    have A := m.2.2.2.1 ((x + P0 Θ t) / 2) (by linarith); linarith)
     (not_lt.mp fun h => by
       have w := e t ((P0 Θ t + x) / 2) (by linarith)
       have A := m.2.2.1 ((P0 Θ t + x) / 2) (by linarith); linarith)⟩
   rintro rfl
   exact ⟨csSup_le ⟨_, P0 Θ t - 1, mem_Iio.mpr (by linarith), rfl⟩
       (by rintro _ ⟨y, hy, rfl⟩; exact (d t y hy).le),
     le_csInf ⟨_, P0 Θ t + 1, mem_Ioi.mpr (by linarith), rfl⟩
       (by rintro _ ⟨y, hy, rfl⟩; exact (e t y hy).le)⟩
private lemma Q1 {Θ : ℝ → ℝ} (v : AL Θ) (u z : ℝ) : inner ℝ (P6 Θ z) (unitNormal u) ≤
 inner ℝ (P6 Θ (P0 Θ u)) (unitNormal u) ∧
 (z ∈ Ioo (P0 Θ u) (P0 Θ u + 1) → inner ℝ (P6 Θ z) (unitNormal u) <
  inner ℝ (P6 Θ (P0 Θ u)) (unitNormal u)) := by
 have a := Px v; set t := P0 Θ u; set c := P0 Θ (u + pi)
 have b : ∀ w ∈ Ioo t (t + 1), inner ℝ (P6 Θ w - P6 Θ t) (unitNormal u) < 0 := by
  intro w ⟨hw0, hw1⟩; rcases le_or_gt w c with hwx | hwx
  · rw [Pu v t w]; simp_rw [Pb]; rw [integral_neg, neg_lt_zero]
    exact Vs v.1.monotone hw0 fun y hy => ⟨Ao.mpr (a.2.2.2.2.1 u y hy.1),
     by linarith [a.2.2.2.1 (u + pi) y (hy.2.trans_le hwx)]⟩
  · rw [← Qw v t, ← neg_sub, inner_neg_left, Pu v w (t + 1)]
    simp_rw [Pb, show ∀ y, -sin (Θ y - u) = sin (Θ y - u - pi) from
     fun y => (sin_sub_pi _).symm]; rw [neg_lt_zero]
    simpa [sub_sub] using Vs v.1.monotone hw1 (α := u + pi) fun y hy =>
     ⟨Ao.mpr (a.2.2.2.2.1 _ y (hwx.trans hy.1)),
      by linarith [a.2.2.2.1 (u + 2 * pi) y ((a.2.2.1 u).symm ▸ hy.2)]⟩
 refine ⟨?_, fun d => by have := b z d; rwa [Zl, sub_neg] at this⟩
 let k := Int.floor (z - t); let w := z - k
 rw [show P6 Θ z = P6 Θ w by
  simpa [w] using (Qw v).int_mul k w]
 rcases eq_or_lt_of_le (show t ≤ w by dsimp [w]; linarith [floor_le (z - t)]) with he | h
 · rw [← he]
 · have := b w ⟨h, by dsimp [w]; linarith [lt_floor_add_one (z - t)]⟩
   rw [Zl] at this; linarith
private lemma Po {Θ : ℝ → ℝ} (d : AL Θ) :
 let h : ℝ → ℝ := fun u => inner ℝ (P6 Θ (P0 Θ u)) (unitNormal u); let K : SP := Aj h
 let n : ℝ → Plane := fun u => P6 Θ (P0 Θ u)
 AW K ∧ Ba K ∧ AS K n ∧ (∀ u : ℝ, supportFun K u = h u) ∧
  (∀ u : ℝ, widthFun K u = cauchySineWidth Θ u) ∧
  (∀ u : ℝ, signedArcLength n 0 u = P0 Θ u - P0 Θ 0) := by
 intro h K n; have v := Px d; have m := Qw d; have B : ∀ z, P6 Θ z ∈ K := fun z u => (Q1 d u z).1
 have hh : IsClosed K := by
  rw [show K = ⋂ u, {p : Plane | inner ℝ p (unitNormal u) ≤ h u} by
   ext; simp [K, bodyFromSupport]]
  exact isClosed_iInter fun _ => isClosed_le (continuous_id.inner Z4) Z4
 have hg : Bornology.IsBounded K := by
   let M := max (max |h 0| |h pi|) (max |h (pi / 2)| |h (-(pi / 2))|)
   refine (isBounded_iff_subset_closedBall 0).mpr ⟨2 * M + 1, fun p hp => ?_⟩
   have he : |p 0| ≤ M := abs_le.mpr
     ⟨by linarith [show -p 0 ≤ h pi by
           simpa [Pd, unitNormal, planePoint] using hp pi,
         le_abs_self (h pi), le_max_right |h 0| |h pi|,
         Zs (max |h 0| |h pi|) (max |h (pi / 2)| |h (-(pi / 2))|)],
      by linarith [show p 0 ≤ h 0 by simpa [Pd, unitNormal, planePoint] using hp 0,
         le_abs_self (h 0), Zs |h 0| |h pi|,
         Zs (max |h 0| |h pi|) (max |h (pi / 2)| |h (-(pi / 2))|)]⟩
   have ha1 : |p 1| ≤ M := abs_le.mpr
     ⟨by linarith [show -p 1 ≤ h (-(pi / 2)) by
           simpa [Pd, unitNormal, planePoint] using hp (-(pi / 2)),
         le_abs_self (h (-(pi / 2))),
         le_max_right |h (pi / 2)| |h (-(pi / 2))|,
         le_max_right (max |h 0| |h pi|) (max |h (pi / 2)| |h (-(pi / 2))|)],
      by linarith [show p 1 ≤ h (pi / 2) by
           simpa [Pd, unitNormal, planePoint] using hp (pi / 2),
         le_abs_self (h (pi / 2)),
         Zs |h (pi / 2)| |h (-(pi / 2))|,
         le_max_right (max |h 0| |h pi|) (max |h (pi / 2)| |h (-(pi / 2))|)]⟩
   rw [mem_closedBall, Am, ZD]; have : ‖p‖ ^ 2 ≤ (2 * M + 1) ^ 2 := by
     rw [Pm]; nlinarith [sq_abs (p 0), sq_abs (p 1), Z1 (p 0), Z1 (p 1)]
   nlinarith [AB p, (abs_nonneg (p 0)).trans he]
 have O : IsCompact K := isCompact_of_isClosed_isBounded hh hg
 have hj : Convex ℝ K := fun p hp q hq a b ha hb o u => by
  simp only [inner_add_left, inner_smul_left, conj_trivial]
  nlinarith [hp u, hq u, show a * h u + b * h u = h u by linear_combination h u * o]
 have E : ∀ u, supportFun K u = h u := fun u =>
  Zo (csSup_le ⟨_, n u, B _, rfl⟩ (by rintro _ ⟨p, hp, rfl⟩; exact hp u)) (P5 O (B _) u)
 have h7 : A1 (P6 Θ) := Metric.continuous_iff.mpr fun a i G => ⟨i, G,
  fun b hb => lt_of_le_of_lt (by rw [Am, Ar]; exact Vi d a b) hb⟩
 have D : A1 unitNormal := Metric.continuous_iff.mpr fun a i G => ⟨i, G,
  fun b hb => lt_of_le_of_lt (by rw [Am, Ar]; exact Qd b a) hb⟩
 have X : (interior K).Nonempty := by
  let c : Plane := (1 / 3 : ℝ) • (P6 Θ 0 + P6 Θ (1 / 3) + P6 Θ (2 / 3))
  let g := fun u => h u - inner ℝ c (unitNormal u)
  have hn : A1 g := ((h7.comp v.2.1).inner D).sub (continuous_const.inner D)
  have hu (u) : 0 < g u := by
   have N := (Q1 d u 0).1; have h1 := (Q1 d u (1 / 3)).1; have h2 := (Q1 d u (2 / 3)).1
   have hge : g u = (1 / 3 : ℝ) * ((h u - inner ℝ (P6 Θ 0) (unitNormal u)) +
    (h u - inner ℝ (P6 Θ (1 / 3)) (unitNormal u)) +
    (h u - inner ℝ (P6 Θ (2 / 3)) (unitNormal u))) := by simp [g, c, Zi, Zh]; ring
   let e := P0 Θ u; let k := Int.floor (-e)
   have hk1 := floor_le (-e); have hk2 := lt_floor_add_one (-e); by_cases hc : (k : ℝ) < -e - 1 / 2
   · have hs := (Q1 d u (0 + (-k : ℤ))).2
       ⟨by push_cast; linarith, by push_cast; linarith⟩
     simpa [m.int_mul (-k) 0] using show 0 < g u by
       rw [show (0 : ℝ) + (-k : ℤ) = 0 + (-k : ℤ) * 1 by ring, m.int_mul] at hs; linarith
   · have hs := (Q1 d u (1 / 3 + (-k : ℤ))).2
       ⟨by push_cast; linarith, by push_cast; linarith⟩
     rw [show (1 / 3 : ℝ) + (-k : ℤ) = 1 / 3 + (-k : ℤ) * 1 by ring, m.int_mul] at hs
     linarith
  obtain ⟨J, _, h3⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, Au.le⟩ (Z6 hn)
  have h4 : Ab g (2 * pi) := fun u => by simp [g, h, v.2.2.1 u, m _, Qb]
  refine ⟨c, mem_interior.mpr ⟨ball c (g J), fun p hp u => ?_, isOpen_ball, mem_ball_self (hu J)⟩⟩
  rw [mem_ball, Am] at hp; let k := Int.floor (u / (2 * pi))
  have ho : g u = g (u - k * (2 * pi)) := by simpa [AE] using h4.int_mul k (u - k * (2 * pi))
  have hr : g J ≤ g u := ho.symm ▸ h3 ⟨Aq.mpr ((le_div_iff₀ Au).mp (floor_le _)),
   by linarith [(div_lt_iff₀ Au).mp (Zp (u / (2 * pi)))]⟩
  have hi := (real_inner_le_norm (p - c) (unitNormal u)).trans (by simpa [Pz] using hp.le)
  rw [Zl] at hi; dsimp [g] at hr; linarith
 obtain ⟨L, T⟩ := Vd O hj X fun u => ⟨B _, fun p hp hps => by
  rw [E u] at hps; have R : inner ℝ (p - n u) (unitNormal u) = 0 := by rw [Zl, hps, sub_self]
  have hv : ∀ {l j : ℝ}, (l = 1 ∨ l = -1) → 0 < j → j < pi / 2 → l * inner ℝ (p - n u) (uT u) ≤
   l * (P0 Θ (u + l * j) - P0 Θ u) :=
   fun {l j} s w F => by
    have h6 : inner ℝ (p - n u) (unitNormal (u + l * j)) ≤
     inner ℝ (n (u + l * j) - n u) (unitNormal (u + l * j)) := by
     rw [Zl, Zl]; linarith [hp (u + l * j)]
    have hl : inner ℝ (p - n u) (unitNormal (u + l * j)) =
     sin j * (l * inner ℝ (p - n u) (uT u)) := by
     rw [show unitNormal (u + l * j) = cos (l * j) • unitNormal u + sin (l * j) • uT u from Pk
       (by simp [unitNormal, unitTangent, planePoint, cos_add]; ring)
       (by simp [unitNormal, unitTangent, planePoint, sin_add]; ring),
      inner_add_right, Zk, Zk, R]
     rcases s with rfl | rfl <;> simp [sin_neg]
    have hw := sin_pos_of_pos_of_lt_pi w (by linarith [A5])
    refine le_of_mul_le_mul_left (hl ▸ h6.trans ?_) hw
    rcases s with rfl | rfl
    · simp only [one_mul] at *; rw [Pu d]
      have hm := integral_mono_on_of_le_Ioo (v.1 (show u ≤ u + j by linarith))
        ((Pc (g := fun t => sin (t - (u + j))) d.1.monotone
          (by fun_prop) (fun _ => Zy _) _ _).neg.congr
          fun y _ => (Pb _ _).symm)
        Ai (g := fun _ => sin j) fun y hy => by
          rw [Pb, ← sin_neg, neg_sub]; exact sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [v.2.2.2.1 (u + j) y hy.2]) F.le
            (by linarith [v.2.2.2.2.1 u y hy.1])
      rwa [Ad, mul_comm] at hm
    · simp only [neg_one_mul, ← sub_eq_add_neg, neg_sub]
      rw [← neg_sub (n u), inner_neg_left, Pu d, ← integral_neg]
      have hm := integral_mono_on_of_le_Ioo (v.1 (show u - j ≤ u by linarith))
        ((Pc (g := fun t => sin (t - (u - j))) d.1.monotone
          (by fun_prop) (fun _ => Zy _) _ _).congr
          fun y _ =>
            (by rw [Pb, neg_neg] : sin (Θ y - (u - j)) = -inner ℝ (uT (Θ y)) (unitNormal (u -
                j))))
        Ai (g := fun _ => sin j) fun y hy => by
          rw [Pb, neg_neg]; exact sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [v.2.2.2.2.1 (u - j) y hy.1]) F.le
            (by linarith [v.2.2.2.1 u y hy.2])
      rwa [Ad, mul_comm] at hm
  have hk : inner ℝ (p - n u) (uT u) = 0 := by
   have U : ∀ l : ℝ, l = 1 ∨ l = -1 → l * inner ℝ (p - n u) (uT u) ≤ 0 :=
    fun l s => not_lt.mp fun h5 => by
     obtain ⟨η, H, hc⟩ := Metric.continuousAt_iff.mp (v.2.1.continuousAt (x := u)) _ h5
     let j := min (η / 2) (pi / 4); have w : 0 < j := lt_min (Zg H) (by positivity)
     have hd : dist (u + l * j) u < η := by
      rcases s with rfl | rfl
      · rw [one_mul, Ar, AO, An w]; exact (Ap _ _).trans_lt (half_lt_self H)
      · rw [neg_one_mul, Ar, AO, abs_neg, An w]; exact (Ap _ _).trans_lt (half_lt_self H)
     have h1 := hc hd; have h2 := hv s w ((At _ _).trans_lt (by linarith [A5]))
     rcases s with rfl | rfl
     · rw [one_mul, Ar, AA (Aq.mpr (v.1 (by linarith)))] at h1
       simp only [one_mul] at h2; linarith
     · simp only [neg_one_mul, ← sub_eq_add_neg, neg_sub] at h1 h2
       rw [Ar, abs_sub_comm, AA (Aq.mpr (v.1 (by linarith)))] at h1; linarith
   linarith [U 1 (Or.inl rfl), U (-1) (Or.inr rfl)]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [Qc _ u, R, hk]; ring)))⟩
 have A : ∀ {a b : ℝ}, a ≤ b → eVariationOn n (Icc a b) = ofReal (P0 Θ b - P0 Θ a) :=
  fun {a b} o => by
   exact (eVariationOn.comp_eq_of_monotoneOn (P6 Θ) (P0 Θ)
    (fun _ _ _ _ h => v.1 h)).trans ((congrArg (eVariationOn (P6 Θ))
     (Subset.antisymm (by rintro _ ⟨t, ht, rfl⟩; exact ⟨v.1 ht.1, v.1 ht.2⟩)
       (B2 o v.2.1.continuousOn))).trans
     (Wl d (v.1 o)))
 refine ⟨L, ⟨n, T, by
  rw [A Au.le, show (2 * pi : ℝ) = 0 + 2 * pi by ring, v.2.2.1 0, AO, ofReal_one]⟩, T, E,
  fun u => ?_, fun u => by
   unfold signedArcLength; split_ifs with N
   · rw [A N, toReal_ofReal (Aq.mpr (v.1 N))]
   · rw [A (le_of_not_ge N), toReal_ofReal (Aq.mpr (v.1 (le_of_not_ge N))), neg_sub]⟩
 unfold widthFun cauchySineWidth; rw [E u, E (u + pi)]; dsimp [h]; rw [Pa, Zj]
 set e := P0 Θ u; set r := P0 Θ (u + pi); have h8 : e ≤ r := v.1 (by linarith [A5])
 have h9 : r ≤ e + 1 := (v.2.2.1 u) ▸ v.1 (by linarith [A5])
 have S := Pc d.1.monotone (g := fun t => |sin (t - u)|) (by fun_prop)
   (fun _ => by simpa using abs_sin_le_one _)
 have C : ∀ {a b : ℝ} (o : a ≤ b) (l : ℝ), (∀ y ∈ Ioo a b, |sin (Θ y - u)| = l * -sin (Θ y - u)) →
  (∫ y in a..b, |sin (Θ y - u)|) = l * inner ℝ (P6 Θ b - P6 Θ a) (unitNormal u) :=
  fun {a b} o l hsg => by
   rw [Pu d, ← A0]; refine intervalIntegral.integral_congr_ae ?_
   have hf : ∀ᵐ y ∂volume, y ≠ b := ae_iff.mpr (by simp)
   filter_upwards [hf] with y hne hy
   rw [uIoc_of_le o] at hy; rw [Pb]; exact hsg y ⟨hy.1, lt_of_le_of_ne hy.2 hne⟩
 rw [← V7 d (g := fun t => |sin (t - u)|) (by fun_prop)
     (fun t => by simp [sub_eq_add_neg, add_right_comm t, sin_add_two_pi])
     (fun _ => by simpa using abs_sin_le_one _) e,
   ← A4 (S e r) (S r (e + 1)),
   C h8 (-1) fun y hy => by
     rw [AA (AG (Aq.mpr (v.2.2.2.2.1 u y hy.1).le)
       (by linarith [v.2.2.2.1 (u + pi) y hy.2]))]; ring,
   C h9 1 fun y hy => by
     have := sin_nonneg_of_nonneg_of_le_pi (x := Θ y - u - pi)
       (by linarith [v.2.2.2.2.1 (u + pi) y hy.1])
       (by linarith [v.2.2.2.1 (u + 2 * pi) y ((v.2.2.1 u).symm ▸ hy.2)])
     rw [sin_sub_pi] at this; simp [abs_of_nonpos (by linarith : sin (Θ y - u) ≤ 0)],
   m e, Zl, Zl]; ring
private lemma Wk {K : SP} (R : IsCompact K) {o : ℝ → Plane}
 (p : AS K o) {Θ : ℝ → ℝ} (e : StrictMono Θ)
 {x₁ u h k : ℝ} (G : x₁ < u) (O : u - x₁ ≤ h) (hh : 0 < h)
 (s : 0 < k) (h3 : k ≤ 1 / 2)
 (j : ‖o (Θ u) - o (Θ x₁)‖ ≤ u - x₁) :
 let J : Plane := Ax (∫ y in x₁..u, -sin (Θ y)) (∫ y in x₁..u, cos (Θ y))
 ‖(o (Θ u) - o (Θ x₁)) - J‖ ≤ 5 * k * (u - x₁) + (2 * h / k) * (Θ u - Θ x₁) +
  ((u - x₁) - ‖o (Θ u) - o (Θ x₁)‖) := by
 intro J; set L := u - x₁; set t := Θ x₁; set z := Θ u; set b := z - t; set a := o z - o t
 have H : 0 < L := Ao.mpr G; have c : 0 ≤ b := (Ao.mpr (e G)).le
 have l := (Pc (Zv e) As Zy x₁ u).neg
 have q := Pc (Zv e) AF Z2 x₁ u; have m : ∀ (v : Plane) (B : ℝ), 0 ≤ B →
  (∀ y ∈ Icc x₁ u, ‖uT (Θ y) - v‖ ≤ B) → ‖J - L • v‖ ≤ B * L :=
  fun v B hB hb => by
   set W := J - L • v; by_cases hW : W = 0; · rw [hW, norm_zero]; positivity
   have w : 0 < ‖W‖ := norm_pos_iff.mpr hW
   have A : Av (fun y => -sin (Θ y) - v 0) volume x₁ u := l.sub Ai
   have C : Av (fun y => cos (Θ y) - v 1) volume x₁ u := q.sub Ai
   have x : (fun y => inner ℝ (uT (Θ y) - v) W) =
    fun y => (-sin (Θ y) - v 0) * W 0 + (cos (Θ y) - v 1) * W 1 :=
    funext fun y => by simp [Pd, unitTangent, planePoint]
   have D : Av (fun y => -sin (Θ y)) volume x₁ u := l
   have N : (∫ y in x₁..u, inner ℝ (uT (Θ y) - v) W) = ‖W‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, x, A8 (A.mul_const _) (C.mul_const _), Ac, Ac,
     A9 D Ai,
     A9 q Ai, Pd]
    simp only [Ad, B1, W, J, L, PiLp.sub_apply, PiLp.smul_apply, P3, P2]
   have hm := integral_mono_on G.le
     (x ▸ (A.mul_const _).add (C.mul_const _)) intervalIntegrable_const
     (g := fun _ => B * ‖W‖) fun y hy => (real_inner_le_norm _ _).trans (AJ (hb y hy) w.le)
   rw [N, Ad] at hm; exact le_of_mul_le_mul_right (by nlinarith) w
 by_cases hsm : b ≤ k
 · have r : inner ℝ a (unitNormal t) ≤ 0 := by
     rw [inner_sub_left, (p t).2]; linarith [P5 R (p z).1 t]
   have T : 0 ≤ inner ℝ a (unitNormal z) := by
     rw [Zl, (p z).2]; linarith [P5 R (p t).1 z]
   set n := inner ℝ a (unitNormal t); set d := inner ℝ a (uT t)
   have S : inner ℝ a (unitNormal z) = n * cos b + d * sin b := by
     rw [show unitNormal z = cos b • unitNormal t + sin b • uT t from
       Pk (by simp only [unitNormal, unitTangent, P3, PiLp.add_apply, PiLp.smul_apply, B1]; rw
             [show z = t + b by simp [b], cos_add]; ring)
         (by simp only [unitNormal, unitTangent, P2, PiLp.add_apply, PiLp.smul_apply, B1]; rw
             [show z = t + b by simp [b], sin_add]; ring),
       inner_add_right, Zk, Zk]; ring
   have hsn := AG c (by linarith [pi_gt_three])
   have M : 1 / 2 ≤ cos b := by
     have hc := cos_two_mul' (b / 2); rw [show 2 * (b / 2) = b by ring] at hc
     nlinarith [Zz (b / 2), sin_le (Zb c zero_le_two),
       AG (Zb c zero_le_two) (by linarith [pi_gt_three])]
   have E : 0 ≤ d := by
     have hsp := AV (Ao.mpr (e G)) (by linarith [pi_gt_three])
     nlinarith
   have F : d ≤ L := (real_inner_le_norm _ _).trans (by simpa [Qs] using j)
   have U : |n| ≤ 2 * k * L := by
     rw [abs_of_nonpos r]
     nlinarith [Ae M (neg_nonneg.mpr r), Ae (sin_le c) E, mul_le_mul F hsm c H.le]
   have h1 : ‖a - d • uT t‖ = |n| := by
     have hsq : ‖a - d • uT t‖ ^ 2 = |n| ^ 2 := by
       rw [sq_abs, Qc _ t]
       simp only [inner_sub_left, inner_smul_left, Pb, Qu, conj_trivial, sub_self, sin_zero, n,
         d]; ring
     nlinarith [norm_nonneg (a - d • uT t), Z1 n]
   have h2 : ‖(d - L) • uT t‖ = L - d := by
     rw [norm_smul, Qs, Zr, AK, abs_of_nonpos (by linarith)]; ring
   have h0 : ‖a‖ ≤ |n| + d := by nlinarith [Qc a t, sq_abs n, Z1 n, AB a]
   have X : ‖a - L • uT t‖ ≤ 4 * k * L + (L - ‖a‖) := by
     have ht := norm_add_le (a - d • uT t) ((d - L) • uT t)
     rw [show (a - d • uT t) + (d - L) • uT t = a - L • uT t by
       rw [sub_smul]; abel, h1, h2] at ht; linarith
   have hJa := m (uT t) k s.le fun y hy => (Qq _ _).trans (by
     rw [AA (Aq.mpr (Zv e hy.1))]; linarith [(Zv e) hy.2])
   rw [show a - J = (a - L • uT t) - (J - L • uT t) by abel]
   linarith [norm_sub_le (a - L • uT t) (J - L • uT t), show 0 ≤ (2 * h / k) * b by positivity]
 · have hJ : ‖J‖ ≤ L := by simpa using m 0 1 ZE fun y _ => by simp [Qs]
   have h2h : 2 * L ≤ (2 * h / k) * b := by rw [div_mul_eq_mul_div, le_div_iff₀ s]; nlinarith
   linarith [norm_sub_le a J, show 0 ≤ 5 * k * L by positivity]
private lemma Qv {K : SP} (hK : AW K) (hI : Ba K) {l : ℝ → Plane} (h4 : AS K l) (c : ℝ) :
 let s : ℝ → ℝ := signedArcLength l c; let v : ℝ → ℝ := fun x => sInf {d : ℝ | x ≤ s d}
 AL v ∧ (∀ x : ℝ, s (v x) = x) ∧ (∀ d x : ℝ, s d = x ↔ AT v x ≤ d ∧ d ≤ AU v x) ∧
  (∀ d : ℝ, widthFun K d = cauchySineWidth v d) ∧
  (∀ x : ℝ, l (v x) = l c + P6 v x) ∧
  (IsSmoothBoundary K → AX v ∧ ∀ d : ℝ, v (s d) = d) := by
 intro s v; have hu := (strictlyConvexBody_supportCurve_unique hK).2 l h4
 obtain ⟨hA, D, hW, ht⟩ := hu.2.2.2.2.2 c; have F : ∀ d, s (d + 2 * pi) = s d + 1 := ht hI
 have h3 := Pn hK h4; have X : ∀ n : ℕ, s (c + n * (2 * pi)) = n ∧ s (c - n * (2 * pi)) = -n := by
  intro n; induction n with
  | zero => simp [s, hW]
  | succ m ih =>
   have h1 := F (c + m * (2 * pi)); have h2 := F (c - ((m : ℝ) + 1) * (2 * pi))
   push_cast; rw [show c + ((m : ℝ) + 1) * (2 * pi) = c + m * (2 * pi) + 2 * pi by ring]
   rw [show c - ((m : ℝ) + 1) * (2 * pi) + 2 * pi = c - m * (2 * pi) by ring] at h2
   dsimp [s] at ih ⊢; exact ⟨by linarith [ih.1], by linarith [ih.2]⟩
 have J (x) : {d : ℝ | x ≤ s d}.Nonempty ∧ BddBelow {d : ℝ | x ≤ s d} := by
  obtain ⟨k, hk⟩ := exists_nat_gt (|x| + 1)
  exact ⟨⟨c + k * (2 * pi), show x ≤ s _ by rw [(X k).1]; linarith [le_abs_self x]⟩,
    ⟨c - k * (2 * pi), fun d (a0 : x ≤ s d) => not_lt.mp fun h =>
      by have : s d ≤ s _ := D h.le; rw [(X k).2] at this; linarith [neg_abs_le x]⟩⟩
 have h9 : ∀ {x y : ℝ}, y < s (v x) → ∃ d < v x, y ≤ s d := fun {x y} R => by
  obtain ⟨δ, jl, hc⟩ := Metric.continuousAt_iff.mp (Z3 hA) _ (Ao.mpr R)
  have h1 := hc (show dist (v x - δ / 2) (v x) < δ by
   rw [Ar, sub_sub_cancel_left, abs_neg, An (Zg jl)]; linarith)
  rw [Ar] at h1; exact ⟨v x - δ / 2, by linarith, by linarith [(abs_lt.mp h1).1]⟩
 have g (x) : s (v x) = x := by
  have hD : x ≤ s (v x) := (isClosed_le Z4 hA).csInf_mem (J x).1 (J x).2
  refine Zo (not_lt.mp fun R => ?_) hD
  obtain ⟨d, h1, h2⟩ := h9 R; linarith [csInf_le (J x).2 h2]
 have e : StrictMono v := fun o w h12 => by
   obtain ⟨d, h1, h2⟩ := h9 (x := w) (by rwa [g])
   exact (csInf_le (J o).2 h2).trans_lt h1
 have H (x) : v (x + 1) = v x + 2 * pi := Zo
   (csInf_le (J _).2 (show x + 1 ≤ s _ by rw [F, g]))
   (by have := csInf_le (J x).2 (a := v (x + 1) - 2 * pi) (show x ≤ s _ by
         have h := F (v (x + 1) - 2 * pi); rw [AE, g] at h; linarith)
       linarith)
 have G : ∀ {hf hg : ℝ}, s hf = s hg → l hf = l hg := by
   have hY : ∀ {a b : ℝ}, a ≤ b → s a = s b → l a = l b := fun {a b} h he => by
     have hd := toReal_mono (h3 a b) (eVariationOn.edist_le l ⟨le_rfl, h⟩ ⟨h, le_rfl⟩)
     rw [edist_dist, toReal_ofReal dist_nonneg, show (eVariationOn l (Icc a b)).toReal = 0 by
         linarith [Pj h3 c a b h]] at hd
     exact dist_le_zero.mp hd
   exact fun {a b} he => (le_total a b).elim (fun h => hY h he) (fun h => (hY h he.symm).symm)
 have j5 : ∀ {o w : ℝ}, o ≤ w → ‖l (v w) - l (v o)‖ ≤ w - o := fun {o w} h => by
  have hd := toReal_mono (h3 _ _) (eVariationOn.edist_le l ⟨(Zv e) h, le_rfl⟩ ⟨le_rfl, (Zv e) h⟩)
  have h8 := Pj h3 c (v o) (v w) (Zv e h); rw [edist_dist, Am, toReal_ofReal (AB _)] at hd
  dsimp [s] at g; linarith [g o, g w]
 have h7 : ∀ {a b : ℝ}, a ≤ b → l (v b) - l (v a) =
  Ax (∫ y in a..b, -sin (v y)) (∫ y in a..b, cos (v y)) := fun {a b} hab => by
  rcases Zd hab with rfl | R
  · exact Pk (by simp [planePoint]) (by simp [planePoint])
  set I := Ax (∫ y in a..b, -sin (v y)) (∫ y in a..b, cos (v y))
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun η jm => ?_))
  rw [ZF]; let L := b - a; have hn : 0 < L := sub_pos.mpr R
  let B := min (1 / 2) (η / (12 * L)); have hF : 0 < B := lt_min (by norm_num) (by positivity)
  have j2 : eVariationOn l (Icc (v a) (v b)) = ofReal L := by
   have hs := Pj h3 c (v a) (v b) (Zv e hab); rw [← ofReal_toReal (h3 _ _)]; congr 1
   dsimp [s] at g; rw [g, g] at hs; exact hs.symm
  obtain ⟨⟨M, ⟨u, jj, hX⟩⟩, hug⟩ := lt_iSup_iff.mp
   (show ofReal (L - η / 6) < eVariationOn l (Icc (v a) (v b)) by
    rw [j2]; exact (ofReal_lt_ofReal_iff hn).mpr (by linarith))
  have hsu : L - η / 6 ≤ ∑ j ∈ Al M, ‖l (u (j + 1)) - l (u j)‖ := by
   rcases le_or_gt 0 (L - η / 6) with h0 | h0
   · refine (ofReal_le_ofReal_iff (sum_nonneg fun _ _ => AB _)).mp ?_
     rw [ofReal_sum_of_nonneg fun _ _ => AB _]
     exact hug.le.trans_eq (sum_congr rfl fun _ _ => by rw [edist_dist, Am])
   · exact h0.le.trans (sum_nonneg fun _ _ => AB _)
  have jn : 0 < v b - v a := Ao.mpr (e R)
  obtain ⟨N, hN⟩ := exists_nat_gt (6 * (v b - v a) * L / (B * η))
  have j4 : 0 < N := Nat.pos_of_ne_zero fun h0 => by
   simp [h0] at hN; linarith [show 0 < 6 * (v b - v a) * L / (B * η) by positivity]
  let h := L / N; have hh : 0 < h := Zc hn (Nat.cast_pos.mpr j4)
  have hL : a + N * h = b := by dsimp [h, L]; rw [mul_div_cancel₀ _ (by positivity)]; ring
  let S : Finset ℝ := (Al (N + 1)).image (fun k : ℕ => a + k * h) ∪
   (Al (M + 1)).image (fun j : ℕ => s (u j))
  have hO : a ∈ S := Finset.mem_union_left _
   (Finset.mem_image.mpr ⟨0, mem_range.mpr N.succ_pos, by simp⟩)
  have hQ : b ∈ S := Finset.mem_union_left _
   (Finset.mem_image.mpr ⟨N, mem_range.mpr (Nat.lt_succ_self N), hL⟩)
  have h8 z (hz : z ∈ S) : z ∈ Icc a b := by
   rcases Finset.mem_union.mp hz with h1 | h2
   · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h1
     have hkl : (k : ℝ) ≤ N := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hk))
     exact ⟨le_add_of_nonneg_right (by positivity), by nlinarith⟩
   · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2; exact ⟨g a ▸ D (hX j).1, g b ▸ D (hX j).2⟩
  have hc2 : 2 ≤ S.card := by
   simpa [card_pair R.ne] using card_le_card (s := {a, b}) (t := S) fun z hz => by
    rcases Finset.mem_insert.mp hz with rfl | hz; · exact hO
    exact (Finset.mem_singleton.mp hz) ▸ hQ
  let P := S.card - 1; let E := S.orderEmbOfFin rfl
  have T : ∀ {z : ℝ}, z ∈ S → ∃ i : Fin S.card, E i = z := fun hz =>
   mem_range.mp (by rwa [range_orderEmbOfFin])
  let x : ℕ → ℝ := fun k => if hk : k < S.card then E ⟨k, hk⟩ else b
  have hq : ∀ {i j : ℕ}, i < j → j ≤ P → x i < x j := fun {i j} hij hj => by
   have hi : i < S.card := (by omega); have j6 : j < S.card := by omega
   simp only [x, dif_pos hi, dif_pos j6]; exact E.strictMono hij
  have h5 : x 0 = a := by
   have h0 : 0 < S.card := (by omega); obtain ⟨i, hi⟩ := T hO; simp only [x, dif_pos h0]
   exact le_antisymm (hi ▸ E.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.1)))
    (h8 _ (S.orderEmbOfFin_mem rfl _)).1
  have ho : x P = b := by
   have hP : P < S.card := (by omega); obtain ⟨i, hi⟩ := T hQ; simp only [x, dif_pos hP]
   exact le_antisymm (h8 _ (S.orderEmbOfFin_mem rfl _)).2
    (hi ▸ E.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.2)))
  have hG : ∀ k ∈ Al P, x (k + 1) - x k ≤ h := fun k hk => by
   have hT : k < P := mem_range.mp hk; have jk : a ≤ x k := by
    rcases k.eq_zero_or_pos with rfl | hp; · exact h5.ge
    exact h5 ▸ (hq hp hT.le).le
   let q := Nat.floor ((x k - a) / h); have hq1 : a + q * h ≤ x k := by
    linarith [(le_div_iff₀ hh).mp (Nat.floor_le (Zb (Aq.mpr jk) hh.le))]
   have ja : x k < a + ((q + 1 : ℕ) : ℝ) * h := by
    have := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one ((x k - a) / h)); push_cast; linarith
   have jb : q < N := not_le.mp fun hD => by
    have : (N : ℝ) * h ≤ q * h := AJ (Nat.cast_le.mpr hD) hh.le
    linarith [hL, hq hT le_rfl, ho]
   obtain ⟨i, hi⟩ := T (Finset.mem_union_left _ (Finset.mem_image.mpr
    ⟨q + 1, mem_range.mpr (Nat.succ_lt_succ jb), rfl⟩))
   have hS : k < S.card := (by omega); have j7 : k + 1 < S.card := by omega
   have j8 : k < i.1 := E.strictMono.lt_iff_lt.mp
    (show E ⟨k, hS⟩ < E i by simpa only [x, dif_pos hS, hi] using ja)
   have j9 : x (k + 1) ≤ a + ((q + 1 : ℕ) : ℝ) * h := by
    simp only [x, dif_pos j7, ← hi]; exact E.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt j8))
   push_cast at j9; linarith
  have jp : ∑ k ∈ Al P, ((x (k + 1) - x k) - ‖l (v (x (k + 1))) - l (v (x k))‖) ≤ η / 6 := by
   have j1 : ∀ {A O : ℕ}, A ≤ O → ‖l (v (x O)) - l (v (x A))‖ ≤
    ∑ k ∈ Finset.Ico A O, ‖l (v (x (k + 1))) - l (v (x k))‖ := by
    intro A O; induction O with
    | zero => intro h; obtain rfl : A = 0 := Nat.le_zero.mp h; simp
    | succ r ih =>
     intro h; rcases eq_or_lt_of_le h with rfl | h'; · simp
     rw [sum_Ico_succ_top (Nat.le_of_lt_succ h'), show l (v (x (r + 1))) - l (v (x A)) =
      (l (v (x r)) - l (v (x A))) + (l (v (x (r + 1))) - l (v (x r))) by abel]
     exact (norm_add_le _ _).trans (add_le_add_left (ih (Nat.le_of_lt_succ h')) _)
   have hv : ∀ j ≤ M, ∃ r ≤ P, x r = s (u j) := fun j hj => by
    obtain ⟨i, hi⟩ := T (Finset.mem_union_right _
     (Finset.mem_image.mpr ⟨j, mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩))
    exact ⟨i.1, by omega, by simp [x, dif_pos i.2, hi]⟩
   have hZ : ∀ m ≤ M, ∃ r ≤ P, x r = s (u m) ∧ ∑ j ∈ Al m, ‖l (u (j + 1)) - l (u j)‖ ≤
    ∑ k ∈ Al r, ‖l (v (x (k + 1))) - l (v (x k))‖ := by
    intro m; induction m with
    | zero =>
     intro hm; obtain ⟨r, hr, hx⟩ := hv 0 hm; exact ⟨r, hr, hx, sum_nonneg fun _ _ => AB _⟩
    | succ m ih =>
     intro hm; obtain ⟨r0, jc, j3, jf⟩ := ih (Nat.le_of_succ_le hm)
     obtain ⟨r1, jd, hB⟩ := hv (m + 1) hm
     have hV : r0 ≤ r1 := not_lt.mp fun h => by linarith [hq h jc, D (jj (Nat.le_succ m))]
     refine ⟨r1, jd, hB, ?_⟩
     rw [sum_range_succ, ← sum_range_add_sum_Ico _ hV]
     exact add_le_add jf (by
      rw [G (show s (u (m + 1)) = s (v (x r1)) by rw [g, hB]),
        G (show s (u m) = s (v (x r0)) by rw [g, j3])]; exact j1 hV)
   obtain ⟨rM, je, _, hM⟩ := hZ M le_rfl
   have jo := hM.trans (Finset.sum_le_sum_of_subset_of_nonneg (range_mono je) fun _ _ _ => AB _)
   rw [sum_sub_distrib, sum_range_sub x, ho, h5]; linarith
  have hH : ∀ m, ∑ k ∈ Al m, Ax (∫ y in x k..x (k + 1), -sin (v y))
   (∫ y in x k..x (k + 1), cos (v y)) =
   Ax (∫ y in x 0..x m, -sin (v y)) (∫ y in x 0..x m, cos (v y)) := by
   intro m; induction m with
   | zero => exact Pk (by simp [planePoint]) (by simp [planePoint])
   | succ m ih =>
    rw [sum_range_succ, ih]; exact Pk (A4 (Pc (Zv e) As Zy _ _).neg (Pc (Zv e) As Zy _ _).neg)
     (A4 (Pc (Zv e) AF Z2 _ _) (Pc (Zv e) AF Z2 _ _))
  have ji : (l (v b) - l (v a)) - I = ∑ k ∈ Al P, ((l (v (x (k + 1))) - l (v (x k))) -
   Ax (∫ y in x k..x (k + 1), -sin (v y)) (∫ y in x k..x (k + 1), cos (v y))) := by
   rw [sum_sub_distrib, sum_range_sub (fun k => l (v (x k))), hH P, ho, h5]
  have jh := (ji ▸ norm_sum_le _ _).trans (sum_le_sum fun k hk => by
   have hw := hq (Nat.lt_succ_self k) (mem_range.mp hk)
   exact Wk hK.1 h4 e hw (hG k hk) hh hF (Ap _ _) (j5 hw.le))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_range_sub x,
   ← mul_sum, sum_range_sub (fun k => v (x k)), ho, h5] at jh
  have ht1 : 5 * B * L ≤ 5 * η / 12 := (AJ (Ae (At _ _) (by norm_num)) hn.le).trans_eq
    (by field_simp [hn.ne'])
  have ht3 : (2 * h / B) * (v b - v a) ≤ η / 3 := by
   rw [show (2 * h / B) * (v b - v a) = (2 * (v b - v a) * L) / (N * B) by dsimp [h]; ring,
     div_le_div_iff₀ (by positivity) (by norm_num)]
   linarith [(div_lt_iff₀ (Zu hF jm)).mp hN]
  linarith
 have h6 := h7 ZE; rw [show (1 : ℝ) = 0 + 1 by ring, H 0, hu.2.1 (v 0), sub_self] at h6
 have C : AL v := ⟨e, H,
   by simpa [planePoint] using (congrArg (fun p : Plane => p 1) h6).symm,
   by simpa [planePoint] using congrArg (fun p : Plane => p 0) h6⟩
 have hR (x) : l (v x) = l c + P6 v x := by
   have h0 : l (v 0) = l c := G ((g 0).trans hW.symm); rcases le_total 0 x with hx | hx
   · exact eq_add_of_sub_eq' (by simpa [P6, h0] using h7 hx)
   · have h := h7 hx; rw [h0] at h; have hr : P6 v x = -(l c - l (v x)) := by
       rw [h]; exact Pk (by simp [P6, planePoint, integral_symm x 0])
         (by simp [P6, planePoint, integral_symm x 0])
     rw [hr]; abel
 have U (d x) : s d = x ↔ AT v x ≤ d ∧ d ≤ AU v x := by
   have hU := Q6 C x
   refine ⟨?_, fun ⟨h1, h2⟩ => Zo (not_lt.mp fun h => by
       linarith [hU.2.2.2.1 ((x + s d) / 2) (by linarith),
         csInf_le (J ((x + s d) / 2)).2 (show (x + s d) / 2 ≤ s d by linarith)])
     (not_lt.mp fun h => by
       have hm : v ((s d + x) / 2) < AT v x := hU.2.2.1 _ (by linarith)
       have := D (show v ((s d + x) / 2) ≤ d by linarith)
       change s _ ≤ s d at this; rw [g] at this; linarith)⟩
   rintro rfl
   exact ⟨csSup_le ⟨v (s d - 1), s d - 1, show s d - 1 < s d by linarith, rfl⟩
       (by rintro _ ⟨y, hy : y < s d, rfl⟩; exact csInf_le (J y).2 hy.le),
     le_csInf ⟨v (s d + 1), s d + 1, show s d < s d + 1 by linarith, rfl⟩
       (by rintro _ ⟨y, hy : s d < y, rfl⟩; exact not_lt.mp fun h => by
             have := D h.le; change s _ ≤ s d at this; rw [g] at this; linarith)⟩
 have j0 (d) : s d = P0 v d := (U _ _).mpr (((Px C).2.2.2.2.2 d _).mp rfl)
 have ha (d) : l d = l c + P6 v (P0 v d) := (G ((j0 d).trans (g _).symm)).trans (hR _)
 have hJ (d) : widthFun K d = cauchySineWidth v d := by
  have hb := Po C; rw [← hb.2.2.2.2.1 d]; unfold widthFun
  rw [← (h4 d).2, ← (h4 (d + pi)).2, ← (hb.2.2.1 d).2, ← (hb.2.2.1 (d + pi)).2, ha d, ha (d + pi),
   Zh, Zh, Pa,
   Zj]; ring
 refine ⟨C, g, U, hJ, hR, fun jg => ?_⟩
 have hE : StrictMono s := (smoothBoundary_iff_strictMono_arcLength hK h4 c).mp jg
 have hC (d) : v (s d) = d := hE.injective (g (s d))
 refine ⟨⟨Metric.continuous_iff.mpr fun x B hF => ?_, e, H, C.2.2.1, C.2.2.2⟩, hC⟩
 have h1 : s (v x - B / 2) < x := by simpa only [g] using hE (show v x - B / 2 < v x by linarith)
 have h2 : x < s (v x + B / 2) := by simpa only [g] using hE (show v x < v x + B / 2 by linarith)
 refine ⟨min (x - s (v x - B / 2)) (s (v x + B / 2) - x), lt_min (by linarith) (by linarith),
   fun y hy => ?_⟩
 rw [Ar, abs_lt] at hy ⊢
 have hl := e (show s (v x - B / 2) < y by
  linarith [hy.1, Ap (x - s (v x - B / 2)) (s (v x + B / 2) - x)])
 have hr := e (show y < s (v x + B / 2) by
  linarith [hy.2, At (x - s (v x - B / 2)) (s (v x + B / 2) - x)])
 rw [hC] at hl hr; constructor <;> linarith
private lemma W0 {Θ : ℝ → ℝ} (u : AL Θ) (v : ℝ) :
 signedArcLength (fun t => P6 Θ (P0 Θ t)) (Θ 0) v = P0 Θ v := by
 have a := Po u; have z := Pn a.1 a.2.2.1; have d := a.2.2.2.2.2 v; have c := a.2.2.2.2.2 (Θ 0)
 rw [((Px u).2.2.2.2.2 (Θ 0) 0).mpr ⟨(Q6 u 0).1, (Q6 u 0).2.1⟩] at c
 rcases le_or_gt (Θ 0) v with h | h
 · have b := Pj z 0 (Θ 0) v h; rw [d, c] at b; simpa [signedArcLength, h] using b.symm
 · have b := Pj z 0 v (Θ 0) h.le
   rw [d, c] at b; simp only [signedArcLength, not_le.mpr h, ↓reduceIte]; linarith
/-- Necessary and sufficient Cauchy-sine integral kernel characterization of
rolling width functions of smooth strictly convex unit-perimeter planar bodies
(resolving the first question of MathOverflow 291143): `f : R -> R` is
realizable if and only if there exists a continuous, strictly increasing,
degree-one quasi-periodic normal-angle profile `Theta : R -> R` with vanishing
first trigonometric moments such that
`f x = (1 / 2) * integral_{0}^{1} |sin (Theta y - Theta x)| dy` for all `x`. -/
theorem isRollingWidthFunction_iff_cauchySine (f : ℝ → ℝ) :
    IsRollingWidthFunction f ↔
      ∃ Θ : ℝ → ℝ, IsAdmissibleAngleProfile Θ ∧
        ∀ x : ℝ, f x = cauchySineWidth Θ (Θ x) := by
 refine ⟨?_, ?_⟩
 · rintro ⟨K, hK, d, hunit, m, z, k, hf⟩; have j := Qv hK hunit k z
   exact ⟨_, (j.2.2.2.2.2 d).1, fun x => by
    have h := hf (sInf {c : ℝ | x ≤ signedArcLength m z c})
    rw [j.2.1 x] at h; exact h.trans (j.2.2.2.1 _)⟩
 · rintro ⟨Θ, t, hf⟩; have u : AL Θ := ⟨t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩; have e := Po u
   have g := Px u; have v : ∀ c, Θ (P0 Θ c) = c := fun c => by
    have l : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) := by
     simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine Zo
     (le_of_tendsto (t.1.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.sub l))
       (Eventually.of_forall fun n => (g.2.2.2.1 c _ (sub_lt_self _ (by positivity))).le))
     (ge_of_tendsto (t.1.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.add l))
       (Eventually.of_forall fun n => (g.2.2.2.2.1 c _
         (lt_add_of_pos_right _ (by positivity))).le))
   have d : IsSmoothBoundary _ := (smoothBoundary_iff_strictMono_arcLength e.1 e.2.2.1
    (Θ 0)).mpr ((funext (W0 u)).symm ▸ fun a b hab =>
     not_le.mp fun h => by linarith [t.2.1.monotone h, v a, v b])
   exact ⟨_, e.1, d, e.2.1, _, Θ 0, e.2.2.1, fun c => by
    rw [W0 u, hf, v, e.2.2.2.2.1]⟩
/-- Extension of the Cauchy-sine characterization to all (possibly cornered)
strictly convex unit-perimeter planar bodies: multi-valued rolling profiles `F`
are characterized by strictly increasing degree-one quasi-periodic profiles
`Theta` with vanishing first trigonometric moments (automatically satisfying the
corner-jump bound `rightAngle Theta x - leftAngle Theta x < pi`) via
`F x = cauchySineWidth Theta '' [leftAngle Theta x, rightAngle Theta x]`; such a
profile uniquely determines the body up to translation, and collapses to a
single-valued rolling width function if and only if `cauchySineWidth Theta` is
constant on `[leftAngle Theta x, rightAngle Theta x]` at every `x`. -/
theorem corner_strictlyConvexBody_iff_angleProfile (F : ℝ → Set ℝ) :
    ((∃ K : Set Plane, IsCornerRollingProfileOf K F) ↔
      ∃ Θ : ℝ → ℝ, IsCornerAngleProfile Θ ∧
        (∀ x : ℝ, rightAngle Θ x - leftAngle Θ x < Real.pi) ∧
        ∀ x : ℝ, F x = cauchySineWidth Θ '' Set.Icc (leftAngle Θ x) (rightAngle Θ x)) ∧
      (∀ Θ : ℝ → ℝ, IsCornerAngleProfile Θ →
        ((∃ f : ℝ → ℝ, ∀ x : ℝ, ∀ θ ∈ Set.Icc (leftAngle Θ x) (rightAngle Θ x),
            cauchySineWidth Θ θ = f x) ↔
          ∀ x : ℝ, ∀ θ₁ ∈ Set.Icc (leftAngle Θ x) (rightAngle Θ x),
            ∀ θ₂ ∈ Set.Icc (leftAngle Θ x) (rightAngle Θ x),
              cauchySineWidth Θ θ₁ = cauchySineWidth Θ θ₂)) := by
 refine ⟨⟨?_, ?_⟩, fun Θ t => ⟨fun ⟨f, hf⟩ x θ₁ h1 θ₂ h2 => (hf x θ₁ h1).trans (hf x θ₂ h2).symm,
  fun u => ⟨fun x => cauchySineWidth Θ (Θ x), fun x θ v =>
   u x θ v (Θ x) ⟨(Q6 t x).1, (Q6 t x).2.1⟩⟩⟩⟩
 · rintro ⟨K, hK, hunit, e, z, c, hF⟩; have u := Qv hK hunit c z
   refine ⟨_, u.1, fun x => (Q6 u.1 x).2.2.2.2.2.2, fun x => ?_⟩
   rw [hF x]; ext y; simp only [Set.mem_image, mem_Icc]
   exact ⟨fun ⟨θ, hs, hw⟩ => ⟨θ, (u.2.2.1 θ x).mp hs, u.2.2.2.1 θ ▸ hw⟩,
    fun ⟨θ, v, hw⟩ => ⟨θ, (u.2.2.1 θ x).mpr v, (u.2.2.2.1 θ).symm ▸ hw⟩⟩
 · rintro ⟨Θ, t, _, hF⟩; have a := Po t; have b := Px t
   refine ⟨_, a.1, a.2.1, _, Θ 0, a.2.2.1, fun x => ?_⟩
   rw [hF x]; ext y; simp only [Set.mem_image, mem_Icc, W0 t, b.2.2.2.2.2]
   exact ⟨fun ⟨θ, h, hw⟩ => ⟨θ, h, by rwa [a.2.2.2.2.1]⟩,
     fun ⟨θ, h, hw⟩ => ⟨θ, h, by rwa [← a.2.2.2.2.1]⟩⟩
/-- Corner rolling dichotomy between the unit-perimeter Reuleaux triangle and the
unit-perimeter symmetric circular lens of half-angle `pi / 3`: both are compact
strictly convex non-smooth unit-perimeter planar bodies with corner normal-angle
jumps of `pi / 3`, yet the Reuleaux triangle has the single-valued constant
rolling width `1 / pi` whereas the circular lens admits no single-valued rolling
width function and sweeps two distinct widths `9 / (8 * pi) < 3 * sqrt 3 / (4 * pi)`
while pivoting at a single corner. -/
theorem corner_reuleauxTriangle_and_lens_dichotomy :
    (∃ K_R : Set Plane, IsStrictlyConvexBody K_R ∧ HasUnitPerimeter K_R ∧
      ¬ IsSmoothBoundary K_R ∧
      IsSingleValuedRollingWidthOf K_R (fun _ : ℝ => 1 / Real.pi)) ∧
      (∃ K_L : Set Plane, IsStrictlyConvexBody K_L ∧ HasUnitPerimeter K_L ∧
        ¬ IsSmoothBoundary K_L ∧
        (∀ f : ℝ → ℝ, ¬ IsSingleValuedRollingWidthOf K_L f) ∧
        ∃ F : ℝ → Set ℝ, IsCornerRollingProfileOf K_L F ∧
          ∃ x : ℝ, 9 / (8 * Real.pi) ∈ F x ∧
            3 * Real.sqrt 3 / (4 * Real.pi) ∈ F x ∧
            9 / (8 * Real.pi) < 3 * Real.sqrt 3 / (4 * Real.pi)) := by
 have l : 0 < pi := A5; have q : ∀ {Θ : ℝ → ℝ} {c d a b σ : ℝ}, 0 < c → a ≤ b → (σ = 1 ∨ σ = -1) →
  (∀ y ∈ Ioo a b, |sin (Θ y)| = σ * sin (c * y + d)) →
  (∫ y in a..b, |sin (Θ y)|) = σ * (cos (c * a + d) - cos (c * b + d)) / c :=
  fun {Θ c d a b σ} w hab _ hfg => by
   have hd : ∀ᵐ y ∂volume, y ≠ b := ae_iff.mpr (by simp)
   have he : (∫ y in a..b, |sin (Θ y)|) = ∫ y in a..b, σ * sin (c * y + d) :=
    intervalIntegral.integral_congr_ae (by
     filter_upwards [hd] with y hne hy
     rw [uIoc_of_le hab] at hy; exact hfg y ⟨hy.1, Zq hy.2 hne⟩)
   rw [he, A0, show (∫ y in a..b, sin (c * y + d)) =
    (cos (c * a + d) - cos (c * b + d)) / c by
    rw [Ah (f := fun t => -cos (c * t + d) / c) (fun y _ => (((Ay _).comp y
     (((Aw y).const_mul c).add_const d)).neg.div_const c).congr_deriv
     (by simp [mul_div_cancel_right₀ _ w.ne']))
      A3]; ring]; ring
 have j : ∀ {Θ : ℝ → ℝ} (w : AL Θ), Θ 0 = 0 → (∀ y < 0, Θ y ≤ -pi / 6) →
  P0 Θ (-pi / 6) = 0 ∧ P0 Θ 0 = 0 ∧ ¬ IsSmoothBoundary (Aj fun v =>
   inner ℝ (P6 Θ (P0 Θ v)) (unitNormal v)) :=
  fun {Θ} w h0 hle => by
   have e := Po w; have K := Q6 w 0; have G : P0 Θ (-pi / 6) = 0 := ((Px w).2.2.2.2.2 _ 0).mpr
    ⟨csSup_le ⟨Θ (-1), -1, by norm_num, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hle y hy),
     (show -pi / 6 ≤ Θ 0 by rw [h0]; linarith).trans K.2.1⟩
   have L : P0 Θ 0 = 0 := ((Px w).2.2.2.2.2 0 0).mpr
    ⟨by linarith [K.1], by linarith [K.2.1]⟩
   exact ⟨G, L, fun hp => by
    have hs := ((smoothBoundary_iff_strictMono_arcLength e.1 e.2.2.1 0).mp hp)
     (show -pi / 6 < 0 by linarith)
    rw [e.2.2.2.2.2, e.2.2.2.2.2, G, L] at hs; exact lt_irrefl _ hs⟩
 have r : ∀ {m y : ℝ}, 0 < m → y < 0 → (Int.floor (m * y) : ℝ) ≤ -1 := fun {m y} A hy => by
  have : Int.floor (m * y) < (0 : ℤ) := Int.floor_lt.mpr
   (by simpa using mul_neg_of_pos_of_neg A hy)
  exact_mod_cast Int.le_sub_one_of_lt this
 refine ⟨?_, ?_⟩
 · let u : ℝ → ℝ := fun x => pi * x + (Int.floor (3 * x) : ℝ) * (pi / 3)
   have A : StrictMono u := fun a b hab => by
    have : (Int.floor (3 * a) : ℝ) ≤ Int.floor (3 * b) :=
     Int.cast_le.mpr (Int.floor_mono (by linarith))
    dsimp [u]; nlinarith
   have h3 (x) : u (x + 1 / 3) = u x + 2 * pi / 3 := by
    dsimp [u]; rw [show 3 * (x + 1 / 3) = 3 * x + (1 : ℤ) by push_cast; ring,
      Int.floor_add_intCast]; push_cast; ring
   have T (x) : u (x + 1) = u x + 2 * pi := by
    rw [show x + 1 = x + 1 / 3 + 1 / 3 + 1 / 3 by ring, h3, h3, h3]; ring
   have B : ∀ (g : ℝ → ℝ), A1 g → Ab g (2 * pi) → (∀ t, |g t| ≤ 1) →
    (∫ y in 0..1, g (u y)) = ∫ y in 0..1, g (u y + 2 * pi / 3) :=
    fun g hg hgp hgb => by
     have O := Af (fun y => g (u y)) (1 / 3) (a := 0) (b := 1)
     have hn : (∫ y in (1 / 3 : ℝ)..1 / 3 + 1, g (u y)) = ∫ y in 0..1, g (u y) := by
      have o := fun a b => Pc (Zv A) hg hgb a b
      have hs := Af (fun y => g (u y)) 1 (a := 0) (b := 1 / 3)
      rw [ZF, add_comm (1 / 3 : ℝ) 1, A2 fun y _ => show g (u (y + 1)) = g (u y) by
       rw [T, hgp]] at hs
      rw [add_comm (1 / 3 : ℝ) 1]
      linarith [A4 (o 0 (1 / 3)) (o (1 / 3) 1), A4 (o (1 / 3) 1) (o 1 (1 + 1 / 3))]
     rw [ZF, add_comm (1 : ℝ), hn] at O; exact O.symm.trans (A2 fun y _ => congrArg g (h3 y))
   have D := B cos AF cos_periodic Z2; have E := B sin As sin_periodic Zy
   have R := Pc (Zv A) AF Z2 0 1; have S := Pc (Zv A) As Zy 0 1
   simp_rw [cos_add, sin_add, show 2 * pi / 3 = pi - pi / 3 by ring, cos_pi_sub, sin_pi_sub,
     cos_pi_div_three, sin_pi_div_three] at D E
   rw [A9 (R.mul_const _) (S.mul_const _), Ac, Ac] at D
   rw [A8 (S.mul_const _) (R.mul_const _), Ac, Ac] at E
   have h8 : (∫ y in 0..1, cos (u y)) * 3 + (∫ y in 0..1, sin (u y)) * sqrt 3 = 0 := by linarith
   have h9 : (∫ y in 0..1, sin (u y)) * 3 - (∫ y in 0..1, cos (u y)) * sqrt 3 = 0 := by linarith
   have hw := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
   have p : AL u :=
    ⟨A, T, by nlinarith [congrArg (· * sqrt 3) h9], by nlinarith [congrArg (· * sqrt 3) h8]⟩
   have hq : Ab (cauchySineWidth u) (pi / 3) := fun v => by
    have h7 (M) : cauchySineWidth u (M + 2 * pi / 3) = cauchySineWidth u M := by
     unfold cauchySineWidth; congr 1
     have G := B (fun t => |sin (t - (M + 2 * pi / 3))|) (by fun_prop)
       (fun t => by dsimp only; rw [show t + 2 * pi - (M + 2 * pi / 3) =
         (t - (M + 2 * pi / 3)) + 2 * pi by ring, ZC])
       (fun t => by simpa using abs_sin_le_one _)
     exact G.trans (A2 fun y _ => by congr 2; ring)
    have hu : cauchySineWidth u (v + pi) = cauchySineWidth u v := by
     unfold cauchySineWidth; congr 1; refine A2 fun y _ => ?_
     rw [show u y - (v + pi) = (u y - v) - pi by ring, sin_sub_pi, abs_neg]
    simpa [show v + pi / 3 + 2 * pi / 3 = v + pi by ring, hu] using (h7 (v + pi / 3)).symm
   have H : ∀ (k : ℕ) {y : ℝ}, (k : ℝ) / 3 < y → y < (k + 1) / 3 →
    u y = pi * y + k * (pi / 3) := fun k {y} G L => by
    simp [u, show Int.floor (3 * y) = (k : ℤ) from
     floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩]
   have hr : ∀ v ∈ Icc (0 : ℝ) (pi / 3), cauchySineWidth u v = 1 / pi := fun v ⟨h0, G⟩ => by
    unfold cauchySineWidth; let h := v / pi
    have hx : 0 ≤ h ∧ h ≤ 1 / 3 := ⟨Zb h0 l.le, (div_le_iff₀ l).mpr (by linarith)⟩
    have hpx : pi * h = v := mul_div_cancel₀ v l.ne'
    have o := fun a b => Pc (Zv A) (g := fun t => |sin (t - v)|) (by fun_prop)
      (fun _ => by simpa using abs_sin_le_one _) a b
    rw [← A4 (o 0 (1 / 3)) (o (1 / 3) 1), ← A4 (o (1 / 3) (2 / 3)) (o (2 / 3) 1),
     ← A4 (o 0 h) (o h (1 / 3)),
     q (Θ := fun y => u y - v) (c := pi) (d := -v) (σ := -1) l hx.1 (Or.inr rfl) fun y hy => by
      rw [H 0 (by simpa using hy.1) (by linarith [hy.2, hx.2]), abs_of_nonpos (by
        rw [← neg_nonneg, ← sin_neg]; exact AG
          (by nlinarith [hy.2]) (by nlinarith [hy.1]))]; simp [sub_eq_add_neg],
     q (Θ := fun y => u y - v) (c := pi) (d := -v) (σ := 1) l hx.2 (Or.inl rfl) fun y hy => by
      rw [H 0 (by simpa using hx.1.trans_lt hy.1) (by linarith [hy.2]),
        AA (AG (by nlinarith [hy.1]) (by nlinarith [hy.2]))]; simp [sub_eq_add_neg],
     q (Θ := fun y => u y - v) (c := pi) (d := pi / 3 - v) (σ := 1) l
      (by norm_num) (Or.inl rfl) fun y hy => by
       rw [H 1 (by linarith [hy.1]) (by norm_num; exact hy.2), AA
         (AG (by nlinarith [hy.1]) (by nlinarith [hy.2]))]
       simp; ring_nf,
     q (Θ := fun y => u y - v) (c := pi) (d := 2 * pi / 3 - v) (σ := -1) l
      (by norm_num) (Or.inr rfl) fun y hy => by
       rw [H 2 (by norm_num; exact hy.1) (by norm_num; exact hy.2), abs_of_nonpos (by
         have := AG (x := pi * y + 2 * (pi / 3) - v - pi)
           (by nlinarith [hy.1]) (by nlinarith [hy.2])
         rwa [sin_sub_pi, neg_nonneg] at this)]
       simp only [Nat.cast_ofNat, neg_one_mul, neg_inj]; congr 1; ring]
    rw [show pi * h + -v = 0 by linarith, show pi * 0 + -v = -v by ring, cos_zero, cos_neg,
      show pi * (1 / 3) + -v = pi / 3 - v by ring,
      show pi * (1 / 3) + (pi / 3 - v) = 2 * pi / 3 - v by ring,
      show pi * (2 / 3) + (pi / 3 - v) = pi - v by ring, cos_pi_sub,
      show pi * (2 / 3) + (2 * pi / 3 - v) = (pi / 3 - v) + pi by ring,
      show pi * 1 + (2 * pi / 3 - v) = (2 * pi / 3 - v) + pi by ring,
      Z7, Z7]; field_simp [l.ne']; ring
   have e := Po p
   refine ⟨_, e.1, e.2.1, (j p (by simp [u]) fun y hy => by
    dsimp [u]; nlinarith [r (show (0 : ℝ) < 3 by norm_num) hy]).2.2,
     e.1, e.2.1, _, 0, e.2.2.1, fun v => ?_⟩
   let k := Int.floor (v / (pi / 3))
   have ht : cauchySineWidth u v = cauchySineWidth u (v - k * (pi / 3)) := by
    simpa [AE] using hq.int_mul k (v - k * (pi / 3))
   rw [e.2.2.2.2.1, ht]
   have hj : (k : ℝ) * (pi / 3) ≤ v := (le_div_iff₀ (by positivity)).mp (floor_le _)
   have hk2 : v < ((k : ℝ) + 1) * (pi / 3) := (div_lt_iff₀ (by positivity)).mp (Zp _)
   exact (hr _ ⟨Aq.mpr hj, by linarith⟩).symm
 · let z : ℝ → ℝ := fun x => (4 * pi / 3) * x + (Int.floor (2 * x) : ℝ) * (pi / 3)
   have A : StrictMono z := fun a b hab => by
    have : (Int.floor (2 * a) : ℝ) ≤ Int.floor (2 * b) :=
     Int.cast_le.mpr (Int.floor_mono (by linarith))
    dsimp [z]; nlinarith
   have hh (x) : z (x + 1 / 2) = z x + pi := by
    dsimp [z]; rw [show 2 * (x + 1 / 2) = 2 * x + (1 : ℤ) by push_cast; ring,
      Int.floor_add_intCast]; push_cast; ring
   have C : ∀ (g : ℝ → ℝ), A1 g → (∀ t, g (t + pi) = -g t) →
    (∀ t, |g t| ≤ 1) → (∫ y in 0..1, g (z y)) = 0 := fun g hg ha e => by
    have o := fun a b => Pc (Zv A) hg e a b
    have w := Af (fun y => g (z y)) (1 / 2) (a := 0) (b := 1 / 2)
    norm_num at w; simp only [hh, ha, integral_neg] at w
    linarith [A4 (o 0 (1 / 2)) (o (1 / 2) 1)]
   have p : AL z := ⟨A, fun x => by rw [show x + 1 = x + 1 / 2 + 1 / 2 by ring, hh, hh]; ring,
     C cos AF Z7 Z2,
     C sin As ZB Zy⟩
   have h4 : ∀ v ∈ Icc (-pi / 3) 0, cauchySineWidth z v =
    (3 / (4 * pi)) * (cos v - cos (2 * pi / 3 - v)) :=
    fun v ⟨G, L⟩ => by
     unfold cauchySineWidth; have o := fun a b => Pc (Zv A) (g := fun t => |sin (t - v)|)
      (by fun_prop) (fun _ => by simpa using abs_sin_le_one _) a b
     have w := Af (fun y => |sin (z y - v)|) (1 / 2) (a := 0) (b := 1 / 2); norm_num at w
     rw [← A4 (o 0 (1 / 2)) (o (1 / 2) 1), ← w, A2 fun y _ => show
      |sin (z (y + 1 / 2) - v)| = |sin (z y - v)| by
       rw [hh, show z y + pi - v = (z y - v) + pi by ring, ZB, abs_neg],
       ← two_mul, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul,
       q (Θ := fun y => z y - v) (c := 4 * pi / 3) (d := -v) (σ := 1) (by positivity)
         (by norm_num) (Or.inl rfl) fun y hy => by
           have hf : Int.floor (2 * y) = 0 :=
             floor_eq_iff.mpr ⟨by push_cast; linarith [hy.1], by push_cast; linarith [hy.2]⟩
           simp only [z, hf, Int.cast_zero, zero_mul, add_zero, one_mul]
           rw [AA (AG (by nlinarith [hy.1]) (by nlinarith [hy.2])), sub_eq_add_neg]]
     rw [mul_zero, ZF, cos_neg, show 4 * pi / 3 * (1 / 2) + -v = 2 * pi / 3 - v by ring]
     field_simp [l.ne']
   have U : cauchySineWidth z 0 = 9 / (8 * pi) := by
    rw [h4 0 ⟨by linarith, le_rfl⟩, cos_zero, ZD,
      show 2 * pi / 3 = pi - pi / 3 by ring, cos_pi_sub,
      cos_pi_div_three]; ring
   have X : cauchySineWidth z (-pi / 6) = 3 * sqrt 3 / (4 * pi) := by
    rw [h4 _ ⟨by linarith, by linarith⟩, show (-pi / 6 : ℝ) = -(pi / 6) by ring,
      cos_neg, show 2 * pi / 3 - -(pi / 6) = pi - pi / 6 by ring,
      cos_pi_sub, cos_pi_div_six]; ring
   have hk : 9 / (8 * pi) < 3 * sqrt 3 / (4 * pi) := by
    have : (3 / 2 : ℝ) < sqrt 3 := by
     nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), sqrt_nonneg 3]
    rw [show 3 * sqrt 3 / (4 * pi) = 6 * sqrt 3 / (8 * pi) by ring]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
   obtain ⟨h6, h5, hl⟩ := j p (by simp [z]) fun y hy => by
    dsimp [z]; nlinarith [r (show (0 : ℝ) < 2 by norm_num) hy]
   have e := Po p; set s := fun v => P6 z (P0 z v)
   have ho : signedArcLength s 0 (-pi / 6) = signedArcLength s 0 0 := by
    rw [e.2.2.2.2.2, e.2.2.2.2.2, h6, h5]
   refine ⟨_, e.1, e.2.1, hl, fun f ⟨_, _, hv, n, J, hf⟩ => ?_,
    fun x => {y | ∃ v, signedArcLength s 0 v = x ∧ widthFun _ v = y},
    ⟨e.1, e.2.1, s, 0, e.2.2.1, fun _ => rfl⟩, 0,
    ⟨0, by simp [signedArcLength], by rw [e.2.2.2.2.1, U]⟩,
    ⟨-pi / 6, by simpa [signedArcLength] using ho, by rw [e.2.2.2.2.1, X]⟩, hk⟩
   obtain rfl : hv = s := funext fun v => Pp e.1 (J v).1 (e.2.2.1 v).1 (J v).2 (e.2.2.1 v).2
   have N := Pn e.1 e.2.2.1; have G := hf (-pi / 6); have L := hf 0
   rw [show signedArcLength s n (-pi / 6) = signedArcLength s n 0 by
    linarith [Pj N 0 (-pi / 6) 0 (by linarith), Pj N n (-pi / 6) 0 (by linarith)],
    L, e.2.2.2.2.1, e.2.2.2.2.1, U, X] at G
   linarith
private abbrev AC := IsC2PlusBody
private abbrev Bk := IsC2PlusRollingWidth
private abbrev Bc := IsCircleInvolution
private abbrev B3 := SatisfiesCurvatureInvolutionSystem
private abbrev Bi := IsIsowidthPerturbation
private lemma Q3 {s : ℝ → ℝ} {T S : ℝ} (v : A1 s) (u : ∀ t : ℝ, s (t + T) = s t + S)
 (hT : 0 < T) (j : 0 < S) : Surjective s := by
 have b : ∀ (k : ℤ) (t : ℝ), s (t + (k : ℝ) * T) = s t + (k : ℝ) * S := by
  intro k; induction k using Int.induction_on with
  | zero => intro t; simp
  | succ n ih =>
   intro t; have z : s (t + (n : ℝ) * T) = s t + (n : ℝ) * S := (by simpa using ih t); push_cast
   rw [show t + ((n : ℝ) + 1) * T = (t + (n : ℝ) * T) + T by ring, u, z]; ring
  | pred n ih =>
   intro t; have z : s (t - (n : ℝ) * T) = s t - (n : ℝ) * S := by simpa [sub_eq_add_neg] using ih t
   have h := u (t - ((n : ℝ) + 1) * T)
   rw [show t - ((n : ℝ) + 1) * T + T = t - (n : ℝ) * T by ring, z] at h
   push_cast; rw [show t + (-(n : ℝ) - 1) * T = t - ((n : ℝ) + 1) * T by ring]; linarith
 intro x; obtain ⟨n, l⟩ := exists_nat_gt (|x - s 0| / S)
 have a : |x - s 0| < (n : ℝ) * S := (div_lt_iff₀ j).mp l
 have e : s (0 + (-(n : ℤ) : ℝ) * T) ≤ x := by
  have := b (-(n : ℤ)) 0; push_cast at this ⊢; linarith [(abs_lt.mp a).1]
 have d : x ≤ s (0 + ((n : ℤ) : ℝ) * T) := by
  have := b (n : ℤ) 0; push_cast at this ⊢; linarith [(abs_lt.mp a).2]
 have c : (0 : ℝ) + (-(n : ℤ) : ℝ) * T ≤ 0 + ((n : ℤ) : ℝ) * T := by
  push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
 obtain ⟨t, _, g⟩ := B2 c (Z6 v) ⟨e, d⟩; exact ⟨t, g⟩
private lemma Qk {s : ℝ → ℝ} {T S : ℝ} (d : A1 s)
 (t : StrictMono s) (z : ∀ e : ℝ, s (e + T) = s e + S)
 (B : 0 < T) (A : 0 < S) :
 let v := Q3 d z B A; let u : ℝ → ℝ := surjInv v; (∀ x : ℝ, s (u x) = x) ∧ (∀ e : ℝ, u (s e) = e) ∧
  StrictMono u ∧ A1 u ∧ ∀ x : ℝ, u (x + S) = u x + T := by
 intro v u; have g : ∀ x : ℝ, s (u x) = x := surjInv_eq v
 have C (e : ℝ) : u (s e) = e := t.injective (g (s e)); have l : StrictMono u := fun a b hab => by
  by_contra h
  exact not_le_of_gt hab (by simpa [g] using (Zv t) (le_of_not_gt h))
 have k : A1 u := by
  refine continuous_iff_continuousAt.mpr ?_
  intro x; rw [Metric.continuousAt_iff]; intro c w
  let p : ℝ := min (x - s (u x - c / 2)) (s (u x + c / 2) - x); have j : 0 < c / 2 := Zg w
  have n : s (u x - c / 2) < x := by
   have : s (u x - c / 2) < s (u x) := t (sub_lt_self (u x) j); rwa [g x] at this
  have o : x < s (u x + c / 2) := by
   have : s (u x) < s (u x + c / 2) := t (lt_add_of_pos_right (u x) j); rwa [g x] at this
  refine ⟨p, lt_min (Ao.mpr n) (Ao.mpr o), fun y hy => ?_⟩
  rw [Ar] at hy ⊢; have D : p ≤ x - s (u x - c / 2) := Ap _ _
  have E : p ≤ s (u x + c / 2) - x := At _ _
  have q : s (u x - c / 2) < s (u y) := by rw [g y]; linarith [(abs_lt.mp hy).1]
  have r : s (u y) < s (u x + c / 2) := by rw [g y]; linarith [(abs_lt.mp hy).2]
  have h1 : u x - c / 2 < u y := by by_contra h; exact not_le_of_gt q (Zv t (le_of_not_gt h))
  have h2 : u y < u x + c / 2 := by by_contra h; exact not_le_of_gt r (Zv t (le_of_not_gt h))
  rw [abs_lt]; constructor <;> linarith
 have m (x : ℝ) : u (x + S) = u x + T := t.injective (by rw [g, z, g])
 exact ⟨g, C, l, k, m⟩
private lemma Q8 {s Θ : ℝ → ℝ} {x d : ℝ} (c : ∀ y : ℝ, s (Θ y) = y) (u : Injective Θ)
 (hcont : ContinuousAt Θ x) (b : Aa s d (Θ x)) (a : d ≠ 0) :
 Aa Θ d⁻¹ x := by
 dsimp [Aa] at *; rw [hasDerivAt_iff_tendsto_slope] at b ⊢
 have v : Tendsto Θ (nhdsWithin x {x}ᶜ) (nhdsWithin (Θ x) {Θ x}ᶜ) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨hcont.mono_left nhdsWithin_le_nhds, eventually_of_mem self_mem_nhdsWithin ?_⟩
  intro y e z; exact e (u z)
 have t := (b.comp v).inv₀ a; refine t.congr' (eventually_of_mem self_mem_nhdsWithin fun y e => ?_)
 simp only [comp_apply, slope_def_field, c y, c x, inv_div]
private lemma V5 {s Θ : ℝ → ℝ} (g : ∀ x : ℝ, s (Θ x) = x)
 (b : Injective Θ) (v : A1 Θ) (t : ∀ j : ℝ, 0 < deriv s j) :
 ∀ k : ℕ, ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) s → ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) Θ := by
 intro k; induction k with
 | zero =>
  intro c; have a : ContDiff ℝ 1 s := by simpa using c
  have u (x : ℝ) : Aa Θ (deriv s (Θ x))⁻¹ x := Q8 g b (Z3 v)
   ((a.differentiable one_ne_zero (Θ x)).hasDerivAt) (ne_of_gt (t (Θ x)))
  have z : deriv Θ = fun x => (deriv s (Θ x))⁻¹ := funext fun x => (u x).deriv
  have h : ContDiff ℝ 1 Θ := contDiff_one_iff_deriv.mpr ⟨fun x => (u x).differentiableAt, z ▸
   ((a.continuous_deriv le_rfl).comp v).inv₀ fun x => ne_of_gt (t (Θ x))⟩
  simpa using h
 | succ n ih =>
  intro c; have a : ContDiff ℝ 1 s := c.of_le (by norm_cast; omega)
  have u (x : ℝ) : Aa Θ (deriv s (Θ x))⁻¹ x := Q8 g b (Z3 v)
   ((a.differentiable one_ne_zero (Θ x)).hasDerivAt) (ne_of_gt (t (Θ x)))
  have z : deriv Θ = fun x => (deriv s (Θ x))⁻¹ := funext fun x => (u x).deriv
  have e : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) Θ := ih (c.of_le (by norm_cast; omega))
  have Az : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (deriv s) :=
   (contDiff_succ_iff_deriv.mp (by simpa using c)).2.2
  have d := (contDiff_succ_iff_deriv (n := ((n + 1 : ℕ) : ℕ∞))).mpr
   ⟨fun x => (u x).differentiableAt, by simp, z ▸ (Az.comp e).inv fun x => ne_of_gt (t (Θ x))⟩
  simpa using d
private lemma Q0 {g : ℝ → ℝ} {T : ℝ} (v : Ab g T) : Ab (deriv g) T := by
 intro x; have u : deriv (fun t => g (t + T)) x = deriv g x := by congr 1; ext t; exact v t
 rw [← u, deriv_comp_add_const]
private lemma P7 {h : ℝ → ℝ} (n : ContDiff ℝ 2 h) (b : Ab h (2 * pi)) :
 let v : ℝ → ℝ := fun t => h t + deriv (deriv h) t
 A1 v ∧ Ab v (2 * pi) ∧ (∫ t in 0..2 * pi, v t) = (∫ t in 0..2 * pi, h t) ∧
  (∫ t in 0..2 * pi, v t * cos t) = 0 ∧
  (∫ t in 0..2 * pi, v t * sin t) = 0 := by
 intro v; have m : AR h := (Za n (by norm_num))
 have z : ContDiff ℝ 1 (deriv h) := (contDiff_succ_iff_deriv.mp n).2.2
 have k : AR (deriv h) := z.differentiable one_ne_zero
 have j : A1 (deriv (deriv h)) := z.continuous_deriv le_rfl; have a : A1 v := n.continuous.add j
 have u : Ab (deriv h) (2 * pi) := Q0 b
 have d : Ab v (2 * pi) := fun t => by simp only [v, b t, Q0 u t]
 have c : (∫ t in 0..2 * pi, v t) = ∫ t in 0..2 * pi, h t := by
  rw [A8 (A7 n.continuous) (A7 j), Ah (fun t _ => (k t).hasDerivAt) (A7 j)]
  have l := u 0; rw [ZF] at l; linarith
 have e : (∫ t in 0..2 * pi, v t * cos t) = 0 := by
  let F : ℝ → ℝ := fun t => deriv h t * cos t + h t * sin t
  have o t (_ : t ∈ uIcc 0 (2 * pi)) : Aa F (v t * cos t) t := by
   exact (((k t).hasDerivAt.mul (Ay t)).add
    ((m t).hasDerivAt.mul (Az t))).congr_deriv (by dsimp [v]; ring)
  rw [Ah o (A3)]; dsimp [F]; rw [cos_two_pi, cos_zero, sin_two_pi, sin_zero]
  have l := u 0; rw [ZF] at l; linarith
 have g : (∫ t in 0..2 * pi, v t * sin t) = 0 := by
  let F : ℝ → ℝ := fun t => deriv h t * sin t - h t * cos t
  have o t (_ : t ∈ uIcc 0 (2 * pi)) : Aa F (v t * sin t) t := by
   exact (((k t).hasDerivAt.mul (Az t)).sub
    ((m t).hasDerivAt.mul (Ay t))).congr_deriv (by dsimp [v]; ring)
  rw [Ah o (A3)]; dsimp [F]; rw [cos_two_pi, cos_zero, sin_two_pi, sin_zero]
  have l := b 0; rw [ZF] at l; linarith
 exact ⟨a, d, c, e, g⟩
private lemma Qm {z : ℝ → ℝ} (b : ContDiff ℝ 2 z)
 (h : ∀ a : ℝ, z a + deriv (deriv z) a = 0) (a : ℝ) :
 z a = z 0 * cos a + deriv z 0 * sin a := by
 have e : AR z := (Za b (by norm_num))
 have g : AR (deriv z) := ((contDiff_succ_iff_deriv.mp b).2.2).differentiable one_ne_zero
 let u : ℝ → ℝ := fun t => z t - z 0 * cos t - deriv z 0 * sin t
 let v : ℝ → ℝ := fun t => deriv z t + z 0 * sin t - deriv z 0 * cos t
 have l (t : ℝ) : Aa u (v t) t := by
  exact (((e t).hasDerivAt.sub ((Ay t).const_mul (z 0))).sub
   ((Az t).const_mul (deriv z 0))).congr_deriv (by dsimp [v]; ring)
 have m (t : ℝ) : Aa v (-u t) t := by
  exact (((g t).hasDerivAt.add ((Az t).const_mul (z 0))).sub
   ((Ay t).const_mul (deriv z 0))).congr_deriv
   (by dsimp [u]; linarith [h t])
 let E : ℝ → ℝ := fun t => u t ^ 2 + v t ^ 2; have k : ∀ t : ℝ, HasDerivAt E 0 t := fun t => by
  exact (((l t).pow 2).add ((m t).pow 2)).congr_deriv (by ring)
 have d : E a = E 0 := is_const_of_deriv_eq_zero (fun t => (k t).differentiableAt)
  (fun t => (k t).deriv) a 0
 have c : E 0 = 0 := (by simp [E, u, v]); rw [c] at d
 have j : u a = 0 := (by nlinarith [Ag (u a), Ag (v a)]); dsimp [u] at j; linarith
private lemma Qi {h : ℝ → ℝ} (v : A1 h) (k : ∀ u : ℝ, h (u + pi) = -h u)
 (F : (∫ u in 0..pi, h u * cos u) = 0)
 (hs : (∫ u in 0..pi, h u * sin u) = 0) :
 ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ (∀ u : ℝ, g (u + pi) = -g u) ∧ Ab g (2 * pi) ∧
  ∀ u : ℝ, g u + deriv (deriv g) u = h u := by
 let y : ℝ → ℝ := fun u => ∫ t in 0..u, h t * cos t
 let A : ℝ → ℝ := fun u => ∫ t in 0..u, h t * sin t
 have B (u : ℝ) : Aa y (h u * cos u) u := AD ((A7 (v.mul AF)))
  ((v.mul AF).stronglyMeasurableAtFilter _ _)
  (v.mul AF).continuousAt
 have C (u : ℝ) : Aa A (h u * sin u) u := AD ((A7 (v.mul As)))
  ((v.mul As).stronglyMeasurableAtFilter _ _)
  (v.mul As).continuousAt
 let g : ℝ → ℝ := fun u => sin u * y u - cos u * A u
 let s : ℝ → ℝ := fun u => cos u * y u + sin u * A u; let w : ℝ → ℝ := fun u => h u - g u
 have D (u : ℝ) : Aa g (s u) u := by
  exact (((Az u).mul (B u)).sub ((Ay u).mul (C u))).congr_deriv (by dsimp [s]; ring)
 have E (u : ℝ) : Aa s (w u) u := by
  exact (((Ay u).mul (B u)).add ((Az u).mul (C u))).congr_deriv
   (by dsimp [w, g]; linear_combination h u * (B4 u))
 have l : deriv g = s := funext fun u => (D u).deriv
 have m : deriv s = w := funext fun u => (E u).deriv
 have e : AR g := fun u => (D u).differentiableAt
 have j : AR s := fun u => (E u).differentiableAt
 have q : ContDiff ℝ 1 s := contDiff_one_iff_deriv.mpr ⟨j, m ▸ v.sub e.continuous⟩
 have x : ContDiff ℝ 2 g :=
  (contDiff_succ_iff_deriv (n := 1)).mpr ⟨e, by simp, l ▸ q⟩
 have o (u : ℝ) : y (u + pi) = y u := by
  have c := (A4 (f := fun t => h t * cos t) ((v.mul AF).intervalIntegrable 0 pi)
   ((v.mul AF).intervalIntegrable pi (u + pi))).symm
  dsimp [y]; rw [c, F, zero_add]; have d := Af (fun t => h t * cos t) pi (a := 0) (b := u)
  rw [ZF] at d; rw [← d]; refine A2 fun t _ => ?_
  rw [k t, Z7]; ring
 have p (u : ℝ) : A (u + pi) = A u := by
  have c := (A4 (f := fun t => h t * sin t) ((v.mul As).intervalIntegrable 0 pi)
   ((v.mul As).intervalIntegrable pi (u + pi))).symm
  dsimp [A]; rw [c, hs, zero_add]; have d := Af (fun t => h t * sin t) pi (a := 0) (b := u)
  rw [ZF] at d; rw [← d]; refine A2 fun t _ => ?_
  rw [k t, ZB]; ring
 have z (u : ℝ) : g (u + pi) = -g u := by dsimp [g]; rw [o u, p u, ZB, Z7]; ring
 have r : Ab g (2 * pi) := fun u => by
  calc g (u + 2 * pi) = g ((u + pi) + pi) := by congr 1; ring
    _ = -g (u + pi) := z _
    _ = g u := by rw [z, neg_neg]
 refine ⟨g, x, z, r, fun u => ?_⟩
 rw [l, m]; ring
private noncomputable def P1 (h : ℝ → ℝ) (t : ℝ) : Plane := h t • unitNormal t + deriv h t • uT t
private lemma Q9 {h : ℝ → ℝ} (b : ContDiff ℝ 2 h) (u : ℝ) : Aa (fun t => P1 h t 0)
 (-sin u * (h u + deriv (deriv h) u)) u ∧
 Aa (fun t => P1 h t 1) (cos u * (h u + deriv (deriv h) u)) u := by
 have z : Aa h (deriv h u) u := ((Za b (by norm_num)) u).hasDerivAt
 have a : Aa (deriv h) (deriv (deriv h) u) u :=
  (((contDiff_succ_iff_deriv.mp b).2.2).differentiable one_ne_zero u).hasDerivAt
 refine ⟨?_, ?_⟩
 · have v : (fun t => P1 h t 0) = fun t => h t * cos t - deriv h t * sin t :=
  funext fun t => by simp [P1, unitNormal, unitTangent, planePoint]; ring
   rw [v]; have := (z.mul (Ay u)).sub (a.mul (Az u)); exact (Ze this) (by ring)
 · have v : (fun t => P1 h t 1) = fun t => h t * sin t + deriv h t * cos t :=
  funext fun t => by simp [P1, unitNormal, unitTangent, planePoint]
   rw [v]; have := (z.mul (Az u)).add (a.mul (Ay u)); exact (Ze this) (by ring)
private lemma W2 {K : SP} (z : AW K) (v : Plane) : AW ((fun p : Plane => p + v) '' K) := by
 refine ⟨z.1.image (continuous_id.add Z4),
  fun x ⟨x', hx', hxe⟩ y ⟨y', hy', hye⟩ a b c d u => ⟨a • x' + b • y', z.2.1 hx' hy' c d u, by
   rw [← hxe, ← hye, smul_add, smul_add, add_add_add_comm, ← add_smul, u, one_smul]⟩,
  ?_, ?_⟩
 · obtain ⟨p, m⟩ := z.2.2.1; obtain ⟨r, e, t⟩ := Metric.isOpen_iff.mp isOpen_interior p m
   refine ⟨p + v, mem_interior_iff_mem_nhds.mpr (mem_nhds_iff.mpr ⟨r, e, fun q hq => ?_⟩)⟩
   refine ⟨q - v, AI (t ?_), AE q v⟩
   rw [mem_ball, Am] at hq ⊢; convert hq using 2; abel
 · intro x n y o l a b c d u; rcases n with ⟨x', hx', rfl⟩; rcases o with ⟨y', hy', rfl⟩
   have k : x' ≠ y' := fun h => l (by rw [h])
   have j := z.2.2.2 hx' hy' k c d u; obtain ⟨r, e, t⟩ := Metric.isOpen_iff.mp isOpen_interior _ j
   refine mem_interior_iff_mem_nhds.mpr (mem_nhds_iff.mpr ⟨r, e, fun q hq => ?_⟩)
   refine ⟨q - v, AI (t ?_), AE q v⟩
   rw [mem_ball, Am] at hq ⊢
   have g : q - v - (a • x' + b • y') = q - (a • (x' + v) + b • (y' + v)) := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, u, one_smul]; abel
   rwa [g]
private lemma V6 (h : ℝ → ℝ) (v : Plane) : Aj (fun t => h t + inner ℝ v (unitNormal t)) =
 (fun p : Plane => p + v) '' Aj h := by
 ext p; simp only [bodyFromSupport, Set.mem_image]; constructor
 · intro u; refine ⟨p - v, fun t => ?_, AE p v⟩
   rw [Zl]; linarith [u t]
 · rintro ⟨q, hq, rfl⟩ t; rw [Zh]; linarith [hq t]
private lemma Qh {K : SP} (j : IsCompact K) (a : Convex ℝ K) (c : K.Nonempty) :
 K = Aj (supportFun K) := by
 ext p; refine ⟨fun k z => P5 j k z, fun k => ?_⟩
 by_contra hpK
 obtain ⟨f, u, w, x⟩ := geometric_hahn_banach_closed_point a j.isClosed hpK
 let v : Plane := Ax (f (Ax 1 0)) (f (Ax 0 1))
 have t : ∀ q : Plane, f q = inner ℝ q v := fun q => by
  have l : q = q 0 • Ax 1 0 + q 1 • Ax 0 1 := Pk (by simp [planePoint]) (by simp [planePoint])
  conv_lhs => rw [l]
  rw [map_add, map_smul, map_smul, Pd]; simp [v, planePoint]
 have d : v ≠ 0 := by
  intro r; obtain ⟨q, l⟩ := c; have h := w q l; rw [t q, r, inner_zero_right] at h
  rw [t p, r, inner_zero_right] at x; linarith
 have e : 0 < ‖v‖ := norm_pos_iff.mpr d; let z : ℝ := Complex.arg ⟨v 0, v 1⟩
 have m : (⟨v 0, v 1⟩ : ℂ) ≠ 0 := fun s => d (Pk
  (by simpa using congrArg Complex.re s) (by simpa using congrArg Complex.im s))
 have b : ‖(⟨v 0, v 1⟩ : ℂ)‖ = ‖v‖ := by
  have A : ‖(⟨v 0, v 1⟩ : ℂ)‖ ^ 2 = ‖v‖ ^ 2 := by
   rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Pm]; dsimp only; ring
  nlinarith [AB (⟨v 0, v 1⟩ : ℂ), AB v]
 have g : v = ‖v‖ • unitNormal z := Pk (by
  simp only [z, unitNormal, P3, PiLp.smul_apply, smul_eq_mul, Complex.cos_arg m, b]
  exact (mul_div_cancel₀ _ e.ne').symm)
  (by
   simp only [z, unitNormal, P2, PiLp.smul_apply, smul_eq_mul, Complex.sin_arg, b]
   exact (mul_div_cancel₀ _ e.ne').symm)
 obtain ⟨q, n, o⟩ := Pe j c z; have h : inner ℝ q v < u := by rw [← t q]; exact w q n
 have y : u < inner ℝ p v := by rw [← t p]; exact x
 rw [g, Zk, o] at h; rw [g, Zk] at y; nlinarith [k z]
private lemma Pf {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hw : Ab h (2 * pi))
 (K : ∀ v : ℝ, 0 < h v + deriv (deriv h) v)
 (h3 : (∫ v in 0..2 * pi, (h v + deriv (deriv h) v)) = 1) :
 let J : ℝ → ℝ := fun v => h v + deriv (deriv h) v; let s : ℝ → ℝ := fun v => ∫ t in 0..v, J t
 ∃ z : ℝ → ℝ, AX z ∧ ContDiff ℝ 1 z ∧ (∀ x : ℝ, s (z x) = x) ∧ (∀ v : ℝ, z (s v) = v) ∧
  (∀ x : ℝ, deriv z x = 1 / J (z x)) ∧
  (∀ v : ℝ, P1 h v = P1 h 0 + P6 z (s v)) ∧
  AC (Aj h) ∧ IsSmoothBoundary (Aj h) ∧
  supportFun (Aj h) = h ∧
  AS (Aj h) (P1 h) ∧
  (∀ d v : ℝ, signedArcLength (P1 h) d v = s v - s d) := by
 intro J s; obtain ⟨a0, h8, _, h7, h9⟩ := P7 hh hw; have j (v : ℝ) : Aa s (J v) v := AD (A7 a0)
  (a0.stronglyMeasurableAtFilter _ _) (Z3 a0)
 have U : ContDiff ℝ 1 s := contDiff_one_iff_deriv.mpr
  ⟨fun v => (j v).differentiableAt, (funext fun v => (j v).deriv) ▸ a0⟩
 have B : StrictMono s := strictMono_of_deriv_pos fun v => by rw [(j v).deriv]; exact K v
 have L (v : ℝ) : s (v + 2 * pi) = s v + 1 := by
  dsimp [s]; have hc := (A4 (Zm a0 (0 : ℝ) (2 * pi)) (Zm a0 (2 * pi) (v + 2 * pi))).symm
  rw [hc, h3, add_comm 1]; congr 1
  have hp := Af J (2 * pi) (a := 0) (b := v); rw [ZF] at hp; rw [← hp]; exact A2 fun t _ => h8 t
 have ht := Qk U.continuous B L Au Z0
 let z : ℝ → ℝ := surjInv (Q3 U.continuous L Au Z0); rcases ht with ⟨hr, hl, q, c, C⟩
 have w (x : ℝ) : Aa z (J (z x))⁻¹ x := Q8 hr q.injective (Z3 c) (j (z x)) (ne_of_gt (K (z x)))
 have hd : ContDiff ℝ 1 z := contDiff_one_iff_deriv.mpr ⟨fun x => (w x).differentiableAt,
  (funext fun x => (w x).deriv) ▸ (a0.comp c).inv₀ fun x => ne_of_gt (K (z x))⟩
 have hf : s 0 = 0 := integral_same; have T : s (2 * pi) = 1 := by simpa [s] using h3
 have A : ∀ g : ℝ → ℝ, A1 g → (∫ x in 0..1, g (z x)) = ∫ v in 0..2 * pi, g v * J v := by
  intro g hg; have E := integral_comp_mul_deriv (a := (0 : ℝ)) (b := 2 * pi)
   (f := s) (f' := J) (g := fun x => g (z x)) (fun v _ => j v) (Z6 a0)
   (hg.comp c)
  rw [hf, T] at E; rw [← E]
  exact A2 fun v _ => by dsimp [comp_apply]; rw [show z (s v) = v from hl v]
 have S : (∫ x in 0..1, cos (z x)) = 0 := by rw [A cos AF]; simpa [mul_comm] using h7
 have X : (∫ x in 0..1, sin (z x)) = 0 := by rw [A sin As]; simpa [mul_comm] using h9
 have h5 : AX z := ⟨c, q, C, S, X⟩; have o : AL z := ⟨q, C, S, X⟩
 have k : ∀ v : ℝ, P1 h v = P1 h 0 + P6 z (s v) := by
  intro v; have M := integral_comp_mul_deriv (a := (0 : ℝ)) (b := v)
   (f := s) (f' := J) (g := fun x => -sin (z x)) (fun t _ => j t)
   (Z6 a0) (As.comp c).neg
  have N := integral_comp_mul_deriv (a := (0 : ℝ)) (b := v)
   (f := s) (f' := J) (g := fun x => cos (z x)) (fun t _ => j t)
   (Z6 a0) (AF.comp c)
  rw [hf] at M N; have hA : ∀ t ∈ uIcc (0 : ℝ) v, Aa (fun u => P1 h u 0) (-sin t * J t) t :=
   fun t _ => (Q9 hh t).1
  have hB : ∀ t ∈ uIcc (0 : ℝ) v, Aa (fun u => P1 h u 1) (cos t * J t) t :=
   fun t _ => (Q9 hh t).2
  have hi0 := Ah hA (A3); have hi1 := Ah hB (A3); refine Pk ?_ ?_
  · simp only [PiLp.add_apply, P6, P3]
    have hC : (∫ x in 0..s v, -sin (z x)) = ∫ t in 0..v, -sin t * J t :=
     M.symm.trans (A2 fun t _ => by
      dsimp [comp_apply]; rw [show z (s t) = t from hl t])
    linarith
  · simp only [PiLp.add_apply, P6, P2]
    have hC : (∫ x in 0..s v, cos (z x)) = ∫ t in 0..v, cos t * J t :=
     N.symm.trans (A2 fun t _ => by
      dsimp [comp_apply]; rw [show z (s t) = t from hl t])
    linarith
 have e (v : ℝ) : P0 z v = s v := by
  have he := ((Px o).2.2.2.2.2 v (P0 z v)).mp rfl; have hu : AT z (P0 z v) = z (P0 z v) := by
   have O := Q6 o (P0 z v); refine Zo O.1 (le_of_forall_pos_lt_add fun ε hi => ?_)
   obtain ⟨δ, hH, R⟩ := Metric.continuousAt_iff.mp (Z3 c) ε hi
   have hD : z (P0 z v) - ε < z (P0 z v - δ / 2) := by
    have := R (show dist (P0 z v - δ / 2) (P0 z v) < δ by
     rw [Ar, sub_right_comm, sub_self, zero_sub, abs_neg, An (by linarith)]
     linarith)
    rw [Ar] at this; linarith [(abs_lt.mp this).1]
   linarith [O.2.2.1 _ (show P0 z v - δ / 2 < P0 z v by linarith)]
  have hx : AU z (P0 z v) = z (P0 z v) := by
   have O := Q6 o (P0 z v); refine Zo (le_of_forall_pos_lt_add fun ε hi => ?_) O.2.1
   obtain ⟨δ, hH, R⟩ := Metric.continuousAt_iff.mp (Z3 c) ε hi
   have hD : z (P0 z v + δ / 2) < z (P0 z v) + ε := by
    have := R (show dist (P0 z v + δ / 2) (P0 z v) < δ by
     rw [Ar, AO, An (by linarith)]; linarith)
    rw [Ar] at this; linarith [(abs_lt.mp this).2]
   linarith [O.2.2.2.1 (P0 z v + δ / 2) (by linarith)]
  rw [hu, hx] at he; have hn : z (P0 z v) = v := Zo he.1 he.2
  exact (hr (P0 z v)).symm.trans (congrArg s hn)
 obtain ⟨hb, hz, D, hy, _, h6⟩ := Po o
 let h0 : ℝ → ℝ := fun v => inner ℝ (P6 z (P0 z v)) (unitNormal v); let v0 : Plane := P1 h 0
 have H (v : ℝ) : h v = h0 v + inner ℝ v0 (unitNormal v) := by
  have E : inner ℝ (P1 h v) (unitNormal v) = h v := by rw [P1, Zh, Zi, Zi, Pq, Pb]; simp
  rw [← E, k v, Zh]; simp only [h0, e v, v0]; ring
 have F : Aj h = (fun p : Plane => p + v0) '' Aj h0 := by
   rw [show h = fun v => h0 v + inner ℝ v0 (unitNormal v) from funext H]; exact V6 h0 v0
 have m : AW (Aj h) := by rw [F]; exact W2 hb v0
 have l : AS (Aj h) (P1 h) := fun v => by
   refine ⟨?_, ?_⟩
   · rw [F]; exact ⟨P6 z (P0 z v), (D v).1,
       by rw [e v, k v, add_comm]⟩
   · have E : inner ℝ (P1 h v) (unitNormal v) = h v := by
       rw [P1, inner_add_left, inner_smul_left, inner_smul_left, Pq, Pb]; simp
     rw [E]; refine (le_antisymm ?_ ?_).symm
     · obtain ⟨p, hF, hG⟩ := Pe m.1 (m.2.2.1.mono AI) v
       have ha : inner ℝ p (unitNormal v) ≤ h v := hF v; exact hG ▸ ha
     · have hv : P1 h v ∈ Aj h := by
         rw [F]; exact ⟨P6 z (P0 z v), (D v).1,
           by rw [e v, k v, add_comm]⟩
       exact E ▸ P5 m.1 hv v
 have G : supportFun (Aj h) = h := funext fun v => by
  have E := (l v).2; have h2 : inner ℝ (P1 h v) (unitNormal v) = h v := by
   rw [P1, Zh, Zi, Zi, Pq, Pb]; simp
  linarith
 have r : ∀ a b : ℝ, eVariationOn (P1 h) (Icc a b) =
  eVariationOn (fun v => P6 z (P0 z v)) (Icc a b) := by
  intro a b; simp only [eVariationOn]; congr 1; ext ⟨n, f, _, _⟩; refine sum_congr rfl fun i _ => ?_
  simp only [edist_dist, Am]; rw [k (f (i + 1)), k (f i), e, e, add_sub_add_left_eq_sub]
 have y (v : ℝ) : signedArcLength (P1 h) 0 v = s v := by
  have E := h6 v; rw [e v, e 0, hf, ZD] at E; by_cases hq : (0 : ℝ) ≤ v
  · simp only [signedArcLength, if_pos hq, r] at E ⊢; exact E
  · simp only [signedArcLength, if_neg hq, r] at E ⊢; exact E
 have h4 : ∀ d v : ℝ, signedArcLength (P1 h) d v = s v - s d := by
  intro d v; have ho : ∀ a b : ℝ, BoundedVariationOn (P1 h) (Icc a b) := Pn m l
  rcases le_or_gt d v with ha | hgt
  · have hs := Pj ho 0 d v ha; rw [y v, y d] at hs; simp only [signedArcLength, if_pos ha]; linarith
  · have hs := Pj ho 0 v d hgt.le
    rw [y v, y d] at hs; simp only [signedArcLength, if_neg (not_le.mpr hgt)]; linarith
 have hm : Ba (Aj h) := by
  refine ⟨P1 h, l, ?_⟩
  have E : (eVariationOn (P1 h) (Icc 0 (2 * pi))).toReal = 1 := by
   have := y (2 * pi); simp only [signedArcLength, if_pos Au.le, T] at this; exact this
  have hE : eVariationOn (P1 h) (Icc 0 (2 * pi)) ≠ ⊤ := Pn m l 0 (2 * pi)
  rw [← ofReal_toReal hE, E, ofReal_one]
 have hk : IsSmoothBoundary (Aj h) := by
  rw [smoothBoundary_iff_strictMono_arcLength m l 0]; simpa [funext y] using B
 have hj : AC (Aj h) := ⟨m, hm, (by rwa [G]), fun v => by simpa [G] using K v⟩
 exact ⟨z, h5, hd, hr, hl, fun x => by rw [(w x).deriv, one_div], k, hj, hk, G, l, h4⟩
private lemma Qr {h : ℝ → ℝ} {c : ℝ} (z : ContDiff ℝ 2 h) : ContDiff ℝ 2 (fun u => c * h u) ∧
 (∀ u : ℝ, deriv (fun t => c * h t) u = c * deriv h u) ∧
 ∀ u : ℝ, deriv (deriv (fun t => c * h t)) u = c * deriv (deriv h) u := by
 have v : ∀ u : ℝ, deriv (fun t => c * h t) u = c * deriv h u := fun u =>
  (((Za z (by norm_num)) u).hasDerivAt.const_mul c).deriv
 have b : AR (deriv h) := ((contDiff_succ_iff_deriv.mp z).2.2).differentiable one_ne_zero
 have a (u : ℝ) : deriv (deriv (fun t => c * h t)) u = c * deriv (deriv h) u := by
  rw [funext v]; exact ((b u).hasDerivAt.const_mul c).deriv
 exact ⟨contDiff_const.mul z, v, a⟩
private lemma Pl {K : SP} (X : AC K) :
 let h : ℝ → ℝ := supportFun K; let k : ℝ → ℝ := fun u => h u + deriv (deriv h) u
 K = Aj h ∧ IsSmoothBoundary K ∧ (∫ u in 0..2 * pi, k u) = 1 ∧ AS K (P1 h) ∧
  ∀ a u : ℝ, signedArcLength (P1 h) a u = ∫ t in a..u, k t := by
 intro h k; rcases X with ⟨hK_sc, hK_up, hh, hpos⟩
 have l : Ab h (2 * pi) := P9 K; obtain ⟨v, _, _, _, _⟩ := P7 hh l
 let L : ℝ := ∫ u in 0..2 * pi, k u; have z : 0 < L := by
  have g : (∫ u in 0..pi, k u) > 0 := by
   obtain ⟨m, hm, w⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr A5.le) (Z6 v)
   have hmp : 0 < k m := hpos m
   have J : (∫ _ in 0..pi, k m) ≤ ∫ u in 0..pi, k u := A6 A5.le Ai (A7 v) fun u R => w R
   simp only [Ad, sub_zero] at J; nlinarith [A5]
  have h2 : 0 ≤ ∫ u in pi..2 * pi, k u := Ak (by linarith [pi_pos]) fun u _ => (hpos u).le
  have hsp := (A4 (Zm v (0 : ℝ) pi) (Zm v pi (2 * pi))).symm; dsimp [L]; linarith
 let g : ℝ → ℝ := fun u => L⁻¹ * h u; obtain ⟨M, F, G⟩ := Qr hh
 have r : Ab g (2 * pi) := fun u => by simp [g, l u]
 have o (u : ℝ) : g u + deriv (deriv g) u = L⁻¹ * k u := by dsimp [g, k]; rw [G u]; ring
 have s (u : ℝ) : 0 < g u + deriv (deriv g) u := by rw [o u]; exact Zu (inv_pos.mpr z) (hpos u)
 have d : (∫ u in 0..2 * pi, (g u + deriv (deriv g) u)) = 1 := by
  rw [A2 fun u _ => o u, A0]; exact inv_mul_cancel₀ z.ne'
 obtain ⟨_, _, _, _, _, _, _, C, _, _, p, A⟩ := Pf M r s d
 have j : K = Aj h := Qh hK_sc.1 hK_sc.2.1 (hK_sc.2.2.1.mono AI)
 have b (u : ℝ) : P1 h u = L • P1 g u := by
  dsimp [P1, g]
  rw [show deriv (fun t => L⁻¹ * h t) u = L⁻¹ * deriv h u from F u, smul_add, smul_smul, smul_smul,
   ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ z.ne',
   one_mul, one_mul]
 have c : AS K (P1 h) := fun u => by
  refine ⟨?_, ?_⟩
  · rw [j]; intro D; rw [b u, inner_smul_left, conj_trivial]
    have N : inner ℝ (P1 g u) (unitNormal D) ≤ L⁻¹ * h D := (p u).1 D; have B := Ae N z.le
    rwa [← mul_assoc, mul_inv_cancel₀ z.ne', one_mul] at B
  · rw [P1, Zh, Zi, Zi, Pq, Pb]; simp [h]
 have e : (eVariationOn (P1 h) (Icc 0 (2 * pi))).toReal = L := by
  have H : eVariationOn (P1 h) (Icc 0 (2 * pi)) =
   ofReal L * eVariationOn (P1 g) (Icc 0 (2 * pi)) := by
   unfold eVariationOn; rw [ENNReal.mul_iSup]; congr 1; ext ⟨n, f, _, _⟩
   rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
   simp only [edist_dist, Am, b, ← smul_sub, norm_smul, AK, An z, ← ofReal_mul z.le]
  have O : (eVariationOn (P1 g) (Icc 0 (2 * pi))).toReal = 1 := by
   have U := A 0 (2 * pi); rw [signedArcLength, if_pos Au.le] at U
   rw [U]; simpa only [integral_same, sub_zero] using d
  rw [H, toReal_mul, toReal_ofReal z.le, O, Zr]
 rcases hK_up with ⟨S, x, hvu⟩
 have q : S = P1 h := funext fun u => Pp hK_sc (x u).1 (c u).1 (x u).2 (c u).2
 have y : L = 1 := by rw [← e, ← q, hvu, toReal_one]
 obtain ⟨_, _, _, _, _, _, _, _, T, _, _, E⟩ := Pf hh l hpos y
 refine ⟨j, (by rwa [j]), y, c, fun a u => ?_⟩
 rw [E a u]; have := A4 (Zm v 0 a) (Zm v a u)
 dsimp only at *; linarith
private lemma Y0 {h : ℝ → ℝ} (o : ContDiff ℝ 2 h) (d : Ab h (2 * pi))
 (n : ∀ z : ℝ, 0 < h z + deriv (deriv h) z)
 (m : (∫ z in 0..2 * pi, (h z + deriv (deriv h) z)) = 1) (u : ℝ) :
 let t : ℝ → ℝ := fun v => h (v + u)
 ContDiff ℝ 2 t ∧ Ab t (2 * pi) ∧ (∀ v : ℝ, deriv (deriv t) v = deriv (deriv h) (v + u)) ∧
  (∀ v : ℝ, 0 < t v + deriv (deriv t) v) ∧
  (∫ v in 0..2 * pi, (t v + deriv (deriv t) v)) = 1 := by
 intro t; have l : ContDiff ℝ 2 t := o.comp (contDiff_id.add Z9)
 have e : Ab t (2 * pi) := fun v => by
  simp only [t]; rw [show v + 2 * pi + u = (v + u) + 2 * pi by ring, d]
 have p : deriv t = fun v => deriv h (v + u) := funext fun v => deriv_comp_add_const h u v
 have k (v : ℝ) : deriv (deriv t) v = deriv (deriv h) (v + u) := by
  rw [p]; exact deriv_comp_add_const (deriv h) u v
 have g (v : ℝ) : 0 < t v + deriv (deriv t) v := by simp only [t, k v]; exact n (v + u)
 have j : Ab (fun z => h z + deriv (deriv h) z) (2 * pi) := (P7 o d).2.1
 have c : (∫ v in 0..2 * pi, (t v + deriv (deriv t) v)) = 1 := by
  have q : (fun v => t v + deriv (deriv t) v) =
   fun v => (fun z => h z + deriv (deriv h) z) (v + u) := funext fun v => by
   simp only [t, k v]
  rw [q, Af (fun z => h z + deriv (deriv h) z) u, ZF]
  rw [add_comm (2 * pi) u, P4 j (fun a b => (P7 o d).1.intervalIntegrable a b) u, m]
 exact ⟨l, e, k, g, c⟩
private lemma Pr {K : SP} {f : ℝ → ℝ} (hK : AC K) (hf : AH K f) : ∃ (v : ℝ) (Θ e q : ℝ → ℝ),
  let h : ℝ → ℝ := supportFun K; let n : ℝ → ℝ := fun c => h c + deriv (deriv h) c
  let s : ℝ → ℝ := fun c => ∫ t in v..c, n t
  AX Θ ∧ ContDiff ℝ 1 Θ ∧ Θ 0 = v ∧ (∀ x : ℝ, s (Θ x) = x) ∧ (∀ c : ℝ, Θ (s c) = c) ∧
   (∀ x : ℝ, deriv Θ x = e x) ∧ (∀ x : ℝ, e x = 1 / n (Θ x)) ∧
   (∀ x : ℝ, q x = s (Θ x + pi)) ∧ (∀ x : ℝ, Θ (q x) = Θ x + pi) ∧
   (∀ x : ℝ, f x = widthFun K (Θ x)) ∧ (∀ c : ℝ, f (s c) = widthFun K c) ∧
   (∀ x : ℝ, deriv f x / e x = deriv (widthFun K) (Θ x)) ∧
   B3 f e q := by
 obtain ⟨_, _, hA, U, hL⟩ := Pl hK; rcases hf with ⟨hK_sc, _, _, hF, v, X, hf_eq⟩
 have hq : hF = P1 (supportFun K) := funext fun c => Pp hK_sc (X c).1 (U c).1 (X c).2 (U c).2
 let h : ℝ → ℝ := supportFun K; let n : ℝ → ℝ := fun c => h c + deriv (deriv h) c
 let s : ℝ → ℝ := fun c => ∫ t in v..c, n t
 have hG (c : ℝ) : f (s c) = widthFun K c := by have := hf_eq c; rwa [hq, hL v c] at this
 have hh : ContDiff ℝ 2 h := hK.2.2.1; have hs : Ab h (2 * pi) := P9 K
 have r : ∀ c : ℝ, 0 < n c := hK.2.2.2; obtain ⟨i, hj, _, _, _⟩ := P7 hh hs
 obtain ⟨hx, h6, F, h7, h3⟩ := Y0 hh hs r hA v
 obtain ⟨L, z, T, hE, hD, h9, _, _, _, _, _, _⟩ := Pf hx h6 h7 h3; let Θ : ℝ → ℝ := fun x => L x + v
 have C : ∀ φ : ℝ, (∫ t in 0..φ, (h (t + v) + deriv (deriv h) (t + v))) = s (φ + v) := fun φ => by
  dsimp [s, n]; have hc := Af n v (a := 0) (b := φ); rwa [zero_add] at hc
 have l (x : ℝ) : s (Θ x) = x := by have := hE x; simp only [F] at this; rwa [C (L x)] at this
 have p (c : ℝ) : Θ (s c) = c := by
  have := hD (c - v); simp only [F] at this; rw [C (c - v), AE] at this; simp only [Θ, this, AE]
 have h4 : Θ 0 = v := by have hQ : s v = 0 := integral_same; rw [← hQ, p]
 have h5 : (∫ x in 0..1, cos (Θ x)) = 0 := by
  have hu : (fun x => cos (Θ x)) = fun x => cos (L x) * cos v - sin (L x) * sin v :=
   funext fun x => cos_add (L x) v
  rw [hu, A9 (f := fun x => cos (L x) * cos v) (g := fun x => sin (L x) * sin v)
   ((A7 ((AF.comp z.1).mul Z4)))
   ((A7 ((As.comp z.1).mul Z4))),
   Ac, Ac,
   z.2.2.2.1, z.2.2.2.2]
  ring
 have h8 : (∫ x in 0..1, sin (Θ x)) = 0 := by
  have hu : (fun x => sin (Θ x)) = fun x => sin (L x) * cos v + cos (L x) * sin v :=
   funext fun x => sin_add (L x) v
  rw [hu, A8 (f := fun x => sin (L x) * cos v) (g := fun x => cos (L x) * sin v)
   ((A7 ((As.comp z.1).mul Z4)))
   ((A7 ((AF.comp z.1).mul Z4))),
   Ac, Ac,
   z.2.2.2.1, z.2.2.2.2]
  ring
 have j : AX Θ := ⟨z.1.add Z4, fun a b hab => by dsimp [Θ]; linarith [z.2.1 hab],
     fun x => by dsimp [Θ]; rw [z.2.2.1]; ring, h5, h8⟩
 have d : ContDiff ℝ 1 Θ := T.add Z9; let e : ℝ → ℝ := fun x => 1 / n (Θ x)
 have k (x : ℝ) : deriv Θ x = e x := by
  have hd : Aa Θ (deriv L x) x := by
   exact ((T.differentiable one_ne_zero x).hasDerivAt).add_const v
  rw [hd.deriv, h9 x]; simp only [F, Θ, e, n]
 have o (c : ℝ) : HasDerivAt s (n c) c := AD (A7 i) (i.stronglyMeasurableAtFilter _ _) (Z3 i)
 have hz : ContDiff ℝ 1 s := contDiff_one_iff_deriv.mpr
  ⟨fun c => (o c).differentiableAt, (funext fun c => (o c).deriv) ▸ i⟩
 have H : StrictMono s := strictMono_of_deriv_pos fun c => by rw [(o c).deriv]; exact r c
 have S (c : ℝ) : s (c + 2 * pi) = s c + 1 := by
  have := j.2.2.1 (s c); rw [p c] at this; have h2 := congrArg s this; rw [l] at h2; exact h2.symm
 let q : ℝ → ℝ := fun x => s (Θ x + pi); have w (x : ℝ) : Θ (q x) = Θ x + pi := p (Θ x + pi)
 have hr : ContDiff ℝ 1 q := hz.comp (d.add Z9); have J (x : ℝ) : x < q x ∧ q x < x + 1 := by
  constructor
  · conv_lhs => rw [← l x]
    exact H (by linarith [A5])
  · have he : x + 1 = s (Θ x + 2 * pi) := (by rw [S, l]); rw [he]; exact H (by linarith [A5])
 have hk (x : ℝ) : q (q x) = x + 1 := by
  dsimp [q]; rw [w x, show Θ x + pi + pi = Θ x + 2 * pi by ring, S, l]
 have m (x : ℝ) : 0 < e x := one_div_pos.mpr (r (Θ x))
 have D : A1 e := continuous_const.div (i.comp j.1) fun x => (r (Θ x)).ne'
 have hg : Ab e 1 := fun x => by simp only [e, n, j.2.2.1 x]; exact congrArg (1 / ·) (hj (Θ x))
 have B (x : ℝ) : deriv q x = e x / e (q x) := by
  have G : Aa (fun y => Θ y + pi) (e x) x := by
   rw [← k x]; exact ((d.differentiable one_ne_zero x).hasDerivAt).add_const pi
  have hd : Aa q (n (Θ x + pi) * e x) x := (o (Θ x + pi)).comp (h := fun y => Θ y + pi) x G
  rw [hd.deriv, show e (q x) = 1 / n (Θ x + pi) by simp [e, w x]]
  have hp : n (Θ x + pi) ≠ 0 := (r _).ne'; field_simp [hp]
 have hl (x : ℝ) : 0 < deriv q x := by rw [B x]; exact Zc (m x) (m (q x))
 have hR : widthFun K = fun c => h c + h (c + pi) := rfl
 have N : ContDiff ℝ 2 (widthFun K) := hh.add (hh.comp (contDiff_id.add Z9))
 have hB (c : ℝ) : deriv (widthFun K) c = deriv h c + deriv h (c + pi) := by
  have h1 := ((Za hh (by norm_num)) c).hasDerivAt
  have h2 : Aa (fun t => h (t + pi)) (deriv h (c + pi)) c := by
   exact ((((Za hh (by norm_num)) (c + pi)).hasDerivAt).comp
     (h := fun u => u + pi) c ((Aw c).add_const pi)).congr_deriv
     (Zr _)
  exact (h1.add h2).deriv
 have O : ContDiff ℝ 1 (deriv h) := (contDiff_succ_iff_deriv.mp hh).2.2
 have hC (c : ℝ) : deriv (deriv (widthFun K)) c =
  deriv (deriv h) c + deriv (deriv h) (c + pi) := by
  rw [funext hB]; have h1 := (O.differentiable one_ne_zero c).hasDerivAt
  have h2 : Aa (fun t => deriv h (t + pi)) (deriv (deriv h) (c + pi)) c := by
   exact (((O.differentiable one_ne_zero (c + pi)).hasDerivAt).comp
    (h := fun u => u + pi) c ((Aw c).add_const pi)).congr_deriv
    (Zr _)
  exact (h1.add h2).deriv
 have E (x : ℝ) : f x = widthFun K (Θ x) := by have := hG (Θ x); rwa [l] at this
 have hv : ContDiff ℝ 1 f := (funext E) ▸ (N.of_le (by norm_num)).comp d
 have hm : Ab f 1 := fun x => by
  rw [E (x + 1), E x, j.2.2.1 x]; have hH := Q5 K
  calc widthFun K (Θ x + 2 * pi) = widthFun K ((Θ x + pi) + pi) := by
        congr 1; ring
   _ = widthFun K (Θ x + pi) := hH _
   _ = widthFun K (Θ x) := hH _
 have hn (x : ℝ) : 0 < f x := by rw [E x]; exact Pw hK_sc.1 hK_sc.2.2.1 (Θ x)
 have hw (x : ℝ) : f (q x) = f x := by rw [E (q x), E x, w x, Q5 K]
 have M (x : ℝ) : deriv f x / e x = deriv (widthFun K) (Θ x) := by
  have hM : Aa f (deriv (widthFun K) (Θ x) * e x) x := by
   rw [funext E]
   have G : Aa Θ (e x) x := by simpa [k x] using (d.differentiable one_ne_zero x).hasDerivAt
   exact (((Za N (by norm_num)) (Θ x)).hasDerivAt).comp x G
  rw [hM.deriv, mul_div_cancel_right₀ _ (m x).ne']
 have R : ContDiff ℝ 1 (deriv (widthFun K)) := (contDiff_succ_iff_deriv.mp N).2.2
 have hy : ContDiff ℝ 1 (fun x => deriv f x / e x) := (funext M) ▸ R.comp d
 have ho (x : ℝ) : deriv (fun t => deriv f t / e t) x + f x * e x = 1 + deriv q x := by
  have hN : Aa (fun t => deriv f t / e t) (deriv (deriv (widthFun K)) (Θ x) * e x) x := by
   rw [funext M]
   have G : Aa Θ (e x) x := by simpa [k x] using (d.differentiable one_ne_zero x).hasDerivAt
   exact ((R.differentiable one_ne_zero (Θ x)).hasDerivAt).comp x G
  rw [hN.deriv, E x, B x]
  have hI : widthFun K (Θ x) + deriv (deriv (widthFun K)) (Θ x) = n (Θ x) + n (Θ x + pi) := by
   rw [hC (Θ x)]; simp only [widthFun, h, n]; ring
  have ht : e x = 1 / n (Θ x) := rfl; have hJ : e (q x) = 1 / n (Θ x + pi) := by simp [e, w x]
  have hO : n (Θ x) ≠ 0 := (r _).ne'; have hP : n (Θ x + pi) ≠ 0 := (r _).ne'
  calc deriv (deriv (widthFun K)) (Θ x) * e x + widthFun K (Θ x) * e x
      = (widthFun K (Θ x) + deriv (deriv (widthFun K)) (Θ x)) * e x := by ring
    _ = (n (Θ x) + n (Θ x + pi)) * (1 / n (Θ x)) := by rw [hI, ht]
    _ = 1 + (1 / n (Θ x)) / (1 / n (Θ x + pi)) := by field_simp [hO, hP]
    _ = 1 + e x / e (q x) := by rw [← ht, ← hJ]
 have A (x : ℝ) : (∫ t in 0..x, e t) = L x := by
  have hd t (_ : t ∈ uIcc (0 : ℝ) x) : HasDerivAt Θ (e t) t := by
   simpa [k t] using (d.differentiable one_ne_zero t).hasDerivAt
  rw [Ah hd (A7 D), h4]; simp [Θ]
 have ha : (∫ x in 0..1, e x) = 2 * pi := by
  rw [A 1]; have h0 : L 0 = 0 := by linarith [h4, show Θ 0 = L 0 + v from rfl]
  have h1 := z.2.2.1 0; rw [ZF, h0, ZF] at h1; exact h1
 have hb : (∫ x in 0..1, cos (∫ t in 0..x, e t)) = 0 := by simpa only [A] using z.2.2.2.1
 have hi : (∫ x in 0..1, sin (∫ t in 0..x, e t)) = 0 := by simpa only [A] using z.2.2.2.2
 exact ⟨v, Θ, e, q, j, d, h4, l, p, k, fun _ => rfl, fun _ => rfl, w, E, hG, M, ⟨hv, hm, hn, D, hg,
  m, ⟨hr, J, hk, hl⟩, hy, hw, B, ho, ha, hb, hi⟩⟩
private lemma Vt {f X q : ℝ → ℝ} (hC : B3 f X q) :
 let Θ : ℝ → ℝ := fun x => ∫ t in 0..x, X t; ∃ h : ℝ → ℝ, ContDiff ℝ 2 h ∧ Ab h (2 * pi) ∧
  (∀ x : ℝ, h (Θ x) + deriv (deriv h) (Θ x) = 1 / X x) ∧
  (∀ v : ℝ, 0 < h v + deriv (deriv h) v) ∧
  (∫ v in 0..2 * pi, (h v + deriv (deriv h) v)) = 1 ∧
  (∀ v : ℝ, f (∫ t in 0..v, (h t + deriv (deriv h) t)) = h v + h (v + pi)) ∧
  (∀ x : ℝ, Θ (q x) = Θ x + pi) ∧
  AC (Aj h) ∧ AH (Aj h) f := by
 intro Θ; rcases hC with ⟨hf_cd, _, _, i, J, j, ⟨U, _, hi, _⟩, hp_cd, hv, K, hp_ode, hb, hc, he⟩
 have e (x : ℝ) : Aa Θ (X x) x := AD (A7 i) (i.stronglyMeasurableAtFilter _ _) (Z3 i)
 have E : ContDiff ℝ 1 Θ := contDiff_one_iff_deriv.mpr
  ⟨fun x => (e x).differentiableAt, (funext fun x => (e x).deriv) ▸ i⟩
 have A : StrictMono Θ := strictMono_of_deriv_pos fun x => by rw [(e x).deriv]; exact j x
 have o (x : ℝ) : Θ (x + 1) = Θ x + 2 * pi := by
  dsimp [Θ]; rw [← A4 (Zm i (0 : ℝ) 1) (Zm i 1 (x + 1)), hb, add_comm (2 * pi)]; congr 1
  have F := Af X 1 (a := 0) (b := x); rw [ZF] at F; rw [← F]; exact A2 fun t _ => J t
 have m (x : ℝ) : Θ (q x) - Θ x = Θ (q 0) - Θ 0 := by
   refine is_const_of_deriv_eq_zero (f := fun y => Θ (q y) - Θ y) ?_ ?_ x 0
   · intro y
     exact (((e (q y)).comp y (U.differentiable one_ne_zero y).hasDerivAt).sub
       (e y)).differentiableAt
   · intro y; have hd : Aa (fun z => Θ (q z) - Θ z) (X (q y) * deriv q y - X y) y :=
       ((e (q y)).comp (h := q) y (U.differentiable one_ne_zero y).hasDerivAt).sub (e y)
     rw [hd.deriv, K y, mul_div_cancel₀ _ (j (q y)).ne', sub_self]
 have h9 (x : ℝ) : Θ (q x) = Θ x + pi := by
   set c : ℝ := Θ (q 0) - Θ 0; have h1 : Θ (q x) - Θ x = c := m x
   have h2 : Θ (q (q x)) - Θ (q x) = c := m (q x); rw [hi x, o x] at h2; linarith
 have hA := Qk E.continuous A o Z0 Au; let s : ℝ → ℝ := surjInv (Q3 E.continuous o Z0 Au)
 rcases hA with ⟨hs_r, hs_l, hs_mono, hs_cont, hs_per⟩
 have l (v : ℝ) : Aa s (X (s v))⁻¹ v := Q8 hs_r hs_mono.injective (Z3 hs_cont)
  (e (s v)) (j (s v)).ne'
 let k : ℝ → ℝ := fun v => 1 / X (s v); have hh (v : ℝ) : 0 < k v := one_div_pos.mpr (j (s v))
 have d : A1 k := continuous_const.div (i.comp hs_cont) fun v => (j (s v)).ne'
 have hI : ContDiff ℝ 1 s := contDiff_one_iff_deriv.mpr ⟨fun v => (l v).differentiableAt,
  by convert d using 1; ext v; rw [(l v).deriv]; dsimp [k]; rw [one_div]⟩
 have hs : s 0 = 0 := by have h0 : Θ 0 = 0 := integral_same; simpa only [h0] using hs_l 0
 have D (v : ℝ) : (∫ t in 0..v, k t) = s v := by
  rw [Ah (fun t _ => by simpa only [k, one_div] using l t) (A7 d), hs, sub_zero]
 have h6 (v : ℝ) : s (v + pi) = q (s v) := A.injective (by rw [hs_r, h9 (s v), hs_r])
 have h7 : (∫ v in 0..2 * pi, k v) = 1 := by
  rw [D (2 * pi)]; have h := hs_per 0; rw [zero_add] at h; linarith [hs]
 let w : ℝ → ℝ := fun v => f (s v); let p : ℝ → ℝ := fun x => deriv f x / X x
 have h8 : ∀ v : ℝ, Aa w (p (s v)) v := fun v => by
  have hd := HasDerivAt.comp v ((hf_cd.differentiable one_ne_zero (s v)).hasDerivAt) (l v)
  exact hd.congr_deriv (by dsimp [p, k]; ring)
 have R : ∀ v : ℝ, Aa (fun t => p (s t)) (k v + k (v + pi) - w v) v := fun v => by
  have hd := HasDerivAt.comp v ((hp_cd.differentiable one_ne_zero (s v)).hasDerivAt) (l v)
  refine hd.congr_deriv ?_
  have hB : deriv p (s v) = 1 + deriv q (s v) - f (s v) * X (s v) := by linarith [hp_ode (s v)]
  rw [hB, K (s v)]; simp only [k, w, h6 v]; have h1 : X (s v) ≠ 0 := (j _).ne'
  have h2 : X (q (s v)) ≠ 0 := (j _).ne'; field_simp [h1, h2]
 have O : deriv w = fun v => p (s v) := funext fun v => (h8 v).deriv
 have G : deriv (fun t => p (s t)) = fun v => k v + k (v + pi) - w v :=
  funext fun v => (R v).deriv
 have hl : ContDiff ℝ 1 (fun t => p (s t)) := contDiff_one_iff_deriv.mpr
  ⟨fun v => (R v).differentiableAt, G ▸ ((d.add (d.comp (continuous_id.add continuous_const))).sub
   (hf_cd.continuous.comp hs_cont))⟩
 have hx : ContDiff ℝ 2 w := (contDiff_succ_iff_deriv (n := 1)).mpr
  ⟨fun v => (h8 v).differentiableAt, by simp, O ▸ hl⟩
 have hp : ∀ v : ℝ, w v + deriv (deriv w) v = k v + k (v + pi) := fun v => by rw [O, G]; ring
 have N : ∀ v : ℝ, w (v + pi) = w v := fun v => by simp only [w, h6 v, hv (s v)]
 let ψ : ℝ → ℝ := fun v => (1 / 2 : ℝ) * (k v - k (v + pi))
 have h4 : A1 ψ := continuous_const.mul (d.sub (d.comp (continuous_id.add Z4)))
 have hf : Ab k (2 * pi) := fun v => by
  dsimp [k]; rw [show s (v + 2 * pi) = s v + 1 from hs_per v, J (s v)]
 have h3 (v : ℝ) : ψ (v + pi) = -ψ v := by
  simp only [ψ]; rw [show v + pi + pi = v + 2 * pi by ring, hf v]; ring
 have r : ∀ g : ℝ → ℝ, A1 g → (∫ v in 0..2 * pi, k v * g v) = ∫ x in 0..1, g (Θ x) := by
  intro g hg; have h1 := integral_comp_mul_deriv (a := (0 : ℝ)) (b := 2 * pi)
   (f := s) (f' := k) (g := fun x => g (Θ x))
   (fun t _ => by simpa only [k, one_div] using l t) (Z6 d)
   (hg.comp E.continuous)
  have hH : s (2 * pi) = 1 := by rw [← D]; exact h7
  rw [hs, hH] at h1; rw [← h1]; refine A2 fun v _ => ?_
  dsimp [comp_apply, k]; rw [show Θ (s v) = v from hs_r v]; ring
 have hj : (∫ v in 0..pi, ψ v * cos v) = 0 := by
  have h2 : (∫ v in 0..2 * pi, k v * cos v) = 0 := by rw [r cos AF]; exact hc
  rw [← A4 (f := fun v => k v * cos v) ((d.mul AF).intervalIntegrable (0 : ℝ) pi)
   ((d.mul continuous_cos).intervalIntegrable pi (2 * pi))] at h2
  have F := Af (fun v => k v * cos v) pi (a := 0) (b := pi)
  rw [ZF, show pi + pi = 2 * pi by ring] at F
  rw [← F] at h2; have hr : (fun v => ψ v * cos v) = fun v => (1 / 2 : ℝ) *
   (k v * cos v + k (v + pi) * cos (v + pi)) := funext fun v => by
   simp only [ψ, Z7]; ring
  rw [hr, A0, A8 (f := fun v => k v * cos v) (g := fun v => k (v + pi) * cos (v + pi)) (A3)
   ((A7 ((d.comp (continuous_id.add Z4)).mul (AF.comp (continuous_id.add Z4)))))]
  linarith
 have hk : (∫ v in 0..pi, ψ v * sin v) = 0 := by
  have h2 : (∫ v in 0..2 * pi, k v * sin v) = 0 := by rw [r sin continuous_sin]; exact he
  rw [← A4 (f := fun v => k v * sin v) ((d.mul As).intervalIntegrable (0 : ℝ) pi)
   ((d.mul As).intervalIntegrable pi (2 * pi))] at h2
  have F := Af (fun v => k v * sin v) pi (a := 0) (b := pi)
  rw [ZF, show pi + pi = 2 * pi by ring] at F
  rw [← F] at h2; have hr : (fun v => ψ v * sin v) = fun v => (1 / 2 : ℝ) *
   (k v * sin v + k (v + pi) * sin (v + pi)) := funext fun v => by
   simp only [ψ, ZB]; ring
  rw [hr, A0, A8 (f := fun v => k v * sin v) (g := fun v => k (v + pi) * sin (v + pi)) (A3)
   ((A7 ((d.comp (continuous_id.add Z4)).mul (As.comp (continuous_id.add Z4)))))]
  linarith
 obtain ⟨g, M, ha, hn, hm⟩ := Qi h4 h3 hj hk; let h : ℝ → ℝ := fun v => (1 / 2 : ℝ) * w v + g v
 obtain ⟨C, _, ho⟩ := Qr hx; have h5 : ContDiff ℝ 2 h := C.add M
 have S : Ab h (2 * pi) := fun v => by
  have hD : w (v + 2 * pi) = w v := by rw [show v + 2 * pi = (v + pi) + pi by ring, N, N]
  simp only [h, hD, hn v]
 have B (v : ℝ) : h v + deriv (deriv h) v = k v := by
  have hF : deriv h = fun t => deriv (fun u => (1 / 2 : ℝ) * w u) t + deriv g t :=
   funext fun t => (((Za C (by norm_num)) t).hasDerivAt.add
     ((Za M (by norm_num)) t).hasDerivAt).deriv
  have hG : deriv (deriv h) v = (1 / 2 : ℝ) * deriv (deriv w) v + deriv (deriv g) v := by
   rw [hF]
   exact (((contDiff_succ_iff_deriv.mp C).2.2.differentiable one_ne_zero v).hasDerivAt.add
    ((contDiff_succ_iff_deriv.mp M).2.2.differentiable one_ne_zero
     v).hasDerivAt).deriv.trans (by rw [ho v])
  rw [hG]; dsimp [h]
  linarith [hp v, hm v, show (1 / 2 : ℝ) * (k v + k (v + pi)) + ψ v = k v by
   dsimp [ψ]; ring]
 have hz (v : ℝ) : h v + h (v + pi) = w v := by simp only [h, N v, ha v]; ring
 have T (v : ℝ) : 0 < h v + deriv (deriv h) v := by rw [B v]; exact hh v
 have H : (∫ v in 0..2 * pi, (h v + deriv (deriv h) v)) = 1 := by simpa only [B] using h7
 obtain ⟨_, _, _, _, _, _, _, L, hu, ht, hq, hE⟩ := Pf h5 S T H
 have hy (v : ℝ) : f (∫ t in 0..v, (h t + deriv (deriv h) t)) = h v + h (v + pi) := by
  simp only [B, D v, hz v, w]
 have hw : AH (Aj h) f := by
  refine ⟨L.1, hu, L.2.1, P1 h, 0, hq, fun v => ?_⟩
  rw [hE 0 v]; simp only [integral_same, sub_zero, hy v]; simp only [widthFun, ht]
 exact ⟨h, h5, S, (fun x => by
  have h1 := B (Θ x); dsimp [k] at h1
  rwa [show s (Θ x) = x from hs_l x] at h1),
  T, H, hy, h9, L, hw⟩
/-- Necessary and sufficient characterization of `C^2_+` rolling width functions:
`f` is realized by a `C^2_+` unit-perimeter planar body if and only if it extends
to a solution `(f, kappa, tau)` of the intrinsic curvature-involution differential
system on `R / Z`, and equivalently if and only if it arises from a `2 * pi`-periodic
`C^2` support function `h` with strictly positive unit-integral radius of curvature. -/
theorem isC2PlusRollingWidth_iff_curvatureInvolution (f : ℝ → ℝ) :
    (IsC2PlusRollingWidth f ↔
      ∃ κ τ : ℝ → ℝ, SatisfiesCurvatureInvolutionSystem f κ τ) ∧
    (IsC2PlusRollingWidth f ↔
      ∃ h : ℝ → ℝ, ContDiff ℝ 2 h ∧ Function.Periodic h (2 * Real.pi) ∧
        (∀ θ : ℝ, 0 < h θ + deriv (deriv h) θ) ∧
        (∫ θ in (0 : ℝ)..(2 * Real.pi), (h θ + deriv (deriv h) θ)) = 1 ∧
        ∀ θ : ℝ, f (∫ t in (0 : ℝ)..θ, (h t + deriv (deriv h) t)) =
          h θ + h (θ + Real.pi)) := by
 have o : Bk f ↔ ∃ κ τ : ℝ → ℝ, B3 f κ τ := by
  refine ⟨fun ⟨K, k, hf⟩ => ?_, fun ⟨κ, τ, u⟩ => ?_⟩
  · obtain ⟨_, _, κ, τ, _, _, _, _, _, _, _, _, _, _, _, _, u⟩ := Pr k hf; exact ⟨κ, τ, u⟩
  · obtain ⟨h, _, _, _, _, _, _, _, k, j⟩ := Vt u; exact ⟨Aj h, k, j⟩
 refine ⟨o, ⟨fun n => ?_, fun ⟨h, l, a, b, z, d⟩ => ?_⟩⟩
 · obtain ⟨κ, τ, u⟩ := o.mp n; obtain ⟨h, l, a, _, b, z, d, _, _, _⟩ := Vt u
   exact ⟨h, l, a, b, z, d⟩
 · obtain ⟨_, _, _, _, _, _, _, v, g, e, c, m⟩ := Pf l a b z
   refine ⟨Aj h, v, v.1, g, v.2.1, P1 h, 0, c, fun θ => ?_⟩
   rw [m 0 θ]; simp only [integral_same, sub_zero, d θ]; simp only [widthFun, e]
private lemma Wu {g u : ℝ → ℝ} (j : A1 g) (k : A1 u)
 (c : ∀ t, u (t + pi) = -u t) (z : Ab g (2 * pi))
 (h : (∫ t in 0..2 * pi, g t * u t) = 0) :
 (∫ t in 0..pi, (1 / 2 : ℝ) * (g t - g (t + pi)) * u t) = 0 := by
 have e : (fun t => (1 / 2 : ℝ) * (g t - g (t + pi)) * u t) =
  fun t => (1 / 2 : ℝ) * (g t * u t + g (t + pi) * u (t + pi)) :=
  funext fun t => by rw [c]; ring
 have d : A1 fun t => g t * u t := j.mul k
 have v := Af (fun t => g t * u t) pi (a := 0) (b := pi)
 rw [ZF, show pi + pi = 2 * pi by ring] at v
 have _ := z
 rw [e, A0, A8 (f := fun t => g t * u t) (g := fun t => g (t + pi) * u (t + pi))
  (A7 d) A3, v,
  A4 (A7 d) (A7 d), h, mul_zero]
private lemma Pv {g : ℝ → ℝ} (u : A1 g) (z : Ab g pi) :
 (∫ v in 0..2 * pi, g v) = 2 * ∫ v in 0..pi, g v := by
 have t := P4 z (fun a b => (Zm u) a b) pi; rw [show pi + pi = 2 * pi by ring] at t
 rw [← A4 (Zm u 0 pi) (Zm u pi (2 * pi)), t, two_mul]
private lemma Wb {h : ℝ → ℝ} (v : ContDiff ℝ 2 h) (t : ℝ) :
 deriv (deriv (fun u => h (u + pi))) t = deriv (deriv h) (t + pi) := by
 have : deriv (fun u => h (u + pi)) = fun u => deriv h (u + pi) :=
  funext fun u => deriv_comp_add_const h pi u
 have _ := v; rw [this, deriv_comp_add_const]
private lemma Y8 {f g : ℝ → ℝ} (v : ContDiff ℝ 2 f) (z : ContDiff ℝ 2 g) (t : ℝ) :
 deriv (deriv (fun u => f u + g u)) t = deriv (deriv f) t + deriv (deriv g) t := by
 have : deriv (fun u => f u + g u) = fun u => deriv f u + deriv g u := funext fun u =>
  ((v.differentiable (by norm_num) u).hasDerivAt.add
    (z.differentiable (by norm_num) u).hasDerivAt).deriv
 rw [this]
 exact (((contDiff_succ_iff_deriv.mp v).2.2.differentiable one_ne_zero t).hasDerivAt.add
  ((contDiff_succ_iff_deriv.mp z).2.2.differentiable one_ne_zero t).hasDerivAt).deriv
private lemma Y7 {f g : ℝ → ℝ} (v : ContDiff ℝ 2 f) (z : ContDiff ℝ 2 g) (t : ℝ) :
 deriv (deriv (fun u => f u - g u)) t = deriv (deriv f) t - deriv (deriv g) t := by
 have : deriv (fun u => f u - g u) = fun u => deriv f u - deriv g u := funext fun u =>
  ((v.differentiable (by norm_num) u).hasDerivAt.sub
    (z.differentiable (by norm_num) u).hasDerivAt).deriv
 rw [this]
 exact (((contDiff_succ_iff_deriv.mp v).2.2.differentiable one_ne_zero t).hasDerivAt.sub
  ((contDiff_succ_iff_deriv.mp z).2.2.differentiable one_ne_zero t).hasDerivAt).deriv
/-- Canonical open-cone parametrization of the `C^2_+` isowidth fiber of a `C^2`
`pi`-periodic width function `w` with `w + w'' > 0` and `integral_{0}^{pi} w = 1`:
admissible `pi`-antiperiodic perturbations `psi` parameterize `C^2_+` unit-perimeter
bodies of directional width `w` uniquely up to planar translation. -/
theorem isowidth_fiber_cone_bijection {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hw_per : Function.Periodic w Real.pi)
    (_hw_pos : ∀ θ : ℝ, 0 < w θ + deriv (deriv w) θ)
    (hw_unit : (∫ θ in (0 : ℝ)..Real.pi, w θ) = 1) :
    (∀ ψ : ℝ → ℝ, IsIsowidthPerturbation w ψ →
      ∃ K : Set Plane, IsC2PlusBody K ∧ IsSmoothBoundary K ∧ widthFun K = w ∧
        (∀ θ : ℝ, supportFun K θ + deriv (deriv (supportFun K)) θ =
          (1 / 2 : ℝ) * (w θ + deriv (deriv w) θ) + ψ θ) ∧
        ∀ K' : Set Plane, IsC2PlusBody K' →
          (∀ θ : ℝ, supportFun K' θ + deriv (deriv (supportFun K')) θ =
            (1 / 2 : ℝ) * (w θ + deriv (deriv w) θ) + ψ θ) →
          ∃ v : Plane, K' = (fun p : Plane => p + v) '' K) ∧
    (∀ K : Set Plane, IsC2PlusBody K → widthFun K = w →
      IsIsowidthPerturbation w (fun θ : ℝ =>
        supportFun K θ + deriv (deriv (supportFun K)) θ -
          (1 / 2 : ℝ) * (w θ + deriv (deriv w) θ))) := by
 have k : Ab w (2 * pi) := fun t => by rw [show t + 2 * pi = t + pi + pi by ring, hw_per, hw_per]
 have y : (∫ θ in 0..2 * pi, (w θ + deriv (deriv w) θ)) = 2 := by
  rw [(P7 hw k).2.2.1, Pv hw.continuous hw_per, hw_unit, Zr]
 refine ⟨fun ψ ⟨j, d, C, D, L⟩ => ?_, fun K hK hKw => ?_⟩
 · obtain ⟨g, r, s, F, E⟩ := Qi j d C D; obtain ⟨n, _, J⟩ := Qr hw
   let h := fun θ => (1 / 2 : ℝ) * w θ + g θ; have l : ContDiff ℝ 2 h := n.add r
   have G : Ab h (2 * pi) := fun θ => by simp only [h, k θ, F θ]
   have e : ∀ θ, h θ + deriv (deriv h) θ = (1 / 2 : ℝ) * (w θ + deriv (deriv w) θ) + ψ θ :=
    fun θ => by dsimp [h]; rw [Y8 n r θ, J θ]; linarith [E θ]
   have H : ∀ θ, 0 < h θ + deriv (deriv h) θ := fun θ => by rw [e θ]; linarith [(abs_lt.mp (L θ)).1]
   have R := Af ψ pi (a := 0) (b := pi); rw [ZF, show pi + pi = 2 * pi by ring] at R
   have U : (∫ θ in 0..2 * pi, ψ θ) = 0 := by
    rw [← A4 (Zm j 0 pi) (Zm j pi (2 * pi)), ← R]; simp only [d, integral_neg, add_neg_cancel]
   have x : (∫ θ in 0..2 * pi, (h θ + deriv (deriv h) θ)) = 1 := by
    simp only [e]
    rw [intervalIntegral.integral_add (f := fun θ => (1 / 2 : ℝ) * (w θ + deriv (deriv w) θ))
     (g := ψ) (μ := volume)
     (A3)
     (A7 j), A0, y, U]; norm_num
   obtain ⟨_, _, _, _, _, _, _, N, O, q, _, _⟩ := Pf l G H x
   refine ⟨Aj h, N, O, funext fun θ => by
    simp only [widthFun, q, h, hw_per θ, s θ]; ring,
    fun θ => by simpa only [q] using e θ, fun K' hK' T => ?_⟩
   let M := fun θ => supportFun K' θ - h θ
   have S : ∀ θ, M θ + deriv (deriv M) θ = 0 := fun θ => by
    dsimp [M]; rw [Y7 hK'.2.2.1 l θ]; linarith [T θ, e θ]
   refine ⟨Ax (M 0) (deriv M 0), ?_⟩
   rw [(Pl hK').1, show supportFun K' =
    fun θ => h θ + inner ℝ (Ax (M 0) (deriv M 0)) (unitNormal θ) from
    funext fun θ => by
     have := Qm (hK'.2.2.1.sub l) S θ; simp only [Pd, unitNormal, P3, P2]
     linarith, V6]
 · let h := supportFun K; have X : ContDiff ℝ 2 h := hK.2.2.1
   obtain ⟨m, c, _, A, B⟩ := P7 X (P9 K); have o : ∀ θ, w θ + deriv (deriv w) θ =
    (h θ + deriv (deriv h) θ) + (h (θ + pi) + deriv (deriv h) (θ + pi)) := fun θ => by
    rw [← hKw]; change widthFun K θ + deriv (deriv (fun u => h u + h (u + pi))) θ = _
    rw [Y8 (g := fun u => h (u + pi)) X (by fun_prop) θ, Wb X θ, widthFun]; ring
   let ψ := fun θ => h θ + deriv (deriv h) θ - (1 / 2 : ℝ) * (w θ + deriv (deriv w) θ)
   have z : ∀ θ, ψ θ = (1 / 2 : ℝ) *
    ((h θ + deriv (deriv h) θ) - (h (θ + pi) + deriv (deriv h) (θ + pi))) :=
    fun θ => by dsimp [ψ]; rw [o θ]; ring
   refine ⟨m.sub (continuous_const.mul (P7 hw k).1),
    fun θ => by dsimp only; change ψ (θ + pi) = -ψ θ; rw [z (θ + pi), z θ,
      show θ + pi + pi = θ + 2 * pi by ring]; linarith [c θ],
    by simpa only [← z] using Wu m AF cos_add_pi c A,
    by simpa only [← z] using Wu m As sin_add_pi c B,
    fun θ => abs_lt.mpr ⟨by dsimp [ψ]; linarith [hK.2.2.2 θ],
      by dsimp [ψ]; linarith [o θ, hK.2.2.2 (θ + pi)]⟩⟩
/-- Boundary-to-rolling regularity transfer, local converse, and sharpness:
(1) if `supportFun K` is `C^{k+2}` (resp. `C^infty`), the rolling width `f` is
`C^{k+1}` (resp. `C^infty`);
(2) for centrally symmetric `C^2_+` rolling systems, near any non-stationary point
`deriv f x_0 != 0`, local `C^{k+2}` regularity of `f` forces local `C^{k+1}`
regularity of the curvature `kappa`;
(3) at stationary points (`f' = 0`), there exists a `C^2_+` constant-width body
whose rolling width `1 / pi` is `C^infty` while `supportFun K` is not `C^3`. -/
theorem rollingWidth_regularity_transfer :
    (∀ (K : Set Plane) (f : ℝ → ℝ), IsC2PlusBody K → IsRollingWidthOf K f →
      (∀ k : ℕ, ContDiff ℝ ((k + 2 : ℕ) : WithTop ℕ∞) (supportFun K) →
        ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (supportFun K) → ContDiff ℝ (⊤ : ℕ∞) f)) ∧
    (∀ (f κ : ℝ → ℝ) (x₀ : ℝ),
      SatisfiesCurvatureInvolutionSystem f κ (fun x : ℝ => x + 1 / 2) →
      deriv f x₀ ≠ 0 →
      ∀ k : ℕ, ContDiffAt ℝ ((k + 2 : ℕ) : WithTop ℕ∞) f x₀ →
        ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) κ x₀) ∧
    (∃ K : Set Plane, IsC2PlusBody K ∧ IsRollingWidthOf K (fun _ : ℝ => 1 / Real.pi) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => 1 / Real.pi) ∧ ¬ ContDiff ℝ 3 (supportFun K)) := by
 refine ⟨fun K f J hf => ?_, fun f κ x₀ hsys hdf0 k hfk => ?_, ?_⟩
 · obtain ⟨v, Θ, _, _, o, _, _, hb, _, _, _, _, _, hn, _, _, _⟩ := Pr J hf; let h := supportFun K
   let ρ := fun z => h z + deriv (deriv h) z; let s := fun z => ∫ t in v..z, ρ t
   have i := (P7 J.2.2.1 (P9 K)).1; have N : ∀ z, Aa s (ρ z) z := fun z => AD (A7 i)
    (i.stronglyMeasurableAtFilter _ _) (Z3 i)
   have Az : deriv s = ρ := funext fun z => (N z).deriv
   have A : ∀ k : ℕ, ContDiff ℝ ((k + 2 : ℕ) : WithTop ℕ∞) h →
    ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f := fun k hhk => by
    have hh : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (deriv h) :=
     ((contDiff_succ_iff_deriv (n := ((k + 1 : ℕ) : ℕ∞))).mp
      (show ContDiff ℝ ((((k + 1 : ℕ) : ℕ∞) + 1 : ℕ∞) : WithTop ℕ∞) h by
       convert hhk using 1; norm_cast)).2.2
    have T : ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) ρ := (hhk.of_le (by norm_cast; omega)).add
      ((contDiff_succ_iff_deriv (n := (k : ℕ∞))).mp (by simpa using hh)).2.2
    have ha : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) s :=
     (contDiff_succ_iff_deriv (n := (k : ℕ∞))).mpr
      ⟨fun z => (N z).differentiableAt, by simp, Az ▸ T⟩
    have h0 : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) h := hhk.of_le (by norm_cast; omega)
    exact (funext hn) ▸ (h0.add (h0.comp (contDiff_id.add Z9))).comp
     (V5 hb o.2.1.injective o.1 (fun z => Az ▸ J.2.2.2 z) k ha)
   exact ⟨A, fun hi => contDiff_infty.mpr fun
     | 0 => (A 0 (contDiff_infty.mp hi 2)).of_le (by norm_num)
     | k + 1 => A k (contDiff_infty.mp hi (k + 2))⟩
 · rcases hsys with ⟨_, _, _, _, _, D, _, hp_cd, _, _, hp_ode, _, _, _⟩
   let p := fun x => deriv f x / κ x; have O : p x₀ ≠ 0 := div_ne_zero hdf0 (D x₀).ne'
   have y : ∀ᶠ x in nhds x₀, κ x = deriv f x / p x := by
    filter_upwards [hp_cd.continuous.continuousAt.eventually_ne O] with x hpx
    dsimp [p] at hpx ⊢; rw [div_div_cancel₀ fun h0 => hpx (by simp [h0])]
   have hj : ∀ᶠ x in nhds x₀, deriv p x = 2 - f x * deriv f x / p x := by
    filter_upwards [y] with x hd
    have ho : deriv p x + f x * κ x = 1 + deriv (fun t => t + 1 / 2) x := hp_ode x
    rw [show deriv (fun t => t + 1 / 2) x = 1 from ((Aw x).add_const _).deriv, hd,
     ← mul_div_assoc] at ho; linarith
   have B : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (deriv f) x₀ := by
    obtain ⟨f', ⟨u, hu, ht⟩, hf'c⟩ := (contDiffAt_succ_iff_hasFDerivAt (n := (k + 1 : ℕ))).mp
     (by convert hfk using 1; norm_cast)
    exact (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt).comp x₀
     hf'c).congr_of_eventuallyEq (eventually_of_mem hu fun x hx => (ht x hx).hasDerivAt.deriv)
   have S : ∀ j ≤ k + 1, ContDiffAt ℝ ((j : ℕ) : WithTop ℕ∞) p x₀ := by
    intro j; induction j with
    | zero => exact fun _ => (hp_cd.of_le zero_le_one).contDiffAt
    | succ m ih =>
     intro hm; have h8 : ContDiffAt ℝ ((m : ℕ) : WithTop ℕ∞) (deriv p) x₀ :=
      (contDiffAt_const.sub (((hfk.of_le (by norm_cast; omega)).mul
        (B.of_le (by norm_cast; omega))).div (ih (by omega)) O)).congr_of_eventuallyEq hj
     let L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)
     convert (contDiffAt_succ_iff_hasFDerivAt (n := m)).mpr ⟨fun x => L (deriv p x),
      ⟨Set.univ, univ_mem, fun x _ =>
       (hp_cd.differentiable one_ne_zero x).hasDerivAt.hasFDerivAt⟩,
      L.contDiff.contDiffAt.comp x₀ h8⟩ using 1; norm_cast
   exact (B.div (S (k + 1) le_rfl) O).congr_of_eventuallyEq y
 · let w : ℝ → ℝ := fun _ => 1 / pi
   let e : ℝ → ℝ := fun z => (1 / 100 : ℝ) * (sin (3 * z) * |cos (3 * z)|)
   have l : A1 e := (by fun_prop); have c : ∀ z, e (z + pi) = -e z := fun z => by
    dsimp [e]
    rw [show 3 * (z + pi) = (3 * z + 2 * pi) + pi by ring, ZB, ZC, Z7, Z8,
      abs_neg]; ring
   have E : Ab e (2 * pi) := fun z => by
    rw [show z + 2 * pi = (z + pi) + pi by ring, c, c, neg_neg]
   have H : Ab e (2 * pi / 3) := fun z => by
    dsimp [e]; rw [show 3 * (z + 2 * pi / 3) = 3 * z + 2 * pi by ring, ZC,
      Z8]
   let d := 2 * pi / 3; let U := ∫ z in 0..2 * pi, e z * cos z
   let X := ∫ z in 0..2 * pi, e z * sin z
   have h9 : ∀ (u : ℝ → ℝ) (a b : ℝ), A1 u → Ab u (2 * pi) →
    (∀ z, u (z + d) = a * u z + b * sin z + (1 - 1) * cos z) → True :=
    fun _ _ _ _ _ _ => trivial
   clear h9; have h4 : ∀ u : ℝ → ℝ, A1 u → Ab u (2 * pi) → (∫ z in 0..2 * pi, e z * u z) =
    ∫ z in 0..2 * pi, e z * u (z + d) := fun u hu hup => by
    have hp : Ab (fun z => e z * u z) (2 * pi) := fun z => by simp only [E z, hup z]
    have hc := Af (fun z => e z * u z) d (a := 0) (b := 2 * pi); rw [ZF, add_comm (2 * pi)] at hc
    rw [← P4 hp (fun a b => (l.mul hu).intervalIntegrable a b) d, ← hc]
    exact A2 fun z _ => by rw [H z]
   have hq : U = U * cos d - X * sin d := by
    refine (h4 cos AF cos_periodic).trans ?_
    simp_rw [cos_add, mul_sub, ← mul_assoc]
    rw [A9 (f := fun z => e z * cos z * cos d) (g := fun z => e z * sin z * sin d) A3 A3, Ac,
     Ac]
   have hs : X = X * cos d + U * sin d := by
    refine (h4 sin As sin_periodic).trans ?_
    simp_rw [sin_add, mul_add, ← mul_assoc]
    rw [A8 (f := fun z => e z * sin z * cos d) (g := fun z => e z * cos z * sin d) A3 A3, Ac,
     Ac]
   have hg : cos d = -(1 / 2) := by
    rw [show d = pi - pi / 3 by dsimp [d]; ring, cos_pi_sub, cos_pi_div_three]
   have M : U = 0 ∧ X = 0 := by
    rw [hg] at hq hs; have := Zz d; constructor <;> nlinarith [Ag U, Ag X]
   have hpc := Pv (g := fun z => e z * cos z) (l.mul AF) fun z => by simp [c z, cos_add_pi]
   have hps := Pv (g := fun z => e z * sin z) (l.mul As) fun z => by simp [c z, sin_add_pi]
   have F : Bi w e := ⟨l, c,
    by linarith [M.1],
      by linarith [M.2], fun z => by
      simp only [e, w, deriv_const', add_zero, abs_mul, abs_abs]
      rw [An (by norm_num : (0 : ℝ) < 1 / 100)]
      have h1 : |sin (3 * z)| * |cos (3 * z)| ≤ 1 := by
        nlinarith [Zy (3 * z), Z2 (3 * z), Z1 (sin (3 * z)), Z1 (cos (3 * z))]
      have h2 : (1 / 100 : ℝ) < (1 / 2) * (1 / pi) := by
        rw [one_div_mul_one_div, div_lt_div_iff₀ (by norm_num) (by positivity)]
        linarith [pi_lt_four]
      nlinarith⟩
   obtain ⟨K, J, R, he, h7, _⟩ := (isowidth_fiber_cone_bijection Z9
    (fun _ => rfl) (fun _ => by simp [pi_pos]) (by simp [pi_ne_zero])).1 e F
   refine ⟨K, J, ⟨J.1, R, J.2.1, P1 (supportFun K), 0,
    (Pl J).2.2.2.1, fun z => by rw [he]⟩, Z9, fun h3 => ?_⟩
   let v := pi / 6; have C : DifferentiableAt ℝ e v := by
    have hk : e = fun z => supportFun K z + deriv (deriv (supportFun K)) z -
     (1 / 2) * (1 / pi) := funext fun z => by
     have := h7 z; simp only [deriv_const'] at this; linarith
    rw [hk]; exact (((Za h3 (by norm_num)) _).add
      (((contDiff_succ_iff_deriv.mp (contDiff_succ_iff_deriv.mp h3).2.2).2.2).differentiable
        one_ne_zero _)).sub_const _
   let q := fun z => (1 / 100 : ℝ) * (sin (3 * z) * cos (3 * z))
   have hqd : Aa q (-(3 / 100)) v := by
    refine ((((Az (3 * v)).comp v ((Aw v).const_mul 3)).mul
     ((Ay (3 * v)).comp v ((Aw v).const_mul 3))).const_mul
     (1 / 100 : ℝ)).congr_deriv ?_
    change (1 / 100 : ℝ) * (cos (3 * v) * (3 * 1) * cos (3 * v) +
     sin (3 * v) * (-sin (3 * v) * (3 * 1))) = -(3 / 100)
    rw [show 3 * v = pi / 2 by dsimp [v]; ring, cos_pi_div_two, sin_pi_div_two]
    norm_num
   have G : e v = 0 ∧ q v = 0 := by
    simp [e, q, v, show 3 * (pi / 6) = pi / 2 by ring, cos_pi_div_two]
   have hr : HasDerivWithinAt e (3 / 100) (Icc v (pi / 3)) v :=
    (hqd.neg.congr_deriv (by norm_num)).hasDerivWithinAt.congr (fun z r => by
     rw [show e z = (1 / 100) * (sin (3 * z) * |cos (3 * z)|) from rfl,
      abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le
       (by dsimp [v] at r; linarith [r.1]) (by linarith [r.2, A5]))]
     dsimp [q]; ring) (by simp [G.1, G.2])
   have hl : HasDerivWithinAt e (-(3 / 100)) (Icc 0 v) v :=
    hqd.hasDerivWithinAt.congr (fun z r => by
     dsimp [e, q]; rw [abs_of_nonneg (cos_nonneg_of_mem_Icc
      ⟨by linarith [r.1, A5], by dsimp [v] at r; linarith [r.2]⟩)])
     (G.1.trans G.2.symm)
   have h6 := uniqueDiffOn_Icc (show v < pi / 3 by dsimp [v]; linarith [A5]) v
     ⟨le_rfl, by dsimp [v]; linarith [A5]⟩
   have h5 := uniqueDiffOn_Icc (show (0 : ℝ) < v by dsimp [v]; positivity) v
     ⟨by dsimp [v]; positivity, le_rfl⟩
   linarith [hr.derivWithin h6, C.hasDerivAt.hasDerivWithinAt.derivWithin h6, hl.derivWithin h5,
    C.hasDerivAt.hasDerivWithinAt.derivWithin h5]
/-- Central symmetry characterization and autonomous antipodal chord equation:
a `C^2_+` unit-perimeter body `K` is centrally symmetric if and only if its
antipodal rolling involution satisfies `tau x = x + 1 / 2` for all `x`, in which
case `f` and `kappa` are `1 / 2`-periodic and the squared antipodal chord length
`U x = f x ^ 2 + (deriv f x / kappa x) ^ 2` satisfies `U' = 4 * f' / kappa` and
`(U')^2 = 16 * (U - f^2)`. -/
theorem centrallySymmetric_iff_halfShift_and_chordLaw {K : Set Plane} {f : ℝ → ℝ}
    (hK : IsC2PlusBody K) (hf : IsRollingWidthOf K f) :
    ∃ κ τ : ℝ → ℝ, SatisfiesCurvatureInvolutionSystem f κ τ ∧
      (IsCentrallySymmetric K ↔ ∀ x : ℝ, τ x = x + 1 / 2) ∧
      (IsCentrallySymmetric K →
        Function.Periodic f (1 / 2) ∧ Function.Periodic κ (1 / 2) ∧
          let U : ℝ → ℝ := fun x => f x ^ 2 + (deriv f x / κ x) ^ 2
          ContDiff ℝ 1 U ∧
            (∀ x : ℝ, deriv U x = 4 * (deriv f x / κ x)) ∧
            (∀ x : ℝ, deriv U x ^ 2 = 16 * (U x - f x ^ 2)) ∧
            ∃ (γ : ℝ → Plane) (Θ : ℝ → ℝ),
              IsSupportCurve K γ ∧ IsAdmissibleAngleProfile Θ ∧
                ∀ x : ℝ, U x = ‖γ (Θ (x + 1 / 2)) - γ (Θ x)‖ ^ 2) := by
 obtain ⟨z, Θ, κ, τ, j, _, _, D, l, _, k, A, q, h8, _, G, a⟩ := Pr hK hf
 obtain ⟨F, _, _, y, _⟩ := Pl hK; let h := supportFun K; let r := fun v => h v + deriv (deriv h) v
 let s := fun v => ∫ t in z..v, r t; have w : ContDiff ℝ 2 h := hK.2.2.1
 have i := (P7 w (P9 K)).1; have C : ∀ v, Aa s (r v) v := fun v => AD (A7 i)
  (i.stronglyMeasurableAtFilter _ _) (Z3 i)
 have b : (∀ x, τ x = x + 1 / 2) → Ab κ (1 / 2) := fun e x => by
  have := a.2.2.2.2.2.2.2.2.2.1 x
  rw [e x, show deriv τ x = 1 by rw [funext e]; exact ((Aw x).add_const _).deriv,
    eq_div_iff (a.2.2.2.2.2.1 _).ne', one_mul] at this; exact this
 have E : AQ K ↔ ∀ x, τ x = x + 1 / 2 := by
  refine ⟨fun ⟨c, hc⟩ => ?_, fun e => ?_⟩
  · have N : K.Nonempty := hK.1.2.2.1.mono AI
    let d := fun t => inner ℝ ((2 : ℝ) • c) (unitNormal t)
    have R (v) : h (v + pi) = h v - d v := Zo
     (by obtain ⟨p, H, hS⟩ := Pe hK.1.1 N (v + pi)
         have := P5 hK.1.1 ((hc p).mp H) v
         rw [Zl] at this; rw [Pa, Zj] at hS
         dsimp [h, d]; linarith)
     (by obtain ⟨p, H, hS⟩ := Pe hK.1.1 N v
         have := P5 hK.1.1 ((hc p).mp H) (v + pi)
         rw [Pa, Zj, Zl] at this
         dsimp [h, d]; linarith)
    have h9 : ContDiff ℝ 2 d := by
     have : d = fun t => ((2 : ℝ) • c) 0 * cos t + ((2 : ℝ) • c) 1 * sin t :=
      funext fun t => by simp [d, Pd, unitNormal, planePoint]
     rw [this]; fun_prop
    have S (v) : deriv (deriv d) v = -d v := by
     have hl : d = fun t => ((2 : ℝ) • c) 0 * cos t + ((2 : ℝ) • c) 1 * sin t :=
      funext fun t => by simp [d, Pd, unitNormal, planePoint]
     have h5 : deriv d = fun t => -(((2 : ℝ) • c) 0 * sin t) +
      ((2 : ℝ) • c) 1 * cos t := funext fun t => by
      rw [hl]; exact ((((Ay t).const_mul _).add
       ((Az t).const_mul _)).congr_deriv (by ring)).deriv
     rw [h5]; exact ((((Az v).const_mul _).neg.add ((Ay v).const_mul _)).congr_deriv (by
      rw [congrFun hl v]; ring)).deriv
    have m (v) : r (v + pi) = r v := by
     have := Y7 w h9 v; rw [← funext R, Wb w v, S v] at this; dsimp [r]; linarith [R v]
    have M : ∀ v, Aa (fun t => s (t + pi) - s t) 0 v := fun v =>
     (((C (v + pi)).comp (h := fun u => u + pi) v
      ((hasDerivAt_id v).add_const pi)).sub (C v)).congr_deriv
      (by rw [Zr, m v, sub_self])
    have O : ∀ v, s (v + pi) - s v = s (z + pi) - s z := fun v =>
     is_const_of_deriv_eq_zero (fun t => (M t).differentiableAt) (fun t => (M t).deriv) v z
    have hs2 : s (z + 2 * pi) = s z + 1 := by
      have J := congrArg s (j.2.2.1 (s z))
      dsimp [s, r, h] at *; rw [l z, D (s z + 1)] at J; linarith
    have J := O (z + pi); rw [show z + pi + pi = z + 2 * pi by ring] at J
    intro x; have hx := O (Θ x); rw [A x]; dsimp [s, r, h] at *; rw [D x] at hx; linarith
  · have h3 := b e; have m : ∀ v, r (v + pi) = r v := fun v => by
      have J := k (s v); have h2 := k (τ (s v)); dsimp [s, r, h] at *
      rw [q _, l v, e (s v), h3 (s v), J] at h2
      rw [l v] at h2; exact inv_injective (by simpa only [one_div] using h2.symm)
    let B := fun v => h v - h (v + pi)
    have X : ContDiff ℝ 2 B := w.sub (w.comp (contDiff_id.add Z9))
    have T (v) : B v + deriv (deriv B) v = 0 := by
      dsimp [B]; rw [Y7 (g := fun u => h (u + pi)) w (by fun_prop) v, Wb w v]
      linarith [m v]
    let c : Plane := (1 / 2 : ℝ) • Ax (B 0) (deriv B 0)
    have h0 (v) : B v = inner ℝ ((2 : ℝ) • c) (unitNormal v) := by
      rw [Qm X T v]; simp [c, smul_smul, Pd, unitNormal, planePoint]
    have n p (H : p ∈ K) : (2 : ℝ) • c - p ∈ K := by
      rw [F] at H ⊢; intro v; have ha := H (v + pi); rw [Pa, Zj] at ha
      rw [Zl, ← h0 v]; dsimp [B, h]; linarith
    exact ⟨c, fun p => ⟨n p, fun hq => by
      simpa [show (2 : ℝ) • c - ((2 : ℝ) • c - p) = p by abel] using n _ hq⟩⟩
 refine ⟨κ, τ, a, E, fun h4 => ?_⟩
 have e := E.mp h4; let p := fun x => deriv f x / κ x; let U := fun x => f x ^ 2 + p x ^ 2
 have o : ContDiff ℝ 1 p := a.2.2.2.2.2.2.2.1; have L : ∀ x, deriv U x = 4 * p x := fun x => by
  have hd := (((a.1.differentiable one_ne_zero x).hasDerivAt.pow 2).add
   ((o.differentiable one_ne_zero x).hasDerivAt.pow 2)).deriv
  have ho : deriv p x + f x * κ x = 1 + deriv τ x := a.2.2.2.2.2.2.2.2.2.2.1 x
  rw [show deriv τ x = 1 by rw [funext e]; exact ((Aw x).add_const _).deriv] at ho
  have h7 : deriv f x = p x * κ x := (div_mul_cancel₀ _ (a.2.2.2.2.2.1 x).ne').symm
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hd
  exact hd.trans (by rw [h7]; linear_combination 2 * p x * ho)
 refine ⟨fun x => by rw [← e x]; exact a.2.2.2.2.2.2.2.2.1 x, b e,
   (a.1.pow 2).add (o.pow 2), L, fun x => by rw [L x]; dsimp [U]; ring,
   P1 h, Θ, y, j, fun x => ?_⟩
 rw [← e x, q x]; set v := Θ x
 have hb : uT (v + pi) = -uT v := Pk (by simp [unitTangent, planePoint, sin_add_pi])
     (by simp [unitTangent, planePoint, cos_add_pi])
 have h6 : deriv (widthFun K) v = deriv h v + deriv h (v + pi) :=
  ((w.differentiable (by norm_num) v).hasDerivAt.add
    ((((Za w (by norm_num)) (v + pi)).hasDerivAt.comp (h := fun u => u + pi) v
      ((hasDerivAt_id v).add_const pi)).congr_deriv (Zr _))).deriv
 have hd : P1 h (v + pi) - P1 h v =
  (-widthFun K v) • unitNormal v + (-deriv (widthFun K) v) • uT v := by
  simp only [P1, Pa, hb, widthFun, h6, h, smul_neg, neg_smul, add_smul]; abel
 rw [hd, Qc _ v]
 simp only [inner_add_left, inner_smul_left, Pq, Pb, W3, Qu, RCLike.conj_to_real, sub_self,
  sin_zero]
 change f x ^ 2 + (deriv f x / κ x) ^ 2 = _; rw [h8 x, G x]; ring
private lemma Pt (c : ℝ) (u : ℝ) : Aa (fun t => cos (c * t)) (-c * sin (c * u)) u :=
 ((Ay (c * u)).comp u ((Aw u).const_mul c)).congr_deriv (by ring)
private lemma Ph (c : ℝ) (u : ℝ) : Aa (fun t => sin (c * t)) (c * cos (c * u)) u :=
 ((Az (c * u)).comp u ((Aw u).const_mul c)).congr_deriv (by ring)
private noncomputable def V0 (a₂ b₃ c₃ t : ℝ) : ℝ :=
 1 / (2 * pi) + a₂ * cos (2 * t) + b₃ * cos (3 * t) + c₃ * sin (3 * t)
private noncomputable def Qp (a₂ b₃ c₃ t : ℝ) : ℝ :=
 1 / (2 * pi) - 3 * a₂ * cos (2 * t) - 8 * b₃ * cos (3 * t) - 8 * c₃ * sin (3 * t)
private noncomputable def Qt (a₂ b₃ c₃ t : ℝ) : ℝ :=
 t / (2 * pi) - (3 / 2) * a₂ * sin (2 * t) - (8 / 3) * b₃ * sin (3 * t) +
  (8 / 3) * c₃ * (cos (3 * t) - 1)
private lemma V1 {a₂ b₃ c₃ : ℝ} (hs : 3 * |a₂| + 8 * |b₃| + 8 * |c₃| < 1 / (2 * pi)) :
 let h := V0 a₂ b₃ c₃; let K := Aj h; let w := fun u => 1 / pi + 2 * a₂ * cos (2 * u)
 let S := Qt a₂ b₃ c₃; ContDiff ℝ (⊤ : ℕ∞) h ∧ AC K ∧ IsSmoothBoundary K ∧ supportFun K = h ∧
  (∀ u, h u + deriv (deriv h) u = Qp a₂ b₃ c₃ u) ∧
  (∀ u, widthFun K u = w u) ∧
  (∀ u, Aa S (Qp a₂ b₃ c₃ u) u) ∧ StrictMono S ∧
  ((b₃ = 0 ∧ c₃ = 0) → AQ K) ∧
  ((b₃ ≠ 0 ∨ c₃ ≠ 0) → ¬ AQ K) ∧
  ∃ a : ℝ → ℝ, AX a ∧ ContDiff ℝ (⊤ : ℕ∞) a ∧ (∀ x, S (a x) = x) ∧ (∀ u, a (S u) = u) ∧
   AH K (fun x => w (a x)) ∧ ContDiff ℝ (⊤ : ℕ∞) (fun x => w (a x)) := by
 intro h K w S; have D : ContDiff ℝ (⊤ : ℕ∞) h := by unfold h V0; fun_prop
 have X : ContDiff ℝ 2 h := contDiff_infty.mp D 2; have F : Ab h (2 * pi) := fun u => by
  dsimp [h, V0]
  rw [show 2 * (u + 2 * pi) = 2 * u + (2 : ℕ) * (2 * pi) by push_cast; ring,
    show 3 * (u + 2 * pi) = 3 * u + (3 : ℕ) * (2 * pi) by push_cast; ring,
    cos_periodic.nat_mul 2, cos_periodic.nat_mul 3, sin_periodic.nat_mul 3]
 have T : deriv h = fun u => -2 * a₂ * sin (2 * u) -
  3 * b₃ * sin (3 * u) + 3 * c₃ * cos (3 * u) := funext fun u =>
  ((((((hasDerivAt_const u _).add ((Pt 2 u).const_mul a₂)).add ((Pt 3 u).const_mul b₃)).add
   ((Ph 3 u).const_mul c₃))).congr_deriv (by ring)).deriv
 have b (u) : h u + deriv (deriv h) u = Qp a₂ b₃ c₃ u := by
  have U : deriv (deriv h) u = -4 * a₂ * cos (2 * u) -
   9 * b₃ * cos (3 * u) - 9 * c₃ * sin (3 * u) := by
   rw [T]; exact (((((Ph 2 u).const_mul (-2 * a₂)).sub ((Ph 3 u).const_mul (3 * b₃))).add
    ((Pt 3 u).const_mul (3 * c₃))).congr_deriv (by ring)).deriv
  rw [U]; dsimp [h, V0, Qp]; ring
 have e (u) : 0 < h u + deriv (deriv h) u := by
  rw [b u]; dsimp [Qp]; have b1 : a₂ * cos (2 * u) ≤ |a₂| := (le_abs_self _).trans
   (by rw [abs_mul]; exact mul_le_of_le_one_right (Z1 _) (Z2 _))
  have b3 : b₃ * cos (3 * u) ≤ |b₃| := (le_abs_self _).trans
   (by rw [abs_mul]; exact mul_le_of_le_one_right (Z1 _) (Z2 _))
  have b4 : c₃ * sin (3 * u) ≤ |c₃| := (le_abs_self _).trans
   (by rw [abs_mul]; exact mul_le_of_le_one_right (Z1 _) (Zy _))
  linarith
 have l (u) : Aa S (Qp a₂ b₃ c₃ u) u := ((((((Aw u).div_const (2 * pi)).sub
  ((Ph 2 u).const_mul ((3 / 2) * a₂))).sub
  ((Ph 3 u).const_mul ((8 / 3) * b₃))).add
  (((Pt 3 u).sub_const 1).const_mul ((8 / 3) * c₃))).congr_deriv
  (by dsimp [Qp]; ring))
 have z (u) : (∫ t in 0..u, (h t + deriv (deriv h) t)) = S u := by
  simp_rw [b]; rw [integral_eq_sub_of_hasDerivAt (fun t _ => l t)
   ((A7 (by unfold Qp; fun_prop : A1 _)))]
  have : S 0 = 0 := (by simp [S, Qt]); linarith
 have B : (∫ u in 0..2 * pi, (h u + deriv (deriv h) u)) = 1 := by
  rw [z]; dsimp [S, Qt]
  rw [div_self Au.ne', show 2 * (2 * pi) = 0 + (2 : ℕ) * (2 * pi) by push_cast; ring,
    show 3 * (2 * pi) = 0 + (3 : ℕ) * (2 * pi) by push_cast; ring,
    sin_periodic.nat_mul 2, sin_periodic.nat_mul 3, cos_periodic.nat_mul 3,
    sin_zero, cos_zero]; ring
 obtain ⟨a, g, _, h5, h4, _, _, v, o, d, h6, N⟩ := Pf X F e B
 have q (x) : S (a x) = x := by rw [← z]; exact h5 x
 have s (u) : a (S u) = u := by rw [← z]; exact h4 u
 have hw (u) : widthFun K u = w u := by
  dsimp [widthFun, w]; rw [d]; dsimp [h, V0]
  rw [show 2 * (u + pi) = 2 * u + 2 * pi by ring, Z8,
    show 3 * (u + pi) = (3 * u + 2 * pi) + pi by ring,
    Z7, Z8, ZB, ZC]; ring
 have M : StrictMono S := strictMono_of_deriv_pos fun u => by rw [(l u).deriv, ← b u]; exact e u
 have A : AH K (fun x => w (a x)) := ⟨v.1, o, v.2.1, P1 h, 0, h6, fun u => by
  rw [N 0 u]; simp only [integral_same, sub_zero, z, hw, s]⟩
 have y : ContDiff ℝ (⊤ : ℕ∞) a := contDiff_infty.mpr fun n => (V5 q g.2.1.injective g.1
  (fun u => by rw [(l u).deriv, ← b u]; exact e u) n
  (contDiff_infty.mp (by unfold S Qt; fun_prop : ContDiff ℝ (⊤ : ℕ∞) S)
    (n + 1))).of_le (by norm_cast; omega)
 have j : b₃ = 0 ∧ c₃ = 0 → AQ K := fun ⟨hb, hc⟩ => by
   have h0 : ∀ u, h (u + pi) = h u := fun u => by
     dsimp [h, V0]; rw [hb, hc, show 2 * (u + pi) = 2 * u + 2 * pi by ring, cos_add_two_pi]; ring
   refine ⟨0, fun p => ⟨fun C u => ?_, fun C u => ?_⟩⟩ <;>
     { have k := C (u + pi)
       rw [Pa, inner_neg_right, h0] at k
       simpa [inner_neg_left] using k }
 have m : b₃ ≠ 0 ∨ c₃ ≠ 0 → ¬ AQ K := fun hne ⟨c, hc⟩ => by
   have r : K.Nonempty := v.1.2.2.1.mono AI
   have h3 (u) : h (u + pi) - h u = -inner ℝ ((2 : ℝ) • c) (unitNormal u) := by
       rw [← d]; refine Zo ?_ ?_
       · obtain ⟨p, C, k⟩ := Pe v.1.1 r (u + pi); have L := P5 v.1.1 ((hc p).mp C) u
         rw [Pa, Zj] at k; rw [Zl] at L; linarith
       · obtain ⟨p, C, k⟩ := Pe v.1.1 r u; have L := P5 v.1.1 ((hc p).mp C) (u + pi)
         rw [Pa, Zj, Zl] at L; linarith
   have G (u) : b₃ * cos (3 * u) + c₃ * sin (3 * u) = c 0 * cos u + c 1 * sin u := by
     have k := h3 u; dsimp [h, V0] at k
     rw [show 2 * (u + pi) = 2 * u + 2 * pi by ring, Z8,
       show 3 * (u + pi) = (3 * u + 2 * pi) + pi by ring,
       Z7, Z8, ZB, ZC] at k
     simp only [Pd, unitNormal, P3, P2] at k
     change _ = -(2 * c 0 * cos u + 2 * c 1 * sin u) at k; linarith
   have e0 := G 0; have e1 := G (pi / 2); have H := G (pi / 4); have J := G (-(pi / 4))
   rw [mul_zero, cos_zero, sin_zero] at e0
   rw [show 3 * (pi / 2) = pi / 2 + pi by ring, Z7, ZB, cos_pi_div_two,
     sin_pi_div_two] at e1
   rw [show 3 * (pi / 4) = pi - pi / 4 by ring, cos_pi_sub, sin_pi_sub, cos_pi_div_four,
     sin_pi_div_four] at H
   rw [show 3 * -(pi / 4) = -(pi - pi / 4) by ring, cos_neg, sin_neg, cos_pi_sub, sin_pi_sub,
     cos_neg, sin_neg, cos_pi_div_four,
     sin_pi_div_four] at J
   have E : sqrt 2 ≠ 0 := (by positivity); have O : b₃ = 0 := mul_right_cancel₀ E
     (by linear_combination -((H + J) / 2) + (sqrt 2 / 2) * e0 : b₃ * sqrt 2 = 0 * sqrt 2)
   have R : c₃ = 0 := mul_right_cancel₀ E
     (by linear_combination (H - J) / 2 - (sqrt 2 / 2) * e1 : c₃ * sqrt 2 = 0 * sqrt 2)
   exact hne.elim (fun h => h O) (fun h => h R)
 exact ⟨D, v, o, d, b, hw, l, M, j, m, a, g, y, q, s, A,
  (by unfold w; fun_prop : ContDiff ℝ (⊤ : ℕ∞) w).comp y⟩
/-- Explicit asymmetric two-harmonic `C^2_+` family
`h(theta) = 1 / (2 * pi) + a * cos(2 * theta) + b * cos(3 * theta)` (`a > 0`,
`b != 0`, `3 * a + 8 * |b| < 1 / (2 * pi)`): its rolling width is piecewise
strictly monotone on four exact quarter-turn branches of unequal arc lengths
`1 / 4 + (8 / 3) * b`, `1 / 4 - (8 / 3) * b`, `1 / 4 - (8 / 3) * b`,
`1 / 4 + (8 / 3) * b`, attains `1 / pi + 2 * a` and `1 / pi - 2 * a` alternately,
and fails to be `1 / 2`-periodic. -/
theorem asymmetric_harmonic_breaks_halfPeriod {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0)
    (hsmall : 3 * a + 8 * |b| < 1 / (2 * Real.pi)) :
    let h : ℝ → ℝ := fun θ =>
      1 / (2 * Real.pi) + a * Real.cos (2 * θ) + b * Real.cos (3 * θ)
    let K : Set Plane := bodyFromSupport h
    IsC2PlusBody K ∧ IsSmoothBoundary K ∧ supportFun K = h ∧ ¬ IsCentrallySymmetric K ∧
      ∃ f : ℝ → ℝ, IsRollingWidthOf K f ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧
        IsPiecewiseStrictlyMonotonePeriodic f ∧ ¬ Function.Periodic f (1 / 2) ∧
        let x₁ : ℝ := 1 / 4 + (8 / 3 : ℝ) * b
        let x₂ : ℝ := 1 / 2
        let x₃ : ℝ := 3 / 4 - (8 / 3 : ℝ) * b
        0 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ < 1 ∧
          f 0 = 1 / Real.pi + 2 * a ∧ f x₁ = 1 / Real.pi - 2 * a ∧
          f x₂ = 1 / Real.pi + 2 * a ∧ f x₃ = 1 / Real.pi - 2 * a ∧
          StrictAntiOn f (Set.Icc 0 x₁) ∧ StrictMonoOn f (Set.Icc x₁ x₂) ∧
          StrictAntiOn f (Set.Icc x₂ x₃) ∧ StrictMonoOn f (Set.Icc x₃ 1) := by
 intro h K; have F : V0 a b 0 = h := funext fun θ => by simp [V0, h]
 obtain ⟨_, o, s, r, _, _, _, n, _, g, c, t, _, _, d, m, h3⟩ :=
  V1 (a₂ := a) (b₃ := b) (c₃ := 0) (by simpa [abs_of_pos ha] using hsmall)
 rw [F] at o s r g m; let S := Qt a b 0; let f := fun x => 1 / pi + 2 * a * cos (2 * c x)
 let x₁ : ℝ := 1 / 4 + (8 / 3 : ℝ) * b; let x₂ : ℝ := 1 / 2; let x₃ : ℝ := 3 / 4 - (8 / 3 : ℝ) * b
 have E := AN; have J : S 0 = 0 := (by simp [S, Qt]); have L : S (pi / 2) = x₁ := by
  dsimp [S, Qt, x₁]
  rw [show 2 * (pi / 2) = pi by ring, show 3 * (pi / 2) = pi / 2 + pi
    by ring, sin_pi, ZB, sin_pi_div_two]; field_simp [E]; ring
 have M : S pi = x₂ := by
  dsimp [S, Qt, x₂]
  rw [sin_two_pi, show 3 * pi = pi + 2 * pi by ring, ZC, sin_pi]; field_simp [E]; ring
 have N : S (3 * pi / 2) = x₃ := by
  dsimp [S, Qt, x₃]
  rw [show 2 * (3 * pi / 2) = pi + 2 * pi by ring, ZC, sin_pi,
    show 3 * (3 * pi / 2) = pi / 2 + (2 : ℕ) * (2 * pi) by
      push_cast; ring, sin_periodic.nat_mul 2, sin_pi_div_two]; field_simp [E]; ring
 have O : S (2 * pi) = 1 := by
  dsimp [S, Qt]
  rw [div_self Au.ne', show 2 * (2 * pi) = 0 + (2 : ℕ) * (2 * pi) by
   push_cast; ring, show 3 * (2 * pi) = 0 + (3 : ℕ) * (2 * pi) by push_cast; ring,
   sin_periodic.nat_mul 2, sin_periodic.nat_mul 3, sin_zero]; norm_num
 have z : 0 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ < 1 := by
  rw [← J, ← L, ← M, ← N, ← O]
  exact ⟨n (by positivity), n (by linarith [A5]), n (by linarith [A5]), n (by linarith [A5])⟩
 have R : c 0 = 0 := by have : c (S 0) = 0 := d 0; rwa [J] at this
 have w : c x₁ = pi / 2 := by rw [← L]; exact d _
 have y : c x₂ = pi := by rw [← M]; exact d _
 have A : c x₃ = 3 * pi / 2 := by rw [← N]; exact d _
 have h2 : c 1 = 2 * pi := by rw [← O]; exact d _
 have l : f 0 = 1 / pi + 2 * a ∧ f x₁ = 1 / pi - 2 * a ∧
  f x₂ = 1 / pi + 2 * a ∧ f x₃ = 1 / pi - 2 * a :=
  ⟨by simp [f, R], by simp only [f, w, show 2 * (pi / 2) = pi by ring, cos_pi]; ring,
    by simp only [f, y, cos_two_pi]; ring,
      by simp only [f, A, show 2 * (3 * pi / 2) = pi + 2 * pi by ring, Z8, cos_pi]
         ring⟩
 have X : ∀ {p q : ℝ} (k : ℕ), 2 * c p = k * (2 * pi) →
  2 * c q = pi + k * (2 * pi) → StrictAntiOn f (Icc p q) :=
  fun H hp hq u hu v G huv => by
   have D := strictAntiOn_cos
    ⟨by linarith [t.2.1.monotone hu.1], by linarith [t.2.1.monotone hu.2]⟩
    ⟨by linarith [t.2.1.monotone G.1], by linarith [t.2.1.monotone G.2]⟩
    (show 2 * c u - H * (2 * pi) < 2 * c v - H * (2 * pi) by
     linarith [t.2.1 huv])
   rw [cos_periodic.sub_nat_mul_eq, cos_periodic.sub_nat_mul_eq] at D; dsimp [f]; nlinarith
 have h0 : ∀ {p q : ℝ} (k : ℕ), 2 * c p = pi + k * (2 * pi) →
  2 * c q = 2 * pi + k * (2 * pi) → StrictMonoOn f (Icc p q) :=
  fun H hp hq u hu v G huv => by
   have D := strictAntiOn_cos
    ⟨by push_cast; linarith [t.2.1.monotone G.2], by push_cast; linarith [t.2.1.monotone G.1]⟩
    ⟨by push_cast; linarith [t.2.1.monotone hu.2], by push_cast; linarith [t.2.1.monotone hu.1]⟩
    (show (H + 1 : ℕ) * (2 * pi) - 2 * c v < (H + 1 : ℕ) * (2 * pi) - 2 * c u by
     push_cast; linarith [t.2.1 huv])
   rw [sub_eq_neg_add, cos_periodic.nat_mul, cos_neg, sub_eq_neg_add, cos_periodic.nat_mul,
    cos_neg] at D
   dsimp [f]; nlinarith
 have T := X (p := 0) (q := x₁) 0 (by simp [R]) (by simp [w]; ring)
 have U := h0 (p := x₁) (q := x₂) 0 (by simp [w]; ring) (by simp [y])
 have B := X (p := x₂) (q := x₃) 1 (by simp [y]) (by simp [A]; ring)
 have C := h0 (p := x₃) (q := 1) 1 (by simp [A]; ring) (by simp [h2]; ring)
 have h4 : Ab f 1 := fun x => by
  simp only [f, t.2.2.1]
  rw [show 2 * (c x + 2 * pi) = 2 * c x + (2 : ℕ) * (2 * pi) by push_cast; ring,
    cos_periodic.nat_mul 2]
 have h1 : IsPiecewiseStrictlyMonotonePeriodic f := ⟨h4, 4, ![0, x₁, x₂, x₃, 1],
  by omega, Fin.strictMono_iff_lt_succ.mpr fun i => by fin_cases i <;> simp [z.1, z.2.1, z.2.2.1,
    z.2.2.2],
  by simp, fun j => by
   fin_cases j
   · exact Or.inr (by simpa using T)
   · exact Or.inl (by simpa using U)
   · exact Or.inr (by simpa using B)
   · exact Or.inl (by simpa using C)⟩
 have h5 : ¬ Periodic f (1 / 2) := fun hh => by
  have G : f (x₁ + 1 / 2) = f x₃ := by rw [hh x₁, l.2.1, l.2.2.2]
  rcases lt_or_gt_of_ne (show x₁ + 1 / 2 ≠ x₃ by dsimp [x₁, x₃]; intro e; exact hb (by linarith))
    with hlt | hgt
  · linarith [B ⟨by dsimp [x₂]; linarith [z.1], hlt.le⟩ ⟨by linarith, le_rfl⟩ hlt]
  · linarith [C ⟨le_rfl, by linarith⟩ ⟨hgt.le, by dsimp [x₂] at z; linarith [z.2.1]⟩ hgt]
 exact ⟨o, s, r, g (Or.inl hb), f, m, h3, h1, h5, z.1, z.2.1, z.2.2.1, z.2.2.2, l.1, l.2.1,
  l.2.2.1, l.2.2.2, T, U, B, C⟩
private abbrev Bl := SameRollingProfile
private abbrev B8 := IsPiecewiseStrictlyMonotonePeriodic
private lemma Vw (e : Plane ≃ᵢ Plane) : ∃ (φ : ℝ) (rev : Bool), ∀ u : ℝ, e (unitNormal u) - e 0 =
 unitNormal (if rev then φ - u else u + φ) := by
 let L : Plane → Plane := fun p => e p - e 0; have t : ∀ p : Plane, ‖L p‖ = ‖p‖ := fun p => by
  dsimp [L]; rw [← Am, e.dist_eq p 0, dist_zero_right]
 have m : ∀ p q : Plane, ‖L p - L q‖ = ‖p - q‖ := fun p q => by
  have : L p - L q = e p - e q := by dsimp [L]; abel
  rw [this, ← Am, ← Am]; exact e.dist_eq p q
 have v : ∀ p q : Plane, inner ℝ (L p) (L q) = inner ℝ p q := fun p q => by
  have D : ‖L p - L q‖ ^ 2 = ‖L p‖ ^ 2 - 2 * inner ℝ (L p) (L q) + ‖L q‖ ^ 2 :=
   norm_sub_sq_real (L p) (L q)
  have h2 : ‖p - q‖ ^ 2 = ‖p‖ ^ 2 - 2 * inner ℝ p q + ‖q‖ ^ 2 := norm_sub_sq_real p q
  rw [m, t, t] at D; linarith
 have o : ∀ (a b : ℝ) (p q : Plane), L (a • p + b • q) = a • L p + b • L q := fun a b p q => by
  have C : ‖L (a • p + b • q) - (a • L p + b • L q)‖ ^ 2 = 0 := by
   simp only [norm_sub_sq_real, norm_add_sq_real, t, norm_smul, Real.norm_eq_abs,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, v,
    real_inner_self_eq_norm_sq, real_inner_comm q p, conj_trivial, mul_pow, sq_abs]
   ring
  exact sub_eq_zero.mp (norm_eq_zero.mp
   (by nlinarith [AB (L (a • p + b • q) - (a • L p + b • L q))]))
 let j : Plane := Ax 1 0; let c : Plane := Ax 0 1; have y : ‖L j‖ = 1 := by
  rw [t]; have : ‖j‖ ^ 2 = 1 := by rw [Pm]; simp [j, planePoint]
  nlinarith [AB j]
 have A : ‖L c‖ = 1 := by
  rw [t]; have : ‖c‖ ^ 2 = 1 := by rw [Pm]; simp [c, planePoint]
  nlinarith [AB c]
 have w : inner ℝ (L j) (L c) = 0 := by rw [v, Pd]; simp [j, c, planePoint]
 let z : ℂ := ⟨(L j) 0, (L j) 1⟩; have r : ‖z‖ = 1 := by
  have x : ‖z‖ ^ 2 = ‖L j‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, Pm]; dsimp [z]; ring
  rw [y] at x; nlinarith [norm_nonneg z]
 have B : z ≠ 0 := fun h => by simp [h] at r
 let φ : ℝ := Complex.arg z
 have l : L j = unitNormal φ := Pk (by simp [unitNormal, planePoint, φ, Complex.cos_arg B, r, z])
   (by simp [unitNormal, planePoint, φ, Complex.sin_arg, r, z])
 have k : inner ℝ (L c) (unitNormal φ) = 0 := by rw [← l, real_inner_comm, w]
 have n : inner ℝ (L c) (uT φ) ^ 2 = 1 := by have := Qc (L c) φ; rw [A, k] at this; linarith
 have g (u : ℝ) : L (unitNormal u) = cos u • L j + sin u • L c := by
  have : unitNormal u = cos u • j + sin u • c := Pk (by simp [unitNormal, j, c, planePoint])
      (by simp [unitNormal, j, c, planePoint])
  rw [this, o]
 have d : ∀ s : ℝ, inner ℝ (L c) (uT φ) = s → L c = s • uT φ := fun s hs => by
  have C : ‖L c - s • uT φ‖ ^ 2 = 0 := by
   simp only [Qc _ φ, inner_sub_left, inner_smul_left, Pb, Qu, k, hs, conj_trivial, sub_self,
    sin_zero]
   ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (L c - s • uT φ)]))
 rcases sq_eq_one_iff.mp n with hpos | hneg
 · refine ⟨φ, false, fun u => ?_⟩
   change L (unitNormal u) = unitNormal (if false = true then φ - u else u + φ)
   rw [if_neg Bool.false_ne_true, g u, l, d 1 hpos, one_smul]
   exact Pk (by simp [unitNormal, unitTangent, planePoint, cos_add]; ring)
     (by simp [unitNormal, unitTangent, planePoint, sin_add]; ring)
 · refine ⟨φ, true, fun u => ?_⟩
   change L (unitNormal u) = unitNormal (if true = true then φ - u else u + φ)
   rw [if_pos rfl, g u, l, d (-1) hneg, neg_one_smul]
   exact Pk (by simp [unitNormal, unitTangent, planePoint, cos_sub]; ring)
     (by simp [unitNormal, unitTangent, planePoint, sin_sub]; ring)
private lemma V8 {K : SP} (hK : IsCompact K) (hne : K.Nonempty)
 (e : Plane ≃ᵢ Plane) {φ : ℝ} {rev : Bool}
 (a : ∀ t : ℝ, e (unitNormal t) - e 0 = unitNormal (if rev then φ - t else t + φ))
 (t : ℝ) :
 supportFun (e '' K) (if rev then φ - t else t + φ) =
  supportFun K t + inner ℝ (e 0) (unitNormal (if rev then φ - t else t + φ)) := by
 set b : ℝ := if rev then φ - t else t + φ; have u : ∀ p : Plane, inner ℝ (e p) (unitNormal b) =
  inner ℝ p (unitNormal t) + inner ℝ (e 0) (unitNormal b) := fun p => by
  have j : inner ℝ (e p - e 0) (e (unitNormal t) - e 0) = inner ℝ p (unitNormal t) := by
   have k := norm_sub_sq_real (e p - e 0) (e (unitNormal t) - e 0)
   have hb := norm_sub_sq_real p (unitNormal t)
   have c : ‖(e p - e 0) - (e (unitNormal t) - e 0)‖ = ‖p - unitNormal t‖ := by
    rw [show (e p - e 0) - (e (unitNormal t) - e 0) = e p - e (unitNormal t) by abel, ← Am,
      ← Am]; exact e.dist_eq _ _
   have d : ‖e p - e 0‖ = ‖p‖ := by simpa [← dist_eq_norm] using e.dist_eq p 0
   have g : ‖e (unitNormal t) - e 0‖ = ‖unitNormal t‖ := by
    simpa [← dist_eq_norm] using e.dist_eq (unitNormal t) 0
   rw [c, d, g] at k; linarith
  rw [a t] at j; rw [Zl] at j; linarith
 have z : IsCompact (e '' K) := hK.image e.continuous; refine Zo ?_ ?_
 · obtain ⟨q, ⟨p, v, rfl⟩, hqS⟩ := Pe z (hne.image e) b; rw [← hqS, u p]; linarith [P5 hK v t]
 · obtain ⟨p, v, h⟩ := Pe hK hne t; have := P5 z (mem_image_of_mem e v) b
   rw [u p, h] at this; exact this
private lemma W7 {i l : SP} (n : AC i) (C : AC l) (D : AY i l) :
 ∃ (φ : ℝ) (rev : Bool), (∀ v : ℝ, supportFun l (if rev then φ - v else v + φ) +
  deriv (deriv (supportFun l)) (if rev then φ - v else v + φ) =
  supportFun i v + deriv (deriv (supportFun i)) v) ∧
  (∀ v : ℝ, widthFun l (if rev then φ - v else v + φ) = widthFun i v) := by
 rcases D with ⟨e, rfl⟩
 obtain ⟨φ, rev, F⟩ := Vw e; have M : i.Nonempty := n.1.2.2.1.mono AI; have j := V8 n.1.1 M e F
 let z := supportFun i; let a := supportFun (e '' i); have o : ContDiff ℝ 2 z := n.2.2.1
 have s : ContDiff ℝ 2 a := C.2.2.1
 have q : AR (deriv z) := ((contDiff_succ_iff_deriv.mp o).2.2).differentiable one_ne_zero
 have H : AR (deriv a) := ((contDiff_succ_iff_deriv.mp s).2.2).differentiable one_ne_zero
 let b : ℝ → ℝ := fun p => (e 0) 0 * cos p + (e 0) 1 * sin p
 have d (p : ℝ) : inner ℝ (e 0) (unitNormal p) = b p := by simp [b, Pd, unitNormal, planePoint]
 have k (p : ℝ) : b p + deriv (deriv b) p = 0 := by
  have w (t : ℝ) : deriv b t = -((e 0) 0 * sin t) + (e 0) 1 * cos t := by
   exact ((((Ay t).const_mul ((e 0) 0)).add
    ((Az t).const_mul ((e 0) 1))).congr_deriv (by ring)).deriv
  have x : deriv (deriv b) p = -b p := by
   rw [funext w]
   exact ((((Az p).const_mul ((e 0) 0)).neg.add ((Ay p).const_mul ((e 0) 1))).congr_deriv
    (by dsimp [b]; ring)).deriv
  rw [x]; ring
 have c : ContDiff ℝ 2 b := (contDiff_const.mul contDiff_cos).add (contDiff_const.mul contDiff_sin)
 refine ⟨φ, rev, fun v => ?_, fun v => ?_⟩
 · cases rev with
   | false =>
     simp only [Bool.false_eq_true, ↓reduceIte] at j ⊢
     have y : (fun t => a (t + φ)) = fun t => z t + b (t + φ) := funext fun t => by
       rw [← d]; exact j t
     have w : deriv (fun t => a (t + φ)) = fun t => deriv a (t + φ) :=
       funext fun t => deriv_comp_add_const a φ t
     have x : deriv (deriv (fun t => a (t + φ))) v = deriv (deriv a) (v + φ) := by
       rw [w]; exact deriv_comp_add_const (deriv a) φ v
     have A : deriv (fun t => z t + b (t + φ)) =
         fun t => deriv z t + deriv b (t + φ) := funext fun t =>
       (((Za o (by norm_num)) t).hasDerivAt.add
         (((c.differentiable (by norm_num) (t + φ)).hasDerivAt.comp
           (h := fun u => u + φ) t ((Aw t).add_const φ)).congr_deriv
           (mul_one _))).deriv
     have L : AR (deriv b) := ((contDiff_succ_iff_deriv.mp c).2.2).differentiable one_ne_zero
     have B : deriv (deriv (fun t => z t + b (t + φ))) v =
         deriv (deriv z) v + deriv (deriv b) (v + φ) := by
       rw [A]
       exact ((q v).hasDerivAt.add (((L (v + φ)).hasDerivAt.comp (h := fun u => u + φ) v
           ((Aw v).add_const φ)).congr_deriv (Zr _))).deriv
     have J : deriv (deriv a) (v + φ) = deriv (deriv z) v + deriv (deriv b) (v + φ) := by
       rw [← x, y, B]
     change a (v + φ) + deriv (deriv a) (v + φ) = z v + deriv (deriv z) v
     have r := j v; rw [d] at r; linarith [k (v + φ)]
   | true =>
     simp only [↓reduceIte] at j ⊢
     have y : (fun t => a (φ - t)) = fun t => z t + b (φ - t) := funext fun t => by
       rw [← d]; exact j t
     have m : ∀ g : ℝ → ℝ, ContDiff ℝ 2 g →
         deriv (deriv (fun t => g (φ - t))) v = deriv (deriv g) (φ - v) := fun g hg => by
       have R : deriv (fun t => g (φ - t)) = fun t => -deriv g (φ - t) := funext fun t => by
         exact (((hg.differentiable (by norm_num) (φ - t)).hasDerivAt.comp t
           ((hasDerivAt_const t φ).sub (Aw t))).congr_deriv (by ring)).deriv
       have K : AR (deriv g) := ((contDiff_succ_iff_deriv.mp hg).2.2).differentiable one_ne_zero
       rw [R]
       exact ((((K (φ - v)).hasDerivAt.comp v
         ((hasDerivAt_const v φ).sub (Aw v))).neg).congr_deriv (by ring)).deriv
     have A : deriv (fun t => z t + b (φ - t)) =
         fun t => deriv z t + deriv (fun u => b (φ - u)) t := funext fun t =>
       (((Za o (by norm_num)) t).hasDerivAt.add
         ((c.comp (contDiff_const.sub contDiff_id)).differentiable
           (by norm_num) t).hasDerivAt).deriv
     have B : deriv (deriv (fun t => z t + b (φ - t))) v =
         deriv (deriv z) v + deriv (deriv b) (φ - v) := by
       rw [A, ← m b c]
       exact ((q v).hasDerivAt.add (((contDiff_succ_iff_deriv.mp (c.comp
           (contDiff_const.sub contDiff_id))).2.2).differentiable one_ne_zero v).hasDerivAt).deriv
     have J : deriv (deriv a) (φ - v) = deriv (deriv z) v + deriv (deriv b) (φ - v) := by
       rw [← m a s, y, B]
     change a (φ - v) + deriv (deriv a) (φ - v) = z v + deriv (deriv z) v
     have r := j v; rw [d] at r; linarith [k (φ - v)]
 · cases rev with
   | false =>
     simp only [Bool.false_eq_true, ↓reduceIte, widthFun] at j ⊢; have O := j v
     have E := j (v + pi); rw [show v + pi + φ = (v + φ) + pi by ring] at E
     rw [Pa, Zj] at E; linarith
   | true =>
     simp only [↓reduceIte, widthFun] at j ⊢; have O := j v; have E := j (v + pi)
     have G := P9 (e '' i) (φ - v - pi); rw [show φ - v - pi + 2 * pi = (φ - v) + pi by ring] at G
     rw [show φ - (v + pi) = φ - v - pi by ring] at E
     have N : unitNormal (φ - v - pi) = -unitNormal (φ - v) := by
       rw [← W5 (φ - v - pi), show φ - v - pi + 2 * pi = (φ - v) + pi by ring, Pa]
     rw [N, Zj] at E; linarith
private lemma Qo {g j : SP} {k B : ℝ → ℝ} (p : AC g) (E : AH g k) (q : AC j) (F : AH j B)
 (C : AY g j) : Bl k B := by
 obtain ⟨e, O, c, l⟩ := W7 p q C
 obtain ⟨G, R, _, _, _, _, _, K, _, _, _, _, _, M, s, _, _⟩ := Pr p E
 obtain ⟨H, m, _, _, _, _, _, o, _, _, _, _, _, w, L, _, _⟩ := Pr q F
 let r : ℝ → ℝ := fun v => supportFun g v + deriv (deriv (supportFun g)) v
 let d : ℝ → ℝ := fun v => supportFun j v + deriv (deriv (supportFun j)) v
 have S : A1 r := (P7 p.2.2.1 (P9 g)).1; have i : A1 d := (P7 q.2.2.1 (P9 j)).1
 let a : ℝ → ℝ := fun v => ∫ t in G..v, r t; let z : ℝ → ℝ := fun v => ∫ t in H..v, d t
 have y (v : ℝ) : Aa a (r v) v := AD (A7 S) (S.stronglyMeasurableAtFilter _ _) (Z3 S)
 have A (v : ℝ) : Aa z (d v) v := AD (A7 i) (i.stronglyMeasurableAtFilter _ _) (Z3 i)
 cases O with
 | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at c l
  have Ay (v : ℝ) : Aa (fun t => a t - z (t + e)) 0 v := by
   have N : Aa (fun t => z (t + e)) (d (v + e)) v := by
    exact ((A (v + e)).comp (h := fun u => u + e) v ((Aw v).add_const e)).congr_deriv (Zr _)
   exact ((y v).sub N).congr_deriv (by linarith [c v])
  let b : ℝ := a 0 - z e; have D : ∀ v : ℝ, a v = z (v + e) + b := fun v => by
   have := is_const_of_deriv_eq_zero (fun t => (Ay t).differentiableAt)
    (fun t => (Ay t).deriv) v 0
   rw [zero_add] at this; dsimp [b]; linarith
  refine ⟨b, Or.inl fun x => ?_⟩
  set v : ℝ := m x - e; have n : z (v + e) = x := by dsimp [v]; rw [AE]; exact o x
  rw [w x, show m x = v + e by dsimp [v]; ring, l v, ← s v]
  change k (a v) = k (x + b); rw [D v, n]
 | true =>
  simp only [↓reduceIte] at c l; have Ay (v : ℝ) : Aa (fun t => a t + z (e - t)) 0 v := by
   have N : Aa (fun t => z (e - t)) (-d (e - v)) v := by
    have := (A (e - v)).comp v ((hasDerivAt_const v e).sub (Aw v))
    exact (Ze this) (by ring)
   exact ((y v).add N).congr_deriv (by linarith [c v])
  let b : ℝ := a 0 + z e; have J : ∀ v : ℝ, a v = -z (e - v) + b := fun v => by
   have := is_const_of_deriv_eq_zero (fun t => (Ay t).differentiableAt)
    (fun t => (Ay t).deriv) v 0
   rw [sub_zero] at this; dsimp [b]; linarith
  refine ⟨b, Or.inr fun x => ?_⟩
  set v : ℝ := e - m x; have n : z (e - v) = x := by dsimp [v]; rw [sub_sub_cancel]; exact o x
  rw [w x, show m x = e - v by dsimp [v]; ring, l v, ← s v]
  change k (a v) = k (-x + b); rw [J v, n]
private lemma Vy {t u : SP} (j : AC t) (d : AC u) (k : AY t u) : (∫ z in 0..2 * pi,
 (supportFun t z + deriv (deriv (supportFun t)) z) ^ 2) =
 (∫ z in 0..2 * pi, (supportFun u z + deriv (deriv (supportFun u)) z) ^ 2) := by
 obtain ⟨l, n, c, _⟩ := W7 j d k
 let v : ℝ → ℝ := fun z => (supportFun u z + deriv (deriv (supportFun u)) z) ^ 2
 have e : A1 v := ((P7 d.2.2.1 (P9 u)).1).pow 2
 have g : Ab v (2 * pi) := fun z => by simp only [v, (P7 d.2.2.1 (P9 u)).2.1 z]
 cases n with
 | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at c
  have h : (∫ z in 0..2 * pi, (supportFun t z + deriv (deriv (supportFun t)) z) ^ 2) =
   ∫ z in 0..2 * pi, v (z + l) :=
   A2 fun z _ => by simp only [v, c z]
  rw [h, Af, ZF, add_comm (2 * pi)]; exact P4 g (fun a b => (Zm e) a b) l
 | true =>
  simp only [↓reduceIte] at c
  have h : (∫ z in 0..2 * pi, (supportFun t z + deriv (deriv (supportFun t)) z) ^ 2) =
   ∫ z in 0..2 * pi, v (l - z) :=
   A2 fun z _ => by simp only [v, c z]
  rw [h, AM v l, ZD]; have m := P4 g (fun a b => (Zm e) a b) (l - 2 * pi); rw [AE] at m; linarith
private lemma Vf {m n : SP} (k : AC m) (l : AC n) {φ : ℝ}
 (G : ∀ z : ℝ, supportFun n (z + φ) + deriv (deriv (supportFun n)) (z + φ) =
  supportFun m z + deriv (deriv (supportFun m)) z) :
 AY m n := by
 let c := supportFun m; let d := supportFun n; let r : ℝ → ℝ := fun z => d (z + φ) - c z
 have y : ContDiff ℝ 2 r := (l.2.2.1.comp (contDiff_id.add Z9)).sub k.2.2.1
 have o (z : ℝ) : r z + deriv (deriv r) z = 0 := by
  have B : deriv r = fun t => deriv d (t + φ) - deriv c t := funext fun t =>
   ((((l.2.2.1.differentiable (by norm_num) (t + φ)).hasDerivAt.comp
       (h := fun u => u + φ) t ((Aw t).add_const φ)).congr_deriv
       (mul_one _)).sub
    (k.2.2.1.differentiable (by norm_num) t).hasDerivAt).deriv
  have x : AR (deriv d) := ((contDiff_succ_iff_deriv.mp l.2.2.1).2.2).differentiable one_ne_zero
  have s : AR (deriv c) := ((contDiff_succ_iff_deriv.mp k.2.2.1).2.2).differentiable one_ne_zero
  have C : deriv (deriv r) z = deriv (deriv d) (z + φ) - deriv (deriv c) z := by
   rw [B]
   exact ((((x (z + φ)).hasDerivAt.comp (h := fun u => u + φ) z
    ((Aw z).add_const φ)).congr_deriv (Zr _)).sub
    (s z).hasDerivAt).deriv
  dsimp [r]; rw [C]; linarith [G z]
 let w : Plane := Ax (r 0) (deriv r 0); let v : Plane := rotatePlane φ w
 let e : Plane ≃ᵢ Plane := (Y6 φ).trans (IsometryEquiv.addRight v); refine ⟨e, ?_⟩
 have g := (Pl k).1; have j := (Pl l).1
 have a : ∀ (p : Plane) (z : ℝ), inner ℝ (rotatePlane φ p) (unitNormal (z + φ)) =
  inner ℝ p (unitNormal z) := fun p z => by
  simp only [Pd, rotatePlane, unitNormal, P3, P2, cos_add, sin_add]
  linear_combination (p 0 * cos z + p 1 * sin z) * Zz φ
 have b (z : ℝ) : d (z + φ) = c z + inner ℝ v (unitNormal (z + φ)) := by
  have J := Qm y o z; rw [a w z]; simp only [Pd, w, unitNormal, P3, P2]; dsimp [r] at J; linarith
 ext q; constructor
 · rintro ⟨p, hp, rfl⟩; rw [j]; intro A; rw [g] at hp; have D : e p = rotatePlane φ p + v := rfl
   rw [D, show A = (A - φ) + φ by ring, Zh, a p (A - φ)]
   dsimp [c, d] at b; rw [b (A - φ)]; linarith [hp (A - φ)]
 · intro H; refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
   rw [g]; intro z; rw [j] at H; have F : rotatePlane φ (e.symm q) + v = q := e.apply_symm_apply q
   have E := H (z + φ); dsimp [c, d] at b; rw [← F, Zh, a _ z, b z] at E; linarith
private lemma Wn {K : SP} {f : ℝ → ℝ} (G : AC K) (hf : AH K f) (x₀ : ℝ) :
 ∃ K' : SP, AY K K' ∧ AC K' ∧ (AQ K → AQ K') ∧ AH K' (fun x => f (-x + x₀)) := by
 let h : ℝ → ℝ := supportFun K; let e : ℝ → ℝ := fun v => h (-v)
 have R : ContDiff ℝ 2 e := G.2.2.1.comp contDiff_neg; have w : Ab e (2 * pi) := fun v => by
  dsimp [e, h]; rw [show -(v + 2 * pi) = -v - 2 * pi by ring]
  simpa [AE] using ((P9 K) (-v - 2 * pi)).symm
 have r (v : ℝ) : deriv (deriv e) v = deriv (deriv h) (-v) := by
  have h0 : deriv e = fun t => -deriv h (-t) := funext fun t => by
   exact (((G.2.2.1.differentiable (by norm_num) (-t)).hasDerivAt.comp t
     (Aw t).neg).congr_deriv (by ring)).deriv
  have h2 : AR (deriv h) := ((contDiff_succ_iff_deriv.mp G.2.2.1).2.2).differentiable one_ne_zero
  rw [h0]; exact ((((h2 (-v)).hasDerivAt.comp v (Aw v).neg).neg).congr_deriv (by ring)).deriv
 have M : ∀ v : ℝ, 0 < e v + deriv (deriv e) v := fun v => by
  dsimp [e]; rw [r v]; exact G.2.2.2 (-v)
 obtain ⟨s, _, N, _, _⟩ := Pl G
 have l : A1 (fun v => h v + deriv (deriv h) v) := (P7 G.2.2.1 (P9 K)).1
 have A : Ab (fun v => h v + deriv (deriv h) v) (2 * pi) := (P7 G.2.2.1 (P9 K)).2.1
 have F : (∫ v in 0..2 * pi, (e v + deriv (deriv e) v)) = 1 := by
  have o : (fun v => e v + deriv (deriv e) v) =
   fun v => (fun t => h t + deriv (deriv h) t) (0 - v) := funext fun v => by
   simp [e, r v]
  rw [o, AM (fun t => h t + deriv (deriv h) t) 0, ZD, zero_sub, integral_symm]
  have S := P4 A (fun a b => (Zm l) a b) (-(2 * pi)); rw [neg_add_cancel, N] at S
  rw [integral_symm, S, neg_neg]
 obtain ⟨_, _, _, _, _, _, _, j, C, B, y, T⟩ := Pf R w M F
 have d : ∀ (p : Plane) (v : ℝ), inner ℝ (Pg p) (unitNormal v) =
  inner ℝ p (unitNormal (-v)) := fun p v => by
  simp [Pg, Py, Pd, unitNormal, planePoint, cos_neg, sin_neg]
 have k : Pg '' K = Aj e := by
  ext q; constructor
  · rintro ⟨p, hp, rfl⟩ v; rw [s] at hp; rw [d]; exact hp (-v)
  · intro hq; refine ⟨Pg q, ?_, ?_⟩
    · rw [s]; intro v; have := hq (-v); dsimp [e, h] at this; rw [neg_neg] at this; rwa [d]
    · exact Pk (by simp [Pg, Py, planePoint]) (by simp [Pg, Py, planePoint])
 have n : AQ K → AQ (Aj e) := by
  rintro ⟨c, hc⟩; refine ⟨Pg c, fun q => ?_⟩
  rw [← k]; have J : ∀ p : Plane, (2 : ℝ) • Pg c - Pg p = Pg ((2 : ℝ) • c - p) := fun p =>
   Pk (by simp [Pg, Py, planePoint]) (by simp [Pg, Py, planePoint]; ring)
  have H : ∀ p : Plane, Pg (Pg p) = p := fun p => Pk (by simp [Pg, Py, planePoint])
      (by simp [Pg, Py, planePoint])
  constructor
  · rintro ⟨p, hp, rfl⟩; rw [J]; exact ⟨(2 : ℝ) • c - p, (hc p).mp hp, rfl⟩
  · rintro ⟨p, hp, o⟩; refine ⟨Pg q, ?_, H q⟩
    have : (2 : ℝ) • c - Pg q = p := by
     have h1 := J (Pg q); rw [H, ← o] at h1; exact Pg.injective h1.symm
    exact (hc _).mpr (this ▸ hp)
 obtain ⟨g, Θ, _, _, _, _, _, X, _, _, _, _, _, _, h3, _, _⟩ := Pr G hf; let z : ℝ := -(Θ x₀)
 have E : AH (Aj e) (fun x => f (-x + x₀)) := by
  refine ⟨j.1, C, j.2.1, P1 e, z, y, fun v => ?_⟩
  have D : signedArcLength (P1 e) z v = ∫ t in z..v, (e t + deriv (deriv e) t) := by
   rw [T z v]; have O := (P7 R w).1; have := A4 (Zm O 0 z) (Zm O z v); dsimp only at *; linarith
  have m : (∫ t in z..v, (e t + deriv (deriv e) t)) =
   -(∫ u in g..-v, (h u + deriv (deriv h) u)) + x₀ := by
   have o : (fun t => e t + deriv (deriv e) t) =
    fun t => (fun u => h u + deriv (deriv h) u) (0 - t) := funext fun t => by
    simp [e, r t]
   rw [o, AM (fun u => h u + deriv (deriv h) u) 0,
    zero_sub, zero_sub, show -z = Θ x₀ by dsimp [z]; ring]
   have hsp := A4 (f := fun u => h u + deriv (deriv h) u) (Zm l g (-v)) (Zm l (-v) (Θ x₀))
   have hx : (∫ u in g..Θ x₀, (h u + deriv (deriv h) u)) = x₀ := X x₀; linarith
  rw [D, m]; have U : -(-(∫ u in g..-v, (h u + deriv (deriv h) u)) + x₀) + x₀ =
   ∫ u in g..-v, (h u + deriv (deriv h) u) := by ring
  dsimp only; rw [U, h3 (-v)]; simp only [widthFun, B, e, h]; have L := P9 K (-v - pi)
  rw [show -v - pi + 2 * pi = -v + pi by ring] at L
  rw [show -(v + pi) = -v - pi by ring, ← L]
 exact ⟨Aj e, ⟨Pg, k⟩, j, n, E⟩
private lemma Wd {K : SP} {f : ℝ → ℝ} (e : AC K) (d : AH K f) (x₀ : ℝ) :
 AH K (fun x => f (x + x₀)) := by
 obtain ⟨_, _, _, z, g⟩ := Pl e
 obtain ⟨u, b, _, _, _, _, _, c, _, _, _, _, _, _, h, _, _⟩ := Pr e d
 have v : A1 (fun a => supportFun K a + deriv (deriv (supportFun K)) a) := (P7 e.2.2.1 (P9 K)).1
 refine ⟨d.1, d.2.1, d.2.2.1, P1 (supportFun K), b x₀, z, fun a => ?_⟩
 rw [g (b x₀) a]; have j := A4 (v.intervalIntegrable (μ := volume) u (b x₀)) (Zm v (b x₀) a)
 have hx : (∫ t in u..b x₀, (supportFun K t + deriv (deriv (supportFun K)) t)) = x₀ := c x₀
 dsimp only
 rw [show (∫ t in (b x₀)..a, (supportFun K t + deriv (deriv (supportFun K)) t)) + x₀ =
  ∫ t in u..a, (supportFun K t + deriv (deriv (supportFun K)) t) by linarith]
 exact h a
private lemma V9 {f b c H : ℝ → ℝ} (J : B3 f b H) (S : B3 f c H) : b = c := by
 let u : ℝ → ℝ := fun x => deriv f x / b x; let v : ℝ → ℝ := fun x => deriv f x / c x
 have n : ContDiff ℝ 1 u := J.2.2.2.2.2.2.2.1; have o : ContDiff ℝ 1 v := S.2.2.2.2.2.2.2.1
 have d : ∀ x : ℝ, 0 < b x := J.2.2.2.2.2.1; have e : ∀ x : ℝ, 0 < c x := S.2.2.2.2.2.1
 have G : ∀ x : ℝ, 0 < deriv H x := J.2.2.2.2.2.2.1.2.2.2
 have s : ∀ (z a : ℝ → ℝ), ContDiff ℝ 1 z → ContDiff ℝ 1 a → Ab (fun x => z x ^ 2 - a x ^ 2) 1 →
  (∀ x : ℝ, z x * deriv z x - a x * deriv a x = (1 + deriv H x) * (z x - a x)) →
  ∀ x : ℝ, z x ^ 2 ≤ a x ^ 2 := by
  intro z a D E h4 T; let g : ℝ → ℝ := fun x => z x ^ 2 - a x ^ 2
  have F : A1 g := (D.continuous.pow 2).sub (E.continuous.pow 2)
  obtain ⟨w, _, hb⟩ := isCompact_Icc.exists_isMaxOn
   (nonempty_Icc.mpr (zero_le_one' ℝ)) F.continuousOn
  have B : ∀ x : ℝ, g x ≤ g w := fun x => by
   let k : ℤ := Int.floor x; have hy : x - (k : ℝ) ∈ Icc 0 1 :=
    ⟨Aq.mpr (floor_le x), by linarith [Zp x]⟩
   have hp : g x = g (x - (k : ℝ)) := by simpa using (h4.int_mul k (x - (k : ℝ)))
   rw [hp]; exact hb hy
  have h8 : Aa g (2 * (z w * deriv z w - a w * deriv a w)) w := by
   exact (((D.differentiable one_ne_zero w).hasDerivAt.pow 2).sub
    ((E.differentiable one_ne_zero w).hasDerivAt.pow 2)).congr_deriv (by ring)
  have h6 : deriv g w = 0 := IsLocalMax.deriv_eq_zero (Eventually.of_forall B)
  rw [h8.deriv, T w] at h6; have h1p : 0 < 1 + deriv H w := by linarith [G w]
  have h5 : z w = a w := (by nlinarith); have X : g w = 0 := by simp [g, h5]
  intro x; have := B x; rw [X] at this; dsimp [g] at this; linarith
 have r : Ab (deriv f) 1 := Q0 J.2.1; have l : Ab u 1 := fun x => by simp [u, r x, J.2.2.2.2.1 x]
 have m : Ab v 1 := fun x => by simp [v, r x, S.2.2.2.2.1 x]
 have j (x : ℝ) : u x * deriv u x - v x * deriv v x = (1 + deriv H x) * (u x - v x) := by
  have p : deriv u x = 1 + deriv H x - f x * b x := by linarith [J.2.2.2.2.2.2.2.2.2.2.1 x]
  have q : deriv v x = 1 + deriv H x - f x * c x := by linarith [S.2.2.2.2.2.2.2.2.2.2.1 x]
  have M : u x * b x = deriv f x := div_mul_cancel₀ _ (d x).ne'
  have N : v x * c x = deriv f x := div_mul_cancel₀ _ (e x).ne'; rw [p, q]
  linear_combination f x * N - f x * M
 have C (x : ℝ) : u x = v x := by
   have h0 := s u v n o (fun t => by simp [l t, m t]) j x
   have h3 := s v u o n (fun t => by simp [l t, m t]) (fun t => by linarith [j t]) x
   have ha : u x ^ 2 = v x ^ 2 := Zo h0 h3; rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha with h | h
   · exact h
   · have R : 0 ≤ u x * v x := by
       dsimp [u, v]; rw [div_mul_div_comm, ← sq]; exact div_nonneg (Ag _) (mul_pos (d x) (e x)).le
     rw [h] at R; have h9 : v x = 0 := (by nlinarith [Ag (v x)]); rw [h, h9, neg_zero]
 have L : u = v := funext C; ext x; by_contra hne
 have h7 : ∀ᶠ y in nhds x, u y = 0 := by
   filter_upwards [(J.2.2.2.1.sub S.2.2.2.1).continuousAt.eventually_ne
     (sub_ne_zero.mpr hne)] with y hy
   have O : b y ≠ c y := fun he => hy (by simp [he])
   have U : deriv f y = 0 := by
     by_contra hd
     have := C y; dsimp [u, v] at this; rw [div_eq_div_iff (d y).ne' (e y).ne'] at this
     exact O (mul_left_cancel₀ hd this.symm)
   simp [u, U]
 have A : deriv u x = 0 := by
  have : Aa u 0 x := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h7; exact this.deriv
 have K : deriv v x = 0 := (by rw [← L, A]); have p := J.2.2.2.2.2.2.2.2.2.2.1 x
 have q := S.2.2.2.2.2.2.2.2.2.2.1 x; change deriv u x + f x * b x = 1 + deriv H x at p
 change deriv v x + f x * c x = 1 + deriv H x at q; rw [A] at p; rw [K] at q
 exact hne (mul_left_cancel₀ (J.2.2.1 x).ne' (by linarith))
private lemma Qy {z b : SP} {f : ℝ → ℝ} (j : AC z) (_ : AH z f) (H : AC b) (_ : AH b f)
 {c p : ℝ} {v g q a h r : ℝ → ℝ}
 (d : ContDiff ℝ 1 v) (D : v 0 = c)
 (B : ∀ x : ℝ, (∫ t in c..v x, (supportFun z t + deriv (deriv (supportFun z)) t)) = x)
 (n : ∀ x : ℝ, deriv v x = g x)
 (k : ∀ x : ℝ, g x = 1 / (supportFun z (v x) + deriv (deriv (supportFun z)) (v x)))
 (w : B3 f g q)
 (e : ContDiff ℝ 1 a) (F : a 0 = p)
 (o : ∀ x : ℝ, deriv a x = h x)
 (l : ∀ x : ℝ, h x = 1 / (supportFun b (a x) + deriv (deriv (supportFun b)) (a x)))
 (A : B3 f h r)
 (G : q = r) :
 AY z b := by
 subst G; have m : g = h := V9 w A; let φ : ℝ := p - c
 have C : ∀ x : ℝ, a x = v x + φ := fun x => by
  have O : ∀ y : ℝ, deriv (fun t => a t - v t) y = 0 := fun y => by
   have := ((e.differentiable one_ne_zero y).hasDerivAt.sub
    (d.differentiable one_ne_zero y).hasDerivAt).deriv
   change deriv (a - v) y = 0; rw [this, o y, n y, m, sub_self]
  have M := is_const_of_deriv_eq_zero (fun y => (e.differentiable one_ne_zero y).sub
   (d.differentiable one_ne_zero y)) O x 0
  dsimp [Pi.sub_apply] at M; rw [F, D] at M; dsimp [φ]; linarith
 refine Vf j H (φ := φ) fun N => ?_
 let x : ℝ := ∫ t in c..N, (supportFun z t + deriv (deriv (supportFun z)) t); have E : v x = N := by
  obtain ⟨i, _, _, _, _⟩ := P7 j.2.2.1 (P9 z)
  have s : StrictMono (fun u => ∫ t in c..u, (supportFun z t + deriv (deriv (supportFun z)) t)) :=
   strictMono_of_deriv_pos fun u => by
    rw [(AD (A7 i) (i.stronglyMeasurableAtFilter _ _) (Z3 i)).deriv]; exact j.2.2.2 u
  exact s.injective (B x)
 have J : 1 / (supportFun z (v x) + deriv (deriv (supportFun z)) (v x)) =
  1 / (supportFun b (a x) + deriv (deriv (supportFun b)) (a x)) := by
  rw [← k x, ← l x, m]
 rw [C x, E] at J; exact (inv_injective (by simpa only [one_div] using J)).symm
private lemma Vp {K : SP} (l : AC K) (s : AQ K) (a m : ℝ) :
    (∫ t in a..m + pi, (supportFun K t + deriv (deriv (supportFun K)) t)) =
      (∫ t in a..m, (supportFun K t + deriv (deriv (supportFun K)) t)) + 1 / 2 := by
  obtain ⟨_, _, C, _, _⟩ := Pl l; rcases s with ⟨c, hc⟩
  let e : Plane ≃ᵢ Plane :=
    { toFun := fun p => (2 : ℝ) • c - p, invFun := fun p => (2 : ℝ) • c - p
      left_inv := fun p => by module
      right_inv := fun p => by module
      isometry_toFun := fun p q => by
        simp only [edist_dist, Am]; congr 1
        rw [show ((2 : ℝ) • c - p) - ((2 : ℝ) • c - q) = -(p - q) by module, norm_neg] }
  have y : e '' K = K := by
    ext p; constructor
    · rintro ⟨q, hq, rfl⟩; simpa [e, two_smul, sub_eq_add_neg, add_assoc] using (hc q).mp hq
    · intro F; refine ⟨(2 : ℝ) • c - p, (hc p).mp F, ?_⟩
      simp [e, two_smul]
  have r (t : ℝ) : e (unitNormal t) - e 0 = unitNormal (t + pi) := by
    change ((2 : ℝ) • c - unitNormal t) - ((2 : ℝ) • c - 0) = unitNormal (t + pi); rw [Pa]; abel
  have A : K.Nonempty := l.1.2.2.1.mono AI; have B : ∀ t : ℝ, supportFun K (t + pi) =
      supportFun K t + inner ℝ ((2 : ℝ) • c) (unitNormal (t + pi)) := fun t => by
    have := V8 l.1.1 A e (φ := pi) (rev := false) (by simpa using r) t
    simp only [Bool.false_eq_true, ↓reduceIte, y] at this; convert this using 2
    simp [e, two_smul]
  let n : ℝ → ℝ := fun t => supportFun K t + deriv (deriv (supportFun K)) t
  have b : A1 n := (P7 l.2.2.1 (P9 K)).1; have g : Ab n pi := fun t => by
    let k : ℝ → ℝ := fun u => supportFun K (u + pi) - supportFun K u
    have d (u : ℝ) : k u = -(((2 : ℝ) • c) 0) * cos u - (((2 : ℝ) • c) 1) * sin u := by
      dsimp [k]; rw [B u, Pa, Zj, Pd]; simp [unitNormal, planePoint]; ring
    have w (u : ℝ) : deriv k u = (((2 : ℝ) • c) 0) * sin u -
        (((2 : ℝ) • c) 1) * cos u := by
      rw [funext d]
      exact ((((Ay u).const_mul (-(((2 : ℝ) • c) 0))).sub
        ((Az u).const_mul (((2 : ℝ) • c) 1))).congr_deriv (by ring)).deriv
    have x : deriv (deriv k) t = -k t := by
      rw [funext w, d t]
      exact ((((Az t).const_mul (((2 : ℝ) • c) 0)).sub
        ((Ay t).const_mul (((2 : ℝ) • c) 1))).congr_deriv (by ring)).deriv
    have G : deriv (deriv k) t =
        deriv (deriv (supportFun K)) (t + pi) - deriv (deriv (supportFun K)) t := by
      have D : deriv k = fun u => deriv (supportFun K) (u + pi) - deriv (supportFun K) u :=
        funext fun u => ((((l.2.2.1.differentiable (by norm_num)
          (u + pi)).hasDerivAt.comp (h := fun z => z + pi) u
          ((Aw u).add_const pi)).congr_deriv (mul_one _)).sub
          (l.2.2.1.differentiable (by norm_num) u).hasDerivAt).deriv
      have o := ((contDiff_succ_iff_deriv.mp l.2.2.1).2.2).differentiable one_ne_zero; rw [D]
      exact (((((o (t + pi)).hasDerivAt).comp (h :=
        fun z => z + pi) t ((Aw t).add_const pi)).congr_deriv (mul_one
          _)).sub (o t).hasDerivAt).deriv
    dsimp [n]; dsimp [k] at x; linarith
  have j : (∫ t in 0..pi, n t) = 1 / 2 := by
    have D := (A4 (f := n) (Zm b 0 pi) (Zm b pi (2 * pi))).symm
    have E := P4 g (fun u v => (Zm b) u v) pi; rw [show pi + pi = 2 * pi by ring] at E
    linarith
  rw [← A4 (f := n) (Zm b a m) (Zm b m (m + pi)), P4 g (fun u v => (Zm b) u v) m, j]
private lemma V4 {g h : SP} {f : ℝ → ℝ} (u : AC g) (s : AQ g) (l : AH g f)
 (v : AC h) (w : AQ h) (m : AH h f) :
 AY g h := by
 obtain ⟨B, y, G, D, _, z, q, t, _, j, b, d, _, _, _, _, n⟩ := Pr u l
 obtain ⟨C, A, H, E, _, a, r, p, _, k, c, e, _, _, _, _, o⟩ := Pr v m
 have F : D = E := funext fun x => by
  rw [d x, e x]; dsimp only; have J := t x; have K := p x; have L := Vp u s B (y x)
  have M := Vp v w C (A x); dsimp only at J K; rw [L, J, M, K]
 exact Qy u l v m z q t j b n a r k c o F
/-- Global Euclidean-congruence rigidity for centrally symmetric `C^2_+` planar
bodies: two centrally symmetric `C^2_+` unit-perimeter bodies have equivalent
rolling width profiles (up to abscissa shift and orientation reversal) if and
only if they are Euclidean-congruent. -/
theorem centrallySymmetric_rollingWidth_congruent_iff {K₁ K₂ : Set Plane} {f₁ f₂ : ℝ → ℝ}
    (hK₁ : IsC2PlusBody K₁) (hcs₁ : IsCentrallySymmetric K₁) (hf₁ : IsRollingWidthOf K₁ f₁)
    (hK₂ : IsC2PlusBody K₂) (hcs₂ : IsCentrallySymmetric K₂) (hf₂ : IsRollingWidthOf K₂ f₂) :
    SameRollingProfile f₁ f₂ ↔ AreEuclideanCongruent K₁ K₂ := by
 refine ⟨?_, Qo hK₁ hf₁ hK₂ hf₂⟩
 rintro ⟨v, hsh | href⟩
 · exact V4 hK₁ hcs₁ ((funext hsh).symm ▸ Wd hK₁ hf₁ v) hK₂ hcs₂ hf₂
 · obtain ⟨b, ⟨e, c⟩, t, hcs_imp, u⟩ := Wn hK₁ hf₁ v
   obtain ⟨a, z⟩ := V4 t (hcs_imp hcs₁) ((funext href).symm ▸ u) hK₂ hcs₂ hf₂
   exact ⟨e.trans a, by rw [← z, ← c, image_image]; rfl⟩
private def Ps (f : ℝ → ℝ) (x : ℝ) : Prop :=
 (∃ t : ℝ, 0 < t ∧ ∀ y : ℝ, |y - x| < t → y ≠ x → f x < f y) ∨
  (∃ t : ℝ, 0 < t ∧ ∀ y : ℝ, |y - x| < t → y ≠ x → f y < f x)
private lemma Wq {f h6 h7 : ℝ → ℝ} (G : A1 f) (j8 : B8 f)
 (hf : Bc h6) (hE : ∀ x : ℝ, f (h6 x) = f x)
 (ho : Bc h7) (hF : ∀ x : ℝ, f (h7 x) = f x) :
 h6 = h7 := by
 classical
 rcases j8 with ⟨hf_per, m, t, hm_pos, ht_mono, ht_last, ht_dir⟩
 have hB : ∀ {K : ℕ} (hK : 0 < K) (u : Fin (K + 1) → ℝ) {z : ℝ}, u 0 ≤ z → z < u (Fin.last K) →
  ∃ j : Fin K, u j.castSucc ≤ z ∧ z < u j.succ := fun {K} hK u {z} h0 h1 => by
  have hS : ∃ j : Fin K, z < u j.succ :=
   ⟨⟨K - 1, by omega⟩,
     by rwa [show (⟨K - 1, by omega⟩ : Fin K).succ = Fin.last K by ext; simp; omega]⟩
  let j := Fin.find (fun j : Fin K => z < u j.succ) hS; refine ⟨j, ?_, Fin.find_spec hS⟩
  by_cases hj : j.1 = 0
  · rwa [show j.castSucc = 0 by ext; exact hj]
  · simpa [show (⟨j.1 - 1, by omega⟩ : Fin K).succ = j.castSucc by ext; simp; omega] using
      not_lt.mp (Fin.find_min hS (show (⟨j.1 - 1, by omega⟩ : Fin K) < j from
        Fin.mk_lt_mk.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hj) Nat.one_pos)))
 have hC : ∀ {z : ℝ}, z ∈ Ico (t 0) (t 0 + 1) → ∃ j : Fin m, t j.castSucc ≤ z ∧ z < t j.succ :=
  fun hz => hB hm_pos t hz.1 (ht_last.symm ▸ hz.2)
 have hD : ∀ (j : Fin m) {u v : ℝ}, u ∈ Icc (t j.castSucc) (t j.succ) →
  v ∈ Icc (t j.castSucc) (t j.succ) → u < v → f u ≠ f v :=
  fun j {u v} hu hv h => (ht_dir j).elim (fun hm => (hm hu hv h).ne) (fun ha => (ha hu hv h).ne')
 have hG : ∀ (k : ℤ) (z : ℝ), f (z + k) = f z := fun k z => by simpa using hf_per.int_mul k z
 have H : ∀ (k : ℤ) (z : ℝ), f (z - k) = f z := fun k z => by
  simpa [AE] using (hf_per.int_mul k (z - k)).symm
 have hX : ∀ x ∈ Ico (t 0) (t 0 + 1), Ps f x → ∃ j : Fin m, x = t j.castSucc := fun x hx he => by
  obtain ⟨j, h1, h2⟩ := hC hx; rcases Zd h1 with heq | h1; · exact ⟨j, heq.symm⟩
  exfalso
  have M : ∀ {D : ℝ}, 0 < D → (∀ y, |y - x| < D → y ≠ x → f x < f y) ∨
   (∀ y, |y - x| < D → y ≠ x → f y < f x) → False := fun {D} l hh => by
   let r := min (D / 2) (min (x - t j.castSucc) (t j.succ - x))
   have hr : 0 < r := lt_min (Zg l) (lt_min (Ao.mpr h1) (Ao.mpr h2))
   have hW : r ≤ x - t j.castSucc := (At _ _).trans (Ap _ _)
   have j2 : r ≤ t j.succ - x := (At _ _).trans (At _ _)
   have j3 : r < D := (Ap _ _).trans_lt (half_lt_self l)
   have d1 : |(x - r) - x| < D := by simpa [An hr] using j3
   have d2 : |(x + r) - x| < D := by simpa [An hr] using j3
   have m1 : x - r ∈ Icc (t j.castSucc) (t j.succ) := ⟨by linarith, by linarith⟩
   have mx : x ∈ Icc (t j.castSucc) (t j.succ) := ⟨h1.le, h2.le⟩
   have m2 : x + r ∈ Icc (t j.castSucc) (t j.succ) := ⟨by linarith, by linarith⟩
   rcases ht_dir j with hm | ha <;> rcases hh with hh | hh
   · linarith [hm m1 mx (by linarith), hh (x - r) d1 (by linarith)]
   · linarith [hm mx m2 (by linarith), hh (x + r) d2 (by linarith)]
   · linarith [ha mx m2 (by linarith), hh (x + r) d2 (by linarith)]
   · linarith [ha m1 mx (by linarith), hh (x - r) d1 (by linarith)]
  exact he.elim (fun ⟨D, l, h⟩ => M l (Or.inl h)) (fun ⟨D, l, h⟩ => M l (Or.inr h))
 have J : ∀ (x : ℝ) (k : ℤ), Ps f (x + k) ↔ Ps f x := by
  have j4 : ∀ (x : ℝ) (k : ℤ), Ps f x → Ps f (x + k) := fun x k h => h.imp
   (fun ⟨D, l, hm⟩ => ⟨D, l, fun y w T => by
    have := hm (y - k) (by rwa [show y - k - x = y - (x + k) by ring]) (fun e => T (by
      linarith))
    rw [H k] at this; rwa [hG k]⟩)
   (fun ⟨D, l, hm⟩ => ⟨D, l, fun y w T => by
    have := hm (y - k) (by rwa [show y - k - x = y - (x + k) by ring]) (fun e => T (by
      linarith))
    rw [H k] at this; rwa [hG k]⟩)
  exact fun x k => ⟨fun h => by simpa using j4 (x + k) (-k) h, j4 x k⟩
 have h8 (z) : ∃ D > 0, ∀ y ∈ Ioo z (z + D), f y ≠ f z := by
  let k := Int.floor (z - t 0); obtain ⟨j, h1, h2⟩ := hC (z := z - k)
   ⟨by linarith [floor_le (z - t 0)], by linarith [Zp (z - t 0)]⟩
  refine ⟨t j.succ - (z - k), Ao.mpr h2, fun y w => ?_⟩
  rw [← H k y, ← H k z]
  exact (hD j ⟨h1, h2.le⟩ ⟨by linarith [w.1], by linarith [w.2]⟩ (by linarith [w.1])).symm
 have j7 (x) : ∃ D > 0, ∀ y, |y - x| < D → y ≠ x → f y ≠ f x := by
  obtain ⟨h5, hM, hr⟩ := h8 x; let k := Int.floor (t 0 - x) + 1; let B := x + k
  have hz : B ∈ Ioc (t 0) (t 0 + 1) :=
   ⟨by dsimp [B, k]; push_cast; linarith [lt_floor_add_one (t 0 - x)],
     by dsimp [B, k]; push_cast; linarith [floor_le (t 0 - x)]⟩
  obtain ⟨r, hW, j2⟩ := hB hm_pos (fun i => -t i.rev) (z := -B)
   (by simp [ht_last, hz.2]) (by simpa using hz.1)
  let j : Fin m := r.rev
  have j0 : t j.castSucc < B := by simpa [j, Fin.rev_succ] using neg_lt_neg j2
  have jf : B ≤ t j.succ := by simpa [j, Fin.rev_castSucc] using neg_le_neg hW
  refine ⟨min (B - t j.castSucc) h5, lt_min (Ao.mpr j0) hM, fun y w hne => ?_⟩
  rw [abs_lt] at w; rcases lt_or_gt_of_ne hne with hH | hgt
  · rw [← hG k y, ← hG k x]
    exact hD j ⟨by dsimp [B] at *; linarith [w.1, Ap (B - t j.castSucc) h5],
      by dsimp [B] at *; linarith⟩ ⟨j0.le, jf⟩ (by linarith)
  · exact hr y ⟨hgt, by linarith [w.2, At (B - t j.castSucc) h5]⟩
 have R : ∀ {a b c : ℝ}, a < b → ¬ ∀ y ∈ Icc a b, f y = c := fun {a b c} hab hc => by
  obtain ⟨D, l, hr⟩ := h8 a; let y := a + min (b - a) (D / 2)
  have w : 0 < min (b - a) (D / 2) := lt_min (Ao.mpr hab) (Zg l)
  exact hr y ⟨by dsimp [y]; linarith, by dsimp [y]; linarith [At (b - a) (D / 2)]⟩
    ((hc y ⟨by dsimp [y]; linarith, by dsimp [y]; linarith [Ap (b - a) (D / 2)]⟩).trans
      (hc a ⟨le_rfl, hab.le⟩).symm)
 have F : ∀ {x : ℝ} {r : ℝ}, 0 < r →
  ((∀ y, |y - x| < r → f x ≤ f y) ∨ (∀ y, |y - x| < r → f y ≤ f x)) → Ps f x :=
  fun {x r} hr hh => by
   obtain ⟨D, l, hi⟩ := j7 x; have hm := lt_min hr l
   exact hh.imp (fun h => ⟨_, hm, fun y w T => Zq (h y (w.trans_le (Ap _ _)))
    (hi y (w.trans_le (At _ _)) T).symm⟩)
    (fun h => ⟨_, hm, fun y w T => Zq (h y (w.trans_le (Ap _ _))) (hi y (w.trans_le (At _ _)) T)⟩)
 let E : Finset ℝ := (Finset.univ.image fun j : Fin m => t j.castSucc).filter (Ps f)
 have C (x) : x ∈ E ↔ x ∈ Ico (t 0) (t 0 + 1) ∧ Ps f x := by
  simp only [E, mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨j, h⟩, he⟩ => ⟨h ▸ ⟨(Zv ht_mono) (Fin.zero_le _),
   ht_last ▸ ht_mono (Fin.castSucc_lt_last j)⟩, he⟩,
   fun ⟨hx, he⟩ => ⟨(hX x hx he).imp fun _ => Eq.symm, he⟩⟩
 have hE2 : 2 ≤ E.card := by
  obtain ⟨p, hp, hI⟩ := isCompact_Icc.exists_isMaxOn (s := Icc (t 0) (t 0 + 1))
   ⟨t 0, le_rfl, by linarith⟩ (Z6 G)
  obtain ⟨q, hq, hJ⟩ := isCompact_Icc.exists_isMinOn (s := Icc (t 0) (t 0 + 1))
   ⟨t 0, le_rfl, by linarith⟩ (Z6 G)
  have jc : ∀ {z : ℝ}, z ∈ Icc (t 0) (t 0 + 1) → (∀ y ∈ Icc (t 0) (t 0 + 1), f y ≤ f z) →
   let z' := if z = t 0 + 1 then t 0 else z
   z' ∈ Ico (t 0) (t 0 + 1) ∧ ∀ y, f y ≤ f z' := fun {z} hz hm => by
   refine
    ⟨by split_ifs with h; exacts [⟨le_rfl, by
          linarith⟩, ⟨hz.1, Zq hz.2 h⟩], fun y => ?_⟩
   have jb : f (if z = t 0 + 1 then t 0 else z) = f z := by
     split_ifs with h; exacts [(h.symm ▸ hf_per (t 0)).symm, rfl]
   rw [jb, ← H (Int.floor (y - t 0)) y]
   exact hm _ ⟨by linarith [floor_le (y - t 0)], by linarith [lt_floor_add_one (y - t 0)]⟩
  obtain ⟨jh, j1⟩ := jc (z := p) hp fun y w => hI w
  have hV : let q' := if q = t 0 + 1 then t 0 else q
      q' ∈ Ico (t 0) (t 0 + 1) ∧ ∀ y, f q' ≤ f y :=
    ⟨by split_ifs with h; exacts [⟨le_rfl, by
          linarith⟩, ⟨hq.1, Zq hq.2 h⟩], fun y => by
       rw [show f (if q = t 0 + 1 then t 0 else q) = f q by
         split_ifs with h; exacts [(h.symm ▸ hf_per (t 0)).symm, rfl],
         ← H (Int.floor (y - t 0)) y]
       exact hJ ⟨by linarith [floor_le (y - t 0)], by linarith [lt_floor_add_one (y - t 0)]⟩⟩
  exact one_lt_card.mpr ⟨_, (C _).mpr ⟨jh, F one_pos (Or.inr fun y _ => j1 y)⟩,
   _, (C _).mpr ⟨hV.1, F one_pos (Or.inl fun y _ => hV.2 y)⟩,
   fun he => R (by linarith : t 0 < t 0 + 1) fun y _ => le_antisymm (j1 y) (he ▸ hV.2 y)⟩
 set N := E.card; have hR : 0 < N := (by omega); have X : (0 : ℤ) < N := by exact_mod_cast hR
 let eO : Fin N ↪o ℝ := E.orderEmbOfFin rfl
 have h4 : ∀ n : ℤ, (n % (N : ℤ)).toNat < N := fun n => by
  have := Int.emod_lt_of_pos n X; have := Int.emod_nonneg n X.ne'; omega
 let A : ℤ → ℝ := fun n => eO ⟨(n % N).toNat, h4 n⟩ + ((n / (N : ℤ) : ℤ) : ℝ)
 have S : ∀ n : ℤ, A (n + N) = A n + 1 := fun n => by
  simp [A, Int.add_emod_right, Int.add_ediv_of_dvd_right (dvd_refl (N : ℤ)), Int.ediv_self X.ne',
    add_assoc]
 have O : ∀ n : ℤ, A n < A (n + 1) := fun n => by
   set q := n / (N : ℤ); set r := n % (N : ℤ)
   have hr0 := Int.emod_nonneg n X.ne'; have hW := Int.emod_lt_of_pos n X
   have hd : n = N * q + r := (Int.mul_ediv_add_emod n N).symm; by_cases hl : r + 1 < N
   · have h1 : (n + 1) % N = r + 1 := by
       rw [hd, add_assoc, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) hl]
     have h2 : (n + 1) / N = q := by
       rw [hd, add_assoc, Int.mul_add_ediv_left _ _ X.ne',
         Int.ediv_eq_zero_of_lt (by omega) hl, add_zero]
     simp only [A, h1, h2]
     linarith [show eO ⟨r.toNat, by omega⟩ < eO ⟨(r + 1).toNat, by omega⟩ from
       eO.strictMono (Fin.mk_lt_mk.mpr (by omega))]
   · have jg : n + 1 = N * (q + 1) := by linarith
     simp only [A, jg, Int.mul_emod_right, Int.mul_ediv_cancel_left _ X.ne', Int.toNat_zero]
     have m1 : eO ⟨r.toNat, h4 n⟩ < t 0 + 1 := ((C _).mp (E.orderEmbOfFin_mem rfl _)).1.2
     have m0 : t 0 ≤ eO ⟨0, hR⟩ := ((C _).mp (E.orderEmbOfFin_mem rfl _)).1.1; push_cast; linarith
 have a0 : StrictMono A := strictMono_int_of_lt_succ O
 have L (x) : Ps f x ↔ ∃ n : ℤ, A n = x := ⟨fun he => by
  let k := Int.floor (x - t 0)
  obtain ⟨i, hi⟩ : x - k ∈ Set.range eO := (E.range_orderEmbOfFin rfl).symm ▸ (C _).mpr
   ⟨⟨by linarith [floor_le (x - t 0)], by linarith [Zp (x - t 0)]⟩,
    by simpa [sub_eq_add_neg] using (J x (-k)).mpr he⟩
  refine ⟨N * k + i.1, ?_⟩
  have h1 : (N * k + (i.1 : ℤ)) % N = i.1 := by
   rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.2)]
  have h2 : (N * k + (i.1 : ℤ)) / N = k := by
   rw [Int.mul_add_ediv_left _ _ X.ne',
    Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast i.2), add_zero]
  simp [A, h1, h2, hi],
  fun ⟨n, h⟩ => h ▸ (J _ (n / N)).mpr ((C _).mp (E.orderEmbOfFin_mem rfl _)).2⟩
 have hL : ∀ n : ℤ, InjOn f (Icc (A n) (A (n + 1))) := fun n u hu v hv hfv => by
  have hw : ∀ {a b : ℝ}, a ∈ Icc (A n) (A (n + 1)) → b ∈ Icc (A n) (A (n + 1)) →
   a < b → f a ≠ f b := fun {a b} ha hb hab hfe => by
   obtain ⟨p, hp, hI⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab.le⟩ (Z6 G)
   obtain ⟨q, hq, hJ⟩ := isCompact_Icc.exists_isMinOn ⟨a, le_rfl, hab.le⟩ (Z6 G)
   have M : ∀ {z : ℝ}, z ∈ Ioo a b → Ps f z → False := fun hz he => by
    obtain ⟨k, rfl⟩ := (L _).mp he; have : n < k := a0.lt_iff_lt.mp (ha.1.trans_lt hz.1)
    have : k < n + 1 := a0.lt_iff_lt.mp (hz.2.trans_le hb.2); omega
   by_cases hgt : f a < f p
   · have hT : p ∈ Ioo a b := ⟨Zq hp.1 fun e => hgt.ne (e ▸ rfl),
        Zq hp.2 fun e => hgt.ne (by rw [e, hfe])⟩
     exact M hT (F (lt_min (Ao.mpr hT.1) (Ao.mpr hT.2))
       (Or.inr fun y w => hI ⟨by linarith [(abs_lt.mp w).1, Ap (p - a) (b - p)],
         by linarith [(abs_lt.mp w).2, At (p - a) (b - p)]⟩))
   · have hH : f q < f a := not_le.mp fun hs => R hab fun y w =>
       le_antisymm ((hI w).trans (not_lt.mp hgt)) (hs.trans (hJ w))
     have hU : q ∈ Ioo a b := ⟨lt_of_le_of_ne hq.1 fun e => hH.ne' (e ▸ rfl),
        lt_of_le_of_ne hq.2 fun e => hH.ne' (by rw [e, hfe])⟩
     exact M hU (F (lt_min (Ao.mpr hU.1) (Ao.mpr hU.2))
       (Or.inl fun y w => hJ ⟨by linarith [(abs_lt.mp w).1, Ap (q - a) (b - q)],
         by linarith [(abs_lt.mp w).2, At (q - a) (b - q)]⟩))
  exact (lt_trichotomy u v).elim (fun h => (hw hu hv h hfv).elim)
   (fun h => h.elim id fun h => (hw hv hu h hfv.symm).elim)
 have h9 : ∀ {U : ℝ → ℝ}, Bc U → (∀ x, f (U x) = f x) →
  ∃ d : ℤ, 2 * d = N ∧ ∀ n : ℤ, U (A n) = A (n + d) :=
  fun {U} ⟨hcd, _, hinv, hpos⟩ hN => by
   have hm := strictMono_of_deriv_pos hpos; have hY : ∀ x, Ps f (U x) → Ps f x := fun x he => by
    have hw : ∀ {D : ℝ}, 0 < D → ∃ η > 0, ∀ y, |y - x| < η → y ≠ x →
     |U y - U x| < D ∧ U y ≠ U x := fun {D} l => by
     obtain ⟨η, ht, hc⟩ := Metric.continuousAt_iff.mp hcd.continuous.continuousAt D l
     exact ⟨η, ht, fun y w T => ⟨by simpa [Ar] using hc (by rwa [Ar]), hm.injective.ne T⟩⟩
    exact he.imp (fun ⟨D, l, h⟩ => let ⟨η, ht, hk⟩ := hw l
     ⟨η, ht, fun y w T => by simpa [hN] using h _ (hk y w T).1 (hk y w T).2⟩)
      (fun ⟨D, l, h⟩ => let ⟨η, ht, hk⟩ := hw l
        ⟨η, ht, fun y w T => by simpa [hN] using h _ (hk y w T).1 (hk y w T).2⟩)
   have hQ : ∀ x, Ps f x ↔ Ps f (U x) := fun x =>
    ⟨fun hx => hY (U x) (by rw [hinv]; simpa only [Int.cast_one] using (J x 1).mpr hx), hY x⟩
   choose g hg using fun n => (L (U (A n))).mp ((hQ _).mp ((L _).mpr ⟨n, rfl⟩))
   have hZ (n) : g (n + 1) = g n + 1 := by
    have hH : g n < g (n + 1) := a0.lt_iff_lt.mp (by rw [hg, hg]; exact hm (O n))
    by_contra hne
    have h1 : U (A n) < A (g n + 1) := hg n ▸ a0 (by omega)
    have h2 : A (g n + 1) < U (A (n + 1)) := hg (n + 1) ▸ a0 (by omega)
    obtain ⟨y, _, w⟩ := B2 (O n).le hcd.continuous.continuousOn ⟨h1.le, h2.le⟩
    obtain ⟨k, rfl⟩ := (L y).mp ((hQ y).mpr ((L _).mpr ⟨g n + 1, w.symm⟩))
    have : n < k := a0.lt_iff_lt.mp (hm.lt_iff_lt.mp (w.symm ▸ h1))
    have : k < n + 1 := a0.lt_iff_lt.mp (hm.lt_iff_lt.mp (w.symm ▸ h2)); omega
   have hs : ∀ n : ℤ, g n = n + g 0 := fun n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih => rw [hZ, ih]; ring
    | pred k ih =>
     have := hZ (-(k : ℤ) - 1); rw [show -(k : ℤ) - 1 + 1 = -k by ring, ih] at this; linarith
   refine ⟨g 0, ?_, fun n => by rw [← hg n, hs n]⟩
   have h1 : A (0 + g 0 + g 0) = A (0 + N) := by rw [← hs (0 + g 0), hg, ← hs 0, hg, hinv, S]
   linarith [a0.injective h1]
 obtain ⟨h3, ji, j9⟩ := h9 hf hE; obtain ⟨j6, jj, ja⟩ := h9 ho hF; obtain rfl : h3 = j6 := by omega
 ext x; have hP : ∀ m : ℤ, A (N * m) = A 0 + m := fun m => by
  induction m using Int.induction_on with
  | zero => simp
  | succ j ih => rw [mul_add, Zr, S, ih]; push_cast; ring
  | pred j ih =>
   have := S (N * (-(j : ℤ) - 1))
   rw [show (N : ℤ) * (-j - 1) + N = N * (-j) by ring, ih] at this; push_cast at this ⊢; linarith
 let k := Int.floor (x - A 0)
 obtain ⟨j, jd, je⟩ := hB hR (fun i : Fin (N + 1) => A (N * k + i.1)) (z := x)
  (by dsimp; rw [add_zero, hP k]; linarith [floor_le (x - A 0)])
  (by dsimp; rw [S, hP k]; linarith [lt_floor_add_one (x - A 0)])
 let n : ℤ := N * k + j.1; have T : x ∈ Icc (A n) (A (n + 1)) :=
  ⟨jd, by simpa [n, add_assoc] using je.le⟩
 have hO : ∀ {U : ℝ → ℝ}, Bc U → (∀ r, U (A r) = A (r + h3)) →
  U x ∈ Icc (A (n + h3)) (A (n + h3 + 1)) := fun j5 hA =>
  ⟨hA n ▸ (strictMono_of_deriv_pos j5.2.2.2).monotone T.1,
   by rw [add_right_comm, ← hA]; exact (strictMono_of_deriv_pos j5.2.2.2).monotone T.2⟩
 exact hL (n + h3) (hO hf j9) (hO ho ja) (by rw [hE, hF])
private lemma Yc (f : ℝ → ℝ) (h : B8 f) (x₀ : ℝ) : B8 (fun x => f (x + x₀)) := by
 rcases h with ⟨hper, m, t, hm, ht, hlast, hdir⟩
 refine ⟨fun x => by dsimp only; rw [add_right_comm, hper],
   m, fun i => t i - x₀, hm, fun i j hij => sub_lt_sub_right (ht hij) x₀,
   by dsimp only; rw [hlast]; ring, fun j => ?_⟩
 rcases hdir j with hmo | han
 · exact Or.inl fun u hu v hv huv =>
  hmo ⟨by linarith [hu.1], by linarith [hu.2]⟩
      ⟨by linarith [hv.1], by linarith [hv.2]⟩ (by linarith)
 · exact Or.inr fun u hu v hv huv =>
  han ⟨by linarith [hu.1], by linarith [hu.2]⟩
      ⟨by linarith [hv.1], by linarith [hv.2]⟩ (by linarith)
private lemma Ya (f : ℝ → ℝ) (h : B8 f) (x₀ : ℝ) : B8 (fun x => f (-x + x₀)) := by
 rcases h with ⟨hper, m, t, hm, ht, hlast, hdir⟩
 refine ⟨fun x => by
  dsimp only; have b := hper (-x + x₀ - 1); rw [AE] at b
  rw [show -(x + 1) + x₀ = -x + x₀ - 1 by ring, ← b],
   m, fun i => x₀ - t i.rev, hm, fun i j hij => sub_lt_sub_left (ht (Fin.rev_lt_rev.mpr hij)) x₀,
   by dsimp only; rw [Fin.rev_last, Fin.rev_zero, hlast]; ring, fun j => ?_⟩
 let jr : Fin m := j.rev; have z : j.castSucc.rev = jr.succ := by
  ext; simp only [jr, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
 have a : j.succ.rev = jr.castSucc := by
  ext; simp only [jr, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
 rcases hdir jr with hmo | han
 · refine Or.inr fun u hu v hv huv => ?_
   simp only [z, a] at hu hv; exact hmo ⟨by linarith [hv.2], by linarith [hv.1]⟩
     ⟨by linarith [hu.2], by linarith [hu.1]⟩ (by linarith)
 · refine Or.inl fun u hu v hv huv => ?_
   simp only [z, a] at hu hv; exact han ⟨by linarith [hv.2], by linarith [hv.1]⟩
     ⟨by linarith [hu.2], by linarith [hu.1]⟩ (by linarith)
/-- Global Euclidean-congruence rigidity for general (not necessarily symmetric)
piecewise strictly monotone `C^2_+` rolling width functions: if `f_1` is piecewise
strictly monotone and realized by a `C^2_+` unit-perimeter body `K_1`, then any
`C^2_+` unit-perimeter body `K_2` has rolling width equivalent to `f_1` if and
only if `K_1` and `K_2` are Euclidean-congruent. -/
theorem piecewiseStrictlyMonotone_rollingWidth_congruent_iff {K₁ K₂ : Set Plane}
    {f₁ f₂ : ℝ → ℝ} (hK₁ : IsC2PlusBody K₁) (hf₁ : IsRollingWidthOf K₁ f₁)
    (hpwm : IsPiecewiseStrictlyMonotonePeriodic f₁)
    (hK₂ : IsC2PlusBody K₂) (hf₂ : IsRollingWidthOf K₂ f₂) :
    SameRollingProfile f₁ f₂ ↔ AreEuclideanCongruent K₁ K₂ := by
 refine ⟨?_, Qo hK₁ hf₁ hK₂ hf₂⟩
 have h : ∀ (A B : SP) (f : ℝ → ℝ), AC A → AH A f → AC B → AH B f → B8 f →
  AY A B := by
  intro A B f K s L w y; obtain ⟨F, D, H, q, _, v, k, j, _, d, a, _, _, _, _, _, t⟩ := Pr K s
  obtain ⟨G, E, J, r, _, z, l, _, _, g, b, _, _, _, _, _, u⟩ := Pr L w
  have C : q = r := Wq t.1.continuous y t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.1
    u.2.2.2.2.2.2.1 u.2.2.2.2.2.2.2.2.1
  exact Qy K s L w v k j d a t z l g b u C
 rintro ⟨c, hsh | href⟩
 · exact h K₁ K₂ f₂ hK₁ ((funext hsh).symm ▸ Wd hK₁ hf₁ c) hK₂ hf₂
     ((funext hsh).symm ▸ Yc f₁ hpwm c)
 · obtain ⟨o, ⟨e, M⟩, m, _, n⟩ := Wn hK₁ hf₁ c
   obtain ⟨x, p⟩ := h o K₂ f₂ m ((funext href).symm ▸ n) hK₂ hf₂ ((funext href).symm ▸ Ya f₁ hpwm c)
   exact ⟨e.trans x, by rw [← p, ← M, image_image]; rfl⟩
private lemma Wt {g : ℝ → ℝ} (z : ∀ v, g (v + pi) = -g v) (m : ℤ) (v : ℝ) :
 g (v + m * pi) = (-1 : ℝ) ^ m * g v := by
 induction m using Int.induction_on with
 | zero => simp
 | succ n ih =>
  rw [show v + ((n : ℤ) + 1 : ℤ) * pi = v + ((n : ℤ) : ℝ) * pi + pi by
   push_cast; ring, z, ih, zpow_add₀ (by norm_num)]; ring
 | pred n ih =>
  have := z (v + (-(n : ℤ) - 1 : ℤ) * pi)
  rw [show v + (-(n : ℤ) - 1 : ℤ) * pi + pi = v + (-(n : ℤ) : ℤ) * pi by
   push_cast; ring, ih] at this
  rw [zpow_sub_one₀ (by norm_num), inv_neg, inv_one]; linarith
private lemma Vx {z j : ℝ} (U : z < j) (hd : j - z < pi) :
 ∃ n : ℝ → ℝ, A1 n ∧ (∀ d : ℝ, n (d + pi) = -n d) ∧ (∀ d ∈ Icc j (z + pi), n d = 0) ∧
  (∫ d in z..j, n d) = 0 ∧
  (∫ d in 0..pi, n d * cos d) = 0 ∧
  (∫ d in 0..pi, n d * sin d) = 0 ∧
  0 < ∫ d in 0..2 * pi, n d ^ 2 := by
 let y := j - z; have F : 0 < y := Ao.mpr U; let o := pi / y; have E : 0 < o := Zc A5 F
 have C : o * y = pi := div_mul_cancel₀ _ F.ne'
 let J := fun u => o * (10 * cos (1 * o * u) - 15 * cos (3 * o * u) + 5 * cos (5 * o * u))
 let K := fun u => -(o ^ 2) * (10 * sin (1 * o * u) - 45 * sin (3 * o * u) + 25 * sin (5 * o * u))
 let R := fun u => -(o ^ 3) * (10 * cos (1 * o * u) - 135 * cos (3 * o * u) + 125 * cos (5 * o * u))
 let e := fun u => R u + J u
 have X (u) : Aa J (K u) u := (((((Pt (1 * o) u).const_mul 10).sub
  ((Pt (3 * o) u).const_mul 15)).add
  ((Pt (5 * o) u).const_mul 5)).const_mul o).congr_deriv (by dsimp [K]; ring)
 have O (u) : Aa K (R u) u := (((((Ph (1 * o) u).const_mul 10).sub
  ((Ph (3 * o) u).const_mul 45)).add
  ((Ph (5 * o) u).const_mul 25)).const_mul (-(o ^ 2))).congr_deriv
  (by dsimp [R]; ring)
 have w : sin (3 * pi) = 0 ∧ sin (5 * pi) = 0 ∧ cos (3 * pi) = -1 ∧ cos (5 * pi) = -1 :=
  ⟨by simpa using sin_nat_mul_pi 3, by simpa using sin_nat_mul_pi 5,
    by rw [show 3 * pi = pi + 2 * pi by ring, Z8, cos_pi],
      by rw [show 5 * pi = pi + (2 : ℕ) * (2 * pi) by push_cast; ring, cos_periodic.nat_mul 2,
        cos_pi]⟩
 have m : J 0 = 0 ∧ J y = 0 ∧ K 0 = 0 ∧ K y = 0 ∧ e 0 = 0 ∧ e y = 0 := by
  simp only [e, J, K, R, mul_assoc, mul_zero, one_mul, C, cos_zero, sin_zero, cos_pi, sin_pi, w.1,
   w.2.1, w.2.2.1, w.2.2.2]; norm_num
 have s : Continuous e := by unfold e R J; fun_prop
 let b := fun u => if u ≤ 0 then 0 else if u ≤ y then e u else 0
 have h6 : Continuous b := Continuous.if_le Z4 (Continuous.if_le s Z4 continuous_id Z4
   fun u D => by rw [D, m.2.2.2.2.2])
  continuous_id Z4 fun u D => by simp [D, F.le, m.2.2.2.2.1]
 have B u (D : u ∈ Icc (0 : ℝ) y) : b u = e u := by
  rcases Zd D.1 with rfl | hp
  · simp [b, m.2.2.2.2.1]
  · simp [b, hp.not_ge, D.2]
 let n := fun d => (-1 : ℝ) ^ Int.floor ((d - z) / pi) * b (d - z - Int.floor ((d - z) / pi) * pi)
 have q (d) : n (d + pi) = -n d := by
  dsimp [n]
  rw [show (d + pi - z) / pi = (d - z) / pi + (1 : ℤ) by
   push_cast; field_simp [AN]; ring, Int.floor_add_intCast,
   zpow_add₀ (by norm_num), show d + pi - z - ((Int.floor ((d - z) / pi) + 1 : ℤ) : ℝ) * pi =
     d - z - Int.floor ((d - z) / pi) * pi by push_cast; ring]; ring
 have A d (p : d ∈ Ico z (z + pi)) : n d = b (d - z) := by
  have : Int.floor ((d - z) / pi) = 0 := floor_eq_iff.mpr
   ⟨by simpa using div_nonneg (by linarith [p.1]) A5.le,
     by simpa using (div_lt_one A5).mpr (by linarith [p.2])⟩
  simp [n, this]
 have G d (p : d ∈ Icc j (z + pi)) : n d = 0 := by
  rcases Zd p.2 with rfl | hlt
  · rw [q, A z ⟨le_rfl, by linarith [pi_pos]⟩]; simp [b]
  · rw [A d ⟨U.le.trans p.1, hlt⟩]; rcases Zd p.1 with rfl | hgt
    · rw [B y ⟨F.le, le_rfl⟩, m.2.2.2.2.2]
    · simp [b, (show 0 < d - z by linarith).not_ge, (show y < d - z by linarith).not_ge]
 have h5 d (p : d ∈ Ioo (j - pi) (z + pi)) : n d = b (d - z) := by
  by_cases h : z ≤ d
  · exact A d ⟨h, p.2⟩
  · rw [show b (d - z) = 0 from if_pos (by linarith)]
    linarith [q d, G (d + pi) ⟨by linarith [p.1], by linarith⟩]
 have N : A1 n := continuous_iff_continuousAt.mpr fun d => by
  let k := Int.floor ((d - z) / pi); let u := d - k * pi; have D : u ∈ Ioo (j - pi) (z + pi) :=
   ⟨by linarith [(le_div_iff₀ A5).mp (floor_le ((d - z) / pi))],
     by linarith [(div_lt_iff₀ A5).mp (Zp ((d - z) / pi))]⟩
  have h7 : ContinuousAt n u := ((h6.comp (continuous_id.sub Z4)).continuousAt).congr
   (eventually_of_mem (Ioo_mem_nhds D.1 D.2) fun v hv => (h5 v hv).symm)
  rw [show n = fun t => (-1 : ℝ) ^ k * n (t - k * pi) from funext fun t => by
   simpa using Wt q k (t - k * pi)]
  exact continuousAt_const.mul (ContinuousAt.comp (g := n) h7 (continuous_id.sub Z4).continuousAt)
 have M : ∀ g : ℝ → ℝ, (∫ d in z..j, n d * g d) = ∫ u in 0..y, e u * g (u + z) := fun g => by
  have S := Af (fun d => n d * g d) z (a := 0) (b := y)
  rw [zero_add, show y + z = j by dsimp [y]; ring] at S; rw [← S]; exact A2 fun u D => by
   rw [uIcc_of_le F.le] at D; rw [A _ ⟨by linarith [D.1], by linarith [D.2]⟩, add_sub_cancel_right,
    B u D]
 have h8 : (∫ d in z..j, n d) = 0 := by
  have h0 := M fun _ => 1; simp only [mul_one] at h0
  exact h0.trans ((Ah (f := fun u => K u + (10 * sin (1 * o * u) - 5 * sin (3 * o * u) +
   sin (5 * o * u)))
   (fun u _ => ((O u).add ((((Ph (1 * o) u).const_mul 10).sub ((Ph (3 * o) u).const_mul 5)).add
    (Ph (5 * o) u))).congr_deriv (by dsimp [e, J]; ring))
   (A7 s)).trans
   (by simp [mul_assoc, C, m.2.2.1, m.2.2.2.1, sin_pi, w.1, w.2.1]))
 have H : ∀ g P : ℝ → ℝ, A1 g → (∀ d, g (d + pi) = -g d) →
  (∀ u, Aa P (e u * g (u + z)) u) → P 0 = 0 → P y = 0 →
  (∫ d in 0..pi, n d * g d) = 0 := fun g P hgc hga hPd hP0 hP1 => by
  have hp := P4 (f := fun d => n d * g d) (T := pi) (fun d => by dsimp; rw [q, hga, neg_mul_neg])
    (fun u v => ((by fun_prop : A1 fun x => n x * g x).intervalIntegrable) u v) z
  rw [← hp, ← A4 (((by fun_prop : A1 fun x => n x * g x).intervalIntegrable) z j)
      (((by fun_prop : A1 fun x => n x * g x).intervalIntegrable) j (z + pi)), M g,
    Ah (fun u _ => hPd u)
      ((A7 (s.mul (hgc.comp (by fun_prop))))), hP1, hP0, sub_self, ZF,
    (A2 fun d p => by
      rw [uIcc_of_le (by linarith)] at p; exact show n d * g d = 0 by simp [G d p]).trans
    integral_zero]
 have L : ∀ u, Aa (fun t => cos (t + z)) (-sin (u + z)) u ∧
  Aa (fun t => sin (t + z)) (cos (u + z)) u := fun u =>
  ⟨((Ay _).comp u ((Aw u).add_const z)).congr_deriv (by simp),
   ((Az _).comp u ((Aw u).add_const z)).congr_deriv (by simp)⟩
 have h9 := H cos (fun u => K u * cos (u + z) + J u * sin (u + z)) AF Z7
  (fun u => (((O u).mul (L u).1).add ((X u).mul (L u).2)).congr_deriv
   (by dsimp [e]; ring)) (by simp [m.1, m.2.2.1]) (by simp [m.2.1, m.2.2.2.1])
 have ha := H sin (fun u => K u * sin (u + z) - J u * cos (u + z)) As ZB
  (fun u => (((O u).mul (L u).2).sub ((X u).mul (L u).1)).congr_deriv
   (by dsimp [e]; ring)) (by simp [m.1, m.2.2.1]) (by simp [m.2.1, m.2.2.2.1])
 refine ⟨n, N, q, G, h8, h9, ha, ?_⟩
 let l := y / 6 + z; have h1 : n l ≠ 0 := by
  rw [A l ⟨by dsimp [l]; linarith, by dsimp [l]; linarith⟩, add_sub_cancel_right,
    B _ ⟨by linarith, by linarith⟩]
  simp only [e, R, J, mul_assoc, one_mul, show o * (y / 6) = pi / 6 by
   rw [← mul_div_assoc, C], show 3 * (pi / 6) = pi / 2 by ring, cos_pi_div_two,
   show 5 * (pi / 6) = pi - pi / 6 by ring, cos_pi_sub, cos_pi_div_six]
  have : 0 < o * (5 + 115 * o ^ 2) * sqrt 3 := (by positivity); linarith
 obtain ⟨i, hb, h4⟩ := Metric.continuousAt_iff.mp ((N.pow 2).continuousAt (x := l)) (n l ^ 2 / 2)
  (Zg (sq_pos_of_ne_zero h1))
 let r := min (i / 2) (pi / 2); have hr : 0 < r := lt_min (Zg hb) (by positivity)
 have h3 := P4 (f := fun d => n d ^ 2) (T := 2 * pi)
  (fun d => by dsimp; rw [show d + 2 * pi = d + pi + pi by ring, q, q, neg_neg])
  (fun u v => ((by fun_prop : A1 fun x => n x ^ 2).intervalIntegrable) u v) (l - r)
 rw [← h3, ← A4 (((by fun_prop : A1 fun x => n x ^ 2).intervalIntegrable) (l - r) (l + r))
     (((by fun_prop : A1 fun x => n x ^ 2).intervalIntegrable) (l + r) (l - r + 2 * pi))]
 have hm := A6 (show l - r ≤ l + r by linarith)
   (Ai (c := n l ^ 2 / 2)) (((by fun_prop : A1 fun x => n x ^ 2).intervalIntegrable) _ _) fun d p
     =>
     by
     have S := h4 (x := d)
       (by rw [Ar, abs_lt]; dsimp [r] at p
           exact ⟨by linarith [p.1, Ap (i / 2) (pi / 2)],
             by linarith [p.2, Ap (i / 2) (pi / 2)]⟩)
     rw [Ar] at S; have := (abs_lt.mp S).1; dsimp at this; linarith
 simp only [Ad] at hm
 have h2 := Ak (by dsimp [r]; linarith [At (i / 2) (pi / 2)] : l + r ≤ l - r + 2 * pi)
  fun d _ => Ag (n d)
 nlinarith [sq_pos_of_ne_zero h1]
private lemma W6 (n : ℕ) (s : ℝ) :
 Aa (fun u => max u 0 ^ (n + 2)) (((n + 2 : ℕ) : ℝ) * max s 0 ^ (n + 1)) s := by
  rcases lt_trichotomy s 0 with h | rfl | h
  · rw [max_eq_right h.le, zero_pow (Nat.succ_ne_zero n), mul_zero]
    exact (hasDerivAt_const s 0).congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds h)
      fun u (t : u < 0) => by simp [max_eq_right t.le])
  · simp only [max_self, zero_pow (Nat.succ_ne_zero _), mul_zero, hasDerivAt_iff_tendsto_slope,
      Metric.tendsto_nhds]
    intro b v; have a : Tendsto (fun u : ℝ => max u 0 ^ (n + 1)) (nhds 0) (nhds 0) := by
      have z := (by fun_prop : A1 fun u : ℝ => max u 0 ^ (n + 1)).tendsto 0
      simpa [zero_pow (Nat.succ_ne_zero n)] using z
    filter_upwards [nhdsWithin_le_nhds (Metric.tendsto_nhds.mp a b v)] with u t
    rw [slope_def_field]; simp only [max_self, zero_pow (Nat.succ_ne_zero _), sub_zero, Ar] at t ⊢
    rcases le_or_gt u 0 with hle | hgt
    · simp [max_eq_right hle, v]
    · rw [max_eq_left hgt.le] at t ⊢; rwa [pow_succ, mul_div_cancel_right₀ _ hgt.ne']
  · rw [max_eq_left h.le]; exact (hasDerivAt_pow (n + 2) s).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds h) fun u (t : 0 < u) => by simp [max_eq_left t.le])
/-- Flat-arc non-rigidity converse and explicit non-constant witness:
(1) for every `C^2_+` unit-perimeter body `K_0` whose rolling width `f_0` is
constant on some nonempty open interval `(a, b)`, there exists a one-parameter
continuum `{K_t : t in [0, delta)}` of pairwise non-Euclidean-congruent `C^2_+`
unit-perimeter bodies starting at `K_0` all realizing the exact same rolling
width function `f_0`;
(2) there exists an explicit non-constant `C^2_+` rolling width function `f_0`
shared by a continuum of pairwise non-congruent `C^2_+` unit-perimeter bodies. -/
theorem flatArc_rollingWidth_nonrigidity :
    (∀ (K₀ : Set Plane) (f₀ : ℝ → ℝ), IsC2PlusBody K₀ → IsRollingWidthOf K₀ f₀ →
      (∃ a b c : ℝ, a < b ∧ ∀ x ∈ Set.Ioo a b, f₀ x = c) →
      ∃ (δ : ℝ) (K : ℝ → Set Plane), 0 < δ ∧ K 0 = K₀ ∧
        (∀ t ∈ Set.Ico (0 : ℝ) δ, IsC2PlusBody (K t) ∧ IsRollingWidthOf (K t) f₀) ∧
        ∀ t₁ ∈ Set.Ico (0 : ℝ) δ, ∀ t₂ ∈ Set.Ico (0 : ℝ) δ,
          t₁ ≠ t₂ → ¬ AreEuclideanCongruent (K t₁) (K t₂)) ∧
    (∃ (f₀ : ℝ → ℝ) (δ : ℝ) (K : ℝ → Set Plane),
      IsC2PlusRollingWidth f₀ ∧ (∃ x₁ x₂ : ℝ, f₀ x₁ ≠ f₀ x₂) ∧ 0 < δ ∧
      (∀ t ∈ Set.Ico (0 : ℝ) δ, IsC2PlusBody (K t) ∧ IsRollingWidthOf (K t) f₀) ∧
      ∀ t₁ ∈ Set.Ico (0 : ℝ) δ, ∀ t₂ ∈ Set.Ico (0 : ℝ) δ,
        t₁ ≠ t₂ → ¬ AreEuclideanCongruent (K t₁) (K t₂)) := by
 have ja : ∀ (K₀ : SP) (f₀ : ℝ → ℝ), AC K₀ → AH K₀ f₀ →
  (∃ a b c : ℝ, a < b ∧ ∀ x ∈ Ioo a b, f₀ x = c) →
  ∃ (δ : ℝ) (K : ℝ → SP), 0 < δ ∧ K 0 = K₀ ∧ (∀ t ∈ Ico (0 : ℝ) δ, AC (K t) ∧ AH (K t) f₀) ∧
   ∀ t₁ ∈ Ico (0 : ℝ) δ, ∀ t₂ ∈ Ico (0 : ℝ) δ, t₁ ≠ t₂ → ¬ AY (K t₁) (K t₂) := by
  intro K₀ f₀ r hy ⟨a, b, c, hab, hfc⟩
  obtain ⟨w, C, _, _, hE, _, _, hU, _, _, _, _, _, _, J, _, _⟩ := Pr r hy
  let G := supportFun K₀; let N := widthFun K₀; let j := fun e => G e + deriv (deriv G) e
  have h7 := (Pl r).2.2.1; obtain ⟨hB, j6, _, _, _⟩ := P7 r.2.2.1 (P9 K₀)
  have A : ∀ u v, Av j volume u v := fun u v => (Zm hB) u v
  have hP : A1 j := hB; have jk : Ab j (2 * pi) := j6
  let a' := a + (b - a) / 3; let b' := a + 2 * (b - a) / 3
  let d := C a'; let l := min (C b') (d + pi / 2)
  have jm : d < l := lt_min (hE.2.1 (by dsimp [a', b']; linarith)) (by linarith [A5])
  have hd : l - d < pi := by linarith [At (C b') (d + pi / 2), A5]
  have jA e (je : e ∈ Icc d l) : N e = c := by
   have s1 := A4 (A w d) (A d e); have s2 := A4 (A w e) (A e (C b'))
   have n1 := Ak je.1 fun t _ => (r.2.2.2 t).le
   have n2 := Ak (je.2.trans (Ap _ _)) fun t _ => (r.2.2.2 t).le
   have S : a < ∫ t in w..e, j t → (∫ t in w..e, j t) < b → N e = c :=
    fun i1 i2 => (J e).symm.trans (hfc _ ⟨i1, i2⟩)
   have ha1 : (∫ t in w..d, j t) = a' := hU a'; have j8 : (∫ t in w..C b', j t) = b' := hU b'
   exact S (by linarith [show a < a' by dsimp [a']; linarith])
     (by linarith [show b' < b by dsimp [b']; linarith])
  obtain ⟨hf, j1, j0, j2, j3, hG, hH, hI⟩ := Vx jm hd
  let U : ℝ := if 0 ≤ ∫ e in 0..2 * pi, j e * hf e then 1 else -1
  have ji : U ^ 2 = 1 := by dsimp [U]; split_ifs <;> norm_num
  let o := fun e => U * hf e; have p : A1 o := continuous_const.mul j1
  have M (e) : o (e + pi) = -o e := by dsimp [o]; rw [j0]; ring
  have jj : Ab o (2 * pi) := fun e => by rw [show e + 2 * pi = e + pi + pi by ring, M, M, neg_neg]
  have hY : (∫ e in 0..pi, o e * cos e) = 0 := by
   simp_rw [show ∀ e, o e * cos e = U * (hf e * cos e) from fun _ => by ring, A0, hG,
     mul_zero]
  have j4 : (∫ e in 0..pi, o e * sin e) = 0 := by
   simp_rw [show ∀ e, o e * sin e = U * (hf e * sin e) from fun _ => by ring, A0, hH,
     mul_zero]
  have hZ : 0 ≤ ∫ e in 0..2 * pi, j e * o e := by
   simp_rw [show ∀ e, j e * o e = U * (j e * hf e) from fun _ => by ring,
     A0]; dsimp [U]; split_ifs with h <;> linarith
  have j5 : 0 < ∫ e in 0..2 * pi, o e ^ 2 := by simpa [o, mul_pow, ji] using hI
  obtain ⟨g, jq, jp, js, jr⟩ := Qi p M hY j4; have hM : ∀ u : ℝ → ℝ, Periodic u (2 * pi) → ∀ e,
   ∃ z ∈ Icc 0 (2 * pi), u e = u z := fun u hup e => by
   let k := Int.floor (e / (2 * pi))
   exact ⟨e - k * (2 * pi), ⟨Aq.mpr ((le_div_iff₀ two_pi_pos).mp (floor_le _)),
    by linarith [(div_lt_iff₀ Au).mp (Zp (e / (2 * pi)))]⟩,
     by simpa using hup.int_mul k (e - k * (2 * pi))⟩
  obtain ⟨xm, _, jC⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr Au.le) (Z6 hP)
  obtain ⟨xM, _, jB⟩ := isCompact_Icc.exists_isMaxOn
   (nonempty_Icc.mpr Au.le) (AP.comp p).continuousOn
  let h8 := |o xM| + 1; have hJ : 0 < h8 := by positivity
  let δ := j xm / (2 * h8); have hW : 0 < δ := Zc (r.2.2.2 xm) (by positivity)
  let K : ℝ → SP := fun t => if t = 0 then K₀ else Aj (fun e => G e + t * g e)
  have hv : ∀ e, (∀ k : ℤ, e ∉ Ioo (d + k * pi) (l + k * pi)) →
   (∫ u in d..e, o u) = 0 := fun e hout => by
   have hr : ∀ b, b ≤ d + pi → l ≤ b → (∫ u in d..b, o u) = 0 := fun b j8 hb2 => by
    rw [← A4 (Zm p d l)
     (Zm p l b), show (∫ u in d..l, o u) = 0 by
      simp [o, j3], zero_add,
     (A2 fun u hu => by
      rw [uIcc_of_le hb2] at hu
      exact show o u = 0 from by simp [o, j2 u ⟨hu.1, hu.2.trans j8⟩]).trans
     integral_zero]
   have hq : ∀ (k : ℤ) (b : ℝ), (∫ u in (d + k * pi)..b + k * pi, o u) =
    (-1 : ℝ) ^ k * ∫ u in d..b, o u := fun k b => by
    rw [← Af o (k * pi)]; simp_rw [Wt M k]; rw [A0]
   have S : ∀ k : ℤ, (∫ u in d..d + k * pi, o u) = 0 := fun k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
     rw [← A4 (Zm p d (d + ((n : ℤ) : ℝ) * pi)) (A7 p), ih, ZF,
      show d + ((n : ℤ) + 1 : ℤ) * pi = (d + pi) + ((n : ℤ) : ℝ) * pi by push_cast; ring,
      hq, hr _ le_rfl (by linarith), mul_zero]
    | pred n ih =>
     have ha := A4 (Zm p d (d + ((-(n : ℤ) - 1 : ℤ) : ℝ) * pi))
      (Zm p _ (d + ((-(n : ℤ) : ℤ) : ℝ) * pi))
     have hb : (∫ u in (d + (-(n : ℤ) - 1 : ℤ) * pi)..(d + (-(n : ℤ) : ℤ) * pi), o u) = 0 := by
      rw [show d + (-(n : ℤ) : ℤ) * pi = (d + pi) + (-(n : ℤ) - 1 : ℤ) * pi
       by push_cast; ring, hq, hr _ le_rfl (by linarith), mul_zero]
     linarith
   let k := Int.floor ((e - d) / pi)
   have hT : d + k * pi ≤ e := by linarith [(le_div_iff₀ A5).mp (floor_le ((e - d) / pi))]
   have hS : e - k * pi ≤ d + pi := by linarith [(div_lt_iff₀ A5).mp (Zp ((e - d) / pi))]
   rw [← A4 (Zm p d (d + k * pi)) (Zm p _ e), S k, ZF]; rcases Zd hT with he | hgt
   · simp [← he]
   · rw [show e = (e - k * pi) + k * pi by ring, hq,
       hr _ hS (by by_contra h; exact hout k ⟨hgt, by linarith⟩), mul_zero]
  have hF : (∫ e in 0..2 * pi, o e) = 0 := by
   have := Af o pi (a := 0) (b := pi); rw [ZF, show pi + pi = 2 * pi by ring] at this
   rw [← A4 (Zm p 0 pi) (Zm p pi (2 * pi)), ← this]; simp [M, integral_neg]
  have R : ∀ t ∈ Ico (0 : ℝ) δ, AC (K t) ∧ AH (K t) f₀ ∧
   ∀ e, supportFun (K t) e + deriv (deriv (supportFun (K t))) e = j e + t * o e := by
   intro t jc; rcases Zd jc.1 with rfl | htp
   · exact ⟨by simpa [K] using r, by simpa [K] using hy, fun e => by simp [K, j, G]⟩
   obtain ⟨hN, _, hX⟩ := Qr (c := t) jq; let E := fun e => G e + t * g e
   have T (e) : E e + deriv (deriv E) e = j e + t * o e := by
    dsimp [E]; rw [Y8 r.2.2.1 hN e, hX e]; dsimp [j]; rw [← jr e]; ring
   have h0 (e) : 0 < E e + deriv (deriv E) e := by
    obtain ⟨z1, jD, e1⟩ := hM j jk e; obtain ⟨z2, jE, e2⟩ := hM o jj e
    have h1 : |t * o e| ≤ t * h8 := by
     rw [abs_mul, An htp, e2]; exact Ae ((jB jE).trans (by dsimp [h8]; linarith)) htp.le
    have h2 : t * h8 < j xm / 2 := (mul_lt_mul_of_pos_right jc.2 hJ).trans_eq
     (by dsimp [δ]; field_simp [hJ.ne'])
    have hm0 : j xm ≤ j z1 := jC jD; have hp0 : 0 < j xm := r.2.2.2 xm
    rw [T e, e1]; linarith [(abs_le.mp h1).1]
   have jz : (∫ e in 0..2 * pi, (E e + deriv (deriv E) e)) = 1 := by
    simp_rw [T]; rw [A8 (A _ _) ((A7 (p.const_mul t))), A0, show (∫ e in 0..2 * pi,
     j e) = 1 from h7, hF, mul_zero, add_zero]
   obtain ⟨_, _, _, _, _, _, _, y, hg, h4, hV, hQ⟩ := Pf
    (r.2.2.1.add hN) (fun e => by simp only [P9 K₀ e, js e])
    h0 jz
   have hD : K t = Aj E := if_neg htp.ne'; have S : ∀ e, (∫ u in d..e, (j u + t * o u)) =
    (∫ u in d..e, j u) + t * ∫ u in d..e, o u := fun e => by
    rw [A8 (A _ _) ((A7 (p.const_mul t))), A0]
   have hw : ∀ φ, (∫ u in d..φ, j u) + a' = ∫ u in w..φ, j u := fun φ => by
    linarith [A4 (A w d) (A d φ), show (∫ u in w..d, j u) = a' from hU a']
   have jh : AH (K t) (fun x => f₀ (x + a')) := by
    rw [hD]; refine ⟨y.1, hg, y.2.1, P1 E, d, hV, fun e => ?_⟩
    have h6 : ∀ a b, Av (fun u => j u + t * o u) volume a b :=
     fun a b => (hP.add (p.const_mul t)).intervalIntegrable a b
    rw [hQ d e]; dsimp only
    rw [show (∫ u in 0..e, (E u + deriv (deriv E) u)) = ∫ u in 0..e, (j u + t * o u)
     from A2 fun u _ => T u,
     show (∫ u in 0..d, (E u + deriv (deriv E) u)) = ∫ u in 0..d, (j u + t * o u)
      from A2 fun u _ => T u]
    rw [integral_interval_sub_left (h6 0 e) (h6 0 d), show widthFun (Aj E) e = N e by
     simp only [widthFun, h4, E, jp e, N, G]; ring]
    by_cases ho : ∀ k : ℤ, e ∉ Ioo (d + k * pi) (l + k * pi)
    · rw [S, hv e ho, mul_zero, add_zero, hw, J]
    · push Not at ho; rcases ho with ⟨k, hk1, hk2⟩; set B := d + k * pi; set F := l + k * pi
      have jv : ∀ m : ℤ, B ∉ Ioo (d + m * pi) (l + m * pi) := fun m hm => by
       have i1 : (m : ℝ) < k := lt_of_mul_lt_mul_right (by linarith [hm.1]) A5.le
       have i2 : (k : ℝ) < (m + 1 : ℤ) :=
        lt_of_mul_lt_mul_right (by push_cast; linarith [hm.2, hd]) A5.le
       exact absurd (Int.cast_lt.mp i1) (by have := Int.cast_lt.mp i2; omega)
      have jw : ∀ m : ℤ, F ∉ Ioo (d + m * pi) (l + m * pi) := fun m hm => by
       have i1 : ((m - 1 : ℤ) : ℝ) < k :=
        lt_of_mul_lt_mul_right (by push_cast; linarith [hm.1, hd]) A5.le
       have i2 : (k : ℝ) < m := lt_of_mul_lt_mul_right (by linarith [hm.2]) A5.le
       exact absurd (Int.cast_lt.mp i1) (by have := Int.cast_lt.mp i2; omega)
      have hT : (∫ u in d..B, j u) ≤ ∫ u in d..e, (j u + t * o u) := by
       rw [← A4 (h6 d B) (h6 B e), S B, hv B jv, mul_zero, add_zero]
       exact le_add_of_nonneg_right (Ak hk1.le fun u _ => T u ▸ (h0 u).le)
      have hS : (∫ u in d..e, (j u + t * o u)) ≤ ∫ u in d..F, j u := by
       have := A4 (h6 d e) (h6 e F); rw [S F, hv F jw, mul_zero, add_zero] at this
       linarith [Ak hk2.le fun u _ => T u ▸ (h0 u).le]
      obtain ⟨φ, jF, jl⟩ := B2 (hk1.trans hk2).le (continuous_primitive (fun u v => A u v)
       d).continuousOn ⟨hT, hS⟩
      have jd z (hz : z ∈ Icc B F) : N z = c := by
       simpa using ((Q5 K₀).int_mul k (z - k * pi)).trans
        (jA _ ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      rw [← jl, hw, J]; exact (jd φ jF).trans (jd e ⟨hk1.le, hk2.le⟩).symm
   exact ⟨hD ▸ y, by simpa using Wd (hD ▸ y) jh (-a'), fun e => by rw [hD, h4]; exact T e⟩
  refine ⟨δ, K, hW, if_pos rfl, fun t E => ⟨(R t E).1, (R t E).2.1⟩, fun t₁ h3 t₂ H hne hR => ?_⟩
  have jH := Vy (R t₁ h3).1 (R t₂ H).1 hR
  have j9 : ∀ t ∈ Ico (0 : ℝ) δ, (∫ e in 0..2 * pi,
   (supportFun (K t) e + deriv (deriv (supportFun (K t))) e) ^ 2) =
   (∫ e in 0..2 * pi, j e ^ 2) + 2 * t * (∫ e in 0..2 * pi, j e * o e) +
    t ^ 2 * ∫ e in 0..2 * pi, o e ^ 2 := fun t E => by
   simp_rw [(R t E).2.2, show ∀ e, (j e + t * o e) ^ 2 =
    (j e ^ 2 + (2 * t) * (j e * o e)) + t ^ 2 * o e ^ 2 from fun _ => by ring]
   rw [A8 A3 A3, A8 A3 A3, A0, A0]
  have h1 := j9 t₁ h3; have h2 := j9 t₂ H; have hd : 0 < t₁ + t₂ := by
   rcases Zd h3.1 with rfl | hp
   · simpa using lt_of_le_of_ne H.1 hne
   · linarith [H.1]
  have jg : 0 < 2 * (∫ e in 0..2 * pi, j e * o e) + (t₁ + t₂) * (∫ e in 0..2 * pi, o e ^ 2) :=
   add_pos_of_nonneg_of_pos (Zt zero_le_two hZ) (Zu hd j5)
  have jG : (t₁ - t₂) * (2 * (∫ e in 0..2 * pi, j e * o e) +
   (t₁ + t₂) * (∫ e in 0..2 * pi, o e ^ 2)) = 0 := by linarith
  exact hne (sub_eq_zero.mp (mul_right_cancel₀ jg.ne' (by linarith)))
 refine ⟨ja, ?_⟩
 let q := fun s : ℝ => max s 0 ^ 4; let dq := fun s => (4 : ℝ) * max s 0 ^ 3
 let h5 := fun s => (12 : ℝ) * max s 0 ^ 2
 have hk (s) : Aa q (dq s) s := by simpa [dq] using W6 2 s
 have hl : ∀ s, Aa dq (h5 s) s := fun s =>
  ((W6 1 s).const_mul 4).congr_deriv (by dsimp [h5]; ring)
 have jx : ContDiff ℝ 2 q := (contDiff_succ_iff_deriv (n := 1)).mpr
  ⟨fun s => (hk s).differentiableAt,
   by simp, (funext fun s => (hk s).deriv) ▸ contDiff_one_iff_deriv.mpr ⟨fun s => (hl
     s).differentiableAt, (funext fun s => (hl s).deriv) ▸ by unfold h5; fun_prop⟩⟩
 let D := fun e => 1 / pi + (1 / 1000 : ℝ) * q (sin (2 * e))
 have hi : ContDiff ℝ 2 D := contDiff_const.add (contDiff_const.mul (jx.comp (by fun_prop)))
 have hj : Ab D pi := fun e => by
  simp [D, show 2 * (e + pi) = 2 * e + 2 * pi by ring, sin_add_two_pi]
 have hh : Ab D (2 * pi) := fun e => by rw [show e + 2 * pi = e + pi + pi by ring, hj, hj]
 have hC (e) : 0 < D e + deriv (deriv D) e := by
  have jn : deriv D = fun t => (1 / 500) * dq (sin (2 * t)) * cos (2 * t) :=
   funext fun t => (((hasDerivAt_const t _).add (((hk _).comp t
    (Ph 2 t)).const_mul _)).congr_deriv (by ring)).deriv
  have jo : deriv (deriv D) e = (1 / 250) * h5 (sin (2 * e)) * cos (2 * e) ^ 2 -
   (1 / 250) * dq (sin (2 * e)) * sin (2 * e) := by
   rw [jn]; exact (((((hl _).comp e (Ph 2 e)).const_mul _).mul
    (Pt 2 e)).congr_deriv (by dsimp [dq]; ring)).deriv
  have jt : max (sin (2 * e)) 0 ≤ 1 := max_le (sin_le_one _) ZE
  have hdb : dq (sin (2 * e)) * sin (2 * e) ≤ 4 := by
   dsimp [dq]; rcases le_or_gt (sin (2 * e)) 0 with h | h
   · simp [max_eq_right h]
   · nlinarith [pow_le_one₀ (n := 3) (le_max_right (sin (2 * e)) 0) jt, sin_le_one (2 * e),
    show 0 ≤ max (sin (2 * e)) 0 ^ 3 by positivity]
  rw [jo]; dsimp [D]; have : (1 / 4 : ℝ) < 1 / pi := one_div_lt_one_div_of_lt A5 pi_lt_four
  have : 0 ≤ q (sin (2 * e)) := by dsimp [q]; positivity
  have : 0 ≤ h5 (sin (2 * e)) * cos (2 * e) ^ 2 := by dsimp [h5]; positivity
  linarith
 let L := ∫ e in 0..2 * pi, (D e + deriv (deriv D) e); have j7 : 0 < L := by
  dsimp [L]; rw [(P7 hi hh).2.2.1]; have hm := A6 Au.le (Ai (c := 1 / pi)) (A7 hi.continuous)
   fun e _ => by dsimp [D, q]; linarith [show (0 : ℝ) ≤ max (sin (2 * e)) 0 ^ 4 by positivity]
  rw [Ad, sub_zero, show 2 * pi * (1 / pi) = 2 by field_simp [AN]] at hm; linarith
 let O := fun e => L⁻¹ * D e; obtain ⟨hK, _, hA⟩ := Qr (c := L⁻¹) hi
 have hL (e) : 0 < O e + deriv (deriv O) e := by
  dsimp [O]; rw [hA, ← mul_add]; exact mul_pos (inv_pos.mpr j7) (hC e)
 have jf : (∫ e in 0..2 * pi, (O e + deriv (deriv O) e)) = 1 := by
  simp_rw [show ∀ e, O e + deriv (deriv O) e = L⁻¹ * (D e + deriv (deriv D) e) from
   fun e => by dsimp [O]; rw [hA]; ring]; rw [A0]
  exact inv_mul_cancel₀ j7.ne'
 obtain ⟨X, hO, _, _, h9, _, _, y, hg, h4, hV, hQ⟩ := Pf hK (fun e => by simp [hh e]) hL jf
 let sn := fun e => ∫ u in 0..e, (O u + deriv (deriv O) u); let f₀ := fun x => 2 * O (X x)
 have jb : AH (Aj O) f₀ := ⟨y.1, hg, y.2.1, P1 O, 0, hV, fun e => by
  rw [hQ 0 e]; simp only [integral_same, sub_zero, f₀, h9 e, widthFun, h4, O, hj e]; ring⟩
 have jy : StrictMono sn := strictMono_of_deriv_pos fun e => by
  have hc := (P7 hK (fun t => by simp [hh t])).1
  rw [(AD (A7 hc) (hc.stronglyMeasurableAtFilter _ _) (Z3 hc)).deriv]; exact hL e
 have ju : ∃ x₁ x₂, f₀ x₁ ≠ f₀ x₂ := ⟨sn (pi / 4), sn (3 * pi / 4), fun he => by
  have h1 : D (pi / 4) = 1 / pi + 1 / 1000 := by simp [D, q, show 2 * (pi / 4) = pi / 2 by ring]
  have h2 : D (3 * pi / 4) = 1 / pi := by
   simp [D, q, show 2 * (3 * pi / 4) = pi / 2 + pi by ring, sin_add_pi]
  dsimp [f₀, O] at he; rw [h9 (pi / 4), h9 (3 * pi / 4), h1, h2] at he
  have : (1 / 1000 : ℝ) * L⁻¹ = 0 := by linarith
  exact absurd this (by positivity)⟩
 obtain ⟨δ, K, hW, _, R, hR⟩ := ja _ f₀ y jb ⟨sn (pi / 2), sn pi,
  2 * L⁻¹ * (1 / pi), jy (by linarith [A5]), fun x hx => by
   have h1 : pi / 2 < X x := h9 (pi / 2) ▸ hO.2.1 hx.1; have h2 : X x < pi := h9 pi ▸ hO.2.1 hx.2
   have hs : sin (2 * X x) ≤ 0 := by
    rw [show 2 * X x = (2 * X x - pi) + pi by ring, ZB]
    linarith [AG (x := 2 * X x - pi) (by linarith) (by linarith)]
   simp only [f₀, O, D, q, max_eq_right hs]; ring⟩
 exact ⟨f₀, δ, K, ⟨_, y, jb⟩, ju, hW, R, hR⟩
private lemma Ql {Θ : ℝ → ℝ} (u : AL Θ) :
 A1 (cauchySineWidth Θ) ∧ Ab (cauchySineWidth Θ) pi := by
 have t := Po u
 have z : cauchySineWidth Θ = widthFun (Aj (fun v => inner ℝ (P6 Θ (P0 Θ v)) (unitNormal v))) :=
  funext fun v => (t.2.2.2.2.1 v).symm
 rw [z]
 exact ⟨(Qg t.1.1 (t.1.2.2.1.mono AI)).add ((Qg t.1.1 (t.1.2.2.1.mono AI)).comp
  (continuous_id.add Z4)),
  Q5 _⟩
private lemma Wc {g : ℝ → ℝ → ℝ} {a b c d : ℝ} (v : a ≤ b) (z : c ≤ d)
 (u : IntegrableOn (uncurry g) (Ioc a b ×ˢ Ioc c d)) :
 (∫ x in a..b, ∫ y in c..d, g x y) = ∫ y in c..d, ∫ x in a..b, g x y := by
 simp only [integral_of_le v, integral_of_le z]; unfold IntegrableOn at u
 have t : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
 rw [t, ← Measure.prod_restrict (Ioc a b) (Ioc c d)] at u
 exact MeasureTheory.integral_integral_swap u
private noncomputable def P8 (n : ℕ) : ℝ := ∫ t in 0..pi / 2, cos t ^ n
private lemma Vb : P8 0 = pi / 2 ∧ P8 1 = 1 ∧ (∀ n : ℕ, 0 < P8 n) ∧ Antitone P8 ∧
 (∀ n : ℕ, ((n : ℝ) + 2) * P8 (n + 2) = ((n : ℝ) + 1) * P8 n) ∧
 (∀ n : ℕ, ((n : ℝ) + 1) * P8 (n + 1) * P8 n = pi / 2) ∧
 (∀ k : ℕ, 0 < k → pi / (4 * (k : ℝ) + 2) ≤ P8 (2 * k) ^ 2 ∧ P8 (2 * k) ^ 2 ≤ pi / (4 * (k : ℝ))) ∧
 (∀ k : ℕ, pi / (4 * (k : ℝ) + 4) ≤ P8 (2 * k + 1) ^ 2) ∧
 (∀ k : ℕ, (∫ u in 0..2 * pi, cos u ^ (2 * k)) = 4 * P8 (2 * k) ∧
  (∫ u in 0..2 * pi, sin u ^ (2 * k)) = 4 * P8 (2 * k)) := by
 have j : P8 0 = pi / 2 := (by simp [P8]); have l : P8 1 = 1 := by simp [P8]
 have v : Antitone P8 := antitone_nat_of_succ_le fun n => A6 (by positivity) A3 A3 fun u s =>
       pow_le_pow_of_le_one (cos_nonneg_of_mem_Icc ⟨by linarith [s.1, A5], s.2⟩)
         (cos_le_one u) (Nat.le_succ n)
 have e : ∀ n : ℕ, ((n : ℝ) + 2) * P8 (n + 2) = ((n : ℝ) + 1) * P8 n := fun n => by
  have H : ∀ u ∈ uIcc (0 : ℝ) (pi / 2), Aa (fun t => -(cos t ^ (n + 1) * sin t))
   (((n : ℝ) + 1) * cos u ^ n - ((n : ℝ) + 2) * cos u ^ (n + 2)) u := fun u _ =>
   (((Ay u).pow (n + 1)).mul (Az u)).neg.congr_deriv (by
    have r : sin u ^ 2 = 1 - cos u ^ 2 := by linarith [Zz u]
    push_cast; simp only [Pi.pow_apply, pow_succ, pow_zero, one_mul] at r ⊢
    linear_combination (((n : ℝ) + 1) * cos u ^ n) * r)
  have D := Ah H A3
  simp only [sin_zero, mul_zero, cos_pi_div_two, zero_pow (Nat.succ_ne_zero n), zero_mul, neg_zero,
   sub_self] at D
  rw [intervalIntegral.integral_sub (f := fun u => ((n : ℝ) + 1) * cos u ^ n)
   (g := fun u => ((n : ℝ) + 2) * cos u ^ (n + 2)) (μ := volume)
   A3
   A3,
   A0, A0] at D
  dsimp [P8]; linarith
 have z : ∀ n : ℕ, ((n : ℝ) + 1) * P8 (n + 1) * P8 n = pi / 2 := fun n => by
  induction n with
  | zero => simp [j, l]
  | succ m ih => push_cast; linear_combination P8 (m + 1) * e m + ih
 have d : ∀ n : ℕ, 0 < P8 n := fun n => by
  induction n using Nat.strong_induction_on with | h m ih =>
  match m with
  | 0 => rw [j]; positivity
  | 1 => rw [l]; norm_num
  | k + 2 =>
   have hp : 0 < ((k : ℝ) + 1) * P8 k := Zu (by positivity) (ih k (by omega))
   exact pos_of_mul_pos_right (by linarith [e k]) (by positivity : (0 : ℝ) ≤ k + 2)
 have A : ∀ k : ℕ, 0 < k → pi / (4 * (k : ℝ) + 2) ≤ P8 (2 * k) ^ 2 ∧
  P8 (2 * k) ^ 2 ≤ pi / (4 * (k : ℝ)) := fun k hk => by
  have x := z (2 * k); have K := z (2 * k - 1); push_cast at x
  have q : 2 * k - 1 + 1 = 2 * k := by omega
  rw [q, show ((2 * k - 1 : ℕ) : ℝ) + 1 = 2 * k by exact_mod_cast q] at K
  have E := d (2 * k); have B : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have F := v (Nat.le_succ (2 * k)); have a2 := v (show 2 * k - 1 ≤ 2 * k by omega)
  have J := Zt (show (0 : ℝ) ≤ 2 * k + 1 by positivity) E.le
  have m2 := Zt B.le E.le
  exact ⟨(div_le_iff₀ (by positivity)).mpr (by nlinarith),
    (le_div_iff₀ (by positivity)).mpr (by nlinarith)⟩
 have w : ∀ k : ℕ, pi / (4 * (k : ℝ) + 4) ≤ P8 (2 * k + 1) ^ 2 := fun k => by
  have x := z (2 * k + 1); push_cast at x; have F := v (Nat.le_succ (2 * k + 1))
  have J := Zt (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity) (d (2 * k + 1)).le
  exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
 refine ⟨j, l, d, v, e, z, A, w, fun k => ?_⟩
 have o : (∫ u in 0..2 * pi, cos u ^ (2 * k)) = 4 * P8 (2 * k) := by
  have c : A1 (fun u => cos u ^ (2 * k)) := by fun_prop
  rw [Pv c (fun u => by rw [Z7, Even.neg_pow ⟨k, by ring⟩]), ← A4
      (Zm c 0 (pi / 2)) (Zm c (pi / 2) pi)]
  have p := AM (fun u => cos u ^ (2 * k)) pi (a := 0) (b := pi / 2)
  rw [ZD, show pi - pi / 2 = pi / 2 by ring] at p
  have y : (∫ u in 0..pi / 2, cos (pi - u) ^ (2 * k)) = P8 (2 * k) := A2 fun u _ => by
   rw [cos_pi_sub, Even.neg_pow ⟨k, by ring⟩]
  rw [← p, y]; change 2 * (P8 (2 * k) + P8 (2 * k)) = _; ring
 refine ⟨o, o ▸ ?_⟩
 have c : A1 (fun u => cos u ^ (2 * k)) := by fun_prop
 have G := P4 (T := 2 * pi) (fun u => by rw [Z8])
   (fun a b => (Zm c) a b) (-(pi / 2))
 have C := Af (fun u => cos u ^ (2 * k)) (-(pi / 2)) (a := 0) (b := 2 * pi)
 rw [ZF, add_comm (2 * pi)] at C; rw [← G, ← C]
 exact A2 fun u _ => by rw [← sub_eq_add_neg, cos_sub_pi_div_two]
private lemma Qx {z : ℝ → ℝ} (l : ContDiff ℝ (⊤ : ℕ∞) z) (e : Ab z pi) (A : ∀ v : ℝ, 0 < z v)
 (c : (∫ v in 0..2 * pi, z v) = 1) :
 ∃ (K : SP) (f : ℝ → ℝ), AC K ∧ AQ K ∧ ContDiff ℝ (⊤ : ℕ∞) (supportFun K) ∧ AH K f ∧ ContDiff ℝ (⊤ :
  ℕ∞) f ∧
  (∀ v : ℝ, supportFun K v + deriv (deriv (supportFun K)) v = z v) ∧
  (∀ v : ℝ, widthFun K v = ∫ t in 0..pi, z t * |sin (t - v)|) ∧
  (∀ x : ℝ, ∃ v : ℝ, f x = widthFun K v) ∧ (∀ v : ℝ, ∃ x : ℝ, f x = widthFun K v) ∧
  ∀ g : ℝ → ℝ, A1 g → (∫ x in 0..1, g (f x)) = 2 * ∫ v in 0..pi, g (widthFun K v) * z v := by
 have i : A1 z := l.continuous; have F : ∀ u : ℝ → ℝ, A1 u → (∀ v, u (v - pi) = -u v) → ∀ v,
  Aa (fun x => ∫ t in (x - pi)..x, z t * u t) (2 * z v * u v) v :=
  fun u hu hua v => by
   have hc := i.mul hu; have he : (fun x => ∫ t in (x - pi)..x, z t * u t) = fun x =>
    (∫ t in 0..x, z t * u t) - ∫ t in 0..x - pi, z t * u t :=
    funext fun x => by
     have M : ∀ a b, Av (fun t => z t * u t) volume a b :=
      fun a b => (Zm hc) a b
     linarith [A4 (M 0 (x - pi)) (M (x - pi) x)]
   rw [he]
   refine ((AD (Zm hc 0 v) (hc.stronglyMeasurableAtFilter _ _) (Z3 hc)).sub
    ((AD (Zm hc 0 (v - pi)) (hc.stronglyMeasurableAtFilter _ _) (Z3 hc)).comp v
     ((Aw v).sub_const pi))).congr_deriv ?_
   change z v * u v - z (v - pi) * u (v - pi) * 1 = _
   rw [show z (v - pi) = z v by simpa using (e (v - pi)).symm, hua v]; ring
 let U := fun v => ∫ t in (v - pi)..v, z t * cos t
 let X := fun v => ∫ t in (v - pi)..v, z t * sin t; have C := F cos AF cos_sub_pi
 have D := F sin As sin_sub_pi; let h := fun v => (1 / 2 : ℝ) * (sin v * U v - cos v * X v)
 let L := fun v => (1 / 2 : ℝ) * (cos v * U v + sin v * X v)
 have B : ∀ v, Aa h (L v) v := fun v => ((((Az v).mul (C v)).sub
     ((Ay v).mul (D v))).const_mul (1 / 2)).congr_deriv (by dsimp [L]; ring)
 have H : ∀ v, Aa L (z v - h v) v := fun v => ((((Ay v).mul (C v)).add
     ((Az v).mul (D v))).const_mul (1 / 2)).congr_deriv
     (by dsimp [h]; linear_combination z v * sin_sq_add_cos_sq v)
 have G : deriv h = L := funext fun v => (B v).deriv
 have N : deriv L = fun v => z v - h v := funext fun v => (H v).deriv
 have r : ContDiff ℝ (⊤ : ℕ∞) h := contDiff_infty.mpr fun k => by
  induction k using Nat.strong_induction_on with | h m ih =>
  match m with
  | 0 => simpa using (show Differentiable ℝ h from fun v => (B v).differentiableAt).continuous
  | 1 => simpa using contDiff_one_iff_deriv.mpr ⟨fun v => (B v).differentiableAt,
   G ▸ (show AR L from fun v => (H v).differentiableAt).continuous⟩
  | n + 2 =>
   exact (contDiff_succ_iff_deriv (n := ((n + 1 : ℕ) : ℕ∞))).mpr
    ⟨fun v => (B v).differentiableAt,
     by simp, G ▸ (contDiff_succ_iff_deriv (n := (n : ℕ∞))).mpr ⟨fun v => (H
       v).differentiableAt, by simp, N ▸ (contDiff_infty.mp l n).sub (ih n (by omega))⟩⟩
 have q : ∀ v, h v + deriv (deriv h) v = z v := fun v => by rw [G, N]; ring
 have d : ∀ v, h v = (1 / 2) * ∫ t in 0..pi, z t * |sin (t - v)| := fun v => by
  have R := P4 (f := fun t => z t * |sin (t - v)|)
   (fun t => by dsimp; rw [e t, show t + pi - v = t - v + pi by ring, ZB, abs_neg])
   (fun a b => (by fun_prop : A1 _).intervalIntegrable a b) (v - pi)
  rw [AE] at R; dsimp [h, U, X]; rw [← R, ← A0, ← A0, ← A9 A3 A3]
  congr 1; refine A2 fun t ht => ?_
  rw [uIcc_of_le (by linarith [A5])] at ht
  rw [show t - v = -(v - t) by ring, sin_neg, abs_neg, AA
    (AG (by linarith [ht.2]) (by linarith [ht.1])),
    sin_sub]; ring
 have w : Ab h pi := fun v => by
  rw [d (v + pi), d v]; congr 1; exact A2 fun t _ => by
   rw [show t - (v + pi) = t - v - pi by ring, sin_sub_pi, abs_neg]
 have T : Ab h (2 * pi) := fun v => by rw [show v + 2 * pi = v + pi + pi by ring, w, w]
 obtain ⟨Θ, _, _, _, J, _, _, o, S, j, h3, h0⟩ := Pf
  (contDiff_infty.mp r 2) T (fun v => (q v).symm ▸ A v) (by simp_rw [q, c])
 let K := Aj h; let f := fun x => widthFun K (Θ x)
 have y : AH K f := ⟨o.1, S, o.2.1, P1 h, 0, h3, fun v => by
  rw [h0 0 v]; simp only [integral_same, sub_zero, f, J v]⟩
 have O := (rollingWidth_regularity_transfer.1 K f o y).2 (j.symm ▸ r)
 have h1 : AQ K := ⟨0, fun p => ⟨fun hp v => by
  have := hp (v + pi); rw [Pa, Zj, w] at this; simpa [inner_neg_left] using this, fun hp v => by
  have := hp (v + pi); rw [Pa, inner_neg_right, w] at this
  simpa [inner_neg_left] using this⟩⟩
 refine ⟨K, f, o, h1, j.symm ▸ r, y, O, fun v => by rw [j, q],
   fun v => by simp only [widthFun, K, j, w v, d v]; ring,
   fun x => ⟨Θ x, rfl⟩, fun v => ⟨_, by dsimp [f]; rw [J v]⟩, fun g hg => ?_⟩
 let s := fun v => ∫ t in 0..v, z t
 have E := integral_comp_mul_deriv (a := 0) (b := 2 * pi) (f := s) (f' := z) (g := fun x => g (f x))
  (fun v _ => integral_hasDerivAt_right (A7 i) (i.stronglyMeasurableAtFilter _ _) (Z3 i))
  (Z6 i) (hg.comp O.continuous)
 rw [show s 0 = 0 from integral_same, show s (2 * pi) = 1 from c] at E
 have hwc : Continuous (widthFun K) := by
  unfold widthFun; rw [j]; exact r.continuous.add (r.continuous.comp (by fun_prop))
 rw [← E, show (∫ v in 0..2 * pi, ((fun x => g (f x)) ∘ s) v * z v) =
  ∫ v in 0..2 * pi, g (widthFun K v) * z v from
   A2 fun v _ => by
    have h2 : Θ (s v) = v := (by simpa only [s, q] using J v); simp only [comp_apply, f, h2],
  Pv (by fun_prop) fun v => by simp [Q5 K v, e v]]
private lemma Vh {v : ℝ → ℝ} (G : ContDiff ℝ 1 v) (J : v 0 = 0) (w : v pi = 0) :
 (∫ t in 0..pi, v t ^ 2) ≤ (∫ t in 0..pi, deriv v t ^ 2) ∧
  ((∫ t in 0..pi, v t ^ 2) = (∫ t in 0..pi, deriv v t ^ 2) →
   ∀ t ∈ Icc 0 pi, v t = (v (pi / 2)) * sin t) := by
 let q := fun t => deriv v t - v t * (cos t / sin t); have h := G.continuous_deriv le_rfl
 obtain ⟨tm, _, hM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr A5.le)
  (AP.comp h).continuousOn
 set M := |deriv v tm|; have K : 0 ≤ M := abs_nonneg _
 have m : ∀ a b, 0 ≤ a → a ≤ b → b ≤ pi → |v b - v a| ≤ M * (b - a) := fun a b ha n hb => by
  rw [← Ah (fun t _ => (G.differentiable one_ne_zero t).hasDerivAt) (A7 h)]
  exact (abs_integral_le_integral_abs n).trans ((A6 n ((A7 (AP.comp h))) (Ai (c := M))
   fun t ht => hM ⟨ha.trans ht.1, ht.2.trans hb⟩).trans_eq (by simp [mul_comm]))
 have l : ∀ a b, 0 < a → a ≤ b → b < pi → Av (fun t => q t ^ 2) volume a b := fun a b ha n hb =>
  ((h.continuousOn.sub (G.continuous.continuousOn.mul (AF.continuousOn.div (Z6 As) fun t ht =>
    (AV (ha.trans_le ht.1) (ht.2.trans_lt hb)).ne'))).pow
   2).intervalIntegrable_of_Icc n
 have k : A1 fun t => deriv v t ^ 2 - v t ^ 2 := (h.pow 2).sub (G.continuous.pow 2)
 have C : ∀ d ∈ Ioo 0 1, (∫ t in d..pi - d, q t ^ 2) ≤
  ∫ t in 0..pi, (deriv v t ^ 2 - v t ^ 2) := fun d e => by
  refine le_of_forall_pos_lt_add fun X a0 => ?_
  let z := min (d / 2) (X / (7 * M ^ 2 + 1)); have g : 0 < z := lt_min (Zg e.1) (by positivity)
  have F : z ≤ d := (Ap _ _).trans (half_le_self e.1.le)
  have hi : z < 1 := (Ap _ _).trans_lt (by linarith [e.2])
  have i := pi_gt_three; have A : ∀ t ∈ Icc z (pi - z), sin t ≠ 0 := fun t ht =>
   (AV (g.trans_le ht.1) (ht.2.trans_lt (by linarith))).ne'
  let B := fun t => v t ^ 2 * (cos t / sin t)
  have h8 := Ah (a := z) (b := pi - z) (f := B) (fun t ht => by
   rw [uIcc_of_le (by linarith)] at ht; have j := A t ht
   refine (((G.differentiable one_ne_zero t).hasDerivAt.pow 2).mul
    ((Ay t).div (Az t) j)).congr_deriv ?_
   change 2 * v t ^ (2 - 1) * deriv v t * (cos t / sin t) +
    v t ^ 2 * ((-sin t * sin t - cos t * cos t) / sin t ^ 2) =
    deriv v t ^ 2 - v t ^ 2 - q t ^ 2
   dsimp [q]; field_simp [j]; ring)
   ((A7 k).sub (l _ _ g (by linarith) (by linarith)))
  rw [A9 (A7 k) (l _ _ g (by linarith) (by linarith))] at h8
  have D : (∫ t in d..pi - d, q t ^ 2) ≤ ∫ t in z..pi - z, q t ^ 2 := by
   have a1 := A4 (l z d g F (by linarith [e.2])) (l d (pi - d) e.1 (by linarith [e.2])
       (by linarith [e.1]))
   have a2 := A4 (l z (pi - d) g (by linarith [e.2]) (by linarith [e.1]))
     (l (pi - d) (pi - z) (by linarith [e.2]) (by linarith) (by linarith))
   linarith [Ak F fun t _ => Ag (q t), Ak (show pi - d ≤ pi - z by linarith)
       fun t _ => Ag (q t)]
  have hg : z / 2 ≤ sin z := by nlinarith [sin_gt_sub_cube g, Ag z]
  have S : ∀ x, |x| ≤ M * z → x ^ 2 * (|cos z| / sin z) ≤ 2 * M ^ 2 * z :=
   fun x hx => (mul_le_mul (show x ^ 2 ≤ (M * z) ^ 2 by nlinarith [sq_abs x, Z1 x])
     (div_le_div₀ ZE (Z2 z) (Zg g) hg)
     (div_nonneg (abs_nonneg _) (by linarith)) (Ag _)).trans_eq (by field_simp [g.ne'])
  have T : 0 < sin z := (by linarith); have O : |B z| ≤ 2 * M ^ 2 * z := by
   simp only [B, abs_mul, abs_div, AA (Ag (v z)), An T]
   exact S _ (by simpa [J] using m 0 z le_rfl g.le (by linarith))
  have R : |B (pi - z)| ≤ 2 * M ^ 2 * z := by
   simp only [B, cos_pi_sub, sin_pi_sub, abs_mul, abs_div, abs_neg, AA (Ag (v (pi - z))), An T]
   exact S _ (by
    have := m (pi - z) pi (by linarith) (by linarith) le_rfl
    simpa [w, abs_neg] using this)
  have hh t (ht : t ∈ Icc (0 : ℝ) z) : -(M ^ 2) ≤ deriv v t ^ 2 - v t ^ 2 := by
   have := (by simpa [J] using m 0 t le_rfl ht.1 (by linarith [ht.2]) : |v t| ≤ M * t)
   have : |v t| ≤ M := this.trans (mul_le_of_le_one_right K (by linarith [ht.2]))
   nlinarith [sq_abs (v t), Z1 (v t), Ag (deriv v t)]
  have U t (ht : t ∈ Icc (pi - z) pi) : -(M ^ 2) ≤ deriv v t ^ 2 - v t ^ 2 := by
   have := (by simpa [w, abs_neg] using m t pi (by linarith [ht.1]) ht.2 le_rfl :
     |v t| ≤ M * (pi - t))
   have : |v t| ≤ M := this.trans (mul_le_of_le_one_right K (by linarith [ht.1]))
   nlinarith [sq_abs (v t), Z1 (v t), Ag (deriv v t)]
  have t1 := A6 g.le (Ai (c := -(M ^ 2))) (A7 k) hh
  have t2 := A6 (by linarith) (Ai (c := -(M ^ 2))) (A7 k) U
  simp only [Ad, sub_zero, show pi - (pi - z) = z by ring] at t1 t2
  have L := A4 (Zm k 0 z) (Zm k z (pi - z)); have N := A4 (Zm k 0 (pi - z)) (Zm k (pi - z) pi)
  have hj : (6 * M ^ 2) * z < X := by
   have : (7 * M ^ 2 + 1) * z ≤ X := (Ae (At _ _)
    (by positivity)).trans_eq (mul_div_cancel₀ X (by positivity))
   nlinarith
  linarith [(abs_le.mp O).1, (abs_le.mp O).2, (abs_le.mp R).1, (abs_le.mp R).2]
 have Aw : (∫ t in 0..pi, (deriv v t ^ 2 - v t ^ 2)) =
  (∫ t in 0..pi, deriv v t ^ 2) - ∫ t in 0..pi, v t ^ 2 :=
  A9 A3 A3
 have hqn := Ak (by linarith [pi_gt_three] : (1 / 2 : ℝ) ≤ pi - 1 / 2) fun t _ => Ag (q t)
 refine ⟨by linarith [C (1 / 2) ⟨by norm_num, by norm_num⟩], fun heq t ht => ?_⟩
 rcases eq_or_lt_of_le ht.1 with rfl | ht0; · simp [J]
 rcases eq_or_lt_of_le ht.2 with rfl | E; · simp [w]
 have he s (j : s ∈ Ioo 0 pi) : q s = 0 := by
  let d := min (1 / 2) (min (s / 2) ((pi - s) / 2)); have e : d ∈ Ioo 0 1 :=
   ⟨lt_min (by norm_num) (lt_min (Zg j.1) (Zg (Ao.mpr j.2))),
    (Ap _ _).trans_lt (by norm_num)⟩
  have p : d ≤ pi - d := by linarith [pi_gt_three, e.2]
  have h5 : ContinuousOn (fun u => q u ^ 2) (Icc d (pi - d)) :=
   (h.continuousOn.sub (G.continuous.continuousOn.mul
    (AF.continuousOn.div (Z6 As) fun u hu => (AV (e.1.trans_le hu.1)
     (hu.2.trans_lt (by linarith [e.1]))).ne'))).pow 2
  have h7 : (∫ u in d..pi - d, q u ^ 2) = 0 := Zo
   (by linarith [C d e]) (Ak p fun _ _ => Ag _)
  have h4 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => Ag _)
   (l d (pi - d) e.1 p (by linarith [e.1]))).mp h7
  have o : s ∈ Ioo d (pi - d) := ⟨(At _ _).trans_lt ((Ap _ _).trans_lt (half_lt_self j.1)),
   by linarith [At (1 / 2) (min (s / 2) ((pi - s) / 2)), At (s / 2) ((pi - s) / 2), j.2]⟩
  by_contra hne
  obtain ⟨r, hr, hf⟩ := Metric.continuousOn_iff.mp h5 s ⟨o.1.le, o.2.le⟩ (q s ^ 2 / 2)
   (Zg (sq_pos_of_ne_zero hne))
  let a := max d (s - r / 2); let b := min (pi - d) (s + r / 2)
  have n : a < b := lt_min (max_lt (o.1.trans o.2) (by linarith [o.2, hr]))
    (max_lt (by linarith [o.1, hr]) (by linarith))
  have D : Ioc a b ⊆ {u | (fun u => q u ^ 2) u ≠ 0} ∩ uIoc d (pi - d) := fun u hu => by
   have hI : u ∈ Icc d (pi - d) := ⟨(Zs _ _).trans hu.1.le, hu.2.trans (Ap _ _)⟩
   have hd := hf u hI
     (by rw [Ar, abs_lt]; exact ⟨by linarith [(le_max_right d _).trans hu.1.le], by
           linarith [hu.2.trans (At (pi - d) _)]⟩)
   rw [Ar] at hd; have h6 := (abs_lt.mp hd).1; dsimp only at h6 ⊢
   exact ⟨fun h0 => by linarith [sq_pos_of_ne_zero hne], by
     rw [uIoc_of_le p]; exact ⟨(le_max_left _ _).trans_lt hu.1, hI.2⟩⟩
  have h9 : volume (Ioc a b) = 0 := measure_mono_null D
    (by have : volume ({u | (fun u => q u ^ 2) u ≠ 0} ∩ uIoc d (pi - d)) = 0 := by
          have L : ∀ᵐ u ∂(volume.restrict (uIoc d (pi - d))),
              q u ^ 2 = 0 := by rw [uIoc_of_le p]; exact
            (by rwa [Ioc_eq_empty (not_lt.mpr p), union_empty] at h4)
          have N := (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mp L
          exact measure_mono_null (fun u ⟨h1, h2⟩ => fun h3 => h1 (h3 h2)) (ae_iff.mp N)
        exact this)
  simp [volume_Ioc, n.not_ge] at h9
 have H : ∀ s ∈ Ioo (0 : ℝ) pi, Aa (fun u => v u / sin u) 0 s := fun s j => by
  have A := (AV j.1 j.2).ne'
  exact (((G.differentiable one_ne_zero s).hasDerivAt).div (Az s)
   A).congr_deriv (by rw [sub_eq_zero.mp (he s j)]; field_simp [A]; ring)
 have hc := Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo 0 pi)
  (fun s j => (H s j).differentiableAt.differentiableWithinAt)
  (fun s j => by rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt j)
    (H s j).differentiableAt, (H s j).hasFDerivAt.fderiv]; ext; simp)
  (x := pi / 2) ⟨Zg A5, by linarith [A5]⟩ (y := t) ⟨ht0, E⟩
 exact ((eq_div_iff (AV ht0 E).ne').mp (by simpa using hc)).symm
private lemma Wf {g : ℝ → ℝ} {p : ℝ} (z : 0 < p) (v : A1 g)
    (u : ∀ x, g (x + p) = -g x) : ∃ x, g x = 0 := by
  rcases le_total (g 0) 0 with h0 | h0
  · obtain ⟨x, _, t⟩ := B2 z.le v.continuousOn
      ⟨h0, by have := u 0; rw [zero_add] at this; linarith⟩; exact ⟨x, t⟩
  · obtain ⟨x, _, t⟩ := Bj z.le v.continuousOn
      ⟨by have := u 0; rw [zero_add] at this; linarith, h0⟩; exact ⟨x, t⟩
private lemma Wi {g : ℝ → ℝ} (s : ContDiff ℝ 1 g) (e : ∀ d : ℝ, g (d + pi) = -g d) :
    (∫ d in 0..2 * pi, g d ^ 2) ≤ (∫ d in 0..2 * pi, deriv g d ^ 2) ∧ ((∫ d in 0..2 * pi, g d ^ 2) =
          (∫ d in 0..2 * pi, deriv g d ^ 2) →
        ∃ a b : ℝ, ∀ d : ℝ, g d = a * cos d + b * sin d) := by
 obtain ⟨z, h⟩ := Wf A5 s.continuous e; have l : ∀ u : ℝ → ℝ, A1 u → (∀ d, u (d + pi) = -u d) →
  (∫ d in 0..2 * pi, u d ^ 2) = 2 * ∫ t in 0..pi, u (t + z) ^ 2 :=
  fun u hu hua => by
   have C : Ab (fun d => u d ^ 2) pi := fun d => by dsimp; rw [hua, neg_sq]
   have p : A1 (fun d => u d ^ 2) := hu.pow 2; rw [Pv p C, ← P4 C (fun a b => (Zm p) a b) z]
   have o := Af (fun d => u d ^ 2) z (a := 0) (b := pi); rw [ZF, add_comm pi z] at o; rw [← o]
 have r (d) : deriv g (d + pi) = -deriv g d := by
  rw [← deriv_comp_add_const, show (fun t => g (t + pi)) = -g from funext e, deriv.neg]
 have h1 := l g s.continuous e; have h2 := l (deriv g) (s.continuous_deriv le_rfl) r
 obtain ⟨y, j⟩ := Vh (v := fun t => g (t + z)) (by fun_prop)
   (by simp [h]) (by simp [add_comm, e, h])
 simp_rw [deriv_comp_add_const g z] at y j; refine ⟨by linarith, fun D => ?_⟩
 have A := j (by linarith); set c := g (pi / 2 + z); refine ⟨-(c * sin z), c * cos z, fun d => ?_⟩
 have x : ∀ d, g d = c * sin (d - z) := by
  let w := fun t => g (t + z) - c * sin t; have q : ∀ t, w (t + pi) = -w t := fun t => by
   dsimp [w]; rw [show t + pi + z = t + z + pi by ring, e, ZB]; ring
  have B : ∀ m : ℤ, ∀ t ∈ Icc 0 pi, w (t + m * pi) = 0 := fun m => by
   induction m using Int.induction_on with
   | zero => exact fun t ht => by simpa [w] using sub_eq_zero.mpr (A t ht)
   | succ n ih =>
    exact fun t ht => by
     rw [show t + ((n : ℤ) + 1 : ℤ) * pi = t + ((n : ℤ) : ℝ) * pi + pi by
      push_cast; ring, q, ih t ht, neg_zero]
   | pred n ih =>
    exact fun t ht => neg_eq_zero.mp (by
     rw [← q, show t + (-(n : ℤ) - 1 : ℤ) * pi + pi = t + (-(n : ℤ) : ℤ) * pi
      by push_cast; ring]; exact ih t ht)
  intro u; let k := Int.floor ((u - z) / pi)
  have := B k (u - z - k * pi) ⟨Aq.mpr ((le_div_iff₀ A5).mp (floor_le _)),
   by linarith [(div_lt_iff₀ A5).mp (Zp ((u - z) / pi))]⟩
  simp only [w, AE] at this; linarith
 rw [x d, sin_sub]; ring
private lemma Qf {u : ℝ → ℝ} (k : ContDiff ℝ 1 u) (h : Ab u pi) (l : (∫ d in 0..pi, u d) = 0) :
 4 * (∫ d in 0..pi, u d ^ 2) ≤ ∫ d in 0..pi, deriv u d ^ 2 := by
 obtain ⟨z, j⟩ := Wf (g := fun d => u (d + pi / 2) - u d)
  (Zg A5) (by have := k.continuous; fun_prop) fun d => by
   rw [show d + pi / 2 + pi / 2 = d + pi by ring, h]; ring
 set c := u z; have m : u (z + pi / 2) = c := sub_eq_zero.mp j
 have o : ∀ (g : ℝ → ℝ) (e : ℝ), (∫ t in 0..pi, g (2⁻¹ * t + e)) = 2 * ∫ d in e..e + pi / 2,
  g d :=
  fun g e => by
   rw [integral_comp_mul_left (fun s => g (s + e)) (by norm_num : (2 : ℝ)⁻¹ ≠ 0),
     inv_inv, mul_zero, show (2 : ℝ)⁻¹ * pi = pi / 2 by ring, B1,
     Af, ZF, add_comm e]
 have n : ∀ e, u e = c → u (e + pi / 2) = c → 4 * (∫ d in e..e + pi / 2, (u d - c) ^ 2) ≤
  ∫ d in e..e + pi / 2, deriv u d ^ 2 := fun e h1 h2 => by
  let v := fun t => u (2⁻¹ * t + e) - c
  have q := (Vh (v := v) (by fun_prop) (by simp [v, h1])
    (by dsimp [v]; rw [show (2 : ℝ)⁻¹ * pi + e = e + pi / 2 by ring, h2, sub_self])).1
  have w : ∀ t, deriv v t ^ 2 = (1 / 4) * deriv u (2⁻¹ * t + e) ^ 2 := fun t => by
   have E : Aa v (deriv u (2⁻¹ * t + e) * ((2 : ℝ)⁻¹ * 1)) t :=
    (((k.differentiable one_ne_zero _).hasDerivAt.comp t
     (((Aw t).const_mul (2 : ℝ)⁻¹).add_const e)).sub_const c)
   rw [E.deriv]; ring
  simp_rw [w] at q; have y := o (fun d => (u d - c) ^ 2) e; have A := o (fun d => deriv u d ^ 2) e
  dsimp [v] at q; rw [A0, y, A] at q; linarith
 have b1 := n z rfl m
 have D := n (z + pi / 2) m (by rw [show z + pi / 2 + pi / 2 = z + pi by ring]; exact h z)
 rw [show z + pi / 2 + pi / 2 = z + pi by ring] at D
 have F := P4 (f := fun d => (u d - c) ^ 2)
  (fun d => by dsimp; rw [h]) (fun a b => (by fun_prop : A1 _).intervalIntegrable a b) z
 have G := P4 (f := fun d => deriv u d ^ 2) (fun d => by dsimp; rw [Q0 h])
   (fun a b => ((k.continuous_deriv le_rfl).pow 2).intervalIntegrable a b) z
 have p : A1 fun d => (u d - c) ^ 2 := by have := k.continuous; fun_prop
 have B := A4 (Zm p z (z + pi / 2)) (Zm p _ (z + pi))
 have C := A4 (((k.continuous_deriv le_rfl).pow 2).intervalIntegrable z (z + pi / 2))
  (((k.continuous_deriv le_rfl).pow 2).intervalIntegrable (z + pi / 2) (z + pi))
 have x : (∫ d in 0..pi, (u d - c) ^ 2) = (∫ d in 0..pi, u d ^ 2) + pi * c ^ 2 := by
  simp_rw [show ∀ d, (u d - c) ^ 2 = (u d ^ 2 - (2 * c) * u d) + c ^ 2 from fun _ => by ring]
  rw [A8 A3 Ai, A9 ((A7 (by have := k.continuous; fun_prop : A1 _)))
      ((A7 (by have := k.continuous; fun_prop : A1 _))),
    A0, l, Ad]
  ring
 have r : (∫ d in z..z + pi / 2, deriv u d ^ 2) + (∫ d in (z + pi / 2)..z + pi, deriv u d ^ 2) =
  ∫ d in z..z + pi, deriv u d ^ 2 := C
 rw [← F, ← B] at x; rw [← G, ← r]; nlinarith [A5, Ag c]
private lemma Wp {g : ℝ → ℝ} (o : ContDiff ℝ 1 g) (e : Ab g pi) (a b : ℝ) :
 (4 / pi) * (g b - g a) ^ 2 ≤ ∫ x in 0..pi, deriv g x ^ 2 := by
 let z := b - Int.floor ((b - a) / pi) * pi
 rw [show g b = g z by simpa [z] using e.int_mul (Int.floor ((b - a) / pi)) z]
 have m : a ≤ z := Aq.mp (by
  linarith [(le_div_iff₀ A5).mp (floor_le ((b - a) / pi))])
 have j : z < a + pi := by linarith [(div_lt_iff₀ A5).mp (Zp ((b - a) / pi))]
 have h := o.continuous_deriv le_rfl; rcases Zd m with heq | hlt
 · rw [← heq, sub_self]; simpa using Ak A5.le fun t _ => Ag (deriv g t)
 have k : ∀ u v, u < v → (g v - g u) ^ 2 / (v - u) ≤ ∫ t in u..v, deriv g t ^ 2 :=
  fun u v huv => by
   let c := (g v - g u) / (v - u)
   have n : 0 ≤ ∫ t in u..v, ((deriv g t ^ 2 - (2 * c) * deriv g t) + c ^ 2) :=
    Ak huv.le fun t _ => by nlinarith [Ag (deriv g t - c)]
   have l : A1 (fun t => deriv g t ^ 2) := h.pow 2
   have Ay : A1 (fun t => (2 * c) * deriv g t) := h.const_mul _
   have Az : A1 (fun t => deriv g t ^ 2 - (2 * c) * deriv g t) := l.sub Ay
   rw [A8 (A7 Az) Ai, A9 (A7 l) (A7 Ay), A0, Ah
    (fun t _ => (o.differentiable one_ne_zero t).hasDerivAt) (A7 h),
    Ad] at n
   have : 2 * c * (g v - g u) - (v - u) * c ^ 2 = (g v - g u) ^ 2 / (v - u) := by
    dsimp [c]; field_simp [(Ao.mpr huv).ne']; ring
   linarith
 have h1 := k a z hlt; have w := k z (a + pi) j
 rw [e a, show (g a - g z) ^ 2 = (g z - g a) ^ 2 by ring] at w
 have d : A1 (fun t => deriv g t ^ 2) := h.pow 2
 have y := P4 (T := pi) (f := fun t => deriv g t ^ 2)
  (fun t => by dsimp only; rw [Q0 e]) (fun u v => (Zm d) u v) a
 have r := A4 (Zm d a z) (Zm d z (a + pi)); have s : (4 / pi) * (g z - g a) ^ 2 ≤
  (g z - g a) ^ 2 / (z - a) + (g z - g a) ^ 2 / (a + pi - z) := by
  have p := Ao.mpr hlt; have q := Ao.mpr j; have : 4 / pi ≤ 1 / (z - a) + 1 / (a + pi - z) := by
   rw [one_div_add_one_div p.ne' q.ne', div_le_div_iff₀ A5 (Zu p q)]
   nlinarith [Ag ((z - a) - (a + pi - z))]
  simpa [add_mul, div_eq_mul_inv, mul_comm] using AJ this (Ag _)
 linarith
private lemma Wj (N : ℕ) (α : ℝ) : abs ((2 / pi) * (1 - 2 * ∑ k ∈ Al N,
 cos (2 * ((k : ℝ) + 1) * α) / (4 * ((k : ℝ) + 1) ^ 2 - 1)) - |sin α|) ≤
 2 / (pi * (2 * (N : ℝ) + 1)) := by
 let S : ℕ → ℝ → ℝ := fun n t => (2 / pi) * (1 - 2 * ∑ k ∈ Al n,
  cos (2 * ((k : ℝ) + 1) * t) / (4 * ((k : ℝ) + 1) ^ 2 - 1))
 let T : ℕ → ℝ → ℝ := fun n t => ∑ k ∈ Al n, sin ((2 * (k : ℝ) + 1) * t) / (2 * (k : ℝ) + 1)
 have b : ∀ k : ℕ, (0 : ℝ) < 4 * ((k : ℝ) + 1) ^ 2 - 1 ∧
  2 / (4 * ((k : ℝ) + 1) ^ 2 - 1) = 1 / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) + 3) :=
  fun k => by
   have p1 : (0 : ℝ) < 2 * k + 1 := (by positivity); have p2 : (0 : ℝ) < 2 * k + 3 := by positivity
   have p3 : (4 * ((k : ℝ) + 1) ^ 2 - 1) ≠ 0 := by nlinarith
   exact ⟨by nlinarith, by field_simp [p1.ne', p2.ne', p3]; ring⟩
 have A : ∀ t M, N ≤ M → |S M t - S N t| ≤ 2 / (pi * (2 * (N : ℝ) + 1)) := by
  intro t M h4
  suffices h : |S M t - S N t| ≤ (2 / pi) * (1 / (2 * (N : ℝ) + 1) - 1 / (2 * (M : ℝ) + 1)) by
   refine h.trans ?_; rw [div_mul_eq_div_div, show (2 / pi) / (2 * (N : ℝ) + 1) =
    (2 / pi) * (1 / (2 * (N : ℝ) + 1)) by ring]
   exact Ae (sub_le_self (1 / (2 * (N : ℝ) + 1))
    (by positivity : (0 : ℝ) ≤ 1 / (2 * (M : ℝ) + 1))) (by positivity)
  induction M, h4 using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
   have hq : |S (m + 1) t - S m t| ≤
    (2 / pi) * (1 / (2 * (m : ℝ) + 1) - 1 / (2 * (m : ℝ) + 3)) := by
    dsimp [S]; rw [sum_range_succ, show (2 / pi) *
     (1 - 2 * ((∑ k ∈ Al m, cos (2 * ((k : ℝ) + 1) * t) /
      (4 * ((k : ℝ) + 1) ^ 2 - 1)) + cos (2 * ((m : ℝ) + 1) * t) /
      (4 * ((m : ℝ) + 1) ^ 2 - 1))) - (2 / pi) *
     (1 - 2 * ∑ k ∈ Al m, cos (2 * ((k : ℝ) + 1) * t) / (4 * ((k : ℝ) + 1) ^ 2 - 1)) =
     -((2 / pi) * (2 / (4 * ((m : ℝ) + 1) ^ 2 - 1)) * cos (2 * ((m : ℝ) + 1) * t))
     by ring, abs_neg, abs_mul, An (Zu (by positivity)
       (Zc zero_lt_two (b m).1)), (b m).2]
    have hg : 0 ≤ 1 / (2 * (m : ℝ) + 1) - 1 / (2 * (m : ℝ) + 3) := by
     rw [← (b m).2]; exact Zb zero_le_two (b m).1.le
    exact mul_le_of_le_one_right (Zt (by positivity) hg) (Z2 _)
   push_cast; have htr : |S (m + 1) t - S N t| ≤ |S (m + 1) t - S m t| + |S m t - S N t| := by
    simpa using abs_add_le (S (m + 1) t - S m t) (S m t - S N t)
   rw [show 2 * ((m : ℝ) + 1) + 1 = 2 * (m : ℝ) + 3 by ring]; linarith
 have l : ∀ n t, S n t = (2 / pi) *
  (cos (2 * (n : ℝ) * t) / (2 * (n : ℝ) + 1) + 2 * sin t * T n t) := fun n t => by
  dsimp [S]; congr 1; induction n with
  | zero => simp [T]
  | succ m ih =>
   rw [sum_range_succ, mul_add, ← sub_sub, ih]; dsimp [T]; rw [sum_range_succ]
   have p1 : (0 : ℝ) < 2 * m + 1 := (by positivity); have p2 : (0 : ℝ) < 2 * m + 3 := by positivity
   have hp : 2 * sin t * sin ((2 * (m : ℝ) + 1) * t) =
    cos (2 * (m : ℝ) * t) - cos (2 * ((m : ℝ) + 1) * t) := by
    rw [show 2 * (m : ℝ) * t = (2 * m + 1) * t - t by ring,
      show 2 * ((m : ℝ) + 1) * t = (2 * m + 1) * t + t by ring, cos_sub, cos_add];
        ring
   have hh := (b m).2
   rw [mul_add (2 * sin t), ← mul_div_assoc (2 * sin t), hp,
    show 2 * (cos (2 * ((m : ℝ) + 1) * t) / (4 * ((m : ℝ) + 1) ^ 2 - 1)) =
     (2 / (4 * ((m : ℝ) + 1) ^ 2 - 1)) * cos (2 * ((m : ℝ) + 1) * t) by ring,
    hh]; push_cast; rw [show 2 * ((m : ℝ) + 1) + 1 = 2 * (m : ℝ) + 3 by ring]
   field_simp [p1.ne', p2.ne']; ring
 have y (n) : |T n (pi / 2) - pi / 4| ≤ 1 / (2 * (n : ℝ) + 1) := by
  have ha : T n (pi / 2) = ∫ u in 0..1, ∑ k ∈ Al n, (-u ^ 2) ^ k := by
   rw [integral_finsetSum fun k _ => A3]; dsimp [T]; refine sum_congr rfl fun k hk => ?_
   clear hk; have U : sin ((2 * (k : ℝ) + 1) * (pi / 2)) = (-1 : ℝ) ^ k := by
    induction k with
    | zero => simp
    | succ j hj => push_cast; rw [show (2 * ((j : ℝ) + 1) + 1) * (pi / 2) =
     (2 * j + 1) * (pi / 2) + pi by ring, ZB, hj, pow_succ]; ring
   have he : (fun u => (-u ^ 2) ^ k) = fun u => (-1 : ℝ) ^ k * u ^ (2 * k) :=
    funext fun u => by rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
   rw [U, he, A0, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), ZD,
    mul_one_div]; congr 1; push_cast; ring
  have G (u : ℝ) : (∑ k ∈ Al n, (-u ^ 2) ^ k) - (1 + u ^ 2)⁻¹ =
   -((-u ^ 2) ^ n / (1 + u ^ 2)) := by
   have hd : 1 + u ^ 2 ≠ 0 := (by positivity); have hf : -u ^ 2 - 1 ≠ 0 := by nlinarith [Ag u]
   rw [geom_sum_eq (show -u ^ 2 ≠ 1 by nlinarith [Ag u])]; field_simp [hd, hf]; ring
  have w : A1 fun u : ℝ => (1 + u ^ 2)⁻¹ := Continuous.inv₀ (by fun_prop) fun u => by positivity
  have hc : (∫ u in 0..1, (1 + u ^ 2)⁻¹) = pi / 4 := by
   rw [Ah (f := arctan) (fun u _ => (hasDerivAt_arctan u).congr_deriv (one_div _)) (Zm w 0 1),
    arctan_one, arctan_zero, ZD]
  rw [ha, ← hc, ← A9 A3 (A7 w)]; simp_rw [G]
  refine (abs_integral_le_integral_abs ZE).trans ((A6 ZE
   ((A7 ((AP.comp ((((continuous_pow 2).neg.pow n).mul w).neg)).congr
    fun u => by simp [div_eq_mul_inv])))
   ((continuous_pow (2 * n)).intervalIntegrable 0 1) fun u hu => by
    rw [abs_neg, abs_div, abs_pow, abs_neg, AA (Ag u), ← pow_mul,
     An (by positivity : (0 : ℝ) < 1 + u ^ 2)]
    exact div_le_self (pow_nonneg hu.1 _) (by nlinarith [Ag u])).trans
   (by rw [integral_pow]; push_cast; simp))
 have c : ∀ n t, 2 * sin t * (∑ k ∈ Al n, cos ((2 * (k : ℝ) + 1) * t)) =
  sin (2 * (n : ℝ) * t) := fun n t => by
  induction n with
  | zero => simp
  | succ m ih =>
   rw [sum_range_succ, mul_add, ih]; push_cast
   rw [show 2 * ((m : ℝ) + 1) * t = (2 * m + 1) * t + t by ring,
     show 2 * (m : ℝ) * t = (2 * m + 1) * t - t by ring, sin_add, sin_sub]; ring
 have r : ∀ t, S N (t + pi) = S N t ∧ |sin (t + pi)| = |sin t| := fun t =>
  ⟨by dsimp [S]; congr 3; refine sum_congr rfl fun k _ => ?_
      rw [show 2 * ((k : ℝ) + 1) * (t + pi) = 2 * (k + 1) * t + (k + 1 : ℕ) * (2 * pi)
        by push_cast; ring, cos_periodic.nat_mul],
   by rw [ZB, abs_neg]⟩
 let k0 := Int.floor (α / pi); set v := α - k0 * pi
 have hn : S N α - |sin α| = S N v - |sin v| := by
  have O : Ab (fun t => S N t - |sin t|) pi := fun t => by dsimp; rw [(r t).1, (r t).2]
  simpa [v] using O.int_mul k0 v
 rw [hn]
 have a : v ∈ Icc 0 pi := ⟨Aq.mpr ((le_div_iff₀ A5).mp (floor_le _)),
  by linarith [(div_lt_iff₀ A5).mp (Zp (α / pi))]⟩
 have H : ∀ q > 0, ∃ M ≥ N, abs (S M v - |sin v|) ≤ q := fun q p => by
  rw [AA (AG a.1 a.2)]; by_cases h0 : sin v = 0
  · obtain ⟨M, X⟩ := exists_nat_gt (1 / q); refine ⟨max N M, Zs _ _, ?_⟩
    rw [l, h0, mul_zero, zero_mul, add_zero, ZD, abs_mul, abs_div,
     An (by positivity), An (by positivity)]
    have O : (2 / pi) * (|cos (2 * ((max N M : ℕ) : ℝ) * v)| /
     (2 * ((max N M : ℕ) : ℝ) + 1)) ≤ 1 / (2 * ((max N M : ℕ) : ℝ) + 1) := by
     have := Z2 (2 * ((max N M : ℕ) : ℝ) * v)
     have : 2 / pi ≤ 1 := (div_le_one A5).mpr (by linarith [pi_gt_three])
     exact (mul_le_of_le_one_left (by positivity) this).trans
       (div_le_div_of_nonneg_right (Z2 _) (by positivity))
    have hMM : (M : ℝ) ≤ ((max N M : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    have h2 : 1 / (2 * ((max N M : ℕ) : ℝ) + 1) ≤ q := (div_le_iff₀ (by positivity)).mpr
      (by have := (div_lt_iff₀ p).mp X; nlinarith)
    rw [abs_div, An (by positivity : (0 : ℝ) < 2 * ((max N M : ℕ) : ℝ) + 1)]
    exact O.trans h2
  · have e : 0 < sin v := lt_of_le_of_ne (AG a.1 a.2) (Ne.symm h0)
    have F : ∀ m ≥ 1, |T m (pi / 2) - T m v| ≤ (2 + pi) / (4 * m * sin v ^ 2) := fun m hm => by
     have d : (0 : ℝ) < m := Nat.cast_pos.mpr hm
     have x : ∀ t ∈ uIcc v (pi / 2), sin v ≤ sin t := fun t z => by
      rcases le_total v (pi / 2) with hle | hge
      · rw [uIcc_of_le hle] at z
        exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [a.1]) z.2 z.1
      · rw [uIcc_of_ge hge] at z; rw [← sin_pi_sub v, ← sin_pi_sub t]
        exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [a.2])
          (by linarith [z.1]) (by linarith [z.2])
     have o : ∀ t ∈ uIcc v (pi / 2), sin t ≠ 0 := fun t z => (e.trans_le (x t z)).ne'
     have h9 : ∀ t ∈ uIcc v (pi / 2),
      Aa (T m) (sin (2 * (m : ℝ) * t) / (2 * sin t)) t := fun t z =>
      (HasDerivAt.fun_sum fun k (_ : k ∈ Al m) =>
       ((Ph (2 * (k : ℝ) + 1) t).div_const (2 * (k : ℝ) + 1)).congr_deriv
        (mul_div_cancel_left₀ _ (by linarith [Nat.cast_nonneg (α := ℝ) k]))).congr_deriv
       (by rw [eq_div_iff (mul_ne_zero two_ne_zero (o t z)), mul_comm, c])
     let P := fun t => -cos (2 * (m : ℝ) * t) / (4 * (m : ℝ) * sin t)
     let R := fun t => cos (2 * (m : ℝ) * t) * cos t / (4 * m * sin t ^ 2)
     have h7 : ∀ t ∈ uIcc v (pi / 2), Aa P
      (sin (2 * (m : ℝ) * t) / (2 * sin t) + R t) t := fun t z => by
      have U := o t z
      exact (((Pt (2 * (m : ℝ)) t).neg).div
       ((Az t).const_mul (4 * (m : ℝ))) (mul_ne_zero (by positivity) U)).congr_deriv
       (by dsimp [R]; field_simp [U, d.ne']; ring)
     have s : ContinuousOn (fun t => sin (2 * (m : ℝ) * t) / (2 * sin t))
      (uIcc v (pi / 2)) := (by fun_prop : A1 _).continuousOn.div
       (by fun_prop : A1 _).continuousOn fun t z => mul_ne_zero two_ne_zero (o t z)
     have D : ContinuousOn R (uIcc v (pi / 2)) :=
      (by fun_prop : A1 _).continuousOn.div (by fun_prop : A1 _).continuousOn
        fun t z => mul_ne_zero (by positivity) (pow_ne_zero 2 (o t z))
     have hi := Ah h9 s.intervalIntegrable; have hl := Ah h7 (s.add D).intervalIntegrable
     rw [A8 s.intervalIntegrable D.intervalIntegrable, hi] at hl
     have B : ∀ t ∈ uIcc v (pi / 2), |P t| ≤ 1 / (4 * m * sin v ^ 2) := fun t z => by
      have g := x t z
      simp only [P, abs_div, abs_neg, abs_mul, An (by positivity : (0 : ℝ) < 4 * m),
        An (e.trans_le g)]
      have ho : sin v ^ 2 ≤ sin t := by nlinarith [sin_le_one v, e, g]
      exact div_le_div₀ ZE (Z2 _) (by positivity)
        (Ae ho (by positivity))
     have h8 : |∫ t in v..pi / 2, R t| ≤ pi / (4 * m * sin v ^ 2) := by
      rw [← AK]
      refine (norm_integral_le_of_norm_le_const
       (C := 1 / (4 * (m : ℝ) * sin v ^ 2)) fun t z => ?_).trans ?_
      · have g := x t (uIoc_subset_uIcc z)
        rw [AK]; simp only [R, abs_div, abs_mul,
         abs_of_pos (by positivity : (0 : ℝ) < 4 * m), abs_pow,
         An (e.trans_le g)]
        have cm : |cos (2 * (m : ℝ) * t)| * |cos t| ≤ 1 := mul_le_one₀ (Z2 _) (Z1 _) (Z2 _)
        exact div_le_div₀ zero_le_one cm (by positivity)
          (Ae (pow_le_pow_left₀ e.le g 2) (by positivity))
      · have hb : |pi / 2 - v| ≤ pi := abs_le.mpr
          ⟨by linarith [a.1, a.2], by linarith [a.1, a.2]⟩
        exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)
     have h5 := B (pi / 2) right_mem_uIcc; have h6 := B v left_mem_uIcc
     have hv : 1 / (4 * (m : ℝ) * sin v ^ 2) + 1 / (4 * m * sin v ^ 2) +
         pi / (4 * m * sin v ^ 2) = (2 + pi) / (4 * m * sin v ^ 2) := by ring
     rw [abs_le]; constructor <;> linarith [abs_le.mp h5, abs_le.mp h6, abs_le.mp h8]
    let K : ℝ := (2 / pi) * (2 + (2 + pi) / sin v ^ 2); obtain ⟨M, X⟩ := exists_nat_gt (K / q)
    let m : ℕ := max (max N 1) M; have E : 1 ≤ m := (le_max_right N 1).trans (Zs _ _)
    have d : (0 : ℝ) < m := Nat.cast_pos.mpr E; refine ⟨m, (Zs N 1).trans (Zs _ _), ?_⟩
    have J : S m v - sin v = (2 / pi) * (cos (2 * (m : ℝ) * v) / (2 * m + 1) +
     2 * sin v * ((T m (pi / 2) - pi / 4) - (T m (pi / 2) - T m v))) := by
     rw [l]; field_simp [AN]; ring
    rw [J, abs_mul, An (by positivity : (0 : ℝ) < 2 / pi)]
    have b1 : |cos (2 * (m : ℝ) * v) / (2 * m + 1)| ≤ 1 / m := by
     rw [abs_div, An (by positivity : (0 : ℝ) < 2 * (m : ℝ) + 1)]
     exact div_le_div₀ ZE (Z2 _) d (by linarith)
    have b2 : |T m (pi / 2) - pi / 4| ≤ 1 / (2 * m) :=
     (y m).trans (one_div_le_one_div_of_le (by positivity) (by linarith))
    have b3 := F m E
    have b4 : |2 * sin v * ((T m (pi / 2) - pi / 4) -
     (T m (pi / 2) - T m v))| ≤ 1 / m + (2 + pi) / (m * sin v ^ 2) := by
     rw [abs_mul, An (by positivity)]
     have hr := sin_le_one v; have z : |(T m (pi / 2) - pi / 4) - (T m (pi / 2) - T m v)| ≤
      1 / (2 * m) + (2 + pi) / (4 * m * sin v ^ 2) :=
      (abs_sub _ _).trans (add_le_add b2 b3)
     refine (Ae z (by positivity)).trans ((AJ (show 2 * sin v ≤ 2 by linarith)
         (by positivity)).trans ?_)
     have hms : 0 < (m : ℝ) * sin v ^ 2 := by positivity
     have : (2 + pi) / (4 * (m : ℝ) * sin v ^ 2) ≤ (2 + pi) / (2 * (m * sin v ^ 2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
     linarith [show (2 : ℝ) * (1 / (2 * m)) = 1 / m by ring,
       show (2 : ℝ) * ((2 + pi) / (2 * (m * sin v ^ 2))) = (2 + pi) / (m * sin v ^ 2) by ring]
    have L : (2 / pi) * |cos (2 * (m : ℝ) * v) / (2 * m + 1) +
     2 * sin v * ((T m (pi / 2) - pi / 4) - (T m (pi / 2) - T m v))| ≤
     K / m := (Ae ((abs_add_le _ _).trans (add_le_add b1 b4))
     (by positivity)).trans_eq (by dsimp [K]; field_simp [d.ne']; ring)
    refine L.trans ((div_le_iff₀ d).mpr ?_)
    have : K < (M : ℝ) * q := (div_lt_iff₀ p).mp X
    have : (M : ℝ) ≤ m := Nat.cast_le.mpr (le_max_right _ _); nlinarith
 refine le_of_forall_pos_lt_add fun q p => ?_
 obtain ⟨M, h3, hMe⟩ := H (q / 2) (Zg p); have O := A v M h3
 have h2 : abs (S N v - |sin v|) ≤ |S M v - S N v| + abs (S M v - |sin v|) := by
  rw [abs_sub_comm (S M v) (S N v)]; simpa using abs_add_le (S N v - S M v) (S M v - |sin v|)
 linarith
private lemma Q2 {f : ℝ → ℝ} (K : IsRollingWidthFunction f) : (∫ x in 0..1, f x) ≤ 1 / pi ∧
 ((∫ x in 0..1, f x) = 1 / pi ↔ ∀ x : ℝ, f x = 1 / pi) := by
 obtain ⟨v, t, b⟩ := (isRollingWidthFunction_iff_cauchySine f).mp K
 have o : A1 f := (funext b) ▸ (Ql ⟨t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩).1.comp t.1
 let C : ℕ → ℝ := fun k => ∫ x in 0..1, cos (2 * ((k : ℝ) + 1) * v x)
 let S : ℕ → ℝ := fun k => ∫ x in 0..1, sin (2 * ((k : ℝ) + 1) * v x)
 let d : ℕ → ℝ := fun k => 4 * ((k : ℝ) + 1) ^ 2 - 1
 have e (k) : 0 < d k := by dsimp [d]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
 let F : ℕ → ℝ → ℝ := fun N x => (1 / pi) - (2 / pi) * ∑ k ∈ Al N,
  (C k * cos (2 * ((k : ℝ) + 1) * v x) + S k * sin (2 * ((k : ℝ) + 1) * v x)) / d k
 have p (N x) : |F N x - f x| ≤ 1 / (pi * (2 * (N : ℝ) + 1)) := by
  have E : F N x = (1 / 2) * ∫ y in 0..1, (2 / pi) * (1 - 2 * ∑ k ∈ Al N,
   cos (2 * ((k : ℝ) + 1) * (v y - v x)) / d k) := by
   have c : A1 fun y => ∑ k ∈ Al N, cos (2 * ((k : ℝ) + 1) * (v y - v x)) / d k :=
    continuous_finsetSum _ fun k _ => by have := t.1; fun_prop
   rw [A0, A9 Ai ((A7 (c.const_mul 2))), Ad, A0, integral_finsetSum fun k _ =>
    (A7 (by have := t.1; fun_prop : A1 _))]
   have r : ∀ k ∈ Al N, (∫ y in 0..1, cos (2 * ((k : ℝ) + 1) * (v y - v x)) / d k) =
    (C k * cos (2 * ((k : ℝ) + 1) * v x) +
     S k * sin (2 * ((k : ℝ) + 1) * v x)) / d k := fun k _ => by
    simp_rw [mul_sub, cos_sub, div_eq_mul_inv]
    rw [Ac, A8 ((A7 (by have := t.1; fun_prop : A1 _)))
      ((A7 (by have := t.1; fun_prop : A1 _))),
      Ac, Ac]
   rw [sum_congr rfl r]; simp [F]; ring
  rw [E, b x]; dsimp [cauchySineWidth]
  have B : A1 fun y => (2 / pi) * (1 - 2 * ∑ k ∈ Al N,
   cos (2 * ((k : ℝ) + 1) * (v y - v x)) / d k) := continuous_const.mul
   (continuous_const.sub (continuous_const.mul (continuous_finsetSum _ fun k _ => by
    have := t.1; fun_prop)))
  rw [← mul_sub, ← A9 (A7 B) ((A7 (by have := t.1; fun_prop : A1 _))),
    abs_mul, An (by norm_num : (0 : ℝ) < 1 / 2)]
  exact ((Ae ((abs_integral_le_integral_abs ZE).trans ((A6 ZE
   ((A7 (AP.comp (by have := t.1; fun_prop))))
   Ai (g := fun _ => 2 / (pi * (2 * (N : ℝ) + 1)))
   fun y _ => Wj N (v y - v x)).trans_eq
   (by rw [Ad, ZD, one_mul])))
    (by norm_num)).trans_eq (by ring))
 have h (N) : |(1 / pi - (2 / pi) * ∑ k ∈ Al N, (C k ^ 2 + S k ^ 2) / d k) - ∫ x in 0..1, f x| ≤
  1 / (pi * (2 * (N : ℝ) + 1)) := by
  have D : (∫ x in 0..1, F N x) = 1 / pi - (2 / pi) * ∑ k ∈ Al N, (C k ^ 2 + S k ^ 2) / d k := by
   have c : A1 fun x => ∑ k ∈ Al N,
    (C k * cos (2 * ((k : ℝ) + 1) * v x) + S k * sin (2 * ((k : ℝ) + 1) * v x)) / d k :=
    continuous_finsetSum _ fun k _ => by have := t.1; fun_prop
   dsimp [F]; rw [A9 Ai ((A7 (c.const_mul (2 / pi)))), Ad, sub_zero, one_mul,
    A0, integral_finsetSum fun k _ => (A7 (by have := t.1; fun_prop : A1 _))]
   congr 2; refine sum_congr rfl fun k _ => ?_
   simp_rw [div_eq_mul_inv]; rw [Ac, A8 ((A7 (by have := t.1; fun_prop : A1 _)))
       ((A7 (by have := t.1; fun_prop : A1 _))),
     A0, A0]; dsimp [C, S];
       ring
  have m : A1 (F N) := continuous_const.sub (continuous_const.mul
   (continuous_finsetSum _ fun k _ => by have := t.1; fun_prop))
  rw [← D, ← A9 (A7 m) (A7 o)]
  exact (abs_integral_le_integral_abs ZE).trans ((A6 ZE ((A7 (AP.comp (m.sub o))))
   Ai fun x _ => p N x).trans (by simp))
 have u : ∀ a > 0, ∃ N : ℕ, 1 / (pi * (2 * (N : ℝ) + 1)) < a := fun a z => by
  obtain ⟨N, q⟩ := exists_nat_gt (1 / (pi * a)); refine ⟨N, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  have := (div_lt_iff₀ (Zu A5 z)).mp q; nlinarith [A5, Nat.cast_nonneg (α := ℝ) N]
 refine ⟨le_of_forall_pos_lt_add fun a z => by
  obtain ⟨N, q⟩ := u a z; have T : 0 ≤ (2 / pi) * ∑ k ∈ Al N, (C k ^ 2 + S k ^ 2) / d k :=
   Zt (by positivity) (sum_nonneg fun k _ => Zb (by positivity) (e k).le)
  linarith [(abs_le.mp (h N)).1], ⟨fun n => ?_, fun J => by simp [J]⟩⟩
 have l (k) : C k = 0 ∧ S k = 0 := by
  have G : (2 / pi) * ((C k ^ 2 + S k ^ 2) / d k) ≤ 0 := le_of_forall_pos_lt_add fun a z => by
   obtain ⟨M, H⟩ := u a z; let N := max M (k + 1)
   have O : (C k ^ 2 + S k ^ 2) / d k ≤ ∑ j ∈ Al N, (C j ^ 2 + S j ^ 2) / d j :=
    Finset.single_le_sum (fun j _ => Zb (add_nonneg (Ag _) (Ag _)) (e j).le)
     (mem_range.mpr ((Nat.lt_succ_self k).trans_le (le_max_right _ _)))
   have r := (abs_le.mp (h N)).2; rw [n] at r; have R : (M : ℝ) ≤ N := Nat.cast_le.mpr (Zs _ _)
   have q : 1 / (pi * (2 * (N : ℝ) + 1)) < a := (one_div_le_one_div_of_le
    (Zu A5 (by positivity)) (by nlinarith [A5])).trans_lt H
   have w := (abs_le.mp (h N)).1; rw [n] at w; linarith [Ae O (by positivity : (0 : ℝ) ≤ 2 / pi)]
  have s : (C k ^ 2 + S k ^ 2) * (d k)⁻¹ ≤ 0 := by
   simpa only [div_eq_mul_inv] using nonpos_of_mul_nonpos_right G
    (by positivity : (0 : ℝ) < 2 / pi)
  have : C k ^ 2 + S k ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left s (inv_pos.mpr (e k))
  exact ⟨by nlinarith [Ag (C k), Ag (S k)], by nlinarith [Ag (C k), Ag (S k)]⟩
 intro x; refine eq_of_abs_sub_nonpos (le_of_forall_pos_lt_add fun a z => ?_)
 obtain ⟨N, q⟩ := u a z; have L := p N x; have A : F N x = 1 / pi := by simp [F, (l _).1, (l _).2]
 rw [A, abs_sub_comm] at L; linarith
private lemma Qe {g : ℝ → ℝ} (h : Ab g pi) :
 Ab g (2 * pi) := fun θ => by rw [two_mul, ← add_assoc, h, h]
private lemma Ws (c : ℝ) : (∫ d in 0..2 * pi, |sin (c - d)|) = 4 := by
 have v : A1 (fun t => |sin t|) := AP.comp As
 have z : Ab (fun t => |sin t|) pi := fun t => by simp [sin_add_pi]
 have u := P4 (Qe z) (fun a b => v.intervalIntegrable a b) (c - 2 * pi); rw [AE] at u
 rw [AM (fun t => |sin t|) c, sub_zero, u, Pv v z, A2 fun t ht => AA
  (AG (uIcc_of_le A5.le ▸ ht).1 (uIcc_of_le A5.le ▸ ht).2),
  integral_sin, cos_zero, cos_pi]; norm_num
private lemma Vo {T : ℝ} (j : 0 < T) {g : ℝ → ℝ} (z : A1 g)
 (v : ∀ x ∈ Icc (0 : ℝ) T, 0 ≤ g x) (k : (∫ x in 0..T, g x) = 0) :
 ∀ x ∈ Icc (0 : ℝ) T, g x = 0 := fun x hx => by
 by_contra hne
 have c : 0 < g x := Zq (v x hx) (Ne.symm hne)
 obtain ⟨r, hr, d⟩ := Metric.continuousAt_iff.mp (Z3 z) (g x / 2) (Zg c)
 let a := max 0 (x - r / 2); let b := min T (x + r / 2)
 have u : a < b := max_lt (lt_min j (by linarith [hx.1]))
   (lt_min (by linarith [hx.2]) (by linarith))
 rw [← A4 (Zm z 0 a) (Zm z a T), ← A4 (Zm z a b) (Zm z b T)] at k
 have h1 : 0 ≤ ∫ t in 0..a, g t := Ak (Zs _ _)
  fun t ht => v t ⟨ht.1, ht.2.trans (u.le.trans (Ap _ _))⟩
 have h3 : 0 ≤ ∫ t in b..T, g t := Ak (Ap _ _)
  fun t ht => v t ⟨(Zs _ _).trans (u.le.trans ht.1), ht.2⟩
 have h := A6 u.le Ai (Zm z a b) (f := fun _ => g x / 2) fun t ht => by
  have e := d (show dist t x < r by
   rw [Ar, abs_lt]
   exact ⟨by linarith [ht.1, le_max_right 0 (x - r / 2)],
     by linarith [ht.2, At T (x + r / 2)]⟩)
  rw [Ar] at e; linarith [(abs_lt.mp e).1]
 simp only [Ad] at h; nlinarith [mul_pos (Ao.mpr u) (half_pos c)]
private lemma W9 {T : ℝ} (t : 0 < T) (x : ℝ) :
 let y := x - (Int.floor (x / T) : ℝ) * T; y ∈ Ico (0 : ℝ) T ∧ ∀ {g : ℝ → ℝ}, Ab g T → g y = g x :=
 ⟨⟨Aq.mpr ((le_div_iff₀ t).mp (floor_le _)),
  by linarith [(div_lt_iff₀ t).mp (Zp (x / T))]⟩,
  fun u => by simpa [AE] using (u.int_mul (Int.floor (x / T)) (x - (Int.floor (x / T) : ℝ) *
    T)).symm⟩
private lemma Qj {T : ℝ} (u : 0 < T) {g : ℝ → ℝ} (b : A1 g)
 (d : Ab g T) (t : ∀ x, 0 ≤ g x) (c : (∫ x in 0..T, g x) = 0)
 (x : ℝ) : g x = 0 := by
 obtain ⟨v, a⟩ := W9 u x; rw [← a d]; exact Vo u b (fun z _ => t z) c _ ⟨v.1, v.2.le⟩
private lemma Wa {T : ℝ} (c : 0 < T) {g : ℝ → ℝ} (l : A1 g) (m : Ab g T) :
 ∃ v ∈ Icc (0 : ℝ) T, ∃ u ∈ Icc (0 : ℝ) T, (∀ x,
  g v ≤ g x ∧ g x ≤ g u) ∧ BddBelow (Set.range g) ∧ BddAbove (Set.range g) ∧
  sInf (Set.range g) = g v ∧ sSup (Set.range g) = g u := by
 obtain ⟨v, j, e⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, c.le⟩ (Z6 l)
 obtain ⟨u, h, d⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, c.le⟩ (Z6 l)
 have t (x) : g v ≤ g x ∧ g x ≤ g u := by
  obtain ⟨b, k⟩ := W9 c x; exact ⟨k m ▸ e ⟨b.1, b.2.le⟩, k m ▸ d ⟨b.1, b.2.le⟩⟩
 have a : BddBelow (Set.range g) := ⟨g v, by rintro _ ⟨x, rfl⟩; exact (t x).1⟩
 have z : BddAbove (Set.range g) := ⟨g u, by rintro _ ⟨x, rfl⟩; exact (t x).2⟩
 exact ⟨v, j, u, h, t, a, z, Zo (csInf_le a ⟨v, rfl⟩)
  (le_csInf (range_nonempty g) (by rintro _ ⟨x, rfl⟩; exact (t x).1)),
   Zo (csSup_le (range_nonempty g) (by rintro _ ⟨x, rfl⟩; exact (t x).2))
     (le_csSup z ⟨u, rfl⟩)⟩
private lemma Q4 {f : ℝ → ℝ} (h : IsRollingWidthFunction f) : A1 f ∧ Ab f 1 ∧ (∀ x, 0 < f x) ∧
 BddBelow (Set.range f) ∧ BddAbove (Set.range f) := by
 obtain ⟨g, t, u⟩ := (isRollingWidthFunction_iff_cauchySine f).mp h
 have v : AL g := ⟨t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩; have z := Ql v
 have a : A1 f := (funext u) ▸ z.1.comp t.1
 have b : Ab f 1 := fun x => by rw [u (x + 1), u x, t.2.2.1 x, Qe z.2]
 have c := Po v; obtain ⟨_, _, _, _, _, e, d, _, _⟩ := Wa Z0 a b
 exact ⟨a, b, fun x => by
  rw [u x, ← c.2.2.2.2.1 (g x)]; exact Pw c.1.1 c.1.2.2.1 _, e, d⟩
private lemma We {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
 (O : Ab h (2 * pi)) (T : ∀ u : ℝ, 0 < h u + deriv (deriv h) u)
 (ho : (∫ u in 0..2 * pi, (h u + deriv (deriv h) u)) = 1) :
 B6 (Aj h) = (1 / 2 : ℝ) * ∫ u in 0..2 * pi, (h u ^ 2 - deriv h u ^ 2) := by
 let A := fun u => h u + deriv (deriv h) u; obtain ⟨hH, _, _, hv, hw⟩ := P7 hh O
 obtain ⟨_, _, _, _, _, _, _, ⟨hD, _, _, _⟩, _, _, _, _⟩ := Pf hh O T ho
 obtain ⟨c, hx⟩ := hD.2.2.1; let D := fun u => c 0 * cos u + c 1 * sin u
 have h8 : ∀ u, inner ℝ c (unitNormal u) = D u := fun u => by simp [D, Pd, unitNormal, planePoint]
 let z := fun u => h u - D u; have hJ : ContDiff ℝ 2 D := by unfold D; fun_prop
 have s : ContDiff ℝ 2 z := hh.sub hJ
 have h7 : Ab z (2 * pi) := fun u => by simp [z, D, O u, cos_add_two_pi, sin_add_two_pi]
 have hY : deriv D = fun u => -(c 0 * sin u) + c 1 * cos u := funext fun u =>
  ((((Ay u).const_mul _).add ((Az u).const_mul _)).congr_deriv (by ring)).deriv
 have w (u) : z u + deriv (deriv z) u = A u := by
  have hZ : deriv (deriv D) u = -D u := by
   rw [hY]; exact ((((Az u).const_mul _).neg.add
    ((Ay u).const_mul _)).congr_deriv (by dsimp [D]; ring)).deriv
  dsimp [z, A]; rw [Y7 hh hJ u, hZ]; ring
 obtain ⟨h9, hG, J⟩ := Metric.isOpen_iff.mp isOpen_interior c hx; have n (u) : 0 < z u := by
  have hK := AI (J (by
   rw [mem_ball, Am, AO, norm_smul, Pz, mul_one, norm_of_nonneg (by positivity)]; linarith :
   c + (h9 / 2) • unitNormal u ∈ ball c h9)) u
  rw [inner_add_left, inner_smul_left, Pq, h8] at hK
  simp only [z, conj_trivial, mul_one] at hK ⊢; linarith
 let y := Aj z; let d := P1 z
 obtain ⟨_, _, _, _, _, _, _, ⟨l, _, _, _⟩, hf, _, e, _⟩ := Pf s h7 (fun u => (w u).symm ▸ T u)
  (by simp_rw [w]; exact ho)
 have hE : Aj h = (fun p : Plane => p + c) '' y := by
  ext p; refine ⟨fun hp => ⟨p - c, fun u => ?_, AE p c⟩, ?_⟩
  · have := hp u; rw [Zl, h8]; dsimp [z]; linarith
  · rintro ⟨q, hq, rfl⟩ u; have := hq u; rw [Zh, h8]; dsimp [z] at this; linarith
 have hs : volume (Aj h) = volume y := by
  rw [hE, image_add_right, MeasureTheory.measure_preimage_add_right]
 have ha : (0 : Plane) ∈ interior y := mem_interior.mpr ⟨ball 0 h9, fun p hp u => by
  have hm := AI (J (by
   rw [mem_ball, Am, add_sub_cancel_right]
   simpa [Am] using hp : p + c ∈ ball c h9)) u
  rw [Zh, h8] at hm; dsimp [z]; linarith,
  isOpen_ball, mem_ball_self hG⟩
 have m := (strictlyConvexBody_supportCurve_unique l).2 _ e
 let Ψ : Plane → Plane := fun q => q 0 • d (q 1)
 let p0 : Plane →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
  (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
 let p1 : Plane →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp
  (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
 let C : Plane → Plane →L[ℝ] Plane := fun q =>
  p0.smulRight (d (q 1)) + p1.smulRight ((q 0 * A (q 1)) • uT (q 1))
 have hd (q) : HasFDerivAt Ψ (C q) q := by
  obtain ⟨h0d, h1d⟩ := Q9 s (q 1); rw [w (q 1)] at h0d h1d
  have j6 : HasFDerivAt (fun t => (EuclideanSpace.equiv (Fin 2) ℝ) (d t))
   (ContinuousLinearMap.pi fun i : Fin 2 => (ContinuousLinearMap.id ℝ ℝ).smulRight
    (A (q.ofLp 1) * (uT (q.ofLp 1)).ofLp i)) (q.ofLp 1) :=
   hasFDerivAt_pi.mpr fun i => by
    fin_cases i
    · exact h0d.hasFDerivAt.congr_fderiv (by ext; simp [unitTangent, planePoint]; ring)
    · exact h1d.hasFDerivAt.congr_fderiv (by ext; simp [unitTangent, planePoint]; ring)
  have a0 : Aa d (A (q 1) • uT (q 1)) (p1 q) :=
   ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp (q 1)
    j6).hasDerivAt.congr_deriv (Pk (by simp) (by simp))
  exact (p0.hasFDerivAt.smul (a0.hasFDerivAt.comp q p1.hasFDerivAt)).congr_fderiv (by
   refine ContinuousLinearMap.ext fun v => Pk ?_ ?_
   · simp [C, p0, p1]; ring
   · simp [C, p0, p1]; ring)
 have hS (q) : (C q).det = q 0 * z (q 1) * A (q 1) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_two]
  have hm : ∀ i j : Fin 2, LinearMap.toMatrix b.toBasis b.toBasis (C q).toLinearMap i j =
   (C q (b j)) i := fun i j => by simp [LinearMap.toMatrix_apply, b]
  have j3 : C q (b 0) = d (q 1) := by ext i; simp [C, p0, p1, b, EuclideanSpace.basisFun_apply]
  have j4 : C q (b 1) = (q 0 * A (q 1)) • uT (q 1) := by
   ext i; simp [C, p0, p1, b, EuclideanSpace.basisFun_apply, mul_smul]
  simp only [hm, j3, j4, PiLp.smul_apply, smul_eq_mul, d, P1, PiLp.add_apply, unitNormal,
   unitTangent, P3, P2]
  linear_combination q.ofLp 0 * z (q.ofLp 1) * A (q.ofLp 1) * cos_sq_add_sin_sq (q.ofLp 1)
 let U : SP := {q | q 0 ∈ Ioo 0 1 ∧ q 1 ∈ Ioo 0 (2 * pi)}
 let B : SP := {q | q 0 ∈ Icc 0 1 ∧ q 1 ∈ Icc 0 (2 * pi)}; have hC : MeasurableSet U :=
  ((isOpen_Ioo.preimage p0.continuous).inter (isOpen_Ioo.preimage p1.continuous)).measurableSet
 have hBm : MeasurableSet B := ((isClosed_Icc.preimage p0.continuous).inter (isClosed_Icc.preimage
  p1.continuous)).measurableSet
 have hu : InjOn Ψ U := fun E F X o heq => by
  have hA : ∀ {H h5 M G : ℝ}, 0 < H → H < h5 → H • d M ≠ h5 • d G :=
   fun {H h5 M G} hl hlt he => (m.2.2.1 ▸ ⟨G, rfl⟩ : d G ∈ frontier y).2 (by
    have h6 := hl.trans hlt
    rw [show d G = (H / h5) • d M + (1 - H / h5) • (0 : Plane) by
     rw [smul_zero, add_zero, div_eq_inv_mul, mul_smul, he, inv_smul_smul₀ h6.ne']]
    exact l.2.1.combo_self_interior_mem_interior (e M).1 ha
     (Zc hl h6).le (Ao.mpr ((div_lt_one h6).mpr hlt)) (by ring))
  have hN : E 0 = X 0 := (lt_trichotomy (E 0) (X 0)).elim (fun h => (hA F.1.1 h heq).elim)
   (fun h => h.elim id fun h => (hA o.1.1 h heq.symm).elim)
  have j1 : d (E 1) = d (X 1) :=
   smul_right_injective Plane o.1.1.ne' (by dsimp [Ψ] at heq; rwa [hN] at heq)
  obtain ⟨k, hk⟩ := hf (d (E 1)) (m.2.2.1 ▸ ⟨E 1, rfl⟩) (E 1) (X 1)
   (e (E 1)).2 (by rw [j1]; exact (e (X 1)).2)
  have hk1 : (-1 : ℤ) < k := by
   exact_mod_cast lt_of_mul_lt_mul_right
    (by linarith [F.2.1, F.2.2, o.2.1, o.2.2] : (-1 : ℝ) * (2 * pi) < k * (2 * pi)) Au.le
  have hk2 : k < (1 : ℤ) := by
   exact_mod_cast lt_of_mul_lt_mul_right
    (by linarith [F.2.1, F.2.2, o.2.1, o.2.2] : (k : ℝ) * (2 * pi) < 1 * (2 * pi)) Au.le
  exact Pk hN (by rw [hk, show k = 0 by omega]; simp)
 have j0 : Ψ '' B = y := by
  ext p; refine ⟨?_, fun hp => ?_⟩
  · rintro ⟨q, hq, rfl⟩
    simpa [Ψ] using l.2.1 (e (q 1)).1 (AI ha) hq.1.1 (Aq.mpr hq.1.2) (by ring)
  · by_cases hp0 : p = 0
    · subst hp0; exact ⟨0, ⟨⟨le_rfl, ZE⟩, ⟨le_rfl, Au.le⟩⟩, by simp [Ψ]⟩
    obtain ⟨R, hR⟩ := l.1.isBounded.subset_closedBall (0 : Plane)
    let S : Set ℝ := {t | 1 ≤ t ∧ t • p ∈ y}; have hM : 0 < ‖p‖ := norm_pos_iff.mpr hp0
    have hI : BddAbove S := ⟨max 1 (R / ‖p‖), fun t ht => ((le_div_iff₀ hM).mpr (by
     have hb := mem_closedBall_zero_iff.mp (hR ht.2)
     rwa [norm_smul, norm_of_nonneg (by linarith [ht.1])] at hb)).trans (le_max_right _ _)⟩
    have K : sSup S ∈ S := (isClosed_Ici.inter
     (l.1.isClosed.preimage (by fun_prop : A1 fun t : ℝ => t • p))).csSup_mem
     ⟨1, (le_rfl : (1 : ℝ) ≤ 1), by simpa using hp⟩ hI
    have hc : 0 < sSup S := zero_lt_one.trans_le K.1
    have j7 : sSup S • p ∈ frontier y := ⟨subset_closure K.2, fun hi => by
     obtain ⟨δ, j8, hb⟩ := Metric.isOpen_iff.mp isOpen_interior _ hi
     have j9 : 0 < δ / (2 * ‖p‖) := Zc j8 (by positivity)
     refine not_lt.mpr (le_csSup hI (a := sSup S + δ / (2 * ‖p‖))
      ⟨by linarith [K.1], AI (hb ?_)⟩) (by linarith)
     rw [mem_ball, Am, add_smul, AO, norm_smul,
      norm_of_nonneg j9.le]; field_simp [hM.ne']; linarith⟩
    obtain ⟨u, ja⟩ := m.2.2.1 ▸ j7; obtain ⟨hB, jb⟩ := W9 Au u
    set hj := u - (Int.floor (u / (2 * pi)) : ℝ) * (2 * pi)
    have hT : d hj = sSup S • p := (show d hj = d u by
     simpa [hj, AE] using (m.2.1.int_mul (Int.floor (u / (2 * pi))) hj).symm).trans ja
    exact ⟨Ax (sSup S)⁻¹ hj, ⟨⟨B0.mpr hc.le, inv_le_one_of_one_le₀ K.1⟩,
     hB.1, hB.2.le⟩, by dsimp [Ψ]; rw [P3, P2, hT, inv_smul_smul₀ hc.ne']⟩
 let e2 : (ℝ × ℝ) ≃ᵐ Plane :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
 have hmp : MeasureTheory.MeasurePreserving e2 (volume.prod volume) volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
 have hQ : volume (B \ U) = 0 := by
   rw [← hmp.measure_preimage (hBm.diff hC).nullMeasurableSet]
   refine measure_mono_null (t := ({(0 : ℝ)} ×ˢ Set.univ) ∪ ({(1 : ℝ)} ×ˢ Set.univ)
     ∪ (Set.univ ×ˢ {(0 : ℝ)}) ∪ (Set.univ ×ˢ {2 * pi})) (fun ⟨r, u⟩ h => ?_) ?_
   · obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, hn⟩ : ((0 ≤ r ∧ r ≤ 1) ∧ 0 ≤ u ∧ u ≤ 2 * pi) ∧
         ¬((0 < r ∧ r < 1) ∧ 0 < u ∧ u < 2 * pi) := h
     rcases eq_or_lt_of_le h1 with rfl | h1; · simp
     rcases eq_or_lt_of_le h2 with rfl | h2; · simp
     rcases eq_or_lt_of_le h3 with rfl | h3; · simp
     rcases eq_or_lt_of_le h4 with rfl | h4; · simp
     exact (hn ⟨⟨h1, h2⟩, h3, h4⟩).elim
   · have hO (a : ℝ) : (volume.prod volume) ({a} ×ˢ (Set.univ : Set ℝ)) = 0 := by
       rw [Measure.prod_prod, volume_singleton, zero_mul]
     have hP (b : ℝ) : (volume.prod volume) ((Set.univ : Set ℝ) ×ˢ {b}) = 0 := by
       rw [Measure.prod_prod, volume_singleton, mul_zero]
     exact measure_union_null (measure_union_null (measure_union_null (hO 0) (hO 1)) (hP 0)) (hP _)
 have hy : volume y = volume (Ψ '' U) := by
  have h0 := MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
   volume (fun q _ => (hd q).differentiableAt.differentiableWithinAt) hQ
  have j5 : U ⊆ B := fun q hq => ⟨⟨hq.1.1.le, hq.1.2.le⟩, hq.2.1.le, hq.2.2.le⟩
  have j2 : Ψ '' B = Ψ '' U ∪ Ψ '' (B \ U) := by
   rw [← image_union, union_comm, sdiff_union_of_subset j5]
  rw [← j0, j2]; exact le_antisymm ((MeasureTheory.measure_union_le _ _).trans (by simp [h0]))
    (measure_mono subset_union_left)
 have hX := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image volume
  hC (fun q _ => (hd q).hasFDerivWithinAt) hu
 have hz : ∀ {b : ℝ} (hb : 0 ≤ b) {g : ℝ → ℝ}, A1 g → (∀ t ∈ Ioc 0 b, 0 ≤ g t) →
  (∫⁻ t in Ioo 0 b, ofReal (g t)) = ofReal (∫ t in 0..b, g t) :=
  fun {b} hb {g} hg hgn => by
   have hL : 0 ≤ᵐ[volume.restrict (Ioc 0 b)] g :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hgn)
   rw [restrict_Ioo_eq_restrict_Ioc, ← ofReal_integral_eq_lintegral_ofReal (Zm hg 0 b).1 hL,
    ← integral_of_le hb]
 have hF : (∫⁻ q in U, ofReal |(C q).det|) =
  ofReal ((1 / 2 : ℝ) * ∫ u in 0..2 * pi, z u * A u) := by
  rw [← lintegral_indicator hC, show (indicator U fun q =>
   ofReal |(C q).det|) = indicator U fun x =>
    ofReal (x 0 * (z (x 1) * A (x 1))) from funext fun q => by
   by_cases hq : q ∈ U
   · rw [indicator_of_mem hq, indicator_of_mem hq, hS q,
    An (Zu (Zu hq.1.1 (n _)) (T _)), mul_assoc]
   · simp [indicator_of_notMem hq],
    ← hmp.lintegral_comp_emb e2.measurableEmbedding]
  have hW : (fun xy : ℝ × ℝ => indicator U (fun x =>
   ofReal (x 0 * (z (x 1) * A (x 1)))) (e2 xy)) =
   fun xy => indicator (Ioo 0 1) (fun r => ofReal r) xy.1 * indicator (Ioo 0 (2 * pi))
    (fun u => ofReal (z u * A u)) xy.2 := funext fun ⟨r, u⟩ => by
   by_cases h1 : r ∈ Ioo 0 1 <;> by_cases h2 : u ∈ Ioo 0 (2 * pi)
   · have hm : e2 (r, u) ∈ U := ⟨h1, h2⟩
     rw [indicator_of_mem hm, indicator_of_mem h1, indicator_of_mem h2, ← ofReal_mul h1.1.le]; rfl
   · have hm : e2 (r, u) ∉ U := fun h => h2 h.2; simp [hm, h2]
   · have hm : e2 (r, u) ∉ U := fun h => h1 h.1; simp [hm, h1]
   · have hm : e2 (r, u) ∉ U := fun h => h1 h.1; simp [hm, h1]
  simp_rw [hW]; have hf1 : Measurable (indicator (Ioo 0 1) fun r => ofReal r) :=
   measurable_ofReal.indicator measurableSet_Ioo
  have hf2 : Measurable (indicator (Ioo 0 (2 * pi)) fun u => ofReal (z u * A u)) :=
   (measurable_ofReal.comp (s.continuous.mul hH).measurable).indicator measurableSet_Ioo
  rw [MeasureTheory.lintegral_prod_mul hf1.aemeasurable hf2.aemeasurable,
   lintegral_indicator measurableSet_Ioo,
   lintegral_indicator measurableSet_Ioo,
   hz (b := 1) ZE (g := fun r => r) continuous_id (fun r hr => hr.1.le),
   hz (b := 2 * pi) Au.le (g := fun u => z u * A u) (by fun_prop)
     (fun u _ => Zt (n u).le (T u).le),
   show (∫ r in 0..1, r) = 1 / 2 by simp,
   ← ofReal_mul (by norm_num)]
 have hL : 0 ≤ ∫ u in 0..2 * pi, z u * A u := Ak Au.le fun u _ => Zt (n u).le (T u).le
 have N : ContDiff ℝ 1 (deriv h) := (contDiff_succ_iff_deriv.mp hh).2.2
 have hV : (∫ u in 0..2 * pi, z u * A u) = ∫ u in 0..2 * pi, (h u ^ 2 - deriv h u ^ 2) := by
  have hU : (∫ u in 0..2 * pi, (h u * deriv (deriv h) u + deriv h u ^ 2)) = 0 := by
   rw [Ah (f := fun t => h t * deriv h t)
    (fun u _ => ((hh.differentiable (by norm_num) u).hasDerivAt.mul
      (N.differentiable one_ne_zero u).hasDerivAt).congr_deriv (by ring))
    (A3),
    show h (2 * pi) = h 0 by simpa using O 0,
    show deriv h (2 * pi) = deriv h 0 by simpa using Q0 O 0, sub_self]
  have hc1 := hh.continuous; have hc2 := N.continuous; have hc3 := N.continuous_deriv le_rfl
  calc (∫ u in 0..2 * pi, z u * A u)
      = (∫ u in 0..2 * pi, h u * A u) - (c 0 * (∫ u in 0..2 * pi, A u * cos u) +
            c 1 * ∫ u in 0..2 * pi, A u * sin u) := by
        simp_rw [show ∀ u, z u * A u = h u * A u -
          (c 0 * (A u * cos u) + c 1 * (A u * sin u)) from fun u => by
            dsimp [z, D]; ring]
        rw [A9 (A3) A3, A8 A3 A3, A0, A0]
   _ = (∫ u in 0..2 * pi, (h u ^ 2 - deriv h u ^ 2)) +
    ∫ u in 0..2 * pi, (h u * deriv (deriv h) u + deriv h u ^ 2) := by
    rw [hv, hw, mul_zero, mul_zero, add_zero, ZD, ← A8 (A3) (A3)]
    exact A2 fun u _ => by dsimp [A]; ring
   _ = _ := by rw [hU, add_zero]
 unfold B6 planarArea; rw [hs, hy, ← hX, hF, toReal_ofReal (by positivity), hV]
private lemma Q7 {K : SP} {f : ℝ → ℝ} (l : AC K) (T : AH K f) :
 let h := supportFun K; let w := widthFun K
 ContDiff ℝ 2 h ∧ Ab h (2 * pi) ∧ (∀ v : ℝ, 0 < h v + deriv (deriv h) v) ∧
  (∫ v in 0..2 * pi, (h v + deriv (deriv h) v)) = 1 ∧
  K = Aj h ∧ ContDiff ℝ 2 w ∧ Ab w pi ∧
  (∀ v : ℝ, 0 < w v) ∧
  (∀ v : ℝ, deriv w v = deriv h v + deriv h (v + pi)) ∧
  (∀ v : ℝ, w v + deriv (deriv w) v =
   (h v + deriv (deriv h) v) + (h (v + pi) + deriv (deriv h) (v + pi))) ∧
  (∀ g : ℝ → ℝ, A1 g → (∫ x in 0..1, g (f x)) =
   (1 / 2 : ℝ) * ∫ v in 0..2 * pi, g (w v) * (w v + deriv (deriv w) v)) ∧
  ((∀ x : ℝ, f x = 1 / pi) ↔ ∀ v : ℝ, w v = 1 / pi) := by
 intro h w; have m : ContDiff ℝ 2 h := l.2.2.1; have F : Ab h (2 * pi) := P9 K
 obtain ⟨y, _, B, e, N⟩ := Pl l; have J : ContDiff ℝ 2 w := m.add (m.comp (contDiff_id.add Z9))
 have q : Ab w pi := Q5 K; have O : ∀ v, deriv w v = deriv h v + deriv h (v + pi) := fun v =>
  (((Za m (by norm_num)) v).hasDerivAt.add
    ((((Za m (by norm_num)) (v + pi)).hasDerivAt.comp
      (h := fun u => u + pi) v ((Aw v).add_const _)).congr_deriv
      (Zr _))).deriv
 have j (v) : w v + deriv (deriv w) v =
  (h v + deriv (deriv h) v) + (h (v + pi) + deriv (deriv h) (v + pi)) := by
  have S := Y8 (f := h) (g := fun u => h (u + pi)) m (by fun_prop) v
  rw [Wb m v] at S; change h v + h (v + pi) + deriv (deriv fun u => h u + h (u + pi)) v = _
  rw [S]; ring
 have L : A1 f := (Q4 ⟨K, T⟩).1; rcases T with ⟨_, _, _, U, z, r, hfeq⟩
 have k : U = P1 h := funext fun v => Pp l.1 (r v).1 (e v).1 (r v).2 (e v).2
 let c := fun v => h v + deriv (deriv h) v; obtain ⟨i, C, _⟩ := P7 m F; let s := signedArcLength U z
 have d (v) : s v = ∫ t in z..v, c t := by dsimp [s]; rw [k]; exact N z v
 have n (v) : Aa s (c v) v := (funext d) ▸ AD (A7 i) (i.stronglyMeasurableAtFilter _ _) (Z3 i)
 have H : ∀ v, s (v + 2 * pi) = s v + 1 :=
  (((strictlyConvexBody_supportCurve_unique l.1).2 _ r).2.2.2.2.2 z).2.2.2 l.2.1
 have A : Surjective s := Q3 (continuous_iff_continuousAt.mpr fun v => (n v).continuousAt) H Au Z0
 refine ⟨m, F, l.2.2.2, B, y, J, q, Pw l.1.1 l.1.2.2.1, O, j, fun g hg => ?_,
  ⟨fun R v => (hfeq v).symm.trans (R _), fun M x => by
   obtain ⟨v, rfl⟩ := A x; exact (hfeq v).trans (M v)⟩⟩
 have o := integral_comp_mul_deriv (a := z) (b := z + 2 * pi)
  (f := s) (f' := c) (g := fun x => g (f x)) (fun v _ => n v) (Z6 i) (hg.comp L)
 have G : s z = 0 := (by rw [d, integral_same]); have G : s z = 0 := by simp [d]
 rw [H z, G, ZF] at o
 have E : Ab (fun v => g (w v) * c v) (2 * pi) := fun v => by simp only [w, c, Qe q v, C v]
 have p : A1 (fun v => g (w v) * c v) := (hg.comp J.continuous).mul i
 have h1 : (∫ x in 0..1, g (f x)) = ∫ v in 0..2 * pi, g (w v) * c v := by
  rw [← o, A2 fun v _ => show ((fun x => g (f x)) ∘ s) v * c v = g (w v) * c v
   by dsimp [comp_apply, s, w]; rw [hfeq v]]
  exact P4 E (fun a b => (Zm p) a b) z
 have h2 : (∫ v in 0..2 * pi, g (w v) * c (v + pi)) = ∫ v in 0..2 * pi, g (w v) * c v := by
  have D := Af (fun v => g (w v) * c v) pi (a := 0) (b := 2 * pi)
  rw [ZF, add_comm (2 * pi), P4 E (fun a b => (Zm p) a b) pi] at D
  exact (A2 fun v _ => by simp [q v]).trans D
 have X : (∫ v in 0..2 * pi, g (w v) * (w v + deriv (deriv w) v)) =
  (∫ v in 0..2 * pi, g (w v) * c v) + ∫ v in 0..2 * pi, g (w v) * c (v + pi) := by
  rw [← A8 (A7 p) (A3)]; exact A2 fun v _ => by rw [j v]; dsimp [c]; ring
 linarith
private lemma Wy {t : ℝ} (n : 0 < t) (u : 0 < cos t ∧ cos t < 1) : ∃ M : ℕ, 0 < M ∧
 (pi / 2) * cos t ^ (2 * M) ≤ (t / 2) * P8 (2 * M) := by
 let q := cos t ^ 2; have v : 0 < q ∧ q < 1 := ⟨sq_pos_of_pos u.1, by nlinarith [u.1, u.2]⟩
 have g : ∀ m : ℕ, 0 < m → (m : ℝ) * (1 - q) * q ^ m ≤ 1 := fun m o => by
  have z := AJ
   (one_add_mul_sub_le_pow (a := q⁻¹) (by linarith [inv_pos.mpr v.1]) m) (pow_nonneg v.1.le m)
  rw [← mul_pow, inv_mul_cancel₀ v.1.ne', one_pow] at z; cases m with
  | zero => omega
  | succ j =>
   have r : (q⁻¹ - 1) * q ^ (j + 1) = (1 - q) * q ^ j := by
    rw [pow_succ', sub_mul, ← mul_assoc, inv_mul_cancel₀ v.1.ne']; ring
   have s : q ^ (j + 1) ≤ q ^ j := pow_le_pow_of_le_one v.1.le v.2.le (Nat.le_succ j)
   have w : 0 ≤ ((j + 1 : ℕ) : ℝ) * (1 - q) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
   rw [add_mul, one_mul, mul_assoc, r] at z; nlinarith [pow_nonneg v.1.le (j + 1), Ae s w]
 obtain ⟨m, o⟩ := exists_nat_gt (10 * pi / (t ^ 2 * (1 - q) ^ 2)); let k := max m 1
 have b : 0 < k := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
 refine ⟨2 * k, by omega, le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (Vb.2.2.1 _).le)⟩
 have p := (Vb.2.2.2.2.2.2.1 (2 * k) (by omega)).1
 rw [show 4 * ((2 * k : ℕ) : ℝ) + 2 = 8 * k + 2 by push_cast; ring] at p
 have z : cos t ^ (2 * (2 * k)) ≤ 1 / ((k : ℝ) * (1 - q)) :=
  (le_div_iff₀' (Zu (Nat.cast_pos.mpr b) (by linarith))).mpr
    (by have := g k b; rw [show q ^ k = cos t ^ (2 * k) by dsimp [q]; rw [← pow_mul]] at this
        have d : cos t ^ (2 * (2 * k)) ≤ cos t ^ (2 * k) :=
          pow_le_pow_of_le_one u.1.le u.2.le (by omega)
        have c : 0 ≤ (k : ℝ) * (1 - q) := Zt (Nat.cast_nonneg _) (by linarith)
        nlinarith [Ae d c])
 have l : ((pi / 2) * cos t ^ (2 * (2 * k))) ^ 2 ≤ (pi ^ 2 / 4) / ((k : ℝ) * (1 - q)) ^ 2 := by
  have x : 0 ≤ cos t ^ (2 * (2 * k)) := pow_nonneg u.1.le _
  have := mul_self_le_mul_self (by positivity) (Ae z (by positivity : 0 ≤ pi / 2))
  have h : ((pi / 2) * cos t ^ (2 * (2 * k))) ^ 2 ≤
   ((pi / 2) * (1 / ((k : ℝ) * (1 - q)))) ^ 2 := by simpa only [sq] using this
  exact h.trans_eq (by rw [mul_one_div, div_pow]; ring)
 refine l.trans ((le_trans ?_ (Ae p (sq_nonneg (t / 2)))).trans_eq (by ring))
 rw [show (t / 2) ^ 2 * (pi / (8 * k + 2)) = (t ^ 2 / 4 * pi) / (8 * k + 2) by ring,
   div_le_div_iff₀ (sq_pos_of_pos (Zu (Nat.cast_pos.mpr b) (Ao.mpr v.2))) (by positivity)]
 have e : 10 * pi < (k : ℝ) * (t ^ 2 * (1 - q) ^ 2) :=
  ((div_lt_iff₀ (Zu (sq_pos_of_pos n) (sq_pos_of_pos (Ao.mpr v.2)))).mp o).trans_le
   (AJ (Nat.cast_le.mpr (Zs _ _)) (by positivity))
 have y : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr b
 have A := mul_lt_mul_of_pos_right e (show 0 < (k : ℝ) * pi by positivity)
 exact (Ae (show 8 * (k : ℝ) + 2 ≤ 10 * k by linarith) (by positivity)).trans
     (by linarith [show (k : ℝ) * (t ^ 2 * (1 - q) ^ 2) * (k * pi) = t ^ 2 * pi * (k * (1 - q)) ^ 2
         by ring])
private lemma Vv (H : ℝ) (a1 : 0 < H) : ∃ (K : SP) (f : ℝ → ℝ),
 AC K ∧ AQ K ∧ ContDiff ℝ (⊤ : ℕ∞) (supportFun K) ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧ AH K f ∧
  sInf (Set.range f) < H ∧ 1 / 2 - H < sSup (Set.range f) ∧
  (∫ x in 0..1, f x) < H := by
 let d : ℝ := min (1 / 4) (H / 8); have m : 0 < d := lt_min (by norm_num) (by positivity)
 have h : d ≤ 1 / 4 ∧ d ≤ H / 8 := ⟨Ap _ _, At _ _⟩
 have n : d ≤ pi / 2 := by linarith [h.1, pi_gt_three]
 have h5 : 0 < sin d := AV m (by linarith [pi_gt_three])
 have y : 0 < cos d ∧ cos d < 1 :=
  ⟨cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [h.1, pi_gt_three]⟩,
   by nlinarith [Zz d, sq_pos_of_pos h5]⟩
 obtain ⟨M, _, O⟩ := Wy m y; have E := Vb; let W := P8 (2 * M)
 let L := (d / pi) * W; let Z := 2 * pi * L + 4 * W
 have A : 0 < L := Zu (by positivity) (E.2.2.1 _)
 have D : 0 < Z := by dsimp [Z]; linarith [mul_pos Au A, E.2.2.1 (2 * M)]
 let c := fun z => Z⁻¹ * (L + cos z ^ (2 * M))
 have l : ContDiff ℝ (⊤ : ℕ∞) c := by unfold c; fun_prop
 have v : A1 c := l.continuous; have a0 : Even (2 * M) := ⟨M, by ring⟩
 have p : Ab c pi := fun z => by simp [c, cos_add_pi, a0.neg_pow]
 have u : ∀ z, 0 < c z := fun z => mul_pos (inv_pos.mpr D) (by linarith [a0.pow_nonneg (cos z)])
 have j : (∫ z in 0..2 * pi, c z) = 1 := by
  dsimp [c]; rw [A0, A8 Ai (A3), Ad, sub_zero, (E.2.2.2.2.2.2.2.2 M).1]
  exact inv_mul_cancel₀ D.ne'
 obtain ⟨K, f, hK, hb, G, hf, F, _, e, _, B, h4⟩ := Qx l p u j
 obtain ⟨_, _, _, ha, h9⟩ := Q4 ⟨K, hf⟩; have o : ∀ z, widthFun K z =
  ∫ t in 0..pi / 2, c t * (|sin (t - z)| + |sin (t + z)|) := fun z => by
  rw [e z, ← A4 ((by fun_prop : A1 _).intervalIntegrable 0 (pi / 2))
    ((by fun_prop : A1 _).intervalIntegrable (pi / 2) pi)]
  have J := AM (fun t => c t * |sin (t - z)|) pi (a := 0) (b := pi / 2)
  rw [ZD, show pi - pi / 2 = pi / 2 by ring] at J
  rw [← J, A2 fun t _ => show c (pi - t) * |sin (pi - t - z)| = c t * |sin (t + z)| by
   simp [c, cos_pi_sub, a0.neg_pow, show pi - t - z = pi - (t + z) by ring, sin_pi_sub],
    ← A8 A3 A3]
  exact A2 fun t _ => by ring
 have C : (∫ t in d..pi / 2, cos t ^ (2 * M)) ≤ (d / 2) * W := by
  have q := integral_mono_on (μ := volume) n (A3) intervalIntegrable_const
   (g := fun _ => cos d ^ (2 * M)) fun t ht =>
    pow_le_pow_left₀ (cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], ht.2⟩)
      (cos_le_cos_of_nonneg_of_le_pi m.le (by linarith [ht.2, A5]) ht.1) _
  rw [Ad] at q; exact q.trans ((AJ (by linarith) (pow_nonneg y.1.le _)).trans O)
 have U : (∫ t in 0..pi / 2, c t) = 1 / 4 := by
  dsimp [c]; rw [A0, A8 Ai (A3), Ad, sub_zero]; change Z⁻¹ * ((pi / 2) * L + W) = 1 / 4
  rw [show (pi / 2) * L + W = Z / 4 by dsimp [Z]; ring]; field_simp [D.ne']
 have r : (∫ t in d..pi / 2, c t) < (3 / 8) * d := by
  dsimp [c]; rw [A0, A8 Ai (A3), Ad, inv_mul_lt_iff₀' D]
  have : (pi / 2) * L = (d / 2) * W := by dsimp [L]; field_simp [AN]
  have : 4 * W < Z := by dsimp [Z]; nlinarith [A5, A]
  nlinarith [C, A, E.2.2.1 (2 * M)]
 have k := A4 (Zm v 0 d) (Zm v d (pi / 2)); have hw0 : widthFun K 0 < 2 * d := by
  have he : widthFun K 0 = 2 * ∫ t in 0..pi / 2, c t * sin t := by
   rw [o 0, ← A0]; refine A2 fun t ht => ?_
   rw [uIcc_of_le (by positivity)] at ht
   rw [ZD, add_zero, AA (AG ht.1 (by linarith [ht.2, A5]))]; ring
  rw [he, ← A4 ((by fun_prop : A1 fun t => c t * sin t).intervalIntegrable 0 d)
    ((by fun_prop : A1 fun t => c t * sin t).intervalIntegrable d (pi / 2))]
  have h1 := (A6 m.le (f := fun t => c t * sin t) A3 (A3) (g := fun t => c t * d) fun t ht =>
   Ae ((sin_le ht.1).trans ht.2) (u t).le).trans_eq
   (Ac _ _)
  have h2 := A6 n (A3) (A7 v) fun t _ => mul_le_of_le_one_right (u t).le (sin_le_one t)
  have h3 : 0 ≤ ∫ t in d..pi / 2, c t := Ak n fun t _ => (u t).le; nlinarith [U, k]
 have hd : 1 / 2 - H < widthFun K (pi / 2) := by
  have he : widthFun K (pi / 2) = 2 * ∫ t in 0..pi / 2, c t * cos t := by
   rw [o (pi / 2), ← A0]; refine A2 fun t ht => ?_
   rw [uIcc_of_le (by positivity)] at ht
   rw [sin_sub_pi_div_two, sin_add_pi_div_two, abs_neg,
    AA (cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, A5], ht.2⟩)]; ring
  rw [he, ← A4 ((by fun_prop : A1 fun t => c t * cos t).intervalIntegrable 0 d)
    ((by fun_prop : A1 fun t => c t * cos t).intervalIntegrable d (pi / 2))]
  have h1 := (Ac (cos d) c).symm.trans_le (A6 m.le (A3) (A3) fun t ht =>
   Ae (cos_le_cos_of_nonneg_of_le_pi ht.1 (by linarith [pi_gt_three]) ht.2) (u t).le)
  have h2 : 0 ≤ ∫ t in d..pi / 2, c t * cos t := Ak n fun t ht => Zt (u t).le
   (cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, A5], ht.2⟩)
  have hcl : 1 - d ≤ cos d := by
   have h0 := cos_two_mul (d / 2); rw [show 2 * (d / 2) = d by ring] at h0
   have hs1 : 0 ≤ sin (d / 2) := (AV (Zg m) (by linarith [pi_gt_three])).le
   have hs2 := sin_le (Zg m).le; nlinarith [Zz (d / 2), h.1]
  nlinarith [U, k, r, h.1, h.2, y.1]
 have R : (∫ x in 0..1, f x) < H := by
  have hm := h4 id continuous_id; simp only [id] at hm
  have h1 : (∫ z in 0..pi, c z) = 1 / 2 := by linarith [Pv v p, j]
  have X (z) : widthFun K z ≤ widthFun K 0 + |sin z| := by
   have s : Av (fun t => c t * |sin t|) volume 0 pi := (A7 (v.mul (AP.comp As)))
   have w : Av (fun t => |sin z| * c t) volume 0 pi := (A7 (v.const_mul _))
   have N : Av (fun t => c t * |sin (t - z)|) volume 0 pi :=
    (A7 (v.mul (AP.comp (As.comp (continuous_id.sub Z4)))))
   have q := A6 A5.le N (s.add w) fun t _ => by
    have hs : |sin (t - z)| ≤ |sin t| + |sin z| := by
     rw [sin_sub]; refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
     exact add_le_add (mul_le_of_le_one_right (Z1 _) (Z2 _)) (mul_le_of_le_one_left (Z1 _) (Z2 _))
    exact (Ae hs (u t).le).trans_eq (by ring)
   rw [A8 s w, A0, h1] at q
   have h6 : widthFun K 0 = ∫ t in 0..pi, c t * |sin t| := by simpa only [sub_zero] using e 0
   rw [e z, h6]; linarith [Z1 (sin z)]
  have hc : A1 (widthFun K) :=
   hK.2.2.1.continuous.add (hK.2.2.1.continuous.comp (continuous_id.add Z4))
  have s : Av (fun z => widthFun K 0 * c z) volume 0 pi := (A7 (v.const_mul _))
  have N : Av (fun z => widthFun K z * c z) volume 0 pi := (A7 (hc.mul v))
  have w : Av (fun z => c z * |sin (z - 0)|) volume 0 pi :=
   (A7 (v.mul (AP.comp (As.comp (continuous_id.sub Z4)))))
  have q := A6 A5.le N (s.add w) fun z _ =>
   (AJ (by simpa only [sub_zero] using X z) (u z).le).trans_eq (by ring_nf)
  rw [A8 s w, A0, h1, ← e 0] at q; rw [hm]; linarith [h.2]
 obtain ⟨h7, S⟩ := B 0; obtain ⟨h8, T⟩ := B (pi / 2)
 exact ⟨K, f, hK, hb, G, F, hf, (csInf_le ha ⟨h7, rfl⟩).trans_lt (by rw [S]; linarith [h.2]),
   hd.trans_le (by rw [← T]; exact le_csSup h9 ⟨h8, rfl⟩), R⟩
/-- Sharp pointwise range, circle rigidity at the extremum bounds, preimage
multiplicity per period, and `C^infinity_+` needle sharpness for rolling width
functions. -/
theorem rollingWidth_range_and_multiplicity :
    (∀ f : ℝ → ℝ, IsRollingWidthFunction f →
      sInf (Set.range f) ∈ f '' Set.Icc (0 : ℝ) 1 ∧
        sSup (Set.range f) ∈ f '' Set.Icc (0 : ℝ) 1 ∧
        0 < sInf (Set.range f) ∧ sInf (Set.range f) ≤ 1 / Real.pi ∧
        1 / Real.pi ≤ sSup (Set.range f) ∧ sSup (Set.range f) < 1 / 2 ∧
        (sInf (Set.range f) = 1 / Real.pi ↔ ∀ x : ℝ, f x = 1 / Real.pi) ∧
        (sSup (Set.range f) = 1 / Real.pi ↔ ∀ x : ℝ, f x = 1 / Real.pi) ∧
        (∀ y ∈ Set.Icc (sInf (Set.range f)) (sSup (Set.range f)),
          ∃ x₁ x₂ : ℝ, 0 ≤ x₁ ∧ x₁ < x₂ ∧ x₂ < 1 ∧ f x₁ = y ∧ f x₂ = y) ∧
        (∀ y ∈ Set.Ioo (sInf (Set.range f)) (sSup (Set.range f)),
          ∃ x₁ x₂ x₃ x₄ : ℝ, 0 ≤ x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ < x₄ ∧ x₄ < 1 ∧
            f x₁ = y ∧ f x₂ = y ∧ f x₃ = y ∧ f x₄ = y)) ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ (K : Set Plane) (f : ℝ → ℝ),
          IsC2PlusBody K ∧ IsCentrallySymmetric K ∧ ContDiff ℝ (⊤ : ℕ∞) (supportFun K) ∧
            ContDiff ℝ (⊤ : ℕ∞) f ∧ IsRollingWidthOf K f ∧
            sInf (Set.range f) < ε ∧ 1 / 2 - ε < sSup (Set.range f) ∧
            (∫ x in (0 : ℝ)..1, f x) < ε := by
 refine ⟨fun f hf => ?_, Vv⟩
 obtain ⟨d, l, q⟩ := (isRollingWidthFunction_iff_cauchySine f).mp hf
 have M := Ql ⟨l.2.1, l.2.2.1, l.2.2.2.1, l.2.2.2.2⟩; obtain ⟨C, hv, hl, _, _⟩ := Q4 hf
 obtain ⟨B, hZ, X, hY, hbd, hC, hS, E, F⟩ := Wa Z0 C hv; have T (x) : f x < 1 / 2 := by
  by_contra! hge
  have hc : A1 (fun y => 1 - |sin (d y - d x)|) :=
   continuous_const.sub (AP.comp (As.comp (l.1.sub Z4)))
  have hF (y) : 0 ≤ 1 - |sin (d y - d x)| := Aq.mpr (Zy _)
  have hi : (∫ y in 0..1, (1 - |sin (d y - d x)|)) = 0 := Zo
   (by rw [A9 Ai (A7 (by have := l.1; fun_prop : A1 _)), Ad]
       rw [q x] at hge; dsimp [cauchySineWidth] at hge; linarith)
   (Ak ZE fun y _ => hF y)
  have hs y (hy : y ∈ Icc 0 1) : cos (d y - d x) = 0 := by
   have h1 : |sin (d y - d x)| = 1 := by linarith [Vo Z0 hc (fun z _ => hF z) hi y hy]
   nlinarith [Zz (d y - d x), sq_abs (sin (d y - d x))]
  obtain ⟨k, hk⟩ := cos_eq_zero_iff.mp (hs 0 ⟨le_rfl, ZE⟩); let δ := min (pi / 2) (d 1 - d 0)
  have j0 : 0 < δ := lt_min (by positivity) (Ao.mpr (l.2.1 Z0))
  obtain ⟨w, hw, hX⟩ := B2 ZE (l.1.sub Z4).continuousOn
   ⟨show d 0 - d x ≤ d 0 - d x + δ / 2 by linarith,
    show d 0 - d x + δ / 2 ≤ d 1 - d x by linarith [At (pi / 2) (d 1 - d 0)]⟩
  obtain ⟨m, hm⟩ := cos_eq_zero_iff.mp (hs w hw)
  have hd : ((m - k : ℤ) : ℝ) * pi = δ / 2 := by push_cast; change d w - d x = _ at hX; linarith
  have h0 : (0 : ℤ) < m - k := by exact_mod_cast pos_of_mul_pos_left (hd.symm ▸ Zg j0) A5.le
  have h1 : m - k < (1 : ℤ) := by
   exact_mod_cast lt_of_mul_lt_mul_right (show ((m - k : ℤ) : ℝ) * pi < 1 * pi by
    linarith [Ap (pi / 2) (d 1 - d 0), A5]) A5.le
  omega
 have hD : (∫ G in 0..2 * pi, cauchySineWidth d G) = 2 := by
  dsimp [cauchySineWidth]; rw [A0, Wc Au.le ZE
   (((show A1 (uncurry fun G y : ℝ => |sin (d y - G)|) from
    continuous_abs.comp (As.comp
     ((l.1.comp continuous_snd).sub continuous_fst))).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))]
  simp_rw [Ws]; rw [Ad]; norm_num
 have J (G) : cauchySineWidth d G ≤ sSup (Set.range f) := by
  obtain ⟨x, rfl⟩ := Q3 l.1 l.2.2.1 Z0 Au G; exact q x ▸ le_csSup hS ⟨x, rfl⟩
 obtain ⟨h7, hx⟩ := Q2 hf; have hg : sInf (Set.range f) ≤ 1 / pi := by
  have hi := A6 ZE (Ai (c := sInf (Set.range f))) (A7 C)
   fun x _ => csInf_le hC ⟨x, rfl⟩
  rw [Ad, ZD, one_mul] at hi; exact hi.trans h7
 have hh : 1 / pi ≤ sSup (Set.range f) := (div_le_iff₀' A5).mpr (by
  have := A6 Au.le (M.1.intervalIntegrable _ _) Ai fun G _ => J G
  rw [hD, Ad, ZD] at this; linarith)
 have R : sInf (Set.range f) = 1 / pi ↔ ∀ x, f x = 1 / pi := ⟨fun he => hx.mp (Zo h7 (by
  have hi := A6 ZE (Ai (c := 1 / pi)) (A7 C) fun x _ => he ▸ csInf_le hC ⟨x, rfl⟩
  simpa using hi)),
  fun hc => E.trans (hc B)⟩
 have U : sSup (Set.range f) = 1 / pi ↔ ∀ x, f x = 1 / pi := ⟨fun he x => by
  have hz : 1 / pi - cauchySineWidth d (d x) = 0 :=
   Qj (g := fun G => 1 / pi - cauchySineWidth d G) Au
    (continuous_const.sub M.1) (fun G => by simp [Qe M.2 G])
    (fun G => Aq.mpr (he ▸ J G))
    (by rw [A9 Ai (M.1.intervalIntegrable _ _), hD, Ad,
          sub_zero]; field_simp [AN]; ring) (d x)
  rw [q x]; linarith,
  fun hc => F.trans (hc X)⟩
 have h4 (x) : ∃ t ∈ Ioo x (x + 1), d t = d x + pi ∧ f t = f x := by
  obtain ⟨t, ht, hq⟩ := intermediate_value_Ioo (a := x) (b := x + 1) (by linarith)
    l.1.continuousOn ⟨show d x < d x + pi by linarith [pi_pos],
      show d x + pi < d (x + 1) by rw [l.2.2.1 x]; linarith [A5]⟩
  exact ⟨t, ht, hq, by rw [q t, q x, hq, M.2]⟩
 have o : ∀ z, Int.fract z ∈ Ico 0 1 ∧ f (Int.fract z) = f z := fun z =>
  ⟨⟨fract_nonneg z, fract_lt_one z⟩, by
   have := hv.int_mul (Int.floor z) (Int.fract z)
   simp only [Int.fract, mul_one, AE] at this; exact this.symm⟩
 have A : ∀ {u v : ℝ}, u < v → v < u + 1 → Int.fract u ≠ Int.fract v := fun {u v} h1 h2 he => by
  have hd : ((Int.floor v - Int.floor u : ℤ) : ℝ) = v - u := by
   simp only [Int.fract] at he; push_cast; linarith
  have hi0 : (0 : ℤ) < Int.floor v - Int.floor u :=
   Int.cast_lt.mp (by rw [hd]; push_cast; linarith)
  have hi1 : Int.floor v - Int.floor u < 1 := Int.cast_lt.mp (by rw [hd]; push_cast; linarith)
  omega
 have hn : ∀ y ∈ Icc (sInf (Set.range f)) (sSup (Set.range f)),
  ∃ x₁ x₂ : ℝ, 0 ≤ x₁ ∧ x₁ < x₂ ∧ x₂ < 1 ∧ f x₁ = y ∧ f x₂ = y := fun y hy => by
  rw [E, F] at hy
  obtain ⟨z, _, hG⟩ := intermediate_value_uIcc (Z6 C) (uIcc_of_le (hy.1.trans hy.2) ▸ hy)
  obtain ⟨t, ht, _, hT⟩ := h4 z; have hE : f (Int.fract z) = y := (o z).2.trans hG
  have hu : f (Int.fract t) = y := (o t).2.trans (hT.trans hG)
  rcases lt_or_gt_of_ne (A ht.1 ht.2) with h | h
  · exact ⟨_, _, (o z).1.1, h, (o t).1.2, hE, hu⟩
  · exact ⟨_, _, (o t).1.1, h, (o z).1.2, hu, hE⟩
 have ho : ∀ y ∈ Ioo (sInf (Set.range f)) (sSup (Set.range f)), ∃ x₁ x₂ x₃ x₄ : ℝ,
  0 ≤ x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ < x₄ ∧ x₄ < 1 ∧
   f x₁ = y ∧ f x₂ = y ∧ f x₃ = y ∧ f x₄ = y := fun y hy => by
  rw [E, F] at hy; obtain ⟨tm, hW, hA, h3⟩ := h4 B; obtain ⟨hH, j1⟩ := W9 A5 (d X - d B)
  set α := d X - d B - (Int.floor ((d X - d B) / pi) : ℝ) * pi
  obtain ⟨D, h5, hI⟩ := B2 hW.1.le l.1.continuousOn
   ⟨show d B ≤ d B + α by linarith [hH.1], show d B + α ≤ d tm by rw [hA]; linarith [hH.2]⟩
  have n : f D = f X := by
   rw [q D, q X, hI]; have hp := M.2.int_mul (Int.floor ((d X - d B) / pi)) (d B + α)
   rw [show d B + α + (Int.floor ((d X - d B) / pi) : ℝ) * pi = d X by
    dsimp [α]; ring] at hp; exact hp.symm
  have p : B < D ∧ D < tm :=
   ⟨Zq h5.1 fun e => by rw [← e] at n; linarith [hy.1, hy.2],
    Zq h5.2 fun e => by rw [e, h3] at n; linarith [hy.1, hy.2]⟩
  obtain ⟨hr, _, hN, L⟩ := h4 D
  have H : tm < hr ∧ hr < B + 1 := ⟨not_le.mp fun h => by linarith [l.2.1.monotone h, l.2.1 p.1],
     not_le.mp fun h => by linarith [l.2.1.monotone h, l.2.2.1 B, l.2.1 p.2]⟩
  obtain ⟨hJ, h8, hO⟩ := intermediate_value_Ioo p.1.le (Z6 C) ⟨hy.1, n ▸ hy.2⟩
  obtain ⟨hK, h9, hP⟩ := intermediate_value_Ioo' p.2.le (Z6 C) ⟨h3 ▸ hy.1, n ▸ hy.2⟩
  obtain ⟨hL, ha, hQ⟩ := intermediate_value_Ioo H.1.le (Z6 C) ⟨h3 ▸ hy.1, (L.trans n) ▸ hy.2⟩
  obtain ⟨hM, hb, hR⟩ := intermediate_value_Ioo' H.2.le (Z6 C)
   ⟨(hv B).symm ▸ hy.1, (L.trans n) ▸ hy.2⟩
  let r : Fin 4 → ℝ := ![hJ, hK, hL, hM]
  have O : StrictMono r := Fin.strictMono_iff_lt_succ.mpr fun i => by
   fin_cases i <;> dsimp [r] <;> linarith [h8.2, h9.1, h9.2, ha.1, ha.2, hb.1]
  let s : Fin 4 → ℝ := fun i => Int.fract (r i)
  have hV : ∀ i, s i ∈ Ico 0 1 ∧ f (s i) = y := fun i =>
   ⟨(o (r i)).1, (o (r i)).2.trans (by fin_cases i <;> assumption)⟩
  have hU : Injective s := fun i j hij => by
   have hB : r 3 < r 0 + 1 := by dsimp [r]; linarith [h8.1, hb.2]
   rcases lt_trichotomy i j with h | h | h
   · exact (A (O h) ((Zv O (Fin.le_last j)).trans_lt
    (hB.trans_le (by linarith [(Zv O) (Fin.zero_le i)]))) hij).elim
   · exact h
   · exact (A (O h) ((O.monotone (Fin.le_last i)).trans_lt
    (hB.trans_le (by linarith [O.monotone (Fin.zero_le j)]))) hij.symm).elim
  let S : Finset ℝ := Finset.univ.image s
  have h6 : S.card = 4 := by rw [Finset.card_image_of_injective _ hU]; simp
  let e := S.orderEmbOfFin h6; have N : ∀ i, e i ∈ Ico (0 : ℝ) 1 ∧ f (e i) = y := fun i => by
   obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem h6 i); exact hj ▸ hV j
  exact ⟨e 0, e 1, e 2, e 3, (N 0).1.1, e.strictMono (by omega), e.strictMono (by omega),
    e.strictMono (by omega), (N 3).1.2, (N 0).2, (N 1).2, (N 2).2, (N 3).2⟩
 exact ⟨E ▸ ⟨B, hZ, rfl⟩, F ▸ ⟨X, hY, rfl⟩, E ▸ hl B, hg, hh, F ▸ T X, R, U, hn, ho⟩
/-- Universal angular moment identity for the rolling width function of any
`C^2_+` unit-perimeter planar body. -/
theorem rollingWidth_universal_moment_identity {K : Set Plane} {f Φ : ℝ → ℝ}
    (hK : IsC2PlusBody K) (hf : IsRollingWidthOf K f) (hΦ : ContDiff ℝ 1 Φ) :
    (∫ x in (0 : ℝ)..1, Φ (f x)) =
      (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Φ (widthFun K θ) * widthFun K θ -
          deriv Φ (widthFun K θ) * deriv (widthFun K) θ ^ 2) := by
 obtain ⟨_, _, _, _, _, v, d, _, _, _, b, _⟩ := Q7 hK hf; let w := widthFun K
 have u : ContDiff ℝ 1 (deriv w) := (contDiff_succ_iff_deriv.mp v).2.2; have z := Qe d
 have g := v.continuous; have h := u.continuous; have j := u.continuous_deriv le_rfl
 have c := hΦ.continuous; have e := hΦ.continuous_deriv le_rfl; rw [b Φ c]; congr 1
 have a : (∫ θ in 0..2 * pi,
     (Φ (w θ) * deriv (deriv w) θ + deriv Φ (w θ) * deriv w θ ^ 2)) = 0 := by
   rw [Ah (f := fun t => Φ (w t) * deriv w t)
     (fun θ _ => (((hΦ.differentiable one_ne_zero (w θ)).hasDerivAt.comp θ
       (v.differentiable (by norm_num) θ).hasDerivAt).mul
       (u.differentiable one_ne_zero θ).hasDerivAt).congr_deriv
       (by dsimp [comp_apply, w]; ring))
     A3,
     show w (2 * pi) = w 0 by simpa using z 0,
     show deriv w (2 * pi) = deriv w 0 by simpa using Q0 z 0, sub_self]
 change (∫ θ in 0..2 * pi, Φ (w θ) * (w θ + deriv (deriv w) θ)) =
   ∫ θ in 0..2 * pi, (Φ (w θ) * w θ - deriv Φ (w θ) * deriv w θ ^ 2)
 rw [show (fun θ => Φ (w θ) * (w θ + deriv (deriv w) θ)) =
  fun θ => (Φ (w θ) * w θ - deriv Φ (w θ) * deriv w θ ^ 2) +
   (Φ (w θ) * deriv (deriv w) θ + deriv Φ (w θ) * deriv w θ ^ 2) from funext fun _ => by ring,
   A8 A3 A3, a, add_zero]
/-- Difference-body area identity, Brunn-Minkowski lower bound, quadratic
Wirtinger deficit, and circle rigidity of the rolling mean. -/
theorem rollingWidth_mean_area_inequality :
    (∀ (K : Set Plane) (f : ℝ → ℝ), IsC2PlusBody K → IsRollingWidthOf K f →
      (∫ x in (0 : ℝ)..1, f x) = 4 * planarArea (centralSymmetrization K) ∧
        (∫ x in (0 : ℝ)..1, f x) =
          (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (widthFun K θ ^ 2 - deriv (widthFun K) θ ^ 2) ∧
        4 * planarArea K ≤ (∫ x in (0 : ℝ)..1, f x) ∧
        (4 * planarArea K = (∫ x in (0 : ℝ)..1, f x) ↔ IsCentrallySymmetric K) ∧
        (∫ x in (0 : ℝ)..1, f x) ≤
          1 / Real.pi - (3 / 2 : ℝ) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi), (widthFun K θ - 1 / Real.pi) ^ 2 ∧
        (∫ x in (0 : ℝ)..1, f x) ≤ 1 / Real.pi ∧
        ((∫ x in (0 : ℝ)..1, f x) = 1 / Real.pi ↔ ∀ x : ℝ, f x = 1 / Real.pi)) ∧
      ∀ f : ℝ → ℝ, IsRollingWidthFunction f →
        (∫ x in (0 : ℝ)..1, f x) ≤ 1 / Real.pi ∧
          ((∫ x in (0 : ℝ)..1, f x) = 1 / Real.pi ↔ ∀ x : ℝ, f x = 1 / Real.pi) := by
 refine ⟨fun K f hK hf => ?_, fun f hf => Q2 hf⟩
 obtain ⟨D, m, z, A, s, g, r, _, hA, B, hk, _⟩ := Q7 hK hf
 let h := supportFun K; let w := widthFun K
 have X : (∫ x in 0..1, f x) = (1 / 2 : ℝ) * ∫ θ in 0..2 * pi, (w θ ^ 2 - deriv w θ ^ 2) :=
  (rollingWidth_universal_moment_identity hK hf (contDiff_id (𝕜 := ℝ))).trans
   (by congr 1; exact A2 fun θ _ => by simp; ring)
 let o := fun θ => (1 / 2 : ℝ) * w θ; have L : ∀ θ, deriv o θ = (1 / 2 : ℝ) * deriv w θ := fun θ =>
  ((g.differentiable (by norm_num) θ).hasDerivAt.const_mul _).deriv
 have l : ∀ θ, o θ + deriv (deriv o) θ = (1 / 2 : ℝ) * (w θ + deriv (deriv w) θ) := fun θ => by
  have hz : deriv (deriv o) θ = (1 / 2 : ℝ) * deriv (deriv w) θ := by
   rw [funext L]
   exact (((contDiff_succ_iff_deriv.mp g).2.2.differentiable one_ne_zero
    θ).hasDerivAt.const_mul _).deriv
  dsimp [o]; rw [hz]; ring
 have J : B5 K = Aj o := by
  have k : K.Nonempty := hK.1.2.2.1.mono AI
  have h9 : IsCompact (B5 K) := (hK.1.1.prod hK.1.1).image
   (by fun_prop : A1 fun pq : Plane × Plane => (1 / 2 : ℝ) • (pq.1 - pq.2))
  have hx : Convex ℝ (B5 K) := by
   rintro _ ⟨⟨hn, hr⟩, ⟨h3, h5⟩, rfl⟩ _ ⟨⟨ho, ht⟩, ⟨h4, h6⟩, rfl⟩ a b v hb F
   exact ⟨(a • hn + b • ho, a • hr + b • ht),
    ⟨hK.1.2.1 h3 h4 v hb F, hK.1.2.1 h5 h6 v hb F⟩, by dsimp; module⟩
  obtain ⟨S, y⟩ := k; have hne : (B5 K).Nonempty := ⟨0, (S, S), ⟨y, y⟩, by simp⟩
  have hB : supportFun (B5 K) = o := funext fun θ => Zo (csSup_le (hne.image _) (by
   rintro _ ⟨_, ⟨⟨p, q⟩, ⟨E, hq⟩, rfl⟩, rfl⟩; have T := P5 hK.1.1 E θ
   have U := P5 hK.1.1 hq (θ + pi); rw [Pa, Zj] at U
   dsimp only; rw [real_inner_smul_left, Zl]; dsimp [o, w, widthFun]; linarith))
   (by have k : K.Nonempty := hK.1.2.2.1.mono AI
       obtain ⟨p, E, T⟩ := Pe hK.1.1 k θ; obtain ⟨q, hq, U⟩ := Pe hK.1.1 k (θ + pi)
       rw [Pa, inner_neg_right] at U; refine le_trans ?_ (P5 h9 ⟨(p, q), ⟨E, hq⟩, rfl⟩ θ)
       rw [inner_smul_left, inner_sub_left]; simp only [o, w, widthFun, conj_trivial]; linarith)
  exact hB ▸ Qh h9 hx hne
 have h8 : B6 (B5 K) = (1 / 8 : ℝ) * ∫ θ in 0..2 * pi, (w θ ^ 2 - deriv w θ ^ 2) := by
  rw [J, We (contDiff_const.mul g) (fun θ => by simp [Qe r θ])
    (fun θ => by rw [l, B]; linarith [z θ, z (θ + pi)])
    (by rw [A2 fun θ _ => (l θ).trans (congrArg ((1 / 2 : ℝ) * ·) (B θ)), A0, A8 A3 A3]
        have G := Af (fun t => h t + deriv (deriv h) t) pi (a := 0) (b := 2 * pi)
        rw [zero_add, add_comm (2 * pi), P4 (P7 D m).2.1
          (fun a b => (P7 D m).1.intervalIntegrable a b) pi] at G
        linarith [A, G]),
    show (fun θ => o θ ^ 2 - deriv o θ ^ 2) = fun θ => (1 / 4 : ℝ) * (w θ ^ 2 - deriv w θ ^ 2)
      from funext fun θ => by dsimp [o]; rw [L θ]; ring,
    A0]; ring
 have C : B6 K = (1 / 2 : ℝ) * ∫ θ in 0..2 * pi, (h θ ^ 2 - deriv h θ ^ 2) := by
  conv_lhs => rw [s]
  exact We D m z A
 let v := fun θ => (1 / 2 : ℝ) * (h θ - h (θ + pi)); have d : ContDiff ℝ 1 v :=
  (contDiff_const.mul (D.sub (D.comp (contDiff_id.add Z9)))).of_le (by norm_num)
 have n : ∀ θ, v (θ + pi) = -v θ := fun θ => by
  dsimp [v, h]; rw [show θ + pi + pi = θ + 2 * pi by ring, m θ]; ring
 have hj : ∀ θ, deriv v θ = (1 / 2 : ℝ) * (deriv h θ - deriv h (θ + pi)) := fun θ =>
  ((((Za D (by norm_num)) θ).hasDerivAt.sub
    ((((Za D (by norm_num)) (θ + pi)).hasDerivAt.comp θ
      ((Aw θ).add_const _)).congr_deriv (Zr _))).const_mul _).deriv
 have hF := (Z5 D (by norm_num))
 have hG := (Z5 g (by norm_num))
 have hv := d.continuous_deriv le_rfl
 have hhc := D.continuous; have R := g.continuous; have hH := d.continuous
 have hu : (∫ x in 0..1, f x) - 4 * B6 K = 2 * ((∫ θ in 0..2 * pi, deriv v θ ^ 2) -
  ∫ θ in 0..2 * pi, v θ ^ 2) := by
  have G : (∫ θ in 0..2 * pi, (h (θ + pi) ^ 2 - deriv h (θ + pi) ^ 2)) =
   ∫ θ in 0..2 * pi, (h θ ^ 2 - deriv h θ ^ 2) := by
   have hw := Af (fun θ => h θ ^ 2 - deriv h θ ^ 2) pi (a := 0) (b := 2 * pi)
   rwa [ZF, add_comm (2 * pi), P4 (fun θ => by rw [show h (θ + 2 * pi) = h θ from m θ,
       show deriv h (θ + 2 * pi) = deriv h θ from Q0 m θ])
    (fun a b => ((by fun_prop : A1 _).intervalIntegrable a b)) pi] at hw
  have hi : 4 * ((∫ θ in 0..2 * pi, deriv v θ ^ 2) - ∫ θ in 0..2 * pi, v θ ^ 2) =
   (∫ θ in 0..2 * pi, (w θ ^ 2 - deriv w θ ^ 2)) -
    4 * ∫ θ in 0..2 * pi, (h θ ^ 2 - deriv h θ ^ 2) := by
   rw [← A9 (A3) (A3), ← A0,
    show (fun θ => 4 * (deriv v θ ^ 2 - v θ ^ 2)) = fun θ => (w θ ^ 2 - deriv w θ ^ 2) -
     2 * ((h θ ^ 2 - deriv h θ ^ 2) + (h (θ + pi) ^ 2 - deriv h (θ + pi) ^ 2))
     from funext fun θ => by rw [hA θ, hj θ]; dsimp [w, v, h, widthFun]; ring,
    A9 A3 A3,
    A0,
    A8 A3 A3, G]; ring
  rw [X, C]; linarith
 obtain ⟨hI, h7⟩ := Wi d n; have H : 4 * B6 K = (∫ x in 0..1, f x) ↔ AQ K := by
  refine ⟨fun he => ?_, fun ⟨c, hc⟩ => ?_⟩
  · obtain ⟨a, b, F⟩ := h7 (by linarith)
    have N q (hq : q ∈ K) : (2 : ℝ) • Ax a b - q ∈ K := by
      rw [s] at hq ⊢; intro θ; have hd := hq (θ + pi); rw [Pa, Zj] at hd
      have := F θ; dsimp [v, h] at this hd; rw [Zl, real_inner_smul_left]
      have hip : inner ℝ (Ax a b) (unitNormal θ) = a * cos θ + b * sin θ := by
        simp [Pd, unitNormal, planePoint]
      linarith
    exact ⟨Ax a b, fun p => ⟨N p, fun E => by
      simpa [show (2 : ℝ) • planePoint a b - ((2 : ℝ) • planePoint a b - p) = p by abel]
        using N _ E⟩⟩
  · have hne : K.Nonempty := hK.1.2.2.1.mono AI
    have M : ∀ θ, v θ = c 0 * cos θ + c 1 * sin θ := fun θ => by
     have he : h (θ + pi) = h θ - inner ℝ ((2 : ℝ) • c) (unitNormal θ) := Zo
      (by obtain ⟨p, E, T⟩ := Pe hK.1.1 hne (θ + pi)
          have U := P5 hK.1.1 ((hc p).mp E) θ
          rw [Pa, Zj] at T; rw [Zl] at U; linarith)
      (by obtain ⟨p, E, T⟩ := Pe hK.1.1 hne θ
          have U := P5 hK.1.1 ((hc p).mp E) (θ + pi)
          rw [Pa, Zj, Zl] at U; linarith)
     dsimp [v]; rw [he, Zi]; simp [Pd, unitNormal, planePoint]
    have h0 : ∀ θ, deriv v θ = -(c 0) * sin θ + c 1 * cos θ := fun θ => by
     rw [funext M]; exact (((Ay θ).const_mul _).add ((Az θ).const_mul _)).deriv.trans (by ring)
    have hy : (∫ θ in 0..2 * pi, (deriv v θ ^ 2 - v θ ^ 2)) = 0 := by
     simp_rw [M, h0]
     rw [integral_eq_sub_of_hasDerivAt (f := fun t => ((c 1 ^ 2 - c 0 ^ 2) / 2) * sin (2 * t) +
      (c 0 * c 1) * cos (2 * t))
      (fun θ _ => (((Ph 2 θ).const_mul _).add ((Pt 2 θ).const_mul _)).congr_deriv
       (by simp only [cos_two_mul, sin_two_mul]
           linear_combination (c 1 ^ 2 - c 0 ^ 2) * Zz θ))
      A3,
      show 2 * (2 * pi) = (2 : ℕ) * (2 * pi) by push_cast; ring,
      cos_nat_mul_two_pi, show (2 : ℕ) * (2 * pi) = 0 + (2 : ℕ) * (2 * pi) by
       ring, sin_periodic.nat_mul]; simp
    rw [A9 (A3) (A3)] at hy; linarith
 let u := fun θ => w θ - 1 / pi; have j : ContDiff ℝ 1 u := (g.of_le (by norm_num)).sub Z9
 have e : Ab u pi := fun θ => by dsimp [u]; rw [show w (θ + pi) = w θ from r θ]
 have hw2 : (∫ θ in 0..2 * pi, w θ) = 2 := by
  have T := (P7 g (Qe r)).2.2.1; have hm := hk (fun _ => 1) Z4; simp at hm; linarith
 have O : (∫ θ in 0..pi, u θ) = 0 := by
  rw [A9 (A7 R) Ai, Ad, ZD, mul_one_div_cancel AN]; linarith [Pv R r]
 have hE : 4 * (∫ θ in 0..2 * pi, u θ ^ 2) ≤ ∫ θ in 0..2 * pi, deriv w θ ^ 2 := by
  have T := Qf j e O; simp_rw [show ∀ θ, deriv u θ = deriv w θ from fun _ => deriv_sub_const _] at T
  rw [Pv (by have := j.continuous; fun_prop) (fun θ => by simp [e θ]),
    Pv (by fun_prop) (fun θ => by rw [show deriv w (θ + pi) = deriv w θ from Q0 r θ])]; linarith
 have hC := j.continuous
 have hD : (∫ θ in 0..2 * pi, w θ ^ 2) = 2 / pi + ∫ θ in 0..2 * pi, u θ ^ 2 := by
  rw [show (fun θ => w θ ^ 2) = fun θ => ((2 / pi) * u θ + 1 / pi ^ 2) + u θ ^ 2
   from funext fun θ => by dsimp [u]; ring,
    A8 A3 (A3),
    A8 A3 Ai, A0,
    Pv hC e, O, intervalIntegral.integral_const, B1, ZD]
  field_simp [AN]; ring
 have hg : (∫ x in 0..1, f x) ≤ 1 / pi - (3 / 2 : ℝ) * ∫ θ in 0..2 * pi, u θ ^ 2 := by
  have Aw : (∫ θ in 0..2 * pi, (w θ ^ 2 - deriv w θ ^ 2)) =
   (∫ θ in 0..2 * pi, w θ ^ 2) - ∫ θ in 0..2 * pi, deriv w θ ^ 2 :=
   A9 A3 A3
  have hl : 4 * (∫ θ in 0..2 * pi, u θ ^ 2) ≤ ∫ θ in 0..2 * pi, deriv w θ ^ 2 := hE
  rw [X, Aw, hD]; linarith [hl, show (1 / 2 : ℝ) * (2 / pi) = 1 / pi by ring]
 have hun : 0 ≤ ∫ θ in 0..2 * pi, u θ ^ 2 := Ak Au.le fun _ _ => Ag _
 exact ⟨by linarith, X, by linarith, H, hg, by linarith, (Q2 ⟨K, hf⟩).2⟩
/-- Cauchy-Barbier directional mean and separation between the directional width
and the rolling width: `x |-> widthFun K (2 * pi * x)` is a rolling width
function if and only if `K` has constant width `1 / pi`. -/
theorem directionalWidth_not_rollingWidth {K : Set Plane}
    (hK : IsStrictlyConvexBody K) (hunit : HasUnitPerimeter K) :
    (∫ x in (0 : ℝ)..1, widthFun K (2 * Real.pi * x)) = 1 / Real.pi ∧
      (IsRollingWidthFunction (fun x : ℝ => widthFun K (2 * Real.pi * x)) ↔
        ∀ θ : ℝ, widthFun K θ = 1 / Real.pi) := by
 obtain ⟨k, z, d⟩ := hunit; obtain ⟨c, _, _, u, _, _⟩ := Qv hK ⟨k, z, d⟩ z 0
 let e : ℝ → ℝ := fun x => sInf {θ : ℝ | x ≤ signedArcLength k 0 θ}
 have v : (∫ x in 0..1, widthFun K (2 * pi * x)) = 1 / pi := by
  simp_rw [show ∀ x, widthFun K (2 * pi * x) = cauchySineWidth e (2 * pi * x) from
   fun x => u _]; dsimp [cauchySineWidth]; rw [A0,
   Wc ZE ZE ((integrableOn_const (C := (1 : ℝ))
    (hs := (lt_of_le_of_lt (measure_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
     (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne)).mono'
    (by exact (AP.measurable.comp (As.measurable.comp ((c.1.monotone.measurable.comp
        measurable_snd).sub
        (measurable_const.mul measurable_fst)))).aestronglyMeasurable)
    (Eventually.of_forall fun _ => by
     simp only [uncurry, AK, abs_abs]; exact abs_sin_le_one _))]
  have h (y) : (∫ x in 0..1, |sin (e y - 2 * pi * x)|) = 2 / pi := by
   have hs := integral_comp_mul_left (fun t => |sin (e y - t)|) Au.ne' (a := 0) (b := 1)
   simp only [mul_zero, mul_one, B1, Ws] at hs; rw [hs]; field_simp [AN]; ring
  simp_rw [h]; simp; ring
 refine ⟨v, ⟨fun j θ => by
  simpa [mul_div_cancel₀ θ Au.ne'] using (Q2 j).2.mp v (θ / (2 * pi)),
  fun g => (funext fun x => g (2 * pi * x)) ▸
   ⟨closedBall 0 (1 / (2 * pi)), (rollingWidth_euclideanCircle 0).2.2⟩⟩⟩
private lemma Qa {q t : ℝ} (m : 0 < t) :
 (q < 0 → 1 + q * (t - 1) ≤ t ^ q ∧ (t ^ q = 1 + q * (t - 1) → t = 1)) ∧
  (0 < q → q < 1 → t ^ q ≤ 1 + q * (t - 1) ∧ (t ^ q = 1 + q * (t - 1) → t = 1)) ∧
  (1 < q → 1 + q * (t - 1) ≤ t ^ q) := by
 have v : ∀ (a : ℝ), (∀ c, 0 < c → (c < 1 → a * (q * (c ^ (q - 1) - 1)) < 0) ∧
  (1 < c → 0 < a * (q * (c ^ (q - 1) - 1)))) →
  0 ≤ a * (t ^ q - (1 + q * (t - 1))) ∧ (t ^ q = 1 + q * (t - 1) → t = 1) := fun a hsg => by
  let g := fun s => a * (s ^ q - (1 + q * (s - 1)))
  have z : ∀ s, 0 < s → Aa g (a * (q * (s ^ (q - 1) - 1))) s := fun s hs =>
   (((hasDerivAt_rpow_const (p := q) (Or.inl hs.ne')).sub
     ((((Aw s).sub_const 1).const_mul q).const_add 1)).const_mul a).congr_deriv
     (by ring)
  have j : g 1 = 0 := (by simp [g]); rcases lt_trichotomy t 1 with h | rfl | h
  · obtain ⟨c, u, b⟩ := exists_hasDerivAt_eq_slope g _ h
      (fun s hs => (z s (m.trans_le hs.1)).continuousAt.continuousWithinAt)
      (fun s hs => z s (m.trans hs.1))
    rw [j, zero_sub, eq_div_iff (Ao.mpr h).ne'] at b
    have d : 0 < g t := by nlinarith [(hsg c (m.trans u.1)).1 u.2, Ao.mpr h]
    exact ⟨d.le, fun e => absurd (by simp [g, e] : g t = 0) d.ne'⟩
  · exact ⟨by simp, fun _ => rfl⟩
  · obtain ⟨c, u, b⟩ := exists_hasDerivAt_eq_slope g _ h
      (fun s hs => (z s (zero_lt_one.trans_le hs.1)).continuousAt.continuousWithinAt)
      (fun s hs => z s (zero_lt_one.trans hs.1))
    rw [j, sub_zero, eq_div_iff (Ao.mpr h).ne'] at b
    have d : 0 < g t := by nlinarith [(hsg c (zero_lt_one.trans u.1)).2 u.1, Ao.mpr h]
    exact ⟨d.le, fun e => absurd (by simp [g, e] : g t = 0) d.ne'⟩
 refine ⟨fun l => ?_, fun r hq1 => ?_, fun l => ?_⟩
 · obtain ⟨n, k⟩ := v 1 fun c u => ⟨fun h => by simpa using mul_neg_of_neg_of_pos l (Ao.mpr
         (by simpa using rpow_lt_rpow_of_neg u h (by linarith))),
      fun h => by simpa using mul_pos_of_neg_of_neg l (sub_neg.mpr
         (by simpa using rpow_lt_rpow_of_neg Z0 h (by linarith)))⟩
   exact ⟨by linarith, k⟩
 · obtain ⟨n, k⟩ := v (-1) fun c u => ⟨fun h => by
         have o : (1 : ℝ) < c ^ (q - 1) := by simpa using rpow_lt_rpow_of_neg u h (by linarith)
         nlinarith,
      fun h => by
         have o : c ^ (q - 1) < 1 := by simpa using rpow_lt_rpow_of_neg zero_lt_one h (by linarith)
         nlinarith⟩
   exact ⟨by linarith, k⟩
 · obtain ⟨n, _⟩ := v 1 fun c u =>
     ⟨fun h => by simpa using mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr
         (by simpa using rpow_lt_rpow u.le h (by linarith))),
      fun h => by simpa using mul_pos (by linarith) (Ao.mpr
         (by simpa using rpow_lt_rpow ZE h (by linarith)))⟩
   linarith
private lemma Vz {K : SP} (v : AC K) : (∫ t in 0..pi, widthFun K t) = 1 ∧
 (∫ t in 0..2 * pi, widthFun K t) = 2 := by
 have u := (directionalWidth_not_rollingWidth v.1 v.2.1).1
 have z := integral_comp_mul_left (widthFun K) Au.ne' (a := 0) (b := 1)
 simp only [mul_zero, mul_one, smul_eq_mul] at z; rw [z] at u
 have c : (∫ t in 0..2 * pi, widthFun K t) = 2 := by field_simp [AN] at u; linarith
 have hd : (∫ t in 0..2 * pi, widthFun K t) = 2 * ∫ t in 0..pi, widthFun K t :=
  Pv (by unfold widthFun; have := v.2.2.1.continuous; fun_prop) (Q5 K)
 exact ⟨by linarith, c⟩
private lemma Wo {K : SP} {f : ℝ → ℝ} (N : AC K) (r : AH K f) :
 (∫ x in 0..1, f x ^ 2) ≤ 1 / pi ^ 2 ∧
  ((∫ x in 0..1, f x ^ 2) = 1 / pi ^ 2 ↔ ∀ x : ℝ, f x = 1 / pi) := by
 obtain ⟨_, _, _, _, _, o, l, a, _, _, _, c⟩ := Q7 N r; let w := widthFun K
 have S : ContDiff ℝ 1 (deriv w) := (contDiff_succ_iff_deriv.mp o).2.2
 have j := o.continuous; have h5 := S.continuous; obtain ⟨b, _, z, _, d, _, _, _, _⟩ := Wa A5 j l
 obtain ⟨_, _, _, _, _, m, _⟩ := rollingWidth_range_and_multiplicity.1 f ⟨K, r⟩
 have R := (Q4 ⟨K, r⟩).2.2.2.2
 have E : (∫ x in 0..1, f x ^ 2) = ∫ v in 0..pi, (w v ^ 3 - 2 * w v * deriv w v ^ 2) := by
  rw [rollingWidth_universal_moment_identity N r (contDiff_fun_id.pow 2),
   A2 fun v _ => show w v ^ 2 * w v -
    deriv (fun s => s ^ 2) (w v) * deriv w v ^ 2 = w v ^ 3 - 2 * w v * deriv w v ^ 2 by
     rw [(hasDerivAt_pow 2 (w v)).deriv]; ring,
   Pv (by fun_prop) (fun v => by dsimp [w]; rw [l v, Q0 l v])]; ring
 have k : (∫ v in 0..pi, w v) = 1 := (Vz N).1
 have y : 1 / pi ≤ w z ∧ w z < 1 / 2 := ⟨(div_le_iff₀' A5).mpr (by
  have := A6 A5.le (A7 j) Ai fun v _ => (d v).2
  rwa [k, Ad, ZD] at this),
  by rcases r with ⟨_, _, _, i, h1, _, hfe⟩
     exact (hfe z ▸ le_csSup R ⟨_, rfl⟩).trans_lt m⟩
 by_cases hmc : (1 / 7 : ℝ) ≤ w b
 · let u := fun v => w v - 1 / pi; have p : ContDiff ℝ 1 u := (o.of_le (by norm_num)).sub Z9
   have L : Ab u pi := fun v => by dsimp [u]; rw [show w (v + pi) = w v from l v]
   have h0 := p.continuous; have J : (∫ v in 0..pi, u v) = 0 := by
    rw [intervalIntegral.integral_sub (A7 j) Ai, k, Ad, ZD, mul_one_div_cancel AN, sub_self]
   have e := Qf p L J
   simp_rw [show ∀ v, deriv u v = deriv w v from fun _ => deriv_sub_const _] at e
   have h6 : (∫ x in 0..1, f x ^ 2) - 1 / pi ^ 2 = (∫ v in 0..pi, (2 / pi + w v) * u v ^ 2) -
    2 * ∫ v in 0..pi, w v * deriv w v ^ 2 := by
    rw [E, A9 (A3) A3, show (fun v => w v ^ 3) = fun v => (1 / pi ^ 3 + (3 / pi ^ 2) * u v) +
     (2 / pi + w v) * u v ^ 2 from funext fun v => by dsimp [u]; ring,
      A8 A3 A3,
      A8 Ai A3,
      A0, J, Ad,
      ZD, show (fun v => 2 * w v * deriv w v ^ 2) = fun v => 2 * (w v * deriv w v ^ 2)
        from funext fun _ => by ring, A0]
    field_simp [AN]; ring
   have hub := (A6 A5.le (f := fun v => (2 / pi + w v) * u v ^ 2) A3 A3
    (g := fun v => (2 / pi + 1 / 2) * u v ^ 2) fun v _ =>
     AJ (by linarith [(d v).2, y.2]) (Ag _)).trans_eq
    (A0 _ _)
   have hlb := (A0 (1 / 7 : ℝ) (fun v => deriv w v ^ 2)).symm.trans_le (A6 A5.le A3
    A3 fun v _ => AJ (hmc.trans (d v).1) (Ag _))
   have hcf : 2 / pi + 1 / 2 - 8 / 7 < 0 := by
    linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) (by norm_num) pi_gt_d4]
   have hun : 0 ≤ ∫ v in 0..pi, u v ^ 2 := Ak A5.le fun _ _ => Ag _
   have h8 : (∫ x in 0..1, f x ^ 2) - 1 / pi ^ 2 ≤
    (2 / pi + 1 / 2 - 8 / 7) * ∫ v in 0..pi, u v ^ 2 := by linarith
   refine ⟨by nlinarith, ⟨fun he => c.mpr fun v => ?_, fun O => by simp [O]⟩⟩
   have hz := sq_eq_zero_iff.mp (Qj (g := fun t => u t ^ 2) A5 (h0.pow 2)
    (fun t => by simp [L t]) (fun _ => Ag _) (by nlinarith) v)
   dsimp [u] at hz; linarith
 · push Not at hmc; let g := fun v => w v * sqrt (w v)
   have q (v) : Aa g ((3 / 2 : ℝ) * sqrt (w v) * deriv w v) v := by
    have k := ((Za o (by norm_num)) v).hasDerivAt
    refine (k.mul ((hasDerivAt_sqrt (a v).ne').comp v k)).congr_deriv ?_
    have X : sqrt (w v) ≠ 0 := (sqrt_pos.mpr (a v)).ne'
    dsimp [comp_apply, w] at *; field_simp [X]; rw [sq_sqrt (a v).le]; ring
   have h : ContDiff ℝ 1 g := contDiff_one_iff_deriv.mpr
    ⟨fun v => (q v).differentiableAt, (funext fun v => (q v).deriv) ▸ by fun_prop⟩
   have C : Periodic g pi := fun v => by simp [g, w, l v]
   have A := h.continuous; have h4 := h.continuous_deriv le_rfl
   let n := (1 / pi) * ∫ v in 0..pi, g v; have F := AN
   have B : (∫ v in 0..pi, g v) = pi * n := by dsimp [n]; field_simp [F]
   have e := Qf (h.sub Z9) (fun v => by simp [C v]) (by rw [A9 (A7 A) Ai, B, Ad, ZD,
           sub_self])
   simp only [deriv_sub_const] at e; have M := Wp h C b z
   have hb : (∫ v in 0..pi, g v ^ 2) = pi * n ^ 2 + ∫ v in 0..pi, (g v - n) ^ 2 := by
    rw [show (fun v => (g v - n) ^ 2) = fun v => (g v ^ 2 - (2 * n) * g v) + n ^ 2 from
     funext fun _ => by ring,
      intervalIntegral.integral_add A3 Ai,
      A9 (A3) A3,
      A0, B, Ad,
      ZD]; ring
   have h9 : pi * n ^ 2 ≤ w z / pi := by
    have T : (∫ v in 0..pi, g v) ≤ sqrt (w z) := by
     have hm := A6 A5.le (A7 A) ((A7 (j.mul_const (sqrt (w z)))))
      (g := fun v => w v * sqrt (w z)) fun v _ => Ae (sqrt_le_sqrt (d v).2) (a v).le
     rwa [Ac, k, one_mul] at hm
    have hnn : 0 ≤ ∫ v in 0..pi, g v := Ak A5.le fun v _ => Zt (a v).le (sqrt_nonneg _)
    have G : (∫ v in 0..pi, g v) ^ 2 ≤ w z :=
     (sq_le_sq' (by linarith [sqrt_nonneg (w z)]) T).trans (sq_sqrt (a z).le).le
    rw [show pi * n ^ 2 = (∫ v in 0..pi, g v) ^ 2 / pi by
     dsimp [n]; field_simp [F]]
    exact div_le_div_of_nonneg_right G A5.le
   have D (v) : g v ^ 2 = w v ^ 3 := by dsimp [g]; rw [mul_pow, sq_sqrt (a v).le]; ring
   have h7 : (∫ x in 0..1, f x ^ 2) = (∫ v in 0..pi, g v ^ 2) -
    (8 / 9 : ℝ) * ∫ v in 0..pi, deriv g v ^ 2 := by
    rw [E, ← A0, ← A9 (A3) A3]
    exact A2 fun v _ => by rw [D v, (q v).deriv, mul_pow, mul_pow, sq_sqrt (a v).le]; ring
   have h3 : (9 / 10 : ℝ) * w z - 27 / 250 ≤ g z := by
    have hs := sqrt_pos.mpr (a z); have hid : g z - ((9 / 10 : ℝ) * w z - 27 / 250) =
     (sqrt (w z) - 3 / 5) ^ 2 * (sqrt (w z) + 3 / 10) := by
     change w z * sqrt (w z) - ((9 / 10) * w z - 27 / 250) = _
     have hr := sq_sqrt (a z).le; nlinarith
    nlinarith [Ag (sqrt (w z) - 3 / 5)]
   have ha : g b < 11 / 200 := by
    have : g b ^ 2 < (11 / 200 : ℝ) ^ 2 := by
     rw [D b]; linarith [pow_lt_pow_left₀ hmc (a b).le (by norm_num : 3 ≠ 0)]
    have hg0 : 0 ≤ g b := Zt (a b).le (sqrt_nonneg _); nlinarith
   have h2 : (1 / 3.1416 : ℝ) < 1 / pi := one_div_lt_one_div_of_lt A5 pi_lt_d4
   have G : ((9 / 10 : ℝ) * w z - 163 / 1000) ^ 2 < (g z - g b) ^ 2 := by
    simpa [sq] using mul_self_lt_mul_self (by linarith only [y.1, h2]) (by linarith only [h3, ha])
   have U : w z - (23 / 9 : ℝ) * (g z - g b) ^ 2 < 1 / pi := by
    linarith only [G, h2, y.2, Ag (w z - 21 / 50)]
   have H : (∫ x in 0..1, f x ^ 2) < 1 / pi ^ 2 :=
    (show (∫ x in 0..1, f x ^ 2) ≤ (1 / pi) * (w z - (23 / 9) * (g z - g b) ^ 2) by
     linarith [Ae M (by norm_num : (0 : ℝ) ≤ 23 / 36),
       show w z / pi - (23 / 36) * ((4 / pi) * (g z - g b) ^ 2) =
         (1 / pi) * (w z - (23 / 9) * (g z - g b) ^ 2) by ring]).trans_lt
     (by simpa [sq, one_div, mul_inv] using mul_lt_mul_of_pos_left U (one_div_pos.mpr A5))
   exact ⟨H.le, ⟨fun he => absurd he H.ne, fun O => by linarith only [c.mp O b, hmc, h2]⟩⟩
/-- Global harmonic-mean identity, logarithmic mean inequality, negative-moment
lower bounds, and sharp global `L^p` upper bounds for all `p in (0, 2]` (including
the global quadratic `L^2` bound `integral_0^1 f^2 <= 1 / pi^2`), each with
equality uniquely for constant-width `1 / pi` bodies. -/
theorem rollingWidth_harmonic_log_and_Lp_bounds {K : Set Plane} {f : ℝ → ℝ}
    (hK : IsC2PlusBody K) (hf : IsRollingWidthOf K f) :
    (∫ x in (0 : ℝ)..1, (f x)⁻¹) =
        Real.pi + (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (deriv (widthFun K) θ / widthFun K θ) ^ 2 ∧
      Real.pi ≤ (∫ x in (0 : ℝ)..1, (f x)⁻¹) ∧
      ((∫ x in (0 : ℝ)..1, (f x)⁻¹) = Real.pi ↔ ∀ x : ℝ, f x = 1 / Real.pi) ∧
      (∫ x in (0 : ℝ)..1, Real.log (f x)) ≤ -Real.log Real.pi ∧
      ((∫ x in (0 : ℝ)..1, Real.log (f x)) = -Real.log Real.pi ↔ ∀ x : ℝ, f x = 1 / Real.pi) ∧
      (∀ p : ℝ, p < 0 → (1 / Real.pi) ^ p ≤ (∫ x in (0 : ℝ)..1, f x ^ p) ∧
        ((∫ x in (0 : ℝ)..1, f x ^ p) = (1 / Real.pi) ^ p ↔ ∀ x : ℝ, f x = 1 / Real.pi)) ∧
      (∀ p ∈ Set.Ioc (0 : ℝ) 2, (∫ x in (0 : ℝ)..1, f x ^ p) ≤ (1 / Real.pi) ^ p ∧
        ((∫ x in (0 : ℝ)..1, f x ^ p) = (1 / Real.pi) ^ p ↔ ∀ x : ℝ, f x = 1 / Real.pi)) := by
 obtain ⟨_, _, _, _, _, B, C, H, _, _, h6, k⟩ := Q7 hK hf; obtain ⟨o, O, c, h8, _⟩ := Q4 ⟨K, hf⟩
 have E := (rollingWidth_range_and_multiplicity.1 f ⟨K, hf⟩).2.2.1; have T := (Q2 ⟨K, hf⟩).1
 let w := widthFun K; have N : ContDiff ℝ 1 (deriv w) := (contDiff_succ_iff_deriv.mp B).2.2
 have d := B.continuous; have j := N.continuous; have F := N.continuous_deriv le_rfl
 obtain ⟨D, _, _, _, U, _⟩ := Wa A5 d C; have b : ∀ θ, w θ ≠ 0 := fun θ => (H θ).ne'
 have v (x) : 0 < pi * f x := Zu A5 (c x); have R := AN
 have S : (∫ x in 0..1, (f x)⁻¹) = pi + (1 / 2 : ℝ) * ∫ θ in 0..2 * pi, (deriv w θ / w θ) ^ 2 := by
  let e := min (sInf (Set.range f)) (w D) / 2; have l : 0 < e := Zg (lt_min E (H D))
  have X := h6 (fun t => (max e t)⁻¹) ((continuous_const.max continuous_id).inv₀
   fun _ => (l.trans_le (Zs _ _)).ne')
  rw [A2 fun x _ => show (max e (f x))⁻¹ = (f x)⁻¹ by
   rw [max_eq_right ((half_le_self
    (by dsimp [e] at l; linarith : 0 ≤ min (sInf (Set.range f)) (w D))).trans
    ((Ap _ _).trans (csInf_le h8 ⟨x, rfl⟩)))],
   A2 fun θ _ => show (max e (w θ))⁻¹ * _ = (w θ)⁻¹ * _ by
    rw [max_eq_right ((half_le_self
     (by dsimp [e] at l; linarith : 0 ≤ min (sInf (Set.range f)) (w D))).trans
     ((At _ _).trans (U θ).1))]] at X
  have h5 : (∫ θ in 0..2 * pi, ((w θ)⁻¹ * deriv (deriv w) θ - (deriv w θ / w θ) ^ 2)) = 0 := by
    have h3 := Qe C
    rw [Ah (f := fun t => deriv w t / w t)
      (fun θ _ => ((N.differentiable one_ne_zero θ).hasDerivAt.div
        (B.differentiable (by norm_num) θ).hasDerivAt (b θ)).congr_deriv
        (by dsimp [w]; field_simp [b θ]))
      (((A7 (by exact (((d.inv₀ b).mul F).sub ((j.div d b).pow 2)) : A1 fun _ => _)))),
      show w (2 * pi) = w 0 by simpa using h3 0,
      show deriv w (2 * pi) = deriv w 0 by simpa using Q0 h3 0, sub_self]
  rw [X, show (fun θ => (w θ)⁻¹ * (w θ + deriv (deriv w) θ)) =
      fun θ => (1 + (deriv w θ / w θ) ^ 2) +
        ((w θ)⁻¹ * deriv (deriv w) θ - (deriv w θ / w θ) ^ 2) from
      funext fun θ => by field_simp [b θ]; ring,
    A8 (((A7 (by exact (continuous_const.add ((j.div d b).pow 2)) : A1 fun _ => _))))
      (((A7 (by exact (((d.inv₀ b).mul F).sub ((j.div d b).pow 2)) : A1 fun _ => _)))), h5,
        add_zero,
    A8 Ai (((A7 (by exact ((j.div d b).pow 2) : A1 fun _ => _)))),
    Ad, ZD]; ring
 have hqn : 0 ≤ ∫ θ in 0..2 * pi, (deriv w θ / w θ) ^ 2 := Ak Au.le fun _ _ => Ag _
 have m : (∫ x in 0..1, (f x)⁻¹) = pi ↔ ∀ x, f x = 1 / pi := ⟨fun he => k.mpr fun θ => by
  have h4 (t) : deriv w t = 0 := (div_eq_zero_iff.mp (sq_eq_zero_iff.mp
   (Qj (g := fun u => (deriv w u / w u) ^ 2) Au ((j.div d b).pow 2)
    (fun u => by dsimp only; rw [show w (u + 2 * pi) = w u from Qe C u,
      show deriv w (u + 2 * pi) = deriv w u from Q0 (Qe C) u])
    (fun _ => Ag _) (by linarith) t))).resolve_right (b t)
  have J : ∀ t, w t = w 0 := fun t =>
   is_const_of_deriv_eq_zero ((Za B (by norm_num))) h4 t 0
  have X := (Vz hK).1; rw [A2 fun t _ => J t, Ad, ZD] at X
  exact (J θ).trans (eq_one_div_of_mul_eq_one_right X),
  fun L => by simp [L]⟩
 have hpm : pi * (∫ x in 0..1, f x) ≤ 1 := (Ae T A5.le).trans_eq (mul_one_div_cancel R)
 have n (a : ℝ) : (∫ x in 0..1, (1 + a * (pi * f x - 1))) =
  1 + a * (pi * (∫ x in 0..1, f x) - 1) := by
  rw [A8 Ai A3, A0, A9 A3 Ai, A0]; simp
 have G : (∫ x in 0..1, log (f x)) ≤ -log pi ∧
  ((∫ x in 0..1, log (f x)) = -log pi ↔ ∀ x, f x = 1 / pi) := by
  let g := fun x => (pi * f x - 1) - log (pi * f x)
  have h9 : A1 g := ((continuous_const.mul o).sub Z4).sub
   ((continuous_const.mul o).log fun x => (v x).ne')
  have h (x) : 0 ≤ g x := Aq.mpr (log_le_sub_one_of_pos (v x))
  have A : (∫ x in 0..1, g x) = (pi * (∫ x in 0..1, f x) - 1) -
   (log pi + ∫ x in 0..1, log (f x)) := by
   rw [A9 A3 ((A7 (Continuous.log (by fun_prop) fun x => (v x).ne'))), A9 A3 Ai, A0,
     A2 fun x _ => log_mul R (c x).ne',
     A8 Ai ((A7 (o.log fun x => (c x).ne')))]; simp
  have h0 := Ak ZE fun x _ => h x
  refine ⟨by linarith, ⟨fun he x => eq_one_div_of_mul_eq_one_right (by
    by_contra hne
    have hz := Qj Z0 h9 (fun z => by simp [g, O z]) h (by linarith) x
    linarith [log_lt_sub_one_of_pos (v x) hne]), fun L => by simp [L, log_inv]⟩⟩
 have h7 : ∀ p : ℝ, p < 0 → (1 / pi) ^ p ≤ (∫ x in 0..1, f x ^ p) ∧
  ((∫ x in 0..1, f x ^ p) = (1 / pi) ^ p ↔ ∀ x, f x = 1 / pi) :=
  fun p hp => by
   let g := fun x => (pi * f x) ^ p - (1 + p * (pi * f x - 1))
   have y : A1 (fun x => (pi * f x) ^ p) :=
    (continuous_const.mul o).rpow_const fun x => Or.inl (v x).ne'
   have h (x) : 0 ≤ g x := Aq.mpr ((Qa (v x)).1 hp).1
   have A : (∫ x in 0..1, g x) = pi ^ p * (∫ x in 0..1, f x ^ p) -
    (1 + p * (pi * (∫ x in 0..1, f x) - 1)) := by
    rw [A9 (A7 y) A3, n p, A2 fun x _ => mul_rpow A5.le (c x).le, A0]
   have h0 := Ak ZE fun x _ => h x; have hb : 0 ≤ p * (pi * (∫ x in 0..1, f x) - 1) :=
    mul_nonneg_of_nonpos_of_nonpos hp.le (by linarith)
   have s : 0 < pi ^ p := B7 A5 p
   have r : (1 / pi) ^ p = (pi ^ p)⁻¹ := by rw [one_div, inv_rpow A5.le]
   refine ⟨r ▸ (inv_le_iff_one_le_mul₀' s).mpr (by linarith),
     ⟨fun he x => eq_one_div_of_mul_eq_one_right (((Qa (v x)).1 hp).2
       (sub_eq_zero.mp (Qj (g := g) zero_lt_one (y.sub (by fun_prop))
         (fun z => by simp [g, O z]) h
         (by rw [he, r, mul_inv_cancel₀ s.ne'] at A; linarith) x))),
      fun L => by simp [L]⟩⟩
 have h2 := Wo hK hf; refine ⟨S, by linarith, m, G.1, G.2, h7, fun p hp => ?_⟩
 rcases eq_or_lt_of_le hp.2 with rfl | hlt
 · simpa [rpow_two, one_div_pow] using h2
 let q := p / 2; have M : 0 < q ∧ q < 1 := ⟨by dsimp [q]; linarith [hp.1], by dsimp [q]; linarith⟩
 let g := fun x => (1 + q * ((pi * f x) ^ 2 - 1)) - ((pi * f x) ^ 2) ^ q
 have y : A1 (fun x => ((pi * f x) ^ 2) ^ q) :=
  ((continuous_const.mul o).pow 2).rpow_const fun x => Or.inr M.1.le
 have h (x) : 0 ≤ g x := Aq.mpr ((Qa (sq_pos_of_pos (v x))).2.1 M.1 M.2).1
 have A : (∫ x in 0..1, g x) = (1 + q * (pi ^ 2 * (∫ x in 0..1, f x ^ 2) - 1)) -
  pi ^ p * ∫ x in 0..1, f x ^ p := by
  rw [A9 A3 (A7 y), A2 fun x _ => show ((pi * f x) ^ 2) ^ q = pi ^ p * f x ^ p by
   rw [← rpow_natCast _ 2, ← rpow_mul (v x).le,
    show ((2 : ℕ) : ℝ) * q = p by push_cast; dsimp [q]; ring,
    mul_rpow A5.le (c x).le],
   A0,
   A8 Ai A3,
   A0,
   A9 A3 Ai,
   show (∫ x in 0..1, (pi * f x) ^ 2) = pi ^ 2 * ∫ x in 0..1, f x ^ 2 by
    simp_rw [mul_pow]; exact A0 _ _]; simp
 have h0 := Ak ZE fun x _ => h x; have ha : pi ^ 2 * (∫ x in 0..1, f x ^ 2) ≤ 1 :=
  (Ae h2.1 (Ag _)).trans_eq (mul_one_div_cancel (pow_ne_zero 2 R))
 have s : 0 < pi ^ p := B7 A5 p
 have r : (1 / pi) ^ p = (pi ^ p)⁻¹ := by rw [one_div, inv_rpow A5.le]
 refine ⟨by rw [r, inv_eq_one_div]; exact (le_div_iff₀' s).mpr (by nlinarith [M.1]), ⟨fun he x =>
       eq_one_div_of_mul_eq_one_right
         (by have hz := Qj (g := g) Z0 ((by fun_prop : A1 _).sub y) (fun z => by
               simp [g, O z]) h (by rw [he, r, mul_inv_cancel₀ s.ne'] at A; nlinarith [M.1]) x
             have := ((Qa (sq_pos_of_pos (v x))).2.1 M.1 M.2).2 (sub_eq_zero.mp hz).symm
             nlinarith [v x]), fun L => by simp [L]⟩⟩
/-- Local `L^p` phase transition at `p = 7`: for `0 < p < 7` the Euclidean circle
is a strict local maximizer of `integral_0^1 f^p` with quadratic deficit, while
for every `p > 7` the second-harmonic family `h_eps(theta) = (1 / (2 * pi)) *
(1 + eps * cos (2 * theta))` strictly exceeds `(1 / pi)^p`. -/
theorem rollingWidth_Lp_local_threshold_seven :
    (∀ p ∈ Set.Ioo (0 : ℝ) 7, ∃ δ : ℝ, 0 < δ ∧
      ∀ (K : Set Plane) (f : ℝ → ℝ), IsC2PlusBody K → IsRollingWidthOf K f →
        (∀ θ : ℝ, |widthFun K θ - 1 / Real.pi| ≤ δ) →
        (∫ x in (0 : ℝ)..1, f x ^ p) ≤ (1 / Real.pi) ^ p -
          (p * (7 - p) / 8) * Real.pi ^ (1 - p) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi), (widthFun K θ - 1 / Real.pi) ^ 2) ∧
      ∀ p : ℝ, 7 < p → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        ∃ f : ℝ → ℝ,
          IsC2PlusBody (bodyFromSupport
            (fun θ : ℝ => (1 / (2 * Real.pi)) * (1 + ε * Real.cos (2 * θ)))) ∧
            IsCentrallySymmetric (bodyFromSupport
              (fun θ : ℝ => (1 / (2 * Real.pi)) * (1 + ε * Real.cos (2 * θ)))) ∧
            ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => (1 / (2 * Real.pi)) * (1 + ε * Real.cos (2 * θ))) ∧
            ContDiff ℝ (⊤ : ℕ∞) f ∧
            IsRollingWidthOf (bodyFromSupport
              (fun θ : ℝ => (1 / (2 * Real.pi)) * (1 + ε * Real.cos (2 * θ)))) f ∧
            (1 / Real.pi) ^ p < ∫ x in (0 : ℝ)..1, f x ^ p := by
 have h8 : ∀ {v u : ℝ}, u ∈ uIcc (0 : ℝ) v → |u| ≤ |v| := fun {v u} hu => by
  rcases le_total 0 v with h | h
  · rw [uIcc_of_le h] at hu; rw [AA hu.1, AA h]; exact hu.2
  · rw [uIcc_of_ge h] at hu; rw [abs_of_nonpos hu.2, abs_of_nonpos h]; linarith [hu.1]
 have c : ∀ {F F' : ℝ → ℝ} {v B : ℝ}, 0 ≤ B → F 0 = 0 →
  (∀ u ∈ uIcc 0 v, Aa F (F' u) u) → ContinuousOn F' (uIcc 0 v) →
  (∀ u ∈ uIcc 0 v, |F' u| ≤ B) → |F v| ≤ B * |v| :=
  fun hB h0 hd hc hb => by
   have hf := Ah hd hc.intervalIntegrable; rw [h0, sub_zero] at hf; rw [← hf, ← AK]
   simpa using norm_integral_le_of_norm_le_const fun u hu =>
    (AK _).trans_le (hb u (uIoc_subset_uIcc hu))
 have hh : ∀ q : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, |s| ≤ 1 / 2 →
  |(1 + s) ^ (q + 1) - (1 + (q + 1) * s + (q * (q + 1) / 2) * s ^ 2)| ≤ C * |s| ^ 3 ∧
   |(1 + s) ^ (q - 1) - 1| ≤ C * |s| := fun q => by
  let M := max ((1 / 2 : ℝ) ^ (q - 2)) ((3 / 2 : ℝ) ^ (q - 2))
  have hM0 : 0 ≤ M := (Bh (by norm_num) _).trans (Zs _ _)
  let y := |q - 1| * M; let b := |q * (q + 1)| * y
  have H : ∀ {u v : ℝ}, |v| ≤ 1 / 2 → u ∈ uIcc 0 v → 1 / 2 ≤ 1 + u ∧ 1 + u ≤ 3 / 2 :=
   fun {u v} X hu => by have := abs_le.mp ((h8 hu).trans X); constructor <;> linarith
  have h5 : ∀ (r : ℝ) {v : ℝ}, |v| ≤ 1 / 2 → ContinuousOn (fun u => (1 + u) ^ r) (uIcc 0 v) := fun r
   {v} X =>
   ContinuousOn.rpow_const (by fun_prop) fun u hu =>
     Or.inl (show (1 : ℝ) + u ≠ 0 by have := (H X hu).1; linarith)
  have ha : ∀ {v : ℝ}, |v| ≤ 1 / 2 → |(1 + v) ^ (q - 1) - 1| ≤ y * |v| := fun X =>
   c (F := fun t => (1 + t) ^ (q - 1) - 1) (F' := fun u => (q - 1) * (1 + u) ^ (q - 2)) (by
    positivity) (by simp)
    (fun u hu => (((hasDerivAt_rpow_const (p := q - 1)
     (Or.inl (show (1 : ℝ) + u ≠ 0 by have := (H X hu).1; linarith))).comp u
     ((Aw u).const_add 1)).sub_const 1).congr_deriv
     (by simp [show q - 1 - 1 = q - 2 by ring]))
    (continuousOn_const.mul (h5 _ X)) fun u hu => by
     obtain ⟨h1, h2⟩ := H X hu; rw [abs_mul, abs_of_pos (B7 (by linarith) _)]
     refine Ae ?_ (Z1 _)
     rcases le_or_gt 0 (q - 2) with h | h
     · exact (rpow_le_rpow (by linarith) h2 h).trans (le_max_right _ _)
     · exact (rpow_le_rpow_of_nonpos (by norm_num) h1 h.le).trans (Zs _ _)
  have hJ : 0 ≤ y := (by positivity); have hC2 : 0 ≤ b := by positivity
  refine ⟨y + b + 1,
   by positivity, fun s hs => ⟨?_, (ha hs).trans (AJ (by linarith) (Z1 _))⟩⟩
  let dR := fun v => (q + 1) * ((1 + v) ^ q - (1 + q * v))
  refine (c (F' := dR) (B := b * |s| ^ 2) (by positivity) (by simp)
    (fun u hu => (((hasDerivAt_rpow_const (p := q + 1)
      (Or.inl (show (1 : ℝ) + u ≠ 0 by have := (H hs hu).1; linarith))).comp u ((Aw u).const_add
        1)).sub
      (((hasDerivAt_const u (1 : ℝ)).add ((Aw u).const_mul (q + 1))).add
        ((hasDerivAt_pow 2 u).const_mul (q * (q + 1) / 2)))).congr_deriv (by simp [dR]; ring))
    (continuousOn_const.mul ((h5 q hs).sub
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn))
    fun v X => ?_).trans (by
      rw [show b * |s| ^ 2 * |s| = b * |s| ^ 3 by ring]
      exact AJ (by linarith) (by positivity))
  have ho := h8 X; have hn := ho.trans hs
  refine (c (F := dR) (F' := fun u => q * (q + 1) * ((1 + u) ^ (q - 1) - 1))
   (B := b * |s|) (by positivity) (by simp [dR])
   (fun u hu => ((((hasDerivAt_rpow_const (p := q)
    (Or.inl (show (1 : ℝ) + u ≠ 0 by have := (H hn hu).1; linarith))).comp u ((Aw u).const_add
      1)).sub
    (((Aw u).const_mul q).const_add 1)).const_mul (q + 1)).congr_deriv (by ring))
   (continuousOn_const.mul ((h5 _ hn).sub continuousOn_const)) fun u hu => by
    rw [abs_mul]; dsimp [b]; rw [mul_assoc]
    exact Ae ((ha ((h8 hu).trans hn)).trans (Ae ((h8 hu).trans ho) hJ)) (Z1 _)).trans
   (by rw [sq, ← mul_assoc]; exact Ae ho (by positivity))
 have E : ∀ {K : SP} {f : ℝ → ℝ} {p : ℝ}, 0 < p → AC K →
  AH K f → (∫ x in 0..1, f x ^ p) = (1 / 2 : ℝ) * ∫ θ in 0..2 * pi,
   (widthFun K θ ^ (p + 1) - p * widthFun K θ ^ (p - 1) * deriv (widthFun K) θ ^ 2) :=
  fun {K f p} hp hK hf => by
   obtain ⟨_, _, _, _, _, a, G, z, _, _, hE, _⟩ := Q7 hK hf; have hC := (Q4 ⟨K, hf⟩).2.2.1
   let w := widthFun K; have L : ContDiff ℝ 1 (deriv w) := (contDiff_succ_iff_deriv.mp a).2.2
   have h5 : ∀ r : ℝ, A1 (fun θ => w θ ^ r) := fun r =>
     a.continuous.rpow_const fun θ => Or.inl (z θ).ne'
   have hA := L.continuous; have hW := L.continuous_deriv le_rfl
   have h4 := hE (fun t => |t| ^ p) (AP.rpow_const fun _ => Or.inr hp.le)
   rw [A2 fun x _ => show |f x| ^ p = f x ^ p by
       rw [An (hC x)],
     A2 fun θ _ => show |w θ| ^ p * _ = w θ ^ p * _ by
       rw [An (z θ)]] at h4
   rw [h4]; congr 1
   have hz := Qe G
   have hD : (∫ θ in 0..2 * pi,
    (w θ ^ p * deriv (deriv w) θ + p * w θ ^ (p - 1) * deriv w θ ^ 2)) = 0 := by
    have hj : Av (fun θ => w θ ^ p * deriv (deriv w) θ +
     p * w θ ^ (p - 1) * deriv w θ ^ 2) volume 0 (2 * pi) :=
     (A7 (((Continuous.rpow_const a.continuous fun θ => Or.inl (z θ).ne').mul
      (L.continuous_deriv le_rfl)).add ((continuous_const.mul
       (Continuous.rpow_const a.continuous fun θ => Or.inl (z θ).ne')).mul
       (L.continuous.pow 2))))
    rw [Ah (f := fun t => w t ^ p * deriv w t)
     (fun θ _ => (((hasDerivAt_rpow_const (Or.inl (z θ).ne')).comp θ
      (a.differentiable (by norm_num) θ).hasDerivAt).mul
      (L.differentiable one_ne_zero θ).hasDerivAt).congr_deriv
      (by dsimp [comp_apply, w]; ring)) hj,
     show w (2 * pi) = w 0 by simpa using hz 0,
     show deriv w (2 * pi) = deriv w 0 by simpa using Q0 hz 0, sub_self]
   rw [A2 fun θ _ => show w θ ^ p * (w θ + deriv (deriv w) θ) =
    (w θ ^ (p + 1) - p * w θ ^ (p - 1) * deriv w θ ^ 2) +
     (w θ ^ p * deriv (deriv w) θ + p * w θ ^ (p - 1) * deriv w θ ^ 2) by
      rw [rpow_add (z θ), rpow_one]; ring,
    A8 (A3) (A3),
    hD, add_zero]
 have k := AN; have A (p : ℝ) : (1 / 2 : ℝ) * ((1 / pi) ^ (p + 1) * (2 * pi)) = (1 / pi) ^ p := by
  simp only [one_div, inv_rpow A5.le, rpow_add A5, rpow_one]; field_simp [k, (B7 A5 p).ne']
 have e : ∀ p : ℝ, (1 / pi) ^ (p - 1) * (1 / pi) ^ 2 = (1 / pi) ^ (p + 1) :=
  fun p => by rw [← rpow_natCast _ 2, ← rpow_add (by positivity)]; congr 1; push_cast; ring
 refine ⟨fun p hp => ?_, fun p hp => ?_⟩
 · obtain ⟨C, d, ht⟩ := hh p
   let j := min (1 / 2) (min (1 / (2 * C)) (p * (7 - p) / (4 * C * (4 * p + 1))))
   have hT : 0 < j := lt_min (by norm_num) (lt_min (by positivity)
     (Zc (Zu hp.1 (by linarith [hp.2])) (Zu (by positivity) (by linarith [hp.1]))))
   refine ⟨j / pi, Zc hT A5, fun K f hK hf hS => ?_⟩
   obtain ⟨_, _, _, _, _, a, G, z, _⟩ := Q7 hK hf
   let w := widthFun K; let s := fun θ => pi * w θ - 1; have l : ∀ θ, |s θ| ≤ j := fun θ => by
    rw [show s θ = pi * (w θ - 1 / pi) by dsimp [s]; field_simp [k], abs_mul, An A5]
    exact (Ae (hS θ) A5.le).trans_eq (mul_div_cancel₀ j k)
   have N : ∀ θ, |s θ| ≤ 1 / 2 := fun θ => (l θ).trans (Ap _ _)
   have T : ContDiff ℝ 1 s := (contDiff_const.mul (a.of_le (by norm_num))).sub Z9
   have h6 : Ab s pi := fun θ => by simp [s, w, G θ]
   have hQ := T.continuous; have hV := T.continuous_deriv le_rfl
   have Az : ∀ θ, deriv s θ = pi * deriv w θ := fun θ =>
    ((((Za a (by norm_num)) θ).hasDerivAt.const_mul _).sub_const 1).deriv
   have hg : (∫ θ in 0..pi, s θ) = 0 := by
    rw [intervalIntegral.integral_sub A3 Ai, A0, (Vz hK).1]; simp
   have hq : 4 * (∫ θ in 0..2 * pi, s θ ^ 2) ≤ ∫ θ in 0..2 * pi, deriv s θ ^ 2 := by
    rw [Pv (by fun_prop) (fun θ => by simp [h6 θ]), Pv (by fun_prop) (fun θ => by simp [Q0 h6 θ])]
    linarith [Qf T h6 hg]
   have hk := A6 Au.le ((A7 ((Continuous.rpow_const a.continuous fun θ => Or.inl (z θ).ne').sub
     ((continuous_const.mul (Continuous.rpow_const a.continuous fun θ => Or.inl (z θ).ne')).mul
      (((Z5 a (by norm_num))).pow 2)))))
    A3
    (f := fun θ => w θ ^ (p + 1) - p * w θ ^ (p - 1) * deriv w θ ^ 2)
    (g := fun θ => (1 / pi) ^ (p + 1) * ((1 + (p + 1) * s θ +
     (p * (p + 1) / 2 + C * j) * s θ ^ 2) - p * (1 - C * j) * deriv s θ ^ 2)) fun θ _ => by
     have hR : w θ = (1 / pi) * (1 + s θ) := by dsimp [s]; field_simp [k]; ring
     have J : 0 < 1 + s θ := by linarith [(abs_le.mp (N θ)).1]
     obtain ⟨h7, hl⟩ := ht (s θ) (N θ); have h3 : C * |s θ| ^ 3 ≤ C * j * s θ ^ 2 := by
      rw [pow_succ', sq_abs]; nlinarith [AJ (l θ) (Ag (s θ)), d]
     have hb : 1 - C * j ≤ (1 + s θ) ^ (p - 1) := by linarith [(abs_le.mp hl).1, Ae (l θ) d.le]
     rw [hR, mul_rpow (by positivity) J.le, mul_rpow (by positivity) J.le,
       show deriv w θ = (1 / pi) * deriv s θ by rw [Az θ]; field_simp [k], mul_pow,
       show p * ((1 / pi) ^ (p - 1) * (1 + s θ) ^ (p - 1)) * ((1 / pi) ^ 2 * deriv s θ ^ 2) =
         (1 / pi) ^ (p + 1) * (p * ((1 + s θ) ^ (p - 1) * deriv s θ ^ 2)) by
           rw [← e p]; ring, ← mul_sub]
     exact Ae (by
      linarith [(abs_le.mp h7).2, Ae (AJ hb (Ag (deriv s θ))) hp.1.le]) (by positivity)
   rw [A0, A9 (f := fun θ => (1 + (p + 1) * s θ) + (p * (p + 1) / 2 + C * j) * s θ ^ 2) A3
    A3,
    A8 A3 A3,
    A8 Ai A3,
    A0, Pv hQ h6, hg,
    Ad, ZD, Zr,
    A0, A0] at hk
   have hL : 0 ≤ 1 - C * j := by
    have := Ae ((At _ _).trans (Ap _ _) : j ≤ 1 / (2 * C)) d.le
    rw [show C * (1 / (2 * C)) = 1 / 2 by field_simp [d.ne']] at this; linarith
   have hCg : C * j * (4 * p + 1) ≤ p * (7 - p) / 4 := by
    have := AJ (Ae ((At _ _).trans (At _ _) : j ≤ p * (7 - p) / (4 * C * (4 * p + 1)))
     d.le) (by linarith [hp.1] : 0 ≤ 4 * p + 1)
    have hI : 0 < 4 * p + 1 := by linarith [hp.1]
    have he : C * (p * (7 - p) / (4 * C * (4 * p + 1))) * (4 * p + 1) = p * (7 - p) / 4 := by
     have hd : 4 * C * (4 * p + 1) ≠ 0 := by positivity
     rw [show C * (p * (7 - p) / (4 * C * (4 * p + 1))) * (4 * p + 1) = (p * (7 - p) / 4) * ((4 *
      C * (4 * p + 1)) / (4 * C * (4 * p + 1))) by ring, div_self hd, Zr]
    rwa [he] at this
   have hX : 0 ≤ ∫ θ in 0..2 * pi, s θ ^ 2 := Ak Au.le fun _ _ => Ag _
   have U : (2 * pi + (p + 1) * (2 * 0) + (p * (p + 1) / 2 + C * j) * ∫ θ in 0..2 * pi, s θ ^ 2) -
    p * (1 - C * j) * (∫ θ in 0..2 * pi, deriv s θ ^ 2) ≤
    2 * pi - (p * (7 - p) / 4) * ∫ θ in 0..2 * pi, s θ ^ 2 := by
    nlinarith [Ae hq (Zt hp.1.le hL)]
   have hF : (∫ θ in 0..2 * pi, s θ ^ 2) = pi ^ 2 * ∫ θ in 0..2 * pi, (w θ - 1 / pi) ^ 2 := by
    rw [← A0]; exact A2 fun θ _ => by dsimp [s]; field_simp [k]
   have hH : (1 / 2 : ℝ) * ((1 / pi) ^ (p + 1) * ((p * (7 - p) / 4) * pi ^ 2)) =
    (p * (7 - p) / 8) * pi ^ (1 - p) := by
    simp only [one_div, inv_rpow A5.le, show pi ^ (1 - p) = pi ^ 2 * (pi ^ (p + 1))⁻¹ by
     rw [← rpow_neg A5.le, ← rpow_natCast _ 2,
      ← rpow_add A5]; congr 1; push_cast; ring]; ring
   rw [E hp.1 hK hf]; rw [hF] at hk U
   exact (Ae (hk.trans (Ae U (by positivity))) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by
       linear_combination A p - (∫ θ in 0..2 * pi, (w θ - 1 / pi) ^ 2) * hH)
 · obtain ⟨C, d, ht⟩ := hh p
   refine ⟨min (1 / 4) (p * (p - 7) / (8 * C * (4 * p + 1))),
    lt_min (by norm_num) (Zc (Zu (by linarith) (by linarith)) (by positivity)),
    fun ε n => ?_⟩
   have hG : ε < 1 / 4 := n.2.trans_le (Ap _ _)
   let h := fun θ => (1 / (2 * pi)) * (1 + ε * cos (2 * θ))
   have hP : V0 (ε / (2 * pi)) 0 0 = h := funext fun θ => by dsimp [V0, h]; ring
   obtain ⟨hx, R, _, _, _, hy, _, _, hr, _, Θ, _, _, _, _, o, hj⟩ :=
    V1 (a₂ := ε / (2 * pi)) (b₃ := 0) (c₃ := 0) (by
     simp only [abs_zero, mul_zero, add_zero, abs_div, An n.1, An Au]
     rw [← mul_div_assoc]; exact (div_lt_div_iff_of_pos_right two_pi_pos).mpr (by linarith))
   rw [hP] at hx R hy hr o; have O : ∀ θ, widthFun (Aj h) θ =
    (1 / pi) * (1 + ε * cos (2 * θ)) := fun θ => (hy θ).trans (by field_simp [k])
   have S : ∀ θ, deriv (widthFun (Aj h)) θ = (1 / pi) * (-2 * ε * sin (2 * θ)) := fun θ => by
    rw [funext O]; exact ((((Pt 2 θ).const_mul ε).const_add 1).const_mul
     (1 / pi)).deriv.trans (by ring)
   have a : A1 (widthFun (Aj h)) := (funext O) ▸ by fun_prop
   have hA : A1 (deriv (widthFun (Aj h))) := (funext S) ▸ by fun_prop
   have G : ∀ θ, 0 < widthFun (Aj h) θ := fun θ => by
    rw [O θ]; exact Zu (by positivity)
      (by nlinarith [(abs_le.mp (Z2 (2 * θ))).1, n.1, hG])
   have hi : A1 (widthFun (Aj h)) := by
    simpa only [funext O] using (by fun_prop : A1 fun θ => (1 / pi) * (1 + ε * cos (2 * θ)))
   have hw := A6 Au.le A3 ((A7 ((Continuous.rpow_const hi fun θ => Or.inl (G θ).ne').sub
    ((continuous_const.mul (Continuous.rpow_const hi fun θ => Or.inl (G θ).ne')).mul
     (by rw [show deriv (widthFun (Aj h)) = _ from funext S]; fun_prop)))))
     (f := fun θ => (1 / pi) ^ (p + 1) * (((1 + ((p + 1) * ε) * cos (2 * θ)) +
       ((p * (p + 1) / 2 - C * ε) * ε ^ 2) * cos (2 * θ) ^ 2) -
       (4 * p * (1 + C * ε) * ε ^ 2) * sin (2 * θ) ^ 2))
     (g := fun θ => widthFun (Aj h) θ ^ (p + 1) - p * widthFun (Aj h) θ ^ (p - 1) *
         deriv (widthFun (Aj h)) θ ^ 2) fun θ _ => by
       let s := ε * cos (2 * θ); have l : |s| ≤ ε := by
         dsimp [s]; rw [abs_mul, An n.1]; exact mul_le_of_le_one_right n.1.le (abs_cos_le_one _)
       have N : |s| ≤ 1 / 2 := l.trans (by linarith)
       have J : 0 < 1 + s := (by linarith [(abs_le.mp N).1]); obtain ⟨h7, hl⟩ := ht s N
       have h3 : C * |s| ^ 3 ≤ C * ε * s ^ 2 := by
         rw [pow_succ', sq_abs]; nlinarith [AJ l (Ag s), d]
       have hb : (1 + s) ^ (p - 1) ≤ 1 + C * ε := by linarith [(abs_le.mp hl).2, Ae l d.le]
       rw [O θ, S θ, mul_rpow (by positivity) J.le, mul_rpow (by positivity) J.le, mul_pow,
         show p * ((1 / pi) ^ (p - 1) * (1 + s) ^ (p - 1)) *
           ((1 / pi) ^ 2 * (-2 * ε * sin (2 * θ)) ^ 2) =
           (1 / pi) ^ (p + 1) * (p * ((1 + s) ^ (p - 1) * (4 * ε ^ 2 * sin (2 * θ) ^ 2)))
           by rw [← e p]; ring, ← mul_sub]
       refine Ae ?_ (by positivity)
       have hm := Ae (AJ hb
         (show 0 ≤ 4 * ε ^ 2 * sin (2 * θ) ^ 2 by positivity)) (show 0 ≤ p by linarith)
       dsimp [s] at h7 h3 ⊢; linarith [(abs_le.mp h7).1]
   have D : ∀ m : ℕ, 0 < m → (∫ θ in 0..2 * pi, cos ((m : ℝ) * θ)) = 0 := fun m hm => by
    have h4 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rw [Ah (f := fun t => sin ((m : ℝ) * t) / m)
     (fun t _ => ((Ph m t).div_const m).congr_deriv (by field_simp [h4]))
     A3, mul_zero, sin_zero,
     show (m : ℝ) * (2 * pi) = 0 + m * (2 * pi) by ring,
     sin_periodic.nat_mul, sin_zero]; simp
   have h9 : (∫ θ in 0..2 * pi, cos (2 * θ) ^ 2) = pi ∧
    (∫ θ in 0..2 * pi, sin (2 * θ) ^ 2) = pi := by
    have h1 : (∫ θ in 0..2 * pi, (cos (2 * θ) ^ 2 + sin (2 * θ) ^ 2)) = 2 * pi := by simp
    have h2 : (∫ θ in 0..2 * pi, (cos (2 * θ) ^ 2 - sin (2 * θ) ^ 2)) = 0 := by
     rw [A2 fun θ _ => show cos (2 * θ) ^ 2 - sin (2 * θ) ^ 2 = cos (((4 : ℕ) : ℝ) * θ) by
      rw [← cos_two_mul' (2 * θ)]; congr 1; push_cast; ring]
     exact D 4 (by omega)
    rw [A8 A3 A3] at h1; rw [A9 A3 A3] at h2; exact ⟨by linarith, by linarith⟩
   rw [A0, A9 (f := fun θ => (1 + ((p + 1) * ε) * cos (2 * θ)) +
    ((p * (p + 1) / 2 - C * ε) * ε ^ 2) * cos (2 * θ) ^ 2)
    A3
    A3,
    A8 A3 A3,
    A8 Ai A3,
    A0, show (∫ θ in 0..2 * pi, cos (2 * θ)) = 0
     by simpa using D 2 (by omega),
    A0, h9.1, A0, h9.2,
    Ad, ZD, Zr] at hw
   have hU : C * ε * (4 * p + 1) < p * (p - 7) / 4 := by
    have hm := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
     (n.2.trans_le (At _ _) : ε < p * (p - 7) / (8 * C * (4 * p + 1))) d)
     (by linarith : 0 < 4 * p + 1)
    have hI : 0 < 4 * p + 1 := (by linarith); have hd : 8 * C * (4 * p + 1) ≠ 0 := by positivity
    rw [show C * (p * (p - 7) / (8 * C * (4 * p + 1))) * (4 * p + 1) =
     (p * (p - 7) / 8) * ((8 * C * (4 * p + 1)) / (8 * C * (4 * p + 1))) by ring,
     div_self hd, mul_one] at hm
    have hpp : 0 < p * (p - 7) := mul_pos (by linarith) (by linarith); linarith
   refine ⟨_, R, hr ⟨rfl, rfl⟩, hx, hj, o, ?_⟩
   rw [E (by linarith) R o]
   have hN : 0 < (1 / 2 : ℝ) * ((1 / pi) ^ (p + 1) *
    (pi * ε ^ 2 * (p * (p - 7) / 2 - C * ε * (4 * p + 1)))) :=
    Zu (by norm_num) (Zu (by positivity) (Zu (Zu A5 (sq_pos_of_pos n.1))
        (by have : 0 < p * (p - 7) := Zu (by linarith) (by linarith); linarith)))
   have hO : (1 / pi) ^ p < (1 / 2 : ℝ) * ((1 / pi) ^ (p + 1) *
    ((2 * pi + (p + 1) * ε * 0 + (p * (p + 1) / 2 - C * ε) * ε ^ 2 * pi) -
     4 * p * (1 + C * ε) * ε ^ 2 * pi)) := by
    have hM : (1 / 2 : ℝ) * ((1 / pi) ^ (p + 1) *
     ((2 * pi + (p + 1) * ε * 0 + (p * (p + 1) / 2 - C * ε) * ε ^ 2 * pi) -
      4 * p * (1 + C * ε) * ε ^ 2 * pi)) =
     (1 / 2 : ℝ) * ((1 / pi) ^ (p + 1) * (2 * pi)) + (1 / 2 : ℝ) * ((1 / pi) ^ (p + 1) *
      (pi * ε ^ 2 * (p * (p - 7) / 2 - C * ε * (4 * p + 1)))) := by ring
    rw [hM, A p]; linarith [hN]
   exact hO.trans_le (Ae hw (by norm_num : (0 : ℝ) ≤ 1 / 2))
private lemma Y5 {f : ℝ → ℝ} (u : A1 f) (v : ∀ x, 0 < f x)
 (c : 1 < ∫ x in 0..1, (pi * f x) ^ (13 / 2 : ℝ)) {p : ℝ} (j : 13 / 2 ≤ p) :
 (1 / pi) ^ p < ∫ x in 0..1, f x ^ p := by
 have z : 1 < ∫ x in 0..1, (pi * f x) ^ p := by
  rcases Zd j with rfl | hlt; · exact c
  have k : 1 < 2 * p / 13 := (by linarith); have b : A1 fun x => (pi * f x) ^ (13 / 2 : ℝ) :=
    (continuous_const.mul u).rpow_const fun _ => Or.inr (by norm_num)
  have t : Av (fun x => (2 * p / 13) * ((pi * f x) ^ (13 / 2 : ℝ) - 1)) volume 0 1 := A3
  have e : Av (fun x => (pi * f x) ^ p) volume 0 1 :=
   (A7 ((continuous_const.mul u).rpow_const fun _ => Or.inr (by linarith)))
  have d := A6 ZE (Ai.add t) e fun x _ => by
   have a := Zu A5 (v x); have h := (Qa (B7 a (13 / 2 : ℝ))).2.2 k
   rwa [← rpow_mul a.le, show (13 / 2 : ℝ) * (2 * p / 13) = p by ring] at h
  rw [A8 Ai t, A0, A9 (A7 b) Ai, Ad, sub_zero, one_mul] at d; nlinarith
 have g : 0 < pi ^ p := B7 A5 p; rw [A2 fun x _ => mul_rpow A5.le (v x).le, A0] at z
 rw [one_div, inv_rpow A5.le, inv_lt_iff_one_lt_mul₀' g]; exact z
private lemma Y4 {t v sR Z W R u : ℝ} (l : 0 < t) (m : 0 < v) (d : 0 < sR)
 (D : t ^ 2 + v ^ 2 ≤ sR ^ 4) (e : 0 < Z) (k : u ∈ Icc 0 (pi / 2))
 (r : t * cos u + v * sin u ≤ W) (q : Z⁻¹ * cos u ^ 32 ≤ R) :
 (Z⁻¹ / sR) * ((t ^ 7 * cos u ^ 39 + 7 * t ^ 6 * v * (cos u ^ 38 * sin u)) +
  21 * t ^ 5 * v ^ 2 * (cos u ^ 37 - cos u ^ 39)) ≤ W ^ (13 / 2 : ℝ) * R := by
 let L := t * cos u + v * sin u; have g := cos_nonneg_of_mem_Icc ⟨by linarith [k.1, A5], k.2⟩
 have F := AG k.1 (by linarith [k.2, A5])
 have E := B4 u; have z : 0 < L := by
  rcases Zd g with h0 | hp
  · exact add_pos_of_nonneg_of_pos (by positivity) (Zu m (by nlinarith))
  · exact add_pos_of_pos_of_nonneg (Zu l hp) (by positivity)
 have h : sqrt L ≤ sR := by
  have x : L ^ 2 ≤ (sR ^ 2) ^ 2 := by nlinarith [Ag (t * sin u - v * cos u)]
  exact le_of_sq_le_sq ((sq_sqrt z.le).trans_le (le_of_sq_le_sq x (by positivity))) d.le
 have p : L ^ 7 / sR ≤ W ^ (13 / 2 : ℝ) := ((div_le_iff₀ d).mpr (by
  rw [show L ^ 7 = L ^ (13 / 2 : ℝ) * sqrt L by
   rw [sqrt_eq_rpow, ← rpow_add z,
    show (13 / 2 : ℝ) + 1 / 2 = ((7 : ℕ) : ℝ) by norm_num, rpow_natCast]]
  exact Ae h (by positivity))).trans
  (rpow_le_rpow z.le r (by norm_num))
 let a := t * cos u; let b := v * sin u; have ha : 0 ≤ a := by positivity
 have hb : 0 ≤ b := by positivity
 have j : t ^ 7 * cos u ^ 7 + 7 * t ^ 6 * v * (cos u ^ 6 * sin u) +
  21 * t ^ 5 * v ^ 2 * (cos u ^ 5 * (1 - cos u ^ 2)) ≤ L ^ 7 := by
  have s : L ^ 7 - (a ^ 7 + 7 * a ^ 6 * b + 21 * a ^ 5 * b ^ 2) =
   35 * a ^ 4 * b ^ 3 + 35 * a ^ 3 * b ^ 4 + 21 * a ^ 2 * b ^ 5 + 7 * a * b ^ 6 + b ^ 7 := by
   dsimp [L]; ring
  have ep : 0 ≤ L ^ 7 - (a ^ 7 + 7 * a ^ 6 * b + 21 * a ^ 5 * b ^ 2) := by rw [s]; positivity
  rw [show 1 - cos u ^ 2 = sin u ^ 2 by linarith]
  have ea : t ^ 7 * cos u ^ 7 + 7 * t ^ 6 * v * (cos u ^ 6 * sin u) +
   21 * t ^ 5 * v ^ 2 * (cos u ^ 5 * sin u ^ 2) =
   a ^ 7 + 7 * a ^ 6 * b + 21 * a ^ 5 * b ^ 2 := by dsimp [a, b]; ring
  linarith
 have c : 0 ≤ cos u ^ 32 := pow_nonneg g _; have n := Ae j (Zt (Zb (B0.mpr e.le) d.le) c)
 have o := mul_le_mul p q (Zt (B0.mpr e.le) c) (Bh (z.le.trans r) _)
 have w : (Z⁻¹ / sR) * ((t ^ 7 * cos u ^ 39 + 7 * t ^ 6 * v * (cos u ^ 38 * sin u)) +
  21 * t ^ 5 * v ^ 2 * (cos u ^ 37 - cos u ^ 39)) =
  ((Z⁻¹ / sR) * cos u ^ 32) * (t ^ 7 * cos u ^ 7 + 7 * t ^ 6 * v * (cos u ^ 6 * sin u) +
   21 * t ^ 5 * v ^ 2 * (cos u ^ 5 * (1 - cos u ^ 2))) := by
  have y : cos u ^ 32 * cos u ^ 7 = cos u ^ 39 := by rw [← pow_add]
  have A : cos u ^ 32 * cos u ^ 6 = cos u ^ 38 := by rw [← pow_add]
  have B : cos u ^ 32 * cos u ^ 5 = cos u ^ 37 := by rw [← pow_add]
  have C : cos u ^ 37 * cos u ^ 2 = cos u ^ 39 := by rw [← pow_add]
  linear_combination (Z⁻¹ / sR) * t ^ 7 * y.symm + (Z⁻¹ / sR) * 7 * t ^ 6 * v * sin u * A.symm +
   (Z⁻¹ / sR) * 21 * t ^ 5 * v ^ 2 * (1 - cos u ^ 2) * B.symm -
   (Z⁻¹ / sR) * 21 * t ^ 5 * v ^ 2 * C
 exact (w.trans_le n).trans ((show ((Z⁻¹ / sR) * cos u ^ 32) * L ^ 7 =
  (L ^ 7 / sR) * (Z⁻¹ * cos u ^ 32) by ring).trans_le o)
/-- Subcritical global `L^p` symmetry breaking below the local threshold `p = 7`:
there exists an explicit smooth centrally symmetric `C^infinity_+` unit-perimeter
planar body whose rolling width function strictly exceeds `(1 / pi)^p` in `L^p`
for every real `p >= 13 / 2` (in particular at `p = 13 / 2 < 7`). -/
theorem rollingWidth_Lp_subcritical_symmetry_breaking :
    ∃ (K : Set Plane) (f : ℝ → ℝ),
      IsC2PlusBody K ∧ IsCentrallySymmetric K ∧ ContDiff ℝ (⊤ : ℕ∞) (supportFun K) ∧
        ContDiff ℝ (⊤ : ℕ∞) f ∧ IsRollingWidthOf K f ∧
        ∀ p : ℝ, 13 / 2 ≤ p → (1 / Real.pi) ^ p < ∫ x in (0 : ℝ)..1, f x ^ p := by
 obtain ⟨_, _, c, w, j, _, n, S, r⟩ := Vb; have ho := pi_gt_d4; have hn := pi_lt_d4
 have hk : (5112 / 100000 : ℝ) ≤ P8 600 ∧ P8 600 ≤ 5117 / 100000 :=
  ⟨by have := (n 300 (by omega)).1; norm_num at this; nlinarith [c 600],
    by have := (n 300 (by omega)).2; norm_num at this; nlinarith [c 600]⟩
 have hp : P8 32 ≤ 2216 / 10000 := by
  have := (n 16 (by omega)).2; norm_num at this; nlinarith [c 32]
 have h7 : (2149 / 10000 : ℝ) ≤ P8 33 := by have := S 16; norm_num at this; nlinarith [c 33]
 have hl : (600 / 601 : ℝ) * P8 600 ≤ P8 601 := by
  have := j 599; norm_num at this; linarith [w (by omega : 599 ≤ 600)]
 let Z : ℝ := 4 * (25 * P8 600 + P8 32); have l : 0 < Z := by linarith [c 600, c 32]
 have L : Z ≤ 60034 / 10000 := by dsimp [Z]; linarith
 let e := fun d => Z⁻¹ * (25 * cos d ^ 600 + sin d ^ 32)
 have m : ContDiff ℝ (⊤ : ℕ∞) e := by unfold e; fun_prop
 have he6 : Even 600 := ⟨300, by omega⟩; have he3 : Even 32 := ⟨16, by omega⟩
 have F : Ab e pi := fun d => by simp [e, cos_add_pi, sin_add_pi, he6.neg_pow, he3.neg_pow]
 have y : ∀ d, 0 < e d := fun d => mul_pos (inv_pos.mpr l) (by
  rcases eq_or_ne (cos d) 0 with h0 | hne
  · have hs : sin d ^ 2 = 1 := by linarith [Zz d, sq_eq_zero_iff.mpr h0]
    rw [h0, show (32 : ℕ) = 2 * 16 by omega, pow_mul, hs]; norm_num
  · have : 0 < (cos d ^ 2) ^ 300 := pow_pos (sq_pos_of_ne_zero hne) _
    have hc6 : 0 < cos d ^ 600 := by simpa [← pow_mul] using this
    have hsn : 0 ≤ sin d ^ 32 := Even.pow_nonneg ⟨16, by omega⟩ _
    linarith)
 have q : (∫ d in 0..2 * pi, e d) = 1 := by
  dsimp [e]; rw [A0, A8 A3 A3, A0, (r 300).1, (r 16).2]
  change Z⁻¹ * (25 * (4 * P8 600) + 4 * P8 32) = 1
  rw [show 25 * (4 * P8 600) + 4 * P8 32 = Z by dsimp [Z]; ring]
  exact inv_mul_cancel₀ l.ne'
 obtain ⟨K, f, X, C, E, hf, D, _, k, _, _, h3⟩ := Qx m F y q; have H := (Q4 ⟨K, hf⟩).2.2.1
 let v : ℝ := 167 / 125; let z : ℝ := 28 / 125; let B : ℝ := 1167 / 1000
 have N : v ≤ 2 * pi * Z⁻¹ * (25 * P8 601) := by
  rw [show 2 * pi * Z⁻¹ * (25 * P8 601) = (2 * pi * (25 * P8 601)) / Z by ring, le_div_iff₀ l]
  dsimp [v, Z]; nlinarith [c 600, c 601]
 have O : z ≤ 2 * pi * Z⁻¹ * P8 33 := by
  rw [show 2 * pi * Z⁻¹ * P8 33 = (2 * pi * P8 33) / Z by ring,
    le_div_iff₀ l]; dsimp [z]; nlinarith
 have T := m.continuous
 have s (t) : e (pi - t) = e t := by simp [e, cos_pi_sub, sin_pi_sub, he6.neg_pow]
 have R : ∀ u ∈ Icc (0 : ℝ) (pi / 2),
  v * cos u + z * sin u ≤ pi * widthFun K (pi / 2 - u) := fun u hu => by
  have hd := cos_nonneg_of_mem_Icc ⟨by linarith [hu.1], hu.2⟩
  have hh := AG hu.1 (by linarith [hu.2])
  have h6 : widthFun K (pi / 2 - u) = ∫ t in 0..pi / 2,
   e t * (|cos (t + u)| + |cos (t - u)|) := by
   rw [k, ← A4 ((by fun_prop : A1 _).intervalIntegrable 0 (pi / 2))
     ((by fun_prop : A1 _).intervalIntegrable (pi / 2) pi)]
   have hs := AM (fun t => e t * |sin (t - (pi / 2 - u))|) pi (a := 0) (b := pi / 2)
   rw [ZD, show pi - pi / 2 = pi / 2 by ring] at hs
   rw [← hs, A2 fun t _ => show e t * |sin (t - (pi / 2 - u))| = e t * |cos (t + u)| by
    rw [show t - (pi / 2 - u) = (t + u) - pi / 2 by ring, sin_sub_pi_div_two, abs_neg],
     A2 fun t _ => show e (pi - t) * |sin (pi - t - (pi / 2 - u))| = e t * |cos (t - u)| by
           rw [s, show pi - t - (pi / 2 - u) = (u - t) + pi / 2 by ring, sin_add_pi_div_two,
             ← cos_neg, neg_sub],
     ← A8 A3 A3]
   exact A2 fun _ _ => by ring
  have o := A6 (by positivity : (0 : ℝ) ≤ pi / 2) A3 A3
    (f := fun t => Z⁻¹ * ((50 * cos u) * cos t ^ 601 + (2 * sin u) * sin t ^ 33))
    (g := fun t => e t * (|cos (t + u)| + |cos (t - u)|)) fun t _ => by
      have hg : e t * (|cos (t + u)| + |cos (t - u)|) = Z⁻¹ * ((25 * cos t ^ 600 + sin t ^ 32) *
            (|cos (t + u)| + |cos (t - u)|)) := mul_assoc _ _ _
      rw [hg]; refine Ae ?_ (B0.mpr l.le)
      have m1 : 2 * (cos t * cos u) ≤ |cos (t + u)| + |cos (t - u)| := by
        linarith [cos_sub t u, cos_add t u, le_abs_self (cos (t + u)), le_abs_self (cos (t - u))]
      have m2 : 2 * (sin t * sin u) ≤ |cos (t + u)| + |cos (t - u)| := by
        linarith [cos_sub t u, cos_add t u, neg_le_abs (cos (t + u)), le_abs_self (cos (t - u))]
      nlinarith [Ae m1 (he6.pow_nonneg (cos t)), Ae m2 (he3.pow_nonneg (sin t)),
        pow_succ (cos t) 600, pow_succ (sin t) 32]
  have h5 : (∫ t in 0..pi / 2, sin t ^ 33) = P8 33 := by
   have h := AM (fun t => sin t ^ 33) (pi / 2) (a := 0) (b := pi / 2)
   rw [ZD, sub_self] at h; rw [← h]; exact A2 fun t _ => by rw [sin_pi_div_two_sub]
  rw [A0, A8 A3 A3, A0, A0, h5] at o
  change Z⁻¹ * ((50 * cos u) * P8 601 + (2 * sin u) * P8 33) ≤ _ at o
  rw [h6]; nlinarith [Ae o A5.le, AJ N hd, AJ O hh]
 have hb : 1 < ∫ x in 0..1, (pi * f x) ^ (13 / 2 : ℝ) := by
  have hm := h3 (fun t => (pi * max 0 t) ^ (13 / 2 : ℝ))
   ((continuous_const.mul (continuous_const.max continuous_id)).rpow_const
    fun _ => Or.inr (by norm_num))
  rw [A2 fun x _ => by rw [max_eq_right (H x).le],
    A2 fun d _ => show (pi * max 0 (widthFun K d)) ^ (13 / 2 : ℝ) * e d =
        (pi * widthFun K d) ^ (13 / 2 : ℝ) * e d by
      rw [max_eq_right (Pw X.1.1 X.1.2.2.1 d).le]] at hm
  let G := fun d => (pi * widthFun K d) ^ (13 / 2 : ℝ) * e d
  have hi : A1 (widthFun K) := X.2.2.1.continuous.add (X.2.2.1.continuous.comp (by fun_prop))
  have J : A1 G := ((continuous_const.mul hi).rpow_const fun _ => Or.inr (by norm_num)).mul T
  have hc (u) : G (pi / 2 + u) = G (pi / 2 - u) := by
   have hj : widthFun K (pi / 2 + u) = widthFun K (pi / 2 - u) := by
    have C := AM (fun t => e t * |sin (t - (pi / 2 + u))|) pi (a := 0) (b := pi)
    rw [sub_self, ZD] at C; rw [k, k, ← C]; exact A2 fun t _ => by
     rw [s, show pi - t - (pi / 2 + u) = -(t - (pi / 2 - u)) by ring, sin_neg, abs_neg]
   have ha : e (pi / 2 + u) = e (pi / 2 - u) := by
    simp [e, add_comm (pi / 2) u, cos_add_pi_div_two, sin_add_pi_div_two, cos_pi_div_two_sub,
     sin_pi_div_two_sub, he6.neg_pow]
   simp [G, hj, ha]
  have hq : (∫ d in 0..pi, G d) = 2 * ∫ u in 0..pi / 2, G (pi / 2 - u) := by
   have U := AM G (pi / 2) (a := 0) (b := pi / 2)
   have h2 := integral_comp_add_left G (pi / 2) (a := 0) (b := pi / 2)
   rw [ZD, sub_self] at U; rw [add_zero, show pi / 2 + pi / 2 = pi by ring] at h2
   rw [← A4 (Zm J 0 (pi / 2)) (Zm J (pi / 2) pi), ← U, ← h2, integral_congr fun u _ => hc u]; ring
  have o := integral_mono_on (μ := volume) (by positivity : (0 : ℝ) ≤ pi / 2) A3
    ((A7 (J.comp (by fun_prop))))
    (f := fun u => (Z⁻¹ / B) * ((v ^ 7 * cos u ^ 39 + 7 * v ^ 6 * z * (cos u ^ 38 * sin u)) +
      21 * v ^ 5 * z ^ 2 * (cos u ^ 37 - cos u ^ 39)))
    (g := fun u => G (pi / 2 - u)) fun u hu =>
      Y4 (by norm_num [v]) (by norm_num [z]) (by norm_num [B])
        (by norm_num [v, z, B]) l hu (R u hu) (by
          dsimp [e]; rw [sin_pi_div_two_sub, cos_pi_div_two_sub]; exact Ae
            (by linarith [Even.pow_nonneg (⟨300, by omega⟩ : Even 600) (sin u)])
            (B0.mpr l.le))
  have M : (∫ u in 0..pi / 2, cos u ^ 38 * sin u) = 1 / 39 := by
   rw [Ah (f := fun t => -(cos t ^ 39 / 39)) (fun u _ => ((((hasDerivAt_pow 39 (cos u)).comp u
    (Ay u)).div_const 39).neg).congr_deriv (by ring))
     A3,
     cos_pi_div_two, cos_zero]; norm_num
  rw [A0, A8 A3 A3, A8 A3 A3, A0, A0, M, A0, A9 A3 A3] at o
  change (Z⁻¹ / B) * ((v ^ 7 * P8 39 + 7 * v ^ 6 * z * (1 / 39)) +
   21 * v ^ 5 * z ^ 2 * (P8 37 - P8 39)) ≤ _ at o
  have h8 : P8 37 = (36 / 37) * ((34 / 35) * P8 33) := by
   have U := j 33; have h2 := j 35; norm_num at U h2; linarith
  have h9 : P8 39 = (38 / 39) * P8 37 := by have U := j 37; norm_num at U; linarith
  have h4 : 1 < (4 * ((v ^ 7 * P8 39 + 7 * v ^ 6 * z * (1 / 39)) +
   21 * v ^ 5 * z ^ 2 * (P8 37 - P8 39))) / (Z * B) := by
   rw [one_lt_div (Zu l (by norm_num : (0 : ℝ) < B)), h9, h8]
   have a1 : (284 / 10 : ℝ) < 4 * (v ^ 7 * ((38 / 39) * ((36 / 37) * (34 / 35))) +
    21 * v ^ 5 * z ^ 2 * ((1 / 39) * ((36 / 37) * (34 / 35)))) := by
    dsimp [v, z]; norm_num
   have a2 : (91 / 100 : ℝ) < 4 * (7 * v ^ 6 * z * (1 / 39)) := by dsimp [v, z]; norm_num
   have k1 : (284 / 10 : ℝ) * P8 33 + 91 / 100 <
    4 * ((v ^ 7 * ((38 / 39) * ((36 / 37) * ((34 / 35) * P8 33))) +
     7 * v ^ 6 * z * (1 / 39)) + 21 * v ^ 5 * z ^ 2 *
     ((36 / 37) * ((34 / 35) * P8 33) - (38 / 39) * ((36 / 37) * ((34 / 35) * P8 33)))) := by
    have := mul_lt_mul_of_pos_right a1 (c 33); linarith
   have k2 : Z * B < (284 / 10 : ℝ) * P8 33 + 91 / 100 := by dsimp [B]; linarith [L, h7]
   exact k2.trans k1
  rw [hm]; change 1 < 2 * ∫ d in 0..pi, G d; rw [hq]
  have he : ∀ A : ℝ, (4 * A) / (Z * B) = 4 * ((Z⁻¹ / B) * A) := fun _ => by
   rw [div_eq_mul_inv, mul_inv]; ring
  rw [he] at h4; linarith
 exact ⟨K, f, X, C, E, D, hf, fun _ => Y5 (Q4 ⟨K, hf⟩).1 H hb⟩
private noncomputable def Y3 (μ C : ℝ) : ℕ → ℝ
  | 0 => 2 * C
  | n + 1 => sqrt (2 * C * Y3 μ C n - μ) / 2
private lemma W8 {I : ℝ → ℝ} {z μ C : ℝ} (e : 0 < z) (i : 0 < μ) (X : 0 < C) (x : I 0 = 0)
 (a : ContinuousOn (deriv I) (Icc 0 z))
 (d : ∀ u ∈ Icc (0 : ℝ) z, Aa I (deriv I u) u)
 (D : ∀ u ∈ Icc (0 : ℝ) z, 0 ≤ deriv I u)
 (h : ∀ u ∈ Icc (0 : ℝ) z, deriv I u ^ 2 + μ * u ^ 2 ≤ 2 * C * I u) :
 4 * μ ≤ C ^ 2 := by
 have p u (hu : u ∈ Icc (0 : ℝ) z) : I u ≤ (2 * C) * u ^ 2 := by
  obtain ⟨r, b, q⟩ := isCompact_Icc.exists_isMaxOn
   (nonempty_Icc.mpr hu.1) (a.mono (Icc_subset_Icc_right hu.2))
  let M : ℝ := deriv I r; have y : 0 ≤ M := D r ⟨b.1, b.2.trans hu.2⟩; have L : I u ≤ M * u := by
   have l : (∫ t in 0..u, deriv I t) = I u := by
    rw [Ah (fun t ht => d t (by rw [uIcc_of_le hu.1] at ht; exact ⟨ht.1, hu.2.trans' ht.2⟩))
      ((a.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1),
      x, ZD]
   have j := A6 hu.1 ((a.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1)
    (Ai) (g := fun _ => M) fun t ht => q ht
   simp only [l, Ad, sub_zero] at j; linarith
  have J : I r ≤ M * u := by
   have l : (∫ t in 0..r, deriv I t) = I r := by
    rw [Ah (fun t ht => d t (by
     rw [uIcc_of_le b.1] at ht; exact ⟨ht.1, ht.2.trans (b.2.trans hu.2)⟩))
     ((a.mono (Icc_subset_Icc_right (b.2.trans hu.2))).intervalIntegrable_of_Icc b.1),
     x, ZD]
   have j := A6 b.1 ((a.mono (Icc_subset_Icc_right
    (b.2.trans hu.2))).intervalIntegrable_of_Icc b.1)
    (Ai) (g := fun _ => M)
    fun t ht => q ⟨ht.1, ht.2.trans b.2⟩
   simp only [l, Ad, sub_zero] at j; nlinarith [b.2]
  have hM2 : M ^ 2 ≤ 2 * C * (M * u) := by
   have := h r ⟨b.1, b.2.trans hu.2⟩; have : 0 ≤ μ * r ^ 2 := by positivity
   dsimp [M] at J ⊢; nlinarith
  have O : M ≤ 2 * C * u := by
   by_cases hM0 : M = 0
   · rw [hM0]; exact Zt (Zt two_pos.le X.le) hu.1
   · exact le_of_mul_le_mul_left (by nlinarith) (Zq y (Ne.symm hM0))
  calc I u ≤ M * u := L
    _ ≤ (2 * C * u) * u := AJ O hu.1
    _ = 2 * C * u ^ 2 := by ring
 have A : ∀ w : ℝ, (∀ u ∈ Icc (0 : ℝ) z, I u ≤ w * u ^ 2) → 0 ≤ 2 * C * w - μ ∧
  ∀ u ∈ Icc (0 : ℝ) z, I u ≤ (sqrt (2 * C * w - μ) / 2) * u ^ 2 := by
  intro w H; have o : 0 ≤ 2 * C * w - μ := by
   have S := h z ⟨e.le, le_rfl⟩; have T := H z ⟨e.le, le_rfl⟩
   have U : (2 * C * w - μ) * z ^ 2 ≥ 0 := by nlinarith [Ag (deriv I z)]
   exact nonneg_of_mul_nonneg_left U (sq_pos_of_pos e)
  refine ⟨o, fun u hu => ?_⟩
  set s : ℝ := sqrt (2 * C * w - μ); have B t (ht : t ∈ Icc (0 : ℝ) u) : deriv I t ≤ s * t := by
   have G : t ∈ Icc (0 : ℝ) z := ⟨ht.1, ht.2.trans hu.2⟩
   have F : deriv I t ^ 2 ≤ (s * t) ^ 2 := by rw [mul_pow, sq_sqrt o]; nlinarith [h t G, H t G]
   exact le_of_sq_le_sq F (Zt (sqrt_nonneg _) ht.1)
  have hP : ∀ t ∈ uIcc (0 : ℝ) u, Aa (fun v => (s / 2) * v ^ 2) (s * t) t :=
    fun t _ => (((hasDerivAt_pow 2 t).const_mul (s / 2)).congr_deriv (by push_cast; ring))
  have j := A6 (f := deriv I) (g := fun t => s * t) hu.1
    ((a.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1)
    (A3) B
  rw [Ah (fun t ht => d t (by rw [uIcc_of_le hu.1] at ht; exact ⟨ht.1, hu.2.trans' ht.2⟩))
        ((a.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1),
      Ah hP (A3),
      x, ZD] at j
  simpa using j
 by_contra hlt
 have K : 0 < μ - C ^ 2 / 4 := (by linarith); let c : ℕ → ℝ := Y3 μ C
 have m : ∀ n : ℕ, (∀ u ∈ Icc (0 : ℝ) z, I u ≤ c n * u ^ 2) ∧
  4 * c n ^ 2 ≤ 4 * (2 * C) ^ 2 - (n : ℝ) * (μ - C ^ 2 / 4) := by
  intro n; induction n with
  | zero => exact ⟨p,
   by simp [c, Y3]⟩
  | succ k ih =>
   obtain ⟨o, E⟩ := A (c k) ih.1; refine ⟨E, ?_⟩
   have F : 4 * c (k + 1) ^ 2 = 2 * C * c k - μ := by
    simp only [c, Y3]; rw [div_pow, sq_sqrt o]; ring
   have R : 2 * C * c k - μ ≤ 4 * c k ^ 2 - (μ - C ^ 2 / 4) := by nlinarith [Ag (2 * c k - C / 2)]
   push_cast; linarith [ih.2]
 obtain ⟨N, hN⟩ := exists_nat_gt (4 * (2 * C) ^ 2 / (μ - C ^ 2 / 4))
 have S := (div_lt_iff₀ K).mp hN; have T := (m N).2; nlinarith [Ag (c N)]
private lemma W4 {g h : ℝ → ℝ} {v : ℝ} (n : 0 < v) (J : A1 g) (z : A1 h) (q : Monotone h)
 (E : h 0 = 0) (G : ∀ u ∈ Icc (0 : ℝ) v, g (h u) = u)
 (p : Monotone g) :
 (∫ y in 0..h v, (v - g y)) ≤ ∫ u in 0..v, h u := by
 have B : ∀ N : ℕ, 0 < N → (∫ y in 0..h v, (v - g y)) ≤
  ∑ j ∈ Al N, (v / (N : ℝ)) * h (((j : ℝ) + 1) * v / (N : ℝ)) := by
  intro N K; have d : (0 : ℝ) < N := Nat.cast_pos.mpr K
  let u : ℕ → ℝ := fun j => (j : ℝ) * v / (N : ℝ)
  have c : ∀ j ≤ N, u j ∈ Icc (0 : ℝ) v := fun j hj =>
   ⟨by positivity, (div_le_iff₀ d).mpr (by have : (j : ℝ) ≤ N := Nat.cast_le.mpr hj; nlinarith)⟩
  have w : ∀ k ≤ N, (∫ y in 0..(h (u k)), (v - g y)) =
   ∑ j ∈ Al k, ∫ y in (h (u j))..(h (u (j + 1))), (v - g y) := by
   intro k; induction k with
   | zero => intro _; simp [u, E]
   | succ m ih =>
    intro hm; rw [sum_range_succ, ← ih (by omega), ← A4 (f := fun y => v - g y) (A3) (A3)]
  have r : u N = v := by dsimp [u]; field_simp [d.ne']
  rw [show h v = h (u N) by rw [r], w N le_rfl]
  have s : ∀ j ∈ Al N, (∫ y in (h (u j))..(h (u (j + 1))), (v - g y)) ≤
   (v - u j) * (h (u (j + 1)) - h (u j)) := fun j hj => by
   have hjl : j < N := mem_range.mp hj; have A : u j ≤ u (j + 1) := by
    dsimp [u]; exact div_le_div_of_nonneg_right (by push_cast; nlinarith [n.le]) d.le
   have R : h (u j) ≤ h (u (j + 1)) := q A
   have := A6 (f := fun y => v - g y) R (A3) Ai (g := fun _ => v - u j) fun y hy => by
    have hgy : u j ≤ g y := by rw [← G (u j) (c j hjl.le)]; exact p hy.1
    linarith
   simp only [Ad] at this; linarith
  refine le_trans (sum_le_sum s) (le_of_eq ?_)
  have L : ∀ k ≤ N, ∑ j ∈ Al k, (v - u j) * (h (u (j + 1)) - h (u j)) = (v - u k) * h (u k) +
   ∑ j ∈ Al k, (v / (N : ℝ)) * h (u (j + 1)) := by
   intro k; induction k with
   | zero => intro _; simp [u, E]
   | succ m ih =>
    intro hm; rw [sum_range_succ, sum_range_succ, ih (by omega)]
    have l : u (m + 1) - u m = v / (N : ℝ) := by dsimp [u]; push_cast; ring
    linarith [show (v - u m) * (h (u (m + 1)) - h (u m)) + (v - u m) * h (u m) =
     (v - u (m + 1)) * h (u (m + 1)) + (u (m + 1) - u m) * h (u (m + 1)) by ring,
     show (u (m + 1) - u m) * h (u (m + 1)) = (v / (N : ℝ)) * h (u (m + 1)) by rw [l]]
  rw [L N le_rfl, r, sub_self, zero_mul, ZF]
  exact sum_congr rfl fun j _ => by dsimp [u]; push_cast; rfl
 refine le_of_forall_pos_le_add fun x T => ?_
 obtain ⟨i, F, H⟩ := uniformContinuousOn_iff.mp ((isCompact_Icc (a := (0 : ℝ))
  (b := v)).uniformContinuousOn_of_continuous (Z6 z)) (x / v)
  (Zc T n)
 obtain ⟨N, K⟩ := exists_nat_gt (v / i)
 have D : 0 < N := Nat.pos_of_ne_zero fun h0 => by simp [h0] at K; linarith [div_pos n F]
 have d : (0 : ℝ) < N := Nat.cast_pos.mpr D
 have U : v / (N : ℝ) < i := (div_lt_iff₀ d).mpr (by rw [mul_comm]; exact (div_lt_iff₀ F).mp K)
 let u : ℕ → ℝ := fun j => (j : ℝ) * v / (N : ℝ)
 have c : ∀ j ≤ N, u j ∈ Icc (0 : ℝ) v := fun j hj =>
  ⟨by positivity, (div_le_iff₀ d).mpr (by have : (j : ℝ) ≤ N := Nat.cast_le.mpr hj; nlinarith)⟩
 have e : ∀ k ≤ N, (∫ t in 0..u k, h t) = ∑ j ∈ Al k, ∫ t in (u j)..(u (j + 1)), h t := by
  intro k; induction k with
  | zero => intro _; simp [u]
  | succ m ih =>
   intro hm; rw [sum_range_succ, ← ih (by omega), A4 (A7 z) (A7 z)]
 have r : u N = v := by dsimp [u]; field_simp [d.ne']
 have o : ∑ j ∈ Al N, (v / (N : ℝ)) * h (((j : ℝ) + 1) * v / (N : ℝ)) ≤
  (∫ t in 0..v, h t) + (N : ℝ) * ((v / (N : ℝ)) * (x / v)) := by
  have S : (∫ t in 0..v, h t) = ∑ j ∈ Al N, ∫ t in (u j)..(u (j + 1)), h t := by
   rw [← r]; exact e N le_rfl
  rw [S, show (N : ℝ) * ((v / (N : ℝ)) * (x / v)) = ∑ _j ∈ Al N, (v / (N : ℝ)) * (x / v) by simp,
    ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hjl : j < N := mem_range.mp hj
  have l : u (j + 1) - u j = v / (N : ℝ) := by dsimp [u]; push_cast; ring
  have A : u j ≤ u (j + 1) := by linarith [Zc n d]
  have O := A6 A Ai (A7 z) (f := fun _ => h (u (j + 1)) - x / v) fun t ht => by
   have X := H (u (j + 1)) (c (j + 1) hjl.succ_le) t
    ⟨le_trans (c j hjl.le).1 ht.1, ht.2.trans (c (j + 1) hjl.succ_le).2⟩
    (by rw [Ar, AA (by linarith [ht.2])]; linarith [ht.1])
   rw [Ar] at X; linarith [(abs_lt.mp X).2]
  simp only [Ad, l] at O
  have M : u (j + 1) = ((j : ℝ) + 1) * v / (N : ℝ) := by dsimp [u]; push_cast; rfl
  rw [← M]; linarith
 have C : (N : ℝ) * ((v / (N : ℝ)) * (x / v)) = x := (by field_simp [d.ne', n.ne']); rw [C] at o
 exact le_trans (B N D) o
private lemma Vn {Θ s : ℝ → ℝ} (c : AX Θ) (H : ∀ i : ℝ, Θ (s i) = i) (G : ∀ x : ℝ, s (Θ x) = x)
 (d : StrictMono s) (C : A1 s)
 {x₀ x₁ : ℝ} (w : Θ x₁ = Θ x₀ + pi)
 {z : ℝ} (l : z ∈ Icc (0 : ℝ) (pi / 2)) :
 let f : ℝ → ℝ := fun x => cauchySineWidth Θ (Θ x); let v : ℝ := Θ x₀
 let k : ℝ → ℝ := fun u => s (v + u) - x₀; let o : ℝ → ℝ := fun u => s (v + pi + u) - x₁
 let D : ℝ := (∫ y in x₀..x₁, cos (Θ y - v)) - ∫ y in x₁..x₀ + 1, cos (Θ y - v)
 f (x₀ + k z) - f x₀ ≤ f x₀ * (cos z - 1) - (1 / 2 : ℝ) * D * sin z +
  (∫ u in 0..z, k u) + (∫ u in 0..z, o u) := by
 intro f v k o D; have h3 : AL Θ := ⟨c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2⟩
 have n : s v = x₀ := G x₀
 have j : s (v + pi) = x₁ := by change s (Θ x₀ + pi) = x₁; rw [← w]; exact G x₁
 have h5 : x₀ < x₁ ∧ x₁ < x₀ + 1 := ⟨by rw [← n, ← j]; exact d (by linarith [A5]),
     by rw [← j, ← G (x₀ + 1), c.2.2.1]; exact d (by linarith [A5])⟩
 rcases Zd l.1 with rfl | h6
 · simp [k, n]
 have q : Θ (x₀ + k z) = v + z := by dsimp [k]; rw [add_sub_cancel, H]
 have A : Θ (x₁ + o z) = v + pi + z := by dsimp [o]; rw [add_sub_cancel, H]
 have E : x₀ ≤ x₀ + k z ∧ x₀ + k z ≤ x₁ :=
  ⟨by simp only [k, add_sub_cancel, ← n]; exact (Zv d) (by linarith),
    by simp only [k, add_sub_cancel, ← j]; exact (Zv d) (by linarith [l.2, pi_pos])⟩
 have F : x₁ ≤ x₁ + o z ∧ x₁ + o z ≤ x₀ + 1 :=
  ⟨by simp only [o, add_sub_cancel, ← j]; exact (Zv d) (by linarith),
    by dsimp [o]; rw [add_sub_cancel, ← G (x₀ + 1), c.2.2.1]
       exact (Zv d) (by linarith [l.2, A5])⟩
 let h : ℝ → ℝ := fun t => |sin (t - (v + z))| - |sin (t - v)|
 have m : A1 h := (AP.comp (As.comp (continuous_id.sub Z4))).sub
  (AP.comp (As.comp (continuous_id.sub Z4)))
 have h0 : Ab h (2 * pi) := fun t => by
  dsimp [h]
  rw [show t + 2 * pi - (v + z) = (t - (v + z)) + 2 * pi by ring,
    show t + 2 * pi - v = (t - v) + 2 * pi by ring,
    ZC, ZC]
 have T : f (x₀ + k z) - f x₀ = (1 / 2 : ℝ) * ∫ y in x₀..x₀ + 1, h (Θ y) := by
  dsimp [f, cauchySineWidth]; rw [q]
  have h7 := V7 h3 m h0 (M := 2) (fun t => le_trans (abs_sub _ _) (by
   have N := Zy (t - (v + z)); have h2 := Zy (t - v)
   have ha1 : |(|sin (t - (v + z))|)| = |sin (t - (v + z))| := abs_abs _
   have ha2 : |(|sin (t - v)|)| = |sin (t - v)| := abs_abs _
   linarith)) x₀
  rw [← mul_sub, ← A9 (f := fun y => |sin (Θ y - (v + z))|) (g := fun y => |sin (Θ y - v)|)
    ((A7 (AP.comp (As.comp (c.1.sub Z4)))))
    ((A7 (AP.comp (As.comp (c.1.sub Z4))))), ← h7]
 let e : ℝ → ℝ := fun y => sin (Θ y - v) * (cos z - 1) - cos (Θ y - v) * sin z
 let p : ℝ → ℝ := fun y => -e y; have h4 : A1 e := ((As.comp (c.1.sub Z4)).mul Z4).sub
  ((AF.comp (c.1.sub Z4)).mul Z4)
 have U : (∫ y in x₀..x₁, h (Θ y)) =
  (∫ y in x₀..x₁, e y) + 2 * ∫ y in x₀..x₀ + k z, sin (z - (Θ y - v)) := by
  have B : ∀ a b, Av (fun y => h (Θ y)) volume a b :=
   fun a b => (m.comp c.1).intervalIntegrable (μ := volume) a b
  have r := fun a b => h4.intervalIntegrable (μ := volume) a b
  rw [← A4 (B x₀ (x₀ + k z)) (B (x₀ + k z) x₁), ← A4 (r x₀ (x₀ + k z)) (r (x₀ + k z) x₁)]
  have ha : (∫ y in x₀..x₀ + k z, h (Θ y)) = (∫ y in x₀..x₀ + k z, e y) +
   2 * ∫ y in x₀..x₀ + k z, sin (z - (Θ y - v)) := by
   rw [← A0, ← A8 (g := fun y => 2 * sin (z - (Θ y - v))) (r _ _)
    ((A7 (continuous_const.mul (As.comp (continuous_const.sub (c.1.sub Z4))))))]
   refine A2 fun y hy => ?_
   rw [uIcc_of_le E.1] at hy; have N : 0 ≤ Θ y - v := Aq.mpr (c.2.1.monotone hy.1)
   have h2 : Θ y - v ≤ z := by linarith [c.2.1.monotone hy.2, q]
   have R : 0 ≤ sin (Θ y - v) := AG N (by linarith [l.2, A5])
   have S : sin (Θ y - (v + z)) ≤ 0 := by
    rw [show Θ y - (v + z) = -(z - (Θ y - v)) by ring, sin_neg]
    exact neg_nonpos.mpr (AG (by linarith [l.1, l.2, A5]) (by linarith [l.1, l.2, A5]))
   dsimp [comp_apply, h, e]
   rw [abs_of_nonpos S, AA R, show Θ y - (v + z) = (Θ y - v) - z by ring,
     show z - (Θ y - v) = -((Θ y - v) - z) by ring, sin_neg, sin_sub]
   ring
  have hb : (∫ y in (x₀ + k z)..x₁, h (Θ y)) = ∫ y in (x₀ + k z)..x₁, e y := by
   refine A2 fun y hy => ?_
   rw [uIcc_of_le E.2] at hy; have N : z ≤ Θ y - v := by linarith [c.2.1.monotone hy.1, q]
   have h2 : Θ y - v ≤ pi := (by linarith [c.2.1.monotone hy.2, w]); dsimp [comp_apply, h, e]
   rw [AA (AG (by linarith) (by linarith)), AA (AG (by linarith) h2),
     show Θ y - (v + z) = (Θ y - v) - z by ring, sin_sub]
   ring
  rw [ha, hb]; ring
 have X : (∫ y in x₁..x₀ + 1, h (Θ y)) = (∫ y in x₁..x₀ + 1, p y) +
  2 * ∫ y in x₁..x₁ + o z, sin (z - (Θ y - (v + pi))) := by
  have B : ∀ a b, Av (fun y => h (Θ y)) volume a b :=
   fun a b => (m.comp c.1).intervalIntegrable a b
  have r : ∀ a b, Av (fun y => -e y) volume a b := fun a b => h4.neg.intervalIntegrable a b
  rw [← A4 (B x₁ (x₁ + o z)) (B (x₁ + o z) (x₀ + 1)), ← A4 (r x₁ (x₁ + o z))
   (r (x₁ + o z) (x₀ + 1))]
  have ha : (∫ y in x₁..x₁ + o z, h (Θ y)) = (∫ y in x₁..x₁ + o z, p y) +
   2 * ∫ y in x₁..x₁ + o z, sin (z - (Θ y - (v + pi))) := by
   rw [← A0, ← A8 (g := fun y => 2 * sin (z - (Θ y - (v + pi)))) (r _ _)
    ((A7 (continuous_const.mul (As.comp (continuous_const.sub (c.1.sub Z4))))))]
   refine A2 fun y hy => ?_
   rw [uIcc_of_le F.1] at hy; have N : 0 ≤ Θ y - (v + pi) := by linarith [c.2.1.monotone hy.1, w]
   have h2 : Θ y - (v + pi) ≤ z := by linarith [c.2.1.monotone hy.2, A]
   have R : sin (Θ y - v) ≤ 0 := by
    rw [show Θ y - v = (Θ y - (v + pi)) + pi by ring, ZB]
    linarith [AG N (by linarith [l.2, A5])]
   have S : 0 ≤ sin (Θ y - (v + z)) := by
    rw [show Θ y - (v + z) = pi - (z - (Θ y - (v + pi))) by ring, sin_pi_sub]
    exact AG (by linarith) (by linarith [l.2, A5])
   dsimp [comp_apply, h, p, e]
   rw [AA S, abs_of_nonpos R, show z - (Θ y - (v + pi)) = pi - (Θ y - (v + z)) by ring,
     sin_pi_sub, show Θ y - (v + z) = (Θ y - v) - z by ring, sin_sub]
   ring
  have hb : (∫ y in (x₁ + o z)..x₀ + 1, h (Θ y)) = ∫ y in (x₁ + o z)..x₀ + 1, p y := by
   refine A2 fun y hy => ?_
   rw [uIcc_of_le F.2] at hy; have N : z ≤ Θ y - (v + pi) := by linarith [c.2.1.monotone hy.1, A]
   have h2 : Θ y - v ≤ 2 * pi := by linarith [c.2.1.monotone hy.2, c.2.2.1 x₀]
   have R : sin (Θ y - v) ≤ 0 := by
    rw [show Θ y - v = (Θ y - (v + pi)) + pi by ring, ZB]
    exact neg_nonpos.mpr (AG (by linarith [l.1, A5]) (by linarith [l.2, A5]))
   have S : sin (Θ y - (v + z)) ≤ 0 := by
    rw [show Θ y - (v + z) = (Θ y - (v + pi) - z) + pi by ring, ZB]
    exact neg_nonpos.mpr (AG (by linarith [l.1, A5]) (by linarith [l.2, A5]))
   dsimp [comp_apply, h, p, e]
   rw [abs_of_nonpos S, abs_of_nonpos R, show Θ y - (v + z) = (Θ y - v) - z by ring, sin_sub]
   ring
  rw [ha, hb]; ring
 have h8 : (∫ y in x₀..x₁, e y) + (∫ y in x₁..x₀ + 1, p y) =
  2 * f x₀ * (cos z - 1) - D * sin z := by
  have K : ∀ a b, Av (fun y => sin (Θ y - v)) volume a b := fun a b =>
  (As.comp (c.1.sub (Z4 (y := v)))).intervalIntegrable a b
  have J : ∀ a b, Av (fun y => cos (Θ y - v)) volume a b := fun a b =>
  (AF.comp (c.1.sub (Z4 (y := v)))).intervalIntegrable a b
  have hc : (∫ y in x₀..x₁, e y) = (∫ y in x₀..x₁, sin (Θ y - v)) * (cos z - 1) -
   (∫ y in x₀..x₁, cos (Θ y - v)) * sin z := by
   dsimp [e]; rw [A9 ((K _ _).mul_const _) ((J _ _).mul_const _), Ac, Ac]
  have hd : (∫ y in x₁..x₀ + 1, p y) = (-(∫ y in x₁..x₀ + 1, sin (Θ y - v))) * (cos z - 1) +
   (∫ y in x₁..x₀ + 1, cos (Θ y - v)) * sin z := by
   dsimp [p]; rw [integral_neg]; dsimp [e]
   rw [A9 ((K _ _).mul_const _) ((J _ _).mul_const _), Ac, Ac]; ring
  have L : (∫ y in x₀..x₁, sin (Θ y - v)) - (∫ y in x₁..x₀ + 1, sin (Θ y - v)) = 2 * f x₀ := by
   have h7 := V7 (g := fun t => |sin (t - v)|) h3 (by fun_prop)
     (fun t => by dsimp only; rw [show t + 2 * pi - v = (t - v) + 2 * pi by ring,
       ZC])
     (fun t => by rw [abs_abs]; exact Zy _) x₀
   have h9 : ∀ a b, Av (fun y => |sin (Θ y - v)|) volume a b := fun a b => (AP.comp (As.comp
    (c.1.sub Z4))).intervalIntegrable a b
   have N : (∫ y in x₀..x₁, |sin (Θ y - v)|) = ∫ y in x₀..x₁, sin (Θ y - v) :=
    A2 fun y hy => by
     rw [uIcc_of_le h5.1.le] at hy
     exact AA (AG (Aq.mpr (c.2.1.monotone hy.1)) (by linarith [c.2.1.monotone hy.2, w]))
   have h2 : (∫ y in x₁..x₀ + 1, |sin (Θ y - v)|) = -(∫ y in x₁..x₀ + 1, sin (Θ y - v)) := by
    rw [← integral_neg]; refine A2 fun y hy => ?_
    rw [uIcc_of_le h5.2.le] at hy; refine abs_of_nonpos ?_
    rw [show Θ y - v = (Θ y - (v + pi)) + pi by ring, ZB]
    exact neg_nonpos.mpr (AG (by linarith [c.2.1.monotone hy.1, w])
        (by linarith [c.2.1.monotone hy.2, c.2.2.1 x₀]))
   dsimp [f, cauchySineWidth]; rw [← h7, ← A4 (h9 x₀ x₁) (h9 x₁ (x₀ + 1)), N, h2]; ring
  rw [hc, hd]; dsimp [D]; linear_combination (cos z - 1) * L
 have he : (∫ y in x₀..x₀ + k z, sin (z - (Θ y - v))) ≤ ∫ u in 0..z, k u := by
  have N : (∫ y in x₀..x₀ + k z, sin (z - (Θ y - v))) ≤ ∫ y in x₀..x₀ + k z, (z - (Θ y - v)) :=
   A6 E.1 ((A7 (As.comp (continuous_const.sub (c.1.sub Z4)))))
    (A7 (continuous_const.sub (c.1.sub Z4)))
    fun y hy => sin_le (by linarith [c.2.1.monotone hy.2, q])
  have O := Af (fun y => z - (Θ y - v)) x₀ (a := 0) (b := k z)
  rw [ZF, add_comm (k z)] at O; refine N.trans ?_; rw [← O]
  exact W4 h6 ((c.1.comp (continuous_id.add Z4)).sub Z4)
   ((C.comp (continuous_const.add continuous_id)).sub Z4)
   (fun a b hab => sub_le_sub_right (Zv d (by linarith)) _)
   (by simp [k, n])
   (fun u _ => by dsimp [k]; rw [AE, H]; ring)
   (fun a b hab => sub_le_sub_right (c.2.1.monotone (by linarith)) _)
 have hf : (∫ y in x₁..x₁ + o z, sin (z - (Θ y - (v + pi)))) ≤ ∫ u in 0..z, o u := by
  have N : (∫ y in x₁..x₁ + o z, sin (z - (Θ y - (v + pi)))) ≤
   ∫ y in x₁..x₁ + o z, (z - (Θ y - (v + pi))) :=
   A6 F.1 ((A7 (As.comp (continuous_const.sub (c.1.sub Z4)))))
    (A7 (continuous_const.sub (c.1.sub Z4)))
    fun y hy => sin_le (by linarith [c.2.1.monotone hy.2, A])
  have O := Af (fun y => z - (Θ y - (v + pi))) x₁ (a := 0) (b := o z)
  rw [ZF, add_comm (o z)] at O; refine N.trans ?_; rw [← O]
  exact W4 h6 ((c.1.comp (continuous_id.add Z4)).sub Z4)
   ((C.comp (continuous_const.add continuous_id)).sub Z4)
   (fun a b hab => sub_le_sub_right (Zv d (by linarith)) _)
   (by simp [o, j])
   (fun u _ => by dsimp [o]; rw [AE, H]; ring)
   (fun a b hab => sub_le_sub_right (c.2.1.monotone (by linarith)) _)
 rw [T, ← A4 (f := fun y => h (Θ y)) ((m.comp c.1).intervalIntegrable x₀ x₁)
  ((m.comp c.1).intervalIntegrable x₁ (x₀ + 1)), U, X]
 linarith
private lemma Wv {Θ s : ℝ → ℝ} (j : AX Θ) (L : ∀ A : ℝ, Θ (s A) = A) (K : ∀ x : ℝ, s (Θ x) = x)
 (o : StrictMono s) (n : A1 s)
 (r : ∀ A : ℝ, s (A + 2 * pi) = s A + 1)
 {x₀ x₁ : ℝ} (C : Θ x₁ = Θ x₀ + pi)
 {k : ℝ} (U : k ∈ Icc (0 : ℝ) (pi / 2)) :
 let f : ℝ → ℝ := fun x => cauchySineWidth Θ (Θ x); let c : ℝ := Θ x₀
 let p : ℝ → ℝ := fun u => x₀ - s (c - u); let F : ℝ → ℝ := fun u => x₁ - s (c + pi - u)
 let D : ℝ := (∫ y in x₀..x₁, cos (Θ y - c)) - ∫ y in x₁..x₀ + 1, cos (Θ y - c)
 f (x₀ - p k) - f x₀ ≤ f x₀ * (cos k - 1) + (1 / 2 : ℝ) * D * sin k +
  (∫ u in 0..k, p u) + (∫ u in 0..k, F u) := by
 intro f c p F D; let d : ℝ → ℝ := fun x => -Θ (-x); let E : ℝ → ℝ := fun A => -s (-A)
 have q (x) : Θ (x - 1) = Θ x - 2 * pi := by have h := j.2.2.1 (x - 1); rw [AE] at h; linarith
 have l (x) : d (x + 1) = d x + 2 * pi := by dsimp [d]; rw [show -(x + 1) = -x - 1 by ring, q]; ring
 have m : ∀ g : ℝ → ℝ, A1 g → (∀ t, g (t + 2 * pi) = g t) → ∀ a,
  (∫ y in a..a + 1, g (Θ y)) = ∫ y in 0..1, g (Θ y) := fun g hg hgp a =>
  P4 (fun y => by dsimp; rw [j.2.2.1, hgp]) (fun u v => (hg.comp j.1).intervalIntegrable u v) a
 have e : ∀ (g : ℝ → ℝ) (a b : ℝ), (∫ y in a..b, g (-y)) = ∫ z in (-b)..-a, g z := fun g a b => by
  have h := AM g 0 (a := a) (b := b); simp only [zero_sub] at h; exact h
 have M : AX d := ⟨(j.1.comp continuous_neg).neg,
  fun a b hab => neg_lt_neg (j.2.1 (neg_lt_neg hab)), l, by
   have w := m cos AF Z8 (-1); rw [neg_add_cancel, j.2.2.2.1] at w
   simp_rw [d, cos_neg]; rw [e (fun z => cos (Θ z)), neg_zero, w], by
   have w := m sin continuous_sin ZC (-1); rw [neg_add_cancel, j.2.2.2.2] at w
   simp_rw [d, sin_neg, integral_neg]
   rw [e (fun z => sin (Θ z)), neg_zero, w, neg_zero]⟩
 have H (x) : cauchySineWidth d (d (-x)) = f x := by
  dsimp [cauchySineWidth, f, d]; have w := e (fun z => |sin (Θ z - Θ x)|) 0 1
  have X := m (fun t => |sin (t - Θ x)|) (by fun_prop)
    (fun t => by rw [show t + 2 * pi - Θ x = t - Θ x + 2 * pi by ring, sin_add_two_pi]) (-1)
  rw [neg_add_cancel] at X; rw [neg_zero, X] at w; rw [← w, neg_neg]
  exact congrArg ((1 / 2 : ℝ) * ·) (A2 fun y _ =>
   show |sin (-Θ (-y) - -Θ x)| = |sin (Θ (-y) - Θ x)| by
    rw [show -Θ (-y) - -Θ x = -(Θ (-y) - Θ x) by ring, sin_neg, abs_neg])
 have B := Vn M (fun A => by dsimp [d, E]; rw [neg_neg, L, neg_neg])
   (fun x => by dsimp [d, E]; rw [neg_neg, K, neg_neg]) (fun a b hab => neg_lt_neg (o (neg_lt_neg
     hab)))
   (n.comp continuous_neg).neg (x₀ := -x₀) (x₁ := 1 - x₁)
   (by dsimp [d]; rw [show -(1 - x₁) = x₁ - 1 by ring, q, C, neg_neg]; ring) U
 have J : (fun u => E (d (-x₀) + u) - -x₀) = p := funext fun u => by
  dsimp [E, d, p, c]; rw [neg_neg, show -(-Θ x₀ + u) = Θ x₀ - u by ring]; ring
 have R : (fun u => E (d (-x₀) + pi + u) - (1 - x₁)) = F := funext fun u => by
  dsimp [E, d, F, c]; rw [neg_neg]; have := r (Θ x₀ - pi - u)
  rw [show Θ x₀ - pi - u + 2 * pi = Θ x₀ + pi - u by ring] at this
  rw [show -(-Θ x₀ + pi + u) = Θ x₀ - pi - u by ring]; linarith
 have O : (∫ y in (-x₀)..1 - x₁, cos (d y - d (-x₀))) -
  (∫ y in (1 - x₁)..-x₀ + 1, cos (d y - d (-x₀))) = -D := by
  have G : ∀ a b, (∫ y in a..b, cos (d y - d (-x₀))) = ∫ z in (-b)..-a, cos (Θ z - c) := fun a b =>
   (A2 fun y _ => by
    dsimp [d, c]; rw [neg_neg, show -Θ (-y) - -Θ x₀ = -(Θ (-y) - Θ x₀) by ring,
      cos_neg]).trans (e (fun z => cos (Θ z - c)) a b)
  rw [G, G, neg_neg, show -(1 - x₁) = x₁ - 1 by ring, show -(-x₀ + 1) = x₀ - 1 by ring]
  have hs : (∫ z in (x₁ - 1)..x₀, cos (Θ z - c)) = ∫ z in x₁..x₀ + 1, cos (Θ z - c) := by
   have h := (Af (fun z => cos (Θ z - c)) (-1) (a := x₁) (b := x₀ + 1)).symm.trans
    (A2 fun z _ => by
     rw [← sub_eq_add_neg, q,
      show Θ z - 2 * pi - c = Θ z - c - 2 * pi by ring, cos_sub_two_pi])
   rwa [← sub_eq_add_neg, add_neg_cancel_right] at h
  have S : (∫ z in (x₀ - 1)..x₁ - 1, cos (Θ z - c)) = ∫ z in x₀..x₁, cos (Θ z - c) := by
   have h := (Af (fun z => cos (Θ z - c)) (-1) (a := x₀) (b := x₁)).symm.trans
    (A2 fun z _ => by
     rw [← sub_eq_add_neg, q,
      show Θ z - 2 * pi - c = Θ z - c - 2 * pi by ring, cos_sub_two_pi])
   rwa [← sub_eq_add_neg, ← sub_eq_add_neg] at h
  rw [hs, S]; dsimp [D]; ring
 have T : cauchySineWidth d (d (-x₀ + p k)) - cauchySineWidth d (d (-x₀)) ≤
  cauchySineWidth d (d (-x₀)) * (cos k - 1) - (1 / 2 : ℝ) * (-D) * sin k +
   (∫ u in 0..k, p u) + ∫ u in 0..k, F u := by
  have N := B; dsimp only at N; rw [congrFun J k, J, R, O] at N; exact N
 rw [show -x₀ + p k = -(x₀ - p k) by ring, H, H] at T; linarith
private lemma W1 {Θ : ℝ → ℝ} (j : AX Θ)
 {x₀ x₁ : ℝ} (n : Θ x₁ = Θ x₀ + pi) {e c : ℝ} (he : 0 < e) (hf : 0 < c)
 (hD : ∀ᶠ x in nhds x₀, cauchySineWidth Θ (Θ x₀) + (1 / 2 : ℝ) * e * (x - x₀) ^ 2 ≤ cauchySineWidth
  Θ (Θ x))
 (hE : ∀ᶠ x in nhds x₁,
  cauchySineWidth Θ (Θ x₁) + (1 / 2 : ℝ) * c * (x - x₁) ^ 2 ≤ cauchySineWidth Θ (Θ x)) :
 2 ≤ (cauchySineWidth Θ (Θ x₀) * e)⁻¹.sqrt + (cauchySineWidth Θ (Θ x₁) * c)⁻¹.sqrt := by
 let f : ℝ → ℝ := fun x => cauchySineWidth Θ (Θ x)
 have hw : AL Θ := ⟨j.2.1, j.2.2.1, j.2.2.2.1, j.2.2.2.2⟩
 have N : ∀ θ : ℝ, cauchySineWidth Θ (θ + pi) = cauchySineWidth Θ θ := fun θ => by
  unfold cauchySineWidth; congr 1
  exact A2 fun y _ => by rw [show Θ y - (θ + pi) = (Θ y - θ) - pi by ring, sin_sub_pi, abs_neg]
 have o : f x₁ = f x₀ := (by simp only [f, n, N]); have b : 0 < f x₀ := by
  have := Po hw; rw [show f x₀ = cauchySineWidth Θ (Θ x₀) from rfl, ← this.2.2.2.2.1 (Θ x₀)]
  exact Pw this.1.1 this.1.2.2.1 (Θ x₀)
 have hL := Qk j.1 j.2.1 j.2.2.1 Z0 Au; let s : ℝ → ℝ := surjInv (Q3 j.1 j.2.2.1 Z0 Au)
 rcases hL with ⟨hs_r, hs_l, hs_mono, hs_cont, hs_per⟩
 set z : ℝ := Θ x₀; have h : s z = x₀ := hs_l x₀
 have d : s (z + pi) = x₁ := by change s (Θ x₀ + pi) = x₁; rw [← n]; exact hs_l x₁
 have hM : x₀ < x₁ ∧ x₁ < x₀ + 1 := by
  refine ⟨?_, ?_⟩
  · rw [← h, ← d]; exact hs_mono (by linarith [A5])
  · rw [← d, ← hs_l (x₀ + 1), j.2.2.1]; exact hs_mono (by linarith [A5])
 let l : ℝ → ℝ := fun u => s (z + u) - x₀; let k : ℝ → ℝ := fun u => x₀ - s (z - u)
 let M : ℝ → ℝ := fun u => s (z + pi + u) - x₁; let L : ℝ → ℝ := fun u => x₁ - s (z + pi - u)
 let D : ℝ := (∫ y in x₀..x₁, cos (Θ y - z)) - ∫ y in x₁..x₀ + 1, cos (Θ y - z); have _ := hM
 have T : ∀ δ ∈ Icc (0 : ℝ) (pi / 2), f (x₀ + l δ) - f x₀ ≤ f x₀ * (cos δ - 1) - (1 / 2 : ℝ) * D *
  sin δ +
   (∫ u in 0..δ, l u) + (∫ u in 0..δ, M u) := fun δ hz =>
  Vn j hs_r hs_l hs_mono hs_cont n hz
 have R : ∀ δ ∈ Icc (0 : ℝ) (pi / 2), f (x₀ - k δ) - f x₀ ≤ f x₀ * (cos δ - 1) + (1 / 2 : ℝ) * D *
  sin δ +
   (∫ u in 0..δ, k u) + (∫ u in 0..δ, L u) := fun δ hz =>
  Wv j hs_r hs_l hs_mono hs_cont hs_per n hz
 obtain ⟨w, hF, h5⟩ := Metric.eventually_nhds_iff.mp hD; obtain ⟨A, hG, h6⟩ :=
  Metric.eventually_nhds_iff.mp hE
 have K : ∀ p ∈ Ioo 0 1, 4 * ((1 - p) * f x₀) ≤ (e⁻¹.sqrt + c⁻¹.sqrt) ^ 2 := by
  intro p h9; obtain ⟨hh, h7, H⟩ := Metric.continuousAt_iff.mp (Z3 hs_cont (x := z)) w hF
  obtain ⟨hi, h8, J⟩ := Metric.continuousAt_iff.mp (Z3 hs_cont (x := z + pi)) A hG
  let O : ℝ := min (min (pi / 2) (sqrt (12 * p))) (min (hh / 2) (hi / 2))
  have hr : 0 < O := lt_min (lt_min (by positivity) (sqrt_pos.mpr (by linarith [h9.1])))
    (lt_min (Zg h7) (Zg h8))
  have hk u (hu : u ∈ Icc (0 : ℝ) O) : (1 - p) * u ^ 2 ≤ 2 * (1 - cos u) := by
   have h1 : 1 - cos u = 2 * sin (u / 2) ^ 2 := by
    have h0 := cos_two_mul (u / 2); rw [show 2 * (u / 2) = u by ring] at h0
    linarith [Zz (u / 2)]
   have h2 : u / 2 - (u / 2) ^ 3 / 6 ≤ sin (u / 2) := by
    rcases Zd hu.1 with rfl | hup
    · simp
    · exact (sin_gt_sub_cube (Zg hup)).le
   have hu2 : u ^ 2 ≤ 12 * p := by
    have hx : u ≤ sqrt (12 * p) := hu.2.trans (le_trans (Ap _ _) (At _ _))
    calc u ^ 2 ≤ sqrt (12 * p) ^ 2 := sq_le_sq' (by linarith [hu.1]) hx
      _ = 12 * p := sq_sqrt (by linarith [h9.1])
   have h3 : 0 ≤ u / 2 - (u / 2) ^ 3 / 6 := by
    have : (u / 2) ^ 2 ≤ 3 := (by nlinarith [h9.2]); nlinarith [hu.1]
   have h4 : 4 * (u / 2 - (u / 2) ^ 3 / 6) ^ 2 ≥ (1 - p) * u ^ 2 := by
    have : 4 * (u / 2 - (u / 2) ^ 3 / 6) ^ 2 - (1 - p) * u ^ 2 =
     u ^ 2 * (p - u ^ 2 / 12 + u ^ 4 / 576) := by ring
    nlinarith [Ag u, Ag (u ^ 2)]
   rw [h1]; nlinarith [Ag (sin (u / 2))]
  let S : ℝ → ℝ := fun u => (f (x₀ + l u) - f x₀) + (f (x₀ - k u) - f x₀); have B : A1 f := by
   have hb := Po hw
   have : f = fun x => widthFun (Aj fun θ => inner ℝ (P6 Θ (P0 Θ θ)) (unitNormal θ)) (Θ x) :=
    funext fun x => (hb.2.2.2.2.1 (Θ x)).symm
   rw [this]; have hK := Qg hb.1.1 (hb.1.2.2.1.mono AI)
   exact (hK.add (hK.comp (continuous_id.add Z4))).comp j.1
  have hj : A1 S := ((B.comp (continuous_const.add
   ((hs_cont.comp (continuous_const.add continuous_id)).sub Z4))).sub
   Z4).add
   ((B.comp (continuous_const.sub
    (continuous_const.sub (hs_cont.comp (continuous_const.sub continuous_id))))).sub
    Z4)
  let C : ℝ := e⁻¹.sqrt + c⁻¹.sqrt; have hC : 0 < C := by positivity
  have E : ∀ u ∈ Icc (0 : ℝ) O,
   l u + M u + k u + L u ≤ 2 * C * sqrt (S u) ∧ 0 ≤ S u := fun u hu => by
   have F : u < hh := lt_of_le_of_lt hu.2
    (lt_of_le_of_lt (le_trans (At _ _) (Ap _ _)) (half_lt_self h7))
   have G : u < hi := lt_of_le_of_lt hu.2
    (lt_of_le_of_lt (le_trans (At _ _) (At _ _)) (half_lt_self h8))
   have hI : (1 / 2 : ℝ) * e * l u ^ 2 ≤ f (x₀ + l u) - f x₀ := by
    have hd : dist (s (z + u)) x₀ < w := by rw [← h]; exact H (by rwa [Ar, AO, AA hu.1])
    have hq := h5 (show dist (x₀ + l u) x₀ < w by simpa only [l, add_sub_cancel] using hd)
    rw [AO] at hq; linarith
   have hH : (1 / 2 : ℝ) * e * k u ^ 2 ≤ f (x₀ - k u) - f x₀ := by
    have hd : dist (s (z - u)) x₀ < w := by
     rw [← h]; exact H (by rw [Ar, sub_sub_cancel_left, abs_neg, AA hu.1]; exact F)
    have hq := h5 (show dist (x₀ - k u) x₀ < w by simpa only [k, sub_sub_cancel] using hd)
    rw [show x₀ - k u - x₀ = -k u by ring, neg_sq] at hq; linarith
   have hB : (1 / 2 : ℝ) * c * M u ^ 2 ≤ f (x₀ + l u) - f x₀ := by
    have hd : dist (s (z + pi + u)) x₁ < A := by rw [← d]; exact J (by rwa [Ar, AO, AA hu.1])
    have hq := h6 (show dist (x₁ + M u) x₁ < A by simpa only [M, add_sub_cancel] using hd)
    have hc : f (x₁ + M u) = f (x₀ + l u) := by
     dsimp [f, M, l]; rw [add_sub_cancel, add_sub_cancel, hs_r, hs_r,
      show z + pi + u = (z + u) + pi by ring, N]
    have hy : f x₁ + (1 / 2 : ℝ) * c * (x₁ + M u - x₁) ^ 2 ≤ f (x₁ + M u) := hq
    rw [hc, o, AO] at hy; linarith
   have hA : (1 / 2 : ℝ) * c * L u ^ 2 ≤ f (x₀ - k u) - f x₀ := by
    have hd : dist (s (z + pi - u)) x₁ < A := by
     rw [← d]; exact J (by rw [Ar, sub_sub_cancel_left, abs_neg, AA hu.1]; exact G)
    have hq := h6 (show dist (x₁ - L u) x₁ < A by simpa only [L, sub_sub_cancel] using hd)
    have hc : f (x₁ - L u) = f (x₀ - k u) := by
     dsimp [f, L, k]; rw [sub_sub_cancel, sub_sub_cancel, hs_r, hs_r,
      show z + pi - u = (z - u) + pi by ring, N]
    have hy : f x₁ + (1 / 2 : ℝ) * c * (x₁ - L u - x₁) ^ 2 ≤ f (x₁ - L u) := hq
    rw [hc, o, show x₁ - L u - x₁ = -L u by ring, neg_sq] at hy; linarith
   set r : ℝ := f (x₀ + l u) - f x₀; set q : ℝ := f (x₀ - k u) - f x₀
   have hU : 0 ≤ r := le_trans (by positivity) hI
   have hT : 0 ≤ q := le_trans (by positivity) hH
   have m : ∀ {v a Δ : ℝ}, 0 < a → 0 ≤ v → (1 / 2 : ℝ) * a * v ^ 2 ≤ Δ →
    v ≤ a⁻¹.sqrt * sqrt (2 * Δ) := fun {v a Δ} ha hv hx => by
    have a1 : 0 ≤ Δ := le_trans (by positivity) hx
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_sqrt (B0.mpr ha.le), sq_sqrt (by positivity), le_inv_mul_iff₀ ha]
    linarith
   have h1 := m he (by simp only [l, ← h, Aq]
                       exact (Zv hs_mono) (by linarith [hu.1])) hI
   have h2 := m hf (by simp only [M, ← d, Aq]
                       exact (Zv hs_mono) (by linarith [hu.1])) hB
   have h3 := m he (by simp only [k, ← h, Aq]
                       exact (Zv hs_mono) (by linarith [hu.1])) hH
   have h4 := m hf (by simp only [L, ← d, Aq]
                       exact (Zv hs_mono) (by linarith [hu.1])) hA
   have hO : sqrt (2 * r) + sqrt (2 * q) ≤ 2 * sqrt (r + q) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hQ : (2 * sqrt (r + q)) ^ 2 - (sqrt (2 * r) + sqrt (2 * q)) ^ 2 =
     (sqrt (2 * r) - sqrt (2 * q)) ^ 2 := by
     rw [mul_pow, sq_sqrt (by linarith), add_sq, sub_sq,
       sq_sqrt (by linarith), sq_sqrt (by linarith)]; ring
    nlinarith [Ag (sqrt (2 * r) - sqrt (2 * q))]
   refine ⟨?_, by dsimp [S]; linarith⟩
   calc l u + M u + k u + L u
       ≤ C * (sqrt (2 * r) + sqrt (2 * q)) := by dsimp [C]; linarith
     _ ≤ C * (2 * sqrt (S u)) := Ae hO hC.le
     _ = 2 * C * sqrt (S u) := by ring
  let gS : ℝ → ℝ := fun u => sqrt (S u); have i : A1 gS := continuous_sqrt.comp hj
  let I : ℝ → ℝ := fun u => ∫ t in 0..u, gS t; have X (u : ℝ) : Aa I (gS u) u := AD (A7 i)
   (i.stronglyMeasurableAtFilter _ _) (Z3 i)
  have ho : deriv I = gS := funext fun u => (X u).deriv
  refine W8 hr (Zu (by linarith [h9.2]) b) hC integral_same
    (ho ▸ (Z6 i)) (fun u _ => by rw [ho]; exact X u)
    (fun u _ => by rw [ho]; exact sqrt_nonneg _) (fun u hu => ?_)
  have hg : u ∈ Icc (0 : ℝ) (pi / 2) := ⟨hu.1, hu.2.trans (le_trans (Ap _ _) (Ap _ _))⟩
  have hS := add_le_add (T u hg) (R u hg); have hN : (∫ t in 0..u, l t) + (∫ t in 0..u, M t) +
   (∫ t in 0..u, k t) + (∫ t in 0..u, L t) ≤ 2 * C * I u := by
   have hn : A1 l := (hs_cont.comp (continuous_const.add continuous_id)).sub Z4
   have U : A1 M := (hs_cont.comp (continuous_const.add continuous_id)).sub Z4
   have hl : A1 k := continuous_const.sub (hs_cont.comp (continuous_const.sub continuous_id))
   have hs : A1 L := continuous_const.sub (hs_cont.comp (continuous_const.sub continuous_id))
   rw [← A8 (f := l) (g := M) (A7 hn) (A7 U),
    ← A8 (f := fun t => l t + M t) (g := k) ((A7 (hn.add U))) (A7 hl),
    ← A8 (f := fun t => (l t + M t) + k t) (g := L) ((A7 ((hn.add U).add hl))) (A7 hs),
    ← A0]
   exact A6 hu.1 ((A7 (((hn.add U).add hl).add hs))) (A3)
    fun t ht => (E t ⟨ht.1, ht.2.trans hu.2⟩).1
  rw [ho]; dsimp [gS]; rw [sq_sqrt (E u hu).2]; have hl := Ae (hk u hu) b.le
  change S u + (1 - p) * f x₀ * u ^ 2 ≤ 2 * C * I u; dsimp [S]; linarith
 have hQ : 4 * f x₀ ≤ (e⁻¹.sqrt + c⁻¹.sqrt) ^ 2 := by
  refine le_of_forall_pos_lt_add fun η a0 => ?_
  let p : ℝ := min (1 / 2) (η / (8 * f x₀)); have h9 : p ∈ Ioo 0 1 :=
   ⟨lt_min (by norm_num) (by positivity), lt_of_le_of_lt (Ap _ _) (by norm_num)⟩
  have h1 := K p h9; have h2 : 4 * f x₀ * p ≤ η / 2 := by
   have : p ≤ η / (8 * f x₀) := At _ _; have k := Ae this (by positivity : 0 ≤ 4 * f x₀)
   have hJ : 4 * f x₀ * (η / (8 * f x₀)) = η / 2 := by field_simp [b.ne']; ring
   linarith
  linarith
 have hP : 2 * sqrt (f x₀) ≤ e⁻¹.sqrt + c⁻¹.sqrt := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, sq_sqrt b.le, show (2 : ℝ) ^ 2 = 4 by norm_num]
 have hR := (le_div_iff₀ (sqrt_pos.mpr b)).mpr hP
 have hJ : (e⁻¹.sqrt + c⁻¹.sqrt) / sqrt (f x₀) = (f x₀ * e)⁻¹.sqrt + (f x₁ * c)⁻¹.sqrt := by
  rw [o, add_div, mul_inv, mul_inv, sqrt_mul (B0.mpr b.le), sqrt_mul (B0.mpr b.le),
   sqrt_inv (f x₀)]; ring
 rwa [← hJ]
private lemma Vm {f : ℝ → ℝ} {x₀ d : ℝ} (hmin : IsLocalMin f x₀) (k : ∀ᶠ x in nhds x₀,
 DifferentiableAt ℝ f x)
 (B : Aa (deriv f) d x₀) (J : 0 < d) {z : ℝ} (H : 0 < z) (p : z < 1) :
 ∀ᶠ x in nhds x₀, f x₀ + (1 / 2 : ℝ) * ((1 - z) * d) * (x - x₀) ^ 2 ≤ f x := by
 have _ := p; have o : deriv f x₀ = 0 := hmin.deriv_eq_zero
 obtain ⟨q, l, C⟩ := Metric.eventually_nhds_iff.mp k; obtain ⟨s, m, G⟩ :=
  tendsto_nhdsWithin_nhds.mp
  (hasDerivAt_iff_tendsto_slope.mp B) (z * d) (Zu H J)
 let r : ℝ := min q s; refine Metric.eventually_nhds_iff.mpr ⟨r, lt_min l m, fun x hx => ?_⟩
 by_cases hxeq : x = x₀
 · subst hxeq; simp
 have b : ∀ y : ℝ, dist y x₀ < r → y ≠ x₀ → (1 - z) * d ≤ deriv f y / (y - x₀) := by
  intro y L F; have w : dist (slope (deriv f) x₀ y) d < z * d := G F (L.trans_le (At _ _))
  rw [slope_def_field, o, ZD, Ar] at w; linarith [(abs_lt.mp w).1]
 let g : ℝ → ℝ := fun t => f t - f x₀ - (1 / 2 : ℝ) * ((1 - z) * d) * (t - x₀) ^ 2
 have h : ∀ t : ℝ, dist t x₀ < r → Aa g (deriv f t - ((1 - z) * d) * (t - x₀)) t := fun t ht => by
  have D := (C (ht.trans_le (Ap _ _))).hasDerivAt
  have K : Aa (fun u => (1 / 2 : ℝ) * ((1 - z) * d) * (u - x₀) ^ 2)
   (((1 - z) * d) * (t - x₀)) t := by
   have w : Aa (fun u => (u - x₀) ^ 2) (2 * (t - x₀)) t :=
     (((Aw t).sub_const x₀).pow 2).congr_deriv (by dsimp [id]; ring)
   exact (w.const_mul ((1 / 2 : ℝ) * ((1 - z) * d))).congr_deriv (by ring)
  exact (D.sub_const (f x₀)).sub K
 have n : g x₀ = 0 := (by simp [g]); suffices 0 ≤ g x by dsimp [g] at this; linarith
 rcases lt_or_gt_of_ne hxeq with hlt | hgt
 · obtain ⟨c, e, a⟩ := exists_hasDerivAt_eq_slope g
     (fun t => deriv f t - ((1 - z) * d) * (t - x₀)) hlt
     (fun t ht => (h t (by
       rw [Ar] at hx ⊢; rw [abs_lt] at hx ⊢
       exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)).continuousAt.continuousWithinAt)
     (fun t ht => h t (by
       rw [Ar, abs_lt] at hx ⊢
       exact ⟨by linarith [ht.1], by linarith [ht.2]⟩))
   have v : dist c x₀ < r := by
     rw [Ar, abs_lt] at hx ⊢; exact ⟨by linarith [e.1], by linarith [e.2]⟩
   have j := b c v e.2.ne; have A : c - x₀ < 0 := by linarith [e.2]
   have N : deriv f c ≤ ((1 - z) * d) * (c - x₀) := (le_div_iff_of_neg A).mp j
   rw [n, zero_sub, eq_div_iff (Ao.mpr hlt).ne'] at a
   have E : g x = (x₀ - x) * -(deriv f c - ((1 - z) * d) * (c - x₀)) := by linarith [a]
   rw [E]; nlinarith
 · obtain ⟨c, e, a⟩ := exists_hasDerivAt_eq_slope g
     (fun t => deriv f t - ((1 - z) * d) * (t - x₀)) hgt
     (fun t ht => (h t (by
       rw [Ar, abs_lt] at hx ⊢
       exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)).continuousAt.continuousWithinAt)
     (fun t ht => h t (by
       rw [Ar, abs_lt] at hx ⊢
       exact ⟨by linarith [ht.1], by linarith [ht.2]⟩))
   have v : dist c x₀ < r := by
     rw [Ar, abs_lt] at hx ⊢; exact ⟨by linarith [e.1], by linarith [e.2]⟩
   have j := b c v e.1.ne'
   have M : ((1 - z) * d) * (c - x₀) ≤ deriv f c := (le_div_iff₀ (Ao.mpr e.1)).mp j
   rw [n, ZD, eq_div_iff (Ao.mpr hgt).ne'] at a; nlinarith [Ao.mpr hgt]
private lemma Wx {a c : ℝ} (hs : 3 * |a| + 8 * |c| < 1 / (2 * pi))
 {Θ : ℝ → ℝ} (j : ContDiff ℝ (⊤ : ℕ∞) Θ)
 (l : ∀ x, Qt a 0 c (Θ x) = x) {x : ℝ} (hs0 : sin (2 * Θ x) = 0) :
 let f := fun t => 1 / pi + 2 * a * cos (2 * Θ t)
 deriv (deriv f) x = (-8 * a * cos (2 * Θ x)) / Qp a 0 c (Θ x) ^ 2 := by
 intro f; let e := Qp a 0 c; have i (m) : 0 < e m := by
  dsimp [e, Qp]; have b1 : a * cos (2 * m) ≤ |a| := (le_abs_self _).trans
   (by rw [abs_mul]; exact mul_le_of_le_one_right (Z1 _) (Real.abs_cos_le_one _))
  have b2 : c * sin (3 * m) ≤ |c| := (le_abs_self _).trans
   (by rw [abs_mul]; exact mul_le_of_le_one_right (Z1 _) (Real.abs_sin_le_one _))
  linarith
 have hSd := (V1 (a₂ := a) (b₃ := 0) (c₃ := c) (by simpa using
   hs)).2.2.2.2.2.2.1
 have k (t) : HasDerivAt Θ (e (Θ t))⁻¹ t := by
  have hd := ((Za j (by norm_num)) t).hasDerivAt
  have hc := ((hSd (Θ t)).comp t hd).deriv; have hci : deriv (Qt a 0 c ∘ Θ) t = 1 := by
   rw [show (Qt a 0 c ∘ Θ) = id from funext l]; exact deriv_id t
  rw [hci] at hc; rwa [show deriv Θ t = (e (Θ t))⁻¹ from eq_inv_of_mul_eq_one_right hc.symm] at hd
 have hdf : deriv f = fun t => (-4 * a * sin (2 * Θ t)) * (e (Θ t))⁻¹ := funext fun t =>
  (((hasDerivAt_const t (1 / pi)).add (((Real.hasDerivAt_cos (2 * Θ t)).comp t
   ((k t).const_mul 2)).const_mul (2 * a))).congr_deriv (by ring)).deriv
 have hg1 : HasDerivAt (fun t => -4 * a * sin (2 * Θ t)) (-8 * a * cos (2 * Θ x) * (e (Θ x))⁻¹) x :=
  (((Real.hasDerivAt_sin (2 * Θ x)).comp x ((k x).const_mul 2)).const_mul
   (-4 * a)).congr_deriv (by ring)
 have hg2 : DifferentiableAt ℝ (fun t => (e (Θ t))⁻¹) x :=
  (((by unfold e Qp; fun_prop : ContDiff ℝ (⊤ : ℕ∞) e).comp j).differentiable
    (by simp) x).inv (i _).ne'
 have hp2 := (i (Θ x)).ne'
 rw [hdf]; exact ((hg1.mul (Zf hg2)).deriv).trans (by
  rw [hs0]; dsimp only [e] at hp2 ⊢; field_simp [hp2]; ring)
/-- Sharp antipodal trough-curvature inequality, asymmetric equality family, and
unbounded peak curvature:
(1) for every smooth strictly convex unit-perimeter rolling width function `f` and
every local minimum `x_0` of `f`, there exists an antipodal rolling abscissa
`x_1 in (x_0, x_0 + 1)` (also a local minimum with `f x_1 = f x_0`, equal to `tau x_0`
in the `C^2_+` case) such that whenever `f` is differentiable near `x_0, x_1` and
twice differentiable at `x_0, x_1` with `f''(x_0) > 0` and `f''(x_1) > 0`, one has
`(f(x_0) f''(x_0))^{-1/2} + (f(x_1) f''(x_1))^{-1/2} >= 2` and
`min (f(x_0) f''(x_0)) (f(x_1) f''(x_1)) <= 1`;
(2) for every `b` with `|b| < 1 / 20`, the smooth `C^2_+` unit-perimeter body with
support function `h_b(theta) = (1 / (2 * pi)) * (1 + (1 / 5) * cos(2 * theta) + b * sin(3 * theta))`
achieves exact equality `= 2` at its global minimum pair with individual products
`1 / (1 + 5 * b)^2` and `1 / (1 - 5 * b)^2`;
(3) for every `M : R`, there exists a smooth `C^2_+` rolling width `f` whose global
maximum `x_max` satisfies `f(x_max) * f''(x_max) < -M`. -/
theorem rollingWidth_antipodal_trough_inequality :
    (∀ (f : ℝ → ℝ), IsRollingWidthFunction f → ∀ x₀ : ℝ, IsLocalMin f x₀ →
      ∃ x₁ ∈ Set.Ioo x₀ (x₀ + 1), f x₁ = f x₀ ∧ IsLocalMin f x₁ ∧
        ((∀ᶠ x in nhds x₀, DifferentiableAt ℝ f x) →
         (∀ᶠ x in nhds x₁, DifferentiableAt ℝ f x) →
         DifferentiableAt ℝ (deriv f) x₀ → DifferentiableAt ℝ (deriv f) x₁ →
         0 < deriv (deriv f) x₀ → 0 < deriv (deriv f) x₁ →
         2 ≤ (f x₀ * deriv (deriv f) x₀)⁻¹.sqrt + (f x₁ * deriv (deriv f) x₁)⁻¹.sqrt ∧
           min (f x₀ * deriv (deriv f) x₀) (f x₁ * deriv (deriv f) x₁) ≤ 1)) ∧
    (∀ b : ℝ, |b| < 1 / 20 →
      ∃ (K : Set Plane) (f : ℝ → ℝ) (x₀ x₁ : ℝ),
        IsC2PlusBody K ∧ IsRollingWidthOf K f ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧
          x₁ ∈ Set.Ioo x₀ (x₀ + 1) ∧ (∀ x : ℝ, f x₀ ≤ f x) ∧ f x₁ = f x₀ ∧
          f x₀ * deriv (deriv f) x₀ = 1 / (1 + 5 * b) ^ 2 ∧
          f x₁ * deriv (deriv f) x₁ = 1 / (1 - 5 * b) ^ 2 ∧
          (f x₀ * deriv (deriv f) x₀)⁻¹.sqrt + (f x₁ * deriv (deriv f) x₁)⁻¹.sqrt = 2) ∧
    (∀ M : ℝ, ∃ (K : Set Plane) (f : ℝ → ℝ) (xm : ℝ),
      IsC2PlusBody K ∧ IsRollingWidthOf K f ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧
        (∀ x : ℝ, f x ≤ f xm) ∧ f xm * deriv (deriv f) xm < -M) := by
 refine ⟨fun f hrf x₀ m => ?_, fun b hb => ?_, fun M => ?_⟩
 · obtain ⟨Θ, v, d⟩ := (isRollingWidthFunction_iff_cauchySine f).mp hrf
   obtain ⟨R, F, O, hm, _⟩ := Qk v.1 v.2.1 v.2.2.1 Z0 Au
   set s := surjInv (Q3 v.1 v.2.2.1 zero_lt_one Au)
   let x₁ := s (Θ x₀ + pi); have h : Θ x₁ = Θ x₀ + pi := R _
   have hk : ∀ i, cauchySineWidth Θ (i + pi) = cauchySineWidth Θ i := fun i =>
    congrArg ((1 / 2 : ℝ) * ·) (A2 fun y _ => by
     rw [show Θ y - (i + pi) = Θ y - i - pi by ring, sin_sub_pi, abs_neg])
   have e : f x₁ = f x₀ := (by rw [d, d, h, hk]); have o : IsLocalMin f x₁ := by
    let g := fun x => s (Θ x - pi); have hf : g x₁ = x₀ := by simp [g, h, F]
    filter_upwards [(hm.comp (v.1.sub Z4)).continuousAt.preimage_mem_nhds
     (hf.symm ▸ m)] with x (hx : f (g x₁) ≤ f (g x))
    rwa [hf, ← e, d (g x), R, ← hk, AE, ← d x] at hx
   refine ⟨x₁, ⟨F x₀ ▸ O (by linarith [A5]),
     (F (x₀ + 1) ▸ (v.2.2.1 x₀).symm ▸ O (by linarith [A5]))⟩,
     e, o, fun h7 h8 L N p q => ?_⟩
   have hl : ∀ n : ℕ, 2 ≤ ((1 - 1 / ((n : ℝ) + 2)) * (f x₀ * deriv (deriv f) x₀))⁻¹.sqrt +
    ((1 - 1 / ((n : ℝ) + 2)) * (f x₁ * deriv (deriv f) x₁))⁻¹.sqrt := fun n => by
    have l : (0 : ℝ) < 1 / (n + 2) := by positivity
    have T : (1 : ℝ) / (n + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have G := Vm m h7 (Zf L) p l T; have H := Vm o h8 (Zf N) q l T
    have h5 : f = fun x => cauchySineWidth Θ (Θ x) := funext d
    have p0 : 0 < deriv (deriv (fun x => cauchySineWidth Θ (Θ x))) x₀ := h5 ▸ p
    have p1 : 0 < deriv (deriv (fun x => cauchySineWidth Θ (Θ x))) x₁ := h5 ▸ q; rw [h5] at G H ⊢
    simpa [mul_left_comm] using W1 v h (mul_pos (by linarith) p0) (mul_pos (by linarith) p1) G H
   have hB := Po (Θ := Θ) ⟨v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2⟩
   have B : 0 < f x₀ := by rw [d, ← hB.2.2.2.2.1]; exact Pw hB.1.1 hB.1.2.2.1 _
   have ht : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (nhds 1) := by
    simpa [one_div] using tendsto_const_nhds.sub
     (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (2 : ℝ)
      tendsto_natCast_atTop_atTop))
   have hj : ∀ c > (0 : ℝ), Tendsto (fun n : ℕ => ((1 - 1 / ((n : ℝ) + 2)) * c)⁻¹.sqrt)
    atTop (nhds c⁻¹.sqrt) := fun c hc =>
    continuous_sqrt.continuousAt.tendsto.comp
     (((by simpa using ht.mul_const c : Tendsto _ _ (nhds c))).inv₀ hc.ne')
   have hn := ge_of_tendsto ((hj _ (Zu B p)).add (hj _ (Zu (e ▸ B) q))) (Eventually.of_forall hl)
   refine ⟨hn, by_contra fun hg => ?_⟩
   have s1 : (f x₀ * deriv (deriv f) x₀)⁻¹.sqrt < 1 := (sqrt_lt' Z0).mpr
    (by simpa using inv_lt_one_of_one_lt₀ ((not_le.mp hg).trans_le (Ap _ _)))
   have s2 : (f x₁ * deriv (deriv f) x₁)⁻¹.sqrt < 1 := (sqrt_lt' Z0).mpr
    (by simpa using inv_lt_one_of_one_lt₀ ((not_le.mp hg).trans_le (At _ _)))
   linarith
 · let t := 1 / (2 * pi); have z : 0 < t := by positivity
   have hs : 3 * |(1 / 5 : ℝ) * t| + 8 * |b * t| < 1 / (2 * pi) := by
     simp only [abs_mul, An z, show |(1 / 5 : ℝ)| = 1 / 5 by norm_num]
     change 3 * (1 / 5 * t) + 8 * (|b| * t) < t; nlinarith
   obtain ⟨_, C, _, _, _, _, _, h9, _, _, Θ, ho, A, k, w, r, h6⟩ :=
     V1 (a₂ := (1 / 5) * t) (b₃ := 0) (c₃ := b * t) (by simpa using hs)
   let S := Qt ((1 / 5) * t) 0 (b * t); let x₀ := S (pi / 2); let x₁ := S (3 * pi / 2)
   have j : Θ x₀ = pi / 2 := w _; have U : Θ x₁ = 3 * pi / 2 := w _
   have hu : x₁ ∈ Ioo x₀ (x₀ + 1) := ⟨h9 (by linarith [A5]), by
     have he : x₀ + 1 = S (pi / 2 + 2 * pi) := by rw [← j, ← ho.2.2.1]; exact (k (x₀ + 1)).symm
     rw [he]; exact h9 (by linarith [A5])⟩
   let f := fun x => 1 / pi + 2 * ((1 / 5) * t) * cos (2 * Θ x); have B : f x₀ = 4 / (5 * pi) := by
     simp only [f, t, j, show 2 * (pi / 2) = pi by ring, cos_pi]; ring
   have hd : f x₁ = 4 / (5 * pi) := by
     simp only [f, t, U, show 2 * (3 * pi / 2) = pi + 2 * pi by ring, Z8, cos_pi]; ring
   have X : 0 < 1 + 5 * b := by linarith [(abs_lt.mp hb).1]
   have h0 : 0 < 1 - 5 * b := by linarith [(abs_lt.mp hb).2]
   have hh : f x₀ * deriv (deriv f) x₀ = 1 / (1 + 5 * b) ^ 2 := by
     have h4 : deriv (deriv f) x₀ = 5 * pi / (4 * (1 + 5 * b) ^ 2) := by
       have := Wx hs A k (x := x₀) (by rw [j, show 2 * (pi / 2) = pi by ring, sin_pi])
       dsimp only at this; rw [this, j]; dsimp [Qp, t]
       rw [show 2 * (pi / 2) = pi by ring, cos_pi,
         show 3 * (pi / 2) = pi / 2 + pi by ring, ZB, sin_pi_div_two,
         show (1 / (2 * pi) - 3 * (1 / 5 * (1 / (2 * pi))) * -1 -
           8 * 0 * cos (pi / 2 + pi) - 8 * (b * (1 / (2 * pi))) * -1) =
           (1 + 5 * b) * (4 / (5 * pi)) by ring]
       have u := AN; have D := X.ne'; field_simp [u, D]; norm_num
     rw [B, h4]; have u := AN; have D := X.ne'; field_simp [u, D]
   have hi : f x₁ * deriv (deriv f) x₁ = 1 / (1 - 5 * b) ^ 2 := by
     have hp : deriv (deriv f) x₁ = 5 * pi / (4 * (1 - 5 * b) ^ 2) := by
       have := Wx hs A k (x := x₁)
         (by rw [U, show 2 * (3 * pi / 2) = pi + 2 * pi by ring, sin_add_two_pi, sin_pi])
       rw [show (fun x => 1 / pi + 2 * (1 / 5 * t) * cos (2 * Θ x)) = f from
         rfl, U] at this
       rw [this]; dsimp [Qp, t]
       rw [show 2 * (3 * pi / 2) = pi + 2 * pi by ring, Z8, cos_pi,
         show 3 * (3 * pi / 2) = pi / 2 + (2 : ℕ) * (2 * pi) by
           push_cast; ring, sin_periodic.nat_mul 2, sin_pi_div_two,
         show (1 / (2 * pi) - 3 * (1 / 5 * (1 / (2 * pi))) * -1 -
           8 * 0 * cos (pi / 2 + (2 : ℕ) * (2 * pi)) - 8 * (b * (1 / (2 * pi))) * 1) =
           (1 - 5 * b) * (4 / (5 * pi)) by ring]
       have u := AN; have E := h0.ne'; field_simp [u, E]; norm_num
     rw [hd, hp]; have u := AN; have E := h0.ne'; field_simp [u, E]
   refine ⟨_, f, x₀, x₁, C, r, h6, hu, fun x => ?_, hd.trans B.symm, hh, hi, by
     rw [hh, hi, one_div, inv_inv, one_div, inv_inv, sqrt_sq X.le, sqrt_sq h0.le];
       ring⟩
   rw [B]; dsimp [f, t]
   have : 4 / (5 * pi) = 1 / pi + 2 * (1 / 5 * (1 / (2 * pi))) * (-1) := by ring
   rw [this]; nlinarith [(abs_le.mp (Z2 (2 * Θ x))).1, z]
 · let J := min (1 / 6 : ℝ) (1 / (sqrt (max M 0 + 1) + 4))
   have l : 0 < J := lt_min (by norm_num) (by positivity)
   let a := (1 - J) / 3; have hv : J ≤ 1 / 6 := Ap _ _; have ha : 0 < a := by dsimp [a]; linarith
   let t := 1 / (2 * pi); have z : 0 < t := by positivity
   have hs : 3 * |a * t| + 8 * |(0 : ℝ)| < 1 / (2 * pi) := by
    simp only [abs_zero, mul_zero, add_zero, abs_mul, An ha, An z]
    change 3 * (a * t) < t; dsimp [a]; nlinarith
   obtain ⟨_, C, _, _, _, _, _, _, _, _, Θ, _, A, k, w, r, h6⟩ :=
    V1 (a₂ := a * t) (b₃ := 0) (c₃ := 0) (by simpa using hs)
   have j : Θ 0 = 0 := by simpa [Qt] using w 0
   let f := fun x => 1 / pi + 2 * (a * t) * cos (2 * Θ x)
   refine ⟨_, f, 0, C, r, h6, fun x => by
    simp only [f, j, mul_zero, cos_zero]
    nlinarith [(abs_le.mp (abs_cos_le_one (2 * Θ x))).2, mul_pos ha z], ?_⟩
   have hr : f 0 * deriv (deriv f) 0 = -(16 * a * (1 + a)) / J ^ 2 := by
    have h4 : deriv (deriv f) 0 = -8 * (a * t) * cos (2 * Θ 0) / Qp (a * t) 0 0 (Θ 0) ^ 2 :=
     Wx hs A k (by rw [j, mul_zero, sin_zero])
    rw [h4]; simp only [f, Qp, t, j, mul_zero, cos_zero, sin_zero, sub_zero]
    rw [show 1 / (2 * pi) - 3 * (a * (1 / (2 * pi))) * 1 = J / (2 * pi) by
     dsimp [a]; ring]
    have u := AN; have hq := l.ne'; field_simp [u, hq]; ring
   rw [hr, neg_div]; have h1 : sqrt (max M 0 + 1) < 1 / J := by
    have := one_div_le_one_div_of_le l (min_le_right (1 / 6) (1 / (sqrt (max M 0 + 1) + 4)))
    rw [one_div_one_div] at this; linarith
   have h2 : max M 0 + 1 < 1 / J ^ 2 := by
    simpa [sq_sqrt (by positivity : (0 : ℝ) ≤ max M 0 + 1), one_div_pow] using
      sq_lt_sq' (by linarith [sqrt_nonneg (max M 0 + 1)]) h1
   have h3 : 1 / J ^ 2 ≤ 16 * a * (1 + a) / J ^ 2 := div_le_div_of_nonneg_right
    (by dsimp [a]; nlinarith [Ap (1 / 6 : ℝ) (1 / (sqrt (max M 0 + 1) + 4))])
    (Ag J)
   linarith [Zs M 0]
/-- Explicit smooth half-periodic decoy ruled out by the antipodal trough-curvature
obstruction: `f(x) = 3 / 10 - (3 / 100) * cos(4 * pi * x)` is `C^infty`,
`1 / 2`-periodic, lies in `[27 / 100, 33 / 100]` straddling `1 / pi` inside
`(0, 1 / 2)`, and satisfies the sharp mean (`< 1 / pi`), quadratic (`< 1 / pi^2`),
and harmonic (`> pi`) rolling-moment inequalities, yet is not a rolling width
function of any smooth strictly convex unit-perimeter planar body. -/
theorem smooth_decoy_not_rollingWidth :
    let f : ℝ → ℝ := fun x => 3 / 10 - (3 / 100 : ℝ) * Real.cos (4 * Real.pi * x)
    ContDiff ℝ (⊤ : ℕ∞) f ∧ Function.Periodic f (1 / 2) ∧
      (∀ x : ℝ, 27 / 100 ≤ f x ∧ f x ≤ 33 / 100) ∧
      27 / 100 < 1 / Real.pi ∧ 1 / Real.pi < 33 / 100 ∧
      (∫ x in (0 : ℝ)..1, f x) = 3 / 10 ∧ 3 / 10 < 1 / Real.pi ∧
      (∫ x in (0 : ℝ)..1, f x ^ 2) = 1809 / 20000 ∧ 1809 / 20000 < 1 / Real.pi ^ 2 ∧
      Real.pi < (∫ x in (0 : ℝ)..1, (f x)⁻¹) ∧
      f 0 * deriv (deriv f) 0 = (81 / 625 : ℝ) * Real.pi ^ 2 ∧
      1 < f 0 * deriv (deriv f) 0 ∧ ¬ IsRollingWidthFunction f := by
 intro f; have c := A5; have E := pi_gt_d2; have D := pi_lt_d2
 have a : ContDiff ℝ (⊤ : ℕ∞) f := by unfold f; fun_prop
 have z (x) : 27 / 100 ≤ f x ∧ f x ≤ 33 / 100 := by
  have := abs_le.mp (abs_cos_le_one (4 * pi * x)); dsimp [f]; constructor <;> linarith
 have d : ∀ k : ℕ, 0 < k → (∫ x in 0..1, cos ((2 * k * pi) * x)) = 0 := fun k hk => by
  have B : (2 * (k : ℝ) * pi) ≠ 0 := by positivity
  rw [Ah (f := fun t => sin ((2 * k * pi) * t) / (2 * k * pi))
   (fun x _ => ((Ph _ x).div_const _).congr_deriv (by field_simp [B]))
   A3, mul_zero, Zr, sin_zero,
   show 2 * (k : ℝ) * pi = (2 * k : ℕ) * pi by push_cast; ring,
   sin_nat_mul_pi]; simp
 have m : (∫ x in 0..1, f x) = 3 / 10 := by
  dsimp [f]; rw [A9 Ai A3, A0,
   show (fun x => cos (4 * pi * x)) = fun x => cos ((2 * (2 : ℕ) * pi) * x)
    from funext fun x => by push_cast; ring_nf, d 2 (by omega)]; simp
 have A : (∫ x in 0..1, f x ^ 2) = 1809 / 20000 := by
  have C : (fun x => f x ^ 2) = fun x => (1809 / 20000 - (9 / 500) *
   cos ((2 * (2 : ℕ) * pi) * x)) + (9 / 20000) *
   cos ((2 * (4 : ℕ) * pi) * x) := funext fun x => by
   dsimp [f]; have := cos_two_mul (4 * pi * x)
   rw [show 2 * 2 * pi * x = 4 * pi * x by ring,
     show 2 * 4 * pi * x = 2 * (4 * pi * x) by ring]; linarith
  rw [C, A8 A3 A3, A9 Ai A3, A0, A0, d 2 (by omega), d 4 (by omega)]; simp
 have p : pi < ∫ x in 0..1, (f x)⁻¹ := by
  have s := A6 (f := fun x => (20 / 3 : ℝ) - (100 / 9) * f x) (g := fun x => (f x)⁻¹) ZE A3
   ((A7 (a.continuous.inv₀ fun x => by linarith [(z x).1])))
   fun x _ => by rw [← one_div, le_div_iff₀ (by linarith [(z x).1])]; nlinarith [Ag (f x - 3 /
     10)]
  have o : Av (fun x => (100 / 9 : ℝ) * f x) volume 0 1 := A3
  have r : (∫ x in 0..1, (100 / 9 : ℝ) * f x) = (100 / 9) * (3 / 10) := by rw [A0, m]
  have y : (∫ x in 0..1, ((20 / 3 : ℝ) - (100 / 9) * f x)) = 10 / 3 := by
   rw [A9 Ai o, r, Ad]; norm_num
  rw [y] at s; linarith
 have b (x) : deriv (deriv f) x = (12 / 25) * pi ^ 2 * cos (4 * pi * x) := by
  rw [show deriv f = fun t => (3 / 25) * pi * sin (4 * pi * t) from funext fun t =>
   (((hasDerivAt_const t _).sub ((Pt _ t).const_mul _)).congr_deriv (by
    ring)).deriv]
  exact (((Ph _ x).const_mul _).congr_deriv (by ring)).deriv
 have n : f 0 * deriv (deriv f) 0 = (81 / 625) * pi ^ 2 := by
  rw [b 0]; dsimp [f]; rw [mul_zero, cos_zero]; ring
 have l : 1 < f 0 * deriv (deriv f) 0 := by rw [n]; nlinarith
 refine ⟨a, fun x => by dsimp [f]; rw [show 4 * pi * (x + 1 / 2) = 4 * pi * x +
     2 * pi by ring, cos_add_two_pi], z,
   by rw [div_lt_div_iff₀ (by norm_num) c]; linarith,
   by rw [div_lt_div_iff₀ c (by norm_num)]; linarith, m,
   by rw [div_lt_div_iff₀ (by norm_num) c]; linarith, A,
   by rw [div_lt_div_iff₀ (by norm_num) (sq_pos_of_pos c)]; nlinarith,
   p, n, l, fun w => ?_⟩
 have e : f 0 = 27 / 100 := by dsimp [f]; ring_nf; norm_num
 obtain ⟨u, _, v, _, q⟩ := rollingWidth_antipodal_trough_inequality.1 f w 0
  (Eventually.of_forall fun x => e ▸ (z x).1)
 have h : cos (4 * pi * u) = 1 := by rw [e] at v; dsimp [f] at v; linarith
 have j := ((contDiff_succ_iff_deriv.mp (contDiff_infty.mp a 2)).2.2).differentiable one_ne_zero
 have hm := (q (Eventually.of_forall (a.differentiable (by simp)))
   (Eventually.of_forall (a.differentiable (by simp))) (j 0) (j u)
   (by rw [b 0, mul_zero, cos_zero]; positivity) (by rw [b u, h]; positivity)).2
 linarith [lt_min l (show 1 < f u * deriv (deriv f) u by
  rw [v, e, b u, h]; nlinarith)]
/-- Consolidated answer to MathOverflow question 291143: Cauchy-sine
characterization of all rolling width functions, curvature-involution
characterization of `C^2_+` rolling width functions, isowidth fiber
classification, piecewise-monotone Euclidean rigidity and flat-arc
non-rigidity, mean-area inequality and subcritical `L^p` symmetry breaking at
`p = 13 / 2 < 7`, and the universal antipodal trough-curvature obstruction with
its explicit smooth decoy. -/
theorem rolling_width_characterization_summary :
    (∀ f : ℝ → ℝ, IsRollingWidthFunction f ↔
      ∃ Θ : ℝ → ℝ, IsAdmissibleAngleProfile Θ ∧ ∀ x : ℝ, f x = cauchySineWidth Θ (Θ x)) ∧
      (∀ f : ℝ → ℝ, IsC2PlusRollingWidth f ↔
        ∃ κ τ : ℝ → ℝ, SatisfiesCurvatureInvolutionSystem f κ τ) ∧
      (∀ (K₁ K₂ : Set Plane) (f₁ f₂ : ℝ → ℝ),
        IsC2PlusBody K₁ → IsC2PlusBody K₂ →
          IsRollingWidthOf K₁ f₁ → IsRollingWidthOf K₂ f₂ →
          IsPiecewiseStrictlyMonotonePeriodic f₁ →
          (SameRollingProfile f₁ f₂ ↔ AreEuclideanCongruent K₁ K₂)) ∧
      (∃ (K : Set Plane) (f : ℝ → ℝ),
        IsC2PlusBody K ∧ ¬ IsCentrallySymmetric K ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧
          IsRollingWidthOf K f ∧ IsPiecewiseStrictlyMonotonePeriodic f ∧
          ¬ Function.Periodic f (1 / 2)) ∧
      (∃ (f₀ : ℝ → ℝ) (δ : ℝ) (Fam : ℝ → Set Plane),
        IsC2PlusRollingWidth f₀ ∧ (∃ x₁ x₂ : ℝ, f₀ x₁ ≠ f₀ x₂) ∧ 0 < δ ∧
          (∀ t ∈ Set.Ico (0 : ℝ) δ, IsC2PlusBody (Fam t) ∧ IsRollingWidthOf (Fam t) f₀) ∧
          ∀ t₁ ∈ Set.Ico (0 : ℝ) δ, ∀ t₂ ∈ Set.Ico (0 : ℝ) δ,
            t₁ ≠ t₂ → ¬ AreEuclideanCongruent (Fam t₁) (Fam t₂)) ∧
      (∀ f : ℝ → ℝ, IsRollingWidthFunction f →
        (∫ x in (0 : ℝ)..1, f x) ≤ 1 / Real.pi ∧
          ((∫ x in (0 : ℝ)..1, f x) = 1 / Real.pi ↔ ∀ x : ℝ, f x = 1 / Real.pi)) ∧
      (∃ (K : Set Plane) (f : ℝ → ℝ),
        IsC2PlusBody K ∧ IsCentrallySymmetric K ∧ ContDiff ℝ (⊤ : ℕ∞) (supportFun K) ∧
          ContDiff ℝ (⊤ : ℕ∞) f ∧ IsRollingWidthOf K f ∧
          ∀ p : ℝ, 13 / 2 ≤ p → (1 / Real.pi) ^ p < ∫ x in (0 : ℝ)..1, f x ^ p) ∧
      (¬ IsRollingWidthFunction
        (fun x : ℝ => (3 / 10 : ℝ) - (3 / 100 : ℝ) * Real.cos (4 * Real.pi * x))) := by
 refine ⟨isRollingWidthFunction_iff_cauchySine,
  fun f => (isC2PlusRollingWidth_iff_curvatureInvolution f).1,
  fun _ _ _ _ v z d e u => piecewiseStrictlyMonotone_rollingWidth_congruent_iff v d u z e,
  ?_, flatArc_rollingWidth_nonrigidity.2, rollingWidth_mean_area_inequality.2,
  rollingWidth_Lp_subcritical_symmetry_breaking,
  smooth_decoy_not_rollingWidth.2.2.2.2.2.2.2.2.2.2.2.2⟩
 obtain ⟨j, _, _, g, f, k, c, u, h, _⟩ :=
  asymmetric_harmonic_breaks_halfPeriod (a := 1 / 100) (b := 1 / 200) (by norm_num) (by norm_num)
    (by have := pi_lt_d4; rw [lt_div_iff₀ (by positivity)]; nlinarith)
 exact ⟨_, f, j, g, c, k, u, h⟩
end

end Mathoverflow291143

end
