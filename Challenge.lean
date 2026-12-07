module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.EMetricSpace.BoundedVariation

@[expose] public section

namespace Mathoverflow291143

abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

noncomputable def planePoint (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

noncomputable def unitNormal (θ : ℝ) : Plane :=
  planePoint (Real.cos θ) (Real.sin θ)

noncomputable def unitTangent (θ : ℝ) : Plane :=
  planePoint (-Real.sin θ) (Real.cos θ)

noncomputable def rotatePlane (φ : ℝ) (p : Plane) : Plane :=
  planePoint (Real.cos φ * p 0 - Real.sin φ * p 1) (Real.sin φ * p 0 + Real.cos φ * p 1)

def IsStrictlyConvexBody (K : Set Plane) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ StrictConvex ℝ K

noncomputable def supportFun (K : Set Plane) (θ : ℝ) : ℝ :=
  sSup ((fun p : Plane => @inner ℝ Plane _ p (unitNormal θ)) '' K)

noncomputable def widthFun (K : Set Plane) (θ : ℝ) : ℝ :=
  supportFun K θ + supportFun K (θ + Real.pi)

def IsSupportCurve (K : Set Plane) (γ : ℝ → Plane) : Prop :=
  ∀ θ : ℝ, γ θ ∈ K ∧ @inner ℝ Plane _ (γ θ) (unitNormal θ) = supportFun K θ

def IsSmoothBoundary (K : Set Plane) : Prop :=
  ∀ p ∈ frontier K, ∀ θ₁ θ₂ : ℝ,
    @inner ℝ Plane _ p (unitNormal θ₁) = supportFun K θ₁ →
    @inner ℝ Plane _ p (unitNormal θ₂) = supportFun K θ₂ →
    ∃ k : ℤ, θ₂ = θ₁ + (k : ℝ) * (2 * Real.pi)

noncomputable def signedArcLength (γ : ℝ → Plane) (θ₀ θ : ℝ) : ℝ :=
  if θ₀ ≤ θ then (eVariationOn γ (Set.Icc θ₀ θ)).toReal
  else -(eVariationOn γ (Set.Icc θ θ₀)).toReal

def HasUnitPerimeter (K : Set Plane) : Prop :=
  ∃ γ : ℝ → Plane, IsSupportCurve K γ ∧ eVariationOn γ (Set.Icc 0 (2 * Real.pi)) = 1

noncomputable def planarArea (K : Set Plane) : ℝ :=
  (MeasureTheory.volume K).toReal

noncomputable def centralSymmetrization (K : Set Plane) : Set Plane :=
  (fun q : Plane × Plane => ((1 / 2 : ℝ) • (q.1 - q.2))) '' (K ×ˢ K)

def IsCentrallySymmetric (K : Set Plane) : Prop :=
  ∃ c : Plane, ∀ p : Plane, p ∈ K ↔ (2 : ℝ) • c - p ∈ K

def AreEuclideanCongruent (K₁ K₂ : Set Plane) : Prop :=
  ∃ e : Plane ≃ᵢ Plane, e '' K₁ = K₂

noncomputable def bodyFromSupport (h : ℝ → ℝ) : Set Plane :=
  {p : Plane | ∀ θ : ℝ, @inner ℝ Plane _ p (unitNormal θ) ≤ h θ}

def IsRollingWidthOf (K : Set Plane) (f : ℝ → ℝ) : Prop :=
  IsStrictlyConvexBody K ∧ IsSmoothBoundary K ∧ HasUnitPerimeter K ∧
    ∃ (γ : ℝ → Plane) (θ₀ : ℝ), IsSupportCurve K γ ∧
      ∀ θ : ℝ, f (signedArcLength γ θ₀ θ) = widthFun K θ

def IsRollingWidthFunction (f : ℝ → ℝ) : Prop :=
  ∃ K : Set Plane, IsRollingWidthOf K f

def IsCornerRollingProfileOf (K : Set Plane) (F : ℝ → Set ℝ) : Prop :=
  IsStrictlyConvexBody K ∧ HasUnitPerimeter K ∧
    ∃ (γ : ℝ → Plane) (θ₀ : ℝ), IsSupportCurve K γ ∧
      ∀ x : ℝ, F x = {y : ℝ | ∃ θ : ℝ, signedArcLength γ θ₀ θ = x ∧ widthFun K θ = y}

def IsSingleValuedRollingWidthOf (K : Set Plane) (f : ℝ → ℝ) : Prop :=
  IsStrictlyConvexBody K ∧ HasUnitPerimeter K ∧
    ∃ (γ : ℝ → Plane) (θ₀ : ℝ), IsSupportCurve K γ ∧
      ∀ θ : ℝ, f (signedArcLength γ θ₀ θ) = widthFun K θ

noncomputable def cauchySineWidth (Θ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ y in (0 : ℝ)..1, |Real.sin (Θ y - θ)|

def IsAdmissibleAngleProfile (Θ : ℝ → ℝ) : Prop :=
  Continuous Θ ∧ StrictMono Θ ∧ (∀ x : ℝ, Θ (x + 1) = Θ x + 2 * Real.pi) ∧
    (∫ x in (0 : ℝ)..1, Real.cos (Θ x)) = 0 ∧ (∫ x in (0 : ℝ)..1, Real.sin (Θ x)) = 0

def IsCornerAngleProfile (Θ : ℝ → ℝ) : Prop :=
  StrictMono Θ ∧ (∀ x : ℝ, Θ (x + 1) = Θ x + 2 * Real.pi) ∧
    (∫ x in (0 : ℝ)..1, Real.cos (Θ x)) = 0 ∧ (∫ x in (0 : ℝ)..1, Real.sin (Θ x)) = 0

noncomputable def leftAngle (Θ : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup (Θ '' Set.Iio x)

noncomputable def rightAngle (Θ : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf (Θ '' Set.Ioi x)

def IsC2PlusBody (K : Set Plane) : Prop :=
  IsStrictlyConvexBody K ∧ HasUnitPerimeter K ∧ ContDiff ℝ 2 (supportFun K) ∧
    ∀ θ : ℝ, 0 < supportFun K θ + deriv (deriv (supportFun K)) θ

def IsC2PlusRollingWidth (f : ℝ → ℝ) : Prop :=
  ∃ K : Set Plane, IsC2PlusBody K ∧ IsRollingWidthOf K f

def IsCircleInvolution (τ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 τ ∧ (∀ x : ℝ, x < τ x ∧ τ x < x + 1) ∧
    (∀ x : ℝ, τ (τ x) = x + 1) ∧ ∀ x : ℝ, 0 < deriv τ x

def SatisfiesCurvatureInvolutionSystem (f κ τ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ Function.Periodic f 1 ∧ (∀ x : ℝ, 0 < f x) ∧
    Continuous κ ∧ Function.Periodic κ 1 ∧ (∀ x : ℝ, 0 < κ x) ∧
    IsCircleInvolution τ ∧ ContDiff ℝ 1 (fun x : ℝ => deriv f x / κ x) ∧
    (∀ x : ℝ, f (τ x) = f x) ∧ (∀ x : ℝ, deriv τ x = κ x / κ (τ x)) ∧
    (∀ x : ℝ, deriv (fun t : ℝ => deriv f t / κ t) x + f x * κ x = 1 + deriv τ x) ∧
    (∫ x in (0 : ℝ)..1, κ x) = 2 * Real.pi ∧
    (∫ x in (0 : ℝ)..1, Real.cos (∫ t in (0 : ℝ)..x, κ t)) = 0 ∧
    (∫ x in (0 : ℝ)..1, Real.sin (∫ t in (0 : ℝ)..x, κ t)) = 0

def IsIsowidthPerturbation (w ψ : ℝ → ℝ) : Prop :=
  Continuous ψ ∧ (∀ θ : ℝ, ψ (θ + Real.pi) = -ψ θ) ∧
    (∫ θ in (0 : ℝ)..Real.pi, ψ θ * Real.cos θ) = 0 ∧
    (∫ θ in (0 : ℝ)..Real.pi, ψ θ * Real.sin θ) = 0 ∧
    ∀ θ : ℝ, |ψ θ| < (1 / 2 : ℝ) * (w θ + deriv (deriv w) θ)

def SameRollingProfile (f₁ f₂ : ℝ → ℝ) : Prop :=
  ∃ x₀ : ℝ, (∀ x : ℝ, f₂ x = f₁ (x + x₀)) ∨ ∀ x : ℝ, f₂ x = f₁ (-x + x₀)

def IsPiecewiseStrictlyMonotonePeriodic (f : ℝ → ℝ) : Prop :=
  Function.Periodic f 1 ∧ ∃ (m : ℕ) (t : Fin (m + 1) → ℝ),
    0 < m ∧ StrictMono t ∧ t (Fin.last m) = t 0 + 1 ∧
      ∀ j : Fin m, StrictMonoOn f (Set.Icc (t j.castSucc) (t j.succ)) ∨
        StrictAntiOn f (Set.Icc (t j.castSucc) (t j.succ))

theorem rolling_height_eq_widthFun {K : Set Plane} (hK : IsCompact K) {p₀ : Plane}
    (hp₀ : p₀ ∈ K) {θ : ℝ}
    (hsupp : @inner ℝ Plane _ p₀ (unitNormal θ) = supportFun K θ) (x : ℝ) :
    let place : Plane → Plane := fun p =>
      rotatePlane (-(θ + Real.pi / 2)) (p - p₀) + planePoint x 0
    place p₀ = planePoint x 0 ∧
      (∀ q ∈ place '' K, 0 ≤ q 1) ∧
      sSup ((fun q : Plane => q 1) '' (place '' K)) = widthFun K θ := by
  sorry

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
  sorry

theorem smoothBoundary_iff_strictMono_arcLength {K : Set Plane} (hK : IsStrictlyConvexBody K)
    {γ : ℝ → Plane} (hγ : IsSupportCurve K γ) (θ₀ : ℝ) :
    IsSmoothBoundary K ↔ StrictMono (signedArcLength γ θ₀) := by
  sorry

theorem rollingWidth_euclideanCircle (c : Plane) :
    let K : Set Plane := Metric.closedBall c (1 / (2 * Real.pi))
    IsC2PlusBody K ∧ IsCentrallySymmetric K ∧
      IsRollingWidthOf K (fun _ : ℝ => 1 / Real.pi) := by
  sorry

theorem isRollingWidthFunction_iff_cauchySine (f : ℝ → ℝ) :
    IsRollingWidthFunction f ↔
      ∃ Θ : ℝ → ℝ, IsAdmissibleAngleProfile Θ ∧
        ∀ x : ℝ, f x = cauchySineWidth Θ (Θ x) := by
  sorry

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
  sorry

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
  sorry

theorem isC2PlusRollingWidth_iff_curvatureInvolution (f : ℝ → ℝ) :
    (IsC2PlusRollingWidth f ↔
      ∃ κ τ : ℝ → ℝ, SatisfiesCurvatureInvolutionSystem f κ τ) ∧
    (IsC2PlusRollingWidth f ↔
      ∃ h : ℝ → ℝ, ContDiff ℝ 2 h ∧ Function.Periodic h (2 * Real.pi) ∧
        (∀ θ : ℝ, 0 < h θ + deriv (deriv h) θ) ∧
        (∫ θ in (0 : ℝ)..(2 * Real.pi), (h θ + deriv (deriv h) θ)) = 1 ∧
        ∀ θ : ℝ, f (∫ t in (0 : ℝ)..θ, (h t + deriv (deriv h) t)) =
          h θ + h (θ + Real.pi)) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

theorem centrallySymmetric_rollingWidth_congruent_iff {K₁ K₂ : Set Plane} {f₁ f₂ : ℝ → ℝ}
    (hK₁ : IsC2PlusBody K₁) (hcs₁ : IsCentrallySymmetric K₁) (hf₁ : IsRollingWidthOf K₁ f₁)
    (hK₂ : IsC2PlusBody K₂) (hcs₂ : IsCentrallySymmetric K₂) (hf₂ : IsRollingWidthOf K₂ f₂) :
    SameRollingProfile f₁ f₂ ↔ AreEuclideanCongruent K₁ K₂ := by
  sorry

theorem piecewiseStrictlyMonotone_rollingWidth_congruent_iff {K₁ K₂ : Set Plane}
    {f₁ f₂ : ℝ → ℝ} (hK₁ : IsC2PlusBody K₁) (hf₁ : IsRollingWidthOf K₁ f₁)
    (hpwm : IsPiecewiseStrictlyMonotonePeriodic f₁)
    (hK₂ : IsC2PlusBody K₂) (hf₂ : IsRollingWidthOf K₂ f₂) :
    SameRollingProfile f₁ f₂ ↔ AreEuclideanCongruent K₁ K₂ := by
  sorry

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
  sorry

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
  sorry

theorem rollingWidth_universal_moment_identity {K : Set Plane} {f Φ : ℝ → ℝ}
    (hK : IsC2PlusBody K) (hf : IsRollingWidthOf K f) (hΦ : ContDiff ℝ 1 Φ) :
    (∫ x in (0 : ℝ)..1, Φ (f x)) =
      (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Φ (widthFun K θ) * widthFun K θ -
          deriv Φ (widthFun K θ) * deriv (widthFun K) θ ^ 2) := by
  sorry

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
  sorry

theorem directionalWidth_not_rollingWidth {K : Set Plane}
    (hK : IsStrictlyConvexBody K) (hunit : HasUnitPerimeter K) :
    (∫ x in (0 : ℝ)..1, widthFun K (2 * Real.pi * x)) = 1 / Real.pi ∧
      (IsRollingWidthFunction (fun x : ℝ => widthFun K (2 * Real.pi * x)) ↔
        ∀ θ : ℝ, widthFun K θ = 1 / Real.pi) := by
  sorry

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
  sorry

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
  sorry

theorem rollingWidth_Lp_subcritical_symmetry_breaking :
    ∃ (K : Set Plane) (f : ℝ → ℝ),
      IsC2PlusBody K ∧ IsCentrallySymmetric K ∧ ContDiff ℝ (⊤ : ℕ∞) (supportFun K) ∧
        ContDiff ℝ (⊤ : ℕ∞) f ∧ IsRollingWidthOf K f ∧
        ∀ p : ℝ, 13 / 2 ≤ p → (1 / Real.pi) ^ p < ∫ x in (0 : ℝ)..1, f x ^ p := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end Mathoverflow291143

end
