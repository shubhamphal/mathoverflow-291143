# mathoverflow-291143

Lean 4 formalization answering MathOverflow question 291143, *Rolling/width functions:
Characterization?*, posed by Joseph O'Rourke (<https://mathoverflow.net/questions/291143>, with
comments by Gerhard Paseman and Deane Yang), characterizing the horizontal upper-support height
function `f(x)` of a compact strictly convex planar body `K` of unit perimeter rolling without
slipping by arc length `x` along a horizontal line, together with congruence rigidity versus
flat-arc non-rigidity, sharp global functional inequalities, the `L^p` phase diagram, and the
sharp antipodal trough-curvature obstruction.

Authors: Shubham Milind Phal and Gemini (Google DeepMind).

## Main Results

Let `K : Set Plane` be a compact strictly convex body of unit perimeter (`IsStrictlyConvexBody K`,
`HasUnitPerimeter K`) with support function `supportFun K` and directional width `widthFun K`, and
let `f : R -> R` be a rolling-width function (`IsRollingWidthFunction f`, or
`IsC2PlusRollingWidth f` in the `C^2_+` class) (`Mathoverflow291143.lean`):

- `rolling_height_eq_widthFun`, `strictlyConvexBody_supportCurve_unique`,
  `smoothBoundary_iff_strictMono_arcLength`, and `rollingWidth_euclideanCircle`: exact planar
  rolling-kinematics reduction `f(s_{gamma, theta_0}(theta)) = w_K(theta)`, uniqueness and
  rectified arc length of support curves, smooth-boundary characterization by strict monotonicity
  of signed arc length, and circle calibration `f = 1 / pi` for radius `1 / (2 * pi)`.
- `isRollingWidthFunction_iff_cauchySine`, `corner_strictlyConvexBody_iff_angleProfile`, and
  `corner_reuleauxTriangle_and_lens_dichotomy`: necessary and sufficient Cauchy-sine integral
  characterization `f(x) = (1 / 2) * integral_0^1 |sin(Theta(y) - Theta(x))| dy` for continuous
  strictly increasing angle profiles `Theta` satisfying `Theta(x + 1) = Theta(x) + 2 * pi` and
  `integral_0^1 cos(Theta) = integral_0^1 sin(Theta) = 0`; extension to cornered strictly convex
  bodies with set-valued corner transitions and jump bound strictly below `pi`; and single-valued
  versus set-valued corner dichotomy between the unit-perimeter Reuleaux triangle and symmetric
  circular lens.
- `isC2PlusRollingWidth_iff_curvatureInvolution`, `isowidth_fiber_cone_bijection`,
  `rollingWidth_regularity_transfer`, `centrallySymmetric_iff_halfShift_and_chordLaw`, and
  `asymmetric_harmonic_breaks_halfPeriod`: intrinsic `C^2_+` characterization via a positive
  continuous `1`-periodic curvature `kappa` and orientation-preserving `C^1` circle involution
  `tau` satisfying `f o tau = f`, `kappa = (kappa o tau) * tau'`, and `(f' / kappa)' + f * kappa =
  1 + tau'`; open-cone bijection parameterizing all `C^2_+` bodies of fixed directional width up to
  translation; sharp `C^{k+2} -> C^{k+1}` and `C^infty` regularity transfer, local converse, and
  `C^2_+ \ C^3` constant-width sharpness; central symmetry equivalence `tau(x) = x + 1 / 2` and
  antipodal chord ODE; and explicit third-harmonic half-period symmetry breaking.
- `centrallySymmetric_rollingWidth_congruent_iff`,
  `piecewiseStrictlyMonotone_rollingWidth_congruent_iff`, and `flatArc_rollingWidth_nonrigidity`:
  Euclidean congruence rigidity from `f` within centrally symmetric `C^2_+` bodies and whenever `f`
  is piecewise strictly monotone across arbitrary `C^2_+` bodies, contrasted with a one-parameter
  continuum of pairwise non-congruent `C^2_+` realizations on any non-degenerate flat arc.
- `rollingWidth_range_and_multiplicity`, `rollingWidth_universal_moment_identity`,
  `rollingWidth_mean_area_inequality`, `directionalWidth_not_rollingWidth`,
  `rollingWidth_harmonic_log_and_Lp_bounds`, `rollingWidth_Lp_local_threshold_seven`, and
  `rollingWidth_Lp_subcritical_symmetry_breaking`: sharp range `(0, 1 / 2)`, twofold and fourfold
  level-set multiplicity, and `C^infty` needle sharpness; universal `C^1` moment formula; mixed-area
  identity `integral_0^1 f = 4 * Area((1 / 2) * (K - K)) <= 1 / pi` with Wirtinger deficit and
  separation from `w_K(2 * pi * x)`; harmonic Fisher identity `>= pi`, log-mean bound `<= -log pi`,
  negative-moment bounds, and sharp global `L^p` upper bound `<= pi^(-p)` for `0 < p <= 2`; sharp
  local stability transition at `p = 7`; and global subcritical symmetry breaking for all `p >=
  13 / 2`.
- `rollingWidth_antipodal_trough_inequality`, `smooth_decoy_not_rollingWidth`, and
  `rolling_width_characterization_summary`: sharp antipodal trough-curvature obstruction
  `(f(x_0) * f''(x_0))^(-1/2) + (f(x_1) * f''(x_1))^(-1/2) >= 2` (with equality family and
  unbounded peak curvature), refutation of the smooth decoy `f_dec(x) = 3 / 10 - (3 / 100) *
  cos(4 * pi * x)` obeying the range, mean, `L^2`, and harmonic bounds, and combined summary
  theorem.

## Repository Layout

- `Mathoverflow291143.lean`: complete self-contained formalization and exported theorems.
- `Challenge.lean` and `Solution.lean`: standalone statement specification and solution entry point
  verified by `comparator` via `comparator.json`.
- `paper/mathoverflow_291143.tex` and `paper/mathoverflow_291143.pdf`: 27-page mathematical
  exposition.
- `formalization.yaml`: metadata formatted for the Palomar registry
  (<https://submit.palomar-registry.org/>).

## Building and Verification

Requires Lean `v4.35.0-rc2` (specified in `lean-toolchain`) and Lake:

```sh
lake exe cache get
lake build
./scripts/verify-comparator.sh
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

All exported theorems depend only on the standard Lean axioms `propext`, `Classical.choice`, and
`Quot.sound`.

## License

Apache License 2.0 (see `LICENSE`).
