/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elijah Cavan, Joseph Tooby-Smith
-/
module

public import Physlib.ClassicalMechanics.Scattering.Basic
/-!

# Scattering off a perfectly rigid sphere

## i. Overview

A particle with impact parameter `ρ` hits a perfectly rigid sphere of radius `a` and is reflected
off its surface, the angle of incidence equalling the angle of reflection. If `φ₀` is the angle
between the incoming direction and the normal at the point of impact, then `ρ = a sin φ₀` and the
scattering angle is `χ = π - 2 φ₀`, so that `ρ = a cos (χ / 2)`.

With the differential cross section `dσ / dΩ = ρ / sin χ · |dρ / dχ|` of
`Physlib.ClassicalMechanics.Scattering.Basic`, the rigid sphere gives `dσ / dΩ = a² / 4`,
independent of the angle: the scattering is isotropic. Integrating over the sphere of directions
gives the total cross section `σ = π a²`, the geometric cross section of the sphere.

## ii. Key results

- `RigidSphere`: a perfectly rigid sphere of radius `a`.
- `RigidSphere.scatteringAngle`, `RigidSphere.impactParameter`: `χ = π - 2 arcsin (ρ / a)` and
  `ρ = a cos (χ / 2)`, inverse to each other (`RigidSphere.impactParameter_scatteringAngle`).
- `RigidSphere.differentialCrossSection_eq`: for the rigid sphere, `dσ / dΩ = a² / 4`.
- `RigidSphere.totalCrossSection_eq`: the total cross section `σ = π a²`.

## iii. Table of contents

- A. The scattering angle
- B. The differential cross section
- C. The total cross section

## iv. References

* Landau and Lifshitz, Mechanics, page 50, Section 18, Problem 1. [ref: landau_mechanics]

-/

@[expose] public section

namespace ClassicalMechanics

/-- A perfectly rigid sphere of radius `a`, off which particles are reflected. -/
structure RigidSphere where
  /-- The radius `a` of the sphere. -/
  radius : ℝ
  radius_pos : 0 < radius

namespace RigidSphere

open Real Scattering

variable (S : RigidSphere)

/-!

## A. The scattering angle

-/

/-- The scattering angle `χ = π - 2 arcsin (ρ / a)` of a particle with impact parameter `ρ`
  reflected off the sphere. -/
noncomputable def scatteringAngle (ρ : ℝ) : ℝ := π - 2 * arcsin (ρ / S.radius)

/-- The impact parameter `ρ = a cos (χ / 2)` of a particle scattered through the angle `χ`. -/
noncomputable def impactParameter (χ : ℝ) : ℝ := S.radius * cos (χ / 2)

/-- The impact parameter is recovered from the scattering angle, for `0 ≤ ρ ≤ a`. -/
lemma impactParameter_scatteringAngle {ρ : ℝ} (hρ : 0 ≤ ρ) (hρa : ρ ≤ S.radius) :
    S.impactParameter (S.scatteringAngle ρ) = ρ := by
  have ha := S.radius_pos
  have h1 : ρ / S.radius ≤ 1 := (div_le_one ha).mpr hρa
  have h0 : -1 ≤ ρ / S.radius := by linarith [div_nonneg hρ ha.le]
  rw [impactParameter, scatteringAngle,
    show (π - 2 * arcsin (ρ / S.radius)) / 2 = π / 2 - arcsin (ρ / S.radius) by ring,
    cos_pi_div_two_sub, sin_arcsin h0 h1]
  field_simp

/-!

## B. The differential cross section

-/

/-- The scattering off the sphere is isotropic: `dσ / dΩ = a² / 4` at every angle. -/
lemma differentialCrossSection_eq {χ : ℝ} (hχ : 0 < χ) (hχπ : χ < π) :
    differentialCrossSection S.impactParameter χ = S.radius ^ 2 / 4 := by
  have ha := S.radius_pos
  have hd : deriv S.impactParameter χ = -(S.radius / 2) * sin (χ / 2) := by
    have h := ((hasDerivAt_id χ).div_const 2).cos.const_mul S.radius
    refine h.deriv.trans ?_
    simp only [id]
    ring
  have hs : 0 < sin (χ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < cos (χ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [differentialCrossSection, hd, impactParameter, show χ = 2 * (χ / 2) by ring, sin_two_mul,
    show 2 * (χ / 2) / 2 = χ / 2 by ring, abs_of_nonpos (by nlinarith)]
  field_simp
  ring

/-!

## C. The total cross section

-/

/-- The total cross section `σ = ∫ dσ/dΩ dΩ = ∫ dσ/dΩ · 2π sin χ dχ` of the sphere is its
  geometric cross section `π a²`. -/
lemma totalCrossSection_eq : totalCrossSection S.impactParameter = π * S.radius ^ 2 := by
  have h : ∀ χ ∈ Set.uIcc 0 π, differentialCrossSection S.impactParameter χ * (2 * π * sin χ) =
      S.radius ^ 2 / 4 * (2 * π * sin χ) := by
    intro χ hχ
    rw [Set.uIcc_of_le pi_pos.le] at hχ
    rcases hχ.1.eq_or_lt with rfl | h0
    · simp
    rcases hχ.2.eq_or_lt with rfl | hπ
    · simp
    rw [S.differentialCrossSection_eq h0 hπ]
  rw [totalCrossSection, intervalIntegral.integral_congr h, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin, cos_zero, cos_pi]
  ring

end RigidSphere

end ClassicalMechanics
