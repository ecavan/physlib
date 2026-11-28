/-
Copyright (c) 2026 Elijah Cavan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elijah Cavan
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-!

# Cross sections for scattering in a central field

## i. Overview

A beam of particles is scattered by a central field. A particle with impact parameter `ρ` leaves
at the scattering angle `χ`. Writing the impact parameter as a function `ρ(χ)` of the scattering
angle, the number of particles scattered into the solid angle `dΩ = 2π sin χ dχ` gives the
differential cross section `dσ / dΩ = ρ / sin χ · |dρ / dχ|`. Integrating it over all directions
gives the total cross section `σ = ∫ dσ/dΩ · 2π sin χ dχ`.

## ii. Key results

- `Scattering.differentialCrossSection`: the differential cross section `dσ / dΩ`.
- `Scattering.totalCrossSection`: the total cross section `σ`.

## iii. Table of contents

- A. The differential and total cross sections

## iv. References

* Landau and Lifshitz, Mechanics, Section 18. [ref: landau_mechanics]

-/

@[expose] public section

namespace ClassicalMechanics.Scattering

open Real

/-!

## A. The differential and total cross sections

-/

/-- The differential cross section `dσ / dΩ = ρ / sin χ · |dρ / dχ|` at scattering angle `χ`
  of a central field whose impact parameter, as a function of the scattering angle, is `ρ`. -/
noncomputable def differentialCrossSection (ρ : ℝ → ℝ) (χ : ℝ) : ℝ :=
  ρ χ / sin χ * |deriv ρ χ|

/-- The total cross section `σ = ∫ dσ/dΩ dΩ = ∫ dσ/dΩ · 2π sin χ dχ` of a central field whose
  impact parameter, as a function of the scattering angle, is `ρ`. -/
noncomputable def totalCrossSection (ρ : ℝ → ℝ) : ℝ :=
  ∫ χ in (0)..π, differentialCrossSection ρ χ * (2 * π * sin χ)

end ClassicalMechanics.Scattering
