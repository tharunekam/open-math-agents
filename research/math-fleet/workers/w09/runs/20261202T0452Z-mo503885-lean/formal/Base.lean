import OMAStatements.S_mo_503885

noncomputable section

namespace MO503885

open Finset OMA.S_mo_503885

def tv {G : Type} [Fintype G] (μ ν : G → ℝ) : ℝ := l1 (fun x ↦ μ x - ν x) / 2

def mass {G : Type*} [Fintype G] (μ : G → ℝ) : ℝ := ∑ x, μ x

def pair {G : Type*} [Fintype G] (μ f : G → ℝ) : ℝ := ∑ x, μ x * f x

/-- A clipped density whose heavy-level excess is supported where the density equals one. -/
structure Clipping {G : Type} [Group G] [Fintype G] (μ : G → ℝ) where
  h : ℝ
  f : G → ℝ
  r : G → ℝ
  hpos : 0 < h
  f0 : ∀ x, 0 ≤ f x
  f1 : ∀ x, f x ≤ 1
  r0 : ∀ x, 0 ≤ r x
  split : ∀ x, μ x = h * f x + r x
  onexcess : ∀ x, r x * f x = r x
  a_eq : h * mass f = 1 - mass r
  beta_le : mass r ≤ 3/20
  budget : (1/3 : ℝ) * mass r + (2/3 - mass r) * (h * ∑ x, f x*(1-f x)) ≤
      tv μ (convo μ μ)

end MO503885
