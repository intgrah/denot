/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Mathlib.Order.OmegaCompletePartialOrder
public import Mathlib.Order.FixedPoints
public import Mathlib.Data.PFun

/-! -/

@[expose] public section

open OmegaCompletePartialOrder

/-! Definition 8 (Domain) -/
class Domain (α : Type*) extends OmegaCompletePartialOrder α, OrderBot α

/-! Example 1 / Example 4 — Domain of partial functions X →. Y -/
namespace PFun

variable {α β : Type*}

noncomputable instance : OmegaCompletePartialOrder (α →. β) :=
  inferInstanceAs (OmegaCompletePartialOrder (α → Part β))

instance : OrderBot (α →. β) := inferInstanceAs (OrderBot (α → Part β))

noncomputable instance : Domain (α →. β) where

example (f g : α →. β) : f ≤ g ↔ ∀ a b, b ∈ f a → b ∈ g a := by rfl

end PFun

/-! Definition 5 ((Least) pre-fixed point) -/
def IsPreFixedPt {α : Type*} [LE α] (f : α → α) (d : α) : Prop := f d ≤ d

/-! Proposition 1 — A monotone function's least pre-fixed point is its least fixed point. -/
theorem Function.IsFixedPt.of_isLeast_preFix {α : Type*} [PartialOrder α] {f : α → α}
    (hf : Monotone f) {d : α} (hd : IsLeast {x | IsPreFixedPt f x} d) :
    Function.IsFixedPt f d := by
  have h₁ : f d ≤ d := hd.1
  have h₂ : f (f d) ≤ f d := hf h₁
  exact le_antisymm h₁ (hd.2 h₂)

section Chains

variable {α : Type*} [Preorder α]

/-! Proposition 2 (Monotonicity of lubs) -/
theorem isLUB_le_isLUB_of_le {c d : ℕ → α} {x y : α}
    (hc : IsLUB (Set.range c) x) (hd : IsLUB (Set.range d) y)
    (h : ∀ n, c n ≤ d n) : x ≤ y :=
  hc.2 (fun _ ⟨n, hn⟩ => hn ▸ (h n).trans (hd.1 ⟨n, rfl⟩))

/-! Proposition 3 (Discarding elements) -/
theorem isLUB_range_shift {c : ℕ → α} {x : α} (hc : IsLUB (Set.range c) x) (N : ℕ)
    (mono : Monotone c) : IsLUB (Set.range fun n => c (N + n)) x := by
  refine ⟨fun _ ⟨n, hn⟩ => hn ▸ hc.1 ⟨N + n, rfl⟩, fun y hy => hc.2 ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (mono (Nat.le_add_left n N)).trans (hy ⟨n, rfl⟩)

/-! Proposition 4 (Eventually constant chain) -/
theorem isLUB_range_of_eventually_const {c : ℕ → α} (mono : Monotone c) {N : ℕ}
    (h : ∀ n, N ≤ n → c n = c N) : IsLUB (Set.range c) (c N) := by
  refine ⟨?_, fun y hy => hy ⟨N, rfl⟩⟩
  rintro _ ⟨n, rfl⟩
  rcases le_total n N with hn | hn
  · exact mono hn
  · exact (h n hn).le

end Chains

/-! Definition 10 (Strictness) -/
def IsStrict {α β : Type*} [Bot α] [Bot β] (f : α → β) : Prop := f ⊥ = ⊥

open Classical in
noncomputable instance [Domain α] : SupSet α where
  sSup s := if h : ∃ c : Chain α, Set.range c = s then ωSup (choose h) else ⊥

@[simp]
theorem iSup_chain_eq_ωSup [Domain α] (c : Chain α) : ⨆ i, c i = ωSup c := by
  unfold iSup
  simp only [SupSet.sSup]
  have h : ∃ c' : Chain α, Set.range c' = Set.range c := ⟨c, rfl⟩
  rw [dite_eq_left h]
  have : IsLUB (Set.range h.choose) (ωSup h.choose) := isLUB_range_ωSup _
  rw [h.choose_spec] at this
  exact this.unique (isLUB_range_ωSup c)

/-! Proposition 5 (Diagonalisation) -/
section DoubleChain

variable [Domain α] {d : ℕ → ℕ → α}
  (hi : ∀ j, Monotone (fun i => d i j)) (hj : ∀ i, Monotone (d i))

include hi hj in
theorem ωSup_ωSup_comm : ⨆ (i) (j), d i j = ⨆ (j) (i), d i j := by
  let row : ℕ → Chain α := fun i => ⟨d i, hj i⟩
  let col : ℕ → Chain α := fun j => ⟨fun i => d i j, hi j⟩
  let R : Chain α := ⟨fun i => ωSup (row i), fun i i' hii' =>
    ωSup_le _ _ fun j => (hi j hii').trans (le_ωSup (row i') j)⟩
  let C : Chain α := ⟨fun j => ωSup (col j), fun j j' hjj' =>
    ωSup_le _ _ fun i => (hj i hjj').trans (le_ωSup (col j') i)⟩
  have eR : ⨆ (i) (j), d i j = ωSup R := by
    change ⨆ i, ⨆ j, (row i) j = _
    simp only [iSup_chain_eq_ωSup]
    exact iSup_chain_eq_ωSup R
  have eC : ⨆ (j) (i), d i j = ωSup C := by
    change ⨆ j, ⨆ i, (col j) i = _
    simp only [iSup_chain_eq_ωSup]
    exact iSup_chain_eq_ωSup C
  rw [eR, eC]
  refine le_antisymm (ωSup_le _ _ fun i => ωSup_le _ _ fun j => ?_)
    (ωSup_le _ _ fun j => ωSup_le _ _ fun i => ?_)
  · exact (le_ωSup (col j) i).trans (le_ωSup C j)
  · exact (le_ωSup (row i) j).trans (le_ωSup R i)

include hi hj in
theorem ωSup_ωSup_eq_ωSup_diag : ⨆ (i) (j), d i j = ⨆ i, d i i := by
  let row : ℕ → Chain α := fun i => ⟨d i, hj i⟩
  let R : Chain α := ⟨fun i => ωSup (row i), fun i i' hii' =>
    ωSup_le _ _ fun j => (hi j hii').trans (le_ωSup (row i') j)⟩
  let D : Chain α := ⟨fun i => d i i, fun i j hij => (hi i hij).trans (hj j hij)⟩
  have eR : ⨆ (i) (j), d i j = ωSup R := by
    change ⨆ i, ⨆ j, (row i) j = _
    simp only [iSup_chain_eq_ωSup]
    exact iSup_chain_eq_ωSup R
  have eD : ⨆ i, d i i = ωSup D := iSup_chain_eq_ωSup D
  rw [eR, eD]
  refine le_antisymm (ωSup_le _ _ fun i => ωSup_le _ _ fun j => ?_)
    (ωSup_le _ _ fun i => ?_)
  · exact ((hi j (le_max_left i j)).trans (hj _ (le_max_right i j))).trans
      (le_ωSup D (max i j))
  · exact (le_ωSup (row i) i).trans (le_ωSup R i)

end DoubleChain
