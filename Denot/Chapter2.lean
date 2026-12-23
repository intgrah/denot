/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Denot.Chapter1

/-! -/

@[expose] public section

open OmegaCompletePartialOrder

/-! Definition 11 (Discrete cpo) — the equality-order on `X` is a partial order, and a cpo.
We use a `Discrete` wrapper to avoid clashes with existing partial-order instances on `X`. -/
def Discrete (X : Type*) : Type _ := X

namespace Discrete

variable {X : Type*}

instance : PartialOrder (Discrete X) where
  le := Eq
  le_refl := Eq.refl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

noncomputable instance : OmegaCompletePartialOrder (Discrete X) where
  ωSup c := c 0
  le_ωSup c n := (c.monotone' (Nat.zero_le n) : (c 0 : Discrete X) = c n).symm
  ωSup_le _ _ h := h 0

end Discrete

/-! Definition 12 (Flat domain) — `X⊥` for any `X`, using `Part X`. -/
noncomputable instance Part.instDomain (X : Type*) : Domain (Part X) where

/-! Definition 13 (Binary product of two orders). -/
example {D₁ D₂ : Type*} [PartialOrder D₁] [PartialOrder D₂] (a b : D₁ × D₂) :
    a ≤ b ↔ a.1 ≤ b.1 ∧ a.2 ≤ b.2 := Iff.rfl

/-! Proposition 8 (Products preserve lubs and least element). Mathlib provides
the OCPO instance and `Prod.instOrderBot`; combine them. -/
noncomputable instance Prod.instDomain
    {D₁ D₂ : Type*} [Domain D₁] [Domain D₂] : Domain (D₁ × D₂) where

/-! Definition 14 (General product of posets). -/
example {ι : Type*} {α : ι → Type*} [∀ i, PartialOrder (α i)] (f g : ∀ i, α i) :
    f ≤ g ↔ ∀ i, f i ≤ g i := Iff.rfl

/-! Proposition 12 (General products of cpos and domains) — combine pointwise OCPO and OrderBot. -/
noncomputable instance Pi.instDomain
    {ι : Type*} {α : ι → Type*} [∀ i, Domain (α i)] : Domain (∀ i, α i) where

/-! Definition 15 (Cpo/domain of continuous functions) — mathlib's `ContinuousHom`.
The ω-CPO is provided by mathlib; we add `OrderBot` and combine into `Domain`. -/
noncomputable instance ContinuousHom.instOrderBot
    {α β : Type*} [OmegaCompletePartialOrder α] [OmegaCompletePartialOrder β] [OrderBot β] :
    OrderBot (α →𝒄 β) where
  bot := ContinuousHom.const ⊥
  bot_le f x := by change ⊥ ≤ f x; exact bot_le

noncomputable instance ContinuousHom.instDomain
    {α β : Type*} [OmegaCompletePartialOrder α] [Domain β] : Domain (α →𝒄 β) where

/-! Proposition 10 (Projections and pairing). Mathlib: `OrderHom.fst`, `OrderHom.snd`,
`OrderHom.prod`. The continuous versions: -/
def ContinuousHom.fst {D₁ D₂ : Type*} [OmegaCompletePartialOrder D₁]
    [OmegaCompletePartialOrder D₂] : (D₁ × D₂) →𝒄 D₁ where
  toFun := Prod.fst
  monotone' _ _ h := h.1
  map_ωSup' _ := rfl

def ContinuousHom.snd {D₁ D₂ : Type*} [OmegaCompletePartialOrder D₁]
    [OmegaCompletePartialOrder D₂] : (D₁ × D₂) →𝒄 D₂ where
  toFun := Prod.snd
  monotone' _ _ h := h.2
  map_ωSup' _ := rfl

def ContinuousHom.pair {D D₁ D₂ : Type*} [OmegaCompletePartialOrder D]
    [OmegaCompletePartialOrder D₁] [OmegaCompletePartialOrder D₂]
    (f : D →𝒄 D₁) (g : D →𝒄 D₂) : D →𝒄 (D₁ × D₂) where
  toFun d := (f d, g d)
  monotone' _ _ h := ⟨f.monotone h, g.monotone h⟩
  map_ωSup' c := by
    ext
    · exact f.map_ωSup' c
    · exact g.map_ωSup' c

/-! Proposition 13 (Evaluation) — mathlib's `ContinuousHom.Prod.apply`. -/
noncomputable abbrev ContinuousHom.eval {D E : Type*} [OmegaCompletePartialOrder D]
    [OmegaCompletePartialOrder E] : ((D →𝒄 E) × D) →𝒄 E := ContinuousHom.Prod.apply

/-! Proposition 14 (Currying). -/
noncomputable def ContinuousHom.curry {A B C : Type*} [OmegaCompletePartialOrder A]
    [OmegaCompletePartialOrder B] [OmegaCompletePartialOrder C] (f : (A × B) →𝒄 C) :
    B →𝒄 (A →𝒄 C) where
  toFun b := f.comp (ContinuousHom.pair ContinuousHom.id (ContinuousHom.const b))
  monotone' _ _ hb a := f.monotone ⟨le_refl a, hb⟩
  map_ωSup' c := by
    ext a
    have hL : (f.comp (ContinuousHom.pair ContinuousHom.id (ContinuousHom.const (ωSup c)))) a
        = (f.comp (ContinuousHom.pair (ContinuousHom.const a) ContinuousHom.id)) (ωSup c) := rfl
    rw [hL, (f.comp (ContinuousHom.pair (ContinuousHom.const a) ContinuousHom.id)).continuous]
    rfl

/-! Proposition 16 (Continuity of the fixed point operator). Mathlib provides the iteration
chain and the proof that its ωSup is a fixed point. -/
noncomputable def fix {α : Type*} [Domain α] (f : α →o α) : α :=
  ωSup (fixedPoints.iterateChain f ⊥ bot_le)

theorem fix_eq {α : Type*} [Domain α] (f : α →𝒄 α) : f (fix f.toOrderHom) = fix f.toOrderHom :=
  fixedPoints.ωSup_iterate_mem_fixedPoint f ⊥ bot_le

namespace ContinuousHom

variable {D : Type*} [Domain D]

theorem iterate_bot_mono {f g : D →𝒄 D} (h : f ≤ g) :
    ∀ n, f.toOrderHom^[n] ⊥ ≤ g.toOrderHom^[n] ⊥
  | 0 => le_refl ⊥
  | n + 1 => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ContinuousHom.apply_mono h (iterate_bot_mono h n)

theorem fix_eq_iSup (f : D →o D) : fix f = ⨆ n, f^[n] ⊥ :=
  (iSup_chain_eq_ωSup (fixedPoints.iterateChain f ⊥ bot_le)).symm

theorem ωSup_apply_eq (c : Chain (D →𝒄 D)) (y : D) :
    (ωSup c) y = ⨆ j, (c j) y :=
  (iSup_chain_eq_ωSup ((c.map ContinuousHom.toMono).map (OrderHom.apply y))).symm

theorem ωSup_ωSup_apply (c : Chain (D →𝒄 D)) (g : Chain D) :
    (ωSup c) (ωSup g) = ⨆ k, (c k) (g k) := by
  rw [ωSup_apply_eq,
    show (⨆ j, (c j) (ωSup g)) = ⨆ j, ⨆ k, (c j) (g k) from
      congrArg iSup (funext fun j => by
        rw [(c j).continuous]
        exact (iSup_chain_eq_ωSup (g.map (c j).toOrderHom)).symm)]
  exact ωSup_ωSup_eq_ωSup_diag
    (fun k _ _ hjj' => ContinuousHom.apply_mono (c.monotone hjj') (le_refl (g k)))
    (fun j _ _ hkk' => (c j).monotone (g.monotone hkk'))

def Col (c : Chain (D →𝒄 D)) (n : ℕ) : Chain D :=
  ⟨fun k => (c k).toOrderHom^[n] ⊥, fun _ _ hkk' => iterate_bot_mono (c.monotone hkk') n⟩

theorem iterate_eq (c : Chain (D →𝒄 D)) :
    ∀ n, (ωSup c).toOrderHom^[n] ⊥ = ωSup (Col c n)
  | 0 => by
      change (⊥ : D) = ωSup (Col c 0)
      exact le_antisymm bot_le (ωSup_le _ _ fun _ => le_refl ⊥)
  | n + 1 => by
      rw [Function.iterate_succ_apply', iterate_eq c n]
      change (ωSup c) (ωSup (Col c n)) = ωSup (Col c (n + 1))
      rw [ωSup_ωSup_apply c (Col c n), ← iSup_chain_eq_ωSup (Col c (n + 1))]
      exact congrArg iSup (funext fun k => (Function.iterate_succ_apply' (c k).toOrderHom n ⊥).symm)

theorem fix_ωSup (c : Chain (D →𝒄 D)) :
    fix (ωSup c).toOrderHom = ⨆ k, fix (c k).toOrderHom := by
  rw [fix_eq_iSup,
    show (⨆ k, fix (c k).toOrderHom) = ⨆ k, ⨆ n, (c k).toOrderHom^[n] ⊥ from
      congrArg iSup (funext fun k => fix_eq_iSup (c k).toOrderHom),
    show (⨆ n, (ωSup c).toOrderHom^[n] ⊥) = ⨆ n, ⨆ k, (c k).toOrderHom^[n] ⊥ from
      congrArg iSup (funext fun n => (iterate_eq c n).trans (iSup_chain_eq_ωSup (Col c n)).symm)]
  exact ωSup_ωSup_comm
    (fun k => (fixedPoints.iterateChain (c k).toOrderHom ⊥ bot_le).monotone')
    (fun _ _ _ hkk' => iterate_bot_mono (c.monotone hkk') _)

noncomputable def fix : (D →𝒄 D) →𝒄 D where
  toFun f := _root_.fix f.toOrderHom
  monotone' f g h := by
    change ωSup (fixedPoints.iterateChain f.toOrderHom ⊥ bot_le)
        ≤ ωSup (fixedPoints.iterateChain g.toOrderHom ⊥ bot_le)
    exact ωSup_le_ωSup_of_le fun n => ⟨n, iterate_bot_mono h n⟩
  map_ωSup' c := by
    rw [fix_ωSup c, ← iSup_chain_eq_ωSup]
    rfl

end ContinuousHom
