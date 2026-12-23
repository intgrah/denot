/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Denot.Chapter2

/-! -/

@[expose] public section

open OmegaCompletePartialOrder

variable {D E : Type*} [Domain D]

/-! Theorem 17 (Scott induction) -/
theorem scott_induction {f : D →o D} {p : D → Prop}
    (h_bot : p ⊥)
    (h_chain : ∀ (c : Chain D), (∀ n, p (c n)) → p (ωSup c))
    (h_stable : ∀ d, p d → p (f d)) :
    p (fix f) := by
  apply h_chain (fixedPoints.iterateChain f ⊥ bot_le)
  intro n
  induction n with
  | zero => exact h_bot
  | succ n ih =>
      change p (f^[n + 1] ⊥)
      rw [Function.iterate_succ_apply']
      exact h_stable _ ih

/-! A predicate is *chain-closed* (admissible) if it is closed under lubs of chains. -/
def ChainClosed (p : D → Prop) : Prop := ∀ (c : Chain D), (∀ n, p (c n)) → p (ωSup c)

/-! Proposition 18 (Basic chain-closed relations) — `x ≤ y` and `x = y` on `D × D`. -/
theorem chainClosed_le : ChainClosed (fun p : D × D => p.1 ≤ p.2) := by
  intro c h
  change ωSup (c.map OrderHom.fst) ≤ ωSup (c.map OrderHom.snd)
  exact ωSup_le_ωSup_of_le (fun n => ⟨n, h n⟩)

theorem chainClosed_eq : ChainClosed (fun p : D × D => p.1 = p.2) := by
  intro c h
  change ωSup (c.map OrderHom.fst) = ωSup (c.map OrderHom.snd)
  congr 1
  ext n
  exact h n

/-! Proposition 19 (Inverse image and substitution). -/
theorem ChainClosed.comp {p : E → Prop} [Domain E] (f : D →𝒄 E) (hp : ChainClosed p) :
    ChainClosed (p ∘ f) := by
  intro c h
  change p (f (ωSup c))
  rw [f.continuous]
  exact hp (c.map f.toOrderHom) h

/-! Proposition 20 (Logical operations) — ∩ and ∪. -/
theorem ChainClosed.and {p q : D → Prop} (hp : ChainClosed p) (hq : ChainClosed q) :
    ChainClosed (fun d => p d ∧ q d) :=
  fun c h => ⟨hp c fun n => (h n).1, hq c fun n => (h n).2⟩

/-! Arbitrary intersection. -/
theorem ChainClosed.iInter {ι : Type*} {p : ι → D → Prop} (h : ∀ i, ChainClosed (p i)) :
    ChainClosed (fun d => ∀ i, p i d) :=
  fun c hc i => h i c fun n => hc n i
