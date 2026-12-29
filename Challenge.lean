module

public import Mathlib

/-! # Ballantine–Beck–Merca Conjecture 1(ii) (arXiv:2408.13346).
Definitions and target match Google DeepMind Formal Conjectures; only the proof hole is intentional.
Copyright 2026 The Formal Conjectures Authors. Licensed under Apache-2.0 (see LICENSE).
-/

@[expose] public section
namespace Arxiv.«2408.13346»

def pre (j : ℕ) {n : ℕ} (p : Nat.Partition n) : Multiset ℕ :=
  (p.parts.powersetCard j).map Multiset.prod

noncomputable def oddCount (j n : ℕ) : ℕ :=
  {m : Multiset ℕ | (∃ p : Nat.Partition n, pre j p = m) ∧ ∀ x ∈ m, Odd x}.ncard

noncomputable def distinctCount (j n : ℕ) : ℕ :=
  {m : Multiset ℕ | (∃ p : Nat.Partition n, pre j p = m) ∧ m.Nodup}.ncard

end Arxiv.«2408.13346»

namespace BBM2024
open Arxiv.«2408.13346»
theorem oddCount_three_ge_distinctCount_three (n : ℕ) (hn : 21 ≤ n) :
    distinctCount 3 n ≤ oddCount 3 n := by
  sorry
end BBM2024
