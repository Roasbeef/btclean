import BtcLean.Impl.ISA.RV64.EvalPayloadExcessPath

/-!
  # Capacity before the RV64 depth failure

  Checked claims:
  * The first 1000 insertions occupy a 1024-slot allocation.
  * The next insertion therefore cannot trigger reallocation.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Excess

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Verify (report)
open Sequence
open StackItems (Items withItems withRegion Contents Owned)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap count n k j : Nat}
  {token : Script.Token} {op : UInt8} {program tail rest suffix bytes : List UInt8}
  {items : Items} {tokens : List Script.Token}


private def Sized (d count : Nat) : Prop :=
  d ≤ count ∧ count < 2 * d ∧ ∃ k : Nat, count = 2 ^ k

private theorem sizes {x y : Point}
    (path : Relation.ReflTransGen (Edge p live response base fn sp) x y)
    (start : Sized x.items.length x.count) : Sized y.items.length y.count := by
  induction path with
  | refl => exact start
  | tail _ step ih =>
    rename_i u v _
    obtain ⟨_, _, _, _, _, _, ⟨_, place, _⟩, order, _⟩ := step
    have len : v.items.length = u.items.length + 1 := by simp [order]
    obtain ⟨le, lt, k, pow⟩ := ih
    split at place
    · have eq := place.1
      refine ⟨by omega, by omega, k + 1, ?_⟩
      rw [pow_succ, ← pow]
      omega
    have eq := place.1
    exact ⟨by omega, by omega, k, eq.trans pow⟩

/-- The capacity doubles only at an occupied end. The tight
power-of-two bound forces 1024 slots at depth 1000. -/
theorem capacity
    (path : Reached p live response base fn sp s items array count buf cap t)
    (depth : items.length = 1000) : count = 1024 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, trace⟩ := path
  have size : Sized items.length count := sizes trace
    (show Sized 1 1 from ⟨by decide, by decide, 0, rfl⟩)
  obtain ⟨le, lt, k, pow⟩ := size
  by_cases small : k ≤ 9
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) small
    omega
  by_cases large : 11 ≤ k
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) large
    omega
  rw [pow, show k = 10 by omega]
  rfl

end BtcLean.Impl.ISA.RV64.Eval.Payload.Excess
