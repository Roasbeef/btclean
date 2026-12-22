import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupDup

/-!
  # Both flagged verifier branches through the first locking OP_DUP

  The original VerifyScript entry, two push results, conditional
  stack copy, second EvalScript entry and OP_DUP return use the
  same caller memory and the same pointer pair.

  Checked claims:
  * Any two complete data pushes reach the real locking OP_DUP at +6656.
  * Execution reaches +723 with two disjoint copies of the key.
  * The scriptSig result agrees with the independent base evaluator.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open Core.SplitScript (src)
open VerifyWitness (low)

variable {sig tail : List UInt8} {left right : Script.Token}

/-- A single execution from VerifyScript through the locking
OP_DUP records the scriptSig result and the independent key copy. -/
structure ThroughDup (flags : Script.Flags) (sig tail signature key : List UInt8)
    (ptr address : Word) (m : Memory) (s t u : State) : Prop where
  /-- The actual scriptSig execution, verifier branch and CALL lead to this entry. -/
  start : ∃ b c,
    UnlockedSequence permissions live respond 0 move sp low 0x6000 0xc0ffee src
      (src + word sig.length) (flagRegisters flags) .unknown m sig
      (Core.SequencePool.headers 2) 2 [(ptr, signature), (address, key)] b ∧
    FlagStack flags signature key ptr address m b ∧
    Joined flags signature key ptr address m b c ∧ CheckedTrace permissions c s
  /-- The checked call supplies the actual locking script. -/
  lock : Lock flags signature key (118 :: tail) ptr address m s
  /-- The first opcode read reaches the linked OP_DUP handler. -/
  run : Dispatched flags signature key tail ptr address s t
  /-- The reached handler duplicates the upper item. -/
  copy : Duplicated flags signature key tail ptr address s t u
  /-- The copied key occupies an independent interval. -/
  disjoint : DisjointRead address key.length (Core.SequencePool.payload 2) key.length
  /-- The independently evaluated scriptSig has the same stack in top-first order. -/
  eval : ∀ checker, Script.eval flags .base checker 0 sig [] = .ok [key, signature]

/-- A locking script starting with OP_DUP duplicates the key
from the reached scriptSig stack with or without a P2SH backup. -/
theorem duplicate (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.PushSequence sig [left, right]) (small : (118 :: tail).length ≤ 10000) :
    ∃ ptr address s t u, ThroughDup flags sig tail left.data right.data ptr address
      (flagMemory m empty sig (118 :: tail)) s t u := by
  obtain ⟨ptr, address, b, c, s, path, first, join, call, lock⟩ :=
    locking m empty flags seq small
  obtain ⟨t, run⟩ := lock.dispatch small
  obtain ⟨u, copy⟩ := run.duplicate lock first.earlier (seq.bounds right (by simp)).2
  have top := copy.main.storage.2.1.tail
  exact ⟨ptr, address, s, t, u, ⟨b, c, path, first, join, call⟩, lock, run, copy,
    top.head.2.apart (top.tail.span (by simp)),
    fun checker => Spend.eval_pushSequence flags checker seq
      (seq.pairLength.trans (by decide)) (by simp)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
