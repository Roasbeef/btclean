import BtcLean.Impl.ISA.X86.VerifyNullDup

/-!
  # The x86-64 key duplication from a null signature

  The interpreter returns the original null slot, original key and
  a newly allocated duplicate in chronological slot order. The saved
  pair retains its separate key when the caller selected P2SH.

  Checked claims:
  * Every admitted OP_0 and key reaches the linked OP_DUP continuation.
  * The two key objects use disjoint intervals.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.TokenizerImages
open StackItems (withItems withRegion Contents Backed restrictFresh)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {key sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

open Eval.Payload.Initial (KeyPath Published)
variable {tail : List UInt8}

/-- The complete first interpreter path tied to the installed caller memory. -/
def NullEntry (flags : Script.Flags) (key : List UInt8) (m : Memory) (t : State) : Prop :=
  ∃ s back last,
    CheckedTrace permissions ⟨coreAMD64VerifyScriptBase, flagRegisters flags,
      .unknown, m, 0x6000⟩ s ∧
    UnlockingCall coreAMD64VerifyScriptBase sp 0x6000 0xc0ffee (flagRegisters flags) m s ∧
    KeyPath key s back ∧ CheckedTrace permissions back last ∧
    firstDecode (parcels last.mem last.pc) 15 = some (.ret, 1) ∧ CheckedStep permissions last t ∧
    Published permissions live s.regs sp low 0x6000 (flagRegisters flags 9)
      (coreAMD64VerifyScriptBase + 324) (Core.SequencePool.headers 2) 2
        [(0, []), (keySlot, key)] s.mem t

/-- A checked path from the installed caller through key duplication. -/
structure NullThroughDup (flags : Script.Flags) (sig tail key : List UInt8)
    (m : Memory) (s t u : State) : Prop where
  /-- The caller and both interpreter entries share the installed memory. -/
  start : ∃ b c, NullEntry flags key m b ∧ NullStack flags key m b ∧
    NullJoined flags key m b c ∧ CheckedTrace permissions c s
  /-- The second call supplies the actual locking script. -/
  lock : NullLock flags key (118 :: tail) m s
  /-- The first opcode read reaches the linked OP_DUP handler. -/
  run : NullDispatched flags key tail s t
  /-- The reached handler duplicates the upper item. -/
  copy : NullDuplicated flags key tail s t u
  /-- The copied key occupies an independent interval. -/
  disjoint : DisjointRead keySlot key.length (Core.SequencePool.payload 2) key.length
  /-- The original key is nonempty and fits the element size limit. -/
  size : 0 < key.length ∧ key.length ≤ 520
  /-- The independently evaluated scriptSig gives the same items in top-first order. -/
  eval : ∀ checker, Script.eval flags .base checker 0 sig [] = .ok [key, []]

/-- Either P2SH choice reaches the verified OP_DUP continuation with a fresh key copy. -/
theorem duplicateNull (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.EmptySignaturePush sig token) (small : (118 :: tail).length ≤ 10000) :
    ∃ s t u, NullThroughDup flags sig tail token.data
      (flagMemory m empty sig (118 :: tail)) s t u := by
  obtain ⟨b, c, s, path, first, join, call, lock⟩ := lockingNull m empty flags seq small
  obtain ⟨t, run⟩ := lock.dispatch small
  obtain ⟨pos, bound⟩ := seq.bounds
  obtain ⟨u, copy⟩ := run.duplicate lock first.earlier pos bound
  have top := copy.main.storage.2.1.tail
  exact ⟨s, t, u, ⟨b, c, path.path, first, join, call⟩, lock, run, copy,
    (top.head pos).apart (itemSpan top.tail (by simp) pos), ⟨pos, bound⟩, seq.eval flags⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
