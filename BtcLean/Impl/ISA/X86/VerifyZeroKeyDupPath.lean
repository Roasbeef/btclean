import BtcLean.Impl.ISA.Spend.ZeroKeyPair
import BtcLean.Impl.ISA.X86.VerifyZeroKeyDup

/-!
  # Duplicating an empty key on x86-64

  The interpreter returns the original signature, the null key and a
  null duplicate in chronological slot order. The saved pair keeps
  its own signature when the caller selected P2SH.

  Checked claims:
  * Every admitted signature and empty key reaches the linked OP_DUP continuation.
  * Both saved and active signatures use disjoint intervals.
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
open Eval.Payload.Initial (zeroKeyItems)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {signature sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

open Eval.Payload.Initial (WithZeroKey Published)
variable {tail : List UInt8}

/-- The complete first interpreter path tied to the installed caller memory. -/
def ZeroKeyEntry (flags : Script.Flags) (signature : List UInt8) (m : Memory) (t : State) : Prop :=
  ∃ s back last,
    CheckedTrace permissions ⟨coreAMD64VerifyScriptBase, flagRegisters flags,
      .unknown, m, 0x6000⟩ s ∧
    UnlockingCall coreAMD64VerifyScriptBase sp 0x6000 0xc0ffee (flagRegisters flags) m s ∧
    WithZeroKey signature (s.regs 7) s back ∧ CheckedTrace permissions back last ∧
    firstDecode (parcels last.mem last.pc) 15 = some (.ret, 1) ∧ CheckedStep permissions last t ∧
    Published permissions live s.regs sp low 0x6000 (flagRegisters flags 9)
      (coreAMD64VerifyScriptBase + 324) (Core.SequencePool.headers 2) 2
        (zeroKeyItems signature) s.mem t

/-- A checked path from the installed caller through key duplication. -/
structure ZeroKeyThroughDup (flags : Script.Flags) (sig tail signature : List UInt8)
    (m : Memory) (s t u : State) : Prop where
  /-- The caller and both interpreter entries share the installed memory. -/
  start : ∃ b c, ZeroKeyEntry flags signature m b ∧ ZeroKeyStack flags signature m b ∧
    ZeroKeyJoined flags signature m b c ∧ CheckedTrace permissions c s
  /-- The second call supplies the actual locking script. -/
  lock : ZeroKeyLock flags signature (118 :: tail) m s
  /-- The first opcode read reaches the linked OP_DUP handler. -/
  run : ZeroKeyDispatched flags signature tail s t
  /-- The reached handler duplicates the upper item. -/
  copy : ZeroKeyDuplicated flags signature tail s t u
  /-- The original signature fits the element size limit. -/
  size : signature.length ≤ 520
  /-- The independently evaluated scriptSig gives the same items in top-first order. -/
  eval : ∀ checker, Script.eval flags .base checker 0 sig [] = .ok [[], signature]

/-- Either P2SH choice reaches the verified OP_DUP continuation with a null
key copy. -/
theorem duplicateZeroKey (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : ∃ op, Spend.ZeroKeyPush sig token op) (small : (118 :: tail).length ≤ 10000) :
    ∃ s t u, ZeroKeyThroughDup flags sig tail token.data
      (flagMemory m empty sig (118 :: tail)) s t u := by
  obtain ⟨b, c, s, path, first, join, call, lock⟩ := lockingZeroKey m empty flags seq small
  obtain ⟨t, run⟩ := lock.dispatch small
  obtain ⟨op, push⟩ := seq
  have bound := push.choose_spec.choose_spec.2.2.1
  obtain ⟨u, copy⟩ := run.duplicate lock first.earlier
  exact ⟨s, t, u, ⟨b, c, path.path, first, join, call⟩, lock, run, copy,
    bound, Spend.ZeroKeyPush.eval push flags⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
