import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupLiteralFrame
import BtcLean.Impl.ISA.X86.VerifyUnlockLiteralState

/-!
  # Reader allocation with the P2SH backup live

  The reader keeps the entire four-slot array and all earlier
  payloads. The added interval protects the saved pair too.
  The allocator contract covers both short and oversized requests.

  Checked claims:
  * The legal reader slots and the large fallback both avoid the saved region.
  * The actual allocator reply preserves all of the enlarged live set.
  * The same read still satisfies the ordinary commitment contract.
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

open VerifyWitness (low)
open Core.SequencePool (reader Earlier)
open BtcLean.Impl.ISA.EvalImages
open StackItems (Items withRegion)

variable {items : Items} {loop ready : State} {hash : List UInt8}

/-- The active items, all four slots and the reserved backup
remain live during a read. -/
abbrev readLive (items : Items) :=
  withRegion (Eval.Payload.Sequence.occupied live (Core.SequencePool.headers 4) 4 items)
    vector 4096

/-- The live set used by a reader protects all earlier caller
ranges as well as the entire backup allocation. -/
theorem readLive.protect (items : Items) (x : Word) (h : reserved x) : readLive items x :=
  h.imp_left fun old => .inl (.inl old)

private theorem readerApart (pos : 0 < n) (bound : n < 2 ^ 31) :
    DisjointRead vector 4096 (reader n) n := by
  by_cases small : n ≤ 520
  · have addr := Core.SequencePool.reader_nat pos small
    exact separate (by decide) (by omega)
      (.inr (by change _ ≤ 0x4580000; omega))
  rw [reader, ite_eq_right pos.ne', ite_eq_right small]
  exact separate (by decide) (by change 0x10000000 + n ≤ 2 ^ 64; omega) (.inl (by decide))

/-- Every admissible reader allocation supplies fresh space outside
the active three-item stack and the saved verifier interval. -/
theorem readerRuntime (earlier : Earlier live items) (depth : items.length = 3)
    (loop : State) : Eval.Payload.Runtime permissions (readLive items) respond
      coreAMD64EvalScriptBase sp low loop := by
  intro call _ pc _ top link n pos bound arg
  refine ⟨_, readAt pc top link arg bound, VerifyPairExample.resumed _ _ _, ?_⟩
  exact StackItems.extendFresh (Core.SequencePool.reader_fresh (cap := 0) access
    (earlier.belowReader (by omega) (by decide)) (by decide) pos bound) (readerApart pos bound)

/-- Dropping the extra live interval retains the actual read and
records the extra frame fact separately. -/
theorem literalReadFrame
    (path : Eval.Payload.Allocated permissions (readLive items) respond
      coreAMD64EvalScriptBase sp low (reader 20) 20 loop ready)
    (state : Eval.Payload.Read permissions (readLive items) coreAMD64EvalScriptBase sp low
      0x6000 (registers 6) (data + 2) (reader 20) ⟨20, hash⟩ loop.mem ready)
    (supply : Supply ready.mem 3) :
    LiteralRead hash (Core.SequencePool.headers 4) items loop ready ∧
      LiteralKeeps loop.mem ready.mem := by
  obtain ⟨pc, tls, regs, keep, ok, opcode, iter, fresh, bytes⟩ := state
  refine ⟨⟨Eval.Numeric.ViaNew.restrict path (fun _ h => ⟨.inl h.1, h.2⟩),
    ⟨pc, tls, regs, ?_, ok, opcode, iter, ?_, bytes⟩, supply⟩, LiteralKeeps.reader ?_⟩
  · exact fun _ _ span => keep _ _ (span.mono fun _ h => .inl h)
  · exact StackItems.restrictFresh fresh (fun _ h => .inl h)
  exact fun _ _ span => keep _ _ (span.mono (readLive.protect items))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
