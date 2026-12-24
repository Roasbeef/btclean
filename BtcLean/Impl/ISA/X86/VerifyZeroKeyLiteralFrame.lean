import BtcLean.Impl.ISA.X86.VerifyZeroKeyHashKeep
import BtcLean.Impl.ISA.X86.VerifyUnlockLiteralSource
import BtcLean.Impl.ISA.X86.VerifyUnlockLiteralFrame

/-!
  # Reader state at the literal push after the empty key

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The frame keeps the original caller, flag projections and reader inputs through each write.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader payload)
open Core.StackItems (withRegion)
open Eval.Payload.Sequence (occupied)

variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- These interpreter fields are independent of the mutable push
vector, cursor, opcode position and active-branch spill. -/
structure ZeroKeyLiteralFrame (hash : List UInt8) (m : Memory) : Prop where
  /-- External fields retain the linked interpreter input. -/
  source : Source hash m
  /-- The interpreter text remains loaded. -/
  image : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript m
  /-- The original interpreter link, guard and saved registers remain. -/
  saved : ∃ r, Eval.Retained permissions m sp 0x6000 (coreAMD64VerifyScriptBase + 523) r
  /-- Both reader outputs refer to the local frame. -/
  refs : Eval.References m sp
  /-- There are no pending conditionals. -/
  depth : (readLE m (sp + 96#64) 4).truncate 32 = 0
  /-- Only OP_DUP and OP_HASH160 are charged so far. -/
  ops : (readLE m (sp + 100#64) 4).truncate 32 = 2
  /-- Minimal push policy is disabled. -/
  minimal : (readLE m (sp + 68#64) 4).truncate 32 = 0
  /-- The end of the original script remains fixed. -/
  last : readLE m (sp + 144#64) 8 = data + 25
  /-- The status pointer still addresses the caller's slot. -/
  status : readLE m (sp + 152#64) 8 = registers 9
  /-- The original main stack is active. -/
  main : readLE m (sp + 160#64) 8 = sp + 1984#64
  /-- The script runs in base mode. -/
  version : (readLE m (sp + 168#64) 4).truncate 32 = 0
  /-- The saved version check succeeded. -/
  one : readLE m (sp + 66#64) 1 = 1
  /-- The alternate stack has no backing allocation. -/
  alt : readLE m (sp + 320#64) 8 = 0 ∧ readLE m (sp + 328#64) 8 = 0

/-- The locking frame survives changes to the opcode, reader, cursor,
position, active spill and storage outside the protected regions. -/
theorem ZeroKeyLiteralFrame.after (frame : ZeroKeyLiteralFrame hash m)
    (same : ∀ (off : Word) (j : Nat), off.toNat + j ≤ 1856 →
      (off.toNat + j ≤ 108 ∨ 120 ≤ off.toNat) →
      (off.toNat + j ≤ 180 ∨ 192 ≤ off.toNat) →
      (off.toNat + j ≤ 288 ∨ 312 ≤ off.toNat) →
      readLE heap (sp + off) j = readLE m (sp + off) j)
    (keep : ∀ a n, External a n → readLE heap a n = readLE m a n) :
    ZeroKeyLiteralFrame hash heap := by
  obtain ⟨r, saved⟩ := frame.saved
  refine ⟨frame.source.after keep, externalCode keep frame.image
    (executable (by decide) (by decide +kernel)) (held (by decide +kernel)),
    ⟨r, saved.after (fun _ h k => same _ _ (by omega) (by omega) (by omega)
      (by omega)) (keep _ _ externalGuard)
      (same _ _ (by decide) (by decide) (by decide) (by decide))⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := decide) only [Eval.References, same]
  · exact frame.refs
  · exact frame.depth
  · exact frame.ops
  · exact frame.minimal
  · exact frame.last
  · exact frame.status
  · exact frame.main
  · exact frame.version
  · exact frame.one
  exact frame.alt

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
