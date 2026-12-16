import BtcLean.Impl.ISA.X86.VerifyUnlockLiteralStored

/-!
  # The x86-64 interpreter frame after publishing the commitment

  The spare insertion spills at +112 before resetting the active
  byte. The opcode position and byte cursor occupy separate words.

  Checked claims:
  * The original frame, source script, position and advanced cursor
    survive insertion, along with both pending script opcodes.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader payload)
open Core.StackItems (withRegion)
open Eval.Payload.Sequence (occupied)

variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

open Eval.Payload (SpareInputs SpareStack SpareCalls SpareReady withBuffer spareLive)
open Eval.Payload.Sequence (inserting spareKept)
open StackCopy (DataAllocation)

variable {loop ready copied placed : State} {dst : Word}

private theorem external (h : LiteralPush hash array items ready placed)
    (slots : DataAllocation (inserting live (reader 20) 20 items) permissions array 96)
    (safe : External a n) : readLE placed.mem a n = readLE ready.mem a n :=
  h.kept slots (safe.1.1.mono fun _ h => .inl (.inl h))
    (safe.2.storeField 4080 24 (by decide)) (safe.1.2.2.1.storeField 112 8 (by decide))
    (safe.1.2.2.1.storeField 1984 24 (by decide))

private theorem slot (h : LiteralPush hash array items ready placed)
    (slots : DataAllocation (inserting live (reader 20) 20 items) permissions array 96)
    (off : Word) (j : Nat) (fits : off.toNat + j ≤ 1856)
    (away : off.toNat + j ≤ 112 ∨ 120 ≤ off.toNat) :
    readLE placed.mem (sp + off) j = readLE ready.mem (sp + off) j := by
  have lo : DisjointRead (sp - 24) 24 sp 1856 := separate (by decide) (by decide) (by decide)
  have hi : DisjointRead (sp + 1984#64) 24 sp 1856 :=
    separate (by decide) (by decide) (by decide)
  apply h.kept slots
  · have span : Span live sp 1856 := held (by decide)
    apply Span.mono (by simpa using span.field off.toNat j fits)
    exact fun _ h => .inl (.inl h)
  · simpa using lo.field off.toNat j fits
  · apply DisjointRead.atOffsets sp
    intro i
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    norm_num
    omega
  simpa using hi.field off.toNat j fits

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The interpreter retains the same control words, position, script
and cursor through the allocator, copy and four publication stores. -/
theorem LiteralPush.updated
    (h : LiteralPush hash array items ready placed)
    (prior : LiteralReady hash array items loop ready) (size : hash.length = 20) :
    LiteralFrame hash placed.mem ∧
    readLE placed.mem (sp + 108#64) 4 = readLE loop.mem (sp + 108#64) 4 ∧
    readLE placed.mem (sp + 184#64) 8 = data + 23 ∧
    Core.ScriptRange placed.mem (data + 23) (data + 25) [136, 172] := by
  obtain ⟨_, slots, _⟩ := prior.stack.storage.2.1.withReader prior.stack.storage.2.2
    (prior.space size)
  refine ⟨prior.frame.after (fun _ _ fits away _ _ => slot h slots _ _ fits (by omega))
    (fun _ _ safe => external h slots safe),
    (slot h slots _ _ (by decide) (by decide)).trans prior.pos,
    (slot h slots _ _ (by decide) (by decide)).trans prior.iter, prior.rest.after ?_⟩
  intro i hi
  have src : External (data + 23) 2 :=
    ⟨⟨held (by decide), separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide),
      fun _ => separate (by decide) (by decide) (by decide)⟩,
      separate (by decide) (by decide) (by decide)⟩
  have eq := external h slots ⟨src.1.field i 1 hi, src.2.field i 1 hi⟩
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
