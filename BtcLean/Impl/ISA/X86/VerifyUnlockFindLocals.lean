import BtcLean.Impl.ISA.X86.VerifyUnlockFindReads

/-!
  # Bytes and size of the deletion result

  The inline script stores its count in the upper half of
  the last cleared word. The copy loop also uses a separate
  current size and a direct pointer to its destination.

  Checked claims:
  * Both size fields start at zero and the result is empty.
  * The first cursor points to OP_DUP in the original script.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Deletion
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

/-- The copy loop uses the input cursor, the inline result, its data
pointer and a separate four-byte size spill. -/
structure FindLocals (m : Memory) (cursor : Word) (bytes : List UInt8) : Prop where
  /-- The current input address is passed by reference to GetScriptOp. -/
  input : readLE m (findSP + 72) 8 = cursor
  /-- The direct result starts at +80. -/
  storage : readLE m (findSP + 24) 8 = findSP + 80
  /-- The size spill counts the bytes already copied. -/
  spill : readLE m (findSP + 8) 4 = word bytes.length
  /-- The output object itself records the same count. -/
  count : readLE m (findSP + 108) 4 = word bytes.length
  /-- The data area contains exactly the retained prefix. -/
  output : Core.ScriptRange m (findSP + 80) (findSP + 80 + word bytes.length) bytes

/-- Both counters initially read zero and the cursor is at the first
locking opcode. No byte read is needed from the empty result. -/
theorem FindLocals.start (m : Memory) :
    FindLocals (loopMemory (started m findSP scriptCode) findSP) scriptCode [] := by
  have top : readLE (loopMemory (started m findSP scriptCode) findSP) (findSP + 104) 8 = 0 := by
    simp (disch := first | apply separate <;> decide | fail) only
      [loopMemory, started, DisjointRead.read_store, Scan.read_eight]
  constructor
  · simp (disch := first | apply separate <;> decide | fail) only
      [loopMemory, started, DisjointRead.read_store, Scan.read_eight]
  · exact Scan.read_eight _ _ _
  · rw [loopMemory, DisjointRead.read_store (separate (by decide) (by decide) (by decide)),
      ← Next.readFour, Btcd.RiscV.readLE_store32]
    rfl
  · rw [← Next.readFour]
    exact congrArg (BitVec.zeroExtend 64)
      (Eval.Hash.readHalves.2.trans (congrArg (fun v : Word => (v >>> 32).truncate 32) top))
  · exact ⟨rfl, by decide, by simp⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
