import BtcLean.Impl.ISA.RV64.EvalDupHashStorage

/-!
  # The second handler on the RV64 Core key-hash path

  The interpreter continues with the heap returned by OP_DUP.
  The reader and the count store leave the original signature
  and both key buffers live.

  Checked claims:
  * The second read and dispatch preserve the base version and saved arguments.
  * Execution reaches the linked OP_HASH160 handler with two
    charged operations and the original suffix intact.
  * The fields needed by the next reader remain initialized.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload.Sequence (Context Inherited Images)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop}
  {bias base fn sp data stop guard canary array : Word} {r : Nat → Word}
  {s t u : State} {m heap out saved : Memory} {tail : List UInt8}
  {items : StackItems.Items} {count : Nat}

/-- These interpreter fields are read again when the next token
has a nonempty payload. The mask and both policy words survive
the operation count store. -/
def ReaderFields (m : Memory) (sp policy : Word) : Prop :=
  References m sp ∧ readLE m (sp + 64) 8 = enabledMask ∧
    readLE m (sp + 96) 8 = 0 ∧ readLE m (sp + 112) 8 = policy ∧
    Output.Header m (sp + 312) 0 0 0

/-- When the cursor denotes the second opcode of a key-hash
script, the linked reader and dispatcher reach the hash handler
without disturbing the occupied slots or the remaining bytes. The
references, mask, policy, empty data vector and external reads
survive as well. -/
theorem enterHashKeeping
    (ctx : Context p live m r bias fn sp guard canary data stop (118 :: 169 :: tail))
    (obj : Span live (r 11) 32) (low : DisjointRead (sp + -112) 112 (r 11) 32)
    (away : DisjointRead (r 10) 24 (r 11) 32)
    (loop : Waiting (bias + coreRV64EvalScriptBase) sp (data + 1) stop 1 1 r s)
    (exit : ExitFrame p saved s.mem (bias + coreRV64EvalScriptBase) sp guard canary r)
    (keep : Payload.CopiedReads live r sp m s.mem)
    (images : Images p live m s.mem) (mask : readLE s.mem (sp + 64) 8 = enabledMask)
    (stack : Inherited p live s.mem r items array count)
    (rest : ScriptRange s.mem (data + 1) stop (169 :: tail))
    (table : Text.Mapped (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch m)
    (span : Span live (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size)
    (child : DisjointRead (sp + -112) 112 (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size)
    (safe : Numeric.SeparateData r sp (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size)
    (gap : DisjointRead (r 10) 24 (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size)
    (read : DataAccess p.readable
      (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64 + 360) 4)
    (carry : Bool := false) :
    let base := bias + coreRV64EvalScriptBase
    CheckedArrives p s (fun u =>
      WithInputs carry (u.pc = base + 1630)
        (u.regs 21 = s.regs 21 ∧ SigKept sp s.mem u.mem) ∧
      u.regs 11 = 169 ∧ u.regs 12 = 169 ∧
      Payload.Sequence.Registers r sp stop 1 u.regs ∧
      readLE u.mem (sp + 208) 8 = data + 2 ∧ readLE u.mem (sp + 72) 8 = 2 ∧
      readLE u.mem (sp + 204) 4 = 169 ∧ ExitFrame p saved u.mem base sp guard canary r ∧
      Inherited p live u.mem r items array count ∧ ScriptRange u.mem (data + 2) stop tail ∧
      Payload.CopiedReads live r sp m u.mem ∧ ReaderFields u.mem sp (r 12 &&& 64)) := by
  obtain ⟨t, path, decoded, outside, ⟨enabled, s5, slots⟩, frame⟩ :=
    readHash ctx obj low away loop exit keep images mask true
  have mapped := tableAfterRead table span child safe gap keep outside
  obtain ⟨u, route, ⟨target, ver⟩, mem, arg, op, regs, cursor, charge, opcode, done⟩ :=
    dispatchHash ctx.prog decoded enabled frame mapped safe read true
  have args : SigKept sp s.mem u.mem := by
    rw [mem]
    simpa (disch := decide) only [SigKept, charged, DisjointRead.read_field] using slots
  refine ⟨u, path.trans route, WithInputs.intro target ⟨ver.trans s5, args⟩,
    arg, op, regs, cursor, charge, opcode, done, ?_⟩
  rw [mem]
  obtain ⟨items', suffix⟩ := hashStorage ctx stack rest outside
  obtain ⟨_, _, _, _, _, _, _, refs, depth, _, minimal, _, _, empty⟩ := decoded
  refine ⟨items', suffix, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a n held below above clear
    exact ((above.storeField 72 8 (by decide)).read_store _ _).trans
      ((outside _ _ (clearSlots below above)).trans (keep _ _ held below above clear))
  · simp (disch := decide) only [charged, References, DisjointRead.read_field]
    exact refs
  · rw [charged, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact enabled
  · rw [charged, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact depth
  · rw [charged, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact minimal
  exact empty.after fun i hi =>
    ((DisjointRead.atOffsets sp (dst := 72) (src := 312) (width := 8) (count := 24)
      (by decide)).field i 8 hi).read_store _ _

/-- When the cursor denotes the second opcode of a key-hash
script, the linked reader and dispatcher reach the hash handler
without disturbing the occupied slots or the remaining bytes. -/
theorem enterHash
    (ctx : Context p live m r bias fn sp guard canary data stop (118 :: 169 :: tail))
    (obj : Span live (r 11) 32) (low : DisjointRead (sp + -112) 112 (r 11) 32)
    (away : DisjointRead (r 10) 24 (r 11) 32)
    (loop : Waiting (bias + coreRV64EvalScriptBase) sp (data + 1) stop 1 1 r s)
    (exit : ExitFrame p saved s.mem (bias + coreRV64EvalScriptBase) sp guard canary r)
    (keep : Payload.CopiedReads live r sp m s.mem)
    (images : Images p live m s.mem) (mask : readLE s.mem (sp + 64) 8 = enabledMask)
    (stack : Inherited p live s.mem r items array count)
    (rest : ScriptRange s.mem (data + 1) stop (169 :: tail))
    (table : Text.Mapped (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch m)
    (span : Span live (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size)
    (child : DisjointRead (sp + -112) 112 (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size)
    (safe : Numeric.SeparateData r sp (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size)
    (gap : DisjointRead (r 10) 24 (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size)
    (read : DataAccess p.readable
      (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64 + 360) 4) :
    let base := bias + coreRV64EvalScriptBase
    CheckedArrives p s (fun u =>
      u.pc = base + 1630 ∧ u.regs 11 = 169 ∧ u.regs 12 = 169 ∧
      Payload.Sequence.Registers r sp stop 1 u.regs ∧
      readLE u.mem (sp + 208) 8 = data + 2 ∧ readLE u.mem (sp + 72) 8 = 2 ∧
      readLE u.mem (sp + 204) 4 = 169 ∧ ExitFrame p saved u.mem base sp guard canary r ∧
      Inherited p live u.mem r items array count ∧ ScriptRange u.mem (data + 2) stop tail) := by
  obtain ⟨u, run, pc, arg, op, regs, cursor, charge, opcode, frame, slots, rest', _⟩ :=
    enterHashKeeping ctx obj low away loop exit keep images mask stack rest table span
      child safe gap read
  exact ⟨u, run, pc, arg, op, regs, cursor, charge, opcode, frame, slots, rest'⟩

end BtcLean.Impl.ISA.RV64.Eval.Dup
