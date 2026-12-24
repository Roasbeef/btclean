import BtcLean.Impl.ISA.X86.VerifyNullFindShift

/-!
  # The next token boundary in the OP_0 search

  Checked claims:
  * The helper appends the retained interval before testing its next byte.
  * A bounded interval of the 25-byte program supplies that exact fragment.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open VerifyWitness (sp low)
open Eval.Deletion Eval.InlineInsert
open BtcLean.Script (payToPubKeyHashScript)

set_option maxRecDepth 65536

variable {hash key : List UInt8} {m heap : Memory} {array cursor data : Word}
  {r : Nat → Word} {bytes frag : List UInt8} {flags : Script.Flags}
  {i n h deleted : Nat} {origin start v u entry s t z stub back done out x y : State}
  {last first middle after : State}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- At +265 the cursor is ready for the next pattern comparison.
The result holds all bytes retained up to that position. -/
structure NullFindTest (hash : List UInt8) (r : Nat → Word)
    (cursor : Word) (bytes : List UInt8) (s : State) : Prop where
  /-- The next instruction reloads the physical pattern count. -/
  pc : s.pc = coreAMD64FindAndDeleteBase + 265
  /-- The stack pointer, guard base and direction flag are restored. -/
  frame : s.regs 4 = findSP ∧ s.fsBase = 0x6000 ∧ s.directionFlag = false
  /-- R13 holds the number of removals. -/
  removed : s.regs 13 = word 0
  /-- R14 addresses the original encoding object. -/
  pattern : s.regs 14 = pushObject
  /-- R15 remains the original script end. -/
  stop : s.regs 15 = scriptCode + 25
  /-- The two input scripts and all required images remain loaded. -/
  inputs : NullFindObjects hash s.mem
  /-- The guard, caller saves, script pointer and link remain intact. -/
  saved : FindSaved r s.mem
  /-- The current cursor and the whole retained prefix are available. -/
  locals : FindLocals s.mem cursor bytes

/-- Each fragment of the original script appends to the current output
before testing the following boundary, leaving both inputs intact. -/
theorem NullFindLoop.retain {i : Nat}
    (loop : NullFindLoop hash r (scriptCode + word i) cursor bytes s)
    (input : Core.ScriptRange s.mem (scriptCode + word i) cursor frag)
    (size : hash.length = 20) (room : bytes.length + frag.length ≤ 25)
    (within : i + frag.length ≤ 25) :
    ∃ t, FindCopied (scriptCode + word i) bytes.length frag.length s t ∧
      NullFindTest hash r cursor (bytes ++ frag) t := by
  have eq : cursor = scriptCode + word i + word frag.length := by
    rw [← input.distance, BitVec.add_comm (scriptCode + word i), BitVec.sub_add_cancel]
  obtain ⟨stub, back, moved⟩ := (show NullFindLoop hash r (scriptCode + word i)
    (scriptCode + word i + word frag.length) bytes s from eq ▸ loop).shift size room
  obtain ⟨t, steps, pc, tls, rsp, gone, pat, end', copied⟩ :=
    copyNullInterval moved loop.inputs size loop.locals.count room within
  have keep := moved.reads copied room
  exact ⟨t, ⟨stub, back, moved, steps, copied⟩, pc,
    ⟨rsp, tls, steps.direction.trans moved.shift.direction⟩,
    gone.trans loop.removed, pat.trans loop.pattern, end'.trans loop.stop,
    loop.inputs.afterReads keep size, keep.saved loop.saved,
    moved.append copied room within loop.locals input⟩

/-- Every in-bounds interval contains the exact requested bytes
and has the requested length. -/
theorem NullFindObjects.slice (input : NullFindObjects hash m)
    (size : hash.length = 20) (within : i + n ≤ 25) :
    (lockSlice hash i n).length = n ∧
      Core.ScriptRange m (lockAt i) (lockAt (i + n)) (lockSlice hash i n) := by
  have pos : i ≤ (Script.payToPubKeyHashScript hash).length := by
    rw [Spend.keyHashLength size]
    omega
  have len : (lockSlice hash i n).length = n := by
    rw [lockSlice, List.length_take, List.length_drop, Spend.keyHashLength size]
    omega
  refine ⟨len, ?_, by omega, ?_⟩
  · rw [lockAt, lockAt, len]
    simp only [BitVec.toNat_add, show scriptCode.toNat = 0x27510 from rfl,
      word, BitVec.toNat_ofNat]
    omega
  intro j hj
  have inside : j < ((Script.payToPubKeyHashScript hash).drop i).length := by
    rw [List.length_drop, Spend.keyHashLength size]
    omega
  exact ((input.script.drop pos).contents j inside).trans (by simp [lockSlice])

/-- The copy loop preserves both current cursors and appends the
original bytes between them, ending at the next pattern test. -/
theorem NullFindLoop.interval
    (loop : NullFindLoop hash r (lockAt i) (lockAt (i + n)) bytes s)
    (size : hash.length = 20) (room : bytes.length + n ≤ 25) (within : i + n ≤ 25) :
    ∃ t, FindCopied (lockAt i) bytes.length n s t ∧
      NullFindTest hash r (lockAt (i + n))
        (bytes ++ lockSlice hash i n) t := by
  obtain ⟨len, src⟩ := loop.inputs.slice size within
  obtain ⟨u, copied, point⟩ := loop.retain src size (by omega) (by omega)
  rw [len] at copied
  exact ⟨u, copied, point⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
