import BtcLean.Impl.ISA.X86.VerifyUnlockShaKeep
import BtcLean.Impl.ISA.X86.EvalHashWriteCall

/-!
  # The linked x86-64 SHA-256 Write entry

  Write receives the constructor's receiver in RDI, the copied
  key address in RSI and the byte count in RDX. The callee can
  read the key and its return link.

  Checked claims:
  * The linked call reaches the pinned Write method.
  * The constructor's initial hash and count survive the CALL.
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
open Core.SequencePool (reader)
open Core.StackItems (withRegion)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment interval)

variable {array fresh : Word} {last ctor back : State}

open Eval.Hash (InitialAt invokeWrite writeCode writeCode_eq)

/-- The hash handler has invoked the linked SHA writer with the
selected key and the receiver initialized by the constructor. -/
structure WriteAt (fresh : Word) (key : List UInt8) (back dst : State) : Prop where
  /-- The checked call starts at the constructor's return point. -/
  path : CheckedTrace permissions back dst
  /-- The caller reached the SHA-256 writer. -/
  pc : dst.pc = coreAMD64Sha256WriteBase
  /-- The thread register is unchanged. -/
  tls : dst.fsBase = 0x6000
  /-- The stack pointer addresses the pushed link. -/
  top : dst.regs 4 = sp - 8
  /-- The caller keeps its frame pointer. -/
  bp : dst.regs 5 = sp + 1840
  /-- The caller retains the receiver in RBX. -/
  saved : dst.regs 3 = sp + 1488#64
  /-- The script and top-slot registers retain their values. -/
  regs : dst.regs 12 = back.regs 12 ∧ dst.regs 13 = back.regs 13
  /-- The direction flag remains clear. -/
  clear : dst.directionFlag = false
  /-- RDI addresses the original receiver. -/
  receiver : dst.regs 7 = sp + 1488#64
  /-- RSI addresses the copied key. -/
  src : dst.regs 6 = fresh
  /-- RDX holds the exact length of the copied key. -/
  length : dst.regs 2 = word key.length
  /-- The caller pushed the instruction following CALL. -/
  mem : dst.mem = Btcd.RiscV.storeLE 8 back.mem (sp - 8) (coreAMD64EvalScriptBase + 9574)
  /-- The return link reads back in full. -/
  link : readLE dst.mem (sp - 8) 8 = coreAMD64EvalScriptBase + 9574
  /-- The receiver holds the empty SHA-256 state. -/
  state : InitialAt dst.mem (sp + 1488#64)

private theorem push {a : Word} (h : InitialAt m (sp + 1488#64)) :
    InitialAt (Btcd.RiscV.storeLE 8 m (sp - 8) a) (sp + 1488#64) := by
  have gap := (Eval.Payload.spareLink sp).field 1488 104 (by decide)
  have same (i : Word) (hi : i.toNat + 8 ≤ 104) :
      DisjointRead (sp - 8) 8 (sp + 1488#64 + i) 8 := by simpa using gap.field i.toNat 8 hi
  unfold InitialAt
  rw [(same 0#64 (by decide)).read_store, (same 8#64 (by decide)).read_store,
    (same 16#64 (by decide)).read_store, (same 24#64 (by decide)).read_store,
    (same 96#64 (by decide)).read_store]
  exact h

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The constructor's actual return state supplies all inputs to
the checked CALL, including the two bounds of the selected slot. -/
theorem ShaCall.writeAt
    (h : ShaCall sig hash signature key array ptr address fresh last ctor)
    (done : Constructed ctor back) : ∃ dst, WriteAt fresh key back dst := by
  have exec : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have image := Eval.preserve done.trace h.code exec
  have mapped := region_mapped image 9555 19
  have ex := region_span exec (by decide +kernel : 9555 + 19 ≤ coreAMD64EvalScript.size)
  rw [← writeCode_eq] at mapped ex
  have keep := done.frame
  obtain ⟨_, pc, tls, top, bp, saved, _, slot, clear, _, state⟩ := done
  have input := h.input keep slot
  have check := invokeWrite (r := back.regs) (f := back.flags) (fs := back.fsBase)
    (key := key) mapped ex top saved input.slot input.source.1
    (writable (by decide) (by decide)) (by decide)
  rw [← show back.pc = coreAMD64EvalScriptBase + 9555#64 + 0 from pc] at check
  obtain ⟨_, dst, run, target, fs, stack, arg, src, len, obj, base, script, keySlot, df, out⟩ :=
    check
  refine ⟨dst, run, target, fs.trans tls, stack, base.trans bp, obj.trans saved, ⟨script, keySlot⟩,
    ?_, arg, src, len, out, ?_, ?_⟩
  · unfold State.directionFlag dfSlot
    rw [df]
    exact clear
  · rw [out]
    exact Scan.read_eight ..
  rw [out]
  exact push state

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
