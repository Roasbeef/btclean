import BtcLean.Impl.ISA.X86.EngineWitnessPatternOutput
import BtcLean.Impl.ISA.X86.ExecutePatternFind

/-!
  # The two live operands of the x86-64 deletion call

  Checked claims:
  * The same program and the actual returned signature push reach
    the linked deletion routine. The +77 link replaces +48.
  * Applying the independent deletion rule to these reads yields
    the specified legacy key hash signing code.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

variable {dest z1 z2 z3 : State} {bytes : List UInt8}

open BtcLean.Impl.ISA.RV64.EngineWitness (high)

/-- All input registers and byte readbacks at the linked findAndDelete
entry, including the outer caller's stack and branch target. -/
structure PatternFind (j : State) (h bytes : List UInt8) (z2 z3 : State) : Prop where
  /-- The trace runs from the actual encoder return. -/
  trace : CheckedTrace permissions z2 z3
  /-- The deletion method is next. -/
  pc : z3.pc = btcdAMD64FindAndDeleteBase
  /-- The new call pushed +77 in the vacated stack slot. -/
  link : readLE z3.mem patternSP 8 = btcdAMD64RemoveSignatureBase + 77
  /-- The stack, saved frame and thread still belong to this caller. -/
  caller : z3.regs 4 = patternSP ∧ z3.regs 5 = patternSP + 56 ∧
    z3.regs 14 = 0x6000 ∧ z3.fsBase = j.fsBase ∧ z3.regs 46 = 0 ∧ z3.regs 47 = 0
  /-- The original locking program occupies the first slice argument. -/
  program : z3.regs 0 = 0x9000 ∧ z3.regs 3 = 25 ∧ z3.regs 1 = 25
  /-- The result of the encoder occupies the second slice argument. -/
  pattern : z3.regs 7 = patternPtr ∧ z3.regs 6 = word (Script.pushEncoding bytes).length ∧
    z3.regs 8 = word (Script.pushEncoding bytes).length
  /-- Only the new link is written here. -/
  mem : z3.mem = storeLE 8 z2.mem patternSP (btcdAMD64RemoveSignatureBase + 77)
  /-- The thread still has its original guard word. -/
  guard : readLE z3.mem (0x6000 + 16) 8 = 0x7000
  /-- The runtime, helpers and byte descriptor are still available. -/
  code : PatternCode z3.mem
  /-- Every earlier protected byte remains available. -/
  kept : Core.Heap.Preserved live old 296 j.mem z3.mem
  /-- Each program byte comes from the selected coin. -/
  script : ∀ i (hi : i < (Script.payToPubKeyHashScript h).length),
    z3.mem (z3.regs 0 + word i) = (Script.payToPubKeyHashScript h)[i].toBitVec
  /-- Each pattern byte comes from the actual encoding of the signature. -/
  push : ∀ i (hi : i < (Script.pushEncoding bytes).length),
    z3.mem (z3.regs 7 + word i) = (Script.pushEncoding bytes)[i].toBitVec

/-- The checked caller reloads the saved program and passes the new
slice produced by this encoder, preserving the bytes of both. -/
theorem PatternOutput.find (result : PatternOutput j signature.data z1 z2)
    (invoke : RemovalEntry r x j) (inputs : RemovalInputs t j h signature)
    (copy : PatternCopy signature.data dest z1) (size : h.length = 20) :
    ∃ z3, PatternFind j h signature.data z2 z3 := by
  have image := result.code.code 4 rfl
  obtain ⟨_, z3, path, pc, sp, bp, g, fs, lo, hi, ax, bx, cx, di, si, r8, mem⟩ :=
    patternFind (r := z2.regs) (fs := z2.fsBase) (f := z2.flags) image.1 image.2.1
      (readable (by decide)) (writable (by decide) (by decide)) result.caller.1
  rw [← result.pc] at path
  have frame : Framed z2.mem z3.mem patternSP 8 := by
    rw [mem]
    exact fun _ _ gap => gap.read_store _ _
  have step : Core.Heap.Preserved live old 296 z2.mem z3.mem :=
    fun _ _ held gap => frame _ _ (outside (by decide) (by decide) held gap)
  have kept := result.kept.trans step
  have code := ax.trans result.program.1
  have pattern := di.trans result.args.1
  obtain ⟨_, top, thread, tls, zl, zh⟩ := result.caller
  refine ⟨z3, path, pc, by rw [mem, readLE_store64],
    ⟨sp, bp.trans top, g.trans thread, fs.trans tls, lo.trans zl, hi.trans zh⟩,
    ⟨code, bx.trans result.program.2.1, cx.trans result.program.2.2⟩,
    ⟨pattern, si.trans result.args.2.1, r8.trans result.args.2.2⟩, mem,
    (kept _ _ (low (by decide)) (separate (by decide) (by decide) (by decide))).trans
      invoke.guard, result.code.after step, kept, ?_, ?_⟩
  · intro i hi
    have src := inputs.bytes i hi
    rw [inputs.program.1] at src
    rw [code]
    exact (kept.byte (high (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) (hi.trans_eq (keyHashLength size))).trans src
  intro i hi
  rw [pattern, frame.byte (separate (by decide) (by decide) (by decide))
    (hi.trans_le (signatureTotal inputs.full.2.2.2.2)), result.mem]
  exact copy.output i hi

/-- Reading the two actual argument slices and applying the independent
deletion rule recovers the legacy signing program. -/
theorem PatternFind.inputs (find : PatternFind j h bytes z2 z3)
    (size : h.length = 20) (limit : bytes.length ≤ 520) :
    Script.findAndDelete (ShaReply.argument z3.mem (z3.regs 0) (z3.regs 3))
      (ShaReply.argument z3.mem (z3.regs 7) (z3.regs 6)) = keyHashCode h bytes := by
  have len : z3.regs 3 = word (Script.payToPubKeyHashScript h).length := by
    rw [keyHashLength size, find.program.2.1]
    rfl
  rw [ShaReply.reads len (by rw [keyHashLength size]; decide) find.script,
    ShaReply.reads find.pattern.2.1 ((signatureTotal limit).trans_lt (by decide)) find.push,
    findAndDelete_keyHashCode size]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
