import BtcLean.Impl.ISA.X86.EvalCheckerFalse
import BtcLean.Impl.ISA.X86.EvalCheckerReceiveTrue
import BtcLean.Impl.ISA.X86.EvalCheckerRejoin
import BtcLean.Impl.ISA.X86.EvalCheckerRejoinTrue
import BtcLean.Impl.ISA.X86.EvalCheckerStartTrue
import BtcLean.Impl.ISA.X86.VerifyStackPopped

/-!
  # Replacing the operands with the decision on x86-64

  After a signature check and the release of both operands the interpreter
  puts one Boolean on the stack and goes on to its depth test.

  Checked claims:
  * The stack holds an empty item for false and the byte one for true.
  * Everything else in memory survives, up to the depth test.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area place cell_toNat area_toNat)
open VerifyWitness (sp)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (headers)
open KeyHash (flagMemory InputRelease releaseInput)
open StackItems (Items)
open Eval.Checker

variable {flags : Script.Flags} {sig pk key signature : List UInt8} {token : Script.Token}
  {items : Items} {m : Memory} {empty : Bool} {s b c z w : State} {a p q : Word}
  {capacity next k : Nat} {ok : Bool}

/-- The array's first slot as the decision leaves it. -/
def DecisionAt (ok : Bool) (m : Memory) (array : Word) : Prop :=
  if ok then Core.Output.Holds m array (Core.SequencePool.payload 2)
    (Core.SequencePool.payload 2 + 1) [1]
  else Core.Output.Header m array 0 0 0

/-- The run from the second release `b` to the depth test. -/
structure Decided (ok : Bool) (next : Nat) (b z : State) : Prop where
  /-- A true decision allocates one byte. -/
  path : if ok then ∃ r d, CheckedTrace permissions b r ∧ respond r = some d ∧
      GetOp.Resumes live r d ∧ CheckedTrace permissions d z
    else CheckedTrace permissions b z
  /-- Control is at the depth test. -/
  pc : z.pc = coreAMD64EvalScriptBase + 638
  /-- The thread base is unchanged. -/
  tls : z.fsBase = 0x6000
  /-- The interpreter's registers are intact. -/
  regs : Eval.Live sp (registers 6) z.regs
  /-- The stack has one item. -/
  header : Core.Output.Header z.mem (sp + 1984#64) (headers next) (headers next + 24)
    (headers next + word (24 * next))
  /-- That item is the decision. -/
  item : DecisionAt ok z.mem (headers next)
  /-- Nothing else was written. -/
  reads : ∀ a k, DisjointRead (sp - 8) 8 a k → DisjointRead (sp + 1984#64 + 8) 8 a k →
    DisjointRead (headers next) 24 a k → DisjointRead (Core.SequencePool.payload 2) 1 a k →
    readLE z.mem a k = readLE b.mem a k

/-- The byte for a true decision can be written. -/
theorem byteSpace : UserSpan permissions.writable (Core.SequencePool.payload 2) 1 := by
  apply RV64.EngineWitness.interval (by decide)
  intro x lo hi
  change 0x4000800 ≤ x.toNat at lo
  change x.toNat < 0x4000801 at hi
  exact ⟨by omega, .inr (.inl ⟨by omega, by omega⟩)⟩

/-- The stores for a true decision fill the first slot with the byte one. -/
theorem trueItem (m : Memory) {array : Word} (gap : DisjointRead array 24 (sp + 1984#64) 24)
    (slot : DisjointRead (Core.SequencePool.payload 2) 1 array 24) :
    Core.Output.Holds (putTrue m array (Core.SequencePool.payload 2) (sp + 1984#64)) array
      (Core.SequencePool.payload 2) (Core.SequencePool.payload 2 + 1) [1] := by
  have skip : DisjointRead (sp + 1984#64 + 8) 8 (Core.SequencePool.payload 2) 1 :=
    separate (by decide) (by decide) (by decide)
  have low : DisjointRead (array + 8) 8 (Core.SequencePool.payload 2) 1 :=
    slot.flip.storeField 8 8 (by decide)
  let start := Eval.Payload.sparePrepared m array (Core.SequencePool.payload 2) 1
  have init : Core.Output.Header (storeLE 1 start (Core.SequencePool.payload 2) 1) array
      (Core.SequencePool.payload 2) (Core.SequencePool.payload 2)
      (Core.SequencePool.payload 2 + 1) := by
    apply (Eval.Payload.spareInitial m array (Core.SequencePool.payload 2) 1).after
    exact fun i hi => (slot.field i 8 hi).read_store _ _
  refine ⟨(init.setFinish (Core.SequencePool.payload 2 + 1)).after ?_, ?_⟩
  · exact fun i hi => ((gap.flip.storeField 8 8 (by decide)).field i 8 hi).read_store _ _
  intro i hi
  have : i = 0 := by simpa using hi
  subst i
  have val : readLE (putTrue m array (Core.SequencePool.payload 2) (sp + 1984#64))
      (Core.SequencePool.payload 2) 1 = 1 := by
    rw [putTrue, Eval.Equal.published, skip.read_store, low.read_store, Btcd.RiscV.readByte]
    simp [storeLE]
  rw [Btcd.RiscV.readByte] at val
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) val

/-- The released stack takes the decision as its only item. -/
theorem Popped.push (h : Popped signature key p q next w b) (reply : Reply ok c w)
    (code : OpcodeCode w.mem) (two : 2 ≤ next) (few : next ≤ 2000)
    (main : readLE w.mem (sp + 160#64) 8 = sp + 1984#64)
    (op : readLE w.mem (sp + 180#64) 4 = 172) : ∃ z, Decided ok next b z := by
  obtain ⟨_, _, one⟩ := h.path
  have place := Core.SequencePool.headers_nat few
  have away {n : Nat} {x : Word} (low : x.toNat + n ≤ 0x4200000) :
      DisjointRead (headers next) 24 x n :=
    (separate (by omega) (by omega) (.inl (by omega)) :
      DisjointRead x n (headers next) 24).flip
  have code := code.after (heap := b.mem) fun a k hi =>
    h.reads a k (separate (by decide) (by omega) (.inl (le_trans (by decide) hi.1)))
      (separate (by decide) (by omega) (.inl (le_trans (by decide) hi.1)))
  have slot {off : Word} {n : Nat} (low : DisjointRead (sp - 8) 8 (sp + off) n)
      (high : DisjointRead (sp + 1984#64 + 8) 8 (sp + off) n) :
      readLE b.mem (sp + off) n = readLE w.mem (sp + off) n := h.reads _ _ low high
  have main := (slot (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))).trans main
  have op := (slot (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))).trans op
  have bit := (slot (off := 178) (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))).trans reply.byte
  have more : headers next ≠ headers next + word (24 * next) := by
    intro same
    have := congrArg BitVec.toNat same
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, place] at this
    omega
  have space : UserSpan permissions.writable (headers next) 24 := by
    apply RV64.EngineWitness.interval (by omega)
    intro x lo hi
    exact ⟨by omega, .inr (.inl ⟨by omega, by omega⟩)⟩
  have stackGap : DisjointRead (headers next) 24 (sp + 1984#64) 24 := away (by decide)
  obtain ⟨truth, no, _⟩ := code.constants
  cases ok with
  | false =>
    obtain ⟨_, d, trace, loc, seg, top, bp, script, dst, source, zero, len, cleared⟩ :=
      startFalse code.text one.pc evalEx one.regs.2.1 one.stack main h.header more bit no
        (readable (by decide)) (readable (by decide)) (readable (by decide)) space
    obtain ⟨_, z, steps, pc, tls, rsp, rbp, kept, mem⟩ :=
      endFalse (Eval.preserve trace code.text evalEx) loc evalEx bp dst source zero len cleared
        main h.header op no (readable (by decide)) (readable (by decide)) (readable (by decide))
        space (writable (by decide) (by decide)) (away (by decide)) stackGap
        (separate (by decide) (by decide) (by decide)) (away (by decide))
    refine ⟨z, trace.trans steps, pc, tls.trans (seg.trans one.tls),
      ⟨rsp.trans (top.trans one.regs.1), rbp, kept.trans (script.trans one.regs.2.2)⟩,
      ?_, ?_, fun a k low high item _ => ?_⟩
    · rw [mem, Eval.Equal.published]
      apply Core.Output.Header.setFinish
      apply h.header.after
      intro i hi
      erw [(stackGap.storeField 8 8 (by decide) |>.field i 8 hi).read_store]
      exact initializedFrame _ _ _ _ (stackGap.field i 8 hi)
    · rw [mem, Eval.Equal.published, DecisionAt, ite_eq_right (by decide)]
      apply ((Eval.Payload.spareInitial (StackCopy.cleared b.mem (headers next))
        (headers next) 0 0).setFinish 0).after
      exact fun i hi => ((stackGap.flip.storeField 8 8 (by decide)).field i 8 hi).read_store _ _
    have finish : DisjointRead (headers next + 8) 8 a k := item.storeField 8 8 (by decide)
    rw [mem, Eval.Equal.published, high.read_store, finish.read_store,
      initializedFrame _ _ _ _ item]
  | true =>
    obtain ⟨_, r, trace, loc, seg, top, bp, script, dst, source, size, len, mem⟩ :=
      startTrue code.text one.pc evalEx one.regs.2.1 one.stack main h.header more bit truth.1
        (readable (by decide)) (readable (by decide)) (readable (by decide)) space
        (by rw [one.regs.1]; exact writable (by decide) (by decide))
    rw [one.regs.1] at top mem
    have link : readLE r.mem (sp - 8) 8 = coreAMD64EvalScriptBase + 13923 := by
      rw [mem]
      exact Btcd.RiscV.readLE_store64 _ _ _
    have abi := VerifyWitness.resume_abi live r (Core.SequencePool.payload 2)
    have before : (VerifyWitness.resume r (Core.SequencePool.payload 2)).pc =
        coreAMD64EvalScriptBase + 13923 := by
      rw [abi.1, top, link]
    have text := Eval.preserve trace code.text evalEx
    obtain ⟨_, d, path, loc', still, tls, ptr, rsp, same⟩ :=
      pickupTrue (s := VerifyWitness.resume r (Core.SequencePool.payload 2)) text before evalEx
    have saved (i) (hi : i ∈ [3, 5, 12, 13, 14, 15]) :=
      (same i hi).trans (abi.2.2.2.1 i hi)
    have mem := still.trans mem
    have kept {a : Word} {k : Nat} (low : DisjointRead (sp - 8) 8 a k)
        (item : DisjointRead (headers next) 24 a k) : readLE d.mem a k = readLE b.mem a k := by
      rw [mem, low.read_store, clearedFrame _ _ _ _ item]
    have low {a : Word} {k : Nat} (hi : 0x27600 ≤ a.toNat ∧ a.toNat + k ≤ 0x4000000) :
        readLE d.mem a k = readLE b.mem a k :=
      kept (separate (by decide) (by omega) (.inl (le_trans (by decide) hi.1))) (away (by omega))
    have code := code.after (heap := d.mem) fun a k hi => low (by omega)
    have head : Core.Output.Header d.mem (sp + 1984#64) (headers next) (headers next)
        (headers next + word (24 * next)) := h.header.after fun i hi =>
      kept ((separate (by decide) (by decide) (by decide) :
        DisjointRead (sp - 8) 8 (sp + 1984#64) 24).field i 8 hi) (stackGap.field i 8 hi)
    obtain ⟨truth, _⟩ := code.constants
    have one' : readLE d.mem truthByte 1 = 1 := by
      have := truth.2 0 (by decide)
      rw [show truthByte + word 0 = truthByte from rfl] at this
      rw [Btcd.RiscV.readByte, this]
      rfl
    have byteGap {a : Word} {k : Nat} (hi : a.toNat + k ≤ 0x4000000) :
        DisjointRead (Core.SequencePool.payload 2) 1 a k :=
      separate (by decide) (by omega) (.inr (hi.trans (by decide)))
    have ptr : d.regs 1 = Core.SequencePool.payload 2 := ptr
    obtain ⟨_, z, steps, pc, tls', rsp', rbp, script', done⟩ :=
      endTrue code.text loc' evalEx ((saved 5 (by decide)).trans bp)
        ((saved 3 (by decide)).trans dst) ((saved 13 (by decide)).trans source) ptr
        ((saved 15 (by decide)).trans len) ((low (by decide)).trans main) head.2.1
        ((low (by decide)).trans op) truth.1 one' (readable (by decide)) (readable (by decide))
        (readable (by decide)) ⟨readable (by decide), byteSpace⟩ space
        (writable (by decide) (by decide)) (away (by decide)) stackGap
        (separate (by decide) (by decide) (by decide)) (away (by decide)) (away (by decide))
        (byteGap (by decide)) (byteGap (by decide))
    refine ⟨z, ⟨r, _, trace, checkSigAt loc top link size, abi, path.trans steps⟩, pc,
      tls'.trans (tls.trans (abi.2.2.1.trans (seg.trans one.tls))), ⟨?_, rbp, ?_⟩, ?_, ?_, ?_⟩
    · rw [rsp', rsp, abi.2.1, top]
      rfl
    · exact script'.trans ((saved 12 (by decide)).trans (script.trans one.regs.2.2))
    · rw [done, putTrue, Eval.Equal.published]
      apply Core.Output.Header.setFinish
      apply head.after
      intro i hi
      erw [(stackGap.storeField 8 8 (by decide) |>.field i 8 hi).read_store,
        ((byteGap (by decide) : DisjointRead (Core.SequencePool.payload 2) 1
          (sp + 1984#64) 24).field i 8 hi).read_store]
      exact Eval.Payload.sparePrepared_frame _ _ _ _ _ _ (stackGap.field i 8 hi)
    · rw [done, DecisionAt, ite_eq_left rfl]
      exact trueItem _ stackGap (separate (by decide) (by omega) (.inl (by
        change 0x4000800 + 1 ≤ _
        omega)))
    intro a k low high item byte
    have finish : DisjointRead (headers next + 8) 8 a k := item.storeField 8 8 (by decide)
    rw [done, putTrue, Eval.Equal.published, high.read_store, finish.read_store, byte.read_store,
      Eval.Payload.sparePrepared_frame _ _ _ _ _ _ item]
    exact kept low item

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
