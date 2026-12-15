import BtcLean.Impl.ISA.X86.EngineWitnessPatternEntry
import BtcLean.Impl.ISA.X86.ExecutePatternAllocate

/-!
  # The reached byte-slice allocation

  Checked claims:
  * The full signature length controls the allocation branch.
  * The linked helper reaches the allocator with the file-backed
    byte type, the selected link and the exact encoded size.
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

variable {x j l k : State}

/-- The new call pushes its link 96 bytes below pushEncoding's. -/
def patternAllocSP : Word := patternSP - 96

/-- At the call the encoded signature's size is the requested
capacity, with an initial length of zero. -/
structure PatternAllocation (signature : Script.Token) (l k : State) : Prop where
  /-- The encoder ran from entry through the linked call. -/
  trace : CheckedTrace permissions l k
  /-- The new PC is runtime.makeslice. -/
  pc : k.pc = btcdAMD64MakeSliceBase
  /-- AX names the element type, BX is zero and CX holds the encoded size. -/
  args : k.regs 0 = btcdAMD64ByteTypeBase ∧ k.regs 3 = 0 ∧
    k.regs 1 = word (Script.pushEncoding signature.data).length
  /-- The encoder retains its frame and the goroutine. -/
  stack : k.regs 4 = patternAllocSP ∧ k.regs 5 = patternAllocSP + 88 ∧
    k.regs 14 = 0x6000 ∧ k.fsBase = l.fsBase ∧ k.regs 46 = 0 ∧ k.regs 47 = 0
  /-- The prologue and selected arm account for every write. -/
  mem : k.mem = patternRequest l.mem patternAllocSP l.regs signature.data.length

/-- The encoder chooses the actual branch from the length of the
same signature that was passed to removeSignature. -/
theorem PatternEntry.allocate (start : PatternEntry j l) (invoke : RemovalEntry r x j)
    (reads : RemovalInputs out j h signature) : ∃ k, PatternAllocation signature l k := by
  have prior := invoke.code 1 rfl
  have code := Eval.preserve start.trace prior.1 prior.2.1
  obtain ⟨top, _, g, _, lo, hi⟩ := start.stack
  have guard := (start.saved invoke reads).2.2.2.2.2
  obtain ⟨k, trace, pc, ax, bx, cx, rsp, bp, thread, fs, zl, zh, mem⟩ :=
    patternAllocate (sp := patternAllocSP) code prior.2.1 (writable (by decide) (by decide))
      (by rw [g]; exact readable (by decide)) (by rw [g, guard]; decide)
      start.pc top (start.args.2.1.trans reads.full.1) reads.full.2.2.2.2
  exact ⟨k, trace, pc, ⟨ax, bx, cx⟩, ⟨rsp, bp, thread.trans g, fs, zl.trans lo, zh.trans hi⟩, mem⟩

/-- Only the 120-byte area around the encoder's frame can change. -/
theorem PatternAllocation.frame (request : PatternAllocation signature l k) :
    Framed l.mem k.mem patternAllocSP 120 := by
  rw [request.mem]
  exact patternRequest_frame _ _ _ _

/-- The two calls confine their writes to their combined 200-byte region. -/
theorem PatternAllocation.both (request : PatternAllocation signature l k)
    (start : PatternEntry j l) : Framed j.mem k.mem patternAllocSP 200 :=
  fun a n gap => (request.frame _ _ (gap.storeField 0 120 (by decide))).trans
    (start.frame _ _ (gap.storeField 96 104 (by decide)))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
