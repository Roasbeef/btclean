import BtcLean.Impl.ISA.RV64.EngineWitnessPatternCall

/-!
  # An exact byte allocation request in the RV64 push encoder

  Checked claims:
  * The caller passes the exact encoded length to makeslice at one
    of three return links without losing the original arguments.
  * Every disjoint read outside this frame is retained.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d z r x j k l : State} {bytes : List UInt8}

/-- The push encoder reserves 88 more bytes below removeSignature. -/
def patternSP : Word := patternEntrySP - 88

/-- The selected branch saves its exact requested capacity in the
local word used to check whether the later append can grow. -/
def patternMemory (m : Memory) (q : Nat → Word) (bytes : List UInt8) : Memory :=
  storeLE 8 (patternSaved m patternSP q) (patternSP + 56) (word (Script.pushEncoding bytes).length)

/-- The capacity and original arguments occupy the 112-byte frame. -/
theorem patternMemory_frame {q : Nat → Word} :
    Framed m (patternMemory m q bytes) patternSP 112 :=
  Framed.write (by decide) patternSaved_frame

/-- The first runtime checkpoint in pushEncoding preserves the
actual instructions and call registers and all saved arguments. -/
structure PatternRequest (bytes : List UInt8) (k l : State) : Prop where
  /-- The entire path to the allocator is checked. -/
  trace : CheckedTrace permissions k l
  /-- The allocation is for exactly the encoded signature. -/
  call : ByteRequest permissions patternSP 0x6000
    (btcdRV64PushEncodingBase + patternLink bytes.length)
    (word (Script.pushEncoding bytes).length) l
  /-- Only the saved link, input pointer, count and capacity are written. -/
  mem : l.mem = patternMemory k.mem k.regs bytes
  /-- The goroutine still has the caller's split-stack bound. -/
  guard : readLE l.mem (0x6000 + 16) 8 = 0x7000

/-- The push encoder preserves the caller's code and immutable data. -/
theorem PatternRequest.kept (ask : PatternRequest bytes k l) :
    Core.Heap.Preserved live old 296 k.mem l.mem := by
  rw [ask.mem]
  exact fun _ _ held safe =>
    patternMemory_frame _ _ (outside (by decide) (by decide) held safe)

/-- The signature length selects the exact allocation request at
the runtime entry, including its byte type and branch-specific link. -/
theorem PatternCall.request (start : PatternCall j k) (call : RemovalCall m h signature t x j)
    (support : StackSetup permissions live old j.mem)
    (elem : Loaded live old j.mem btcdRV64ByteTypeBase btcdRV64ByteType
      (Span permissions.readable btcdRV64ByteTypeBase btcdRV64ByteType.size)) :
    ∃ l, PatternRequest signature.data k l := by
  have guard : readLE k.mem (0x6000 + 16) 8 = 0x7000 :=
    (start.frame _ _ (separate (by decide) (by decide) (by decide))).trans call.guard
  have image := (call.code 2 rfl).after start.kept
  have safe : DisjointRead patternSP 112 btcdRV64PushEncodingBase btcdRV64PushEncoding.size :=
    separate (by decide) (by decide +kernel) (by decide +kernel)
  have write : Span permissions.writable patternSP 112 := writable (by decide) (by decide)
  have limit := call.input.2.2.2.2
  obtain ⟨u, path, site, sp, g, len, saved⟩ :=
    patternStart (r := k.regs) image.1 image.2.1 safe write (by decide)
      (start.stack.trans (by decide))
      (by rw [start.thread]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [start.thread, guard, start.stack]; decide) (start.args.2.1.trans call.input.1) limit
  rw [← start.pc] at path
  obtain ⟨v, arm, jump, link, top, thread, ptr, empty, cap, stored⟩ :=
    patternReserve (r := u.regs) (bytes := signature.data)
      (path.mapped image.1 image.2.1.2) image.2.1 safe write (by decide) sp len limit
  rw [← site] at arm
  rw [saved] at stored
  have frame : Framed k.mem v.mem patternSP 112 := by rw [stored]; exact patternMemory_frame
  have held : Core.Heap.Preserved live old 296 k.mem v.mem :=
    fun _ _ h gap => frame _ _ (outside (by decide) (by decide) h gap)
  have keep := start.kept.trans held
  obtain ⟨l, enter, request, mem⟩ :=
    byteJump (r := v.regs) (support.after keep) (elem.after keep) link top
      (thread.trans (g.trans start.thread)) ptr empty cap
  rw [← jump] at enter
  refine ⟨l, path.trans (arm.trans enter), request, mem.trans stored, ?_⟩
  rw [mem]
  exact (frame _ _ (separate (by decide) (by decide) (by decide))).trans guard

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
