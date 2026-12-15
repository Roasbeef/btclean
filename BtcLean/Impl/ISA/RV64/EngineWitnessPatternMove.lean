import BtcLean.Impl.ISA.RV64.EngineWitnessPatternFill

/-!
  # The original signature reaches the RV64 memmove entry

  Checked claims:
  * Three stores preserve the newly written header.
  * The original signature and its full length reach memmove through
    the actual trampoline, with the destination after the header.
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
variable {sp buf : Word} {n : Nat} {scratch : Memory}

/-- The move request reaches the real helper with the source,
destination, length and code for precisely this append. -/
structure PatternMove (j : State) (bytes : List UInt8) (s t : State) : Prop where
  /-- The encoder reaches the helper through the checked trampoline. -/
  trace : CheckedTrace permissions s t
  /-- The helper entry PC is the linked runtime address. -/
  pc : t.pc = btcdRV64MemmoveBase
  /-- The encoder call saved the continuation at +300. -/
  link : t.regs 1 = btcdRV64PushEncodingBase + 300
  /-- The encoder's stack and goroutine persist. -/
  caller : t.regs 2 = patternSP ∧ t.regs 27 = 0x6000
  /-- The move appends the full original slice after the header. -/
  args : t.regs 10 = patternPtr + word (signatureHeader bytes).length ∧
    t.regs 11 = j.regs 13 ∧ t.regs 12 = word bytes.length
  /-- The complete result slice is saved on the stack. -/
  mem : t.mem = patternResult s.mem patternSP patternPtr (word (Script.pushEncoding bytes).length)
  /-- The reached helper has its original executable bytes. -/
  code : Loaded live old t.mem btcdRV64MemmoveBase btcdRV64Memmove
    (TextAccess permissions btcdRV64MemmoveBase btcdRV64Memmove.size)

/-- The header stores preserve the original inputs and helper code. -/
theorem PatternFilled.kept (fill : PatternFilled j bytes s t) :
    Core.Heap.Preserved live old 296 s.mem t.mem := by
  rw [fill.mem]
  exact patternPreserves (patternHeader_bound fill.limit) (by decide)

/-- Only the encoder frame can change in the final call setup. -/
theorem PatternMove.kept (move : PatternMove j bytes s t) :
    Core.Heap.Preserved live old 296 s.mem t.mem := by
  rw [move.mem]
  exact fun _ _ held gap => patternResult_frame _ _ (outside (by decide) (by decide) held gap)

/-- The checked instructions reach memmove with the precomputed
size and destination, and reload the original source pointer. -/
theorem PatternFilled.transfer (fill : PatternFilled j signature.data u v)
    (call : RemovalCall m h signature t x j) (start : PatternCall j k)
    (ask : PatternRequest signature.data k l)
    (alloc : PatternAllocation scratch signature.data l u) :
    ∃ w, PatternMove j signature.data v w := by
  have all := start.kept.trans (ask.kept.trans (alloc.kept.trans fill.kept))
  have first := (call.code 2 rfl).after all
  obtain ⟨width, cap, ptr, total, len⟩ := fill.args
  obtain ⟨c, path, pc, link, top, g, dst, src, count, stored⟩ :=
    patternMove (bytes := signature.data) (r := v.regs) first.1 first.2.1
      (separate (by decide) (by decide +kernel) (by decide +kernel))
      (writable (by decide) (by decide)) (by decide)
      ⟨by decide, readable (by decide)⟩ fill.ptr fill.caller.1 width cap ptr total len
  rw [← fill.pc] at path
  have keep : Core.Heap.Preserved live old 296 v.mem c.mem := by
    rw [stored]
    exact fun _ _ held gap => patternResult_frame _ _ (outside (by decide) (by decide) held gap)
  have jump := (call.code 1 rfl).after (all.trans keep)
  obtain ⟨w, tail, dest, back, sp, goroutine, a, b, n, same⟩ :=
    patternMoveJump (r := c.regs) jump.1 jump.2.1
  rw [← pc] at tail
  refine ⟨w, path.trans tail, dest, back.trans link, ⟨sp.trans top,
    goroutine.trans (g.trans fill.caller.2)⟩, ⟨a.trans dst, b.trans src, n.trans count⟩,
    same.trans stored, ?_⟩
  rw [same]
  exact (call.code 0 rfl).after (all.trans keep)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
