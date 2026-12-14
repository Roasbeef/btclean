import BtcLean.Impl.ISA.X86.EngineWitnessWriteEffect

/-!
  # The x86-64 links across both RIPEMD methods

  Checked claims:
  * Each method and the caller's Sum preparation may use the full
    reserved scratch area without changing the wrapper's saved
    registers, the outer frames, or the two original items.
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

open BtcLean.Impl.ISA.Scan (Framed)
variable {u back t w : State} {heap next : Memory}

/-- The bytes needed after Write and Sum, including the actual
saved links for the two enclosing functions. -/
structure RipemdLive (m heap : Memory) (sig : List UInt8) (signature key : Script.Token)
    (u : State) : Prop where
  /-- Both original payloads and their stack headers survive. -/
  data : HashLive m heap sig signature key
  /-- The wrapper and both primitive entries are executable. -/
  code : RipemdCode heap
  /-- The goroutine's guard is unchanged. -/
  guard : readLE heap (0x6000 + 16) 8 = 0x7000
  /-- Ripemd160 can restore the previous base pointer. -/
  saved : readLE heap (methodBase + 168) 8 = hashFrame + 280
  /-- The next wrapper return resumes Hash160. -/
  outer : readLE heap (methodBase + 176) 8 = btcdAMD64Hash160Base + 87
  /-- Hash160 can restore its caller's base pointer. -/
  base : readLE heap (hashFrame + 280) 8 = hashFrame + 392
  /-- The next Hash160 return resumes the opcode handler. -/
  handler : readLE heap (hashFrame + 288) 8 = btcdAMD64OpcodeHash160Base + 103
  /-- The public key pointer remains saved. -/
  spill : readLE heap (hashFrame + 320) 8 = u.regs 0
  /-- The handler's output pointer is still saved. -/
  result : readLE heap (hashFrame + 384) 8 = window 4

/-- The actual Write entry supplies the saved words used after either method. -/
theorem WriteAt.savedState (run : WriteAt m sig signature key u back t w) :
    RipemdLive m w.mem sig signature key u := by
  obtain ⟨_, call, data, code, guard, base, handler, spill, result⟩ := run
  rw [call.thread.1] at guard
  exact ⟨data, code, guard, call.saved, call.outer, base, handler, spill, result⟩

/-- Bytes below the saved base pointer may change freely while
the mapped caller retains all live reads above it. -/
theorem RipemdLive.after (held : RipemdLive m heap sig signature key u)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (frame : Framed heap next 0x7000 writeSize) :
    RipemdLive m next sig signature key u := by
  have keep : Core.Heap.Preserved live old 296 heap next :=
    fun _ _ h gap => frame _ _ (outside (by decide) (by decide) h gap)
  have read (a : Word) (lo : 0x7000 + writeSize ≤ a.toNat) (hi : a.toNat + 8 ≤ 2^64) :=
    frame _ _ (separate (by decide) hi (.inl lo))
  exact ⟨held.data.afterStack src (by decide) (by decide) frame,
    held.code.after keep,
    (frame _ _ (separate (by decide) (by decide) (by decide))).trans held.guard,
    (read _ (by decide) (by decide)).trans held.saved,
    (read _ (by decide) (by decide)).trans held.outer,
    (read _ (by decide) (by decide)).trans held.base,
    (read _ (by decide) (by decide)).trans held.handler,
    (read _ (by decide) (by decide)).trans held.spill,
    (read _ (by decide) (by decide)).trans held.result⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
