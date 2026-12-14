import BtcLean.Impl.ISA.RV64.EngineWitnessWriteEffect

/-!
  # The RV64 Ripemd160 caller across method responses

  Checked claims:
  * The wrapper keeps the original engine operands, code and guard.
  * An effect confined to the stack through the end of the receiver
    preserves all caller slots if it also preserves the saved link.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)


variable {t w : State}

variable {heap next : Memory}

/-- These engine fields and saved slots remain live across both method calls. -/
structure RipemdLive (m heap : Memory) (sig : List UInt8) (signature key : Script.Token)
    (u : State) : Prop where
  /-- The selected input, engine, stack items and allocation survive. -/
  data : HashLive m heap sig signature key
  /-- The three RIPEMD routine images are still mapped. -/
  code : RipemdCode heap
  /-- The stack guard still bounds private scratch. -/
  guard : readLE heap (0x6000 + 16) 8 = 0x7000
  /-- Ripemd160 returns to the calling Hash160 routine. -/
  saved : readLE heap methodBase 8 = btcdRV64Hash160Base + 222
  /-- Hash160 returns to the opcode handler. -/
  outer : readLE heap (methodBase + 168) 8 = btcdRV64OpcodeHash160Base + 94
  /-- The wrapper input points at the earlier copy. -/
  input : readLE heap (methodBase + 200) 8 = methodBase + 236
  /-- The original input pointer occupies the corresponding caller slot. -/
  spill : readLE heap (hashBase old + 168) 8 = u.regs 10
  /-- The handler's result pointer occupies the saved allocation slot. -/
  result : readLE heap (hashBase old + 240) 8 = window 4

/-- The actual Write entry provides the complete live caller state. -/
theorem WriteAt.savedState (run : WriteAt m sig signature key u back t w) :
    RipemdLive m w.mem sig signature key u := by
  obtain ⟨_, call, data, code, guard, spill, result⟩ := run
  have saved := call.saved
  rw [call.top] at saved
  rw [call.thread] at guard
  exact ⟨data, code, guard, saved, call.outer, call.spill.trans call.src, spill, result⟩

/-- The wrapper's saved link and the stack frame bound suffice to carry
all live caller data across the methods and their intervening stores. -/
theorem RipemdLive.after (held : RipemdLive m heap sig signature key u)
    (frame : Framed heap next 0x7000 writeSize)
    (link : readLE next methodBase 8 = btcdRV64Hash160Base + 222) :
    RipemdLive m next sig signature key u := by
  have keep : Core.Heap.Preserved live old 296 heap next :=
    fun _ _ h gap => frame _ _ (outside (by decide) (by decide) h gap)
  have read (a : Word) (lo : 0x7000 + writeSize ≤ a.toNat) (hi : a.toNat + 8 ≤ 2^64) :=
    frame _ _ (separate (by decide) hi (.inl lo))
  exact ⟨held.data.afterStack (by decide) (by decide) frame, held.code.after keep,
    (frame _ _ (separate (by decide) (by decide) (by decide))).trans held.guard,
    link, (read _ (by decide) (by decide)).trans held.outer,
    (read _ (by decide) (by decide)).trans held.input,
    (read _ (by decide) (by decide)).trans held.spill,
    (read _ (by decide) (by decide)).trans held.result⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
