import BtcLean.Impl.ISA.X86.EngineBase
import BtcLean.Impl.ISA.X86.EngineBuilt
import BtcLean.Impl.ISA.X86.LoopArrival

/-!
  # The caller of btcd's NewEngine and Execute on x86-64

  The caller runs NewEngine and then Execute. NewEngine does not call a fetcher
  for the spent outputs. When it returns, the heap and the stack are ready for the
  script loop.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext isPayToScriptHash)

/-- What the caller, the linked program and the runtime provide until NewEngine
returns. The heap has `room` bytes left when NewEngine returns. -/
structure EngineCaller (p : Permissions) (live I : Word → Prop) (respond : State → Option State)
    (H : GoHeap) (a : StackArea) (room : Nat) (m : Memory) (r : Nat → Word) (f : Flags)
    (old fs ra : Word)
    {i count : Nat} {sig pk : List UInt8}
    (at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sig.length)
    (flags : Script.Flags) (ctx : SpendContext) (sc : Word := 0) : Prop extends
    EngineBase p live I respond a m r f old fs ra (pk := pk) at_ flags ctx sc where
  /-- For every returned engine, the heap and the stack are ready for Execute. -/
  later : ∀ vm pair main alt s g, Built (flags.p2sh && isPayToScriptHash pk) p live respond old fs
      vm pair main alt r f m at_.script (word sig.length) at_.cap s g →
    Loop.Arrival p H a (r 14) I vm pair main alt s.mem ∧ room ≤ H.room s.mem

end BtcLean.Impl.ISA.X86.NewEngine
