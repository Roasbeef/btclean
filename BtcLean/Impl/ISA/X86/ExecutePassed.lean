import BtcLean.Impl.ISA.X86.ExecuteReady
import BtcLean.Impl.ISA.X86.ExecuteStepped

/-!
  # The loop after an opcode on x86-64

  This record joins the premises of the loop and the state at Step's test of
  the outcome. It contains no theorem.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.NewEngine

/-- The opcode before the cursor returned nil. The ordinal is still the one of
this opcode. -/
structure Passed (p : Permissions) (H : GoHeap) (I : Word → Prop) (k : Site) (c : Cursor)
    (t : State) : Prop where
  /-- The premises of the loop. -/
  world : World p H I t.mem k.old k.g k.vm k.pair k.main k.depth
  /-- The selected script. -/
  script : ParseInput p (Around I k.old) t.mem k.old k.g c.data c.cap c.bytes
  /-- The state of Step. -/
  step : Stepped (Wide H I k.old) t.mem k.old k.fs k.vm k.main k.bp k.ra k.g c.data c.index
    c.bytes c.pos c.cap.toNat c.items c.ordinal (word c.count) t

end BtcLean.Impl.ISA.X86.Execute
