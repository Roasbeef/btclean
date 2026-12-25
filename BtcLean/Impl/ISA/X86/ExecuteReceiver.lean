import BtcLean.Impl.ISA.X86.ExecuteCountedFields

/-!
  # The saved tokenizer address in the x86-64 Step

  Step saves the address of the engine's tokenizer in its frame. It uses that
  address again when it selects the next script.

  Checked claims:
  * The read of an opcode leaves the saved address in the frame.
  * The checks before a counted opcode do too.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory}
  {sp old fs vm main bp ra g data index ordinal count : Word} {bytes rest : List UInt8}
  {pos cap d n : Nat} {token : Script.Token} {byte : UInt8} {t u w : State}

/-- The low part of the frames does not meet the saved address. -/
theorem receiver_low (sp : Word) : DisjointRead sp 152 (sp + 360) 8 := by
  simpa using (show DisjointRead (sp + 0#64) 152 (sp + 360) 8 from
    DisjointRead.atOffsets _ (by decide))

/-- Step still has the address of the tokenizer after it has read an opcode. -/
theorem ReadOpcode.receiver
    (path : ReadOpcode p t sp vm data bytes pos cap token rest ordinal count u)
    (apart : DisjointRead sp 440 vm 440) : readLE u.mem (sp + 360) 8 = vm + 176 := by
  obtain ⟨_, _, _, _, _, _, _, _, published, _, call, _⟩ := path
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, pushed⟩ := call
  rw [pushed]
  exact (((receiver_low sp).storeField 120 8 (by decide)).read_store _ _).trans
    (published.frame.slots apart).2.1

/-- The dispatch of a counted opcode keeps the address. -/
theorem AtCounted.receiver
    (at_ : AtCounted live m old fs vm main bp ra g data index bytes pos cap d n ordinal byte t u w)
    (path : ReadOpcode p t (child old) vm data bytes pos cap token rest ordinal count u)
    (apart : DisjointRead (child old) 440 vm 440) :
    readLE w.mem (child old + 360) 8 = vm + 176 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, mem⟩ := at_.handler
  change w.mem = nopOutputAt u.mem (child old) vm (n + 1) at mem
  rw [mem]
  exact (nopOutputAt_read _ (receiver_low _)
    ((apart.flip.storeField 376 8 (by decide)).field 360 8 (by decide)) _).trans
    (path.receiver apart)

end BtcLean.Impl.ISA.X86.Execute
