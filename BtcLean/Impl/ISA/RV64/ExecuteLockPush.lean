import BtcLean.Impl.ISA.RV64.ExecuteLockDup
import BtcLean.Impl.ISA.RV64.ExecuteHashPath

/-!
  # A push and a charge in the RV64 locking script keep the engine's fixed fields

  Checked claims:
  * A data push keeps the constructor's fields and the reset separator.
  * The dispatch of a charged opcode keeps them too.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap initial out : Memory} {r : Nat → Word}
  {old vm pair script main alt data : Word} {s t : State} {live : Word → Prop}
  {n d pos count : Nat} {token : Script.Token} {len sigCap : Word}

/-- The spills, the tokenizer and the new slot of a push avoid the fixed
fields. -/
theorem AfterPush.locked (locked : Locked vm pair out initial)
    (done : AfterPush heap (dispatchBase old) vm main (r 27) data d 1003 pos n token t)
    (effects : ReadEffects initial heap (base old) vm)
    (success : Success p live old vm pair m r script len sigCap main alt s)
    (h : PushStack p (dispatchBase old) vm main d 1003)
    (clear : Clear old vm 440) (clearPair : Clear old pair 48)
    (away : DisjointRead (dispatchBase old) 136 pair 48) :
    Locked vm pair out t.mem := by
  have fits : 24 * d + 24 ≤ 24 * 1003 := by have := h.space; omega
  have slot : DisjointRead (StackPush.slot main d) 24 pair 48 := by
    have whole := success.2.2.2.2.2.2.2.1.apart (returnedFrame success).array.protectedSpan
    simpa [StackPush.slot, word] using whole.storeField (24 * d) 24 fits
  obtain ⟨-, -, -, -, -, mem, -⟩ := done
  refine locked.after fun a k read => ?_
  obtain ⟨-, tok, depth, -⟩ := read.away
  obtain ⟨stack, link⟩ := separate (read.clear clear clearPair)
  rw [mem]
  exact (afterPayload_read (read.apart h.clear (pushApart away clearPair)) depth
    (read.apart h.slot.2.2.2.1 slot) _ _ _ _).trans (effects.keep stack link tok)

/-- The tokenizer, the charge and the spills of the dispatcher avoid the fixed
fields. -/
theorem Locked.charged (locked : Locked vm pair out initial)
    (effects : ReadEffects initial heap (base old) vm)
    (h : PushStack p (dispatchBase old) vm main d 1003)
    (clear : Clear old vm 440) (clearPair : Clear old pair 48)
    (away : DisjointRead (dispatchBase old) 136 pair 48) :
    Locked vm pair out (hashMemory heap (dispatchBase old) vm count) := by
  refine locked.after fun a k read => ?_
  obtain ⟨-, tok, -, charge⟩ := read.away
  obtain ⟨stack, link⟩ := separate (read.clear clear clearPair)
  exact (hashMemory_read (read.apart h.clear (pushApart away clearPair)) charge _ _).trans
    (effects.keep stack link tok)

end BtcLean.Impl.ISA.RV64.Execute
