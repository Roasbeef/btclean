import BtcLean.Impl.ISA.RV64.ExecuteEngineFields
import BtcLean.Impl.ISA.RV64.ExecuteLoopEnv
import BtcLean.Impl.ISA.RV64.ExecuteSwitchFields

/-!
  # The engine fields that a data push keeps on RV64

  A push changes the tokenizer, the opcode index and the length of the main
  stack. The operation count stays the same but is stated elsewhere.

  Checked claims:
  * All other fields of the engine survive a whole dispatched push.
  * Step's saved pointer to the tokenizer is right after the push.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap out initial : Memory} {r : Nat → Word}
  {old g vm pair main data : Word} {d pos n : Nat} {token : Script.Token} {t : State}

/-- A dispatched push keeps the other fields of the engine. -/
theorem AfterPush.engineKept
    (done : AfterPush heap (dispatchBase old) vm main g data d 1003 pos n token t)
    (effects : ReadEffects out heap (base old) vm)
    (stored : ∀ a k, DisjointRead (base old) 296 a k → DisjointRead (vm + 160) 8 a k →
      readLE out a k = readLE initial a k)
    (h : PushStack p (dispatchBase old) vm main d 1003) (clear : Clear old vm 440)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003)) :
    EngineKept vm initial t.mem ∧ readLE t.mem (base old + 248) 8 = vm + 176 := by
  have fitsSlot : 24 * d + 24 ≤ 24 * 1003 := by have := h.space; omega
  obtain ⟨_, _, _, _, _, mem, _⟩ := done
  constructor
  · intro off k fits token_ depth _
    obtain ⟨stack, link⟩ := separate (clear.field (off := word off) (j := k) (by
      rw [word, BitVec.toNat_ofNat]
      omega))
    rw [mem]
    have size := field_apart (vm := vm) (at_ := 296) (size := 8) fits (by omega) (by decide)
    have scan := field_apart (vm := vm) (at_ := 176) (size := 88) fits (by omega) (by decide)
    have index := field_apart (vm := vm) (at_ := 160) (size := 8) fits (by omega) (by decide)
    exact (afterPayload_read (h.clear.field off k fits) size (h.slot.2.2.2.1.field off k fits)
      _ _ _ _).trans ((effects.keep stack link scan).trans (stored _ _ stack index))
  have upper : DisjointRead (base old) 296 main (24 * 1003) := by
    rw [← pushTop]
    exact array.storeField 176 296 (by decide)
  have slot : DisjointRead (StackPush.slot main d) 24 (base old + 248) 8 := by
    simpa [StackPush.slot, word] using
      (upper.flip.storeField (24 * d) 24 fitsSlot).field 248 8 (by decide)
  have frame : DisjointRead (dispatchBase old) 208 (base old + 248) 8 := by
    rw [← pushTop, BitVec.add_assoc]
    simpa using DisjointRead.atOffsets (dispatchBase old) (dst := 0)
      (src := 424) (width := 208) (count := 8) (by decide)
  have depth := ((separate clear).1.flip.storeField 296 8 (by decide)).field 248 8 (by decide)
  rw [mem]
  exact (afterPayload_read frame depth slot _ _ _ _).trans (effects.slots (separate clear).1).2.2

end BtcLean.Impl.ISA.RV64.Execute
