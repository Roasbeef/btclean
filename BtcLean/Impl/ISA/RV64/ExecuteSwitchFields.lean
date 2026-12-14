import BtcLean.Impl.ISA.RV64.ExecuteSwitchSelect
import BtcLean.Impl.ISA.RV64.ExecuteSwitchInstall

/-!
  # The saved script-switch inputs in RV64 Step

  The constructor leaves two script headers outside the engine.
  Step saves the address of the embedded tokenizer before calling Next.

  Checked claims:
  * The script array and saved tokenizer pointer survive every push.
  * The engine version and locking header still describe the original call.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}
  {tokens : List Script.Token} {out : Memory} {pk : List UInt8}

/-- The fields needed only on the transition to the locking script. -/
structure SwitchInputs (sp vm pair data len cap : Word) (heap : Memory) : Prop where
  /-- Step saved the address of its embedded tokenizer. -/
  saved : readLE heap (sp + 248) 8 = vm + 176
  /-- The engine is still on the base script version. -/
  zero : readLE heap (vm + 80) 2 = 0
  /-- The engine points to the original pair. -/
  ptr : readLE heap (vm + 128) 8 = pair
  /-- The second slice belongs to the locking script. -/
  locking : SliceAt heap (pair + 24) data len cap

/-- At any occupied depth the new push leaves the locking header,
engine version and pair pointer intact and refreshes the saved
tokenizer pointer. Entry may write its frame or the opcode index. -/
theorem AfterPush.switchStored {initial : Memory}
    (done : AfterPush heap (dispatchBase old) vm main (r 27) data d 1003 pos n token t)
    (effects : ReadEffects out heap (base old) vm)
    (stored : ∀ a k, DisjointRead (base old) 296 a k → DisjointRead (vm + 160) 8 a k →
      readLE out a k = readLE initial a k)
    (zero : readLE initial (vm + 80) 2 = 0) (ptr : readLE initial (vm + 128) 8 = pair)
    (locking : SliceAt initial (pair + 24) (r 10) (r 11) (r 12))
    (success : Success p live old vm pair m r script len sigCap main alt s)
    (h : PushStack p (dispatchBase old) vm main d 1003)
    (clear : Clear old vm 440) (clearPair : Clear old pair 48)
    (away : DisjointRead (dispatchBase old) 136 pair 48)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003)) :
    SwitchInputs (base old) vm pair (r 10) (r 11) (r 12) t.mem := by
  have fitsSlot : 24 * d + 24 ≤ 24 * 1003 := by have := h.space; omega
  have data := returnedFrame success
  have pairEngine := (data.array.apart data.engine.protectedSpan).flip
  have pairItem : DisjointRead (StackPush.slot main d) 24 pair 48 := by
    have whole := success.2.2.2.2.2.2.2.1.apart data.array.protectedSpan
    simpa [StackPush.slot, word] using whole.storeField (24 * d) 24 fitsSlot
  obtain ⟨_, _, _, _, _, mem, _⟩ := done
  have field (off : Word) (k : Nat) (fits : off.toNat + k ≤ 440)
      (ordinal : ∀ j : Fin k, 8 ≤ (off + word j.val - 160).toNat)
      (depth : ∀ j : Fin k, 8 ≤ (off + word j.val - 296).toNat)
      (tok : ∀ j : Fin k, 88 ≤ (off + word j.val - 176).toNat) :
      readLE t.mem (vm + off) k = readLE initial (vm + off) k := by
    obtain ⟨stack, link⟩ := separate (clear.field fits)
    rw [mem]
    exact (afterPayload_read (by simpa using h.clear.field off.toNat k fits)
      (DisjointRead.atOffsets vm depth) (by simpa using h.slot.2.2.2.1.field off.toNat k fits)
      _ _ _ _).trans ((effects.keep stack link (DisjointRead.atOffsets vm tok)).trans
        (stored _ _ stack (DisjointRead.atOffsets vm ordinal)))
  have header (off : Word) (fits : off.toNat + 8 ≤ 48) :
      readLE t.mem (pair + off) 8 = readLE initial (pair + off) 8 := by
    obtain ⟨stack, link⟩ := separate (clearPair.field fits)
    have gap := (pushApart away clearPair).field off.toNat 8 fits
    have other := pairItem.field off.toNat 8 fits
    have sep : DisjointRead vm 440 (pair + off) 8 := by simpa using pairEngine.field _ _ fits
    rw [mem]
    exact (afterPayload_read (by simpa using gap) (sep.storeField 296 8 (by decide))
      (by simpa using other) _ _ _ _).trans
      ((effects.keep stack link (sep.storeField 176 88 (by decide))).trans
        (stored _ _ stack (sep.storeField 160 8 (by decide))))
  refine ⟨?_, (field _ _ (by decide) (by decide) (by decide) (by decide)).trans zero,
    (field _ _ (by decide) (by decide) (by decide) (by decide)).trans ptr, ?_⟩
  · have upper : DisjointRead (base old) 296 main (24 * 1003) := by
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
  simp (disch := decide) only [SliceAt, BitVec.add_assoc, header]
  simpa only [SliceAt, BitVec.add_assoc] using locking

/-- The first dispatch preserves the saved tokenizer pointer,
version, pair pointer and complete locking-script header. -/
theorem AfterPush.switchInputs
    (done : AfterPush heap (dispatchBase old) vm main (r 27) data 0 1003 0 n token t)
    (effects : ReadEffects step.mem heap (base old) vm)
    (entry : AtStep s.mem (base old) vm ra (r 27) step)
    (success : Success p live old vm pair m r script len sigCap main alt s)
    (h : PushStack p (dispatchBase old) vm main 0 1003)
    (clear : Clear old vm 440) (clearPair : Clear old pair 48)
    (away : DisjointRead (dispatchBase old) 136 pair 48)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003)) :
    SwitchInputs (base old) vm pair (r 10) (r 11) (r 12) t.mem := by
  have stored : Framed s.mem step.mem (base old) 296 := by
    rw [entry.2.2.2.2.2]
    exact saved_framed _ _ _ _
  exact done.switchStored effects (fun _ _ stack _ => stored _ _ stack) (ordinary success).1
    (by simpa using success.headers.1.1) (returnedFrame success).locking success h
    clear clearPair away array

end BtcLean.Impl.ISA.RV64.Execute
