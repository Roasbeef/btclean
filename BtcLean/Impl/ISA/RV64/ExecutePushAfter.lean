import BtcLean.Impl.ISA.RV64.ExecutePushFields

/-!
  # The RV64 state after a supported data push

  Both opcode methods return to Step. The resulting state records
  the new depth and cursor separately from the index of the opcode
  just executed and the number of charged operations.

  Checked claims:
  * The push leaves the saved links and protected ranges intact.
  * Input is ready at the advanced byte cursor. The selected script,
    execution flags and empty alternate stack survive the push.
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

/-- The linked methods have returned to the Step stack check.
The opcode index still identifies the push just executed. -/
structure PushAfter (live : Word → Prop) (m : Memory)
    (old vm main ra g data index : Word) (bytes : List UInt8)
    (pos cap d ordinal count : Nat) (t : State) : Prop where
  /-- The caller resumes immediately after executeOpcode. -/
  pc : t.pc = btcdRV64EngineStepBase + 214
  /-- Step's original stack pointer is restored. -/
  top : t.regs 2 = base old
  /-- The goroutine is preserved. -/
  thread : t.regs 27 = g
  /-- The error interface has a nil type. -/
  nil : t.regs 10 = 0
  /-- The error interface has a nil value. -/
  value : t.regs 11 = 0
  /-- The selected script and push conditions are unchanged. -/
  fields : PushFields t.mem vm index
  /-- The saved caller links and receiver slots are intact. -/
  calls : SavedCalls t.mem (base old) vm ra
  /-- The main header records the new stack depth. -/
  header : SliceAt t.mem (vm + 288) main (word d) 1003
  /-- The tokenizer is ready at the cursor after the push. -/
  input : Input t.mem (vm + 176) data btcdRV64Slot btcdRV64OpcodesBase
    btcdRV64SuccessBase btcdRV64Barrier bytes pos cap
  /-- The tokenizer has published this opcode's ordinal. -/
  current : (readLE t.mem (vm + 208) 4).truncate 32 = BitVec.ofNat 32 ordinal
  /-- Step has yet to advance its opcode index. -/
  opcode : readLE t.mem (vm + 160) 8 = word ordinal
  /-- No charge is due for a data push. -/
  charged : readLE t.mem (vm + 376) 8 = word count
  /-- All original protected reads outside the constructor are intact. -/
  kept : Preserved live old 296 m t.mem

/-- Any data push with space in the main allocation establishes
the Step post-call state at its exact next byte and stack depth. -/
theorem AfterPush.after
    (done : AfterPush heap (dispatchBase old) vm main g data d 1003 pos capacity.toNat token t)
    (post : PushPost t.mem (base old) vm data bytes pos capacity.toNat ordinal count token)
    (read : ReadPost step.mem heap (base old) vm data bytes pos capacity.toNat ordinal count
      token rest)
    (calls : SavedCalls heap (base old) vm ra) (fields : PushFields heap vm index)
    (kept : Preserved live old 296 m heap) (free : StackClear live old)
    (env : Setup p live old m) (image : ParserImage p live m old g)
    (ctx : ParseInput p live m old g data capacity bytes)
    (engine : Allocated p live old vm 440) (clear : DisjointRead (base old) 296 vm 440)
    (items : Allocated p (roots live vm pair) old main (24 * 1003))
    (frame : DispatchStack p live old vm main)
    (h : PushStack p (dispatchBase old) vm main d 1003)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003)) :
    PushAfter live m old vm main ra g data index bytes (pos + token.byteSize)
      capacity.toNat (d + 1) ordinal count t := by
  obtain ⟨pc, top, thread, nil, val, mem, header, _⟩ := done
  obtain ⟨view, _, current, opcode, charged, link, recv, _⟩ := post
  have previous := read.2.1.2.2.1
  have size : 24 * d + 24 ≤ 24 * 1003 := by have := h.space; omega
  have upper : DisjointRead (base old) 296 main (24 * 1003) := by
    rw [← pushTop]
    exact array.storeField 176 296 (by decide)
  have field (off : Word) (k : Nat) (fits : off.toNat + k ≤ 440)
      (safe : ∀ j : Fin k, 8 ≤ (off + word j.val - 296).toNat) :
      readLE t.mem (vm + off) k = readLE heap (vm + off) k := by
    rw [mem]
    exact afterPayload_read (by simpa using h.clear.field off.toNat k fits)
      (DisjointRead.atOffsets vm safe) (by simpa using h.slot.2.2.2.1.field off.toNat k fits)
      _ _ _ _
  have keep (off : Word) (used : off = 256 ∨ off = 280 ∨ off = 288) :
      readLE t.mem (base old + off) 8 = readLE heap (base old + off) 8 := by
    have fits : off.toNat + 8 ≤ 296 := by rcases used with rfl | rfl | rfl <;> decide
    have spill : DisjointRead (dispatchBase old) 208 (base old + off) 8 := by
      rw [← pushTop, BitVec.add_assoc]
      suffices DisjointRead (dispatchBase old + 0) 208
          (dispatchBase old + (176 + off)) 8 by simpa using this
      apply DisjointRead.atOffsets
      rcases used with rfl | rfl | rfl <;> decide
    have miss := (clear.flip.storeField 296 8 (by decide)).field off.toNat 8 fits
    have slot := (upper.field _ _ size).flip.field off.toNat 8 fits
    rw [mem]
    exact afterPayload_read spill (by simpa using miss)
      (by simpa [StackPush.slot, word] using slot) _ _ _ _
  have liveData : Preserved live old 296 m t.mem := by
    intro a k alive away
    have spill := pushApart (frame.outside a k alive away) (free a k alive away)
    have depth := (engine.apart alive).storeField 296 8 (by decide)
    have slot := (items.apart (alive.mono fun _ h => Or.inl (Or.inl h))).storeField _ _ size
    rw [mem]
    exact (afterPayload_read spill depth slot _ _ _ _).trans (kept a k alive away)
  refine ⟨pc, top.trans (pushTop old), thread, nil, val, ?_,
    ⟨link, (keep 256 (by decide)).trans calls.2.1, recv,
      (keep 280 (by decide)).trans calls.2.2.2.1, (keep 288 (by decide)).trans calls.2.2.2.2⟩,
    header, ⟨view, image.afterTables ctx.outside liveData, ?_, ?_, (env.after liveData).disabled⟩,
    current, opcode, charged, liveData⟩
  · simp (disch := decide) only [PushFields, field]
    exact fields
  · rw [BitVec.add_assoc, field _ _ (by decide) (by decide)]
    simpa [BitVec.add_assoc] using previous.capacity
  rw [BitVec.add_assoc, field _ _ (by decide) (by decide)]
  simpa [BitVec.add_assoc] using previous.clear

end BtcLean.Impl.ISA.RV64.Execute
