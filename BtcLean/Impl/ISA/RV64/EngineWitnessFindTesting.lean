import BtcLean.Impl.ISA.RV64.EngineWitnessFindDecision

/-!
  # The checked starting point of one RV64 prefix test

  Checked claims:
  * The three local writes preserve every previously copied byte.
  * A matching prefix alone reaches another test, at cursor 23
    with the deletion bit set. Otherwise the opcode reader follows.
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

variable {f g c e : State} {idx len : Nat}

variable {output : List UInt8} {changed : Bool}

/-- The loop is about to compare the pattern at the current
position, with the complete output prefix already saved. -/
structure FindTesting (h bytes : List UInt8) (idx : Nat) (output : List UInt8)
    (changed : Bool) (s : State) : Prop where
  /-- Both operands and links are live. -/
  view : FindView h bytes s.mem
  /-- The next store saves the cursor before the length check. -/
  pc : s.pc = btcdRV64FindAndDeleteBase + 230
  /-- The scan's frame and goroutine remain current. -/
  caller : s.regs 2 = findSP ∧ s.regs 27 = 0x6000
  /-- The original pattern width, script length, cursor and deletion bit are live. -/
  args : s.regs 5 = word (Script.pushEncoding bytes).length ∧ s.regs 6 = 25 ∧
    s.regs 7 = word idx ∧ s.regs 8 = (if changed then 1 else 0)
  /-- The output header was written before the preceding copy. -/
  saved : FindHeader output.length s.mem
  /-- The comparison starts at an actual boundary. -/
  cursor : idx ∈ [0, 1, 2, 23, 24, 25]
  /-- No more bytes have been emitted than consumed. -/
  room : output.length ≤ idx
  /-- The emitted prefix has exactly the represented contents. -/
  stored : ∀ i (hi : i < output.length), s.mem (deletionPtr + word i) = output[i].toBitVec

/-- One prefix test reaches either the next opcode reader or the
repeat comparison following a complete match. -/
theorem FindTesting.once (test : FindTesting h bytes idx output changed s) :
    ∃ t, CheckedTrace permissions s t ∧ FindFrame s.mem t.mem ∧
      ((¬(idx = 2 ∧ bytes = h) ∧ FindMarked h bytes idx output changed t) ∨
       ((idx = 2 ∧ bytes = h) ∧ FindTesting h bytes 23 output true t)) := by
  have code := test.view.code 4 rfl
  have bound : idx ≤ 25 := by
    have cursor := test.cursor
    simp at cursor
    omega
  obtain ⟨width, len, index, flag⟩ := test.args
  obtain ⟨u, trace, site, top, thread, count, cap, pos, writes⟩ :=
    findTest code.1 code.2.1
      (separate (by decide) (by decide +kernel) (by decide +kernel))
      (writable (by decide) (by decide)) (by decide) test.caller.1 width len index flag
      bound (signatureTotal test.view.limit)
  rw [← test.pc] at trace
  have localFrame : Framed s.mem u.mem (findSP + 8) 112 := by
    rw [writes]
    exact findTestFrame
  have frame := FindFrame.locals localFrame
  have view := test.view.after frame
  have saved : FindLocals idx output.length changed u.mem := by
    rw [writes]
    exact test.saved.test
  obtain ⟨t, path, sp, g, mem, answer⟩ := view.decision saved site
    ⟨top, thread.trans test.caller.2⟩ count cap pos test.cursor
  have copied : ∀ i (hi : i < output.length),
      t.mem (deletionPtr + word i) = output[i].toBitVec := by
    intro i hi
    rw [mem]
    exact (localFrame.byte (separate (by decide) (by decide) (by decide))
      (hi.trans_le (test.room.trans bound))).trans (test.stored i hi)
  refine ⟨t, trace.trans path, mem.symm ▸ frame, ?_⟩
  rcases answer with ⟨miss, pc, size, same⟩ | ⟨hit, pc, size, orig, next, bit⟩
  · exact .inl ⟨miss, mem.symm ▸ view, pc, ⟨sp, g⟩, ⟨size, same⟩, mem.symm ▸ saved,
      test.cursor, test.room, copied⟩
  have enough := test.room
  rw [hit.1] at enough
  exact .inr ⟨hit, mem.symm ▸ view, pc, ⟨sp, g⟩, ⟨size, orig, next, bit⟩,
    mem.symm ▸ saved.header, by simp, enough.trans (by decide), copied⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
