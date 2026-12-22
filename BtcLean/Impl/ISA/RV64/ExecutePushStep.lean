import BtcLean.Impl.ISA.RV64.ExecutePushFrame
import BtcLean.Impl.ISA.RV64.ExecuteInitialDispatch

/-!
  # A checked data push returns to Step on RV64

  The dispatcher and opcode method each restore their saved link.
  The pushed item points to the bytes supplied by the tokenizer.
  This result stops before Step's stack limit and cursor checks.

  Checked claims:
  * The first nil slice survives both opcode returns.
  * Both linked methods return nil and Step resumes at offset 214.
  * The top item contains the exact incoming slice and each byte
    of its payload agrees with the independently read token.
  * Every prior stack header survives. Only the two nested frames
    and argument slots, depth and new item can change.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {sp bp vm g data : Word} {r : Nat → Word} {m heap : Memory}
  {bytes rest : List UInt8} {pos cap ordinal count : Nat} {token : Script.Token} {s t : State}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

variable {main : Word} {d slots : Nat}

/-- Step receives nil and sees one more item, with the previous stack
intact. The payload is the original script slice even when it is empty. -/
def AfterPush (m : Memory) (sp vm main g data : Word) (d slots pos cap : Nat)
    (token : Script.Token) (t : State) : Prop :=
  let ptr := sliceBase data pos cap token.opcode
  let len := word token.data.length
  let size := sliceCapacity pos cap token.opcode
  t.pc = btcdRV64EngineStepBase + 214 ∧ t.regs 2 = sp + 176 ∧ t.regs 27 = g ∧
  t.regs 10 = 0 ∧ t.regs 11 = 0 ∧ t.mem = afterPayload m sp vm main d ptr len size ∧
  SliceAt t.mem (vm + 288) main (word (d + 1)) (word slots) ∧
  SliceAt t.mem (StackPush.slot main d) ptr len size ∧
  (∀ i, i < 24 * d → t.mem (main + word i) = m (main + word i)) ∧
  ∀ i (hi : i < token.data.length), t.mem (ptr + word i) = token.data[i].toBitVec

/-- The initial nil push and every ordinary push return through
the two checked links with the exact header and payload. -/
theorem PushDispatch.resumeInitial (req : PushDispatch m (sp + 104) vm g data pos cap token s)
    (h : PushStack p sp vm main d slots)
    (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode s.mem)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (code : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode s.mem)
    (method : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (guard : DataAccess p.readable (g + 16) 8)
    (outside : DisjointRead sp 208 (g + 16) 8)
    (room : (readLE m (g + 16) 8).toNat < (sp + 104).toNat)
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (records : DisjointRead sp 208 btcdRV64OpcodesBase (256 * 32))
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (header : SliceAt m (vm + 288) main (word d) (word slots))
    (lo : 1 ≤ token.opcode.toNat ∨
      d = 0 ∧ slots = 1003 ∧ token = ⟨0, []⟩ ∧ EmptyDispatch p)
    (hi : token.opcode.toNat ≤ 78)
    (frame : DisjointRead sp 208 (sliceBase data pos cap token.opcode) token.data.length)
    (depth : DisjointRead (vm + 296) 8 (sliceBase data pos cap token.opcode) token.data.length)
    (item : DisjointRead (StackPush.slot main d) 24 (sliceBase data pos cap token.opcode)
      token.data.length) :
    Returns p s (fun u => u.pc = btcdRV64ExecuteOpcodeBase + 690 ∧
      u.regs 2 = sp + 104 ∧ u.regs 27 = g ∧ u.regs 10 = 0 ∧ u.regs 11 = 0 ∧
      Returns p u (AfterPush m sp vm main g data d slots pos cap token)) := by
  obtain ⟨pc, rs, heap⟩ := s
  obtain ⟨addr, link, top, thread, receiver, opcode, ptr, len, size, mem, byte, contents⟩ := req
  dsimp only at addr link top thread receiver opcode ptr len size mem byte contents mapped code
  subst pc
  have keep : Framed m heap (sp + 104) 104 := by
    rw [mem]
    exact opcodeStores_framed _ _ _ _
  have now : SliceAt heap (vm + 288) main (word d) (word slots) := by
    have clear := h.clear.storeField 104 104 (by decide)
    simp only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat,
      keep _ _ (clear.field 288 8 (by decide)), keep _ _ (clear.field 296 8 (by decide)),
      keep _ _ (clear.field 304 8 (by decide))]
    simpa only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat] using header
  have lookup : DisjointRead sp 136 (rs 11) 1 := by
    rw [opcode]
    simpa using (recordApart records token.opcode).storeField 0 136 (by decide)
  obtain ⟨before, ⟨pc, a, out⟩, run, ret, last, back, rsp, tg, nil, zero, same⟩ :=
    dispatchInitialPush mapped ex h top (by rw [thread]; exact guard)
      (by rw [thread, keep _ _ (outside.storeField 104 104 (by decide))]; exact room)
      (by rw [opcode]; exact recordAccess table token.opcode)
      (by
        rcases lo with positive | ⟨rfl, rfl, rfl, empty⟩
        · exact .inl (by rw [byte]; simpa using (show 0 < token.opcode.toNat by omega))
        exact .inr ⟨byte, rfl, rfl, ptr, len, size, empty⟩)
      (by rw [byte]; simpa using hi)
      lookup receiver ((keep _ _ (h.flag.storeField 104 104 (by decide))).trans disabled)
      now (by rw [link]; decide)
  dsimp only at back rsp tg nil zero same
  rw [link] at back
  subst pc
  refine ⟨before, _, run, ret, last, rfl, rsp.trans top, tg.trans thread, nil, zero, ?_⟩
  rw [mem, link, ptr, len, size] at same
  let arg := sliceBase data pos cap token.opcode
  let width := word token.data.length
  let capacity := sliceCapacity pos cap token.opcode
  change out = afterPayload m sp vm main d arg width capacity at same
  have saved : readLE out (sp + 104) 8 = btcdRV64EngineStepBase + 214 := by
    rw [same]
    exact h.link ..
  have read := Spend.rvSlot (off := 104) (n := 8) h.read h.align (by decide) (by decide) (by decide)
  have image := CheckedTrace.mapped (run.tail last) code method.2
  obtain ⟨before', u, tail, ret', step, pc', stack, tls, heap', noErr, unused⟩ :=
    leaveOpcode (r := a) image method (rsp.trans top) saved (by decide) read
  refine ⟨before', u, tail, ret', step, pc', ?_, tls.trans (tg.trans thread),
    noErr.trans nil, unused.trans zero, heap'.trans same, ?_⟩
  · rw [stack, BitVec.add_assoc]
    rfl
  rw [heap', same]
  obtain ⟨updated, pushed⟩ := h.fields header arg width capacity
  refine ⟨updated, pushed, h.previous m arg width capacity, ?_⟩
  intro i hi
  dsimp only
  rw [afterPayload_byte frame depth item m arg width capacity i hi,
    ← keep.byte (frame.storeField 104 104 (by decide)) hi, ← ptr]
  exact contents i hi

/-- At the linked dispatcher entry the saved opcode link and the
incoming slice suffice to follow both checked returns back to Step.
The backing array has spare capacity and the write barrier is off. -/
theorem PushDispatch.resume (req : PushDispatch m (sp + 104) vm g data pos cap token s)
    (h : PushStack p sp vm main d slots)
    (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode s.mem)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (code : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode s.mem)
    (method : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (guard : DataAccess p.readable (g + 16) 8)
    (outside : DisjointRead sp 208 (g + 16) 8)
    (room : (readLE m (g + 16) 8).toNat < (sp + 104).toNat)
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (records : DisjointRead sp 208 btcdRV64OpcodesBase (256 * 32))
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (header : SliceAt m (vm + 288) main (word d) (word slots))
    (lo : 1 ≤ token.opcode.toNat) (hi : token.opcode.toNat ≤ 78)
    (frame : DisjointRead sp 208 (sliceBase data pos cap token.opcode) token.data.length)
    (depth : DisjointRead (vm + 296) 8 (sliceBase data pos cap token.opcode) token.data.length)
    (item : DisjointRead (StackPush.slot main d) 24 (sliceBase data pos cap token.opcode)
      token.data.length) :
    Returns p s (fun u => u.pc = btcdRV64ExecuteOpcodeBase + 690 ∧
      u.regs 2 = sp + 104 ∧ u.regs 27 = g ∧ u.regs 10 = 0 ∧ u.regs 11 = 0 ∧
      Returns p u (AfterPush m sp vm main g data d slots pos cap token)) := by
  exact PushDispatch.resumeInitial req h mapped ex code method guard outside room table records
    disabled header (.inl lo) hi frame depth item

end BtcLean.Impl.ISA.RV64.Execute
