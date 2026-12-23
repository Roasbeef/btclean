import BtcLean.Impl.ISA.RV64.ExecuteNilReturn
import BtcLean.Impl.ISA.RV64.ExecutePushStep

/-!
  # The RV64 nil-slice return reaches Step

  Checked claims:
  * Both real calls return with an empty slot above the previous stack.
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

/-- After OP_0, Step observes the new nil slot, the previous items,
and the two zero error words. -/
theorem PushDispatch.resumeNil (req : PushDispatch m (sp + 104) vm g data pos cap token s)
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
    (nilItem : token = ⟨0, []⟩) :
    Returns p s (fun u => u.pc = btcdRV64ExecuteOpcodeBase + 690 ∧
      u.regs 2 = sp + 104 ∧ u.regs 27 = g ∧ u.regs 10 = 0 ∧ u.regs 11 = 0 ∧
      Returns p u (AfterPush m sp vm main g data d slots pos cap token)) := by
  subst token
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
    simpa using (recordApart records 0).storeField 0 136 (by decide)
  obtain ⟨before, ⟨pc, a, out⟩, run, ret, last, back, rsp, tg, nil, zero, same⟩ :=
    dispatchNil mapped ex h top (by rw [thread]; exact guard)
      (by rw [thread, keep _ _ (outside.storeField 104 104 (by decide))]; exact room)
      (by rw [opcode]; exact recordAccess table 0)
      byte ptr lookup receiver ((keep _ _ (h.flag.storeField 104 104 (by decide))).trans disabled)
      now (by rw [link]; decide)
  dsimp only at back rsp tg nil zero same
  rw [link] at back
  subst pc
  refine ⟨before, _, run, ret, last, rfl, rsp.trans top, tg.trans thread, nil, zero, ?_⟩
  rw [mem, link, ptr] at same
  let arg := (0 : Word)
  let width := (0 : Word)
  let capacity := (0 : Word)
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
  exact False.elim (Nat.not_lt_zero i hi)

end BtcLean.Impl.ISA.RV64.Execute
