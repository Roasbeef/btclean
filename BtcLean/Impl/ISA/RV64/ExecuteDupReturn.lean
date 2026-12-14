import BtcLean.Impl.ISA.RV64.ExecuteDupPreserve

/-!
  # The counted OP_DUP return to Step

  The stack pointer for these claims is the dispatcher's frame base.
  The opcode and Step frames start 104 and 176 bytes above this base.

  Checked claims:
  * A counted dispatch on byte 118 returns nil through both linked
    method epilogues and resumes Step at offset 214.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index value : Word} {step u w : State}

variable {raw : Word} {size : Nat}

/-- Step receives nil and the exact stores of the linked OP_DUP path. -/
def DupReturned (m : Memory) (sp vm main g raw : Word) (count d : Nat)
    (value len cap : Word) (t : State) : Prop :=
  t.pc = btcdRV64EngineStepBase + 214 ∧ t.regs 2 = sp + 176 ∧ t.regs 27 = g ∧
  t.regs 10 = 0 ∧ t.regs 11 = 0 ∧
  t.mem = dupMemory m sp vm main raw count d value len cap

/-- The counted OP_DUP dispatch returns to the caller through
the actual dispatcher and executeOpcode return instructions. -/
theorem CountedDispatch.dup
    (req : CountedDispatch m (sp + 104) vm g data pos size count token s)
    (op : token.opcode = 118) (bound : d + 1 ≤ 1000)
    (code : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode s.mem)
    (method : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode s.mem)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (image : Mapped btcdRV64DupNBase btcdRV64DupN s.mem)
    (text : TextAccess p btcdRV64DupNBase btcdRV64DupN.size)
    (h : PushStack p sp vm main (d + 1) n) (deep : DupFrame p sp vm main n)
    (guard : DataAccess p.readable (g + 16) 8)
    (outside : DisjointRead sp 208 (g + 16) 8) (obj : DisjointRead vm 440 (g + 16) 8)
    (room : (readLE m (g + 16) 8).toNat < (sp + 104).toNat)
    (extra : (readLE m (g + 16) 8).toNat < (dupBase sp + 128).toNat)
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (records : DisjointRead sp 208 btcdRV64OpcodesBase (256 * 32))
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (header : SliceAt m (vm + 288) main (word (d + 1)) (word n))
    (elem : SliceAt m (StackPush.slot main d) value len cap) :
    CheckedArrives p s
      (DupReturned m sp vm main g (sliceBase data pos size token.opcode)
        count (d + 1) value len cap) := by
  obtain ⟨pc, a, out⟩ := s
  obtain ⟨start, link, top, thread, recv, record, ptr, _, _, same, byte⟩ := req
  dsimp only at start link top thread recv record ptr same byte code mapped image
  subst pc
  change out = dupCharged m sp vm (a 12) count at same
  subst out
  have off := (dupCharged_read h.flag (h.engineFlag.storeField 376 8 (by decide))
    m (a 12) count).trans disabled
  have stack := dupCharged_slice (h.clear.field 288 24 (by decide))
    (show DisjointRead (vm + 376) 8 (vm + 288) 24 from DisjointRead.atOffsets vm (by decide))
    header (a 12) count
  have space := h.space
  have fits : 24 * d + 24 ≤ 24 * n := by omega
  have item := dupCharged_slice (h.separate.field _ _ fits)
    ((h.away.storeField 376 8 (by decide)).field _ _ fits) elem (a 12) count
  have limit := dupCharged_read outside (obj.storeField 376 8 (by decide)) m (a 12) count
  have recordSafe := recordApart records token.opcode
  obtain ⟨_, ⟨pc, b, out⟩, body, _, ret, dest, rsp, tg, nil, zero, mem⟩ :=
    dispatchDup (r := a) bound mapped ex image text h deep top
      (by rw [thread]; exact guard)
      (by rw [thread]; simpa using outside.storeField 0 136 (by decide))
      (by rw [thread, limit]; exact room) (by rw [thread, limit]; exact extra)
      (by rw [record]; exact recordAccess table _) (by rw [byte, op]; rfl)
      (by rw [record]; simpa using recordSafe.storeField 0 136 (by decide))
      recv off stack item (by rw [link]; decide)
  dsimp only at dest rsp tg nil zero mem
  rw [link] at dest mem
  subst pc out
  have run := body.tail ret
  obtain ⟨_, t, leave, _, last, back, sp', g', same, left, right⟩ :=
    leaveOpcode (CheckedTrace.mapped run code method.2) method (rsp.trans top)
      (dupMemory_link h m (a 12) count value len cap) (by decide)
      (Spend.rvSlot h.read h.align (by decide) (by decide) (by decide))
  refine ⟨t, run.trans (leave.tail last), back, ?_, g'.trans (tg.trans thread),
    left.trans nil, right.trans zero, ?_⟩
  · rw [sp', BitVec.add_assoc]
    rfl
  rw [← ptr]
  exact same

end BtcLean.Impl.ISA.RV64.Execute
