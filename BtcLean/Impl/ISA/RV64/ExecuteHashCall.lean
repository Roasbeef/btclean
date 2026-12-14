import BtcLean.Impl.ISA.RV64.ExecuteDupEffects
import BtcLean.Impl.ISA.RV64.ExecuteHashSelect

/-!
  # The checked RV64 OP_HASH160 call

  The linked dispatcher reads the opcode again after saving
  the link and slice pointer. The handler receives a nil data
  slice. The key to hash is on the inherited main stack.

  Checked claims:
  * The counted dispatch selects opcodeHash160 with the expected ABI.
  * Its only stores are the two prologue spills.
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


/-- OP_HASH160 carries no inline payload. -/
def hashToken : Script.Token := ⟨169, []⟩

/-- Both prologues save the link and nil argument pointer.
The engine's operation count increases by one. -/
def hashMemory (m : Memory) (sp vm : Word) (count : Nat) : Memory :=
  dispatchStores (dupCharged m sp vm 0 count) sp (btcdRV64ExecuteOpcodeBase + 690) 0

/-- At the first instruction of opcodeHash160, the live arguments
include the original opcode record and the receiver in x14. -/
def HashCall (sp vm g : Word) (t : State) : Prop :=
  t.pc = btcdRV64OpcodeHash160Base ∧ t.regs 1 = btcdRV64DispatchOpcodeBase + 2710 ∧
  t.regs 2 = sp ∧ t.regs 27 = g ∧ t.regs 10 = record btcdRV64OpcodesBase 169 ∧
  t.regs 11 = 0 ∧ t.regs 12 = 0 ∧ t.regs 13 = 0 ∧ t.regs 14 = vm

/-- With the OP_HASH160 record and a successful charge, the checked
dispatcher calls the linked handler and leaves the exact spill words. -/
theorem CountedDispatch.hash {size : Nat}
    (req : CountedDispatch m (sp + 104) vm g data pos size count hashToken s)
    (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode s.mem)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (h : PushStack p sp vm main d n)
    (guard : DataAccess p.readable (g + 16) 8)
    (outside : DisjointRead sp 208 (g + 16) 8) (obj : DisjointRead vm 440 (g + 16) 8)
    (room : (readLE m (g + 16) 8).toNat < (sp + 104).toNat)
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (records : DisjointRead sp 208 btcdRV64OpcodesBase (256 * 32)) :
    CheckedArrives p s (fun t => HashCall sp vm g t ∧ t.mem = hashMemory m sp vm count) := by
  obtain ⟨pc, a, out⟩ := s
  obtain ⟨start, link, top, thread, recv, recPtr, ptr, len, cap, same, byte⟩ := req
  dsimp only at start link top thread recv recPtr ptr len cap same byte mapped
  subst pc
  change a 12 = 0 at ptr
  change out = dupCharged m sp vm (a 12) count at same
  rw [ptr] at same
  subst out
  have limit := dupCharged_read outside (obj.storeField 376 8 (by decide)) m 0 count
  have write : Span p.writable sp 136 := by simpa using h.write.field 0 136 (by decide)
  obtain ⟨⟨pc, b, out⟩, entry, addr, rsp, tg, vm', rec', raw, size', max', mem⟩ :=
    dispatchEntry mapped ex (pushCodeApart write ex) write h.align top
      (by rw [thread]; exact guard) (by rw [thread, limit]; exact room)
  dsimp only at addr rsp tg vm' rec' raw size' max' mem
  subst pc out
  have saved := dispatchStores_framed (dupCharged m sp vm 0 count) sp (a 1) (a 12)
  have safe : DisjointRead sp 136 (a 11) 1 := by
    rw [recPtr]
    simpa using (recordApart records hashToken.opcode).storeField 0 136 (by decide)
  obtain ⟨t, run, pc, back, stack, thr, op, arg, length, endArg, engine, exactMem⟩ :=
    selectHash (r := b) (entry.mapped mapped ex.2) ex
      (by rw [rec', recPtr]; exact recordAccess table _)
      (by rw [rec', saved _ _ safe, byte]; rfl)
  refine ⟨t, entry.trans run, ⟨pc, back, stack.trans rsp, thr.trans (tg.trans thread),
    op.trans (rec'.trans recPtr), arg.trans (raw.trans ptr), length.trans (size'.trans len),
    endArg.trans (max'.trans cap), engine.trans (vm'.trans recv)⟩, ?_⟩
  rw [link, ptr] at exactMem
  exact exactMem

end BtcLean.Impl.ISA.RV64.Execute
