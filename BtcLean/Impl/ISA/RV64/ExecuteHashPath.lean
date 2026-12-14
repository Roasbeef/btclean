import BtcLean.Impl.ISA.RV64.ExecuteHashCall
import BtcLean.Impl.ISA.RV64.ExecuteDupPath

/-!
  # The RV64 handler after token publication

  The execution path rereads the linked record, charges the
  operation and dispatches on that record. Handler entry is the
  last state here.

  Checked claims:
  * The charged handler receives the actual record and engine.
  * The opcode and dispatch links remain on the checked stack.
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


/-- After the tokenizer publishes OP_HASH160 and before any
handler instruction, only the charge and the call spills change. -/
theorem ReadPath.hash {size : Nat}
    (path : ReadPath p (sp + 176) vm g data bytes pos size ordinal count hashToken rest s t)
    (limit : count < 201)
    (code : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode t.mem)
    (method : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode t.mem)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (h : PushStack p sp vm main d n)
    (guard : DataAccess p.readable (g + 16) 8)
    (outside : DisjointRead sp 208 (g + 16) 8) (obj : DisjointRead vm 440 (g + 16) 8)
    (room : (readLE t.mem (g + 16) 8).toNat < (sp + 104).toNat)
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (records : DisjointRead sp 208 btcdRV64OpcodesBase (256 * 32))
    (apart : DisjointRead vm 440 btcdRV64OpcodesBase (256 * 32))
    (fields : PushFields t.mem vm index) :
    CheckedArrives p t (fun w => HashCall sp vm g w ∧
      w.mem = hashMemory t.mem sp vm count) := by
  obtain ⟨v, run, req⟩ :=
    path.charge (by decide) (by decide) (by decide) (by decide) limit code method h guard
      room table records apart fields
  obtain ⟨w, finish, result⟩ := req.hash (run.mapped mapped ex.2) ex h guard outside
    obj room table records
  exact ⟨w, run.trans finish, result⟩

/-- The two calls and charge preserve each word outside their
frames and the charge slot. -/
theorem hashMemory_read {a : Word} {k : Nat} (stack : DisjointRead sp 208 a k)
    (charged : DisjointRead (vm + 376) 8 a k) (m : Memory) (count : Nat) :
    readLE (hashMemory m sp vm count) a k = readLE m a k :=
  (dispatchStores_framed _ _ _ _ a k (by simpa using stack.storeField 0 136 (by decide))).trans
    (dupCharged_read stack charged m 0 count)

/-- The dispatch link points back to executeOpcode and the
enclosing link points back to the pending Step check. -/
theorem hashMemory_links (h : PushStack p sp vm main d n) (m : Memory) (count : Nat) :
    readLE (hashMemory m sp vm count) sp 8 = btcdRV64ExecuteOpcodeBase + 690 ∧
    readLE (hashMemory m sp vm count) (sp + 104) 8 = btcdRV64EngineStepBase + 214 := by
  have miss := h.clear.flip.storeField 376 8 (by decide)
  unfold hashMemory
  constructor
  · rw [dispatchStores, show sp + 0 = sp by simp]
    refine ((show DisjointRead (sp + 128) 8 sp 8 from ?_).read_store _ _).trans
      (Scan.read_eight ..)
    simpa using (show DisjointRead (sp + 128) 8 (sp + 0) 8 from
      DisjointRead.atOffsets sp (by decide))
  simp (disch := decide) only [dispatchStores, DisjointRead.read_field]
  unfold dupCharged
  refine ((miss.field 104 8 (by decide)).read_store _ _).trans ?_
  simp (disch := decide) only [opcodeStores, BitVec.add_assoc, BitVec.ofNat_eq_ofNat,
    BitVec.reduceAdd, DisjointRead.read_field]
  exact Scan.read_eight ..

/-- The call spills leave the new operation count unchanged. -/
theorem hashMemory_count (h : PushStack p sp vm main d n) (m : Memory) (count : Nat) :
    readLE (hashMemory m sp vm count) (vm + 376) 8 = word (count + 1) := by
  have outer : DisjointRead sp 136 vm 440 := by simpa using h.clear.storeField 0 136 (by decide)
  exact (dispatchStores_framed _ _ _ _ _ _ (outer.field 376 8 (by decide))).trans
    (Scan.read_eight ..)

end BtcLean.Impl.ISA.RV64.Execute
