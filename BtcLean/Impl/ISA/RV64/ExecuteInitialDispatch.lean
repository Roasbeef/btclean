import BtcLean.Impl.ISA.RV64.ExecutePushReturn
import BtcLean.Impl.ISA.RV64.ExecuteZeroCall
import BtcLean.Impl.ISA.RV64.ExecuteZeroStored

/-!
  # The RV64 dispatcher for an initial OP_0

  The OP_0 branch takes the same three frame stores as the other
  pushes. Only the nil-token case needs the checked zero dispatcher.

  Checked claims:
  * Both dispatch routes return the measured header through the same link.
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

variable {main ra : Word} {d slots : Nat}

/-- The OP_0 dispatch at depth zero returns through the measured
link with three zero words installed in the first stack slot. -/
def EmptyDispatch (p : Permissions) : Prop :=
  ∀ {m : Memory} {r : Nat → Word} {sp vm main : Word},
    Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m →
    TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size →
    PushStack p sp vm main 0 1003 →
    r 2 = sp + 104 → DataAccess p.readable (r 27 + 16) 8 →
    (readLE m (r 27 + 16) 8).toNat < (sp + 104).toNat →
    DataAccess p.readable (r 11) 1 → readLE m (r 11) 1 = 0 →
    DisjointRead sp 136 (r 11) 1 → r 10 = vm → r 12 = 0 →
    readLE m btcdRV64Barrier 4 = 0 → SliceAt m (vm + 288) main 0 1003 →
    r 1 &&& ~~~1 = r 1 →
    Returns p ⟨btcdRV64DispatchOpcodeBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧ t.regs 11 = 0 ∧
      t.mem = StackPush.write (zeroFrame m sp (r 1) 0 vm) vm main 0 0 0 0)

/-- The linked zero handler implements the empty dispatch. -/
theorem dispatchInitialZero : EmptyDispatch p := by
  intro m r sp vm main mapped ex h stack guard room access byte record ptr data disabled header even
  have clear : DisjointRead sp 136 vm 440 := by simpa using h.clear.storeField 0 136 (by decide)
  have write : Span p.writable sp 136 := by simpa using h.write.field 0 136 (by decide)
  have flag : DisjointRead sp 136 btcdRV64Barrier 4 := by
    simpa using h.flag.storeField 0 136 (by decide)
  have slot : StackPush.slot main 0 = main := by simp [StackPush.slot, word]
  have first := h.slot
  rw [slot] at first
  obtain ⟨items, align, apart, _, separate⟩ := first
  have gap : DisjointRead sp 136 main 24 := by simpa using apart.storeField 0 136 (by decide)
  have read : DataAccess p.readable sp 8 :=
    ⟨h.align, by simpa using h.read.field 0 8 (by decide)⟩
  have run := dispatchZero mapped ex (pushCodeApart write ex) (pushCodeApart h.update ex)
    (pushCodeApart items ex) write h.align read stack guard room access byte record ptr clear gap
    h.engine h.update h.aligned items align flag h.engineFlag separate h.barrier
    disabled header even
  simpa only [zeroReturn, pushedZero_eq_write, data] using run

/-- For an ordinary push or a nil push onto an empty first stack,
dispatchOpcode returns through the measured link and writes the
same slice header as the tokenizer. -/
theorem dispatchInitialPush
    (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (h : PushStack p sp vm main d slots)
    (stack : r 2 = sp + 104) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 104).toNat)
    (access : DataAccess p.readable (r 11) 1)
    (lo : 0 < (readLE m (r 11) 1).toNat ∨
      readLE m (r 11) 1 = 0 ∧ d = 0 ∧ slots = 1003 ∧ r 12 = 0 ∧ r 13 = 0 ∧
        r 14 = 0 ∧ EmptyDispatch p)
    (hi : (readLE m (r 11) 1).toNat ≤ 78)
    (record : DisjointRead sp 136 (r 11) 1) (ptr : r 10 = vm)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (header : SliceAt m (vm + 288) main (word d) (word slots)) (even : r 1 &&& ~~~1 = r 1) :
    Returns p ⟨btcdRV64DispatchOpcodeBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧ t.regs 11 = 0 ∧
      t.mem = StackPush.write (zeroFrame m sp (r 1) (r 12) vm) vm main d (r 12) (r 13) (r 14)) := by
  rcases lo with ordinary | ⟨byte, rfl, rfl, data, len, cap, empty⟩
  · exact dispatchPush mapped ex h stack guard room access ordinary hi record ptr
      disabled header even
  rw [data, len, cap]
  exact empty mapped ex h stack guard room access byte record ptr data disabled header even

end BtcLean.Impl.ISA.RV64.Execute
