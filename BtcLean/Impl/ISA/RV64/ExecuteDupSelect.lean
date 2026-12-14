import BtcLean.Impl.ISA.RV64.ExecuteDupOne

/-!
  # OP_DUP in the RV64 dispatcher

  The dispatcher compares the live record byte before it passes
  the embedded main stack and the constant one to DupN.

  Checked claims:
  * The comparison path reaches the linked DupN entry for byte 118.
  * The dispatcher returns to its saved caller with DupN's result unchanged.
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

/-- Byte 118 selects DupN with one requested copy. The dispatcher
passes the engine's embedded stack, preserving the frame and thread. -/
theorem selectDup (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (read : DataAccess p.readable (r 11) 1) (byte : readLE m (r 11) 1 = 118)
    (touch : DataAccess p.readable vm 1) (ptr : r 10 = vm) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + 48, r, m⟩ (fun t =>
      t.pc = btcdRV64DupNBase ∧ t.regs 1 = btcdRV64DispatchOpcodeBase + 1378 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm + 288 ∧
      t.regs 11 = 1 ∧ t.mem = m) := by
  rv_block mapped
  refine ⟨read, ?_⟩
  rw [byte, ite_eq_right (by decide)]
  iterate 6 rv_block mapped
  rw [ptr]
  exact ⟨touch, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The dispatcher restores its caller by a checked RET leaving both
return registers exactly as delivered by DupN. -/
theorem leaveDupDispatch (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64DispatchOpcodeBase + 1378, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 104 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
