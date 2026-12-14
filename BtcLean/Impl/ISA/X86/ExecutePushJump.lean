import BtcLean.Impl.ISA.X86.ExecutePushDispatch
import BtcLean.Impl.ISA.X86.ExecuteJump

/-!
  # The shared x86-64 handler for data pushes

  The dispatcher spills the receiver and three slice words before
  consulting the live opcode record and the pinned target table.
  Direct and prefixed pushes use the same handler.

  Checked claims:
  * All 78 data-push entries select dispatchOpcode offset 236.
  * The checked switch preserves the three data arguments and
    writes only the five words of the dispatcher prologue.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

/-- The dispatch table maps every opcode from OP_DATA_1 through
OP_PUSHDATA4 to the shared in-place append handler. -/
theorem pushTarget {op : UInt8} (push : 1 ≤ op.toNat ∧ op.toNat ≤ 78) :
    Opcode.target op.toNat = btcdAMD64DispatchOpcodeBase + 236 := by
  have all : ∀ i : Fin 78, Opcode.target (1 + i.val) = btcdAMD64DispatchOpcodeBase + 236 := by
    decide +kernel
  have h := all ⟨op.toNat - 1, by omega⟩
  simpa only [Nat.add_sub_of_le push.1] using h

/-- The dispatcher spills the exact slice received from executeOpcode
and follows the absolute target selected by the live record. -/
theorem SliceDispatch.select (req : SliceDispatch p m sp fs vm g data pos cap token s)
    (access : StepAccess p sp vm g data bytes)
    (mapped : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode s.mem)
    (ex : UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (targets : Mapped btcdAMD64OpcodeTargetsBase btcdAMD64OpcodeTargets s.mem)
    (read : UserSpan p.readable btcdAMD64OpcodeTargetsBase btcdAMD64OpcodeTargets.size)
    (clear : DisjointRead sp 440 btcdAMD64OpcodeTargetsBase btcdAMD64OpcodeTargets.size)
    (table : UserSpan p.readable btcdAMD64OpcodesBase (256 * 32))
    (live : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (room : (readLE m (g + 16) 8).toNat < sp.toNat) :
    CheckedArrives p s (HandlerWith s.mem sp fs vm g (sliceBase data pos cap token.opcode)
      (word token.data.length) (sliceCapacity pos cap token.opcode) token.opcode) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := s
  obtain ⟨addr, top, base, thread, seg, lo, hi, ptr, opcode, arg, len, capacity, mem, _⟩ := req
  dsimp only at addr top base thread seg lo hi ptr opcode arg len capacity mem mapped targets
  subst pc tls
  have safe := missesText access.write ex
  have framed : Framed m out sp 440 := by rw [mem]; exact sliceStores_framed _ _ _
  obtain ⟨initial, u, run, start⟩ :=
    dispatchEntryWith (f := flags) (fs := fs) mapped ex safe access.write top base
      (by rw [thread]; exact access.guard)
      (by rw [thread, framed _ _ access.outside]; exact enough access.write room (by decide))
      ptr opcode arg len capacity lo hi
  rw [thread] at start
  have saved : Framed out u.mem sp 440 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, same⟩ := start
    rw [same]
    exact jumpStoresWith_framed _ _ _ _ _ _
  have kept := saved.tables access.tables (framed.tables access.tables live)
  obtain ⟨_, v, trace, result⟩ :=
    start.run (saved.mapped safe mapped) ex (saved.mapped clear targets)
      read table ((kept.2 token.opcode).1)
  exact ⟨initial, v, run.trans trace, result⟩

end BtcLean.Impl.ISA.X86.Execute
