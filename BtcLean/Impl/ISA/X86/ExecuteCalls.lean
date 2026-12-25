import BtcLean.Impl.ISA.X86.ExecuteCheckSigStep
import BtcLean.Impl.ISA.X86.ExecuteEqualEntry
import BtcLean.Impl.ISA.X86.ExecuteHashStep

/-!
  # Direct calls of the opcode dispatcher on x86-64

  The dispatcher has one branch for each opcode. Most branches move the
  arguments, call the routine of the opcode and return its answer.

  Checked claims:
  * The branches of OP_EQUAL, OP_EQUALVERIFY, OP_HASH160 and OP_CHECKSIG have
    this form.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 32768

/-- The opcode `byte` is counted and enabled. The dispatcher calls its routine
at `dest` with the return address `link` and hands on the answer. -/
structure DirectCall (byte : UInt8) (dest link : Word) : Prop where
  /-- The opcode counts towards the limit of 201. It is not one of the two
  forbidden opcodes, and it does not move the last separator. -/
  counted : 96 < byte.toNat ∧ (byte.toNat ≠ 101 ∧ byte.toNat ≠ 102) ∧ byte.toNat ≠ 171
  /-- The table of disabled opcodes lets it pass. -/
  enabled : ∀ {p : Permissions} {m : Memory},
    Mapped btcdAMD64ExecuteTargetsBase btcdAMD64ExecuteTargets m →
    UserSpan p.readable btcdAMD64ExecuteTargetsBase btcdAMD64ExecuteTargets.size →
    EnabledAt p byte m
  /-- The branch of the opcode ends in the call. -/
  call : ∃ branch, Opcode.target byte.toNat = btcdAMD64DispatchOpcodeBase + branch ∧
    ∀ {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs sp : Word},
      Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode m →
      UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size →
      UserSpan p.writable sp 148 → r 4 = sp + 136 →
      CheckedArrives p ⟨btcdAMD64DispatchOpcodeBase + branch, r, f, m, fs⟩ (fun v =>
        v.pc = dest ∧ v.regs 4 = sp + 128 ∧ v.regs 5 = r 5 ∧
        v.regs 14 = r 14 ∧ v.fsBase = fs ∧ v.regs 46 = r 46 ∧ v.regs 47 = r 47 ∧
        v.regs 0 = r 3 ∧ v.regs 3 = r 1 ∧ v.regs 1 = r 7 ∧ v.regs 7 = r 6 ∧ v.regs 6 = r 0 ∧
        v.mem = storeLE 8 m (sp + 128) link)
  /-- The routine returns to a user address. -/
  canonical : link.toNat < 2 ^ 47
  /-- After the return, the dispatcher returns to the opcode checks. -/
  leave : ∀ {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs sp : Word},
    Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode m →
    UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size →
    UserSpan p.readable sp 440 → r 4 = sp + (-64) → readLE m (sp + 32#64) 8 = sp + 112 →
    readLE m (sp + 40#64) 8 = btcdAMD64ExecuteOpcodeBase + 624 →
    RunToRet (some p) ⟨link, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ExecuteOpcodeBase + 624 ∧ t.regs 4 = sp + 48 ∧ t.regs 5 = sp + 112 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 0 = r 0 ∧ t.regs 3 = r 3)

/-- The end of a branch: the dispatcher drops its frame and returns. -/
macro (name := leaveDispatch) "leave_dispatch" : tactic => `(tactic| (
  intro p m r f fs sp mapped ex read top bp link
  have access : Need (some p) (fun p =>
    UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size) :=
    Need.some.mpr ex
  x86_block mapped
  simp only [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, bp, link]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), by decide,
    trivial, rfl, trivial⟩))

/-- The branch of OP_EQUAL. -/
theorem equalCall : DirectCall 135 btcdAMD64OpcodeEqualBase (btcdAMD64DispatchOpcodeBase + 1509)
    where
  counted := by decide
  enabled table access := by
    intro r f fs mapped ex read byte
    exact switchEntry (op := 135) (r := r) (by decide) (by decide) table access mapped ex read byte
  call := by
    refine ⟨1483, by decide +kernel, ?_⟩
    intro p m r f fs sp mapped ex write top
    x86_block mapped
    simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
    refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
    dsimp only
    decide
  canonical := by decide
  leave := by leave_dispatch

/-- The branch of OP_EQUALVERIFY. -/
theorem equalVerifyCall : DirectCall 136 btcdAMD64OpcodeEqualVerifyBase
    (btcdAMD64DispatchOpcodeBase + 1541) where
  counted := by decide
  enabled := enabledEqualVerify
  call := ⟨1515, equalVerifyTarget, callEqualVerify⟩
  canonical := by decide
  leave := by leave_dispatch

/-- The branch of OP_HASH160. -/
theorem hash160Call : DirectCall 169 btcdAMD64OpcodeHash160Base
    (btcdAMD64DispatchOpcodeBase + 2437) where
  counted := by decide
  enabled _ _ := enabledRange (.inr (by decide))
  call := ⟨2411, hash160Target, callHash160⟩
  canonical := by decide
  leave := by leave_dispatch

/-- The branch of OP_CHECKSIG. -/
theorem checkSigCall : DirectCall 172 btcdAMD64OpcodeCheckSigBase
    (btcdAMD64DispatchOpcodeBase + 2543) where
  counted := by decide
  enabled _ _ := enabledRange (.inr (by decide))
  call := ⟨2520, checkSigTarget, callCheckSig⟩
  canonical := by decide
  leave := by leave_dispatch

end BtcLean.Impl.ISA.X86.Execute
