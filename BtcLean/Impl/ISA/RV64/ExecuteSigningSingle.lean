import BtcLean.Impl.ISA.RV64.ExecuteSigningSelect

/-!
  # The missing-output SINGLE path on RV64

  Checked claims:
  * The allocator trampoline passes the exact array descriptor and link.
  * After resumption the client writes one byte and returns the
    32-byte slice through the saved caller link.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word}

/-- The linked allocator receives the 32-byte array type address. -/
theorem signingRequest
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (jump : Mapped btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline m)
    (jumpEx : TextAccess p btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline.size) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + 84, r, m⟩ (fun t =>
      t.pc = btcdRV64NewObjectBase ∧ t.regs 1 = btcdRV64CalcSignatureHashBase + 96 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = btcdRV64SingleTypeBase ∧ t.mem = m) := by
  rv_block mapped
  change CheckedArrives p ⟨btcdRV64NewObjectTrampolineBase, _, _⟩ _
  rv_block jump
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The caller sets byte zero to one and returns a length and capacity
of 32, reloading the original verifier link from its own stack. -/
theorem signingReturn
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (safe : DisjointRead (r 10) 1 btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (write : DataAccess p.writable (r 10) 1) (read : DataAccess p.readable (r 2) 8)
    (gap : DisjointRead (r 10) 1 (r 2) 8)
    (saved : readLE m (r 2) 8 = btcdRV64BaseSigVerifierVerifyBase + 76) :
    RunToRet (some p) ⟨btcdRV64CalcSignatureHashBase + 96, r, m⟩ (fun t =>
      t.pc = btcdRV64BaseSigVerifierVerifyBase + 76 ∧ t.mem = storeLE 1 m (r 10) 1 ∧
      t.regs 2 = r 2 + 240 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧
      t.regs 11 = 32 ∧ t.regs 12 = 32) := by
  have access : Need (some p) (fun p => TextAccess p btcdRV64CalcSignatureHashBase
      btcdRV64CalcSignatureHash.size) := Need.some.mpr ex
  rv_block mapped
  refine ⟨write, ?_⟩
  have next := mapped.afterStore 1 1 safe
  rv_block next
  rw [DisjointRead.read_store gap, saved]
  exact ⟨read, by decide, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
