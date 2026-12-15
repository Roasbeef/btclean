import BtcLean.Impl.ISA.RV64.ExecuteVerifierResume

/-!
  # Calling the RV64 verifier or allocating a script error

  Checked claims:
  * The nil arm calls sigVerifier.Verify with the local object and link +2048.
  * The failure arm saves the two error words and reaches runtime.newobject.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

/-- The nil path passes the complete local object to the linked
verifier method without further memory changes. -/
theorem callSigVerifier (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (top : r 2 = sp) (ok : r 13 = 0) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 2032, r, m⟩ (fun t =>
      t.pc = btcdRV64SigVerifierVerifyBase ∧ t.regs 1 = btcdRV64OpcodeCheckSigBase + 2048 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = sp + 432 ∧ t.mem = m) := by
  rv_block mapped
  rw [ok, ite_eq_left (by decide)]
  rv_block mapped
  rw [top]
  exact ⟨_, .refl, rfl, rfl, top, rfl, rfl, rfl⟩

/-- The non-nil path saves both words of the incoming error. -/
def savedIssue (m : Memory) (sp tag obj : Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 384) tag) (sp + 728) obj

/-- The two error spills leave all disjoint reads unchanged. -/
theorem savedIssue_read (m : Memory) (sp tag obj : Word) {x : Word} {n : Nat}
    (first : DisjointRead (sp + 384) 8 x n) (second : DisjointRead (sp + 728) 8 x n) :
    readLE (savedIssue m sp tag obj) x n = readLE m x n :=
  (second.read_store _ _).trans (first.read_store _ _)

/-- Both error words survive in the caller's frame. -/
theorem savedIssue_words (m : Memory) (sp tag obj : Word) :
    readLE (savedIssue m sp tag obj) (sp + 384) 8 = tag ∧
    readLE (savedIssue m sp tag obj) (sp + 728) 8 = obj := by
  rw [savedIssue, DisjointRead.read_store (DisjointRead.atOffsets sp (by decide)),
    Scan.read_eight, Scan.read_eight]
  exact ⟨rfl, rfl⟩

/-- The non-nil path loads the real script-error type address and
enters the allocator through the linked jump stub. -/
theorem allocateIssue (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (safe : DisjointRead sp 736 btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (jump : Mapped btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline m)
    (jumpEx : TextAccess p btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline.size)
    (jumpSafe : DisjointRead sp 736 btcdRV64NewObjectTrampolineBase
      btcdRV64NewObjectTrampoline.size)
    (write : Span p.writable sp 736) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 1978, r, m⟩ (fun t =>
      t.pc = btcdRV64NewObjectBase ∧ t.regs 1 = btcdRV64OpcodeCheckSigBase + 1996 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = btcdRV64ScriptErrorTypeBase ∧
      t.mem = savedIssue m sp (r 13) (r 14)) := by
  rv_block mapped
  simp only [top, store64]
  apply frameStore mapped safe write aligned (by decide) (by decide)
  intro a
  rv_block a
  simp only [top, store64]
  apply frameStore a safe write aligned (by decide) (by decide)
  intro b
  rv_block b
  have j := (jump.afterStore 8 (r 13) (jumpSafe.storeField 384 8 (by decide))).afterStore
    8 (r 14) (jumpSafe.storeField 728 8 (by decide))
  change CheckedArrives p ⟨btcdRV64NewObjectTrampolineBase, _, _⟩ _
  rv_block j
  exact ⟨_, .refl, rfl, rfl, top, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
