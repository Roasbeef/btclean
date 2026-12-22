import BtcLean.Impl.ISA.RV64.ExecuteEncodingFrame

/-!
  # The common RV64 encoding-check prologues

  Checked claims:
  * The loaded word and all four incoming arguments reach the first mask.
  * The signature and public-key checkers have the same guard and
    frame instructions at their respective entries.
  * Both save their link and the slice pointer, then load the real
    flag word before consulting their distinct masks.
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

variable {site : Word}

private def entryBytes := isa_region btcdRV64CheckSignatureEncoding 0 8
private def spillBytes := isa_region btcdRV64CheckSignatureEncoding 32 14

/-- Both methods have these two guard instructions. -/
def policyGuardCode := entryBytes.val

/-- The same frame and flag load follow the guard in both methods. -/
def policySpillCode := spillBytes.val

/-- These two exact regions occur in the pinned signature checker. -/
theorem signaturePolicyCode :
    policyGuardCode = ISA.region btcdRV64CheckSignatureEncoding 0 8 ∧
    policySpillCode = ISA.region btcdRV64CheckSignatureEncoding 32 14 :=
  ⟨entryBytes.property, spillBytes.property⟩

/-- The pinned key checker has both regions at the same offsets. -/
theorem keyPolicyCode :
    policyGuardCode = ISA.region btcdRV64CheckPubKeyEncoding 0 8 ∧
    policySpillCode = ISA.region btcdRV64CheckPubKeyEncoding 32 14 :=
  ⟨(isa_region btcdRV64CheckPubKeyEncoding 0 8).property,
    (isa_region btcdRV64CheckPubKeyEncoding 32 14).property⟩

/-- The thread guard leaves all arguments intact and skips the slow path. -/
theorem policyGuardArgs (mapped : Mapped site policyGuardCode m)
    (ex : TextAccess p site policyGuardCode.size)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat) :
    CheckedArrives p ⟨site + 0, r, m⟩ (fun t =>
      t.pc = site + 32 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 1 = r 1 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ t.mem = m) := by
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [ite_eq_left (by exact decide_eq_true room)]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The guard reaches the prologue with the incoming link and pointer. -/
theorem policyGuard (mapped : Mapped site policyGuardCode m)
    (ex : TextAccess p site policyGuardCode.size)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat) :
    CheckedArrives p ⟨site + 0, r, m⟩ (fun t =>
      t.pc = site + 32 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 1 = r 1 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.mem = m) := by
  obtain ⟨t, path, pc, top, g, link, receiver, ptr, _, _, heap⟩ :=
    policyGuardArgs mapped ex guard room
  exact ⟨t, path, pc, top, g, link, receiver, ptr, heap⟩

/-- The link and the incoming pointer are the only writes on the
clear-flags return path in either encoding method. -/
def policySpills (m : Memory) (sp link ptr : Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 0) link) (sp + 64) ptr

/-- The actual stack reservation, spills and flag load reach the first
mask in each method. -/
theorem policySpillWith {bits : Word}
    (mapped : Mapped site policySpillCode m)
    (ex : TextAccess p site policySpillCode.size)
    (safe : DisjointRead sp 72 site policySpillCode.size)
    (write : Span p.writable sp 72) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 48) (engine : DataAccess p.readable (r 10) 4)
    (flags : readLE m (r 10) 4 = bits) (away : DisjointRead sp 72 (r 10) 4) :
    CheckedArrives p ⟨site + 0, r, m⟩ (fun t =>
      t.pc = site + 14 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = bits ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ t.mem = policySpills m sp (r 1) (r 11)) := by
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := mapped.afterStore 8 (r 1) (safe.storeField 0 8 (by decide))
  rv_block saved
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  rw [store64_twice]
  rv_block saved
  simp only [BitVec.reduceAdd, store64]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have dst := saved.afterStore 8 (r 11) (safe.storeField 64 8 (by decide))
  rv_block dst 14
  rw [(away.storeField 64 8 (by decide)).read_store,
    (away.storeField 0 8 (by decide)).read_store, flags]
  exact ⟨engine, _, .refl, rfl, BitVec.add_zero _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The same linked loads produce zero when the receiver flags are clear. -/
theorem policySpill (mapped : Mapped site policySpillCode m)
    (ex : TextAccess p site policySpillCode.size)
    (safe : DisjointRead sp 72 site policySpillCode.size)
    (write : Span p.writable sp 72) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 48) (engine : DataAccess p.readable (r 10) 4)
    (flags : readLE m (r 10) 4 = 0) (away : DisjointRead sp 72 (r 10) 4) :
    CheckedArrives p ⟨site + 0, r, m⟩ (fun t =>
      t.pc = site + 14 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = 0 ∧ t.mem = policySpills m sp (r 1) (r 11)) := by
  obtain ⟨t, path, pc, top, g, bits, _, _, _, _, heap⟩ :=
    policySpillWith mapped ex safe write aligned stack engine flags away
  exact ⟨t, path, pc, top, g, bits, heap⟩

end BtcLean.Impl.ISA.RV64.Execute
