import BtcLean.Impl.ISA.X86.ExecuteBaseStart

/-!
  # The x86-64 legacy branch of sigVerifier.Verify

  Checked claims:
  * The checked stack guard and tag-one branch call the linked base
    method with the embedded receiver, saving the actual return link.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The wrapper saves BP and pushes the +61 link on its own stack. -/
def legacyWrites (m : Memory) (sp bp : Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 24) bp) sp (btcdAMD64SigVerifierVerifyBase + 61)

/-- The checked tag selects the base verifier on the embedded
receiver eight bytes past the outer header. -/
theorem callLegacyMethod
    (mapped : Mapped btcdAMD64SigVerifierVerifyBase btcdAMD64SigVerifierVerify m)
    (ex : UserSpan p.executable btcdAMD64SigVerifierVerifyBase btcdAMD64SigVerifierVerify.size)
    (write : UserSpan p.writable sp 32)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 32).toNat)
    (top : r 4 = sp + 32)
    (read : UserSpan p.readable (r 0) 1) (apart : DisjointRead sp 32 (r 0) 1)
    (tag : readLE m (r 0) 1 = 1) :
    CheckedArrives p ⟨btcdAMD64SigVerifierVerifyBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64BaseSigVerifierVerifyBase ∧ t.regs 0 = r 0 + 8 ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 24 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = legacyWrites m sp (r 5)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have next := mapped.afterStore 8 (r 5) (safe.storeField 24 8 (by decide))
  x86_block next
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  rw [show r 0 + 0 = r 0 from BitVec.add_zero _,
    (apart.storeField 24 8 (by decide)).read_store, tag]
  refine ⟨read, ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block next
  x86_block next
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd,
    BitVec.add_zero]
  exact ⟨by simpa using write.field 0 8 (by decide), by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
