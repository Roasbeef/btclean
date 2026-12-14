import BtcLean.Impl.ISA.X86.ExecuteCheckSigLoop
import BtcLean.Impl.ISA.SignatureImages

/-!
  # The x86-64 legacy verifier constructor frame

  Checked claims:
  * The checked prologue tests its caller's stack guard and saves BP
    and both data pointers before the four-iteration loop.
  * The constructor runs the same linked clear loop as the opcode handler.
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

/-- The constructor saves BP and the two input pointers at these offsets. -/
def baseSaved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 472) (r 5))
    (sp + 776) (r 0)) (sp + 800) (r 7)

/-- The real goroutine guard admits the 400-byte prologue. Both slice
headers remain in registers when the constructor starts clearing its result. -/
theorem baseStart
    (mapped : Mapped btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier m)
    (ex : UserSpan p.executable btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier.size)
    (write : UserSpan p.writable sp 808)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 208).toNat)
    (top : r 4 = sp + 480) :
    CheckedArrives p ⟨btcdAMD64NewBaseSigVerifierBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewBaseSigVerifierBase + 59 ∧ t.regs 4 = sp + 80 ∧
      t.regs 5 = sp + 472 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 9 = r 9 ∧
      t.regs 0 = r 0 ∧ t.regs 3 = r 3 ∧ t.regs 1 = r 1 ∧
      t.regs 7 = r 7 ∧ t.regs 6 = r 6 ∧ t.regs 8 = r 8 ∧
      t.regs 2 = sp + 488 ∧ t.regs 10 = 4 ∧ t.mem = baseSaved m sp r) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have saved := mapped.afterStore 8 (r 5) (safe.storeField 472 8 (by decide))
  x86_block saved
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have key := saved.afterStore 8 (r 0) (safe.storeField 776 8 (by decide))
  x86_block key
  simp only [zeroAdd, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have sig := key.afterStore 8 (r 7) (safe.storeField 800 8 (by decide))
  x86_block sig 59
  simp only [zeroAdd, BitVec.reduceAdd]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The whole constructor clear, including both tail stores, matches
the same 37 linked bytes used for the opcode's two verifier objects. -/
theorem baseLoop_eq : verifierCode = ISA.region btcdAMD64NewBaseSigVerifier 59 37 :=
  (isa_region btcdAMD64NewBaseSigVerifier 59 37).property

end BtcLean.Impl.ISA.X86.Execute
