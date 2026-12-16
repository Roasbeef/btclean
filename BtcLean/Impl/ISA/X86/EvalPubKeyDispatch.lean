import BtcLean.Impl.ISA.X86.EvalCheckerHashEntry

/-!
  # The checker's x86-64 direct call to public key verification

  The checked hash return resumes at +393 with two extra arguments
  on the stack. The vtable word at +48 names the standard verification
  method, so the checker calls the linked public key verifier directly.

  Checked claims:
  * Both stack arguments are popped and the method comparison matches.
  * The call sets the three incoming pointers, pushes the return address
    and enters the pinned public key verifier.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data obj pub vec digest : Word} {s t u : State} {n : Nat}

/-- At the installed checker vtable, the linked comparison falls through
to the direct verifier call with the restored key, digest and vector. -/
theorem dispatch
    (code : Mapped coreAMD64CheckECDSASignatureBase coreAMD64CheckECDSASignature m)
    (ex : UserSpan p.executable coreAMD64CheckECDSASignatureBase coreAMD64CheckECDSASignature.size)
    (top : r 4 = sp - 16) (objAt : r 3 = obj)
    (vptr : readLE m obj 8 = coreAMD64TransactionCheckerSlot)
    (method : readLE m (coreAMD64TransactionCheckerSlot + 48) 8 =
      coreAMD64VerifyECDSASignatureBase)
    (args : UserSpan p.readable (sp - 16) 16) (checker : UserSpan p.readable obj 8)
    (target : UserSpan p.readable (coreAMD64TransactionCheckerSlot + 48) 8)
    (link : UserSpan p.writable (sp - 8) 8) :
    CheckedArrives p ⟨coreAMD64CheckECDSASignatureBase + 393, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64PubKeyVerifyBase ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (sp - 8) (coreAMD64CheckECDSASignatureBase + 432) ∧
      t.regs 4 = sp - 8 ∧ t.regs 7 = r 15 ∧ t.regs 6 = r 12 ∧ t.regs 2 = r 13 ∧
      t.regs 3 = r 3 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have first : UserSpan p.readable (sp - 16) 8 := by simpa using args.field 0 8 (by decide)
  x86_block code
  simp only [top, objAt, zeroAdd, addZero, vptr, method]
  refine ⟨first, checker, args.field 8 8 (by decide), target, ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block code
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceNeg,
    BitVec.add_zero] at link ⊢
  refine ⟨link, by dsimp only; decide, _, .refl, ?_⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, objAt, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
