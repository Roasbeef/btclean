import BtcLean.Impl.ISA.X86.EvalPubKeySave

/-!
  # The x86-64 public key parser call

  The address loaded at +123 names the relocated pointer to the
  static context. The output object starts at the stack pointer
  immediately before the call. The input buffer is separate.

  Checked claims:
  * The instruction loads the pinned context pointer.
  * The linked call passes the public key with its measured size
    and saves the exact return address in the caller frame.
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

/-- The parser receives the static context, local destination, key
and size, with the verifier's return address at the new stack top. -/
theorem callParser (code : Mapped coreAMD64PubKeyVerifyBase coreAMD64PubKeyVerify m)
    (ex : UserSpan p.executable coreAMD64PubKeyVerifyBase coreAMD64PubKeyVerify.size)
    (slot : readLE m coreAMD64SecpContextSlotBase 8 = coreAMD64SecpContextBase)
    (read : UserSpan p.readable coreAMD64SecpContextSlotBase 8)
    (write : UserSpan p.writable (r 4 - 8) 8) :
    CheckedArrives p ⟨coreAMD64PubKeyVerifyBase + 117, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64SecpPubKeyParseBase ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (r 4 - 8) (coreAMD64PubKeyVerifyBase + 138) ∧
      t.regs 4 = r 4 - 8 ∧ t.regs 7 = coreAMD64SecpContextBase ∧
      t.regs 6 = r 4 ∧ t.regs 2 = r 7 ∧ t.regs 1 = r 1 ∧
      t.regs 3 = r 3 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 4 ∧
      t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  x86_block code
  refine ⟨read, write, by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact slot

end BtcLean.Impl.ISA.X86.Eval.PubKey
