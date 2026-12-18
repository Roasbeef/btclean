import BtcLean.Impl.ISA.X86.EvalConsensusMask

/-!
  # The x86-64 CHECKSIG encoding calls

  The verifier retains the verification word in R13D between
  the signature and public-key encoding checks.

  Checked claims:
  * The first call passes the signature and the measured verification word.
  * A successful first check passes the same word and the key to the second.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Consensus


open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}
  {flags : Script.Flags}

/-- The call to CheckSignatureEncoding passes the signature slot,
the full verification word and original status pointer, then pushes the +662 link. -/
theorem signatureCall (code : Mapped coreAMD64EvalCheckSigBase coreAMD64EvalCheckSig m)
    (ex : UserSpan p.executable coreAMD64EvalCheckSigBase coreAMD64EvalCheckSig.size)
    (top : r 4 = sp) (write : UserSpan p.writable (sp - 8) 8) (mask : r 13 = argument flags) :
    CheckedArrives p ⟨coreAMD64EvalCheckSigBase + 648, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64CheckSignatureEncodingBase ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (sp - 8) (coreAMD64EvalCheckSigBase + 662) ∧
      t.regs 4 = sp - 8 ∧ t.regs 7 = r 5 ∧ t.regs 6 = argument flags ∧ t.regs 2 = r 14 ∧
      ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → t.regs j = r j) := by
  x86_block code
  simp only [top, mask, move]
  refine ⟨write, by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Success in AL selects the public-key call with the base-version
address, unchanged flags and status pointer. The return goes to +685. -/
theorem publicKeyCall (code : Mapped coreAMD64EvalCheckSigBase coreAMD64EvalCheckSig m)
    (ex : UserSpan p.executable coreAMD64EvalCheckSigBase coreAMD64EvalCheckSig.size)
    (top : r 4 = sp) (write : UserSpan p.writable (sp - 8) 8)
    (mask : r 13 = argument flags) (ok : r 0 = 1) :
    CheckedArrives p ⟨coreAMD64EvalCheckSigBase + 662, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64CheckPubKeyEncodingBase ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (sp - 8) (coreAMD64EvalCheckSigBase + 685) ∧
      t.regs 4 = sp - 8 ∧ t.regs 7 = r 12 ∧ t.regs 6 = argument flags ∧ t.regs 2 = sp + 44 ∧
      t.regs 1 = r 14 ∧ ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → t.regs j = r j) := by
  x86_block code
  rw [ok, ite_eq_right (by decide)]
  x86_block code
  simp only [top, zeroAdd, mask, move]
  refine ⟨write, by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end BtcLean.Impl.ISA.X86.Eval.Consensus
