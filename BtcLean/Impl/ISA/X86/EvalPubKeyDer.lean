import BtcLean.Impl.ISA.X86.EvalPubKeyCall

/-!
  # The x86-64 verifier's call to the lax DER parser

  A successful SEC1 parse permits the routine to read the shortened
  signature header. It passes the difference of the two pointers as
  the byte count and a second 64-byte local as the output.

  Checked claims:
  * EAX equal to one reaches the second linked call.
  * The parser receives the stored endpoints' actual difference.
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

/-- The linked successful-key branch passes the actual signature data
and length to the lax DER parser, saving +165 as its return site. -/
theorem callDer (code : Mapped coreAMD64PubKeyVerifyBase coreAMD64PubKeyVerify m)
    (ex : UserSpan p.executable coreAMD64PubKeyVerifyBase coreAMD64PubKeyVerify.size)
    (parsed : (r 0).truncate 32 = 1)
    (read : UserSpan p.readable (r 3) 16) (write : UserSpan p.writable (r 4 - 8) 8) :
    CheckedArrives p ⟨coreAMD64PubKeyVerifyBase + 138, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64ParseDerLaxBase ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (r 4 - 8) (coreAMD64PubKeyVerifyBase + 165) ∧
      t.regs 4 = r 4 - 8 ∧ t.regs 7 = r 4 + 64 ∧ t.regs 6 = readLE m (r 3) 8 ∧
      t.regs 2 = readLE m (r 3 + 8) 8 - readLE m (r 3) 8 ∧
      t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15 ∧
      t.regs 3 = r 4 + 64 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12) := by
  have start : UserSpan p.readable (r 3) 8 := by simpa using read.field 0 8 (by decide)
  x86_block code
  simp only [parsed]
  rw [ite_eq_right (by decide)]
  x86_block code
  simp only [zeroAdd, addZero]
  exact ⟨start, read.field 8 8 (by decide), write, by dsimp only; decide,
    _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
