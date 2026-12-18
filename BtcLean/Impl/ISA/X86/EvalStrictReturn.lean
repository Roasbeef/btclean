import BtcLean.Impl.ISA.X86.EvalStrictBytes

/-!
  # The common x86-64 DER predicate return

  The predicate tests its local TLS guard before returning through
  the link pushed by the encoding helper.

  Checked claims:
  * Both Boolean cases restore the original caller stack and preserve RBP and R12.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Strict

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Secp256k1
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data stop : Word} {sig : List UInt8} {a b n : Nat} {s t : State}

/-- Both possible values in EDX return through the guarded stack link. -/
theorem finish (bit : Bool) (code : Mapped base coreAMD64IsValidSignatureEncoding m)
    (ex : UserSpan p.executable base coreAMD64IsValidSignatureEncoding.size)
    (top : r 4 = sp) (value : r 2 = if bit then 1 else 0)
    (read : UserSpan p.readable sp 32) (tls : UserSpan p.readable (fs + 40) 8)
    (same : readLE m (sp + 8) 8 = readLE m (fs + 40) 8)
    (valid : (readLE m (sp + 24) 8).toNat < 2 ^ 47) :
    Returns p ⟨base + 33, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (sp + 24) 8 ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs 4 = sp + 32 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧
      t.regs 0 = if bit then 1 else 0) := by
  change RunToRet (some p) _ _
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64IsValidSignatureEncoding.size) :=
    Need.some.mpr ex
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot read (by decide), tls, ?_⟩
  rw [same, ite_eq_right (by simp)]
  x86_block code
  simp only [top, value]
  exact ⟨Spend.xSlot read (by decide), valid, by cases bit <;> repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Eval.Strict
