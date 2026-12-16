import BtcLean.Impl.ISA.X86.EvalPubKeyCall

/-!
  # Returning a failed public key verification on x86-64

  Either parser can select the zero result. The verifier checks its
  guard and pops three words before the final RET.

  Checked claims:
  * The linked failure epilogue returns zero, restores the three
    saved registers and leaves memory unchanged.
  * A zero return from either parser reaches that same block.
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

/-- The failed verification path clears EAX and checks the guard before
popping all three saved registers and returning to the checker. -/
theorem leave (code : Mapped base coreAMD64PubKeyVerify m)
    (ex : UserSpan p.executable base coreAMD64PubKeyVerify.size)
    (top : r 4 = sp) (read : UserSpan p.readable sp 176)
    (tls : UserSpan p.readable (fs + 40) 8)
    (same : readLE m (sp + 136) 8 = readLE m (fs + 40) 8)
    (valid : (readLE m (sp + 168) 8).toNat < 2 ^ 47) :
    Returns p ⟨base + 67, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (sp + 168) 8 ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs 4 = sp + 176 ∧
      t.regs 0 = 0 ∧ t.regs 3 = readLE m (sp + 144) 8 ∧
      t.regs 5 = readLE m (sp + 152) 8 ∧ t.regs 12 = readLE m (sp + 160) 8 ∧
      t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15 ∧ t.regs 48 = r 48) := by
  change RunToRet (some p) _ _
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64PubKeyVerify.size) := Need.some.mpr ex
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot read (by decide), tls, ?_⟩
  rw [same, ite_eq_right (by simp)]
  x86_block code
  simp only [top, BitVec.reduceAdd]
  iterate 4 refine ⟨Spend.xSlot read (by decide), ?_⟩
  exact ⟨valid, by repeat' constructor⟩

/-- The linked TEST of the public-key parser result selects the
common false branch using only the returned low word. -/
theorem failedKey (code : Mapped base coreAMD64PubKeyVerify m)
    (ex : UserSpan p.executable base coreAMD64PubKeyVerify.size)
    (rejected : (r 0).truncate 32 = 0) :
    CheckedArrives p ⟨base + 138, r, f, m, fs⟩ (fun t =>
      t.pc = base + 67 ∧ t.regs = r ∧ t.mem = m ∧ t.fsBase = fs) := by
  x86_block code
  simp only [rejected]
  exact ⟨(ex.2 67 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

/-- The linked TEST of the lax DER result selects the same zero return. -/
theorem failedDer (code : Mapped base coreAMD64PubKeyVerify m)
    (ex : UserSpan p.executable base coreAMD64PubKeyVerify.size)
    (rejected : (r 0).truncate 32 = 0) :
    CheckedArrives p ⟨base + 165, r, f, m, fs⟩ (fun t =>
      t.pc = base + 67 ∧ t.regs = r ∧ t.mem = m ∧ t.fsBase = fs) := by
  x86_block code
  simp only [rejected]
  exact ⟨(ex.2 67 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
