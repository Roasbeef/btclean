import BtcLean.Impl.ISA.X86.ExecuteEncodingStart

/-!
  # Returning the nil error from the two x86-64 encoding checks

  Checked claims:
  * The identical nil-error epilogues restore BP and return through
    the real link, with both interface words clear.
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

variable {s t u v : State}

private def nilReturn := isa_region btcdAMD64CheckSignatureEncoding 1313 10

/-- The matched nil-error epilogue of both checks. -/
def encodingTail := nilReturn.val

/-- The pinned methods share the same ten return bytes. -/
theorem encodingTail_eq :
    encodingTail = ISA.region btcdAMD64CheckSignatureEncoding 1313 10 ∧
    encodingTail = ISA.region btcdAMD64CheckPubKeyEncoding 252 10 :=
  ⟨nilReturn.property, (isa_region btcdAMD64CheckPubKeyEncoding 252 10).property⟩

variable {site : Word}

/-- The shared epilogue restores the caller frame pointer and pops the
caller's actual link with a nil result. -/
theorem encodingReturn (code : Mapped site encodingTail m)
    (ex : UserSpan p.executable site encodingTail.size)
    (read : UserSpan p.readable sp 72) (top : r 4 = sp)
    (user : (readLE m (sp + 48) 8).toNat < 2 ^ 47) :
    RunToRet (some p) ⟨site + 0, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (sp + 48) 8 ∧ t.regs 4 = sp + 56 ∧
      t.regs 5 = readLE m (sp + 40) 8 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 0 = 0 ∧ t.regs 3 = 0) := by
  have access : Need (some p) (fun p => UserSpan p.executable site encodingTail.size) :=
    Need.some.mpr ex
  x86_block code
  simp only [top, BitVec.reduceAdd]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), user,
    rfl, rfl, trivial⟩

end BtcLean.Impl.ISA.X86.Execute
