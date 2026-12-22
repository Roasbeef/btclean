import BtcLean.Impl.ISA.X86.ExecuteValueRequest

/-!
  # The x86-64 btcd signature and public-key encoding prologues

  Checked claims:
  * Both methods retain all four arguments and load the receiver flag word.
  * Both checks save the frame and data pointers with the same code.
  * The receiver supplies the actual zero flag word.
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

private def header := isa_region btcdAMD64CheckSignatureEncoding 10 15

/-- The matched entry bytes after both stack guards. -/
def encodingCode := header.val

/-- Both encoding methods save the same words and read the flags. -/
theorem encodingCode_eq :
    encodingCode = ISA.region btcdAMD64CheckSignatureEncoding 10 15 ∧
    encodingCode = ISA.region btcdAMD64CheckPubKeyEncoding 10 15 :=
  ⟨header.property, (isa_region btcdAMD64CheckPubKeyEncoding 10 15).property⟩

/-- The two stores save the actual frame and operand pointers. -/
def encodingWrites (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 40) (r 5)) (sp + 64) (r 3)

variable {site : Word}

/-- The shared prologue reads the receiver's flag word after both
stores, leaving its thread and argument frame intact. -/
theorem encodingStartWith {bits : Word}
    (code : Mapped site encodingCode m)
    (ex : UserSpan p.executable site encodingCode.size) (user : (site + 15).toNat < 2 ^ 47)
    (write : UserSpan p.writable sp 72) (top : r 4 = sp + 48)
    (access : UserSpan p.readable (r 0) 4) (flags : readLE m (r 0) 4 = bits)
    (apart : DisjointRead sp 72 (r 0) 4) :
    CheckedArrives p ⟨site + 0, r, f, m, fs⟩ (fun t =>
      t.pc = site + 15 ∧ t.regs 4 = sp ∧ t.regs 2 = (bits.truncate 32).zeroExtend 64 ∧
      t.regs 0 = r 0 ∧ t.regs 3 = r 3 ∧ t.regs 1 = r 1 ∧ t.regs 7 = r 7 ∧
      t.regs 5 = sp + 40 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧
      t.regs 47 = r 47 ∧ t.mem = encodingWrites m sp r) := by
  have safe := missesText write ex
  x86_block code
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have a := code.afterStore 8 (r 5) (safe.storeField 40 8 (by decide))
  x86_block a
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have b := a.afterStore 8 (r 3) (safe.storeField 64 8 (by decide))
  x86_block b 15
  simp only [zeroAdd]
  rw [show r 0 + 0 = r 0 from BitVec.add_zero _, (apart.storeField 64 8 (by decide)).read_store,
    (apart.storeField 40 8 (by decide)).read_store, flags]
  exact ⟨access, user, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩

/-- The same linked loads produce zero when the receiver flags are clear. -/
theorem encodingStart (code : Mapped site encodingCode m)
    (ex : UserSpan p.executable site encodingCode.size) (user : (site + 15).toNat < 2 ^ 47)
    (write : UserSpan p.writable sp 72) (top : r 4 = sp + 48)
    (access : UserSpan p.readable (r 0) 4) (flags : readLE m (r 0) 4 = 0)
    (apart : DisjointRead sp 72 (r 0) 4) :
    CheckedArrives p ⟨site + 0, r, f, m, fs⟩ (fun t =>
      t.pc = site + 15 ∧ t.regs 4 = sp ∧ t.regs 2 = 0 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧
      t.regs 47 = r 47 ∧ t.mem = encodingWrites m sp r) := by
  obtain ⟨entered, t, path, pc, stack, value, _, _, _, _, _, g, tls, lo, hi, heap⟩ :=
    encodingStartWith (f := f) (fs := fs) code ex user write top access flags apart
  exact ⟨entered, t, path, pc, stack, value, g, tls, lo, hi, heap⟩

end BtcLean.Impl.ISA.X86.Execute
