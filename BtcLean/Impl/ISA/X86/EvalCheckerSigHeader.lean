import BtcLean.Impl.ISA.X86.EvalCheckerSigRequest

/-!
  # The temporary x86-64 signature header

  After operator new, the checker reloads both signature endpoints
  and the saved size. The vector initially points to an empty buffer
  with room for exactly the measured number of bytes.

  Checked claims:
  * The checked vector stores record begin, end and capacity.
  * At +281 both copy pointers, size and final endpoint are ready.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Checker

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs obj : Word}

/-- The initial signature copy has two equal pointers and a capacity
ending one byte beyond the last signature byte. -/
def signatureSlots (m : Memory) (sp dst : Word) (n : Nat) : Memory :=
  let a := storeLE 8 m (sp + 16) dst
  let b := storeLE 8 a (sp + 24) dst
  storeLE 8 b (sp + 32) (dst + word n)

/-- Reloading the original pointers and length sets up both operands
and the complete capacity of the newly allocated vector. -/
theorem signatureHeader {src dst : Word} {n : Nat}
    (code : Mapped base coreAMD64CheckECDSASignature m)
    (ex : UserSpan p.executable base coreAMD64CheckECDSASignature.size)
    (bp : r 5 = sp + 208) (aligned : (sp + 16 : Word).toNat % 16 = 0)
    (buf : r 0 = dst) (vec : UserSpan p.readable (r 12) 16)
    (first : readLE m (r 12) 8 = src) (last : readLE m (r 12 + 8) 8 = src + word n)
    (len : readLE m (sp + 8#64) 8 = word n)
    (read : UserSpan p.readable (sp + 8) 8) (write : UserSpan p.writable sp 40) :
    CheckedArrives p ⟨base + 229, r, f, m, fs⟩ (fun t =>
      t.pc = base + 281 ∧ t.fsBase = fs ∧ t.mem = signatureSlots m sp dst n ∧
      t.regs 7 = dst ∧ t.regs 6 = src ∧ t.regs 2 = word n ∧ t.regs 12 = dst + word n ∧
      t.regs 4 = r 4 ∧ t.regs 5 = sp + 208 ∧ t.regs 3 = r 3 ∧
      t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have diff : src + word n - src = word n := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  x86_block code
  simp only [bp, buf, zeroAdd, addZero, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, first, last, len, diff]
  refine ⟨by simpa using vec.field 0 8 (by decide), vec.field 8 8 (by decide),
    read, write.field 16 16 (by decide), aligned, ?_⟩
  have b := Eval.mapStore (v := dst) (Eval.mapStore (v := dst) code ex
    (write.field 16 8 (by decide))) ex (write.field 24 8 (by decide))
  x86_block b
  simp only [bp, zeroAdd, addZero, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd,
    BitVec.add_comm (word n) dst]
  exact ⟨write.field 32 8 (by decide), (ex.2 281 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, bp, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Checker
