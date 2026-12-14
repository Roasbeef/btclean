import BtcLean.Impl.ISA.X86.EvalEqualPopLiteral

/-!
  # The second x86-64 comparison operand release

  The return from deleting the commitment reloads the two live
  array bounds from the stack object in R15.

  Checked claims:
  * The caller selects the computed digest, decrements the occupied
    end again and calls sized delete with the digest's exact extent.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Equal

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}

variable {array left right fn : Word}

private def secondPop := isa_region coreAMD64EvalScript 17816 52

/-- The digest pop from the first return through the second call. -/
def digestCode := secondPop.val

/-- All 52 bytes follow the checked call deleting the literal. -/
theorem digest_eq : digestCode = region coreAMD64EvalScript 17816 52 := secondPop.property

/-- The linked pop removes the computed hash, keeping the comparison
byte and carrying the address of the stack header into R14. -/
theorem popDigest (mapped : Mapped base digestCode m)
    (ex : UserSpan p.executable base digestCode.size)
    (site : base = coreAMD64EvalScriptBase + 17816)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (saved : r 15 = stack)
    (arg : readLE m (sp + 160#64) 8 = stack)
    (head : Output.Header m stack array (array + 72#64) (array + 96#64))
    (item : Output.Header m (array + 48#64) left (left + 20) (left + 20))
    (nonnull : left ≠ 0)
    (frame : UserSpan p.readable sp 1848) (read : UserSpan p.readable stack 24)
    (write : UserSpan p.writable stack 24) (slots : UserSpan p.readable array 96)
    (apart : DisjointRead stack 24 array 96)
    (save : UserSpan p.writable (sp - 8) 8) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩
      (AtDelete m r sp fs stack (array + 48) left (coreAMD64EvalScriptBase + 17868) 14) := by
  x86_block mapped
  simp only [saved, zeroAdd, addZero]
  have first : UserSpan p.readable stack 8 := by simpa using read.field 0 8 (by decide)
  refine ⟨read.field 8 8 (by decide), first, ?_⟩
  rw [head.1, head.2.1, ite_eq_right (by simp)]
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, arg]
  refine ⟨Spend.xSlot frame (by decide), slots.field 48 8 (by decide),
    write.field 8 8 (by decide), ?_⟩
  erw [item.1]
  have kept := Eval.mapStore (v := array + 48#64) mapped ex (write.field 8 8 (by decide))
  x86_block kept
  rw [ite_eq_right (by simpa using nonnull)]
  x86_block kept
  have gap := (apart.storeField 8 8 (by decide)).field 64 8 (by decide)
  have cap := item.2.2
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd] at cap ⊢
  erw [gap.read_store, cap]
  rw [BitVec.add_comm left (20 : Word), BitVec.add_sub_cancel]
  subst base
  exact ⟨slots.field 64 8 (by decide), save, show coreAMD64SizedDeleteBase.toNat < 2 ^ 47 from
    by decide, _, .refl, rfl, rfl, rfl, bp, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Equal
