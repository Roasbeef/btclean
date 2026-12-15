import BtcLean.Impl.ISA.X86.EvalCheckerPopKey

/-!
  # Release the CHECKSIG signature

  The second pop uses the stack header retained in RBX by the
  key release and reloads the pointer saved by the interpreter.

  Checked claims:
  * The second pop leaves zero occupied slots and calls sized
    delete on the full signature allocation.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Checker

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

variable {stack ptr : Word}

private def secondPop := isa_region coreAMD64EvalScript 13778 52

/-- The signature pop from the first return through the second call. -/
def signatureCode := secondPop.val

/-- The second pop occupies 52 bytes of EvalScript at +13778. -/
theorem signature_eq : signatureCode = region coreAMD64EvalScript 13778 52 := secondPop.property

/-- EvalScript shortens the stack to zero occupied slots and calls
sized delete with the capacity of the original signature vector. -/
theorem popSignature (mapped : Mapped base signatureCode m)
    (ex : UserSpan p.executable base signatureCode.size)
    (site : base = coreAMD64EvalScriptBase + 13778)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (saved : r 3 = stack)
    (arg : readLE m (sp + 160#64) 8 = stack)
    (head : Output.Header m stack array (array + 24#64) (array + 96#64))
    (item : Output.Header m array ptr (ptr + word n) (ptr + word n))
    (nonnull : ptr ≠ 0)
    (frame : UserSpan p.readable sp 1848) (read : UserSpan p.readable stack 24)
    (write : UserSpan p.writable stack 24) (slots : UserSpan p.readable array 96)
    (apart : DisjointRead stack 24 array 96)
    (save : UserSpan p.writable (sp - 8) 8) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩
      (AtRelease m r sp fs stack array ptr (coreAMD64EvalScriptBase + 13830) n 14) := by
  x86_block mapped
  simp only [saved, zeroAdd, addZero]
  have first : UserSpan p.readable stack 8 := by simpa using read.field 0 8 (by decide)
  refine ⟨read.field 8 8 (by decide), first, ?_⟩
  rw [head.1, head.2.1, ite_eq_right (by simp)]
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, arg]
  simp only [BitVec.add_zero]
  refine ⟨Spend.xSlot frame (by decide), show UserSpan p.readable array 8 from
    by simpa using slots.field 0 8 (by decide),
    write.field 8 8 (by decide), ?_⟩
  erw [item.1]
  have kept := Eval.mapStore (v := array) mapped ex (write.field 8 8 (by decide))
  x86_block kept
  rw [ite_eq_right (by simpa using nonnull)]
  x86_block kept
  have gap := (apart.storeField 8 8 (by decide)).field 16 8 (by decide)
  have cap := item.2.2
  simp only [top, zeroAdd, BitVec.reduceNeg, BitVec.reduceAdd] at cap ⊢
  erw [gap.read_store, cap]
  rw [BitVec.add_comm ptr (word n), BitVec.add_sub_cancel]
  subst base
  exact ⟨slots.field 16 8 (by decide), save, show coreAMD64SizedDeleteBase.toNat < 2 ^ 47 from
    by decide, _, .refl, rfl, rfl, rfl, bp, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Checker
