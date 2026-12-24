import BtcLean.Impl.ISA.X86.EvalCheckerPopSignature

/-!
  # Dropping a null public key before the signature

  Both pops test the item pointer before the sized-delete call. A
  null key skips its call and enters the second pop past the two
  reloads, with the stack bounds already in registers.

  Checked claims:
  * The null key path writes only the shortened stack end.
  * The second pop releases a signature or skips a null pointer.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Checker

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {limit : Word} {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs array stack ptr : Word} {n : Nat}

/-- A null key pointer shortens the stack by one item and jumps into
the signature pop with both stack bounds in registers. -/
theorem popNullKey (mapped : Mapped base keyCode m)
    (ex : UserSpan p.executable base keyCode.size)
    (site : base = coreAMD64EvalScriptBase + 13704)
    (top : r 4 = sp - 32) (bp : r 5 = sp + 1840) (ok : (r 0).truncate 8 = 1)
    (arg : readLE m (sp + 160#64) 8 = stack)
    (head : Output.Header m stack array (array + 48#64) limit)
    (empty : readLE m (array + 24#64) 8 = 0)
    (frame : UserSpan p.readable sp 1848) (read : UserSpan p.readable stack 24)
    (write : UserSpan p.writable stack 24) (slots : UserSpan p.readable array 96) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64EvalScriptBase + 13785 ∧ t.fsBase = fs ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧ t.regs 12 = r 12 ∧ t.regs 3 = stack ∧
      t.regs 0 = array + 24#64 ∧ t.regs 1 = array ∧
      t.mem = storeLE 8 m (stack + 8#64) (array + 24#64)) := by
  x86_block mapped
  rw [ok, ite_eq_right (by decide)]
  x86_block mapped
  simp only [bp, zeroAdd, addZero, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, arg]
  have first : UserSpan p.readable stack 8 := by simpa using read.field 0 8 (by decide)
  refine ⟨Spend.xSlot frame (by decide), read.field 8 8 (by decide), first, ?_⟩
  rw [head.1, head.2.1, ite_eq_right (by simp)]
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, arg]
  refine ⟨Spend.xSlot frame (by decide), slots.field 24 8 (by decide),
    write.field 8 8 (by decide), ?_⟩
  erw [empty]
  have kept := Eval.mapStore (v := array + 24#64) mapped ex (write.field 8 8 (by decide))
  x86_block kept
  subst base
  exact ⟨show (coreAMD64EvalScriptBase + 13785).toNat < 2 ^ 47 from by decide,
    _, .refl, rfl, rfl,
    (congrArg (· + 32) top).trans (BitVec.sub_add_cancel ..), bp, rfl, rfl, rfl, rfl, rfl⟩

/-- After a null key, the second pop calls sized delete with the
capacity of the nonempty signature vector. -/
theorem popSignatureAfterNull (mapped : Mapped base signatureCode m)
    (ex : UserSpan p.executable base signatureCode.size)
    (site : base = coreAMD64EvalScriptBase + 13778)
    (top : r 4 = sp) (bp : r 5 = sp + 1840)
    (last : r 0 = array + 24#64) (start : r 1 = array)
    (arg : readLE m (sp + 160#64) 8 = stack)
    (item : Output.Header m array ptr (ptr + word n) (ptr + word n))
    (nonnull : ptr ≠ 0)
    (frame : UserSpan p.readable sp 1848)
    (write : UserSpan p.writable stack 24) (slots : UserSpan p.readable array 96)
    (apart : DisjointRead stack 24 array 96)
    (save : UserSpan p.writable (sp - 8) 8) :
    CheckedArrives p ⟨base + 7, r, f, m, fs⟩
      (AtRelease m r sp fs stack array ptr (coreAMD64EvalScriptBase + 13830) n 14) := by
  x86_block mapped
  rw [last, start, ite_eq_right (by simp)]
  x86_block mapped
  simp only [bp, last, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, arg,
    BitVec.add_zero]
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
  have low : 0 + (array + 24#64 + (0 + -8)) = array + 16#64 := by
    rw [zeroAdd, zeroAdd]
    exact BitVec.add_assoc ..
  rw [last, low]
  simp only [top, BitVec.reduceAdd] at cap ⊢
  erw [gap.read_store, cap]
  rw [BitVec.add_comm ptr (word n), BitVec.add_sub_cancel]
  subst base
  exact ⟨slots.field 16 8 (by decide), save, show coreAMD64SizedDeleteBase.toNat < 2 ^ 47 from
    by decide, _, .refl, rfl, rfl, rfl, bp, rfl, rfl, rfl, rfl, rfl⟩

/-- Two null pointers empty the stack without any delete call and
reach the false-byte test at EvalScript +13834. -/
theorem popBothNull (mapped : Mapped base signatureCode m)
    (ex : UserSpan p.executable base signatureCode.size)
    (site : base = coreAMD64EvalScriptBase + 13778)
    (top : r 4 = sp) (bp : r 5 = sp + 1840)
    (last : r 0 = array + 24#64) (start : r 1 = array)
    (arg : readLE m (sp + 160#64) 8 = stack)
    (empty : readLE m array 8 = 0)
    (frame : UserSpan p.readable sp 1848)
    (write : UserSpan p.writable stack 24) (slots : UserSpan p.readable array 96) :
    CheckedArrives p ⟨base + 7, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64EvalScriptBase + 13834 ∧ t.fsBase = fs ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧ t.regs 12 = r 12 ∧
      t.regs 3 = array ∧ t.mem = storeLE 8 m (stack + 8#64) array) := by
  x86_block mapped
  rw [last, start, ite_eq_right (by simp)]
  x86_block mapped
  simp only [bp, last, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, arg,
    BitVec.add_zero]
  refine ⟨Spend.xSlot frame (by decide), show UserSpan p.readable array 8 from
    by simpa using slots.field 0 8 (by decide),
    write.field 8 8 (by decide), ?_⟩
  erw [empty]
  have kept := Eval.mapStore (v := array) mapped ex (write.field 8 8 (by decide))
  x86_block kept
  subst base
  exact ⟨show (coreAMD64EvalScriptBase + 13834).toNat < 2 ^ 47 from by decide,
    _, .refl, rfl, rfl, top, bp, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Checker
