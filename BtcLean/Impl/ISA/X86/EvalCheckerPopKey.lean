import BtcLean.Impl.ISA.X86.EvalEqualPopLiteral

/-!
  # Release the CHECKSIG public key

  The helper success is independent of the signature result byte.
  The successful arm always consumes the two stack inputs.

  Checked claims:
  * The first pop selects the actual last slot and passes the original
    allocation size to the linked sized delete.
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

variable {stack ptr limit : Word}

/-- At the concrete sized delete, the selected item is no longer
occupied. The arguments expose its original byte capacity. -/
def AtRelease (m : Memory) (r : Nat → Word) (sp fs stack finish ptr link : Word)
    (n saved : Nat) (t : State) : Prop :=
  t.pc = coreAMD64SizedDeleteBase ∧ t.fsBase = fs ∧ t.regs 4 = sp - 8 ∧
    t.regs 5 = sp + 1840 ∧ t.regs 12 = r 12 ∧ t.regs saved = stack ∧
    t.regs 7 = ptr ∧ t.regs 6 = word n ∧ t.mem = Equal.popped m sp stack finish link

private def firstPop := isa_region coreAMD64EvalScript 13704 74

/-- The key pop from the helper return through the first delete call. -/
def keyCode := firstPop.val

/-- The first pop occupies 74 bytes of EvalScript at +13704. -/
theorem key_eq : keyCode = region coreAMD64EvalScript 13704 74 := firstPop.property

/-- EvalScript consumes the helper success, discards the four stack
arguments, shortens the stack and calls sized delete on the public key. -/
theorem popKey (mapped : Mapped base keyCode m)
    (ex : UserSpan p.executable base keyCode.size)
    (site : base = coreAMD64EvalScriptBase + 13704)
    (top : r 4 = sp - 32) (bp : r 5 = sp + 1840) (ok : (r 0).truncate 8 = 1)
    (arg : readLE m (sp + 160#64) 8 = stack)
    (head : Output.Header m stack array (array + 48#64) limit)
    (item : Output.Header m (array + 24#64) ptr (ptr + word n) (ptr + word n))
    (nonnull : ptr ≠ 0)
    (frame : UserSpan p.readable sp 1848) (read : UserSpan p.readable stack 24)
    (write : UserSpan p.writable stack 24) (slots : UserSpan p.readable array 96)
    (apart : DisjointRead stack 24 array 96)
    (save : UserSpan p.writable (sp - 8) 8) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩
      (AtRelease m r sp fs stack (array + 24) ptr (coreAMD64EvalScriptBase + 13778) n 3) := by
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
  erw [item.1]
  have kept := Eval.mapStore (v := array + 24#64) mapped ex (write.field 8 8 (by decide))
  x86_block kept
  rw [ite_eq_right (by simpa using nonnull)]
  x86_block kept
  have gap := (apart.storeField 8 8 (by decide)).field 40 8 (by decide)
  have cap := item.2.2
  simp only [top, BitVec.sub_add_cancel, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd] at cap ⊢
  erw [gap.read_store, cap]
  rw [BitVec.add_comm ptr (word n), BitVec.add_sub_cancel]
  subst base
  exact ⟨slots.field 40 8 (by decide), save, show coreAMD64SizedDeleteBase.toNat < 2 ^ 47 from
    by decide, _, .refl, rfl, rfl, rfl, bp, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Checker
