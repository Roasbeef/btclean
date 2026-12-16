import BtcLean.Impl.ISA.X86.EvalHashInitMemory

/-!
  # The x86-64 SHA-256 constructor

  The two linked loads install all eight state words. The
  constructor clears the count and checks the saved FS guard.

  Checked claims:
  * An actual RET resumes the caller with the initialized context.
  * The callee-saved registers include the input index and transaction pointer.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Hash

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

variable {ctx ret : Word}

private theorem linkApart (sp : Word) : DisjointRead (sp - 16) 8 sp 8 := by
  have h : DisjointRead (sp - 16 + 0#64) 8 (sp - 16 + 16#64) 8 :=
    DisjointRead.atOffsets (sp - 16) (by decide)
  rw [BitVec.add_zero, show 16#64 = (16 : Word) by rfl, BitVec.sub_add_cancel] at h
  exact h

/-- The linked SHA-256 constructor initializes state and count,
checks the stack guard and returns to the caller. -/
theorem returns_ctor (mapped : Mapped coreAMD64Sha256CtorBase coreAMD64Sha256Ctor m)
    (exec : UserSpan p.executable coreAMD64Sha256CtorBase coreAMD64Sha256Ctor.size)
    (top : r 4 = sp) (obj : r 7 = ctx)
    (iv : Mapped coreAMD64Sha256IVBase coreAMD64Sha256IV m)
    (read : UserSpan p.readable coreAMD64Sha256IVBase 32)
    (write : UserSpan p.writable ctx 104)
    (save : UserSpan p.writable (sp - 16) 8)
    (load : UserSpan p.readable (sp - 16) 8)
    (link : UserSpan p.readable sp 8)
    (tls : UserSpan p.readable (fs + 40) 8)
    (back : readLE m sp 8 = ret) (user : ret.toNat < 2 ^ 47)
    (gap : DisjointRead ctx 104 (sp - 16) 8)
    (away : DisjointRead ctx 104 (fs + 40) 8)
    (below : DisjointRead ctx 104 sp 8)
    (other : DisjointRead (sp - 16) 8 (fs + 40) 8)
    (a : DisjointRead ctx 104 coreAMD64Sha256IVBase 32)
    (b : DisjointRead (sp - 16) 8 coreAMD64Sha256IVBase 32) :
    Returns p ⟨coreAMD64Sha256CtorBase + 0, r, f, m, fs⟩ (fun t =>
      t.pc = ret ∧ t.fsBase = fs ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧
      t.regs 3 = r 3 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15 ∧ t.regs 48 = r 48 ∧
      t.mem = initialized m ctx (sp - 16) (fs + 40)) := by
  change RunToRet (some p) _ _
  have ex : Need (some p) (fun p => UserSpan p.executable coreAMD64Sha256CtorBase
      coreAMD64Sha256Ctor.size) := Need.some.mpr exec
  x86_block mapped
  have atSlot : sp - 24 + 8 = sp - 16 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have iv0 : UserSpan p.readable coreAMD64Sha256IVBase 16 := by
    simpa using read.field 0 16 (by decide)
  obtain ⟨w0, w1, _, _⟩ := initialWords iv
  simp only [top, zeroAdd, atSlot, BitVec.reduceAdd]
  refine ⟨iv0, tls, save, ?_⟩
  erw [w0, w1]
  have saved := Eval.mapStore (v := readLE m (fs + 40) 8) mapped exec save
  x86_block saved
  simp only [obj, zeroAdd, BitVec.reduceAdd]
  have count := write.field 96 8 (by decide)
  refine ⟨count, ?_⟩
  have first : Mapped coreAMD64Sha256CtorBase coreAMD64Sha256Ctor
      (start m ctx (sp - 16) (fs + 40)) := Eval.mapStore saved exec count
  x86_block first
  simp only [obj, zeroAdd, addZero, BitVec.reduceAdd]
  have low : UserSpan p.writable ctx 16 := by simpa using write.field 0 16 (by decide)
  refine ⟨low, ?_⟩
  have head : UserSpan p.writable ctx 8 := by simpa using write.field 0 8 (by decide)
  have doneLo : Mapped coreAMD64Sha256CtorBase coreAMD64Sha256Ctor
      (lower m ctx (sp - 16) (fs + 40)) :=
    Eval.mapStore (Eval.mapStore first exec head) exec (write.field 8 8 (by decide))
  x86_block doneLo
  simp only [obj, zeroAdd, BitVec.reduceAdd]
  obtain ⟨_, _, w2, w3⟩ := initialWords (lowerIV (guard := fs + 40) iv a b)
  have hi : UserSpan p.readable (coreAMD64Sha256IVBase + 16) 16 :=
    read.field 16 16 (by decide)
  refine ⟨hi, write.field 16 16 (by decide), ?_⟩
  rw [show coreAMD64Sha256CtorBase + 4451440#64 = coreAMD64Sha256IVBase + 16 from rfl,
    show coreAMD64Sha256CtorBase + 4451448#64 = coreAMD64Sha256IVBase + 24 from rfl, w2, w3]
  have filled : Mapped coreAMD64Sha256CtorBase coreAMD64Sha256Ctor
      (initialized m ctx (sp - 16) (fs + 40)) :=
    Eval.mapStore (Eval.mapStore doneLo exec (write.field 16 8 (by decide)))
      exec (write.field 24 8 (by decide))
  x86_block filled
  simp only [atSlot, zeroAdd, BitVec.reduceAdd]
  refine ⟨load, tls, ?_⟩
  have kept := initFrame (m := m) (ctx := ctx) (slot := sp - 16) (guard := fs + 40)
  rw [kept _ _ gap, kept _ _ away, Scan.read_eight, other.read_store, ite_eq_right (by simp)]
  x86_block filled
  simp only [BitVec.sub_add_cancel, kept _ _ below, (linkApart sp).read_store, back]
  exact ⟨link, user, trivial, by rw [← BitVec.add_assoc, BitVec.sub_add_cancel]⟩

end BtcLean.Impl.ISA.X86.Eval.Hash
