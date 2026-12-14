import BtcLean.Impl.ISA.X86.EvalRipemdInitial

/-!
  # The x86-64 RIPEMD-160 constructor

  Vector and scalar stores install the five state words. The
  constructor clears the count and checks the saved FS guard.

  Checked claims:
  * An actual RET resumes the caller with the initialized context.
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

/-- The linked RIPEMD-160 constructor initializes state and count,
checks the stack guard and returns to the caller. -/
theorem returns_ripemd (mapped : Mapped coreAMD64Ripemd160CtorBase coreAMD64Ripemd160Ctor m)
    (exec : UserSpan p.executable coreAMD64Ripemd160CtorBase coreAMD64Ripemd160Ctor.size)
    (top : r 4 = sp) (obj : r 7 = ctx)
    (iv : Mapped coreAMD64Ripemd160IVBase coreAMD64Ripemd160IV m)
    (read : UserSpan p.readable coreAMD64Ripemd160IVBase 16)
    (write : UserSpan p.writable ctx 96)
    (save : UserSpan p.writable (sp - 16) 8)
    (load : UserSpan p.readable (sp - 16) 8)
    (link : UserSpan p.readable sp 8)
    (tls : UserSpan p.readable (fs + 40) 8)
    (back : readLE m sp 8 = ret) (user : ret.toNat < 2 ^ 47)
    (gap : DisjointRead ctx 96 (sp - 16) 8)
    (away : DisjointRead ctx 96 (fs + 40) 8)
    (below : DisjointRead ctx 96 sp 8)
    (other : DisjointRead (sp - 16) 8 (fs + 40) 8)
    (linkGap : DisjointRead (sp - 16) 8 sp 8) :
    Returns p ⟨coreAMD64Ripemd160CtorBase + 0, r, f, m, fs⟩ (fun t =>
      t.pc = ret ∧ t.fsBase = fs ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧
      t.regs 3 = r 3 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧
      t.regs 48 = r 48 ∧
      t.mem = ripemdInit m ctx (sp - 16) (fs + 40)) := by
  change RunToRet (some p) _ _
  have ex : Need (some p) (fun p => UserSpan p.executable coreAMD64Ripemd160CtorBase
      coreAMD64Ripemd160Ctor.size) := Need.some.mpr exec
  x86_block mapped
  have atSlot : sp - 24 + 8 = sp - 16 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  obtain ⟨w0, w1⟩ := ripemdWords iv
  simp only [top, zeroAdd, atSlot, BitVec.reduceAdd]
  refine ⟨read, tls, save, ?_⟩
  erw [w0, w1]
  have saved := Eval.mapStore (v := readLE m (fs + 40) 8) mapped exec save
  x86_block saved
  simp only [obj, zeroAdd, BitVec.reduceAdd]
  have count := write.field 88 8 (by decide)
  refine ⟨count, ?_⟩
  have first : Mapped coreAMD64Ripemd160CtorBase coreAMD64Ripemd160Ctor
      (ripemdReset m ctx (sp - 16) (fs + 40)) := Eval.mapStore saved exec count
  x86_block first
  simp only [obj, zeroAdd, BitVec.reduceAdd]
  have last := write.field 16 4 (by decide)
  refine ⟨last, ?_⟩
  have set : Mapped coreAMD64Ripemd160CtorBase coreAMD64Ripemd160Ctor
      (ripemdLast m ctx (sp - 16) (fs + 40)) := Eval.mapStore first exec last
  x86_block set
  simp only [obj, zeroAdd, addZero, BitVec.reduceAdd]
  have low : UserSpan p.writable ctx 16 := by simpa using write.field 0 16 (by decide)
  refine ⟨low, ?_⟩
  have head : UserSpan p.writable ctx 8 := by simpa using write.field 0 8 (by decide)
  have filled : Mapped coreAMD64Ripemd160CtorBase coreAMD64Ripemd160Ctor
      (ripemdInit m ctx (sp - 16) (fs + 40)) :=
    Eval.mapStore (Eval.mapStore set exec head) exec (write.field 8 8 (by decide))
  x86_block filled
  simp only [atSlot, zeroAdd, BitVec.reduceAdd]
  refine ⟨load, tls, ?_⟩
  have kept := ripemdFrame (m := m) (ctx := ctx) (slot := sp - 16) (guard := fs + 40)
  rw [kept _ _ gap, kept _ _ away, Scan.read_eight, other.read_store, ite_eq_right (by simp)]
  x86_block filled
  simp only [BitVec.sub_add_cancel, kept _ _ below, linkGap.read_store, back]
  exact ⟨link, user, trivial, by rw [← BitVec.add_assoc, BitVec.sub_add_cancel]⟩

end BtcLean.Impl.ISA.X86.Eval.Hash
