import BtcLean.Impl.ISA.SegwitArgs
import BtcLean.Impl.ISA.SegwitImages
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.X86.ExecuteEntry
import BtcLean.Impl.ISA.X86.ExecuteReadAccess
import BtcLean.Impl.ISA.X86.GoEnter
import BtcLean.Impl.ISA.X86.Tactic

/-!
  # The prologue of the btcd BIP143 serializer on x86-64

  The serializer checks the stack bound, saves the frame pointer of its
  caller and the writer, and copies the captured values into its frame. Then
  it asks the runtime for an eight-byte object.

  Checked claims:
  * Every captured value ends up at its frame offset.
-/

namespace BtcLean.Impl.ISA.X86.Segwit

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the serializer. -/
abbrev here : Word := btcdAMD64WitnessSignatureHashFuncBase

variable {p : Permissions} {H : GoHeap} {sp g c d bp tab o w pc : Word} {depth n : Nat}
  {I : Word → Prop} {start m : Memory} {r : Nat → Word} {f : Flags} {fs : Word} {v : Args}
  {post : State → Prop}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private theorem half (x : BitVec 32) :
    ((x.zeroExtend 64).truncate 32).zeroExtend 64 = x.zeroExtend 64 := by bv_decide

/-- An offset of a field of `n` bytes in the frame. -/
def Slot (o : Word) (n : Nat) : Prop := o.toNat + n ≤ 208

instance instDecidableSlot (o : Word) (n : Nat) : Decidable (Slot o n) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- A field of the frame can be read. -/
theorem get (user : Canonical p) (f : GoFrame p H ⟨sp, depth, 208⟩ g I start m)
    (slot : Slot o n) : UserSpan p.readable (sp + o) n := by
  have span := f.held.high (off := o.toNat) (n := n) f.held.read slot
  rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq] at span
  exact user.read span

/-- A field of the frame can be written. -/
theorem grant (user : Canonical p) (f : GoFrame p H ⟨sp, depth, 208⟩ g I start m)
    (slot : Slot o n) : UserSpan p.writable (sp + o) n := by
  have span := f.held.high (off := o.toNat) (n := n) f.held.write slot
  rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq] at span
  exact user.write span

/-- The word below the frame can be written. -/
theorem below (user : Canonical p) (f : GoFrame p H ⟨sp, depth, 208⟩ g I start m)
    (deep : 8 ≤ depth) : UserSpan p.writable (sp - 8) 8 :=
  user.write (f.held.low (k := 8) (n := 8) f.held.write deep (by dsimp only; omega))

/-- A block that ends in a permitted store continues with its code in place. -/
theorem putCode (mapped : Mapped here btcdAMD64WitnessSignatureHashFunc m)
    (ex : UserSpan p.executable here btcdAMD64WitnessSignatureHashFunc.size) {a : Word}
    (access : UserSpan p.writable a n)
    (run : Mapped here btcdAMD64WitnessSignatureHashFunc (storeLE n m a w) →
      CheckedArrives p ⟨pc, r, f, storeLE n m a w, fs⟩ post) :
    UserSpan p.writable a n ∧ CheckedArrives p ⟨pc, r, f, storeLE n m a w, fs⟩ post :=
  ⟨access, run (mapped.afterStore n w (Execute.missesText access ex))⟩

/-- The frame after the prologue. -/
def opened (m : Memory) (sp bp tab w : Word) (v : Args) : Memory :=
  let m := storeLE 8 m (sp + 176#64) bp
  let m := storeLE 8 m (sp + 200#64) w
  let m := storeLE 8 m (sp + 192#64) tab
  let m := storeLE 4 m (sp + 52#64) (v.hashType.toBitVec.zeroExtend 64)
  let m := storeLE 8 m (sp + 104#64) v.tx
  let m := storeLE 8 m (sp + 112#64) v.script
  let m := storeLE 8 m (sp + 80#64) v.index
  let m := storeLE 8 m (sp + 120#64) v.hashes
  let m := storeLE 8 m (sp + 64#64) v.size
  let m := storeLE 8 m (sp + 72#64) v.cap
  storeLE 8 m (sp + 88#64) v.amount

/-- The prologue saves the writer and the captured values, and asks for eight
bytes of scratch. -/
theorem prologue (code : Mapped here btcdAMD64WitnessSignatureHashFunc m) (user : Canonical p)
    (ex : UserSpan p.executable here btcdAMD64WitnessSignatureHashFunc.size)
    (frame : GoFrame p H ⟨sp, depth, 208⟩ g I start m) (deep : 8 ≤ depth)
    (stack : r 4 = sp + 184) (thread : r 14 = g) (closure : r 2 = c)
    (lo : r 46 = 0) (hi : r 47 = 0)
    (guard : (readLE m (g + 16) 8).toNat < (sp + 128).toNat)
    (access : Span p.readable c 72 ∧ Span I c 72) (args : v.Captured m c) :
    CheckedArrives p ⟨here, r, f, m, fs⟩ (fun t => Enters btcdAMD64NewObjectBase (here + 124) sp g
      (opened m sp (r 5) (r 0) (r 3) v) t ∧ t.regs 0 = btcdAMD64Bytes8TypeBase) := by
  have far {o : Word} {n : Nat} (slot : Slot o n) : DisjointRead (sp + o) n c 72 := by
    have h := frame.apart (off := o.toNat) (k := n) access.2 slot
    rwa [word, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  have read (off n : Nat) (fits : off + n ≤ 72) : UserSpan p.readable (c + word off) n :=
    user.read (access.1.field off n fits)
  have keep {q : Memory} {o w pc : Word} {n : Nat} {r : Nat → Word} {f : Flags} {fs : Word}
      {post : State → Prop}
      (code : Mapped here btcdAMD64WitnessSignatureHashFunc q) (args : v.Captured q c)
      (slot : Slot o n)
      (run : Mapped here btcdAMD64WitnessSignatureHashFunc (storeLE n q (sp + o) w) →
        v.Captured (storeLE n q (sp + o) w) c →
        CheckedArrives p ⟨pc, r, f, storeLE n q (sp + o) w, fs⟩ post) :
      UserSpan p.writable (sp + o) n ∧
        CheckedArrives p ⟨pc, r, f, storeLE n q (sp + o) w, fs⟩ post :=
    putCode code ex (grant user frame slot) fun code => run code (args.store (far slot) w)
  x86_block code
  simp only [zeroAdd, stack, thread, BitVec.add_assoc,
    BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨user.read frame.guard.2.1, ?_⟩
  erw [ite_eq_right (Execute.above guard)]
  x86_block code
  simp only [stack, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.reduceNeg, BitVec.reduceAdd]
  refine keep code args (by decide) fun code args => ?_
  x86_block code
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.reduceNeg, BitVec.reduceAdd]
  refine keep code args (by decide) fun code args => ?_
  x86_block code
  simp only [zeroAdd,
    BitVec.reduceAdd]
  refine keep code args (by decide) fun code args => ?_
  x86_block code
  simp only [zeroAdd, closure,
    BitVec.reduceAdd]
  erw [args.2.1, half]
  refine ⟨read 16 4 (by decide), keep code args (by decide) fun code args => ?_⟩
  x86_block code
  simp only [zeroAdd, closure,
    BitVec.reduceAdd]
  erw [args.1]
  refine ⟨read 8 8 (by decide), keep code args (by decide) fun code args => ?_⟩
  x86_block code
  simp only [zeroAdd, closure,
    BitVec.reduceAdd]
  erw [args.2.2.2.2.1]
  refine ⟨read 40 8 (by decide), keep code args (by decide) fun code args => ?_⟩
  x86_block code
  simp only [zeroAdd, closure,
    BitVec.reduceAdd]
  erw [args.2.2.2.1]
  refine ⟨read 32 8 (by decide), keep code args (by decide) fun code args => ?_⟩
  x86_block code
  simp only [zeroAdd, closure,
    BitVec.reduceAdd]
  erw [args.2.2.1]
  refine ⟨read 24 8 (by decide), keep code args (by decide) fun code args => ?_⟩
  x86_block code
  simp only [zeroAdd, closure,
    BitVec.reduceAdd]
  erw [args.2.2.2.2.2.1]
  refine ⟨read 48 8 (by decide), keep code args (by decide) fun code args => ?_⟩
  x86_block code
  simp only [zeroAdd, closure,
    BitVec.reduceAdd]
  erw [args.2.2.2.2.2.2.1]
  refine ⟨read 56 8 (by decide), keep code args (by decide) fun code args => ?_⟩
  x86_block code
  simp only [zeroAdd, closure,
    BitVec.reduceAdd]
  erw [args.2.2.2.2.2.2.2]
  refine ⟨read 64 8 (by decide), keep code args (by decide) fun code args => ?_⟩
  x86_block code
  simp only [BitVec.sub_eq_add_neg, BitVec.reduceNeg,
    BitVec.reduceAdd]
  rw [show sp + 18446744073709551608#64 = sp - 8 by bv_decide]
  exact ⟨below user frame deep, by dsimp only; decide, _, .refl,
    ⟨⟨(by decide : here + (112 + (7 + (5 + BitVec.ofInt 64 (-3634172)))) = _), rfl, thread, lo, hi⟩,
      rfl⟩, (by decide : here + 2337152#64 = _)⟩

end BtcLean.Impl.ISA.X86.Segwit
