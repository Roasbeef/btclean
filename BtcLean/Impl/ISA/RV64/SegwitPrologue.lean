import BtcLean.Impl.ISA.RV64.GoEnter
import BtcLean.Impl.ISA.RV64.GoSlot
import BtcLean.Impl.ISA.SegwitArgs
import BtcLean.Impl.ISA.SegwitImages
import BtcLean.Impl.ISA.SpendImages

/-!
  # The prologue of the btcd BIP143 serializer on RV64

  The serializer checks the stack bound, opens a frame of 200 bytes and copies
  its arguments and the captured values into it. It then asks the runtime for
  eight bytes of scratch.

  Checked claims:
  * The call of the allocator receives the frame with the link, the writer and
    the eight captured values at their offsets.
-/

namespace BtcLean.Impl.ISA.RV64.Segwit

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the serializer. -/
abbrev here : Word := btcdRV64WitnessSignatureHashFuncBase

variable {p : Permissions} {H : GoHeap} {sp g c : Word} {depth : Nat} {I : Word → Prop}
  {start m : Memory} {r : Nat → Word} {v : Args}

/-- The frame after the prologue. -/
def opened (m : Memory) (sp link tab w : Word) (v : Args) : Memory :=
  let m := storeLE 8 m (sp + 0#64) link
  let m := storeLE 8 m (sp + 0#64) link
  let m := storeLE 8 m (sp + 216#64) w
  let m := storeLE 8 m (sp + 208#64) tab
  let m := storeLE 4 m (sp + 56#64) (v.hashType.toBitVec.zeroExtend 64)
  let m := storeLE 8 m (sp + 128#64) v.tx
  let m := storeLE 8 m (sp + 104#64) v.amount
  let m := storeLE 8 m (sp + 136#64) v.script
  let m := storeLE 8 m (sp + 96#64) v.index
  let m := storeLE 8 m (sp + 144#64) v.hashes
  let m := storeLE 8 m (sp + 80#64) v.size
  storeLE 8 m (sp + 88#64) v.cap

/-- The prologue saves the writer and the captured values, and asks for eight
bytes of scratch. -/
theorem prologue (code : Mapped here btcdRV64WitnessSignatureHashFunc m)
    (ex : TextAccess p here btcdRV64WitnessSignatureHashFunc.size)
    (f : GoFrame p H ⟨sp, depth, 224⟩ g I start m)
    (stack : r 2 = sp + 200) (thread : r 27 = g) (closure : r 26 = c)
    (guard : (readLE m (g + 16) 8).toNat < (sp + 128).toNat)
    (access : c.toNat % 8 = 0 ∧ Span p.readable c 72 ∧ Span I c 72) (args : v.Captured m c) :
    CheckedArrives p ⟨here, r, m⟩ (fun t =>
      t.pc = btcdRV64NewObjectTrampolineBase ∧ t.regs 1 = here + 102 ∧ t.regs 2 = sp ∧
      t.regs 27 = g ∧
        t.regs 10 = btcdRV64Bytes8TypeBase ∧ t.mem = opened m sp (r 1) (r 10) (r 11) v) := by
  have far {o : Word} {n : Nat} (slot : Slot 224 o n) : DisjointRead (sp + o) n c 72 := by
    have h := f.apart (off := o.toNat) (k := n) access.2.2 slot.1
    rwa [word, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  have read (off : Nat) (even : off % 8 = 0) (fits : off + 8 ≤ 72) :
      DataAccess p.readable (c + word off) 8 := by
    refine ⟨?_, access.2.1.field off 8 fits⟩
    have := access.1
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  have half : DataAccess p.readable (c + 16) 4 := by
    refine ⟨?_, access.2.1.field 16 4 (by decide)⟩
    have := access.1
    rw [BitVec.toNat_add]
    change (_ + 16) % _ % 4 = 0
    omega
  have keep {q : Memory} {o w pc : Word} {n : Nat} {r : Nat → Word} {post : State → Prop}
      (code : Mapped here btcdRV64WitnessSignatureHashFunc q) (args : v.Captured q c)
      (slot : Slot 224 o n)
      (run : Mapped here btcdRV64WitnessSignatureHashFunc (storeLE n q (sp + o) w) →
        v.Captured (storeLE n q (sp + o) w) c →
        CheckedArrives p ⟨pc, r, storeLE n q (sp + o) w⟩ post) :
      DataAccess p.writable (sp + o) n ∧ CheckedArrives p ⟨pc, r, storeLE n q (sp + o) w⟩ post :=
    putCode code ex (f.grant slot) fun code => run code (args.store (far slot) w)
  rw [show here = here + 0#64 from (BitVec.add_zero _).symm]
  rv_window code ex
  rw [stack, thread]
  refine ⟨⟨f.guard.1, f.guard.2.1⟩, ?_⟩
  have taken : (if decide ((readLE m (g + 16) 8).toNat < (sp + 200 + -72).toNat) = true then
      here + 28#64 else here + 12#64) = here + 28#64 :=
    ite_eq_left (decide_eq_true (by rwa [BitVec.add_assoc]))
  rw [taken]
  rv_window code ex
  rw [stack]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceNeg]
  refine keep code args (by decide) fun code args => ?_
  rv_window code ex
  rw [stack]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceNeg]
  refine keep code args (by decide) fun code args => ?_
  rv_window code ex
  refine keep code args (by decide) fun code args => ?_
  rv_window code ex
  refine keep code args (by decide) fun code args => ?_
  rv_window code ex
  rw [closure, args.2.1]
  refine ⟨half, keep code args (by decide) fun code args => ?_⟩
  rv_window code ex
  rw [closure, args.1]
  refine ⟨read 8 (by decide) (by decide), keep code args (by decide) fun code args => ?_⟩
  rv_window code ex
  rw [closure, args.2.2.2.2.2.2.2]
  refine ⟨read 64 (by decide) (by decide), keep code args (by decide) fun code args => ?_⟩
  rv_window code ex
  rw [closure, args.2.2.2.2.1]
  refine ⟨read 40 (by decide) (by decide), keep code args (by decide) fun code args => ?_⟩
  rv_window code ex
  rw [closure, args.2.2.2.1]
  refine ⟨read 32 (by decide) (by decide), keep code args (by decide) fun code args => ?_⟩
  rv_window code ex
  rw [closure, args.2.2.1]
  refine ⟨read 24 (by decide) (by decide), keep code args (by decide) fun code args => ?_⟩
  rv_window code ex
  rw [closure, args.2.2.2.2.2.1]
  refine ⟨read 48 (by decide) (by decide), keep code args (by decide) fun code args => ?_⟩
  rv_window code ex
  rw [closure, args.2.2.2.2.2.2.1]
  refine ⟨read 56 (by decide) (by decide), keep code args (by decide) fun code args => ?_⟩
  rv_window code ex
  exact ⟨_, .refl, by dsimp only; decide, rfl, BitVec.add_zero _, thread,
    (by decide : here + 1937736#64 = _), rfl⟩

end BtcLean.Impl.ISA.RV64.Segwit
