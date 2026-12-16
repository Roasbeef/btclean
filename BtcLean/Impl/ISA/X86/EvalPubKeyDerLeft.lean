import BtcLean.Impl.ISA.X86.EvalPubKeyDerRun
import BtcLean.Impl.ISA.X86.EvalPubKeyDerMiddle

/-!
  # The first aligned 32-byte copy of the x86-64 DER parser

  The two outer stores precede the three iterations of the aligned
  loop. The next integer's length and offset remain in RSI and RDI.

  Checked claims:
  * The entire first copy has the stated five-store memory effect.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data : Word} {body a b : List UInt8}

/-- The first field is copied at the start of the compact buffer.
The second field and the result pointer survive the copy. -/
theorem leftField (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (read : UserSpan p.readable data 70)
    (start : r 1 = 4) (count : r 2 = 32)
    (dst : r 13 = sp) (write : UserSpan p.writable sp 64)
    (aligned : (sp + 8) &&& (-8) = sp + 8) :
    CheckedArrives p ⟨base + 699, r, f, m, fs⟩ (fun t =>
      t.pc = base + 939 ∧ t.mem = fieldBytes m (data + 4) sp ∧ t.fsBase = fs ∧
      t.regs 4 = r 4 ∧ t.regs 5 = data ∧ t.regs 6 = r 6 ∧ t.regs 7 = r 7 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = sp ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  obtain ⟨low, x, one, pc1, m1, fs1, _, pos, n, _, x4, d, x6, x7, baseAt, x12, x13,
      x14, x15⟩ := copyFirst (f := f) (fs := fs) code ex src read start count dst write
  have image := Eval.preserve one code ex
  obtain ⟨_, y, two, pc2, m2, fs2, len, arg, zero, _, y4, y5, y6, y7, buf, y12,
      y13, y14, y15⟩ :=
    alignFirst (f := x.flags) (fs := x.fsBase) image ex pos n baseAt aligned
  rw [← pc1] at two
  have path : CheckedTrace p x y := two
  have ready : CopyLoop true y.regs (data + 4) sp 0 y.regs :=
    ⟨len, zero, by repeat' constructor, And.intro arg ⟨buf, rfl, rfl⟩⟩
  obtain ⟨_, z, three, pc3, fs3, m3, done⟩ :=
    ready.run (f := y.flags) (fs := y.fsBase) (Eval.preserve path image ex) ex
      (Spend.xSlot read (by decide)) (by simpa using write.field 0 32 (by decide))
  rw [show loopAt true 0 = 921 from rfl, ← pc2] at three
  obtain ⟨_, z4, z5, z12, z13, z14, z15⟩ := done.kept
  have live : z.regs 6 = y.regs 6 ∧ z.regs 7 = y.regs 7 := done.args.2.2
  refine ⟨low, z, one.trans (path.trans three), pc3, ?_, fs3.trans (fs2.trans fs1),
    z4.trans (y4.trans x4), z5.trans (y5.trans d), live.1.trans (y6.trans x6),
    live.2.trans (y7.trans x7), z12.trans (y12.trans x12), z13.trans (y13.trans x13),
    z14.trans (y14.trans x14), z15.trans (y15.trans x15)⟩
  rw [m3, m2, m1, fieldBytes, BitVec.add_assoc]
  rfl

end BtcLean.Impl.ISA.X86.Eval.PubKey
