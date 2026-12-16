import BtcLean.Impl.ISA.X86.EvalPubKeyDerHeaders
import BtcLean.Impl.ISA.X86.EvalPubKeyDerLeft
import BtcLean.Impl.ISA.X86.EvalPubKeyDerRight
import BtcLean.Impl.ISA.X86.EvalPubKeyDerBuffer
import BtcLean.Impl.ISA.X86.EvalPubKeyDerTail

/-!
  # The x86-64 lax DER parser fills the compact signature buffer

  The second integer's source and size survive the first copy.
  Both fields have nonzero leading bytes, so the zero overflow
  marker survives until the second compact call.

  Checked claims:
  * From the initialization reply, the checked parser reads both
    headers and writes the two complete fields into the local buffer.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Core.SecpParse (Pair32)

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data : Word} {body a b : List UInt8}

/-- The two bounded copies fill the aligned local buffer, preserving
the compact result pointer and clearing the overflow marker. -/
theorem PairInput.fill (h : PairInput m data a b)
    (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (len : r 3 = 70) (src : r 5 = data) (read : UserSpan p.readable data 70)
    (dst : r 13 = sp) (write : UserSpan p.writable sp 64)
    (left : (sp + 8) &&& (-8) = sp + 8) (right : (sp + 32 + 8) &&& (-8) = sp + 32 + 8)
    (gap : DisjointRead sp 64 data 70) :
    CheckedArrives p ⟨base + 83, r, f, m, fs⟩ (fun t =>
      t.pc = base + 1013 ∧ t.mem = pairBuffer m data sp ∧ t.fsBase = fs ∧
      t.regs 1 = 0 ∧ t.regs 4 = r 4 ∧ t.regs 12 = r 12 ∧ t.regs 13 = sp ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  obtain ⟨low, x, one, pc1, m1, fs1, start, n, x4, d, size, pos, x12, x13, x14, x15⟩ :=
    h.headers (f := f) (fs := fs) code ex len src read
  obtain ⟨_, y, two, pc2, m2, fs2, y4, e, y6, y7, y12, y13, y14, y15⟩ :=
    leftField (f := x.flags) (fs := x.fsBase) code ex d read start n (x13.trans dst) write left
  rw [← pc1, ← m1] at two
  have first : CheckedTrace p x y := two
  have before := Eval.preserve (one.trans first) code ex
  have leading := h.afterFirst gap
  rw [← m2] at leading
  obtain ⟨_, z, three, pc3, m3, fs3, regs⟩ :=
    keepSecond (f := y.flags) (fs := y.fsBase) before ex e read (y7.trans pos) (y6.trans size)
      leading
  rw [← pc2] at three
  have branch : CheckedTrace p y z := three
  obtain ⟨_, t, four, pc4, m4, fs4, oneAt, top, _, obj, buf, a14, a15⟩ :=
    rightField (r := z.regs) (f := z.flags) (fs := z.fsBase)
      (Eval.preserve branch before ex) ex (by rw [regs]; exact e) read
      (by rw [regs]; exact y7.trans pos) (by rw [regs]; exact y6.trans size)
      (by rw [regs]; exact y13) write right
  rw [← pc3] at four
  rw [regs] at oneAt top obj a14 a15
  refine ⟨low, t, one.trans (first.trans (branch.trans four)), pc4, ?_,
    fs4.trans (fs3.trans (fs2.trans fs1)), oneAt, top.trans (y4.trans x4),
    obj.trans (y12.trans x12), buf, a14.trans (y14.trans x14), a15.trans (y15.trans x15)⟩
  rw [m4, m3, m2]
  rfl

end BtcLean.Impl.ISA.X86.Eval.PubKey
