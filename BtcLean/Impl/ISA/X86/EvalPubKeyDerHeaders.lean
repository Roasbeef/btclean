import BtcLean.Impl.ISA.X86.EvalPubKeyDerInput
import BtcLean.Impl.ISA.X86.EvalPubKeyDerPair
import BtcLean.Impl.ISA.X86.EvalPubKeyDerSecond
import BtcLean.Impl.ISA.X86.EvalPubKeyDerKeep

/-!
  # From the initialized compact parser to the first copy on x86-64

  The same input supplies both headers and the first nonzero byte.
  All checks precede the first write to the populated compact buffer.

  Checked claims:
  * The parser reaches the copy with the actual offsets and byte counts.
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

/-- Both short fields fit the live 70-byte input and the first
nonzero leading byte takes the full-length copy. -/
theorem PairInput.headers (h : PairInput m data a b)
    (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (len : r 3 = 70) (src : r 5 = data) (read : UserSpan p.readable data 70) :
    CheckedArrives p ⟨base + 83, r, f, m, fs⟩ (fun t =>
      t.pc = base + 699 ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs 1 = 4 ∧ t.regs 2 = 32 ∧ t.regs 4 = r 4 ∧ t.regs 5 = data ∧
      t.regs 6 = 32 ∧ t.regs 7 = 38 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  obtain ⟨tag, n, first, left⟩ := h.header
  obtain ⟨low, x, one, pc1, m1, fs1, _, ox, nx, l, x4, d, x12, x13, x14, x15⟩ :=
    readSequence (f := f) (fs := fs) code ex len src read tag n first left
  obtain ⟨_, y, two, pc2, m2, fs2, _, oy, ny, _, y4, e, size, pos, y12, y13, y14, y15⟩ :=
    readSecond (f := x.flags) (fs := x.fsBase) code ex l d read ox nx h.second.1 h.second.2
  rw [← pc1, ← m1] at two
  have next : CheckedTrace p x y := two
  obtain ⟨_, z, three, pc3, m3, fs3, regs⟩ :=
    keepFirst (f := y.flags) (fs := y.fsBase) code ex e read oy ny h.leading.1
  rw [← pc2, ← m2] at three
  refine ⟨low, z, one.trans (next.trans three), pc3, m3, fs3.trans (fs2.trans fs1), ?_⟩
  rw [regs]
  exact ⟨oy, ny, y4.trans x4, e, size, pos, y12.trans x12, y13.trans x13,
    y14.trans x14, y15.trans x15⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
