import BtcLean.Impl.ISA.X86.EvalPubKeyShortInput
import BtcLean.Impl.ISA.X86.EvalPubKeyShortSecond
import BtcLean.Impl.ISA.X86.EvalPubKeyShortScan

/-!
  # The first significant input after both short DER header checks

  The first parser loop consumes actual leading zeros. The second
  payload address still accounts for the entire first field, including
  the zeros omitted from the first copy.

  Checked claims:
  * The reached copy uses the original significant byte address.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open VectorFrame (zeroAdd addZero)
open BtcLean.Impl.ISA.Core.SecpParse

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base fs data sp : Word} {a b body : List UInt8} {x y : Nat}

/-- The checked headers and left scan pass the measured left source
and the entire right payload to the first copy. -/
theorem ShortInput.headers (h : ShortInput m data a b x y)
    (pair : ShortPair body a b x y)
    (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (len : r 3 = word body.length) (src : r 5 = data)
    (read : UserSpan p.readable data body.length) :
    CheckedArrives p ⟨base + 83, r, f, m, fs⟩ (fun t =>
      t.pc = base + 699 ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs 1 = word (4 + x) ∧ t.regs 2 = word a.length ∧
      t.regs 4 = r 4 ∧ t.regs 5 = data ∧ t.regs 6 = word (y + b.length) ∧
      t.regs 7 = word (6 + (x + a.length)) ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  rw [pair.length] at len read
  obtain ⟨tag, n, first, left⟩ := h.header
  obtain ⟨ok, i, one, pc1, m1, fs1, _, ox, nx, l, x4, d, x12, x13, x14, x15⟩ :=
    shortSequence (f := f) (fs := fs) code ex pair.fit len src read tag n first left
  obtain ⟨_, j, two, pc2, m2, fs2, _, oy, ny, _, y4, e, size, pos, y12, y13, y14, y15⟩ :=
    shortSecond (f := i.flags) (fs := i.fsBase) code ex pair.fit l d read ox nx
      h.second.1 h.second.2
  rw [← pc1, ← m1] at two
  have next : CheckedTrace p i j := two
  have fit := pair.fit
  have nz := pair.left.1
  have count : j.regs 2 ≠ 0 := by
    rw [ny]
    intro eq
    have := congrArg BitVec.toNat eq
    simp [word] at this
    omega
  obtain ⟨_, k, three, pc3, m3, fs3, regs⟩ :=
    startFirst (f := j.flags) (fs := j.fsBase) code ex count
  rw [← pc2, ← m2] at three
  have step : CheckedTrace p j k := three
  obtain ⟨_, t, four, pc4, m4, fs4, out⟩ :=
    scanPadded (r := k.regs) (first := true) (off := 4) (f := k.flags) (fs := k.fsBase)
      code ex (by rw [regs]; exact e) read (by rw [regs]; exact oy) (by rw [regs]; exact ny)
      h.left (by omega) (by omega) pair.left pair.first
  change CheckedTrace p ⟨base + 302, k.regs, k.flags, m, k.fsBase⟩ t at four
  rw [← pc3, ← m3] at four
  refine ⟨ok, t, one.trans (next.trans (step.trans four)), pc4, m4,
    fs4.trans (fs3.trans (fs2.trans fs1)), ?_⟩
  rw [out, regs]
  exact ⟨rfl, rfl, y4.trans x4, e, size, pos, y12.trans x12, y13.trans x13,
    y14.trans x14, y15.trans x15⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
