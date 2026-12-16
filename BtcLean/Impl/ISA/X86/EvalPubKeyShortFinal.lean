import BtcLean.Impl.ISA.X86.EvalPubKeyShortWide
import BtcLean.Impl.ISA.X86.EvalPubKeyShortHeaders

/-!
  # Skipping the second INTEGER padding before its compact copy

  Only the first slot has changed. The original measured right
  offset still points to the full payload, and clearing the overflow
  marker leaves the count available for the right scan.

  Checked claims:
  * The right scan and checked copy supply the high slot and preserve
    the low slot and zero marker.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open VectorFrame (zeroAdd addZero)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base fs data sp : Word} {a b body : List UInt8} {x y : Nat}

/-- The second INTEGER scan consumes exactly its initial zeros. The
following field copy writes the compact second scalar and preserves
the zero overflow marker up to the compact service block. -/
theorem fillRight (pair : ShortPair body a b x y) (copy : CopiesSlot false b)
    (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (read : UserSpan p.readable data body.length)
    (dst : r 13 = sp) (write : UserSpan p.writable (sp + 32) 32)
    (start : r 7 = word (6 + (x + a.length))) (count : r 6 = word (y + b.length))
    (field : FieldAt m (data + word (6 + (x + a.length))) (shortContent b y))
    (zero : FieldAt m (sp + 32) (List.replicate 32 0))
    (align : SlotAligned (sp + 32) b.length) (gap : DisjointRead (sp + 32) 32 data body.length) :
    CheckedArrives p ⟨base + 750, r, f, m, fs⟩ (fun t =>
      t.pc = base + 848 ∧ t.fsBase = fs ∧ Framed m t.mem (sp + 32) 32 ∧
      FieldAt t.mem (sp + 32) (compactField b) ∧ t.regs 1 = 0 ∧ t.regs 4 = r 4 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = sp ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have fit := pair.fit
  have length := pair.length
  have nz := pair.right.1
  have pos : r 6 ≠ 0 := by
    rw [count]
    intro eq
    have := congrArg BitVec.toNat eq
    simp [word] at this
    omega
  obtain ⟨ok, i, one, pc1, m1, fs1, words⟩ :=
    startSecond (f := f) (fs := fs) code ex pos
  obtain ⟨_, j, two, pc2, m2, fs2, out⟩ :=
    scanPadded (first := false) (off := 6 + (x + a.length)) (r := i.regs)
      (f := i.flags) (fs := i.fsBase) code ex (by rw [words]; exact src) read
      (by rw [words]; exact start) (by rw [words]; exact count) field
      (by omega) (by omega) pair.right pair.second
  erw [← pc1, ← m1] at two
  have next : CheckedTrace p i j := two
  rw [words] at out
  have bytes : FieldAt m (data + word (6 + (x + a.length) + y)) b := by
    have h := (FieldAt.append.mp field).2
    rwa [List.length_replicate, BitVec.add_assoc, word, word, ← BitVec.ofNat_add] at h
  obtain ⟨_, t, three, site, fs3, kept, value, stack, _, saved, buf, high, last, marker⟩ :=
    copy (off := 6 + (x + a.length) + y) (r := j.regs) (f := j.flags) (fs := j.fsBase)
      code ex (by rw [out]; exact src) (by rw [out]; rfl) (by rw [out]; rfl)
      (by rw [out]; exact dst) (read.field _ _ (by omega)) write bytes zero
      (gap.field _ _ (by omega)) align
  erw [← pc2, ← m2] at three
  rw [out] at stack saved high last marker
  exact ⟨ok, t, one.trans (next.trans three), site, fs3.trans (fs2.trans fs1),
    kept, value, marker, stack, saved, buf, high, last⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
