import BtcLean.Impl.ISA.X86.EvalPubKeyStrictScan
import BtcLean.Impl.ISA.X86.EvalPubKeyStrictSecond

/-!
  # The strict DER second INTEGER

  The first field may already have signaled overflow. In all cases
  the original second payload is measured and scanned separately.

  Checked claims:
  * The second field reaches its own measured continuation with
    the first overflow bit intact.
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

/-- Both left exits lead to the same right scan. The right copy
selects its own width while retaining the earlier overflow bit. -/
theorem strictRight (pair : StrictFields body a b x y)
    (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (read : UserSpan p.readable data body.length)
    (dst : r 13 = sp) (write : UserSpan p.writable (sp + 32) 32)
    (start : r 7 = word (6 + (x + a.length))) (count : r 6 = word (y + b.length))
    (field : FieldAt m (data + word (6 + (x + a.length))) (shortContent b y))
    (zero : FieldAt m (sp + 32) (List.replicate 32 0))
    (align : 0 < b.length ∧ b.length ≤ 32 → SlotAligned (sp + 32) b.length)
    (gap : DisjointRead (sp + 32) 32 data body.length) :
    CheckedArrives p ⟨base + strictEnd true a.length, r, f, m, fs⟩ (fun t =>
      t.pc = base + strictEnd false b.length ∧ t.fsBase = fs ∧ Framed m t.mem (sp + 32) 32 ∧
      FieldAt t.mem (sp + 32) (compactField (writtenDigits b)) ∧
      t.regs 1 = strictMarker a.length ∧ t.regs 4 = r 4 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = sp ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have fit := pair.fit
  have length := pair.length
  have nz := pair.right.2.1
  have pos : r 6 ≠ 0 := by
    rw [count]
    intro eq
    have := congrArg BitVec.toNat eq
    simp [word] at this
    omega
  obtain ⟨ok, i, one, pc1, m1, fs1, words⟩ :=
    strictSecond (n := a.length) (f := f) (fs := fs) code ex pos
  obtain ⟨_, j, two, pc2, m2, fs2, out⟩ :=
    strictScan (first := false) (off := 6 + (x + a.length)) (r := i.regs)
      (f := i.flags) (fs := i.fsBase) code ex (by rw [words]; exact src) read
      (by rw [words]; exact start) (by rw [words]; exact count) field
      (by omega) (by omega) pair.right
  erw [← pc1, ← m1] at two
  have next : CheckedTrace p i j := two
  rw [words] at out
  have bytes : FieldAt m (data + word (6 + (x + a.length) + y)) b := by
    have h := (FieldAt.append.mp field).2
    rwa [List.length_replicate, BitVec.add_assoc, word, word, ← BitVec.ofNat_add] at h
  obtain ⟨_, t, three, site, fs3, kept, value, stack, _, saved, buf, high, last, marker⟩ :=
    strictSlot false b (off := 6 + (x + a.length) + y) (r := j.regs)
      (f := j.flags) (fs := j.fsBase)
      code ex (by rw [out]; exact src) (by rw [out]; rfl) (by rw [out]; rfl)
      (by rw [out]; exact dst) (read.field _ _ (by omega)) write bytes zero
      (gap.field _ _ (by omega)) align
  erw [← pc2, ← m2] at three
  rw [out] at stack saved high last marker
  exact ⟨ok, t, one.trans (next.trans three), site, fs3.trans (fs2.trans fs1),
    kept, value, marker, stack, saved, buf, high, last⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
