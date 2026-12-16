import BtcLean.Impl.ISA.X86.EvalPubKeyLaxFirst

/-!
  # The second INTEGER of any valid lax encoding

  Both exits from the left scan retain the overflow marker. The
  second field can be absent, wholly padded, significant or oversized.

  Checked claims:
  * The right slot contains the measured significant digits or
    the initialized zeros, with the first marker and caller intact.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (natOfBytes)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base fs data : Word} {first : Bool} {a b body : List UInt8}
  {off total z : Nat}

open BtcLean.Impl.ISA.Scan (Framed)

variable {sp : Word} {y : Nat}

/-- An empty right field bypasses the final copy. Otherwise the usual
width decision is reached after scanning the significant part. -/
def LaxSite (base : Word) (n : Nat) (b : List UInt8) (pc : Word) : Prop :=
  pc = base + strictEnd false b.length ∨
    b = [] ∧ pc = base + (if n ≤ 32 then 761 else 367)

/-- The checked right control path preserves the earlier marker and
establishes the corresponding slot or the initialized empty slot. -/
theorem laxRight (head : b.head? ≠ some 0) (fit : total ≤ 520)
    (length : off + y + b.length ≤ total)
    (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (read : UserSpan p.readable data total)
    (dst : r 13 = sp) (write : UserSpan p.writable (sp + 32) 32)
    (start : r 7 = word off) (count : r 6 = word (y + b.length))
    (field : FieldAt m (data + word off) (shortContent b y))
    (zero : FieldAt m (sp + 32) (List.replicate 32 0))
    (align : 0 < b.length ∧ b.length ≤ 32 → SlotAligned (sp + 32) b.length)
    (gap : DisjointRead (sp + 32) 32 data total) :
    CheckedArrives p ⟨base + strictEnd true a.length, r, f, m, fs⟩ (fun t =>
      LaxSite base a.length b t.pc ∧ t.fsBase = fs ∧ Framed m t.mem (sp + 32) 32 ∧
      FieldAt t.mem (sp + 32) (compactField (writtenDigits b)) ∧
      t.regs 1 = strictMarker a.length ∧ t.regs 4 = r 4 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = sp ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  by_cases empty : y + b.length = 0
  · have none : b = [] := List.length_eq_zero_iff.mp (by omega)
    obtain ⟨ok, t, run, site, same, thread, words⟩ :=
      secondEmpty (r := r) (n := a.length) (f := f) (fs := fs) code ex (by rw [count, empty]; rfl)
    refine ⟨ok, t, run, .inr ⟨none, site⟩, thread, ?_, ?_, ?_⟩
    · rw [same]; exact fun _ _ _ => rfl
    · rw [same, none]; exact zero
    rw [words]
    exact ⟨rfl, rfl, rfl, dst, rfl, rfl⟩
  have pos : r 6 ≠ 0 := by
    rw [count]
    intro eq
    have := congrArg BitVec.toNat eq
    simp [word] at this
    omega
  obtain ⟨ok, i, one, pc1, m1, fs1, words⟩ :=
    strictSecond (n := a.length) (f := f) (fs := fs) code ex pos
  obtain ⟨_, j, two, pc2, m2, fs2, out⟩ :=
    laxScan (first := false) (off := off) (r := i.regs)
      (f := i.flags) (fs := i.fsBase) code ex (by rw [words]; exact src) read
      (by rw [words]; exact start) (by rw [words]; exact count) field
      length fit (by omega) head
  erw [← pc1, ← m1] at two
  have next : CheckedTrace p i j := two
  rw [words] at out
  have bytes : FieldAt m (data + word (off + y)) b := by
    have h := (FieldAt.append.mp field).2
    rwa [List.length_replicate, BitVec.add_assoc, word, word, ← BitVec.ofNat_add] at h
  obtain ⟨_, t, three, site, fs3, kept, value, stack, _, saved, buf, high, last, marker⟩ :=
    strictSlot false b (off := off + y) (r := j.regs)
      (f := j.flags) (fs := j.fsBase)
      code ex (by rw [out]; exact src) (by rw [out]; rfl) (by rw [out]; rfl)
      (by rw [out]; exact dst) (read.field _ _ (by omega)) write bytes zero
      (gap.field _ _ (by omega)) align
  erw [← pc2, ← m2] at three
  rw [out] at stack saved high last marker
  exact ⟨ok, t, one.trans (next.trans three), .inl site, fs3.trans (fs2.trans fs1),
    kept, value, marker, stack, saved, buf, high, last⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
