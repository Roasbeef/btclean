import BtcLean.Impl.ISA.X86.EvalPubKeyStrictHeaders
import BtcLean.Impl.ISA.X86.EvalPubKeyStrictRight

/-!
  # Strict DER through the final width decision

  The two significant fields are scanned separately. A fitting
  field fills its right-aligned slot and a wider field defers the
  pair reset to the next block.

  Checked claims:
  * The right scan preserves the first field and reports both
    width decisions to the following checked caller.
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

/-- Both slots have exactly 32 bytes after the measured branches,
including a skipped copy on an oversized field. -/
theorem written_width (a : List UInt8) : (compactField (writtenDigits a)).length = 32 := by
  apply compactField_length
  unfold writtenDigits
  split
  · assumption
  decide

/-- Both measured strict payloads reach the final width decision.
The first overflow bit, second continuation and bytes in the
two initialized slots describe the exact reached state. -/
theorem ShortInput.strictFill (h : ShortInput m data a b x y)
    (pair : StrictFields body a b x y)
    (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (len : r 3 = word body.length) (src : r 5 = data) (read : UserSpan p.readable data body.length)
    (dst : r 13 = sp) (write : UserSpan p.writable sp 64)
    (lo : 0 < a.length ∧ a.length ≤ 32 → SlotAligned sp a.length)
    (hi : 0 < b.length ∧ b.length ≤ 32 → SlotAligned (sp + 32) b.length)
    (zero : FieldAt m sp zero) (gap : DisjointRead sp 64 data body.length) :
    CheckedArrives p ⟨base + 83, r, f, m, fs⟩ (fun t =>
      t.pc = base + strictEnd false b.length ∧ t.fsBase = fs ∧ Framed m t.mem sp 64 ∧
      FieldAt t.mem sp (compactField (writtenDigits a) ++ compactField (writtenDigits b)) ∧
      t.regs 1 = strictMarker a.length ∧ t.regs 4 = r 4 ∧ t.regs 12 = r 12 ∧
      t.regs 13 = sp ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have length := pair.length
  obtain ⟨ok, i, one, pc1, m1, fs1, start, count, x4, source, n, off, x12, x13, x14, x15⟩ :=
    h.strictHeaders (f := f) (fs := fs) pair code ex len src read
  have field : FieldAt m (data + word (4 + x)) a := by
    have bytes := (FieldAt.append.mp h.left).2
    rw [List.length_replicate, BitVec.add_assoc, show (4 : Word) = word 4 from rfl,
      word, word, ← BitVec.ofNat_add] at bytes
    exact bytes
  have low : DisjointRead sp 32 data body.length := by
    simpa using gap.storeField 0 32 (by decide)
  change FieldAt m sp (List.replicate 32 0 ++ List.replicate 32 0) at zero
  obtain ⟨first, second⟩ := FieldAt.append.mp zero
  rw [List.length_replicate] at second
  have frame : UserSpan p.writable sp 32 := by simpa using write.field 0 32 (by decide)
  obtain ⟨_, j, two, pc2, fs2, kept, value, y4, dataAt, y12, y13, y14, y15, args⟩ :=
    strictSlot true a (f := i.flags) (fs := i.fsBase) code ex source start count
      (x13.trans dst)
      (read.field _ _ (by omega)) frame field first (low.field _ _ (by omega)) lo
  erw [← pc1, ← m1] at two
  have next : CheckedTrace p i j := two
  have code' := kept.mapped (Payload.textAway frame ex) code
  have high : DisjointRead sp 32 (sp + 32) 32 := by
    simpa using DisjointRead.atOffsets sp (dst := 0) (src := 32)
      (width := 32) (count := 32) (by decide)
  have clear : DisjointRead (sp + 32) 32 sp 32 := by
    simpa using DisjointRead.atOffsets sp (dst := 32) (src := 0)
      (width := 32) (count := 32) (by decide)
  obtain ⟨_, t, three, site, fs3, same, result, marker, stack, saved, buf, last, top⟩ :=
    strictRight (f := j.flags) (fs := j.fsBase) pair code' ex dataAt read y13
      (write.field 32 32 (by decide)) (args.2.trans off) (args.1.trans n)
      (fun k hk => (kept.byte (low.field _ _ (by simp [shortContent, length])) hk).trans
        (h.right k hk))
      (fun k hk => (kept.byte high (by rw [List.length_replicate] at hk; exact hk)).trans
        (second k hk))
      hi (gap.storeField 32 32 (by decide))
  erw [← pc2] at three
  refine ⟨ok, t, one.trans (next.trans three), site, fs3.trans (fs2.trans fs1),
    ?_, ?_, marker, stack.trans (y4.trans x4), saved.trans (y12.trans x12), buf,
    last.trans (y14.trans x14), top.trans (y15.trans x15)⟩
  · intro ptr n outside
    have localGap : DisjointRead sp 32 ptr n := by simpa using outside.storeField 0 32 (by decide)
    exact (same ptr n (outside.storeField 32 32 (by decide))).trans (kept ptr n localGap)
  apply FieldAt.append.mpr
  have size := written_width a
  rw [size]
  exact ⟨fun k hk => (same.byte clear (hk.trans_eq size)).trans (value k hk), result⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
