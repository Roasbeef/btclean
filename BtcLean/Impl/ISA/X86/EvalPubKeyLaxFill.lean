import BtcLean.Impl.ISA.X86.EvalPubKeyLaxRight
import BtcLean.Impl.ISA.X86.EvalPubKeyStrictFill

/-!
  # Both x86-64 compact slots for a lax signature

  The two INTEGER offsets come from the actual length readers.
  The first write preserves the second source and initialized slot.

  Checked claims:
  * Every valid layout reaches the measured compact or overflow
    site with each significant field in its original slot if it fits.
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

variable {sp : Word} {x y : Nat}

/-- Both slot values and the first overflow marker follow from the
original input at the measured parser entry. -/
theorem laxFill (h : FieldAt m data body) (bound : body.length ≤ 520)
    (pair : LaxFields body a b x y)
    (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (len : r 3 = word body.length) (src : r 5 = data) (read : UserSpan p.readable data body.length)
    (dst : r 13 = sp) (write : UserSpan p.writable sp 64)
    (lo : 0 < a.length ∧ a.length ≤ 32 → SlotAligned sp a.length)
    (hi : 0 < b.length ∧ b.length ≤ 32 → SlotAligned (sp + 32) b.length)
    (zero : FieldAt m sp zero) (gap : DisjointRead sp 64 data body.length) :
    CheckedArrives p ⟨base + 83, r, f, m, fs⟩ (fun t =>
      LaxSite base a.length b t.pc ∧ t.fsBase = fs ∧ Framed m t.mem sp 64 ∧
      FieldAt t.mem sp (compactField (writtenDigits a) ++ compactField (writtenDigits b)) ∧
      t.regs 1 = strictMarker a.length ∧ t.regs 4 = r 4 ∧ t.regs 12 = r 12 ∧
      t.regs 13 = sp ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  obtain ⟨ok, s, enter, sm, sf, site, save, l, rgt⟩ :=
    pairedHeaders (f := f) (fs := fs) code ex src len read h bound pair
  obtain ⟨i1, fits1, field1, pos1, size1⟩ := l
  obtain ⟨i2, fits2, field2, pos2, size2⟩ := rgt
  have end2 := fits2
  simp only [shortContent, List.length_append, List.length_replicate] at fits1 fits2 size1 size2
  obtain ⟨_, i, firstScan, pc1, m1, fs1, regs⟩ :=
    laxFirst (f := s.flags) (fs := fs) code ex (save.2.1.trans src) read
      pos1 size1 field1 (by omega) bound pair.left
  rw [← site, ← sm, ← sf] at firstScan
  have one := enter.trans firstScan
  obtain ⟨s4, s5, s12, s13, s14, s15⟩ := save
  have field : FieldAt m (data + word (i1 + x)) a := by
    have bytes := (FieldAt.append.mp field1).2
    rwa [List.length_replicate, BitVec.add_assoc, word, word, ← BitVec.ofNat_add] at bytes
  have low : DisjointRead sp 32 data body.length := by
    simpa using gap.storeField 0 32 (by decide)
  change FieldAt m sp (List.replicate 32 0 ++ List.replicate 32 0) at zero
  obtain ⟨first, second⟩ := FieldAt.append.mp zero
  rw [List.length_replicate] at second
  have frame : UserSpan p.writable sp 32 := by simpa using write.field 0 32 (by decide)
  obtain ⟨_, j, two, pc2, fs2, kept, value, y4, dataAt, y12, y13, y14, y15, args⟩ :=
    strictSlot true a (off := i1 + x) (r := i.regs) (f := i.flags) (fs := i.fsBase)
      code ex (by rw [regs]; exact s5.trans src) (by rw [regs]; rfl) (by rw [regs]; rfl)
      (by rw [regs]; exact s13.trans dst)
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
  rw [regs] at args y4 y12 y14 y15
  obtain ⟨_, t, three, finalSite, fs3, same, result, marker, stack, saved, buf, last, top⟩ :=
    laxRight (a := a) (off := i2) (y := y) (f := j.flags) (fs := j.fsBase)
      pair.right bound (by omega) code' ex dataAt read y13
      (write.field 32 32 (by decide)) (args.2.trans pos2) (args.1.trans size2)
      (fun k hk => (kept.byte (low.field _ _ end2) hk).trans
        (field2 k hk))
      (fun k hk => (kept.byte high (by rw [List.length_replicate] at hk; exact hk)).trans
        (second k hk))
      hi (gap.storeField 32 32 (by decide))
  erw [← pc2] at three
  refine ⟨ok, t, one.trans (next.trans three), finalSite, fs3.trans (fs2.trans fs1),
    ?_, ?_, marker, stack.trans (y4.trans s4), saved.trans (y12.trans s12), buf,
    last.trans (y14.trans s14), top.trans (y15.trans s15)⟩
  · intro ptr n outside
    have localGap : DisjointRead sp 32 ptr n := by simpa using outside.storeField 0 32 (by decide)
    exact (same ptr n (outside.storeField 32 32 (by decide))).trans (kept ptr n localGap)
  apply FieldAt.append.mpr
  have size := written_width a
  rw [size]
  exact ⟨fun k hk => (same.byte clear (hk.trans_eq size)).trans (value k hk), result⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
