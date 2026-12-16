import BtcLean.Impl.ISA.X86.EvalPubKeyShortStep

/-!
  # The complete aligned remainder of an x86-64 INTEGER copy

  Induction on the remaining words advances the measured cursor
  and the prefix of the compact field together. Each read sees the
  original signature at the same significant offset.

  Checked claims:
  * Every checked iteration extends the prefix by eight bytes.
    The exit supplies the complete compact field and saved registers.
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

variable {p : Permissions} {m heap : Memory} {f : Flags} {old r : Nat → Word}
  {base src dst fs : Word} {first : Bool} {d i k : Nat} {a : List UInt8}

/-- The cursor and covered prefix advance through all remaining words.
The loop exits with the entire right-aligned field and its frame. -/
theorem SlotLoop.run
    (h : SlotLoop first old (src + word d) (dst + word (32 - a.length) + word d)
      (a.length - d) i r)
    (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (source : FieldAt m src a) (gap : DisjointRead dst 32 src a.length)
    (read : UserSpan p.readable src a.length) (write : UserSpan p.writable dst 32)
    (covered : PartialField m heap dst a (d + i)) (bound : a.length - d ≤ 24)
    (pending : d + i + 8 * k = a.length) :
    CheckedArrives p ⟨base + slotAt first (a.length - d) i, r, f, heap, fs⟩ (fun t =>
      t.pc = base + slotEnd first ∧ t.fsBase = fs ∧ Framed m t.mem dst 32 ∧
      FieldAt t.mem dst (compactField a) ∧
      t.regs 4 = old 4 ∧ t.regs 5 = old 5 ∧ t.regs 12 = old 12 ∧
      t.regs 13 = old 13 ∧ t.regs 14 = old 14 ∧ t.regs 15 = old 15 ∧
      (if first then t.regs 6 = old 6 ∧ t.regs 7 = old 7 else t.regs 1 = old 1)) := by
  induction k generalizing heap f r i with
  | zero =>
    have eq : d + i = a.length := by omega
    rw [eq] at covered
    rw [slotAt, ite_eq_right (by omega)]
    obtain ⟨s, b, c, e, g, l⟩ := h.kept
    refine ⟨?_, _, .refl, rfl, rfl, covered.frame, covered.complete, s, b, c, e, g, l, h.args⟩
    cases first
    · exact (ex.2 848 (by decide +kernel)).1
    exact (ex.2 750 (by decide +kernel)).1
  | succ k ih =>
    have hi := covered.fits
    have next : i + 8 ≤ a.length - d := by omega
    have code' := covered.frame.mapped (Payload.textAway write ex) code
    obtain ⟨ok, t, path, pc, thread, mem, cursor⟩ :=
      h.step (f := f) (fs := fs) code' ex bound next
        (by rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
            exact read.field (d + i) 8 (by omega))
        (by simp only [BitVec.add_assoc, word, ← BitVec.ofNat_add]
            exact write.field _ 8 (by omega))
    have grown : PartialField m t.mem dst a (d + (i + 8)) := by
      rw [mem]
      have extend := covered.store (off := d + i) (n := d + (i + 8)) (width := 8)
        source gap (by decide) (by omega) (by omega)
      simpa only [BitVec.add_assoc, word, ← BitVec.ofNat_add, Nat.add_assoc] using extend
    obtain ⟨_, u, rest, post⟩ := ih (f := t.flags) cursor grown (by omega)
    rw [← pc, ← thread] at rest
    exact ⟨ok, u, path.trans rest, post⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
