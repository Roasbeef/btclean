import BtcLean.Impl.ISA.X86.EvalPubKeyShortEnd
import BtcLean.Impl.ISA.X86.EvalPubKeyShortRun

/-!
  # A compact INTEGER copy at the measured parser sites

  The two field copies use different registers but the same
  right-aligned slot layout. Their common result includes all
  frame and register facts needed for the next block.

  Checked claims:
  * A completed aligned loop fills one slot without changing the
    remaining signature bytes.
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

variable {p : Permissions} {m : Memory} {f : Flags} {old r : Nat → Word}
  {base src dst fs : Word} {first : Bool} {a : List UInt8}

/-- The first field begins at the stack pointer and the second follows it. -/
def slotBase (first : Bool) (sp : Word) : Word := if first then sp else sp + 32

/-- A checked field copy uses the measured source range and the
initializer's zero bytes. Its only writes are inside this one slot. -/
def CopiesSlot (first : Bool) (a : List UInt8) : Prop :=
  ∀ {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
    {base sp fs data : Word} {off : Nat},
    Mapped base coreAMD64ParseDerLax m →
    UserSpan p.executable base coreAMD64ParseDerLax.size →
    r 5 = data → r (scanStart first) = word off → r (scanCount first) = word a.length →
    r 13 = sp → UserSpan p.readable (data + word off) a.length →
    UserSpan p.writable (slotBase first sp) 32 →
    FieldAt m (data + word off) a →
    FieldAt m (slotBase first sp) (List.replicate 32 0) →
    DisjointRead (slotBase first sp) 32 (data + word off) a.length →
    SlotAligned (slotBase first sp) a.length →
    CheckedArrives p ⟨base + copySite first, r, f, m, fs⟩ (fun t =>
      t.pc = base + slotEnd first ∧ t.fsBase = fs ∧
      Framed m t.mem (slotBase first sp) 32 ∧ FieldAt t.mem (slotBase first sp) (compactField a) ∧
      t.regs 4 = r 4 ∧ t.regs 5 = data ∧ t.regs 12 = r 12 ∧
      t.regs 13 = sp ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15 ∧
      (if first then t.regs 6 = r 6 ∧ t.regs 7 = r 7 else t.regs 1 = r 1))

/-- The aligned cursor starts with both outer stores already accounted for.
The measured width determines the exact number of remaining iterations. -/
theorem SlotLoop.finish
    (h : SlotLoop first old (src + word (firstWidth a.length))
      (dst + word (32 - a.length) + word (firstWidth a.length))
      (a.length - firstWidth a.length) 0 r)
    (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (read : UserSpan p.readable src a.length) (write : UserSpan p.writable dst 32)
    (source : FieldAt m src a) (zero : FieldAt m dst (List.replicate 32 0))
    (gap : DisjointRead dst 32 src a.length) (lo : 8 ≤ a.length) (hi : a.length ≤ 32) :
    CheckedArrives p ⟨base + slotAt first (a.length - firstWidth a.length) 0, r, f,
      outerWords m src dst a.length, fs⟩ (fun t =>
      t.pc = base + slotEnd first ∧ t.fsBase = fs ∧ Framed m t.mem dst 32 ∧
      FieldAt t.mem dst (compactField a) ∧
      t.regs 4 = old 4 ∧ t.regs 5 = old 5 ∧ t.regs 12 = old 12 ∧
      t.regs 13 = old 13 ∧ t.regs 14 = old 14 ∧ t.regs 15 = old 15 ∧
      (if first then t.regs 6 = old 6 ∧ t.regs 7 = old 7 else t.regs 1 = old 1)) := by
  have words := wordCounts lo hi
  apply h.run (k := (a.length - 1) / 8) code ex source gap read write
  · rw [Nat.add_zero]
    exact outerWords_prefix source zero gap lo hi
  · omega
  unfold firstWidth
  omega

end BtcLean.Impl.ISA.X86.Eval.PubKey
