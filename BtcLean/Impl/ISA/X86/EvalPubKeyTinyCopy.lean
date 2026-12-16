import BtcLean.Impl.ISA.X86.EvalPubKeyTinyFour
import BtcLean.Impl.ISA.X86.EvalPubKeyTinyByte
import BtcLean.Impl.ISA.X86.EvalPubKeyShortWide

/-!
  # Complete copies for both compact DER slots

  The actual length determines the copy. Wide fields use the
  aligned loop and smaller fields use the byte and word stores.

  Checked claims:
  * Every length from one through 32 fills its complete slot and
    preserves the next parser operands.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {a : List UInt8} {first : Bool}

/-- A one-to-seven-byte significant INTEGER reaches the next parser
block with the entire independent compact field in its slot. -/
theorem CopiesSlot.narrow (lo : 0 < a.length) (hi : a.length < 8) : CopiesSlot first a := by
  intro p m f r base sp fs data off code ex src start count dst read write source zero gap _
  obtain ⟨ok, x, one, pc, mem, thread, args, s4, s5, s12, s13, s14, s15, xargs⟩ :=
    narrowStart (f := f) (fs := fs) code ex src start count dst lo hi
  have wr := write.field (32 - a.length) a.length (by omega)
  suffices ∃ heap,
      PartialField m heap (slotBase first sp) a a.length ∧
      CheckedArrives p ⟨base + narrowAt first a.length, x.regs, x.flags, m, x.fsBase⟩
        (fun t => t.pc = base + slotEnd first ∧ t.mem = heap ∧ t.fsBase = x.fsBase ∧
          NarrowKept first x.regs t.regs) by
    obtain ⟨heap, fill, _, y, two, last, equal, fs', y4, y5, y12, y13, y14, y15, yargs⟩ := this
    erw [← pc, ← mem] at two
    subst heap
    refine ⟨ok, y, one.trans two, last, fs'.trans thread, fill.frame, fill.complete,
      y4.trans s4, y5.trans (s5.trans src), y12.trans s12, y13.trans (s13.trans dst),
      y14.trans s14, y15.trans s15, ?_⟩
    cases first
    · exact Eq.trans yargs xargs
    exact And.intro (Eq.trans yargs.1 xargs.1) (Eq.trans yargs.2 xargs.2)
  by_cases four : 4 ≤ a.length
  · exact ⟨_, tinyWords_fill source zero gap four hi, fourCopy code ex args read wr four hi⟩
  exact ⟨_, tinyBytes_fill source zero gap lo (by omega), byteCopy code ex args read wr lo
    (by omega)⟩

/-- Every nonempty significant INTEGER that fits in one compact slot
uses one of the checked copies for its corresponding site. -/
theorem CopiesSlot.all (first : Bool) (size : 0 < a.length ∧ a.length ≤ 32) :
    CopiesSlot first a := by
  by_cases large : 8 ≤ a.length
  · cases first
    · exact CopiesSlot.largeRight large size.2
    exact CopiesSlot.largeLeft large size.2
  exact CopiesSlot.narrow size.1 (by omega)

end BtcLean.Impl.ISA.X86.Eval.PubKey
