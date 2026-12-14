import BtcLean.Impl.ISA.RV64.ExecuteHashPath
import BtcLean.Impl.ISA.RV64.ExecuteDupBefore

/-!
  # RV64 storage at the hash call

  The handler has not run. The two frames lie below Step's
  own link except for two argument spills with known offsets.
  The only write outside the frames increments the operation count.

  Checked claims:
  * The saved links, main stack slots and live inputs are unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index value : Word} {step u w : State}


open BtcLean.Impl.ISA.Core.Heap (Preserved)

/-- All five saved caller words survive the operation count and
the argument spills, including the Step link at offset 176. -/
theorem hashMemory_saved (clear : DisjointRead (sp + 176) 296 vm 440)
    (calls : SavedCalls m (sp + 176) vm ra) (count : Nat) :
    SavedCalls (hashMemory m sp vm count) (sp + 176) vm ra := by
  have keep (off : Word)
      (used : off = 0 ∨ off = 256 ∨ off = 264 ∨ off = 280 ∨ off = 288) :
      readLE (hashMemory m sp vm count) (sp + 176 + off) 8 =
        readLE m (sp + 176 + off) 8 := by
    have fits : off.toNat + 8 ≤ 296 := by rcases used with rfl | rfl | rfl | rfl | rfl <;> decide
    have eng : DisjointRead vm 440 (sp + 176 + off) 8 := by
      simpa using clear.flip.field off.toNat 8 fits
    have frame : DisjointRead sp 136 (sp + 176 + off) 8 := by
      simpa using (show DisjointRead sp 136 (sp + 176) 296 from by
        simpa using (show DisjointRead (sp + 0) 136 (sp + 176) 296 from
          DisjointRead.atOffsets sp (by decide))).field off.toNat 8 fits
    refine (dispatchStores_framed _ _ _ _ _ _ frame).trans ?_
    unfold dupCharged
    refine ((eng.storeField 376 8 (by decide)).read_store _ _).trans ?_
    rcases used with rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [opcodeStores, BitVec.add_assoc, BitVec.reduceAdd,
        BitVec.ofNat_eq_ofNat, DisjointRead.read_field]
  simp (disch := decide) only [SavedCalls, keep]
  exact calls

/-- The handler receives the same allocated slots, including all
the headers in use before the token was read. -/
theorem hashMemory_slots (h : PushStack p sp vm main d n) (m : Memory) (count : Nat) :
    PriorSlots main n m (hashMemory m sp vm count) := by
  intro i hi off fits
  have slot {a : Word} {k : Nat} (gap : DisjointRead a k main (24 * n)) :
      DisjointRead a k (StackPush.slot main i + off) 8 := by
    simpa [StackPush.slot, word] using
      (gap.field (24 * i) 24 (by omega)).field off.toNat 8 fits
  exact hashMemory_read (slot h.separate) (slot (h.away.storeField 376 8 (by decide))) m count

/-- Dispatch does not change the caller's live bytes outside
the constructor frame. -/
theorem hashMemory_live (kept : Preserved live old 296 m heap)
    (engine : Allocated p live old vm 440)
    (free : StackClear live old) (frame : DispatchStack p live old vm main) (count : Nat) :
    Preserved live old 296 m (hashMemory heap (dispatchBase old) vm count) := by
  intro a k span away
  have spill := pushApart (frame.outside a k span away) (free a k span away)
  exact (hashMemory_read spill ((engine.apart span).storeField 376 8 (by decide))
    heap count).trans (kept a k span away)

end BtcLean.Impl.ISA.RV64.Execute
