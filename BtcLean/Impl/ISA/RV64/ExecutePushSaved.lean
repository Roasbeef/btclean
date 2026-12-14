import BtcLean.Impl.ISA.RV64.ExecutePushObserve
import BtcLean.Impl.ISA.RV64.ExecutePayloadReturn

/-!
  # The RV64 caller state after popping a data push.

  The final removal writes the remaining depth to the engine.
  Both outcomes need the same three caller links and live inputs.

  Checked claims:
  * The pop leaves all three links and protected inputs intact.
  * Constructing ErrEvalFalse retains those links and the exact
    remaining depth, as does the reached conversion response.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}

variable {prior tokens : List Script.Token}
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
variable {out : Memory} {pk : List UInt8}

/-- The three callers retain their return links, the depth is
the number of items below the last push, and live bytes survive. -/
def PushSaved (live : Word → Prop) (m : Memory) (old vm ra : Word) (d : Nat)
    (out : Memory) : Prop :=
  ErrorLinks out (base old) ra ∧ readLE out (vm + 296) 8 = word d ∧
    Preserved live old 296 m out

private theorem samePop {a : Word} {k : Nat}
    (clear : DisjointRead (vm + 296) 8 a k) (heap : Memory) (sp : Word) (d : Nat) :
    readLE (stackPopMemory heap sp vm d) a k = readLE (falseMemory heap sp vm) a k := by
  have safe : DisjointRead (vm + 288 + 8) 8 a k := by rw [BitVec.add_assoc]; exact clear
  exact (safe.read_store _ _).trans (safe.read_store _ _).symm

/-- Removing the final pushed item preserves every return address
and input outside the frame and sets the depth to the prefix length. -/
theorem pushSaved (calls : SavedCalls heap (base old) vm ra)
    (kept : Preserved live old 296 m heap)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (free : StackClear live old) (d : Nat) :
    PushSaved live m old vm ra d (stackPopMemory heap (base old) vm d) := by
  have gap := (separate clear).1.flip.storeField 296 8 (by decide)
  have same (off : Word) (fits : off.toNat + 8 ≤ 296) :=
    samePop (a := base old + off) (k := 8) (by simpa using gap.field off.toNat 8 fits)
      heap (base old) d
  refine ⟨?_, ?_, ?_⟩
  · simp (disch := decide) only [ErrorLinks, same]
    exact popLinks calls (separate clear).1
  · simp only [stackPopMemory, poppedAt, nippedAt, BitVec.add_assoc, BitVec.reduceAdd,
      BitVec.ofNat_eq_ofNat, Scan.read_eight]
  intro a k span sep
  exact (samePop ((engine.apart span).storeField 296 8 (by decide)) _ _ _).trans
    (popKept kept engine free a k span sep)

/-- Writing ErrEvalFalse in the condition frame leaves the
engine depth, caller links and live inputs intact. -/
theorem PushSaved.stores (h : PushSaved live m old vm ra d heap)
    (clear : Clear old vm 440) (free : StackClear live old) :
    PushSaved live m old vm ra d (falseStores heap (base old + 208)) := by
  have stores := falseStores_framed heap (base old + 208)
  refine ⟨⟨(falseStores_fields _ _).1.trans h.1.1,
    (stores _ _ (DisjointRead.atOffsets _ (by decide))).trans h.1.2.1,
    (stores _ _ (DisjointRead.atOffsets _ (by decide))).trans h.1.2.2⟩, ?_, ?_⟩
  · exact (stores _ _ (((separate clear).1.storeField 208 48 (by decide)).field 296 8
      (by decide))).trans h.2.1
  intro a k alive gap
  exact (stores _ _ ((separate (free a k alive gap)).1.storeField 208 48 (by decide))).trans
    (h.2.2 a k alive gap)

/-- A runtime response that preserves the error path's live
set retains the caller links, stack depth and protected bytes. -/
theorem PushSaved.converted (h : PushSaved live m old vm ra d heap)
    (regions : RejectLive live protect old vm) (keep : Keeps protect heap out) :
    PushSaved live m old vm ra d out := by
  refine ⟨⟨(keep.read regions.condition).trans h.1.1,
    (keep.read regions.loop).trans h.1.2.1, (keep.read regions.wrapper).trans h.1.2.2⟩,
    (keep.read (regions.engine.field 296 8 (by decide))).trans h.2.1, ?_⟩
  intro a k alive gap
  exact (keep.read (regions.outside a k alive gap)).trans (h.2.2 a k alive gap)

end BtcLean.Impl.ISA.RV64.Execute
