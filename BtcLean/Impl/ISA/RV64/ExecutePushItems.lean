import BtcLean.Impl.ISA.RV64.ExecutePushItem

/-!
  # All stack slots for an RV64 data push sequence.

  The slot number counts tokens. The script offset sums their
  encoded widths, including every length field and payload.

  Checked claims:
  * Preserving prior slots and input bytes preserves all pushed items.
  * The first push initializes the list and later pushes extend it.
  * The final item occupies the slot immediately after its prefix.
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

/-- Every pushed token has its original slice header and payload
at the corresponding main stack slot, in execution order. -/
def PushItems (p : Permissions) (live : Word → Prop) (m : Memory) (old main data : Word)
    (cap : Nat) (tokens : List Script.Token) (out : Memory) : Prop :=
  ∀ i (hi : i < tokens.length), PushItem p live m old main data i
    ((tokens.take i).map Script.Token.byteSize).sum cap tokens[i] out

/-- The entire represented prefix survives a step preserving its
slot words and the original backing bytes. -/
theorem PushItems.keep {out : Memory}
    (items : PushItems p live m old main data n prior heap)
    (prev : PriorSlots main prior.length heap out) (kept : Preserved live old 296 m out) :
    PushItems p live m old main data n prior out :=
  fun i hi => (items i hi).keep prev hi kept

/-- The first push establishes the representation of a singleton. -/
theorem PushItem.singleton (item : PushItem p live m old main data 0 0 n token heap) :
    PushItems p live m old main data n [token] heap := by
  intro i hi
  obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
  exact item

/-- A new slot at the next index and byte offset extends the
representation by exactly one item. -/
theorem PushItems.append (items : PushItems p live m old main data n prior heap)
    (item : PushItem p live m old main data prior.length (prior.map Script.Token.byteSize).sum
      n token heap) :
    PushItems p live m old main data n (prior ++ [token]) heap := by
  intro i hi
  by_cases lt : i < prior.length
  · rw [List.getElem_append_left lt, List.take_append_of_le_length lt.le]
    exact items i lt
  rw [List.length_append, List.length_singleton] at hi
  obtain rfl : i = prior.length := by omega
  simpa using item

/-- The last item occupies the slot immediately after its prefix. -/
theorem PushItems.top (items : PushItems p live m old main data n (prior ++ [token]) heap) :
    PushItem p live m old main data prior.length (prior.map Script.Token.byteSize).sum
      n token heap := by
  simpa using items prior.length (by simp)

end BtcLean.Impl.ISA.RV64.Execute
