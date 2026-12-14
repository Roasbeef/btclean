import BtcLean.Impl.ISA.X86.ExecutePushItem
import BtcLean.Impl.ISA.Spend.PushSequence

/-!
  # The x86-64 stack of a data-push sequence

  Slot order is execution order. The index in this list gives the
  stack slot. Summing the preceding encoded widths gives the byte
  position, including every length field.

  Checked claims:
  * Adding the next item extends the representation by one slot.
  * Preserving the script and prefix preserves every represented item.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old pair script len sigCap capacity main alt ra : Word}
  {respond : State → Option State}

variable {bp index : Word} {w : State} {d slots : Nat}

variable {tokens prior more : List Script.Token}

/-- The first byte after a prefix is at the sum of its token widths. -/
def pushWidth (tokens : List Script.Token) : Nat := (tokens.map Script.Token.byteSize).sum

/-- Appending a token advances the byte cursor by its entire encoding. -/
theorem pushWidth_append (tokens : List Script.Token) (token : Script.Token) :
    pushWidth (tokens ++ [token]) = pushWidth tokens + token.byteSize := by
  simp [pushWidth]

/-- The slot for each token contains the exact slice at the sum of
all preceding token widths. -/
def PushItems (p : Permissions) (out : Memory) (main data : Word) (size cap : Nat)
    (tokens : List Script.Token) : Prop :=
  ∀ i (hi : i < tokens.length),
    PushItem p out main data size (pushWidth (tokens.take i)) cap i tokens[i]

variable {size : Nat} {heap : Memory}

/-- Appending the next item at the current depth represents the
old execution prefix followed by this token. -/
theorem PushItems.append
    (items : PushItems p out main data size cap tokens)
    (item : PushItem p out main data size (pushWidth tokens) cap tokens.length token) :
    PushItems p out main data size cap (tokens ++ [token]) := by
  intro i hi
  by_cases earlier : i < tokens.length
  · rw [List.getElem_append_left earlier, List.take_append_of_le_length earlier.le]
    exact items i earlier
  have last : i = tokens.length := by simp at hi; omega
  subst i
  simpa using item

/-- A checked action retaining the stack prefix and live script
also retains every slice in that prefix. -/
theorem PushItems.keep
    (items : PushItems p out main data bytes.length capacity.toNat tokens)
    (ctx : ParseInput p live m old g data capacity bytes)
    (before : Preserved live old 296 m out) (after : Preserved live old 296 m heap)
    (same : ∀ off n : Nat, off + n ≤ 24 * tokens.length →
      readLE heap (main + word off) n = readLE out (main + word off) n) :
    PushItems p heap main data bytes.length capacity.toNat tokens := by
  intro i hi
  exact (items i hi).keep ctx before after fun off n fits => same off n (by omega)

end BtcLean.Impl.ISA.X86.Execute
