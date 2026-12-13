import BtcLean.Impl.ISA.RV64.EnabledPush
import BtcLean.Impl.ISA.LiveCursor

/-!
  # RV64 push entry conditions

  Checked claims:
  * A finite execution from the width branch extends to the linked
    entry with exactly the same allowed calls.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView Stopped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 8192

/-- The caller protects the bytes it will need after the return and
the saved words that the tokenizer still needs to read. -/
structure PushFrame (guard : Word → Prop) (sp tok data : Word) (size : Nat) : Prop where
  /-- The script and both tables survive the reservation. -/
  input : ProtectedInput guard tok data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase size
  /-- The linked tokenizer body stays executable. -/
  image : Span guard btcdRV64NextBase btcdRV64Next.size
  /-- The enabled flag stays readable. -/
  flag : Span guard btcdRV64Barrier 4
  /-- The tokenizer's saved link is intact. -/
  back : Span guard (frame sp) 8

/-- At a complete push, provision the two barrier sites for the actual
heap after the entry spills, ordinal increment and cursor update. -/
def PushBarrier (respond : State → Option State) (guard : Word → Prop)
    (r : Nat → Word) (m : Memory) (prefixed : Bool)
    (op : UInt8) (start n cap : Nat) : Prop :=
  let ptr := record btcdRV64OpcodesBase op
  let saved := store64 (advanced r m) (frame (r 2) + 112) (r 10)
  let heap := storeLE 4 saved (r 10 + 28) (word (start + n))
  Pair.Two respond guard prefixed heap (frame (r 2)) (r 27) (r 10) ptr n (cap - start)

/-- A proof from the selected width extends to the entry. Only the
continuation can take a step through an admitted helper call. -/
theorem run_of_width {call : State → State → Prop}
    (r : Nat → Word) (m : Memory) (data : Word)
    (bytes : List UInt8) (pos : Nat) (lt : pos < bytes.length) (fit : bytes.length < 2 ^ 64)
    (post : State → Prop)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (code : Apart (frame (r 2)) btcdRV64NextBase btcdRV64Next.size)
    (obj : Apart (frame (r 2)) (r 10) 88)
    (view : ScriptView m (r 10) data bytes pos)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (spill : OutsideTables (frame (r 2)) 8 data bytes.length
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (safe : OutsideTables (r 10) 88 data bytes.length
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (text : DisjointRead (r 10) 88 btcdRV64NextBase btcdRV64Next.size)
    (active : ¬Stopped m (r 10))
    (cont : ∀ (cur : Nat → Word) (t : State), cur 2 = frame (r 2) → cur 10 = r 10 →
      cur 27 = r 27 → AtWidth cur (advanced r m) data pos bytes.length bytes[pos] t →
      Run call t post) :
    Run call ⟨btcdRV64NextBase, r, m⟩ post := by
  suffices Arrives ⟨btcdRV64NextBase, r, m⟩ (fun t => Run call t post) by
    obtain ⟨t, path, result⟩ := this
    exact WithCalls.prepend (Through.native path) result
  apply arrives_of_lookup r m _ mapped stack code obj (fun h => (active h).elim)
  intro _ cur sp receiver g
  have entry : Text.Mapped btcdRV64NextBase btcdRV64Next (advanced r m) :=
    mapped_store text (by decide) (mapped.afterStore 8 (r 1) code)
  have vals : ScriptView (advanced r m) (cur 10) data bytes pos ∧
      LiveTables (advanced r m) btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase := by
    rw [receiver]
    exact after_advance view live obj spill safe _ _
  obtain ⟨t, path, width⟩ := lookup_selects_width cur _ data bytes pos lt fit entry vals.1 vals.2
  exact ⟨t, path, cont cur t sp receiver g width⟩

end BtcLean.Impl.ISA.RV64.Next
