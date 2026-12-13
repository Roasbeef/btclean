import BtcLean.Impl.ISA.X86.EnabledPush
import BtcLean.Impl.ISA.LiveCursor

/-!
  # x86-64 push entry conditions

  Checked claims:
  * A finite execution from the width branch extends to the linked
    entry with exactly the same allowed calls.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE store64 readLE readByte Apart DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.Btcd.RiscV.OpcodeTable (width)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView Stopped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 8192

/-- The caller protects the bytes it will need after the return and
the saved words that the tokenizer still needs to read. -/
structure PushFrame (guard : Word → Prop) (sp tok data : Word) (size : Nat) : Prop where
  /-- The script and both tables survive the reservation. -/
  input : ProtectedInput guard tok data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase size
  /-- The linked tokenizer body stays executable. -/
  image : Span guard btcdAMD64NextBase btcdAMD64Next.size
  /-- The enabled flag stays readable. -/
  flag : Span guard btcdAMD64Barrier 4
  /-- The tokenizer's saved base pointer is intact. -/
  back : Span guard (sp - 8) 8
  /-- The caller's return address is intact. -/
  link : Span guard sp 8
  /-- The prefixed path reloads the record here after a reservation. -/
  record : Span guard (frame sp + 72) 8

/-- At a complete push, provision the two barrier sites for the actual
heap after the entry spills, ordinal increment and cursor update. -/
def PushBarrier (respond : State → Option State) (guard : Word → Prop)
    (r : Nat → Word) (m : Memory) (fs : Word) (prefixed : Bool)
    (op : UInt8) (start n cap : Nat) : Prop :=
  let ptr := record btcdAMD64OpcodesBase op
  let saved := store64 (advanced r m) (frame (r 4) + 120) (r 0)
  let saved := if prefixed then store64 saved (frame (r 4) + 72) ptr else saved
  let heap := storeLE 4 saved (r 0 + 28) (word (start + n))
  Pair.Two respond guard prefixed heap (frame (r 4)) (r 14) fs (r 0) ptr n (cap - start)

/-- A proof from the selected width extends to the entry. Only the
continuation can take a step through an admitted helper call. -/
theorem run_of_width {call : State → State → Prop}
    (r : Nat → Word) (f : Flags) (m : Memory) (fs data : Word)
    (bytes : List UInt8) (pos : Nat) (lt : pos < bytes.length) (fit : bytes.length < 2 ^ 64)
    (post : State → Prop)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (stack : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat)
    (code : Apart (r 4 - 8) btcdAMD64NextBase btcdAMD64Next.size)
    (obj : Apart (r 4 - 8) (r 0) 88)
    (view : ScriptView m (r 0) data bytes pos)
    (live : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (spill : OutsideTables (r 4 - 8) 8 data bytes.length
      btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (safe : OutsideTables (r 0) 88 data bytes.length
      btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (text : DisjointRead (r 0) 88 btcdAMD64NextBase btcdAMD64Next.size)
    (active : ¬Stopped m (r 0))
    (cont : ∀ (cur : Nat → Word) (t : State), cur 4 = frame (r 4) → cur 5 = r 4 - 8 →
      cur 0 = r 0 → cur 14 = r 14 → cur 46 = r 46 → cur 47 = r 47 →
      AtWidth cur (advanced r m) fs data pos bytes.length bytes[pos] t →
      Run call t post) :
    Run call ⟨btcdAMD64NextBase, r, f, m, fs⟩ post := by
  suffices Arrives ⟨btcdAMD64NextBase, r, f, m, fs⟩ (fun t => Run call t post) by
    obtain ⟨t, path, result⟩ := this
    exact WithCalls.prepend (Through.native path) result
  apply arrives_of_lookup r f m fs _ mapped stack code obj (fun h => (active h).elim)
  intro _ cur flags sp bp receiver g low high
  have entry : Mapped btcdAMD64NextBase btcdAMD64Next (advanced r m) :=
    mapped_store text (by decide) (mapped.afterStore 8 (r 5) code)
  have vals : ScriptView (advanced r m) (cur 0) data bytes pos ∧
      LiveTables (advanced r m) btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase := by
    rw [receiver]
    exact after_advance view live obj spill safe _ _
  obtain ⟨t, path, width⟩ := lookup_selects_width cur flags _ fs data bytes pos lt fit
    entry vals.1 vals.2
  exact ⟨t, path, cont cur t sp bp receiver g low high width⟩

end BtcLean.Impl.ISA.X86.Next
