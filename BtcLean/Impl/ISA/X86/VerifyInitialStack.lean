import BtcLean.Impl.ISA.X86.VerifyInitialUnlock
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagStack

/-!
  # Representing occupied null vectors in the x86-64 caller

  A header counts toward depth whether or not the vector contains
  bytes. Its storage requirement is conditional on the payload length.

  Checked claims:
  * The active array avoids every caller span.
  * Writes confined to caller memory preserve protected vectors.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (DataAllocation)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m out : Memory}
  {base sp fs canary ret array slot ptr : Word} {ok : Bool} {capacity : Nat}
  {live keep : Word → Prop} {response : State → Option State} {s t : State}
  {items rest : Items} {bytes : List UInt8} {f : Flags}
  {remaining : Word → Prop} {low code err witness : Word}

/-- A nonempty main stack has a header with independent depth and
capacity, and owns the current array and all payloads in push order. -/
structure ItemStack (p : Permissions) (live : Word → Prop) (m : Memory)
    (sp array : Word) (capacity : Nat) (items : Items) : Prop where
  /-- There is a final item to test. -/
  nonempty : items ≠ []
  /-- The occupied prefix fits inside the array. -/
  fits : items.length ≤ capacity
  /-- The verifier's stack header contains its start, end and capacity. -/
  header : Output.Header m (sp + 1984#64) array (stackEnd array items)
    (array + word (24 * capacity))
  /-- The stack owns its entire array and its exact nonempty payloads. -/
  storage : Eval.Payload.Initial.Entries p live m array capacity items

/-- The allocation containing all headers is outside every caller span. -/
theorem ItemStack.apart {a : Word} {n : Nat}
    (h : ItemStack p live m sp array capacity items) (span : Span live a n) :
    DisjointRead a n array (24 * capacity) :=
  (h.storage.2.2.apart (prior items span)).flip

/-- A stack remains represented after writes confined to live caller
regions, provided its outer header also retains the three bounds. -/
theorem ItemStack.after {out : Memory} (h : ItemStack p live m sp array capacity items)
    (header : Output.Header out (sp + 1984#64) array (stackEnd array items)
      (array + word (24 * capacity)))
    (keep : ∀ a j, (∀ b k, Span live b k → DisjointRead b k a j) →
      readLE out a j = readLE m a j) :
    ItemStack p live out sp array capacity items := by
  refine ⟨h.nonempty, h.fits, header, h.storage.1.after (StackItems.headersOfReads ?_)
    (h.storage.2.1.protectedReads (fun _ _ _ => keep _ _)), h.storage.2⟩
  intro i j bound
  have room := bound.trans (Nat.mul_le_mul_left 24 h.fits)
  exact keep _ _ fun _ _ span => (h.apart span).field i j room

end BtcLean.Impl.ISA.X86.Verify
