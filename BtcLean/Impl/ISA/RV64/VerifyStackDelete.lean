import BtcLean.Impl.ISA.RV64.VerifyStackCursor
import BtcLean.Impl.ISA.Core.StackItemsAppend

/-!
  # Deleting one payload in the RV64 verifier

  The live bytes change at each iteration. Releasing the current
  item preserves the array and the suffix of payloads, even when
  the allocator overwrites every byte it takes back.

  Checked claims:
  * The cursor and contents advance together.
  * A checked release preserves the saved verdict, registers and
    caller memory and the remaining headers and payloads.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {live : Word → Prop}
  {base sp guard canary verdict array slot ptr : Word} {capacity : Nat}
  {response : State → Option State} {s t : State} {rest : Items} {bytes : List UInt8}

variable {keep : Word → Prop}

/-- The next header is aligned and the remaining headers retain
their original contents through release of the first payload. -/
theorem Pending.after (h : Pending p keep s.mem slot ((ptr, bytes) :: rest))
    (kept : Tokenizer.Keeps (withItems keep rest) s.mem t.mem) :
    Pending p keep t.mem (slot + 24) rest := by
  have fit := h.fits
  rw [List.length_cons] at fit
  have step : (slot + 24).toNat = slot.toNat + 24 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (show slot.toNat + 24 < 2 ^ 64 by omega)
  have space : Span keep (slot + 24) (24 * rest.length) :=
    h.held.field 24 _ (by rw [List.length_cons]; omega)
  exact ⟨h.owned.tail, h.entries.tail.kept h.owned.tail space kept,
    by have := h.aligned; omega, by omega,
    h.read.field 24 _ (by rw [List.length_cons]; omega), space⟩

/-- The destructor makes exactly one checked call per nonempty
payload. The final array delete uses the allocated byte count. -/
def StackDeleted (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp array : Word) (capacity : Nat) : Items → State → State → Prop
  | [], s, back => ViaDelete p live response base sp 472 array (word (24 * capacity)) s back
  | (ptr, bytes) :: rest, s, back =>
    ∃ t, ViaDelete p (withItems (withRegion live array (24 * capacity)) rest)
      response base sp 448 ptr (word bytes.length) s t ∧
      StackDeleted p live response base sp array capacity rest t back

/-- Runtime obligations are restricted to checked delete requests.
The caller first proves that the allocation being released is outside
the live set protected by that request. -/
def StackReleases (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp array : Word) (capacity : Nat) : Items → State → Prop
  | [], s => Span (fun x => ¬live x) array (24 * capacity) →
    DeleteResponse p live response base sp 472 array (word (24 * capacity)) s
  | (ptr, bytes) :: rest, s =>
    let keep := withItems (withRegion live array (24 * capacity)) rest
    (Span (fun x => ¬keep x) ptr bytes.length →
      DeleteResponse p keep response base sp 448 ptr (word bytes.length) s) ∧
    ∀ t, ViaDelete p keep response base sp 448 ptr (word bytes.length) s t →
      t.pc = base + 448 → StackReleases p live response base sp array capacity rest t

/-- A selected item leads to one checked release. The increment
can then use the next slot and the caller's original verdict. -/
theorem Pending.release (h : Pending p (withRegion live array (24 * capacity)) s.mem
      slot ((ptr, bytes) :: rest))
    (env : Cleanup p live base sp guard canary r s.mem)
    (path : CheckedArrives p s (SelectedPayload base sp guard verdict slot
      (stackEnd slot ((ptr, bytes) :: rest)) ptr r s.mem))
    (runtime : StackReleases p live response base sp array capacity ((ptr, bytes) :: rest) s) :
    ∃ t, ViaDelete p (withItems (withRegion live array (24 * capacity)) rest)
        response base sp 448 ptr (word bytes.length) s t ∧
      t.pc = base + 448 ∧ Leaving r sp guard verdict t.regs ∧
      t.regs 8 = slot ∧ t.regs 9 = stackEnd (slot + 24) rest ∧
      Tokenizer.Keeps live s.mem t.mem ∧
      Pending p (withRegion live array (24 * capacity)) t.mem (slot + 24) rest ∧
      StackReleases p live response base sp array capacity rest t := by
  rw [StackReleases] at runtime
  obtain ⟨t, call, pc, leave, cur, stop, kept⟩ :=
    releaseSelected env path h.access.2.1 h.entries.head.1.2.2 h.owned.head.2.1.1
      (runtime.1 h.owned.head.2.1.2.2)
  rw [stackEnd_cons] at stop
  exact ⟨t, call, pc, leave, cur, stop, fun a ha => kept a (.inl (.inl ha)),
    h.after kept, runtime.2 t call pc⟩

end BtcLean.Impl.ISA.RV64.Verify
