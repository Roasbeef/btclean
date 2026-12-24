import BtcLean.Impl.ISA.RV64.VerifyStackSaved
import BtcLean.Impl.ISA.X86.VerifyStackCopyLoop

/-!
  # The saved stack of the x86-64 verifier

  After the copy loop the verifier owns a second stack. Its vector headers
  start at the saved region and each payload has the storage of its index.

  Checked claims:
  * All saved payloads and the header array are separate allocations.
  * The copy holds the original bytes in the original order.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area place cell_toNat area_toNat)
open VerifyWitness (sp)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (savedFrom savedFrom_length
  savedFrom_get savedFrom_above Sized)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (below)
open StackItems (Items withItems Owned Contents)

variable {m out : Memory} {i n : Nat} {items : Items} {a : Word}

/-- The pool grants a range of the saved region with the given protections. -/
private theorem granted {keep : Word → Prop} {dst : Word} (start : 0x4300000 ≤ dst.toNat)
    (stop : dst.toNat + n ≤ 0x4390000) (align : dst.toNat % 16 = 0)
    (free : ∀ x : Word, dst.toNat ≤ x.toNat → x.toNat < dst.toNat + n → ¬keep x) :
    Heap.Fresh keep (GetOp.UserPermit permissions.readable)
      (GetOp.UserPermit permissions.writable) 0 0 dst n :=
  Core.SequencePool.space access (by omega) (by omega) align free

/-- Every saved payload is a separate allocation in destructor order. -/
theorem savedOwned (items : Items) : ∀ {i}, i + items.length ≤ 1000 → Sized items →
    Owned below (GetOp.UserPermit permissions.readable) (GetOp.UserPermit permissions.writable)
      (savedFrom i items) := by
  induction items with
  | nil => exact fun _ _ => trivial
  | cons item rest ih =>
    obtain ⟨_, xs⟩ := item
    intro i limit sized
    rw [List.length_cons] at limit
    obtain ⟨pos, small⟩ := sized _ List.mem_cons_self
    dsimp only at pos small
    have tail : Sized rest := fun item h => sized item (List.mem_cons_of_mem _ h)
    have base := area_toNat (i := i) (by omega)
    have next := area_toNat (i := i + 1) (by omega)
    refine ⟨pos, granted (by omega) (by omega) (by omega) fun x lo hi held => ?_,
      ih (by omega) tail⟩
    rcases savedFrom_above rest (by omega) tail held with old | above
    · change x.toNat < 0x4300000 at old
      omega
    omega

/-- The verifier owns a copy of these items at offset 2016 of its frame. -/
structure SavedStack (m : Memory) (items : Items) : Prop where
  /-- The vector records its occupied slots and no spare capacity. -/
  header : Output.Header m (sp + 2016#64) backup (cell items.length) (cell items.length)
  /-- The array is separate from earlier allocations and all payloads. -/
  slots : Heap.Fresh (withItems below (savedFrom 0 items))
    (GetOp.UserPermit permissions.readable) (GetOp.UserPermit permissions.writable) 0 0 backup
    (24 * items.length)
  /-- The payloads can be released in order. -/
  owned : Owned below (GetOp.UserPermit permissions.readable)
    (GetOp.UserPermit permissions.writable) (savedFrom 0 items)
  /-- Each vector holds the original bytes with exact capacity. -/
  entries : Contents m backup (savedFrom 0 items)

/-- The installed header and the loop's vectors give the owned copy. -/
theorem savedStack (sized : Sized items) (limit : items.length ≤ 1000)
    (header : Output.Header m (sp + 2016#64) backup (cell items.length) (cell items.length))
    (saves : Saves m 0 items) : SavedStack m items := by
  refine ⟨header, granted (by decide) (by change 0x4300000 + _ ≤ _; omega) (by decide)
    fun x lo hi held => ?_, savedOwned items (by omega) sized, ?_⟩
  · have base := area_toNat (i := 0) (by omega)
    change x.toNat < 0x4300000 + _ at hi
    rcases savedFrom_above items (by omega) sized held with old | above
    · exact Nat.not_lt.mpr lo old
    omega
  intro j hj
  rw [savedFrom_length] at hj
  have h := saves j hj
  have pos := (sized _ (List.getElem_mem hj)).1
  rw [Nat.zero_add, place, ite_eq_right (List.ne_nil_of_length_pos pos)] at h
  rw [savedFrom_get items 0 j hj, Nat.zero_add]
  exact h

/-- Data below the saved region is separate from it. -/
theorem lower (span : Span live a n) : Span below a n :=
  span.mono fun _ h => lt_of_lt_of_le h (by decide : 0x4000000 ≤ backup.toNat)

/-- The saved headers and bytes survive every change outside the caller's
memory. -/
theorem SavedStack.contents (copy : SavedStack m items)
    (keep : ∀ a k, (∀ b n, Span live b n → DisjointRead b n a k) →
      readLE out a k = readLE m a k) : Contents out backup (savedFrom 0 items) := by
  refine copy.entries.after (StackItems.headersOfReads fun i k fit => ?_)
    (copy.owned.protectedReads fun a n _ gap => keep a n fun _ _ span => gap _ _ (lower span))
  rw [savedFrom_length] at fit
  exact keep _ _ fun _ _ span =>
    ((copy.slots.apart (StackItems.prior _ (lower span))).flip).field i k fit

/-- The copy survives every change that keeps its header and all data
outside the caller's memory. -/
theorem SavedStack.after (copy : SavedStack m items)
    (head : Output.Header out (sp + 2016#64) backup (cell items.length) (cell items.length))
    (keep : ∀ a k, (∀ b n, Span live b n → DisjointRead b n a k) →
      readLE out a k = readLE m a k) : SavedStack out items :=
  { copy with header := head, entries := copy.contents keep }

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
