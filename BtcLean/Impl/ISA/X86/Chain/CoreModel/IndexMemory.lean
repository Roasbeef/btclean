import BtcLean.Impl.ISA.RV64.Chain.CoreModel.IndexMemory
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Code
import BtcLean.Impl.ISA.X86.Chain.CoreModel.Images
import BtcLean.Impl.ISA.X86.Chain.CoreModel.ModelLibrary
import BtcLean.Impl.ISA.X86.Chain.SealedRun

/-!
  # The index with the first block in the memory of the model on x86-64

  The memory has the code and the constants of the x86-64 binary and the same objects as the
  model for RV64. The program does not write the fixed fields of the entry of the first block
  any more, so the objects and the claims of the RV64 model hold here too.

  Checked claims:
  * `index_user`: the model of RV64 has the same rights.
  * `index_placed`: the objects are in memory.
  * `index_code`: so are the code and the constants.
  * `index_allocator`: the allocator of the model meets its contract.
  * `index_state`, `index_at`: the claims of the RV64 model about the state and the index hold
    for these rights.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CoreModel

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (FreshState HeaderIndexAt entrySeal)
open BtcLean.Impl.ISA.RV64.Chain.CoreModel (Placed arena arena_sealed arenaHeap
  arenaHeap_allocator firstIndex indexAccess indexMemory indexMemory_fit managerWord nodeWord
  stateAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Consensus
open Wide

/-- The rights of the program. It does not write the fixed fields of the entry any more. -/
abbrev indexRights : Permissions := rights.sealed (entrySeal nodeWord)

private theorem permissions_eq {p q : Permissions} (one : p.executable = q.executable)
    (two : p.readable = q.readable) (three : p.writable = q.writable) : p = q := by
  cases p
  cases q
  subst one two three
  rfl

/-- The model of RV64 has the same rights. -/
theorem index_user : user indexRights = indexAccess :=
  permissions_eq rfl rfl (funext fun _ => propext and_assoc.symm)

variable {P : HeaderChainParams} {x : BlockHeader} {m blank : Memory}

/-- The objects are in memory. -/
theorem index_placed : Placed (indexMemory P x) (first (indexMemory P x)) :=
  first_placed indexMemory_fit

private theorem sealed_literals {t : Word × Array (BitVec 8)}
    (h : Literals rights t.1 t.2 m) : Literals indexRights t.1 t.2 m :=
  ⟨by rw [index_user]; exact h.given.sealed, h.mapped⟩

private theorem sealed_constant {t : Word × Array (BitVec 8)} (h : Constant rights t.1 t.2 m) :
    Constant indexRights t.1 t.2 m :=
  ⟨h.shown, fun y hit write => h.fixed y hit ⟨write.1, write.2.1⟩, h.mapped⟩

/-- The code and the constants are in memory. -/
theorem index_code : AcceptHeader.Code indexRights (first (indexMemory P x)) :=
  have fit := indexMemory_fit (P := P) (x := x)
  have text (t : Word × Array (BitVec 8)) (i : Nat) (at_ : texts[i]? = some t) :=
    sealed_literals (literals fit i at_)
  have vector (t : Word × Array (BitVec 8)) (i : Nat) (at_ : vectors[i]? = some t) :=
    sealed_constant (constant fit i at_)
  { index := linked_sealed (indexes_linked fit)
    checks := ⟨linked_sealed (headers_linked fit), linked_sealed (uints_linked fit),
      linked_sealed (blocks_linked fit), linked_sealed (hashers_linked fit)⟩
    ones := vector (coreAMD64OnesBase, coreAMD64Ones) 1 rfl
    one := vector (coreAMD64OneBase, coreAMD64One) 0 rfl
    headerTexts := text (coreAMD64HeaderTextsBase, coreAMD64HeaderTexts) 8 rfl
    contextTexts := text (coreAMD64ContextTextsBase, coreAMD64ContextTexts) 5 rfl
    contextReasons := text (coreAMD64ContextReasonsBase, coreAMD64ContextReasons) 4 rfl
    texts := text (coreAMD64IndexTextsBase, coreAMD64IndexTexts) 11 rfl
    reasons := text (coreAMD64IndexReasonsBase, coreAMD64IndexReasons) 10 rfl
    duplicate := sealed_literals
      (t := (coreAMD64DuplicateTextBase, coreAMD64DuplicateText)) (duplicate_literals fit)
    empty := text (coreAMD64EmptyTextBase, coreAMD64EmptyText) 6 rfl }

private theorem arena_index (i : Nat) (lt : i < 2 ^ 46) :
    UserData indexRights (arena + word i) := by
  unfold UserData
  rw [index_user]
  exact arena_sealed (S := entrySeal nodeWord) (by decide) i lt

/-- The allocator of the model. -/
abbrev indexHeap (blank : Memory) : Heap (UserData indexRights) := arenaHeap arena_index blank

/-- The allocator of the model meets its contract. -/
theorem index_allocator : Allocator indexRights (indexHeap blank) where
  live _ ready := slotLibrary_replies (p := indexRights) (w := 2 ^ 46) (arena := arena)
    (blank := blank)
    (fun i lt => have own := arena_index i lt; ⟨own.1.1, own.1.2, own.2.2⟩) (by decide)
    (by decide) (by decide) ready
  blocks := arenaHeap_allocator.blocks

private theorem state_at {q : Permissions} (same : q = indexAccess)
    (own : ∀ i < 2 ^ 46, RV64.CoreSpend.Data q (arena + word i))
    (placed : Placed (indexMemory P x) m) :
    FreshState q (arenaHeap own blank) stateAt m := by
  subst same
  exact RV64.Chain.CoreModel.index_state placed

/-- The state of the model has no verdict. -/
theorem index_state (placed : Placed (indexMemory P x) m) :
    FreshState (user indexRights) (indexHeap blank) stateAt m :=
  state_at index_user arena_index placed

private theorem index_at_rights {q : Permissions} (same : q = indexAccess)
    (own : ∀ i < 2 ^ 46, RV64.CoreSpend.Data q (arena + word i))
    (placed : Placed (indexMemory P x) m) :
    HeaderIndexAt q (arenaHeap own blank) managerWord (firstIndex P) m := by
  subst same
  exact RV64.Chain.CoreModel.index_at placed

/-- The index with the first block is in memory. -/
theorem index_at (placed : Placed (indexMemory P x) m) :
    HeaderIndexAt (user indexRights) (indexHeap blank) managerWord (firstIndex P) m :=
  index_at_rights index_user arena_index placed

end BtcLean.Impl.ISA.X86.Chain.CoreModel
