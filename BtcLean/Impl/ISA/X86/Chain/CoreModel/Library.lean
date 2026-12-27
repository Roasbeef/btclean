import BtcLean.Impl.ISA.X86.Chain.CoreModel.Kept
import BtcLean.Impl.ISA.X86.Chain.CoreModel.Part
import BtcLean.Impl.ISA.X86.Chain.CoreModel.TreeLive

/-!
  # One library with all outside functions of Core's block validation on x86-64

  The theorems about Core's code assume contracts for the functions of the C library, of
  the C++ library and of other parts of Core. An assumption that nothing satisfies would make
  a theorem empty. Here one library satisfies all of them. Its replies are those that all
  contracts allow for the called function.

  Checked claims:
  * `coreLibrary_live`: every admitted call has a reply.
  * `coreLibrary_covers`: the library meets each contract.
  * `coreLibrary_frozen`: a call changes writable bytes only.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CoreModel

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Chain (Maker StreamCall plainStream)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- What the allocator of the model must have. -/
structure Allocator (p : Permissions) (H : Heap (UserData p)) : Prop where
  /-- Every admitted call has a reply. -/
  live : ∀ s, (heapLibrary (native H)).ready s → ∃ t, (heapLibrary (native H)).reply s t
  /-- The blocks are writable. -/
  blocks : ∀ m a n, H.block m a n → Span (user p).writable a n

variable {p : Permissions} {H : Heap (UserData p)} {shows : Nat → Prop} {s t : State}

/-- The contract of each part. -/
def Part.library (H : Heap (UserData p)) (shows : Nat → Prop) : Part → Library
  | .bytes => byteLibrary p
  | .compare => compareLibrary p
  | .heap => heapLibrary (native H)
  | .text => textLibrary p
  | .tree => treeLibrary p
  | .sha => CoreSha.library p
  | .pairs => pairLibrary p
  | .makers => makerLibrary H
  | .clock => clockLibrary p shows
  | .format => formatLibrary H
  | .growth => growthLibrary p
  | .streams => streamLibrary H (plainStream (user p))

/-- The entries of each part. -/
def Part.entries : Part → List Word
  | .bytes => [coreAMD64MemcpyPLTBase, coreAMD64MemmovePLTBase, coreAMD64MemsetPLTBase]
  | .compare => [coreAMD64MemcmpPLTBase]
  | .heap => [.malloc, .realloc, .free, .new, .delete, .move].map HeapService.base
  | .text => [365616#64]
  | .tree => [coreAMD64TreeBeforeBase, coreAMD64TreeGraftBase]
  | .sha => [.construct, .write, .finalize, .reset, .count, .output].map CoreSha.Service.base
  | .pairs => [coreAMD64HashPairsBase]
  | .makers => [.hash, .pair, .named].map makerBase
  | .clock => [8420800#64]
  | .format => [1655296#64]
  | .growth => [coreAMD64GrowthBase]
  | .streams => [.create, .print, .text, .destroy].map streamBase

/-- The library. -/
def coreLibrary (H : Heap (UserData p)) (shows : Nat → Prop) : Library where
  ready s := ∃ k : Part, (k.library H shows).ready s
  reply s t := ∀ k : Part, (k.library H shows).ready s → (k.library H shows).reply s t

/-- An admitted call is at one of the entries. -/
theorem Part.entry (k : Part) (h : (k.library H shows).ready s) : s.pc ∈ k.entries := by
  cases k with
  | bytes =>
    rcases h.2.2 with ⟨at_, _⟩ | ⟨at_, _⟩ | at_
    · exact at_ ▸ .head _
    · exact at_ ▸ .tail _ (.head _)
    · exact at_ ▸ .tail _ (.tail _ (.head _))
  | heap =>
    obtain ⟨j, at_, _⟩ := h
    exact at_ ▸ List.mem_map_of_mem (f := HeapService.base)
      (l := [.malloc, .realloc, .free, .new, .delete, .move]) (by cases j <;> decide)
  | tree => exact h.2.elim (fun h => h.1 ▸ .head _) (fun h => h.1 ▸ .tail _ (.head _))
  | sha =>
    obtain ⟨j, entry, _⟩ := h
    exact entry.pc ▸ List.mem_map_of_mem (f := CoreSha.Service.base)
      (l := [.construct, .write, .finalize, .reset, .count, .output]) (by cases j <;> decide)
  | makers =>
    obtain ⟨j, at_, _⟩ := h
    exact at_ ▸ List.mem_map_of_mem (f := makerBase) (l := [.hash, .pair, .named])
      (by cases j <;> simp)
  | streams =>
    obtain ⟨j, at_, _⟩ := h
    exact at_ ▸ List.mem_map_of_mem (f := streamBase) (l := [.create, .print, .text, .destroy])
      (by cases j <;> simp)
  | compare | text | pairs | clock | format | growth => exact List.mem_singleton.mpr h.1

private theorem Part.distinct (k j : Part) : k = j ∨
    k.entries.all (fun x => decide (x = coreAMD64MemmovePLTBase) || decide (x ∉ j.entries)) =
      true := by
  cases k <;> cases j <;> first | exact .inl rfl | exact .inr (by decide)

/-- Every entry except that of `memmove` has one part. -/
theorem Part.alone (k j : Part) {x : Word} (one : x ∈ k.entries) (two : x ∈ j.entries) :
    x = coreAMD64MemmovePLTBase ∨ k = j := by
  rcases k.distinct j with same | all
  · exact .inr same
  · have := List.all_eq_true.mp all x one
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this
    exact .inl (this.resolve_right fun out => out two)

private theorem part_live {now : Nat} (good : Allocator p H) (some : shows now)
    (small : now < 2 ^ 33) (k : Part) (h : (k.library H shows).ready s) :
    ∃ t, (k.library H shows).reply s t := by
  cases k with
  | bytes => exact byteLibrary_live p s
  | compare => exact compareLibrary_replies
  | heap => exact good.live s h
  | text => exact textLibrary_live p s h
  | tree => exact treeLibrary_live p s h
  | sha => exact CoreSha.library_replies h
  | pairs => exact pairLibrary_live p s h
  | makers => exact makerLibrary_live H s h
  | clock => exact clockLibrary_live some small s
  | format => exact formatLibrary_live H s h
  | growth => exact growthLibrary_live p s
  | streams => exact streamLibrary_live H s h

/-- The answer of `memmove` meets both of its contracts. -/
private theorem moved_reply (at_ : s.pc = coreAMD64MemmovePLTBase)
    (reply : (byteLibrary p).reply s t) (k : Part) (h : (k.library H shows).ready s) :
    (k.library H shows).reply s t := by
  have own := k.entry h
  rw [at_] at own
  cases k with
  | bytes => exact reply
  | heap =>
    refine ⟨reply.1, fun j other => ?_⟩
    obtain rfl : j = .move := HeapService.base_inj (other.symm.trans at_)
    exact reply.2.1 (.inr at_)
  | _ => exact absurd own (by decide)

/-- Every admitted call has a reply that all contracts allow. -/
theorem coreLibrary_live {now : Nat} (good : Allocator p H) (some : shows now)
    (small : now < 2 ^ 33) (s : State) (h : (coreLibrary H shows).ready s) :
    ∃ t, (coreLibrary H shows).reply s t := by
  obtain ⟨k, ready⟩ := h
  by_cases at_ : s.pc = coreAMD64MemmovePLTBase
  · obtain ⟨t, reply⟩ := byteLibrary_live p s
    exact ⟨t, moved_reply at_ reply⟩
  · obtain ⟨t, reply⟩ := part_live good some small k ready
    refine ⟨t, fun j other => ?_⟩
    obtain rfl := (k.alone j (k.entry ready) (j.entry other)).resolve_left at_
    exact reply

/-- The library meets each contract. -/
theorem coreLibrary_covers {now : Nat} (good : Allocator p H) (some : shows now)
    (small : now < 2 ^ 33) (k : Part) : (coreLibrary H shows).Covers (k.library H shows) :=
  fun s ready => ⟨⟨k, ready⟩, coreLibrary_live good some small s ⟨k, ready⟩,
    fun _ reply => reply k ready⟩

/-- A call changes writable bytes only. -/
theorem coreLibrary_frozen (good : Allocator p H) (ready : (coreLibrary H shows).ready s)
    (reply : (coreLibrary H shows).reply s t) : Frozen (user p) s.mem t.mem := by
  obtain ⟨k, ready⟩ := ready
  have reply := reply k ready
  cases k with
  | bytes => exact byte_frozen ready reply
  | compare => exact compare_frozen ready reply
  | heap => exact heap_frozen good.blocks ready reply
  | text => exact text_frozen ready reply
  | tree => exact tree_frozen ready reply
  | sha => exact sha_frozen ready reply
  | pairs => exact pair_frozen ready reply
  | makers => exact maker_frozen ready reply
  | clock => exact clock_frozen ready reply
  | format => exact format_frozen ready reply
  | growth => exact growth_frozen ready reply
  | streams => exact stream_frozen good.blocks ready reply

end BtcLean.Impl.ISA.X86.Chain.CoreModel
