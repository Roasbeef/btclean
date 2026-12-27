import BtcLean.Impl.ISA.RV64.Chain.CoreModel.Kept
import BtcLean.Impl.ISA.RV64.Chain.CoreModel.Shared
import BtcLean.Impl.ISA.RV64.Chain.CoreModel.TreeLive

/-!
  # One library with all outside functions of Core's block validation

  The theorems about Core's code assume contracts for the functions of the C library, of
  the C++ library and of other parts of Core. An assumption that nothing satisfies would make
  a theorem empty. Here one library satisfies all of them. Its replies are those that all
  contracts allow for the called function.

  Checked claims:
  * `coreLibrary_live`: every admitted call has a reply.
  * `coreLibrary_covers`: the library meets each contract.
  * `coreLibrary_frozen`: a call changes writable bytes only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CoreModel

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Copied Data HeapService heapLibrary)
open CoreSha (Back)
open Wide

/-- The contracts. -/
inductive Part where
  /-- `memcpy` and `memset`. -/
  | bytes
  /-- `memmove`, `memcmp` and `__clzdi2`. -/
  | moves
  /-- `memcmp`. -/
  | compare
  /-- The allocator. -/
  | heap
  /-- `strlen`. -/
  | text
  /-- The tree functions. -/
  | tree
  /-- The hash functions. -/
  | sha
  /-- The double hash of pairs. -/
  | pairs
  /-- The functions that make a message. -/
  | makers
  /-- The clock. -/
  | clock
  /-- `tinyformat::format<int>`. -/
  | format
  /-- The growth policy of a hash table. -/
  | growth
  deriving DecidableEq

/-- What the allocator of the model must have. -/
structure Allocator (p : Permissions) (H : Heap (Data p)) : Prop where
  /-- Every admitted call has a reply. -/
  live : ∀ s, (heapLibrary H).ready s → ∃ t, (heapLibrary H).reply s t
  /-- The blocks are writable. -/
  blocks : ∀ m a n, H.block m a n → Span p.writable a n

variable {p : Permissions} {H : Heap (Data p)} {shows : Nat → Prop} {s t : State}

/-- The contract of each part. -/
def Part.library (H : Heap (Data p)) (shows : Nat → Prop) : Part → Library
  | .bytes => byteLibrary p
  | .moves => moveLibrary p
  | .compare => compareLibrary p
  | .heap => heapLibrary H
  | .text => textLibrary p
  | .tree => treeLibrary p
  | .sha => CoreSha.library p
  | .pairs => pairLibrary p
  | .makers => makerLibrary H
  | .clock => clockLibrary p shows
  | .format => formatLibrary H
  | .growth => growthLibrary p

/-- The entries of each part. -/
def Part.entries : Part → List Word
  | .bytes => [coreRV64MemcpyPLTBase, coreRV64MemsetPLTBase]
  | .moves => [coreRV64MemmovePLTBase, coreRV64MemcmpPLTBase, coreRV64ClzPLTBase]
  | .compare => [coreRV64MemcmpPLTBase]
  | .heap => [.malloc, .realloc, .free, .new, .delete, .move, .copy].map HeapService.base
  | .text => [coreRV64TextLengthBase]
  | .tree => [coreRV64TreeBeforeBase, coreRV64TreeGraftBase]
  | .sha => [.construct, .write, .finalize, .reset, .count, .output, .copy, .fill].map
      CoreSha.Service.base
  | .pairs => [coreRV64HashPairsBase]
  | .makers => [.hash, .pair, .named].map Maker.base
  | .clock => [coreRV64ClockBase]
  | .format => [coreRV64FormatBase]
  | .growth => [coreRV64GrowthBase]

/-- The entries of more than one part. -/
def shared : List Word :=
  [coreRV64MemcpyPLTBase, coreRV64MemsetPLTBase, coreRV64MemmovePLTBase, coreRV64MemcmpPLTBase]

/-- The library. -/
def coreLibrary (H : Heap (Data p)) (shows : Nat → Prop) : Library where
  ready s := ∃ k : Part, (k.library H shows).ready s
  reply s t := ∀ k : Part, (k.library H shows).ready s → (k.library H shows).reply s t

/-- An admitted call is at one of the entries. -/
theorem Part.entry (k : Part) (h : (k.library H shows).ready s) : s.pc ∈ k.entries := by
  cases k with
  | bytes => exact h.2.elim (fun h => h.1 ▸ .head _) (fun h => h.1 ▸ .tail _ (.head _))
  | moves =>
    exact h.2.elim (fun h => h.1 ▸ .head _) fun h => h.elim (fun h => h.1 ▸ .tail _ (.head _))
      (fun h => h.1 ▸ .tail _ (.tail _ (.head _)))
  | compare => exact List.mem_singleton.mpr h.1
  | heap =>
    obtain ⟨j, at_, _⟩ := h
    exact at_ ▸ List.mem_map_of_mem (f := HeapService.base)
      (l := [.malloc, .realloc, .free, .new, .delete, .move, .copy]) (by cases j <;> decide)
  | text => exact List.mem_singleton.mpr h.1
  | tree => exact h.2.elim (fun h => h.1 ▸ .head _) (fun h => h.1 ▸ .tail _ (.head _))
  | sha =>
    obtain ⟨j, entry, _⟩ := h
    exact entry.pc ▸ List.mem_map_of_mem (f := CoreSha.Service.base)
      (l := [.construct, .write, .finalize, .reset, .count, .output, .copy, .fill])
      (by cases j <;> decide)
  | makers =>
    obtain ⟨j, at_, _⟩ := h
    exact at_ ▸ List.mem_map_of_mem (f := Maker.base) (l := [.hash, .pair, .named])
      (by cases j <;> simp)
  | pairs => exact List.mem_singleton.mpr h.1
  | clock => exact List.mem_singleton.mpr h.1
  | format => exact List.mem_singleton.mpr h.1
  | growth => exact List.mem_singleton.mpr h.1

private theorem Part.distinct (k j : Part) : k = j ∨
    k.entries.all (fun x => decide (x ∈ shared) || decide (x ∉ j.entries)) = true := by
  cases k <;> cases j <;> first | exact .inl rfl | exact .inr (by decide)

/-- Every other entry has one part. -/
theorem Part.alone (k j : Part) {x : Word} (one : x ∈ k.entries) (two : x ∈ j.entries) :
    x ∈ shared ∨ k = j := by
  rcases k.distinct j with same | all
  · exact .inr same
  · have := List.all_eq_true.mp all x one
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this
    exact .inl (this.resolve_right fun out => out two)

private theorem part_live {now : Nat} (good : Allocator p H) (some : shows now)
    (small : now < 2 ^ 33) (k : Part) (h : (k.library H shows).ready s) :
    ∃ t, (k.library H shows).reply s t := by
  cases k with
  | bytes => exact byteLibrary_live p s h
  | moves => exact moveLibrary_live p s h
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

private theorem copied_reply (back : Back s t) (copied : Copied s t)
    (at_ : s.pc = coreRV64MemcpyPLTBase ∨ s.pc = coreRV64MemmovePLTBase) (k : Part)
    (h : (k.library H shows).ready s) : (k.library H shows).reply s t := by
  have own := k.entry h
  cases k with
  | bytes =>
    refine ⟨back, fun _ => copied, fun other => ?_⟩
    rcases at_ with at_ | at_ <;> exact absurd (at_.symm.trans other) (by decide)
  | moves =>
    refine ⟨back, fun _ => copied, fun other => ?_, fun other => ?_⟩ <;>
      rcases at_ with at_ | at_ <;> exact absurd (at_.symm.trans other) (by decide)
  | heap =>
    refine ⟨back, fun j other => ?_⟩
    rcases at_ with at_ | at_
    · obtain rfl : j = .copy := HeapService.base_inj (other.symm.trans at_)
      exact copied
    · obtain rfl : j = .move := HeapService.base_inj (other.symm.trans at_)
      exact copied
  | sha =>
    refine ⟨back, fun j other => ?_⟩
    rcases at_ with at_ | at_
    · obtain rfl : j = .copy := CoreSha.Service.base_inj (other.symm.trans at_)
      exact Copied.sha copied
    · rw [other] at at_
      cases j <;> exact absurd at_ (by decide)
  | _ =>
    rcases at_ with at_ | at_ <;> rw [at_] at own <;> exact absurd own (by decide)

private theorem filled_reply (back : Back s t) (filled : Filled s t)
    (at_ : s.pc = coreRV64MemsetPLTBase) (k : Part) (h : (k.library H shows).ready s) :
    (k.library H shows).reply s t := by
  have own := k.entry h
  rw [at_] at own
  cases k with
  | bytes => exact ⟨back, fun other => absurd (at_.symm.trans other) (by decide), fun _ => filled⟩
  | sha =>
    refine ⟨back, fun j other => ?_⟩
    obtain rfl : j = .fill := CoreSha.Service.base_inj (other.symm.trans at_)
    exact Filled.sha filled
  | _ => exact absurd own (by decide)

private theorem compared_reply (back : Back s t) (same : t.mem = s.mem)
    (answer : Core.Memcmp.Response s.mem (s.regs 10) (s.regs 11) (s.regs 12).toNat (t.regs 10))
    (wide : ((t.regs 10).truncate 32).signExtend 64 = t.regs 10)
    (at_ : s.pc = coreRV64MemcmpPLTBase) (k : Part) (h : (k.library H shows).ready s) :
    (k.library H shows).reply s t := by
  have own := k.entry h
  rw [at_] at own
  have still (rs : List (Word × Nat)) : Changes rs s.mem t.mem := same ▸ .refl
  cases k with
  | moves =>
    exact ⟨back, fun other => absurd (at_.symm.trans other) (by decide),
      fun _ => ⟨still _, order_of_response answer wide⟩,
      fun other => absurd (at_.symm.trans other) (by decide)⟩
  | compare => exact ⟨back, still _, answer, wide⟩
  | _ => exact absurd own (by decide)

/-- Every admitted call has a reply that all contracts allow. -/
theorem coreLibrary_live {now : Nat} (good : Allocator p H) (some : shows now)
    (small : now < 2 ^ 33) (s : State) (h : (coreLibrary H shows).ready s) :
    ∃ t, (coreLibrary H shows).reply s t := by
  obtain ⟨k, ready⟩ := h
  by_cases common : s.pc ∈ shared
  · simp only [shared, List.mem_cons, List.not_mem_nil, or_false] at common
    rcases common with at_ | at_ | at_ | at_
    · obtain ⟨t, back, copied⟩ := exists_copied s
      exact ⟨t, copied_reply back copied (.inl at_)⟩
    · obtain ⟨t, back, filled⟩ := exists_filled s
      exact ⟨t, filled_reply back filled at_⟩
    · obtain ⟨t, back, copied⟩ := exists_copied s
      exact ⟨t, copied_reply back copied (.inr at_)⟩
    · obtain ⟨t, back, same, answer, wide⟩ := exists_compared s
      exact ⟨t, compared_reply back same answer wide at_⟩
  · obtain ⟨t, reply⟩ := part_live good some small k ready
    refine ⟨t, fun j other => ?_⟩
    obtain rfl := (k.alone j (k.entry ready) (j.entry other)).resolve_left common
    exact reply

/-- The library meets each contract. -/
theorem coreLibrary_covers {now : Nat} (good : Allocator p H) (some : shows now)
    (small : now < 2 ^ 33) (k : Part) : (coreLibrary H shows).Covers (k.library H shows) :=
  fun s ready => ⟨⟨k, ready⟩, coreLibrary_live good some small s ⟨k, ready⟩,
    fun _ reply => reply k ready⟩

/-- A call changes writable bytes only. -/
theorem coreLibrary_frozen (good : Allocator p H) (ready : (coreLibrary H shows).ready s)
    (reply : (coreLibrary H shows).reply s t) : Frozen p s.mem t.mem := by
  obtain ⟨k, ready⟩ := ready
  have reply := reply k ready
  cases k with
  | bytes => exact byteLibrary_frozen ready reply
  | moves => exact move_frozen ready reply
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

end BtcLean.Impl.ISA.RV64.Chain.CoreModel
