import BtcLean.Impl.ISA.RV64.Chain.ClockLibrary
import BtcLean.Impl.ISA.RV64.Chain.HashPairs
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.GrowthLibrary
import BtcLean.Impl.ISA.RV64.Chain.MessageLibrary
import BtcLean.Impl.ISA.RV64.Chain.MoveLibrary
import BtcLean.Impl.ISA.RV64.Chain.Narrow
import BtcLean.Impl.ISA.RV64.Chain.StreamLibrary
import BtcLean.Impl.ISA.RV64.Chain.TextLength
import BtcLean.Impl.ISA.RV64.Chain.TreeLibrary
import BtcLean.Impl.ISA.RV64.CoreCompareLibrary
import BtcLean.Impl.ISA.RV64.CoreShaLibrary

/-!
  # The outside functions change writable bytes only

  Each contract lists the ranges that a function may change. Its caller has
  the right to write them.

  Checked claims:
  * `move_frozen`, `compare_frozen`, `heap_frozen`, `text_frozen`, `tree_frozen`,
    `sha_frozen`, `pair_frozen`, `maker_frozen`, `clock_frozen`, `format_frozen`,
    `growth_frozen` and `stream_frozen`: the other bytes keep their values.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CoreModel

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (AbiEntry Data HeapService heapLibrary heapScratch)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {s t : State} {m heap : Memory} {a : Word}
  {n k : Nat} {rs : List (Word × Nat)}

/-- Changes in writable ranges. -/
theorem frozen_of (h : Changes rs m heap) (own : ∀ r ∈ rs, Span p.writable r.1 r.2) :
    Frozen p m heap := fun x fixed => h x fun r mem => Nat.not_lt.mp fun hit => by
  obtain ⟨i, lt, rfl⟩ := Hits.offset (r := r) hit
  exact fixed ((own r mem).2 i lt)

/-- A free byte is writable, so the caller learns nothing about it. -/
theorem frozen_taken (own : ∀ r ∈ rs, Span p.writable r.1 r.2)
    (h : ∀ x, H.taken m x → Outside rs x → heap x = m x) : Frozen p m heap := fun x fixed => by
  refine h x (by_contra fun free => fixed (H.usable _ _ free).2) fun r mem => ?_
  refine Nat.not_lt.mp fun hit => ?_
  obtain ⟨i, lt, rfl⟩ := Hits.offset (r := r) hit
  exact fixed ((own r mem).2 i lt)

private theorem scratch (h : AbiEntry p 4096 s) : ∀ r ∈ heapScratch s, Span p.writable r.1 r.2 := by
  intro r mem
  obtain rfl := List.mem_singleton.mp mem
  exact h.scratch.2

private theorem shorter {permit : Word → Prop} (h : Span permit a n) (le : k ≤ n) :
    Span permit a k := ⟨by have := h.1; omega, fun i lt => h.2 i (by omega)⟩

/-- `memmove`, `memcmp` and `__clzdi2`. -/
theorem move_frozen (ready : (moveLibrary p).ready s) (reply : (moveLibrary p).reply s t) :
    Frozen p s.mem t.mem := by
  obtain ⟨entry, kind⟩ := ready
  rcases kind with ⟨at_, copy⟩ | ⟨at_, _⟩ | ⟨at_, _⟩
  · exact frozen_of (reply.2.1 at_).1 (List.forall_mem_cons.mpr ⟨copy.2.1, scratch entry⟩)
  · exact frozen_of (reply.2.2.1 at_).1 (scratch entry)
  · exact frozen_of (reply.2.2.2 at_).1 (scratch entry)

/-- `memcmp`. -/
theorem compare_frozen (ready : (compareLibrary p).ready s) (reply : (compareLibrary p).reply s t) :
    Frozen p s.mem t.mem :=
  frozen_of reply.2.1 fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact ready.2.1.2.2.2

/-- The allocator, if its blocks are writable. -/
theorem heap_frozen (blocks : ∀ m a n, H.block m a n → Span p.writable a n)
    (ready : (heapLibrary H).ready s) (reply : (heapLibrary H).reply s t) :
    Frozen p s.mem t.mem := by
  obtain ⟨k, at_, entry, needs⟩ := ready
  have effect := reply.2 k at_
  cases k with
  | malloc | new => exact frozen_taken (scratch entry) effect.kept
  | realloc =>
    obtain ⟨_, _, _, n, block⟩ := needs
    exact frozen_taken (List.forall_mem_cons.mpr ⟨blocks _ _ _ block, scratch entry⟩)
      (effect n block).kept
  | free =>
    obtain ⟨n, block⟩ := needs
    exact frozen_taken (List.forall_mem_cons.mpr ⟨blocks _ _ _ block, scratch entry⟩)
      (effect n block).kept
  | delete =>
    exact frozen_taken (List.forall_mem_cons.mpr ⟨blocks s.mem (s.regs 10) _ needs,
      scratch entry⟩) effect.kept
  | move => exact frozen_of effect.1 (List.forall_mem_cons.mpr ⟨needs.2.1, scratch entry⟩)
  | copy => exact frozen_of effect.1 (List.forall_mem_cons.mpr ⟨needs.1.2.1, scratch entry⟩)

/-- `strlen`. -/
theorem text_frozen (ready : (textLibrary p).ready s) (reply : (textLibrary p).reply s t) :
    Frozen p s.mem t.mem := frozen_of reply.2.1 (scratch ready.2.1)

/-- The tree functions. -/
theorem tree_frozen (ready : (treeLibrary p).ready s) (reply : (treeLibrary p).reply s t) :
    Frozen p s.mem t.mem := by
  obtain ⟨entry, ⟨at_, _⟩ | ⟨at_, tree, xs, ys, step⟩⟩ := ready
  · exact frozen_of (reply.2.1 at_).1 (scratch entry)
  · refine frozen_of (reply.2.2 at_ tree xs ys step).1 fun r mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · exact scratch entry r mem
    · obtain ⟨x, own, rfl⟩ := List.mem_map.mp mem
      exact (step.own.own x own).write

/-- The hash functions. -/
theorem sha_frozen (ready : (CoreSha.library p).ready s) (reply : (CoreSha.library p).reply s t) :
    Frozen p s.mem t.mem := by
  obtain ⟨k, entry, needs⟩ := ready
  have stack := entry.scratch.2
  refine frozen_of (reply.2 k entry.pc).1 fun r mem => ?_
  cases k <;> simp only [CoreSha.Service.writes, List.mem_cons, List.not_mem_nil, or_false] at mem
  case finalize =>
    rcases mem with rfl | rfl | rfl
    · exact stack
    · exact needs.1.2.2.1
    · exact needs.2.1
  case copy | fill =>
    rcases mem with rfl | rfl
    · exact stack
    · exact needs.1
  all_goals rcases mem with rfl | rfl
  all_goals first | exact stack | exact needs.2.2.1 | exact needs.1.2.2.1

/-- The double hash of pairs. -/
theorem pair_frozen (ready : (pairLibrary p).ready s) (reply : (pairLibrary p).reply s t) :
    Frozen p s.mem t.mem :=
  frozen_of reply.2.1 (List.forall_mem_cons.mpr
    ⟨shorter ready.2.2.2.2.2.1 (by dsimp only; omega), scratch ready.2.1⟩)

private theorem string_frozen {c : Nat} (own : Owned p.readable p.writable 8 (a, 32))
    (stack : Span p.writable (s.regs 2 - 16384#64) 16384)
    (h : Since H [] [(a, 32), (s.regs 2 - 16384#64, 16384)] c m heap) : Frozen p m heap :=
  frozen_taken (List.forall_mem_cons.mpr ⟨own.write, List.forall_mem_singleton.mpr stack⟩)
    fun x mine out => (h.keeps x mine out).1

/-- The functions that make a message. -/
theorem maker_frozen (ready : (makerLibrary H).ready s) (reply : (makerLibrary H).reply s t) :
    Frozen p s.mem t.mem := by
  obtain ⟨_, _, entry, site⟩ := ready
  exact string_frozen site.object entry.scratch.2 reply.2.1

/-- `tinyformat::format<int>`. -/
theorem format_frozen (ready : (formatLibrary H).ready s) (reply : (formatLibrary H).reply s t) :
    Frozen p s.mem t.mem := by
  obtain ⟨_, entry, site⟩ := ready
  exact string_frozen site.object entry.scratch.2 reply.2.1

/-- `NodeClock::now`. -/
theorem clock_frozen {shows : Nat → Prop} (ready : (clockLibrary p shows).ready s)
    (reply : (clockLibrary p shows).reply s t) : Frozen p s.mem t.mem :=
  frozen_of reply.2.1 (scratch ready.2)

/-- `_M_need_rehash`. -/
theorem growth_frozen (ready : (growthLibrary p).ready s) (reply : (growthLibrary p).reply s t) :
    Frozen p s.mem t.mem := by
  obtain ⟨_, site⟩ := ready
  refine frozen_of reply.2.1 (List.forall_mem_cons.mpr ⟨?_, scratch site.abi⟩)
  have own := site.own.write
  refine ⟨?_, fun i lt => ?_⟩
  · have := own.1
    dsimp only at this ⊢
    bv_omega
  · have := own.2 (8 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- The string streams. A stream may return its blocks, and these are writable. -/
theorem stream_frozen {M : StreamModel p} (blocks : ∀ m a n, H.block m a n → Span p.writable a n)
    (ready : (streamLibrary H M).ready s) (reply : (streamLibrary H M).reply s t) :
    Frozen p s.mem t.mem := by
  obtain ⟨c, at_, entry, _, args⟩ := ready
  have effect := reply.2 c at_
  have stack : Span p.writable (s.regs 2 - 16384#64) 16384 := entry.scratch.2
  cases c with
  | create =>
    exact frozen_taken (List.forall_mem_cons.mpr
      ⟨args.1.write, List.forall_mem_singleton.mpr stack⟩)
      fun x mine out => (effect.1.keeps x mine out).1
  | print =>
    exact frozen_taken (List.forall_mem_cons.mpr
      ⟨args.1.object.write, List.forall_mem_singleton.mpr stack⟩)
      fun x mine out => (effect.1.keeps x mine out).1
  | text => exact string_frozen args.2.1 stack effect.1
  | destroy =>
    obtain ⟨⟨bs, stream⟩, _⟩ := args
    refine frozen_taken (rs := bs ++ [(s.regs 10, 376), streamStack s.regs]) ?_
      fun x mine out => ((effect bs stream).keeps x mine out).1
    refine List.forall_mem_append.mpr ⟨fun q mem => blocks _ _ _ (stream.live q mem).2.2,
      List.forall_mem_cons.mpr ⟨stream.object.write, List.forall_mem_singleton.mpr stack⟩⟩

end BtcLean.Impl.ISA.RV64.Chain.CoreModel
