import BtcLean.Impl.ISA.RV64.Chain.CoreModel.Kept
import BtcLean.Impl.ISA.X86.Chain.ClockLibrary
import BtcLean.Impl.ISA.X86.Chain.HashPairs
import BtcLean.Impl.ISA.X86.Chain.HeaderTable.GrowthLibrary
import BtcLean.Impl.ISA.X86.Chain.MessageLibrary
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls
import BtcLean.Impl.ISA.X86.Chain.StreamLibrary
import BtcLean.Impl.ISA.X86.Chain.TextLength
import BtcLean.Impl.ISA.X86.Chain.TreeLibrary
import BtcLean.Impl.ISA.X86.CompareLibrary
import BtcLean.Impl.ISA.X86.CoreShaLibrary

/-!
  # The outside functions on x86-64 change writable bytes only

  Each contract lists the ranges that a function may change. Its caller has
  the right to write them.

  Checked claims:
  * `byte_frozen`, `compare_frozen`, `heap_frozen`, `text_frozen`, `tree_frozen`, `sha_frozen`,
    `pair_frozen`, `maker_frozen`, `clock_frozen`, `format_frozen`, `growth_frozen` and
    `stream_frozen`: the other bytes keep their values.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CoreModel

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Chain (Since StreamModel)
open BtcLean.Impl.ISA.RV64.Chain.CoreModel (frozen_of frozen_taken)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {H : Heap (UserData p)} {s t : State} {m heap : Memory} {a : Word}
  {n k d : Nat}

private theorem stacked (h : SysVEntry p d s) :
    ∀ r ∈ [(s.regs 4 - BitVec.ofNat 64 d, d)], Span (user p).writable r.1 r.2 := by
  intro r mem
  obtain rfl := List.mem_singleton.mp mem
  exact h.scratch.2

private theorem shorter {permit : Word → Prop} (h : Span permit a n) (le : k ≤ n) :
    Span permit a k := ⟨by have := h.1; omega, fun i lt => h.2 i (by omega)⟩

/-- `memcpy`, `memmove` and `memset`. -/
theorem byte_frozen (ready : (byteLibrary p).ready s) (reply : (byteLibrary p).reply s t) :
    Frozen (user p) s.mem t.mem := by
  obtain ⟨entry, target, kind⟩ := ready
  have own : ∀ r ∈ [(s.regs 7, (s.regs 2).toNat), scratch s], Span (user p).writable r.1 r.2 :=
    List.forall_mem_cons.mpr ⟨target.1, stacked entry⟩
  rcases kind with ⟨at_, _⟩ | ⟨at_, _⟩ | at_
  · exact frozen_of (reply.2.1 (.inl at_)).1 own
  · exact frozen_of (reply.2.1 (.inr at_)).1 own
  · exact frozen_of (reply.2.2 at_).1 own

/-- `memcmp`. -/
theorem compare_frozen (ready : (compareLibrary p).ready s) (reply : (compareLibrary p).reply s t) :
    Frozen (user p) s.mem t.mem := frozen_of reply.2.1 (stacked ready.2.1)

/-- The allocator, if its blocks are writable. -/
theorem heap_frozen (blocks : ∀ m a n, H.block m a n → Span (user p).writable a n)
    (ready : (heapLibrary (native H)).ready s) (reply : (heapLibrary (native H)).reply s t) :
    Frozen (user p) s.mem t.mem := by
  obtain ⟨k, at_, entry, needs⟩ := ready
  have effect := reply.2 k at_
  have stack : ∀ r ∈ heapScratch s, Span (user p).writable r.1 r.2 := stacked entry
  cases k with
  | malloc | new => exact frozen_taken (H := H) stack effect.kept
  | realloc =>
    obtain ⟨_, _, _, n, block⟩ := needs
    exact frozen_taken (H := H) (List.forall_mem_cons.mpr ⟨blocks s.mem (s.regs 7) n block, stack⟩)
      (effect n block).kept
  | free =>
    obtain ⟨n, block⟩ := needs
    exact frozen_taken (H := H) (List.forall_mem_cons.mpr ⟨blocks s.mem (s.regs 7) n block, stack⟩)
      (effect n block).kept
  | delete =>
    exact frozen_taken (H := H) (List.forall_mem_cons.mpr ⟨blocks s.mem (s.regs 7) _ needs, stack⟩)
      effect.kept
  | move => exact frozen_of effect.1 (List.forall_mem_cons.mpr ⟨needs.2.1, stack⟩)

/-- `strlen`. -/
theorem text_frozen (ready : (textLibrary p).ready s) (reply : (textLibrary p).reply s t) :
    Frozen (user p) s.mem t.mem := frozen_of reply.2.1 (stacked ready.2.1)

/-- The tree functions. -/
theorem tree_frozen (ready : (treeLibrary p).ready s) (reply : (treeLibrary p).reply s t) :
    Frozen (user p) s.mem t.mem := by
  obtain ⟨entry, ⟨at_, _⟩ | ⟨at_, tree, xs, ys, step⟩⟩ := ready
  · exact frozen_of (reply.2.1 at_).1 (stacked entry)
  · refine frozen_of (reply.2.2 at_ tree xs ys step).1 fun r mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact entry.scratch.2
    · obtain ⟨x, own, rfl⟩ := List.mem_map.mp mem
      exact (step.own.own x own).write

/-- The hash functions. -/
theorem sha_frozen (ready : (CoreSha.library p).ready s) (reply : (CoreSha.library p).reply s t) :
    Frozen (user p) s.mem t.mem := by
  obtain ⟨k, entry, needs⟩ := ready
  have stack := entry.scratch.2
  have object := entry.receiver.2.1
  refine frozen_of (reply.2 k entry.pc).1 fun r mem => ?_
  cases k <;> simp only [CoreSha.Service.writes, List.mem_cons, List.not_mem_nil, or_false] at mem
  case finalize =>
    rcases mem with rfl | rfl | rfl
    · exact stack
    · exact object
    · exact needs.1
  all_goals rcases mem with rfl | rfl
  all_goals first | exact stack | exact object

/-- The double hash of pairs. -/
theorem pair_frozen (ready : (pairLibrary p).ready s) (reply : (pairLibrary p).reply s t) :
    Frozen (user p) s.mem t.mem :=
  frozen_of reply.2.1 (List.forall_mem_cons.mpr
    ⟨shorter ready.2.2.2.2.2.1 (by dsimp only; omega), stacked ready.2.1⟩)

private theorem string_frozen {c : Nat} (own : Owned (reads p) (writes p) 8 (a, 32))
    (stack : Span (user p).writable (s.regs 4 - 16384#64) 16384)
    (h : Since H [] [(a, 32), (s.regs 4 - 16384#64, 16384)] c m heap) : Frozen (user p) m heap :=
  frozen_taken (List.forall_mem_cons.mpr ⟨own.write, List.forall_mem_singleton.mpr stack⟩)
    fun x mine out => (h.keeps x mine out).1

/-- The functions that make a message. -/
theorem maker_frozen (ready : (makerLibrary H).ready s) (reply : (makerLibrary H).reply s t) :
    Frozen (user p) s.mem t.mem := by
  obtain ⟨_, _, entry, site⟩ := ready
  exact string_frozen site.object entry.scratch.2 reply.2.1

/-- `tinyformat::format<int>`. -/
theorem format_frozen (ready : (formatLibrary H).ready s) (reply : (formatLibrary H).reply s t) :
    Frozen (user p) s.mem t.mem := by
  obtain ⟨_, entry, site⟩ := ready
  exact string_frozen site.object entry.scratch.2 reply.2.1

/-- `NodeClock::now`. -/
theorem clock_frozen {shows : Nat → Prop} (ready : (clockLibrary p shows).ready s)
    (reply : (clockLibrary p shows).reply s t) : Frozen (user p) s.mem t.mem :=
  frozen_of reply.2.1 (stacked ready.2)

/-- `_M_need_rehash`. -/
theorem growth_frozen (ready : (growthLibrary p).ready s) (reply : (growthLibrary p).reply s t) :
    Frozen (user p) s.mem t.mem := by
  obtain ⟨_, site⟩ := ready
  refine frozen_of reply.2.1 (List.forall_mem_cons.mpr ⟨?_, stacked site.abi⟩)
  have own := site.own.write
  refine ⟨?_, fun i lt => ?_⟩
  · have := own.1
    dsimp only at this ⊢
    bv_omega
  · have := own.2 (8 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- The string streams. A stream may return its blocks, and these are writable. -/
theorem stream_frozen {M : StreamModel (user p)}
    (blocks : ∀ m a n, H.block m a n → Span (user p).writable a n)
    (ready : (streamLibrary H M).ready s) (reply : (streamLibrary H M).reply s t) :
    Frozen (user p) s.mem t.mem := by
  obtain ⟨c, at_, entry, _, args⟩ := ready
  have effect := reply.2 c at_
  have stack : Span (user p).writable (s.regs 4 - 16384#64) 16384 := entry.scratch.2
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
    refine frozen_taken (rs := bs ++ [(s.regs 7, 376), streamStack s.regs]) ?_
      fun x mine out => ((effect bs stream).keeps x mine out).1
    exact List.forall_mem_append.mpr ⟨fun q mem => blocks _ _ _ (stream.live q mem).2.2,
      List.forall_mem_cons.mpr ⟨stream.object.write, List.forall_mem_singleton.mpr stack⟩⟩

end BtcLean.Impl.ISA.X86.Chain.CoreModel
