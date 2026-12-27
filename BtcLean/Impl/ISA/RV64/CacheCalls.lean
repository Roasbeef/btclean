import BtcLean.Impl.ISA.RV64.AtomicByte
import BtcLean.Impl.ISA.RV64.CacheWorld
import BtcLean.Impl.ISA.RV64.CompareLibrary
import BtcLean.Impl.ISA.RV64.CoreCalling
import BtcLean.Impl.ISA.RV64.CoreShaLibrary

/-!
  # The calls that the code of the signature cache makes on RV64

  The code calls memcmp, memcpy, the lock functions and the atomic operations.

  Checked claims:
  * Each call returns to its caller and changes only the 4 KiB below the stack
    pointer and its target.
-/

namespace BtcLean.Impl.ISA.RV64.CacheTables

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open Core (CacheImports CacheTable)
open CoreSha (Service)
open CoreSpend (Calling CallSite)
open Eval.WitnessHash (below below_eq)
open ShaReply (argument)
open StackBlock (Away Foreign Within spots)

/-- The library has the functions that the code of the signature cache calls. -/
structure Serves (lib : Library) (p : Permissions) (T : CacheTable) (I : CacheImports) :
    Prop where
  /-- memcpy and the functions that hash. -/
  sha : lib.Covers (CoreSha.library p)
  /-- memcmp. -/
  compare : lib.Covers (Compare.library p)
  /-- The lock functions. -/
  locks : lib.Covers (CacheLock.library p T I)
  /-- The atomic operations. -/
  marks : lib.Covers (AtomicByte.library p)

variable {lib : Library} {p : Permissions} {z : Word × Nat} {sp back a b : Word}
  {T : CacheTable} {I : CacheImports} {cell guard : Word} {m : Memory} {g : Nat → Word}
  {u : State} {post : State → Prop} {n : Nat}

/-- The 4 KiB below the stack pointer. -/
abbrev low : Word × Nat := (below.1, 4096)

/-- They can be used. -/
private theorem World.scratch (w : World p z sp T I cell guard m) (room : Within z [low])
    (top : u.regs 2 = sp) :
    Span p.readable (u.regs 2 - 4096) 4096 ∧ Span p.writable (u.regs 2 - 4096) 4096 := by
  rw [top, below_eq]
  exact ⟨part w.read _ _ (room low (by simp)), part w.write _ _ (room low (by simp))⟩

/-- A range outside the stack block misses them. -/
theorem away (h : Away z sp a n) (room : Within z [low]) :
    DisjointRead (sp + low.1) low.2 a n := h.clear room (sp + low.1, low.2) (by simp [spots])

/-- A range that misses them. -/
private theorem under (top : u.regs 2 = sp) (h : DisjointRead (sp + low.1) low.2 a n) :
    CoreSha.Below u a n := by
  unfold CoreSha.Below
  rwa [top, below_eq]

/-- A call of memcmp compares two ranges of `n` bytes. -/
theorem World.compare (w : World p z sp T I cell guard m) (srv : Serves lib p T I)
    (room : Within z [low])
    (call : Calling sp g m CacheTableCode.compare.base back u) (link : back.toNat % 2 = 0)
    (first : u.regs 10 = a) (second : u.regs 11 = b) (len : u.regs 12 = word n)
    (size : (word n).toNat = n)
    (left : Span p.readable a n ∧ DisjointRead (sp + low.1) low.2 a n)
    (right : Span p.readable b n ∧ DisjointRead (sp + low.1) low.2 b n)
    (k : ∀ v, CallSite sp g back v → Changes (spots sp [low]) m v.mem →
      ((v.regs 10 = 0) ↔ argument m a (word n) = argument m b (word n)) → Served p lib post v) :
    Served p lib post u := by
  refine .cover srv.compare (s := u) {
    pc := call.pc
    text := by rw [call.mem]; exact w.linked .compare
    aligned := by rw [call.top]; exact w.aligned
    link := by rw [call.link]; exact link
    scratch := w.scratch room call.top
    left := by rw [first, len, size]; exact ⟨left.1, under call.top left.2⟩
    right := by rw [second, len, size]; exact ⟨right.1, under call.top right.2⟩ } ?_
  rintro v ⟨ret, change, answer, wide⟩
  rw [call.mem, call.top, below_eq] at change
  rw [call.mem, first, second, len, size] at answer
  refine k v (call.returned ret) change ?_
  have same : ∀ x, Core.Memcmp.bytes m x n = argument m x (word n) := by
    intro x
    unfold Core.Memcmp.bytes argument
    rw [size]
  rw [← same, ← same, ← Core.Memcmp.Result.zero answer]
  constructor
  · intro zero; rw [zero]; rfl
  · intro zero
    rw [← wide, zero]
    rfl

/-- A call of memcpy copies `n` bytes. -/
theorem World.copy (w : World p z sp T I cell guard m) (srv : Serves lib p T I)
    (room : Within z [low]) (call : Calling sp g m Service.copy.base back u)
    (link : back.toNat % 2 = 0) (dest : u.regs 10 = a) (source : u.regs 11 = b)
    (len : u.regs 12 = word n) (size : (word n).toNat = n)
    (into : Span p.writable a n ∧ DisjointRead (sp + low.1) low.2 a n)
    (out : Span p.readable b n ∧ DisjointRead (sp + low.1) low.2 b n) (gap : DisjointRead a n b n)
    (k : ∀ v, CallSite sp g back v → Changes (spots sp [low] ++ [(a, n)]) m v.mem →
      argument v.mem a (word n) = argument m b (word n) → v.regs 10 = a → Served p lib post v) :
    Served p lib post u := by
  refine .cover srv.sha (s := u) ⟨Service.copy, {
    pc := call.pc
    text := by rw [call.mem]; exact w.services .copy
    aligned := by rw [call.top]; exact w.aligned
    link := by rw [call.link]; exact link
    scratch := w.scratch room call.top }, ?_, ?_, ?_⟩ ?_
  · rw [dest, len, size]; exact into.1
  · rw [dest, len, size]; exact under call.top into.2
  · unfold CoreSha.Source
    rw [dest, source, len, size]
    exact ⟨out.1, gap, under call.top out.2⟩
  rintro v ⟨ret, reply⟩
  obtain ⟨change, copied, kept⟩ := reply .copy call.pc
  simp only [Service.writes, call.top, below_eq, dest, len, size, call.mem] at change
  rw [dest, source, len, call.mem] at copied
  exact k v (call.returned ret) change copied (kept.trans dest)

/-- A call of a lock function takes or releases the lock. -/
theorem World.locking (w : World p z sp T I cell guard m) (srv : Serves lib p T I)
    (room : Within z [low]) {f : Word} (one : f = I.read ∨ f = I.write ∨ f = I.unlock)
    (call : Calling sp g m f back u) (link : back.toNat % 2 = 0)
    (lock : u.regs 10 = T.lock.1)
    (k : ∀ v, CallSite sp g back v → Changes (spots sp [low] ++ [T.lock]) m v.mem →
      v.regs 10 = 0 → Served p lib post v) : Served p lib post u := by
  have own := w.object 304#64 56 (by decide)
  refine .cover srv.locks (s := u) {
    pc := by rw [call.pc]; exact one
    aligned := by rw [call.top]; exact w.aligned
    link := by rw [call.link]; exact link
    scratch := w.scratch room call.top
    lock := lock
    target := ⟨own.1, own.2.1, under call.top (away own.2.2 room)⟩ } ?_
  rintro v ⟨ret, zero, change⟩
  rw [call.mem, call.top, below_eq] at change
  exact k v (call.returned ret) change zero

/-- A call of an atomic operation changes one mark. -/
theorem World.marking (w : World p z sp T I cell guard m) (srv : Serves lib p T I)
    (room : Within z [low]) {f : CacheTableCode} (one : f ∈ [CacheTableCode.fetchOr, .fetchAnd])
    (call : Calling sp g m f.base back u) (link : back.toNat % 2 = 0)
    (target : Part (u.regs 10, 1) T.markRange)
    (k : ∀ v, CallSite sp g back v → Changes (spots sp [low] ++ [T.markRange]) m v.mem →
      Served p lib post v) : Served p lib post u := by
  have own := w.own T.markRange (by simp)
  have inside {ok : Word → Prop} (h : Span ok T.markRange.1 T.markRange.2) :
      Span ok (u.regs 10) 1 := by
    have hit := target (u.regs 10) (by simp [Hits])
    obtain ⟨i, lt, eq⟩ := hit.offset
    rw [← eq]
    exact h.field i 1 (by omega)
  refine .cover srv.marks (s := u) {
    entry := ⟨f, one, call.pc, call.mem ▸ (w.linked f).1, (w.linked f).2⟩
    aligned := by rw [call.top]; exact w.aligned
    link := by rw [call.link]; exact link
    scratch := w.scratch room call.top
    target := ⟨inside own.1, inside own.2.1, under call.top ?_⟩ } ?_
  · exact ((Apart.of_reads (r := T.markRange) (away own.2.2 room)).mono_right target).reads
  rintro v ⟨ret, change⟩
  rw [call.mem, call.top, below_eq] at change
  refine k v (call.returned ret) (change.parts fun r mem => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact ⟨_, List.mem_cons_self, .refl⟩
  · exact ⟨T.markRange, by simp, target⟩

end BtcLean.Impl.ISA.RV64.CacheTables
