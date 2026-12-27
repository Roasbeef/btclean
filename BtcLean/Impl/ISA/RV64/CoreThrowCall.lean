import BtcLean.Impl.ISA.HeapGrantOwn
import BtcLean.Impl.ISA.RV64.CoreCalling
import BtcLean.Impl.ISA.RV64.CoreStackFrame
import BtcLean.Impl.ISA.RV64.CoreStorage
import BtcLean.Impl.ISA.RV64.CoreThrowLibrary
import BtcLean.Impl.ISA.Slices
import BtcLean.Impl.ISA.X86.CountTests

/-!
  # Calls of the C++ exception runtime from RV64 code

  Each rule takes the facts that a routine has at such a call and gives the
  facts after it.

  Checked claims:
  * A reached call with enough stack is admitted by the contract.
  * Every function keeps the callers' bytes and the account of the storage.
  * `raise`: the two blocks of the exception go to the runtime, and control
    continues where the exception is caught.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (Back)
open X86 (ErrorText)

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell sp back : Word} {mine rs news : List (Word × Nat)}
  {k n depth size : Nat} {g : Nat → Word} {u : State} {post : State → Prop}

/-- The stack that a function of the runtime may change when a routine with
the stack pointer `sp` calls it. -/
def throwRange (s : ThrowService) (sp : Word) : Word × Nat :=
  (sp - BitVec.ofNat 64 s.depth, s.depth)

/-- The same range at the entry of the function. -/
theorem throwScratch_eq {s : ThrowService} (call : Calling sp g m s.base back u) :
    throwScratch s u = [throwRange s sp] := by
  rw [throwScratch, call.top]
  rfl

/-- The range is part of the routine's stack. -/
theorem throwRange_part {s : ThrowService} (frame : StackFrame S depth size sp)
    (fit : s.depth ≤ depth) (small : depth + size < 2 ^ 64) : Part (throwRange s sp) S := by
  refine Part.trans ?_ frame.inside
  have := Part.at_ (s := (sp - BitVec.ofNat 64 depth, depth + size))
    (BitVec.ofNat 64 (depth - s.depth)) s.depth (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; dsimp only; omega)
  have eq : sp - BitVec.ofNat 64 depth + BitVec.ofNat 64 (depth - s.depth) =
      sp - BitVec.ofNat 64 s.depth := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rwa [eq] at this

/-- The range as a list. -/
theorem throwRange_inside {s : ThrowService} (frame : StackFrame S depth size sp)
    (fit : s.depth ≤ depth) (small : depth + size < 2 ^ 64) : ∀ r ∈ [throwRange s sp], Part r S :=
  List.forall_mem_singleton.mpr (throwRange_part frame fit small)

/-- A range apart from the routine's stack is beyond the function's stack. -/
theorem beyond_of {s : ThrowService} (call : Calling sp g m s.base back u)
    (frame : StackFrame S depth size sp) (fit : s.depth ≤ depth) (small : depth + size < 2 ^ 64)
    {a : Word} (away : Apart S (a, n)) : Beyond s u a n := by
  rw [Beyond, call.top]
  exact (away.mono (throwRange_part frame fit small)).reads

/-- The caller continues from every result of the runtime. -/
theorem service {s : ThrowService} (call : Calling sp g m s.base back u)
    (cover : lib.Covers (throwLibrary H F)) (ses : Session p H lib S base cell)
    (frame : StackFrame S depth size sp) (fit : s.depth ≤ depth) (small : depth + size < 2 ^ 64)
    (even : back.toNat % 2 = 0) (needs : s.needs H F u)
    (next : ∀ v, s.effect H F u v → Served p lib post v) : Served p lib post u := by
  have stack := ses.stack (throwRange_part (s := s) frame fit small)
  have entry : AbiEntry p s.depth u := call.entry frame.aligned even stack.1 stack.2
  exact .cover cover ⟨s, call.pc, entry, needs⟩ fun v reply => next v (reply s call.pc)

/-- `__cxa_allocate_exception` returns a new block. -/
theorem newException (cover : lib.Covers (throwLibrary H F)) (ses : Session p H lib S base cell)
    (frame : StackFrame S depth size sp) (fit : 4096 ≤ depth) (small : depth + size < 2 ^ 64)
    (call : Calling sp g m ThrowService.allocate.base back u) (even : back.toNat % 2 = 0)
    (count : u.regs 10 = 16#64) (work : HeapWork H S base u.mem mine (k + 1))
    (trail : HeapTrail H rs start u.mem news)
    (scratch : ∃ r ∈ rs, Part (throwRange .allocate sp) r)
    (next : ∀ v, CallSite sp g back v → H.Keeps [throwRange .allocate sp] u.mem v.mem →
      (v.regs 10).toNat % 16 = 0 → HeapWork H S base v.mem ((v.regs 10, 16) :: mine) k →
      HeapTrail H rs start v.mem ((v.regs 10, 16) :: news) → Served p lib post v) :
    Served p lib post u := by
  refine service call cover ses frame fit small even ⟨count, k, work.room⟩ fun v effect => ?_
  obtain ⟨ret, effect⟩ := effect
  rw [throwScratch_eq call] at effect
  exact next v (call.returned ret) effect.keeps effect.aligned
    ((work.small (by decide)).grant effect (throwRange_inside frame fit small) (by decide))
    (trail.grant effect (List.forall_mem_singleton.mpr scratch))

/-- strlen returns the length of a text. -/
theorem textLength (cover : lib.Covers (throwLibrary H F)) (ses : Session p H lib S base cell)
    (frame : StackFrame S depth size sp) (fit : 4096 ≤ depth) (small : depth + size < 2 ^ 64)
    (call : Calling sp g m ThrowService.length.base back u) (even : back.toNat % 2 = 0)
    {text : List UInt8} (holds : CText p u.mem (u.regs 10) text)
    (away : Apart S (u.regs 10, text.length + 1))
    (next : ∀ v, CallSite sp g back v → Changes [throwRange .length sp] u.mem v.mem →
      v.regs 10 = word text.length → Served p lib post v) : Served p lib post u := by
  refine service call cover ses frame fit small even
    ⟨text, holds, beyond_of call frame fit small away⟩ fun v effect => ?_
  obtain ⟨ret, keep, count⟩ := effect
  rw [throwScratch_eq call] at keep
  exact next v (call.returned ret) keep (count text holds)

/-- memcpy fills a block of the routine. -/
theorem copyText (ses : Session p H lib S base cell) (frame : StackFrame S depth size sp)
    (fit : (18446744073709547520#64 + BitVec.ofNat 64 depth).toNat + 4096 ≤ depth + size)
    (call : Calling sp g m HeapService.copy.base back u) (even : back.toNat % 2 = 0)
    {src dst : Word} (work : HeapWork H S base u.mem mine k) (short : n < 2 ^ 64)
    (to_ : u.regs 10 = dst) (from_ : u.regs 11 = src) (count : u.regs 12 = word n)
    (inside : ∃ q ∈ mine, Part (dst, n) q) (read : Span p.readable src n)
    (away : Apart S (src, n)) (own : H.Owned base src n)
    (next : ∀ v, CallSite sp g back v → Changes [(dst, n), callRange sp] u.mem v.mem →
      ShaReply.argument v.mem dst (word n) = ShaReply.argument u.mem src (word n) →
      HeapWork H S base v.mem mine k → Served p lib post v) : Served p lib post u := by
  have value : (word n).toNat = n := X86.Counts.value short
  obtain ⟨q, mem, part⟩ := inside
  have range : callRange sp = (sp - 4096, 4096) := by
    rw [callRange, ← callStack_eq]
    rfl
  have stack := frame.scratch (by omega) _ (List.mem_singleton_self _)
  rw [range] at stack
  refine call.storage ses.cover (frame.room ses) fit even ?_ fun v site effect => ?_
  · simp only [HeapService.needs, Copying, count, value, to_, from_, call.top]
    exact ⟨⟨read, ses.writable work (r := (dst, n)) ⟨q, List.mem_cons_of_mem _ mem, part⟩,
      (away.mono stack).reads, ((work.away q mem).mono part).symm.mono stack |>.reads⟩,
      ((work.foreign (r := (src, n)) own mem).mono part).reads⟩
  · obtain ⟨keep, bytes, -⟩ := effect
    rw [count, value, call.scratch, to_] at keep
    rw [count, value, to_, from_] at bytes
    refine next v site keep (slice_congr short bytes)
      (work.changes keep (List.forall_mem_cons.mpr
        ⟨⟨q, List.mem_cons_of_mem _ mem, part⟩, List.forall_mem_singleton.mpr
          ⟨S, List.mem_cons_self, frame.slot _ _ (by omega)⟩⟩))

/-- The constructor of `std::runtime_error` copies the text of a string to
a block of its own. -/
theorem describe (cover : lib.Covers (throwLibrary H F)) (ses : Session p H lib S base cell)
    (frame : StackFrame S depth size sp) (fit : 4096 ≤ depth) (small : depth + size < 2 ^ 64)
    (call : Calling sp g m ThrowService.describe.base back u) (even : back.toNat % 2 = 0)
    {obj str text : Word} (work : HeapWork H S base u.mem mine (k + 1))
    (trail : HeapTrail H rs start u.mem news) (scratch : ∃ r ∈ rs, Part (throwRange .describe sp) r)
    (at_ : u.regs 10 = obj) (from_ : u.regs 11 = str) (level : obj.toNat % 16 = 0)
    (levelStr : str.toNat % 8 = 0) (mem : (obj, 16) ∈ mine) (known : (obj, 16) ∈ news)
    (block : (text, n + 1) ∈ mine) (other : Apart (obj, 16) (text, n + 1))
    (first : readLE u.mem str 8 = text) (count : readLE u.mem (str + 8#64) 8 = word n)
    (short : n ≤ 1024) (inside : Part (str, 16) S)
    (gap : Apart (throwRange .describe sp) (str, 16))
    (next : ∀ v rep, CallSite sp g back v →
      H.Keeps [(obj, 16), throwRange .describe sp] u.mem v.mem → ErrorText H v.mem obj rep n →
      HeapWork H S base v.mem ((rep, n + 25) :: mine) k →
      HeapTrail H rs start v.mem ((rep, n + 25) :: news) → Served p lib post v) :
    Served p lib post u := by
  have away := work.away _ mem
  have own : H.Owned u.mem obj 16 := Heap.block_owned (work.live _ mem)
  refine service call cover ses frame fit small even ?_ fun v effect => ?_
  · simp only [ThrowService.needs, at_, from_, first]
    refine ⟨level, own, ses.writable work (r := (obj, 16)) ⟨_, List.mem_cons_of_mem _ mem, .refl⟩,
      beyond_of call frame fit small away.symm, levelStr, (ses.stack inside).1, ?_,
      (away.mono_right inside).reads, ⟨n, short, count, ?_, ?_, ?_⟩, k, work.room⟩
    · rw [Beyond, call.top]
      exact gap.reads
    · exact ses.readable work (r := (text, n)) ⟨_, List.mem_cons_of_mem _ block, .head (by omega)⟩
    · exact beyond_of call frame fit small ((work.away _ block).mono (.head (by omega))).symm
    · exact (other.mono_right (.head (by omega))).reads
  · obtain ⟨ret, effect⟩ := effect
    obtain ⟨rep, grant, text⟩ := effect n short (by rw [from_]; exact count)
    rw [throwScratch_eq call, at_] at grant
    rw [at_] at text
    exact next v rep (call.returned ret) grant.keeps text
      ((work.small (by omega)).grantOwn grant (List.forall_mem_cons.mpr
        ⟨⟨_, List.mem_cons_of_mem _ mem, .refl⟩,
        fun r own => ⟨S, List.mem_cons_self,
          throwRange_inside (s := .describe) frame fit small r own⟩⟩) (by omega))
      (trail.grantOwn grant (List.forall_mem_cons.mpr
        ⟨⟨_, List.mem_append_right _ known, .refl⟩, List.forall_mem_singleton.mpr
          (scratch.imp fun _ h => ⟨List.mem_append_left _ h.1, h.2⟩)⟩))

/-- `__cxa_throw` continues in the function that catches the exception. The
two blocks of the exception go to the runtime. -/
theorem raise (cover : lib.Covers (throwLibrary H F)) (ses : Session p H lib S base cell)
    (frame : StackFrame S depth size sp) (fit : 16384 ≤ depth) (small : depth + size < 2 ^ 64)
    (call : Calling sp g m ThrowService.raise.base back u) (even : back.toNat % 2 = 0)
    {obj rep pad : Word} {there : Nat → Word}
    (work : HeapWork H S base u.mem ((rep, n + 25) :: (obj, 16) :: mine) k)
    (trail : HeapTrail H rs start u.mem news)
    (scratch : ∃ r ∈ rs, Part (throwRange .raise sp) r)
    (known : (rep, n + 25) ∈ news ∧ (obj, 16) ∈ news) (error : NumberError H u.mem obj rep n)
    (at_ : u.regs 10 = obj) (type : u.regs 11 = coreRV64NumberErrorType)
    (end_ : u.regs 12 = coreRV64NumberErrorEnd) (tables : TablesLoaded p u.mem)
    (caught : caughtAt u = some (pad, there))
    (read : Span p.readable (u.regs 2) (there 2 - u.regs 2).toNat)
    (next : ∀ v, Raised F v pad there → HeapWork H S base v.mem mine k →
      HeapTrail H rs start v.mem news → Served p lib post v) : Served p lib post u := by
  refine service call cover ses frame fit small even
    ⟨⟨rep, n, at_ ▸ error⟩, type, end_, tables, pad, there, caught, read⟩ fun v effect => ?_
  obtain ⟨raised, mid, first, second⟩ := effect pad there rep n caught (at_ ▸ error)
  rw [throwScratch_eq call] at first second
  rw [at_] at second
  have inside := throwRange_inside (s := .raise) frame fit small
  exact next v raised ((work.release first inside).release second inside)
    ((trail.release first (List.forall_mem_singleton.mpr scratch)
      ⟨_, List.mem_append_right _ known.1, .refl⟩).release second
        (List.forall_mem_singleton.mpr scratch) ⟨_, List.mem_append_right _ known.2, .refl⟩)

/-- `__cxa_begin_catch` starts the handler. -/
theorem beginCatch (cover : lib.Covers (throwLibrary H F)) (ses : Session p H lib S base cell)
    (frame : StackFrame S depth size sp) (fit : 4096 ≤ depth) (small : depth + size < 2 ^ 64)
    (call : Calling sp g m ThrowService.begin.base back u) (even : back.toNat % 2 = 0)
    (raised : F.raised u.mem (u.regs 10))
    (next : ∀ v, CallSite sp g back v → H.Quiet [throwRange .begin sp] u.mem v.mem →
      F.caught v.mem → Served p lib post v) : Served p lib post u := by
  refine service call cover ses frame fit small even raised fun v effect => ?_
  obtain ⟨ret, quiet, caught⟩ := effect
  rw [throwScratch_eq call] at quiet
  exact next v (call.returned ret) quiet caught

/-- `__cxa_end_catch` destroys the exception. -/
theorem endCatch (cover : lib.Covers (throwLibrary H F)) (ses : Session p H lib S base cell)
    (frame : StackFrame S depth size sp) (fit : 4096 ≤ depth) (small : depth + size < 2 ^ 64)
    (call : Calling sp g m ThrowService.finish.base back u) (even : back.toNat % 2 = 0)
    (caught : F.caught u.mem)
    (next : ∀ v, CallSite sp g back v → H.Quiet [throwRange .finish sp] u.mem v.mem →
      Served p lib post v) : Served p lib post u := by
  refine service call cover ses frame fit small even caught fun v effect => ?_
  obtain ⟨ret, quiet⟩ := effect
  rw [throwScratch_eq call] at quiet
  exact next v (call.returned ret) quiet

end BtcLean.Impl.ISA.RV64.CoreSpend
