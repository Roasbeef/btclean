import BtcLean.Impl.ISA.HeapGrantOwn
import BtcLean.Impl.ISA.Slices
import BtcLean.Impl.ISA.X86.CountTests
import BtcLean.Impl.ISA.X86.StackFrame
import BtcLean.Impl.ISA.X86.ThrowLibrary

/-!
  # Calls of the C++ exception runtime from x86-64 code

  Each rule takes the facts that a routine has at such a call and gives the
  facts after it.

  Checked claims:
  * A reached call with enough stack is admitted by the contract.
  * Every function keeps the callers' bytes and the account of the storage.
  * `raise`: the two blocks of the exception go to the runtime, and control
    continues where the exception is caught.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open CoreSha (Back)

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs sp back : Word} {mine rs news : List (Word × Nat)}
  {k n depth size : Nat} {g : Nat → Word} {u : State} {post : State → Prop}

/-- The stack that a function of the runtime may change when a routine with
the stack pointer `sp` calls it. -/
def throwRange (s : ThrowService) (sp : Word) : Word × Nat :=
  (sp - 8#64 - BitVec.ofNat 64 s.depth, s.depth)

/-- The same range at the entry of the function. -/
theorem throwScratch_eq {s : ThrowService} (call : Calling sp fs g m s.base back u) :
    throwScratch s u = [throwRange s sp] := by
  rw [throwScratch, call.top]
  rfl

/-- The range and the return link are part of the routine's stack. -/
theorem throwRange_part {s : ThrowService} (frame : StackFrame S depth size sp)
    (fit : s.depth + 8 ≤ depth) (small : depth + size < 2 ^ 47) :
    Part (sp - 8#64 - BitVec.ofNat 64 s.depth, s.depth + 8) S := by
  refine Part.trans ?_ frame.inside
  have := Part.at_ (s := (sp - BitVec.ofNat 64 depth, depth + size))
    (BitVec.ofNat 64 (depth - 8 - s.depth)) (s.depth + 8) (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; dsimp only; omega)
  have eq : sp - BitVec.ofNat 64 depth + BitVec.ofNat 64 (depth - 8 - s.depth) =
      sp - 8#64 - BitVec.ofNat 64 s.depth := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rwa [eq] at this

/-- The range alone. -/
theorem throwRange_inside {s : ThrowService} (frame : StackFrame S depth size sp)
    (fit : s.depth + 8 ≤ depth) (small : depth + size < 2 ^ 47) :
    ∀ r ∈ [throwRange s sp], Part r S :=
  List.forall_mem_singleton.mpr ((Part.head (by omega)).trans (throwRange_part frame fit small))

/-- A range apart from the routine's stack is beyond the function's stack. -/
theorem beyond_of {s : ThrowService} (call : Calling sp fs g m s.base back u)
    (frame : StackFrame S depth size sp) (fit : s.depth + 8 ≤ depth)
    (small : depth + size < 2 ^ 47) {a : Word} (away : Apart S (a, n)) : Beyond s u a n := by
  rw [Beyond, call.top]
  exact (away.mono (throwRange_part frame fit small)).reads

/-- The caller continues from every result of the runtime. -/
theorem service {s : ThrowService} (call : Calling sp fs g m s.base back u)
    (cover : lib.Covers (throwLibrary H F)) (ses : Session p H lib S base fs)
    (frame : StackFrame S depth size sp) (fit : s.depth + 8 ≤ depth)
    (small : depth + size < 2 ^ 47) (df : u.directionFlag = false) (user : back.toNat < 2 ^ 47)
    (needs : s.needs H F u) (next : ∀ v, s.effect H F u v → Served p lib post v) :
    Served p lib post u := by
  have part := throwRange_part frame fit small
  have entry : SysVEntry p s.depth u :=
    call.entry df frame.aligned user (span_part ses.read part (by dsimp only; omega))
      (span_part ses.write part (by dsimp only; omega))
  exact .cover cover ⟨s, call.pc, entry, needs⟩ fun v reply => next v (reply s call.pc)

/-- `__cxa_allocate_exception` returns a new block. -/
theorem newException (cover : lib.Covers (throwLibrary H F)) (ses : Session p H lib S base fs)
    (frame : StackFrame S depth size sp) (fit : 4104 ≤ depth) (small : depth + size < 2 ^ 47)
    (call : Calling sp fs g m ThrowService.allocate.base back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (count : u.regs 7 = 16#64)
    (work : HeapWork H S base u.mem mine (k + 1)) (trail : HeapTrail H rs start u.mem news)
    (scratch : ∃ r ∈ rs, Part (throwRange .allocate sp) r)
    (next : ∀ v, CallSite sp fs g back v → H.Keeps [throwRange .allocate sp] u.mem v.mem →
      HeapWork H S base v.mem ((v.regs 0, 16) :: mine) k →
      HeapTrail H rs start v.mem ((v.regs 0, 16) :: news) → Served p lib post v) :
    Served p lib post u := by
  refine service call cover ses frame fit small df user ⟨count, k, work.room⟩ fun v effect => ?_
  obtain ⟨ret, effect⟩ := effect
  rw [throwScratch_eq call] at effect
  exact next v (call.returned ret) effect.keeps
    ((work.small (by decide)).grant effect (throwRange_inside frame fit small) (by decide))
    (trail.grant effect (List.forall_mem_singleton.mpr scratch))

/-- strlen returns the length of a text. -/
theorem textLength (cover : lib.Covers (throwLibrary H F)) (ses : Session p H lib S base fs)
    (frame : StackFrame S depth size sp) (fit : 4104 ≤ depth) (small : depth + size < 2 ^ 47)
    (call : Calling sp fs g m ThrowService.length.base back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) {text : List UInt8} (holds : CText p u.mem (u.regs 7) text)
    (away : Apart S (u.regs 7, text.length + 1))
    (next : ∀ v, CallSite sp fs g back v → Changes [throwRange .length sp] u.mem v.mem →
      v.regs 0 = word text.length → Served p lib post v) : Served p lib post u := by
  refine service call cover ses frame fit small df user
    ⟨text, holds, beyond_of call frame fit small away⟩ fun v effect => ?_
  obtain ⟨ret, keep, count⟩ := effect
  rw [throwScratch_eq call] at keep
  exact next v (call.returned ret) keep (count text holds)

/-- memcpy fills a block of the routine. -/
theorem copyText (cover : lib.Covers (throwLibrary H F)) (ses : Session p H lib S base fs)
    (frame : StackFrame S depth size sp) (fit : 4104 ≤ depth) (small : depth + size < 2 ^ 47)
    (call : Calling sp fs g m ThrowService.copy.base back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) {src dst : Word} (work : HeapWork H S base u.mem mine k)
    (short : n < 2 ^ 47) (to_ : u.regs 7 = dst) (from_ : u.regs 6 = src)
    (count : u.regs 2 = word n) (inside : ∃ q ∈ mine, Part (dst, n) q)
    (read : UserSpan p.readable src n) (away : Apart S (src, n)) (own : H.Owned base src n)
    (next : ∀ v, CallSite sp fs g back v →
      Changes [(dst, n), throwRange .copy sp] u.mem v.mem →
      ShaReply.argument v.mem dst (word n) = ShaReply.argument u.mem src (word n) →
      HeapWork H S base v.mem mine k → Served p lib post v) : Served p lib post u := by
  have value : (word n).toNat = n := Counts.value (by omega)
  obtain ⟨q, mem, part⟩ := inside
  refine service call cover ses frame fit small df user ?_ fun v effect => ?_
  · simp only [ThrowService.needs, count, value, to_, from_]
    exact ⟨read, ses.writable work (r := (dst, n)) ⟨q, List.mem_cons_of_mem _ mem, part⟩ short,
      ((work.foreign (r := (src, n)) own mem).mono part).reads,
      beyond_of call frame fit small away,
      beyond_of call frame fit small ((work.away q mem).mono part).symm⟩
  · obtain ⟨ret, keep, bytes⟩ := effect
    rw [count, value, throwScratch_eq call, to_] at keep
    rw [count, value, to_, from_] at bytes
    refine next v (call.returned ret) keep (slice_congr (by omega) bytes)
      (work.changes keep (List.forall_mem_cons.mpr
        ⟨⟨q, List.mem_cons_of_mem _ mem, part⟩, fun r own => ⟨S, List.mem_cons_self,
          throwRange_inside (s := .copy) frame fit small r own⟩⟩))

/-- The constructor of `std::runtime_error` copies the text of a string to
a block of its own. -/
theorem describe (cover : lib.Covers (throwLibrary H F)) (ses : Session p H lib S base fs)
    (frame : StackFrame S depth size sp) (fit : 4104 ≤ depth) (small : depth + size < 2 ^ 47)
    (call : Calling sp fs g m ThrowService.describe.base back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) {obj str text : Word}
    (work : HeapWork H S base u.mem mine (k + 1)) (trail : HeapTrail H rs start u.mem news)
    (scratch : ∃ r ∈ rs, Part (throwRange .describe sp) r)
    (at_ : u.regs 7 = obj) (from_ : u.regs 6 = str) (mem : (obj, 16) ∈ mine)
    (known : (obj, 16) ∈ news) (block : (text, n + 1) ∈ mine)
    (other : Apart (obj, 16) (text, n + 1))
    (first : readLE u.mem str 8 = text) (count : readLE u.mem (str + 8#64) 8 = word n)
    (short : n ≤ 1024) (inside : Part (str, 16) S)
    (gap : Apart (sp - 8#64 - BitVec.ofNat 64 4096, 4104) (str, 16))
    (next : ∀ v rep, CallSite sp fs g back v →
      H.Keeps [(obj, 16), throwRange .describe sp] u.mem v.mem → ErrorText H v.mem obj rep n →
      HeapWork H S base v.mem ((rep, n + 25) :: mine) k →
      HeapTrail H rs start v.mem ((rep, n + 25) :: news) → Served p lib post v) :
    Served p lib post u := by
  have away := work.away _ mem
  have own : H.Owned u.mem obj 16 := Heap.block_owned (work.live _ mem)
  refine service call cover ses frame fit small df user ?_ fun v effect => ?_
  · simp only [ThrowService.needs, at_, from_, first]
    refine ⟨own, ses.writable work (r := (obj, 16)) ⟨_, List.mem_cons_of_mem _ mem, .refl⟩
        (show 16 < 2 ^ 47 by decide), beyond_of call frame fit small away.symm,
      span_part ses.read inside (show 16 < 2 ^ 47 by decide), ?_, (away.mono_right inside).reads,
      ⟨n, short, count, ?_, ?_, ?_⟩, k, work.room⟩
    · rw [Beyond, call.top]
      exact gap.reads
    · exact ses.readable work (r := (text, n)) ⟨_, List.mem_cons_of_mem _ block,
        .head (by omega)⟩ (by dsimp only; omega)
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
theorem raise (cover : lib.Covers (throwLibrary H F)) (ses : Session p H lib S base fs)
    (frame : StackFrame S depth size sp) (fit : 16392 ≤ depth) (small : depth + size < 2 ^ 47)
    (call : Calling sp fs g m ThrowService.raise.base back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) {obj rep pad : Word} {there : Nat → Word}
    (work : HeapWork H S base u.mem ((rep, n + 25) :: (obj, 16) :: mine) k)
    (trail : HeapTrail H rs start u.mem news)
    (scratch : ∃ r ∈ rs, Part (throwRange .raise sp) r)
    (known : (rep, n + 25) ∈ news ∧ (obj, 16) ∈ news) (error : NumberError H u.mem obj rep n)
    (at_ : u.regs 7 = obj) (type : u.regs 6 = coreAMD64NumberErrorType)
    (end_ : u.regs 2 = coreAMD64NumberErrorEnd) (tables : TablesLoaded p u.mem)
    (caught : caughtAt u = some (pad, there))
    (read : UserSpan p.readable (u.regs 4) (there 4 - u.regs 4).toNat)
    (next : ∀ v, Raised F u v pad there → HeapWork H S base v.mem mine k →
      HeapTrail H rs start v.mem news → Served p lib post v) : Served p lib post u := by
  refine service call cover ses frame fit small df user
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
theorem beginCatch (cover : lib.Covers (throwLibrary H F)) (ses : Session p H lib S base fs)
    (frame : StackFrame S depth size sp) (fit : 4104 ≤ depth) (small : depth + size < 2 ^ 47)
    (call : Calling sp fs g m ThrowService.begin.base back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (raised : F.raised u.mem (u.regs 7))
    (next : ∀ v, CallSite sp fs g back v → H.Quiet [throwRange .begin sp] u.mem v.mem →
      F.caught v.mem → Served p lib post v) : Served p lib post u := by
  refine service call cover ses frame fit small df user raised fun v effect => ?_
  obtain ⟨ret, quiet, caught⟩ := effect
  rw [throwScratch_eq call] at quiet
  exact next v (call.returned ret) quiet caught

/-- `__cxa_end_catch` destroys the exception. -/
theorem endCatch (cover : lib.Covers (throwLibrary H F)) (ses : Session p H lib S base fs)
    (frame : StackFrame S depth size sp) (fit : 4104 ≤ depth) (small : depth + size < 2 ^ 47)
    (call : Calling sp fs g m ThrowService.finish.base back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (caught : F.caught u.mem)
    (next : ∀ v, CallSite sp fs g back v → H.Quiet [throwRange .finish sp] u.mem v.mem →
      Served p lib post v) : Served p lib post u := by
  refine service call cover ses frame fit small df user caught fun v effect => ?_
  obtain ⟨ret, quiet⟩ := effect
  rw [throwScratch_eq call] at quiet
  exact next v (call.returned ret) quiet

end BtcLean.Impl.ISA.X86.CheckSig
