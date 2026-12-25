import BtcLean.Impl.ISA.Core.HashKind
import BtcLean.Impl.ISA.RV64.CoreEvalHashCall
import BtcLean.Impl.ISA.RV64.CoreEvalTemp

/-!
  # The digests of the hash opcodes on RV64

  The contexts and the inner digests are slots of the frame. The result goes
  to the block of a temporary vector.

  Checked claims:
  * Each call to a hash class keeps the state of the interpreter and the
    temporary vector.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell old out a b pc back o q : Word} {E : EvalCall}
  {mine os zs : List (Word × Nat)} {k n j w room cap : Nat} {last bytes msg : List UInt8}
  {rows : List StackRow} {g : Nat → Word} {u : State} {post : State → Prop} {c : Hasher}

/-- The slots that a digest changes. -/
def digestSlots : List (Word × Nat) := (18446744073709547520#64, 4096) :: hashSlots

/-- The storage while a digest runs: the state and the result vector. -/
def Digesting (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (E : EvalCall) (mine : List (Word × Nat)) (k : Nat) (m : Memory) (n : Nat) (old : Word)
    (room : Nat) (last : List UInt8) (out : Word) (cap : Nat) (rows : List StackRow) (b : Word)
    (w : Nat) (bytes : List UInt8) : Prop :=
  Stage H S base start E mine k m n old room last out cap rows [(b, w)] ∧
    ByteVector m (E.sp + 816#64) b w bytes ∧ bytes.length = w

/-- The place of the code that computes the digest of an opcode. -/
def digestPlace : HashKind → Nat
  | .ripemd160 => 12364
  | .sha1 => 12400
  | .sha256 => 12548
  | .hash160 => 12938
  | .hash256 => 13082

/-- The code of an opcode leaves the digest of the top element in the block of
the result. -/
def DigestRuns (c : HashKind) : Prop :=
  ∀ {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base start : Memory}
    {cell old out b : Word} {E : EvalCall} {mine : List (Word × Nat)} {k n room cap : Nat}
    {last bytes : List UInt8} {rows : List StackRow} {row : StackRow} {u : State}
    {post : State → Prop},
    HashCode p lib → EvalFixed p H lib S base start cell E →
    Digesting p H S base start E mine k u.mem n old room last out cap (rows ++ [row]) b c.width
      bytes →
    EvalSite E (evalEntry + word (digestPlace c)) u → u.regs 20 = nextPlace out rows →
    (∀ v, EvalSite E (evalEntry + 1812) v →
      Digesting p H S base start E mine k v.mem n old room last out cap (rows ++ [row]) b c.width
        (c.digest row.bytes) → Served p lib post v) → Served p lib post u

/-- Changes in some slots are changes in more slots. -/
private theorem more (keep : Changes (spots E.sp os) m heap) (sub : ∀ z ∈ os, z ∈ zs) :
    Changes (spots E.sp zs) m heap :=
  keep.mono fun _ mem => by
    obtain ⟨z, own, rfl⟩ := List.mem_map.mp mem
    exact List.mem_map.mpr ⟨z, sub z own, rfl⟩

/-- Steps in the slots of the digests keep both. -/
theorem Digesting.keep
    (h : Digesting p H S base start E mine k m n old room last out cap rows b w bytes)
    (fixed : EvalFixed p H lib S base start cell E) (keep : Changes (spots E.sp os) m heap)
    (sub : ∀ z ∈ os, z ∈ digestSlots) :
    Digesting p H S base start E mine k heap n old room last out cap rows b w bytes := by
  have keep := more keep sub
  refine ⟨h.1.changes fixed keep (by decide) (by decide), h.1.vectorSlots fixed h.2.1 (by decide)
    (fun q mem => ?_) (.changes keep (fixed.frame.owned h.1.work (by decide))) (by decide)
    (by decide), h.2.2⟩
  unfold scriptBlocks at mem
  split at mem <;> simp_all

/-- The slots of a call are in the list. -/
private theorem callSlots (slot : (o, j) ∈ hashSlots) :
    ∀ z ∈ [((18446744073709547520#64 : Word), 4096), (o, j)], z ∈ digestSlots :=
  List.forall_mem_cons.mpr ⟨List.mem_cons_self,
    List.forall_mem_singleton.mpr (List.mem_cons_of_mem _ slot)⟩

/-- The constructor starts an empty message. -/
theorem Digesting.construct (code : HashCode p lib)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Digesting p H S base start E mine k u.mem n old room last out cap rows b w bytes)
    (call : Calling E.sp g m (constructEntry c) back u) (even : back.toNat % 2 = 0)
    (obj : u.regs 10 = E.sp + o) (slot : (o, c.size) ∈ hashSlots)
    (next : ∀ v, CallSite E.sp g back v →
      Digesting p H S base start E mine k v.mem n old room last out cap rows b w bytes →
      c.Holds v.mem (E.sp + o) [] →
      Changes (spots E.sp [(18446744073709547520#64, 4096), (o, c.size)]) u.mem v.mem →
      Served p lib post v) : Served p lib post u :=
  h.1.hashConstruct code fixed call even obj slot fun v site keep held =>
    next v site (h.keep fixed keep (callSlots slot)) held keep

/-- Reset starts again. -/
theorem Digesting.reset (code : HashCode p lib) (fixed : EvalFixed p H lib S base start cell E)
    (h : Digesting p H S base start E mine k u.mem n old room last out cap rows b w bytes)
    (call : Calling E.sp g m CoreSha.Service.reset.base back u) (even : back.toNat % 2 = 0)
    (obj : u.regs 10 = E.sp + o) (slot : (o, 104) ∈ hashSlots)
    (next : ∀ v, CallSite E.sp g back v →
      Digesting p H S base start E mine k v.mem n old room last out cap rows b w bytes →
      Hasher.sha256.Holds v.mem (E.sp + o) [] → v.regs 10 = E.sp + o →
      Changes (spots E.sp [(18446744073709547520#64, 4096), (o, 104)]) u.mem v.mem →
      Served p lib post v) : Served p lib post u :=
  h.1.hashReset code fixed call even obj slot fun v site keep held r10 =>
    next v site (h.keep fixed keep (callSlots slot)) held r10 keep

/-- Write takes the whole message. -/
theorem Digesting.write (code : HashCode p lib) (fixed : EvalFixed p H lib S base start cell E)
    (h : Digesting p H S base start E mine k u.mem n old room last out cap rows b w bytes)
    (call : Calling E.sp g m (writeEntry c) back u) (even : back.toNat % 2 = 0)
    (obj : u.regs 10 = E.sp + o) (slot : (o, c.size) ∈ hashSlots)
    (src : u.regs 11 = a) (count : u.regs 12 = word j) (small : j < 2 ^ 47)
    (read : Span p.readable a j)
    (below : DisjointRead (E.sp + 18446744073709547520#64) 4096 a j)
    (gap : DisjointRead (E.sp + o) c.size a j) (init : c.Holds u.mem (E.sp + o) [])
    (data : ShaReply.argument u.mem a (word j) = msg)
    (next : ∀ v, CallSite E.sp g back v →
      Digesting p H S base start E mine k v.mem n old room last out cap rows b w bytes →
      c.Holds v.mem (E.sp + o) msg → v.regs 10 = E.sp + o → Served p lib post v) :
    Served p lib post u :=
  h.1.hashWrite code fixed call even obj slot src count small read
    (by rw [CoreSha.Below, lowest call.top]; exact below) gap init data
    fun v site keep held r10 => next v site (h.keep fixed keep (callSlots slot)) held r10

/-- The contents of the top element go to a context. -/
theorem Digesting.writeTop {row : StackRow} (code : HashCode p lib)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Digesting p H S base start E mine k u.mem n old room last out cap (rows ++ [row]) b w
      bytes)
    (call : Calling E.sp g m (writeEntry c) back u) (even : back.toNat % 2 = 0)
    (obj : u.regs 10 = E.sp + o) (slot : (o, c.size) ∈ hashSlots)
    (src : u.regs 11 = row.ptr) (count : u.regs 12 = word row.bytes.length)
    (init : c.Holds u.mem (E.sp + o) [])
    (next : ∀ v, CallSite E.sp g back v →
      Digesting p H S base start E mine k v.mem n old room last out cap (rows ++ [row]) b w
        bytes →
      c.Holds v.mem (E.sp + o) row.bytes → v.regs 10 = E.sp + o → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨header, -, -, -, -, short⟩ := h.1.top fixed
  have access := h.1.topSpan fixed
  exact h.write code fixed call even obj slot src count (by omega) access.1
    (access.2.mono (fixed.frame.slot _ 4096 (by decide))).reads
    (access.2.mono (fixed.frame.slot o c.size (hashSlots_place _ slot).1)).reads init header.data
    next

/-- The digest goes to a slot of the frame. -/
theorem Digesting.finalizeSlot (code : HashCode p lib)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Digesting p H S base start E mine k u.mem n old room last out cap rows b w bytes)
    (call : Calling E.sp g m (finalizeEntry c) back u) (even : back.toNat % 2 = 0)
    (obj : u.regs 10 = E.sp + o) (slot : (o, c.size) ∈ hashSlots)
    (dst : u.regs 11 = E.sp + q) (slot' : (q, c.width) ∈ hashSlots)
    (gap : SlotsApart (o, c.size) (q, c.width)) (held : c.Holds u.mem (E.sp + o) msg)
    (next : ∀ v, CallSite E.sp g back v →
      Digesting p H S base start E mine k v.mem n old room last out cap rows b w bytes →
      ShaReply.argument v.mem (E.sp + q) (word c.width) = c.digest msg → Served p lib post v) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses
  obtain ⟨fit, away, -⟩ := hashSlots_place _ slot'
  exact h.1.hashFinalize code fixed call even obj slot dst (room'.own _ _ fit)
    (belowSlot call.top away) gap.spots.reads held fun v site keep hash =>
      next v site (h.keep fixed (os := [(q, c.width), (18446744073709547520#64, 4096),
        (o, c.size)]) keep (List.forall_mem_cons.mpr
          ⟨List.mem_cons_of_mem _ slot', callSlots slot⟩)) hash

/-- The digest goes to the block of the result. -/
theorem Digesting.finalize (code : HashCode p lib)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Digesting p H S base start E mine k u.mem n old room last out cap rows b w bytes)
    (call : Calling E.sp g m (finalizeEntry c) back u) (even : back.toNat % 2 = 0)
    (obj : u.regs 10 = E.sp + o) (slot : (o, c.size) ∈ hashSlots)
    (dst : u.regs 11 = b) (size : c.width = w) (held : c.Holds u.mem (E.sp + o) msg)
    (next : ∀ v, CallSite E.sp g back v →
      Digesting p H S base start E mine k v.mem n old room last out cap rows b w (c.digest msg) →
      Served p lib post v) : Served p lib post u := by
  subst size
  have write : Span p.writable b c.width := fixed.ses.writable h.1.work
    (r := (b, c.width)) ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (by simp [stageBlocks])),
      .refl⟩
  have away := h.1.tempAway (r := (b, c.width)) (List.mem_singleton_self _)
  have fit := (hashSlots_place _ slot).1
  refine h.1.hashFinalize code fixed call even obj slot dst write
    (belowBlock call.top fixed away.symm)
    (away.symm.mono (fixed.frame.slot o c.size fit)).reads held fun v site keep hash =>
      next v site ?_
  have fits : ∀ z ∈ digestSlots, (z.1 + 65776#64).toNat + z.2 ≤ 67520 := by decide
  have gap : ∀ z ∈ digestSlots, SlotsApart z (816#64, 24) := by decide
  have still : ∀ z ∈ digestSlots, ∀ x ∈ stageSlots, SlotsApart z x := by decide
  have sub := callSlots slot
  have clear : Clear ((b, c.width) :: spots E.sp [(18446744073709547520#64, 4096), (o, c.size)])
      (E.sp + 816#64) 24 :=
    Clear.apart (r := (E.sp + 816#64, 24)) (List.forall_mem_cons.mpr
      ⟨away.mono_right (fixed.frame.slot 816#64 24 (by decide)), fun z mem => by
        obtain ⟨z, own, rfl⟩ := List.mem_map.mp mem
        exact (gap z (sub z own)).spots⟩)
  have clear0 := clear.field 0 8 (by decide)
  rw [show E.sp + 816#64 + BitVec.ofNat 64 0 = E.sp + 816#64 by simp] at clear0
  have size := c.digest_length msg
  obtain ⟨stage, vector, len⟩ := h
  have end_ := (keep.read (clear.field 8 8 (by decide))).trans vector.last
  rw [len, ← size] at end_
  exact ⟨stage.fill fixed keep (fun z mem => still z (sub z mem)) (fun z mem => fits z (sub z mem)),
    ⟨(keep.read clear0).trans vector.first, end_,
      (keep.read (clear.field 16 8 (by decide))).trans vector.stop, size.le, vector.small,
      vector.null, by rw [size]; exact hash⟩, size⟩

end BtcLean.Impl.ISA.RV64.CoreEval
