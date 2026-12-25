import BtcLean.Impl.ISA.X86.InterpreterHashCall
import BtcLean.Impl.ISA.X86.InterpreterTemp

/-!
  # The digests of the hash opcodes on x86-64

  The contexts and the inner digests are slots of the frame. The result goes
  to the block of a temporary vector.

  Checked claims:
  * Each call to a hash class keeps the state of the interpreter and the
    temporary vector.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out a b pc back o q : Word} {E : EvalCall}
  {mine os zs : List (Word × Nat)} {k n j w room cap : Nat} {last bytes msg : List UInt8}
  {rows : List StackRow} {g : Nat → Word} {u : State} {post : State → Prop} {c : Hasher}

/-- The slots that a digest changes. -/
def digestSlots : List (Word × Nat) :=
  (18446744073709547512#64, 4096) :: (18446744073709551608#64, 8) :: hashSlots

/-- The storage while a digest runs: the state and the result vector. -/
def Digesting (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (E : EvalCall) (mine : List (Word × Nat)) (k : Nat) (m : Memory) (n : Nat) (old : Word)
    (room : Nat) (last : List UInt8) (out : Word) (cap : Nat) (rows : List StackRow) (b : Word)
    (w : Nat) (bytes : List UInt8) : Prop :=
  Stage H S base start E mine k m n old room last out cap rows [(b, w)] ∧
    ByteVector m (E.sp + 960#64) b w bytes ∧ bytes.length = w

/-- The code of an opcode leaves the digest of the top element in the block of
the result. -/
def HashKind.Runs (c : HashKind) : Prop :=
  ∀ {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base start : Memory}
    {fs old out b : Word} {E : EvalCall} {mine : List (Word × Nat)} {k n room cap : Nat}
    {last bytes : List UInt8} {rows : List StackRow} {row : StackRow} {u : State}
    {post : State → Prop},
    HashCode p lib base → EvalFixed p H lib S base start fs E →
    Digesting p H S base start E mine k u.mem n old room last out cap (rows ++ [row]) b c.width
      bytes →
    EvalSite fs E (evalEntry + word c.place) u → u.regs 13 = nextPlace out rows →
    (∀ v, EvalSite fs E (evalEntry + 2843) v →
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
    (fixed : EvalFixed p H lib S base start fs E) (keep : Changes (spots E.sp os) m heap)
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
    ∀ z ∈ [((18446744073709547512#64 : Word), 4096), (o, j)], z ∈ digestSlots :=
  List.forall_mem_cons.mpr ⟨List.mem_cons_self,
    List.forall_mem_singleton.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ slot))⟩

/-- The return link is in the list. -/
private theorem Digesting.linked
    (h : Digesting p H S base start E mine k m n old room last out cap rows b w bytes)
    (fixed : EvalFixed p H lib S base start fs E) (call : Calling E.sp fs g m pc back u) :
    Digesting p H S base start E mine k u.mem n old room last out cap rows b w bytes :=
  h.keep fixed (link_changes call) (by decide)

/-- The return link leaves the receivers alone. -/
private theorem link_slot (slot : (o, j) ∈ hashSlots) :
    Clear (spots E.sp [(18446744073709551608#64, 8)]) (E.sp + o) j := by
  have gap : ∀ z ∈ hashSlots, SlotsApart (18446744073709551608#64, 8) z := by decide
  exact Clear.apart (r := (E.sp + o, j)) (List.forall_mem_singleton.mpr (gap _ slot).spots)

/-- It leaves everything alone that is not on the stack of the function. -/
private theorem link_away (below : DisjointRead (E.sp + 18446744073709547512#64) 4104 a j) :
    Clear (spots E.sp [(18446744073709551608#64, 8)]) a j := by
  have gap := below.storeField 4096 8 (by decide)
  rw [BitVec.add_assoc] at gap
  exact Clear.single gap

/-- The constructor starts an empty message. -/
theorem Digesting.construct (code : HashCode p lib base)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Digesting p H S base start E mine k m n old room last out cap rows b w bytes)
    (call : Calling E.sp fs g m c.construct back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (obj : u.regs 7 = E.sp + o) (slot : (o, c.size) ∈ hashSlots)
    (next : ∀ v, CallSite E.sp fs g back v →
      Digesting p H S base start E mine k v.mem n old room last out cap rows b w bytes →
      c.Holds v.mem (E.sp + o) [] →
      Changes (spots E.sp [(18446744073709551608#64, 8), (18446744073709547512#64, 4096),
        (o, c.size)]) m v.mem → Served p lib post v) : Served p lib post u := by
  have later := h.linked fixed call
  exact later.1.hashConstruct code fixed call df user obj slot fun v site keep held =>
    next v site (later.keep fixed keep (callSlots slot)) held
      ((more (link_changes call) (by simp)).trans (more keep (by simp)))

/-- Reset starts again. -/
theorem Digesting.reset (code : HashCode p lib base) (fixed : EvalFixed p H lib S base start fs E)
    (h : Digesting p H S base start E mine k m n old room last out cap rows b w bytes)
    (call : Calling E.sp fs g m CoreSha.Service.reset.base back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (obj : u.regs 7 = E.sp + o) (slot : (o, 104) ∈ hashSlots)
    (next : ∀ v, CallSite E.sp fs g back v →
      Digesting p H S base start E mine k v.mem n old room last out cap rows b w bytes →
      Hasher.sha256.Holds v.mem (E.sp + o) [] → v.regs 0 = E.sp + o →
      Changes (spots E.sp [(18446744073709551608#64, 8), (18446744073709547512#64, 4096),
        (o, 104)]) m v.mem → Served p lib post v) : Served p lib post u := by
  have later := h.linked fixed call
  refine later.1.sha (s := .reset) code.sha fixed call df user obj slot trivial
    fun v site keep held => ?_
  simp only [CoreSha.Service.writes, Calling.lowest call, obj] at keep
  have keep : Changes (spots E.sp [(18446744073709547512#64, 4096), (o, 104)]) u.mem v.mem := keep
  exact next v site (later.keep fixed keep (callSlots slot)) (obj ▸ held.1) (held.2.trans obj)
    ((more (link_changes call) (by simp)).trans (more keep (by simp)))

/-- Write takes the whole message. -/
theorem Digesting.write (code : HashCode p lib base) (fixed : EvalFixed p H lib S base start fs E)
    (h : Digesting p H S base start E mine k m n old room last out cap rows b w bytes)
    (call : Calling E.sp fs g m c.write back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (obj : u.regs 7 = E.sp + o) (slot : (o, c.size) ∈ hashSlots)
    (src : u.regs 6 = a) (count : u.regs 2 = word j) (small : j < 2 ^ 47)
    (read : UserSpan p.readable a j)
    (below : DisjointRead (E.sp + 18446744073709547512#64) 4104 a j)
    (gap : DisjointRead (E.sp + o) c.size a j) (init : c.Holds m (E.sp + o) [])
    (data : ShaReply.argument m a (word j) = msg)
    (next : ∀ v, CallSite E.sp fs g back v →
      Digesting p H S base start E mine k v.mem n old room last out cap rows b w bytes →
      c.Holds v.mem (E.sp + o) msg → v.regs 0 = E.sp + o → Served p lib post v) :
    Served p lib post u := by
  have later := h.linked fixed call
  have link := link_changes call
  have size : (word j).toNat = j := Counts.value (by omega)
  exact later.1.hashWrite code fixed call df user obj slot src count small read
    (Calling.lowest call ▸ below) gap (init.changes link (link_slot slot))
    ((link.argument (by rw [size]; exact link_away below)).trans data)
    fun v site keep held r0 => next v site (later.keep fixed keep (callSlots slot)) held r0

/-- The digest goes to a slot of the frame. -/
theorem Digesting.finalizeSlot (code : HashCode p lib base)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Digesting p H S base start E mine k m n old room last out cap rows b w bytes)
    (call : Calling E.sp fs g m c.finalize back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (obj : u.regs 7 = E.sp + o) (slot : (o, c.size) ∈ hashSlots)
    (dst : u.regs 6 = E.sp + q) (slot' : (q, c.width) ∈ hashSlots)
    (gap : SlotsApart (o, c.size) (q, c.width)) (held : c.Holds m (E.sp + o) msg)
    (next : ∀ v, CallSite E.sp fs g back v →
      Digesting p H S base start E mine k v.mem n old room last out cap rows b w bytes →
      ShaReply.argument v.mem (E.sp + q) (word c.width) = c.digest msg → Served p lib post v) :
    Served p lib post u := by
  have later := h.linked fixed call
  have room' := fixed.frame.room fixed.ses (by decide)
  obtain ⟨fit, away⟩ := hashSlots_place _ slot'
  refine later.1.hashFinalize code fixed call df user obj slot dst (room'.store _ _ fit)
    (Calling.belowSlot call away) gap.spots.reads
    (held.changes (link_changes call) (link_slot slot)) fun v site keep hash =>
      next v site (later.keep fixed (os := [(q, c.width), (18446744073709547512#64, 4096),
        (o, c.size)]) keep (List.forall_mem_cons.mpr ⟨?_, callSlots slot⟩)) hash
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ slot')

/-- The digest goes to the block of the result. -/
theorem Digesting.finalize (code : HashCode p lib base)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Digesting p H S base start E mine k m n old room last out cap rows b w bytes)
    (call : Calling E.sp fs g m c.finalize back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (obj : u.regs 7 = E.sp + o) (slot : (o, c.size) ∈ hashSlots)
    (dst : u.regs 6 = b) (size : c.width = w) (held : c.Holds m (E.sp + o) msg)
    (next : ∀ v, CallSite E.sp fs g back v →
      Digesting p H S base start E mine k v.mem n old room last out cap rows b w (c.digest msg) →
      Served p lib post v) : Served p lib post u := by
  subst size
  have later := h.linked fixed call
  have small : c.width < 2 ^ 47 := by cases c <;> simp [Hasher.width]
  have write : UserSpan p.writable b c.width := fixed.ses.writable later.1.work
    (r := (b, c.width)) ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (by simp [stageBlocks])),
      .refl⟩ small
  have away := later.1.tempAway (r := (b, c.width)) (List.mem_singleton_self _)
  have fit := (hashSlots_place _ slot).1
  refine later.1.hashFinalize code fixed call df user obj slot dst write
    (Calling.belowBlock call fixed away.symm)
    (away.symm.mono (fixed.frame.slot o c.size fit)).reads
    (held.changes (link_changes call) (link_slot slot)) fun v site keep hash => next v site ?_
  have fits : ∀ z ∈ digestSlots, (z.1 + 65760#64).toNat + z.2 ≤ 67616 := by decide
  have gap : ∀ z ∈ digestSlots, SlotsApart z (960#64, 24) := by decide
  have still : ∀ z ∈ digestSlots, ∀ x ∈ stageSlots, SlotsApart z x := by decide
  have sub := callSlots slot
  have clear : Clear ((b, c.width) :: spots E.sp [(18446744073709547512#64, 4096), (o, c.size)])
      (E.sp + 960#64) 24 :=
    Clear.apart (r := (E.sp + 960#64, 24)) (List.forall_mem_cons.mpr
      ⟨away.mono_right (fixed.frame.slot 960#64 24 (by decide)), fun z mem => by
        obtain ⟨z, own, rfl⟩ := List.mem_map.mp mem
        exact (gap z (sub z own)).spots⟩)
  have clear0 := clear.field 0 8 (by decide)
  rw [show E.sp + 960#64 + BitVec.ofNat 64 0 = E.sp + 960#64 by simp] at clear0
  have size := c.digest_length msg
  obtain ⟨stage, vector, len⟩ := later
  have end_ := (keep.read (clear.field 8 8 (by decide))).trans vector.last
  rw [len, ← size] at end_
  exact ⟨stage.fill fixed keep (fun z mem => still z (sub z mem)) (fun z mem => fits z (sub z mem)),
    ⟨(keep.read clear0).trans vector.first, end_,
      (keep.read (clear.field 16 8 (by decide))).trans vector.stop, size.le, vector.small,
      vector.null, by rw [size]; exact hash⟩, size⟩

end BtcLean.Impl.ISA.X86.Interpreter
