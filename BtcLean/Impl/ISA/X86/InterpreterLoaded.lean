import BtcLean.Impl.ISA.X86.InterpreterRegrown
import BtcLean.Impl.ISA.X86.InterpreterSpare
import BtcLean.Impl.ISA.X86.InterpreterStorage

/-!
  # The state while a stack opcode copies elements on x86-64

  Checked claims:
  * The vectors in the frame survive every step of a handler: stores to
    other slots, requests, releases, and changes in other blocks.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The memory while a handler works. The frame holds the vectors `vs`, and
the blocks `more` have no owner yet. -/
structure Loaded {p : Permissions} (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (E : EvalCall) (mine : List (Word × Nat)) (k : Nat) (m : Memory) (n : Nat)
    (old : Word) (room : Nat) (last : List UInt8) (out : Word) (cap : Nat)
    (rows : List StackRow) (vs : List Spare) (more : List (Word × Nat)) : Prop where
  /-- The state of the interpreter. -/
  stage : Stage H S base start E mine k m n old room last out cap rows
    (more ++ vs.flatMap Spare.blocks)
  /-- The vectors in the frame. -/
  vecs : ∀ v ∈ vs, ByteVector m (E.sp + v.slot) v.ptr v.bytes.length v.bytes
  /-- They use the slots for vectors. -/
  slots : ∀ v ∈ vs, v.header ∈ spareSlots
  /-- No two of them use the same slot. -/
  nodup : (vs.map Spare.header).Nodup

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out t src D back : Word} {E : EvalCall}
  {mine more more' os rs : List (Word × Nat)} {k k' n j room cap cap' : Nat}
  {last : List UInt8} {rows rows' : List StackRow} {vs : List Spare} {v : Spare}
  {out' : Word} {zs : List (Word × Nat)} {g : Nat → Word} {u : State} {post : State → Prop}

/-- A state between two steps has no vectors. -/
theorem Stage.loaded (h : Stage H S base start E mine k m n old room last out cap rows []) :
    Loaded H S base start E mine k m n old room last out cap rows [] [] :=
  ⟨h, by simp, by simp, by simp⟩

/-- Fewer requests are needed than the state allows. -/
theorem Loaded.fewer (h : Loaded H S base start E mine (k + j) m n old room last out cap rows vs
    more) : Loaded H S base start E mine k m n old room last out cap rows vs more :=
  { h with stage := h.stage.fewer }

/-- The same for any smaller number. -/
theorem Loaded.less {i : Nat} (h : Loaded H S base start E mine i m n old room last out cap rows vs
    more) (le : k ≤ i) : Loaded H S base start E mine k m n old room last out cap rows vs more :=
  { h with stage := h.stage.less le }

/-- The blocks of a vector belong to the state. -/
theorem Loaded.own (mem : v ∈ vs) : ∀ b ∈ scriptBlocks v.ptr v.bytes.length,
    b ∈ more ++ vs.flatMap Spare.blocks := fun _ own =>
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, mem, own⟩)

/-- The vectors survive steps that miss their headers and their blocks. -/
theorem Loaded.keeps (h : Loaded H S base start E mine k m n old room last out cap rows vs more)
    (fixed : EvalFixed p H lib S base start fs E)
    (stage : Stage H S base start E mine k' heap n old room last out' cap' rows'
      (more' ++ vs.flatMap Spare.blocks)) (keep : H.Keeps rs m heap)
    (gap : ∀ r ∈ rs, ∀ v ∈ vs, Apart r (E.sp + v.slot, 24))
    (gap2 : ∀ r ∈ rs, ∀ b ∈ vs.flatMap Spare.blocks, Apart r b) :
    Loaded H S base start E mine k' heap n old room last out' cap' rows' vs more' :=
  ⟨stage, fun v mem => h.stage.vector fixed (h.vecs v mem) (Spare.fit (h.slots v mem))
    (Loaded.own mem) keep (fun r own => gap r own v mem) fun r own b mem' =>
      gap2 r own b (List.mem_flatMap.mpr ⟨v, mem, mem'⟩), h.slots, h.nodup⟩

/-- A range on the shared stack is apart from the blocks of the vectors. -/
theorem Loaded.away (h : Loaded H S base start E mine k m n old room last out cap rows vs more)
    {r : Word × Nat} (part : Part r S) : ∀ b ∈ vs.flatMap Spare.blocks, Apart r b :=
  fun _ mem => ((h.stage.tempAway (List.mem_append_right _ mem)).mono_right part).symm

/-- Stores to other slots keep the vectors. -/
theorem Loaded.step (h : Loaded H S base start E mine k m n old room last out cap rows vs more)
    (fixed : EvalFixed p H lib S base start fs E)
    (stage : Stage H S base start E mine k' heap n old room last out' cap' rows'
      (more' ++ vs.flatMap Spare.blocks)) (keep : H.Keeps (spots E.sp os) m heap)
    (names : vs.map Spare.header = zs) (gap : ∀ o ∈ os, ∀ z ∈ zs, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616) :
    Loaded H S base start E mine k' heap n old room last out' cap' rows' vs more' := by
  subst names
  refine h.keeps fixed stage keep (fun r mem v own => ?_) fun r mem =>
    h.away ((E.slots fit r mem).trans fixed.frame.inside)
  obtain ⟨o, own', rfl⟩ := List.mem_map.mp mem
  exact (gap o own' _ (List.mem_map_of_mem own)).spots

/-- Stores to other slots of the frame keep the whole state. -/
theorem Loaded.changes (h : Loaded H S base start E mine k m n old room last out cap rows vs more)
    (fixed : EvalFixed p H lib S base start fs E) (keep : Changes (spots E.sp os) m heap)
    (names : vs.map Spare.header = zs) (gap : ∀ o ∈ os, ∀ z ∈ zs, SlotsApart o z)
    (state : ∀ o ∈ os, ∀ z ∈ stageSlots, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616) :
    Loaded H S base start E mine k heap n old room last out cap rows vs more :=
  h.step fixed (h.stage.changes fixed keep state fit)
    (.changes keep (fixed.frame.owned h.stage.work fit)) names gap fit

/-- Calls keep it as well. -/
theorem Loaded.calls (h : Loaded H S base start E mine k m n old room last out cap rows vs more)
    (fixed : EvalFixed p H lib S base start fs E) (keep : Changes (spots E.sp callSlots) m heap) :
    Loaded H S base start E mine k heap n old room last out cap rows vs more :=
  h.changes fixed keep rfl (fun o mem z own => call_spare o mem z (by
    obtain ⟨v, own', rfl⟩ := List.mem_map.mp own
    exact h.slots v own')) call_state call_fit

/-- A request adds a block without an owner. Slots of the frame above the
stack pointer keep their values. A large request uses up several units of the
room. -/
theorem Loaded.createLarge (fixed : EvalFixed p H lib S base start fs E)
    (h : Loaded H S base start E mine (k + units j) u.mem n old room last out cap rows vs more)
    (call : Calling E.sp fs g m (HeapService.new).base back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (count : u.regs 7 = word j) (pos : 0 < j) (limit : j ≤ largeLimit)
    (next : ∀ v, CallSite E.sp fs g back v → v.regs 0 ≠ 0 →
      (∀ (o : Word) (i : Nat), SlotsApart (18446744073709547512#64, 4096) (o, i) →
        (o + 65760#64).toNat + i ≤ 67616 → readLE v.mem (E.sp + o) i = readLE u.mem (E.sp + o) i) →
      Loaded H S base start E mine k v.mem n old room last out cap rows vs
        ((v.regs 0, j) :: more) → Served p lib post v) : Served p lib post u := by
  refine h.stage.createLarge fixed call df user count pos limit fun v site some keep stage => ?_
  have wide : H.Keeps (spots E.sp callSlots) u.mem v.mem := keep.parts
    (List.forall_mem_singleton.mpr ⟨_, List.mem_cons_self, .head (by decide)⟩)
  have same (o : Word) (i : Nat) (away : SlotsApart (18446744073709547512#64, 4096) (o, i))
      (fit : (o + 65760#64).toNat + i ≤ 67616) :
      readLE v.mem (E.sp + o) i = readLE u.mem (E.sp + o) i :=
    keep.read (h.stage.work.owned (r := (E.sp + o, i))
      ⟨S, List.mem_cons_self, fixed.frame.slot o i fit⟩)
      (Clear.apart (r := (E.sp + o, i)) (List.forall_mem_singleton.mpr away.spots))
  refine next v site some same (h.step fixed stage wide rfl (fun o mem z own => ?_) call_fit)
  obtain ⟨v, own', rfl⟩ := List.mem_map.mp own
  exact call_spare o mem _ (h.slots v own')

/-- A request adds a block without an owner. Slots of the frame above the
stack pointer keep their values. -/
theorem Loaded.create (fixed : EvalFixed p H lib S base start fs E)
    (h : Loaded H S base start E mine (k + 1) u.mem n old room last out cap rows vs more)
    (call : Calling E.sp fs g m (HeapService.new).base back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (count : u.regs 7 = word j) (pos : 0 < j) (limit : j ≤ heapLimit)
    (next : ∀ v, CallSite E.sp fs g back v → v.regs 0 ≠ 0 →
      (∀ (o : Word) (i : Nat), SlotsApart (18446744073709547512#64, 4096) (o, i) →
        (o + 65760#64).toNat + i ≤ 67616 → readLE v.mem (E.sp + o) i = readLE u.mem (E.sp + o) i) →
      Loaded H S base start E mine k v.mem n old room last out cap rows vs
        ((v.regs 0, j) :: more) → Served p lib post v) : Served p lib post u :=
  Loaded.createLarge fixed (by rw [units_one limit]; exact h) call df user count pos
    (limit.trans (by decide)) next

/-- The vectors and the blocks without an owner do not overlap. -/
theorem Loaded.moreApart
    (h : Loaded H S base start E mine k m n old room last out cap rows vs more)
    {r : Word × Nat} (mem : r ∈ more) : ∀ b ∈ vs.flatMap Spare.blocks, Apart r b := by
  have := (List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_append.mp
    h.stage.work.apart).1).2.1).2.1
  exact fun b own => (List.pairwise_append.mp this).2.2 r mem b own

/-- A new block without an owner can be filled. -/
theorem Loaded.fill (h : Loaded H S base start E mine k m n old room last out cap rows vs
      ((t, j) :: more)) (fixed : EvalFixed p H lib S base start fs E)
    (keep : Changes ((t, j) :: spots E.sp callSlots) m heap) :
    Loaded H S base start E mine k heap n old room last out cap rows vs ((t, j) :: more) := by
  have own : (t, j) ∈ (t, j) :: more ++ vs.flatMap Spare.blocks := by simp
  refine h.keeps fixed (h.stage.fill fixed keep call_state call_fit) (.changes keep ?_)
    (List.forall_mem_cons.mpr ⟨fun v mem => ?_, fun r mem v own' => ?_⟩)
    (List.forall_mem_cons.mpr ⟨h.moreApart List.mem_cons_self, fun r mem => ?_⟩)
  · exact List.forall_mem_cons.mpr ⟨h.stage.tempOwned own,
      fixed.frame.owned h.stage.work call_fit⟩
  · exact (h.stage.tempAway own).mono_right (fixed.frame.slot _ 24 (Spare.fit (h.slots v mem)))
  · obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    exact (call_spare o own _ (h.slots v own')).spots
  · exact h.away ((E.slots call_fit r mem).trans fixed.frame.inside)

/-- A release of a block without an owner. -/
theorem Loaded.destroy (fixed : EvalFixed p H lib S base start fs E)
    (h : Loaded H S base start E mine k u.mem n old room last out cap rows vs ((t, j) :: more))
    (call : Calling E.sp fs g m (HeapService.delete).base back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (block : u.regs 7 = t) (count : u.regs 6 = word j)
    (short : j < 2 ^ 64)
    (next : ∀ v, CallSite E.sp fs g back v →
      H.Keeps ((t, j) :: spots E.sp callSlots) u.mem v.mem →
      Loaded H S base start E mine k v.mem n old room last out cap rows vs more →
      Served p lib post v) : Served p lib post u := by
  have own : (t, j) ∈ (t, j) :: more ++ vs.flatMap Spare.blocks := by simp
  refine h.stage.destroy fixed call df user block count short fun v site keep stage => ?_
  have wide : H.Keeps ((t, j) :: spots E.sp callSlots) u.mem v.mem := keep.parts
    (List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_self, .refl⟩, List.forall_mem_singleton.mpr
      ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .head (by decide)⟩⟩)
  refine next v site wide (h.keeps fixed stage wide
    (List.forall_mem_cons.mpr ⟨fun v mem => ?_, fun r mem v own' => ?_⟩)
    (List.forall_mem_cons.mpr ⟨h.moreApart List.mem_cons_self, fun r mem => ?_⟩))
  · exact (h.stage.tempAway own).mono_right (fixed.frame.slot _ 24 (Spare.fit (h.slots v mem)))
  · obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    exact (call_spare o own _ (h.slots v own')).spots
  · exact h.away ((E.slots call_fit r mem).trans fixed.frame.inside)

end BtcLean.Impl.ISA.X86.Interpreter
