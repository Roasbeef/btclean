import BtcLean.Impl.ISA.X86.InterpreterToAltGrow

/-!
  # The top of the alternative stack is removed on x86-64

  OP_FROMALTSTACK moves the end pointer of the alternative stack and then
  releases the block of the removed element.

  Checked claims:
  * `Between.altPopped`: after the store the state is in place with one
    element less. The block of the element now belongs to nobody.
  * `Between.release`: the release of such a block keeps the state.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (ExecState)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs back a : Word} {E : EvalCall} {mine news : List (Word × Nat)}
  {k n : Nat} {front : List StackRow} {row : StackRow} {s : ExecState} {L : Layout}
  {g : Nat → Word} {u : State} {post : State → Prop}

/-- The end of the alternative stack moves back over the top element. -/
theorem Between.altPopped (fixed : EvalFixed p H lib S base start fs E) (exec : EvalExec S E)
    (h : Between H S base start E mine k m s L) (rows : L.altRows = front ++ [row]) :
    Between H S base start E (row.blocks ++ mine) k
        (storeLE 8 m (E.sp + 328#64) (nextPlace L.altOut front))
        { s with altStack := stackItems front } { L with altRows := front } ∧
      ∃ news, HeapTrail H E.ranges start
          (storeLE 8 m (E.sp + 328#64) (nextPlace L.altOut front)) news ∧
        ∀ b ∈ row.blocks ++ (L.blocks ++ stackBlocks L.altOut L.altCap front), b ∈ news := by
  obtain ⟨news, trail, listed⟩ := h.trail
  have fit : ∀ o ∈ [((328#64 : Word), 8)], (o.1 + 65760#64).toNat + o.2 ≤ 67616 := by decide
  have keep : Changes (spots E.sp [(328#64, 8)]) m
      (storeLE 8 m (E.sp + 328#64) (nextPlace L.altOut front)) :=
    .store (off := 0) (List.mem_singleton_self _) (by decide) (by simp) _ _
  have keeps := Heap.Keeps.changes keep (fixed.frame.owned h.stage.work fit)
  have alt := h.alt
  have blocks : L.altBlocks = scriptBlocks L.altOut (24 * L.altCap) ++
      (rowBlocks front ++ row.blocks) := by
    rw [Layout.altBlocks, rows, stackBlocks, rowBlocks_snoc]
  rw [rows] at alt
  have side (b : Word × Nat) (mem : b ∈ stackBlocks L.altOut L.altCap (front ++ [row])) :
      b ∈ L.blocks ++ (L.altBlocks ++ mine) := by
    rw [← rows] at mem
    exact List.mem_append_right _ (List.mem_append_left _ mem)
  have inner := E.slots fit
  have far (r : Word × Nat) (mem : r ∈ spots E.sp [(328#64, 8)]) (b : Word × Nat)
      (mem' : b ∈ stackBlocks L.altOut L.altCap (front ++ [row])) : Apart r b :=
    ((h.stage.work.away b (side b mem')).mono_right
      ((inner r mem).trans fixed.frame.inside)).symm
  have old := alt.kept keeps (fun b mem => Heap.block_owned (h.stage.work.live b (side b mem)))
    (fun r mem => alt.apartFront (far r mem))
    fun r mem b mem' => far r mem b (List.mem_append_right _ mem')
  have slot (o : Word) (gap : ∀ z ∈ [((328#64 : Word), 8)], SlotsApart z (o, 8)) :
      readLE (storeLE 8 m (E.sp + 328#64) (nextPlace L.altOut front)) (E.sp + o) 8 =
        readLE m (E.sp + o) 8 :=
    keep.read (Clear.apart (r := (E.sp + o, 8)) (List.forall_mem_singleton.mpr
      (gap _ (List.mem_singleton_self _)).spots))
  have new : StackVector (storeLE 8 m (E.sp + 328#64) (nextPlace L.altOut front))
      (E.sp + 320#64) L.altOut L.altCap front := by
    refine alt.drop ((slot 320#64 (by decide)).trans alt.first) ?_ ?_ fun i lt => ?_
    · rw [BitVec.add_assoc]
      exact StackReads.eight ..
    · have := alt.stop
      rw [BitVec.add_assoc] at this ⊢
      exact (slot 336#64 (by decide)).trans this
    · have := old i (by simp; omega)
      rwa [List.getElem_append_left lt] at this
  have later := trail.changes keep (fixed.frame.owned h.stage.work fit) fun q mem =>
    ⟨E.range, by simp [EvalCall.ranges], inner q mem⟩
  have order : (L.blocks ++ (L.altBlocks ++ mine)).Perm (L.blocks ++
      (stackBlocks L.altOut L.altCap front ++ (row.blocks ++ mine))) := by
    rw [blocks, stackBlocks]
    simp only [List.append_assoc]
    rfl
  have all : ∀ b ∈ row.blocks ++ (L.blocks ++ stackBlocks L.altOut L.altCap front), b ∈ news := by
    intro b mem
    refine listed b ?_
    rw [blocks]
    simp only [stackBlocks, List.mem_append] at mem ⊢
    tauto
  exact ⟨h.withAlt fixed exec keeps (fun r mem => .inl mem) (by decide) fit new
      (fun r mem => h.altShort r (by rw [rows]; exact List.mem_append_left _ mem)) rfl
      ((fixed.frame.changes h.stage.work keep fit).perm order)
      ⟨news, later, fun b mem => all b (List.mem_append_right _ mem)⟩, news, later, all⟩

/-- The sized delete of a block that belongs to nobody. -/
theorem Between.release (fixed : EvalFixed p H lib S base start fs E) (exec : EvalExec S E)
    (h : Between H S base start E ((a, n) :: mine) k m s L)
    (trail : HeapTrail H E.ranges start m news) (listed : ∀ b ∈ L.blocks ++ L.altBlocks, b ∈ news)
    (named : (a, n) ∈ news) (call : Calling E.sp fs g m (HeapService.delete).base back u)
    (df : u.directionFlag = false) (user : back.toNat < 2 ^ 47) (block : u.regs 7 = a)
    (count : u.regs 6 = word n) (short : n < 2 ^ 64)
    (next : ∀ v, CallSite E.sp fs g back v → Between H S base start E mine k v.mem s L →
      Served p lib post v) : Served p lib post u := by
  have keep := link_changes call
  have fit : ∀ o ∈ [((18446744073709551608#64 : Word), 8)],
    (o.1 + 65760#64).toNat + o.2 ≤ 67616 := by decide
  have owned := fixed.frame.owned h.stage.work fit
  replace h := h.quiet fixed exec keep (by decide) fit
  replace trail := trail.changes keep owned fun q mem =>
    ⟨E.range, by simp [EvalCall.ranges], E.slots fit q mem⟩
  have order : (L.blocks ++ (L.altBlocks ++ (a, n) :: mine)).Perm
      ((a, n) :: (L.blocks ++ (L.altBlocks ++ mine))) := by
    have := List.perm_middle (a := (a, n)) (l₁ := L.blocks ++ L.altBlocks) (l₂ := mine)
    simpa only [List.append_assoc] using this
  have work := h.stage.work.perm order
  have apart := (List.pairwise_cons.mp work.apart).1
  have outer := work.away _ List.mem_cons_self
  refine destroyBlock fixed.ses fixed.frame (by decide) (by decide) call df user work short trail
    ⟨E.range, List.mem_cons_self, E.slot _ _ (by decide)⟩
    ⟨_, List.mem_append_right _ named, .refl⟩ block count fun v site keep2 work2 trail2 => ?_
  have low : ∀ o ∈ [((18446744073709547512#64 : Word), 4096)],
    (o.1 + 65760#64).toNat + o.2 ≤ 67616 := by decide
  have side (b : Word × Nat) (mem : b ∈ L.altBlocks) : b ∈ L.blocks ++ (L.altBlocks ++ mine) :=
    List.mem_append_right _ (List.mem_append_left _ mem)
  have below : Part (callRange E.sp) S :=
    (E.slot 18446744073709547512#64 4096 (by decide)).trans fixed.frame.inside
  have alt := h.alt.keeps keep2 (h.stage.work.owned (r := (E.sp + 320#64, 24))
      ⟨S, List.mem_cons_self, fixed.frame.slot 320#64 24 (by decide)⟩)
    (fun b mem => Heap.block_owned (work.live b (List.mem_cons_of_mem _ (side b mem))))
    (List.forall_mem_cons.mpr ⟨outer.mono_right (fixed.frame.slot 320#64 24 (by decide)),
      List.forall_mem_singleton.mpr (SlotsApart.spots (r := (18446744073709547512#64, 4096))
        (s := (320#64, 24)) (by decide))⟩)
    (List.forall_mem_cons.mpr ⟨fun b mem => apart b (side b mem), List.forall_mem_singleton.mpr
      fun b mem => ((work.away b (List.mem_cons_of_mem _ (side b mem))).mono_right below).symm⟩)
  refine next v site (h.withAlt (os := [(18446744073709547512#64, 4096)]) fixed exec keep2 ?_
    (by decide) low alt h.altShort h.altItems work2 ⟨news, trail2, listed⟩)
  exact List.forall_mem_cons.mpr ⟨.inr ⟨_, by simp, .refl⟩,
    List.forall_mem_singleton.mpr (.inl (List.mem_singleton_self _))⟩

end BtcLean.Impl.ISA.X86.Interpreter
