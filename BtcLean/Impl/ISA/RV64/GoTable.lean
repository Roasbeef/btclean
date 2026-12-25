import BtcLean.Impl.ISA.RV64.GoTableCall

/-!
  # The RV64 allocation of tables and records

  shallowCopyTx allocates two tables of pointers and two arrays of records.
  opcodeCheckMultiSig allocates a table of keys and a table of signatures. The
  instructions of the Go runtime stay outside the proof, and this contract
  takes their place.

  Checked claims:
  * From the linked jump, a run continues from every return of the allocation.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The library serves every allocation for which there is room. -/
structure MakesTables (p : Permissions) (lib : Library) (H : GoHeap) : Prop where
  /-- An admitted call may be made. -/
  ready : ∀ s e n, TableCall p e n s → H.charge (e.width * n) ≤ H.room s.mem → lib.ready s
  /-- It has a reply. -/
  some : ∀ s e n, TableCall p e n s → H.charge (e.width * n) ≤ H.room s.mem → ∃ t, lib.reply s t
  /-- Every reply returns a fresh aligned buffer. -/
  effect : ∀ s t e n, TableCall p e n s → lib.reply s t →
    SliceReply p H (e.width * n) s t ∧ (t.regs 10).toNat % 8 = 0

variable {p : Permissions} {lib : Library} {H : GoHeap} {post : State → Prop} {s : State}
  {link : Word} {l n : Nat} {e : Element}

/-- A run from the linked jump continues from every return of an allocation
with length `l` and capacity `n`. -/
theorem MakesTables.reserve (alloc : MakesTables p lib H)
    (jump : Mapped btcdRV64MakeSliceTrampolineBase btcdRV64MakeSliceTrampoline s.mem)
    (ex : TextAccess p btcdRV64MakeSliceTrampolineBase btcdRV64MakeSliceTrampoline.size)
    (body : Mapped btcdRV64MakeSliceBase btcdRV64MakeSlice s.mem)
    (known : e ∈ elements) (desc : Mapped e.base e.image s.mem)
    (read : Span p.readable e.base e.image.size)
    (pc : s.pc = btcdRV64MakeSliceTrampolineBase) (back : s.regs 1 = link)
    (even : link &&& ~~~1 = link) (type : s.regs 10 = e.base)
    (size : s.regs 11 = word l ∧ s.regs 12 = word n) (le : l ≤ n) (small : n < 2 ^ 63)
    (room : H.charge (e.width * n) ≤ H.room s.mem)
    (next : ∀ t, SliceReply p H (e.width * n) s t → (t.regs 10).toNat % 8 = 0 →
      Served p lib post t) : Served p lib post s := by
  have run : CheckedArrives p ⟨btcdRV64MakeSliceTrampolineBase, s.regs, s.mem⟩ (fun t =>
      t.pc = btcdRV64MakeSliceBase ∧ t.regs 1 = s.regs 1 ∧ t.regs 2 = s.regs 2 ∧
      t.regs 27 = s.regs 27 ∧ t.regs 10 = s.regs 10 ∧ t.regs 11 = s.regs 11 ∧
      t.regs 12 = s.regs 12 ∧ t.mem = s.mem) := by
    rv_block jump
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← pc] at run
  refine Served.block run fun u ⟨at_, back', sp, g, a, b, d, mem⟩ => ?_
  have call : TableCall p e n u := ⟨at_, by rw [mem]; exact body, by rw [back', back]; exact even,
    known, ⟨a.trans type, by rw [mem]; exact desc⟩, read, ⟨l, le, b.trans size.1⟩, d.trans size.2,
    small⟩
  have enough : H.charge (e.width * n) ≤ H.room u.mem := by rw [mem]; exact room
  refine .call (alloc.ready u e n call enough) (alloc.some u e n call enough) fun t reply => ?_
  obtain ⟨reply, lined⟩ := alloc.effect u t e n call reply
  refine next t ?_ lined
  have grown := reply.grown
  have fresh := reply.fresh
  have kept := reply.kept
  rw [mem] at grown fresh kept
  rw [sp] at kept
  exact ⟨reply.pc.trans back', reply.stack.trans sp, reply.thread.trans g, reply.read, reply.write,
    fresh, reply.live, grown, kept⟩

/-- An allocation whose length is its capacity. -/
theorem MakesTables.enter (alloc : MakesTables p lib H)
    (jump : Mapped btcdRV64MakeSliceTrampolineBase btcdRV64MakeSliceTrampoline s.mem)
    (ex : TextAccess p btcdRV64MakeSliceTrampolineBase btcdRV64MakeSliceTrampoline.size)
    (body : Mapped btcdRV64MakeSliceBase btcdRV64MakeSlice s.mem)
    (known : e ∈ elements) (desc : Mapped e.base e.image s.mem)
    (read : Span p.readable e.base e.image.size)
    (pc : s.pc = btcdRV64MakeSliceTrampolineBase) (back : s.regs 1 = link)
    (even : link &&& ~~~1 = link) (type : s.regs 10 = e.base)
    (size : s.regs 11 = word n ∧ s.regs 12 = word n) (small : n < 2 ^ 63)
    (room : H.charge (e.width * n) ≤ H.room s.mem)
    (next : ∀ t, SliceReply p H (e.width * n) s t → (t.regs 10).toNat % 8 = 0 →
      Served p lib post t) : Served p lib post s :=
  alloc.reserve jump ex body known desc read pc back even type size le_rfl small room next

end BtcLean.Impl.ISA.RV64
