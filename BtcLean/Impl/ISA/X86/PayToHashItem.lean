import BtcLean.Impl.ISA.X86.PayToHashPop

/-!
  # An item of the data stack on x86-64

  Checked claims:
  * An item stays in place while a routine writes its own frame, and during a
    pop of another item.
  * A routine passes the stack and its items to a callee.
  * A pop returns the slice header of the item.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.OpCheckSig (Items)

/-- The bytes of an item as an opcode finds them. They lie apart from the
length of the stack, which the opcode changes before it reads them. -/
structure ItemAt (p : Permissions) (H : GoHeap) (a : StackArea) (vm : Word) (m : Memory)
    (slot ptr room : Word) (bytes : List UInt8) : Prop where
  /-- The slot can be read. -/
  place : Source p H a m slot 24
  /-- The slot is not the length of the stack. -/
  low : DisjointRead (vm + 296) 8 slot 24
  /-- The slice header. -/
  header : SliceAt m slot ptr (word bytes.length) room
  /-- The length is at most the capacity. -/
  fits : bytes.length ≤ room.toNat ∧ room.toNat < 2 ^ 63
  /-- The bytes can be read. -/
  source : Source p H a m ptr bytes.length
  /-- The bytes. -/
  stored : Stored ptr bytes m
  /-- The bytes are not the length of the stack. -/
  apart : DisjointRead (vm + 296) 8 ptr bytes.length

variable {p : Permissions} {H : GoHeap} {a : StackArea} {L : Layout}
  {sp g main ret vm slot ptr room x : Word} {depth n cap j k d top cost : Nat} {I : Word → Prop}
  {start first m heap : Memory} {u : State} {l : Fields} {rs : List (Word × Nat)}
  {bytes : List UInt8}

/-- The item as seen by a callee. -/
theorem ItemAt.callee (h : ItemAt p H a vm m slot ptr room bytes) (held : StackArea.Held p H a)
    (deep : k + d ≤ a.depth) (fits : top ≤ k + a.top) :
    ItemAt p H (a.callee k d top) vm m slot ptr room bytes :=
  { h with place := h.place.callee held deep fits, source := h.source.callee held deep fits }

/-- Steps that spare the slot and the bytes keep the item. -/
theorem ItemAt.after (h : ItemAt p H a vm m slot ptr room bytes)
    (e : GoEffect p writerAssert H a.sp rs cost m heap) (one : Clear rs slot 24)
    (two : Clear rs ptr bytes.length) : ItemAt p H a vm heap slot ptr room bytes where
  place := ⟨h.place.1, h.place.2.1.mono fun _ s => s.grown e.grown, h.place.2.2⟩
  low := h.low
  header :=
    have part (off : Nat) (le : off + 8 ≤ 24) := e.read (h.place.2.1.field off 8 le)
      (one.field off 8 le)
    ⟨(part 0 (by decide)).trans h.header.1, (part 8 (by decide)).trans h.header.2.1,
      (part 16 (by decide)).trans h.header.2.2⟩
  fits := h.fits
  source := ⟨h.source.1, h.source.2.1.mono fun _ s => s.grown e.grown, h.source.2.2⟩
  stored i hi := (e.kept _ (h.source.2.1.2 i hi) fun r mem => two r mem i hi).trans (h.stored i hi)
  apart := h.apart

/-- The item during steps that write only the frame. -/
theorem ItemAt.kept (h : ItemAt p H ⟨sp, depth, L.top⟩ vm m slot ptr room bytes)
    (k : Kept p H L sp g depth I start m l cost heap) :
    ItemAt p H ⟨sp, depth, L.top⟩ vm heap slot ptr room bytes :=
  h.after k.effect (k.clear h.place) (k.clear h.source)

/-- The stack area of a callee starts at its stack pointer. -/
theorem area_enter (at_ : Enters x ret sp g m u) (d top slots : Nat) :
    (StackArea.mk sp depth slots).callee 8 d top = ⟨u.regs 4, d, top⟩ :=
  congrArg (fun b => (⟨b, d, top⟩ : StackArea)) at_.1.stack.symm

/-- A routine passes an item to its callee. -/
theorem ItemAt.enter (h : ItemAt p H ⟨sp, depth, L.top⟩ vm m slot ptr room bytes)
    (k : Kept p H L sp g depth I start first l cost m) (at_ : Enters x ret sp g m u)
    (deep : 8 + d ≤ depth) (fits : top ≤ 8 + L.top) :
    ItemAt p H ⟨u.regs 4, d, top⟩ vm u.mem slot ptr room bytes := by
  rw [← area_enter (depth := depth) (slots := L.top) at_]
  exact (h.kept (k.rebase.entered at_ (by omega))).callee k.frame.held deep fits

/-- A routine passes the header of the stack to its callee. -/
theorem items_enter (h : Items p H ⟨sp, depth, L.top⟩ I m vm main n cap)
    (k : Kept p H L sp g depth I start first l cost m) (at_ : Enters x ret sp g m u)
    (deep : 8 + d ≤ depth) (fits : top ≤ 8 + L.top) :
    Items p H ⟨u.regs 4, d, top⟩ I u.mem vm main n cap ∧
      readLE u.mem (vm + 296) 8 = readLE m (vm + 296) 8 := by
  have inner := k.rebase.entered at_ (by omega)
  rw [← area_enter (depth := depth) (slots := L.top) at_]
  exact ⟨(h.kept inner).1.within inner.frame deep fits, (h.kept inner).2⟩

/-- One pop from its call to its return. The other items stay in place. -/
theorem pop_item (b : Stage p H L rs sp g depth I start first l cost m)
    (mine : (vm + 296, 8) ∈ rs) (at_ : Enters btcdAMD64NipNBase ret sp g m u)
    (canonical : ret.toNat < 2 ^ 47)
    (nip : Linked p I start (btcdAMD64NipNBase, btcdAMD64NipN)) (user : Canonical p)
    (deep : 144 ≤ depth) (high : 16 ≤ L.frame)
    (u0 : u.regs 0 = vm + 288) (u3 : u.regs 3 = 0)
    (items : Items p H ⟨sp, depth, L.top⟩ I m vm main n cap) (small : j + 1 < 2 ^ 31)
    (size : readLE m (vm + 296) 8 = word (j + 1))
    (item : ItemAt p H ⟨sp, depth, L.top⟩ vm m (main + word (24 * j)) ptr room bytes)
    (avoid : Avoid l [(0, 16)] L.top) :
    CheckedArrives p u fun t => (Runs ret sp g t ∧ t.regs 0 = ptr ∧
        t.regs 3 = word bytes.length ∧ t.regs 1 = room ∧ t.regs 7 = 0) ∧
      Stage p H L rs sp g depth I start first l cost t.mem ∧
      Items p H ⟨sp, depth, L.top⟩ I t.mem vm main n cap ∧
      readLE t.mem (vm + 296) 8 = word j ∧
      ∀ slot ptr room bytes, ItemAt p H ⟨sp, depth, L.top⟩ vm m slot ptr room bytes →
        ItemAt p H ⟨sp, depth, L.top⟩ vm t.mem slot ptr room bytes := by
  refine arrives_mono (pop_call b mine at_ canonical nip user deep high u0 u3 items small size
    item.place item.header avoid) fun t ⟨run, e, b, items, count⟩ => ⟨run, b, items, count, ?_⟩
  intro slot ptr room bytes h
  have clear {x : Word} {k : Nat} (source : Source p H ⟨sp, depth, L.top⟩ m x k)
      (apart : DisjointRead (vm + 296) 8 x k) : Clear ([(vm + 296, 8)] ++ [(sp, 16)]) x k :=
    fun r mem => by
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
        at mem
      rcases mem with rfl | rfl
      · exact apart
      simpa [word] using b.kept.frame.held.apart (off := 0) source.2.2
        (show 0 + 16 ≤ L.top by unfold Layout.top; omega)
  exact h.after e (clear h.place h.low) (clear h.source h.apart)

end BtcLean.Impl.ISA.X86.PayToHash
