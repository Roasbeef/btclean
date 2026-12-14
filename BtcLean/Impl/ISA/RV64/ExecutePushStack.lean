import BtcLean.Impl.ISA.RV64.ExecutePushStore

/-!
  # The RV64 data push frame and stack allocation

  From the dispatcher's stack pointer the two return slots lie at
  offsets zero and 104. The last argument spill ends at offset 208.
  The stack backing array holds a free 24-byte slot at the old depth.

  Checked claims:
  * The next slot is writable and aligned.
  * The caller's engine and dispatcher entry frame are disjoint from
    the selected slot, which also misses the barrier word.
  * The backing allocation bounds the represented capacity.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {sp bp vm g data : Word} {r : Nat → Word} {m heap : Memory}
  {bytes rest : List UInt8} {pos cap ordinal count : Nat} {token : Script.Token} {s t : State}

variable {main : Word} {d slots : Nat}

/-- The combined dispatcher and opcode frames, engine, runtime flag
and data stack have the required access and separation. -/
structure PushStack (p : Permissions) (sp vm main : Word) (d slots : Nat) : Prop where
  /-- The nested stack slots can be read. -/
  read : Span p.readable sp 208
  /-- Both methods can spill to their stack and argument slots. -/
  write : Span p.writable sp 208
  /-- The dispatcher stack pointer is word aligned. -/
  align : sp.toNat % 8 = 0
  /-- The complete engine is readable. -/
  engine : Span p.readable vm 440
  /-- The dispatcher can change the depth. -/
  update : Span p.writable vm 440
  /-- The engine has aligned word fields. -/
  aligned : vm.toNat % 8 = 0
  /-- The backing allocation has room for the new header. -/
  space : d < slots
  /-- The complete array of stack items is writable. -/
  items : Span p.writable main (24 * slots)
  /-- The backing allocation is word aligned. -/
  first : main.toNat % 8 = 0
  /-- The engine is outside the nested frames. -/
  clear : DisjointRead sp 208 vm 440
  /-- The backing allocation is outside the nested frames. -/
  separate : DisjointRead sp 208 main (24 * slots)
  /-- The backing allocation is outside the engine. -/
  away : DisjointRead vm 440 main (24 * slots)
  /-- The runtime barrier flag is readable. -/
  barrier : DataAccess p.readable btcdRV64Barrier 4
  /-- The nested frame stores preserve the flag. -/
  flag : DisjointRead sp 208 btcdRV64Barrier 4
  /-- The depth store preserves the flag. -/
  engineFlag : DisjointRead vm 440 btcdRV64Barrier 4
  /-- Every item store preserves the flag. -/
  stackFlag : DisjointRead main (24 * slots) btcdRV64Barrier 4

/-- Every slot fits a signed Go index because all 24-byte headers
fit in the address space. -/
theorem PushStack.bound (h : PushStack p sp vm main d slots) : slots < 2 ^ 63 := by
  have := h.items.1
  omega

/-- The next item is a writable aligned 24-byte header clear of the
engine, both frame areas and the runtime flag. -/
theorem PushStack.slot (h : PushStack p sp vm main d slots) :
    Span p.writable (StackPush.slot main d) 24 ∧ (StackPush.slot main d).toNat % 8 = 0 ∧
    DisjointRead sp 208 (StackPush.slot main d) 24 ∧
    DisjointRead (StackPush.slot main d) 24 vm 440 ∧
    DisjointRead (StackPush.slot main d) 24 btcdRV64Barrier 4 := by
  have space := h.space
  have fits : 24 * d + 24 ≤ 24 * slots := by omega
  refine ⟨h.items.field _ _ fits, ?_, h.separate.field _ _ fits,
    (h.away.field _ _ fits).flip, h.stackFlag.storeField _ _ fits⟩
  have := h.items.1
  have := h.first
  rw [StackPush.slot, word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- No writable stack or engine bytes can overlap the executable text. -/
theorem pushCodeApart {a b : Word} {n k : Nat} (write : Span p.writable a n)
    (ex : TextAccess p b k) : DisjointRead a n b k := by
  intro i hi
  by_contra! h
  have bad := write.2 _ h
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm a, BitVec.sub_add_cancel] at bad
  exact p.protectedCode _ (ex.2.2 i hi) bad

end BtcLean.Impl.ISA.RV64.Execute
