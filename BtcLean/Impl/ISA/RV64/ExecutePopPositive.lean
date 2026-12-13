import BtcLean.Impl.ISA.RV64.ExecutePositiveCondition

/-!
  # The RV64 Boolean test on a one-byte positive item

  After nipN succeeds, PopBool reads the byte and compares it to
  zero and to the negative-zero marker. The final condition accepts
  the resulting Boolean when there is no pop error.

  Checked claims:
  * Any one-byte item other than 0 or 128 returns true from PopBool.
  * The final check returns nil when PopBool returns true and nil.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect during : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g : Word} {s t start : State}
  {respond : State → Option State} {buf : Word} {n : Nat} {op : UInt8} {out : Memory}

/-- After a successful nipN of a one-byte item other than zero and
negative zero, PopBool returns true and a nil error. -/
theorem leavePopPositive (mapped : Mapped btcdRV64PopBoolBase btcdRV64PopBool m)
    (ex : TextAccess p btcdRV64PopBoolBase btcdRV64PopBool.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) (nil : r 13 = 0) (one : r 11 = 1)
    (read : DataAccess p.readable (r 10) 1)
    (nz : readLE m (r 10) 1 ≠ 0) (pos : readLE m (r 10) 1 ≠ 128) :
    RunToRet (some p) ⟨btcdRV64PopBoolBase + 36, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 24 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = 1 ∧ t.regs 11 = 0 ∧ t.regs 12 = 0) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64PopBoolBase btcdRV64PopBool.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  rv_block mapped
  rw [one, ite_eq_right (by decide)]
  rv_block mapped
  simp only [BitVec.ofNat_eq_ofNat]
  refine ⟨read, ?_⟩
  rw [ite_eq_right (by rw [beq_iff_eq]; exact nz)]
  rv_block mapped
  rw [one, ite_eq_right (by decide)]
  rv_block mapped
  rw [ite_eq_left (by rw [bne_iff_ne]; exact pos)]
  rv_block mapped
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

/-- A true Boolean and a nil pop error make the final condition
return a nil error to the execution loop. -/
theorem leaveTrue (mapped : Mapped btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition m)
    (ex : TextAccess p btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) (yes : r 10 = 1) (nil : r 11 = 0) :
    RunToRet (some p) ⟨btcdRV64CheckErrorConditionBase + 282, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 48 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = 0 ∧ t.regs 11 = 0) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  rw [yes, ite_eq_right (by decide)]
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

/-- The linked stack pop at depth one returns true when the sole
item is a one-byte value other than zero and negative zero. -/
theorem popPositive (mapped : Mapped btcdRV64PopBoolBase btcdRV64PopBool m)
    (ex : TextAccess p btcdRV64PopBoolBase btcdRV64PopBool.size)
    (safe : DisjointRead sp 160 btcdRV64PopBoolBase btcdRV64PopBool.size)
    (nip : Mapped btcdRV64NipNBase btcdRV64NipN m)
    (nipEx : TextAccess p btcdRV64NipNBase btcdRV64NipN.size)
    (nipSafe : DisjointRead sp 160 btcdRV64NipNBase btcdRV64NipN.size)
    (write : Span p.writable sp 160) (read : Span p.readable sp 160)
    (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp + 160) (fits : sp.toNat + 160 < 2 ^ 64)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (clear : DisjointRead sp 160 (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat)
    (header : Span p.readable vm 24) (align : vm.toNat % 8 = 0)
    (update : DataAccess p.writable (vm + 8) 8)
    (data : Span p.readable main 24) (first : main.toNat % 8 = 0)
    (apart : DisjointRead sp 160 vm 24) (slot : DisjointRead sp 160 main 24)
    (ptr : r 10 = vm) (basePtr : readLE m vm 8 = main) (depth : readLE m (vm + 8) 8 = 1)
    (elem : SliceAt m main buf 1 cap) (access : DataAccess p.readable buf 1)
    (outside : DisjointRead sp 160 buf 1) (miss : DisjointRead (vm + 8) 8 buf 1)
    (nz : readLE m buf 1 ≠ 0) (pos : readLE m buf 1 ≠ 128)
    (even : r 1 &&& ~~~1 = r 1) :
    Returns p ⟨btcdRV64PopBoolBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = popped m sp vm (r 1) ∧
      t.regs 10 = 1 ∧ t.regs 11 = 0 ∧ t.regs 12 = 0) := by
  obtain ⟨_, ⟨pc, a, out⟩, call, _, step, addr, top, g, same, payload, one, _, nil, _⟩ :=
    popOne mapped ex safe nip nipEx nipSafe write read aligned stack fits guard clear room
      header align update data first apart slot ptr basePtr depth elem
  dsimp only at addr top g same payload one nil
  subst pc out
  have trace := call.tail step
  have image := CheckedTrace.mapped trace mapped ex.2
  have link := Spend.rvSlot (off := 136) (n := 8) read aligned
    (by decide) (by decide) (by decide)
  obtain ⟨before, t, path, ret, last, dest, back, goroutine, result⟩ :=
    leavePopPositive image ex top (popped_link apart m (r 1)) even link nil one
      (by rw [payload]; exact access)
      (by rw [payload, popped_read outside miss]; exact nz)
      (by rw [payload, popped_read outside miss]; exact pos)
  rw [BitVec.add_assoc, show (136 : Word) + 24 = 160 by rfl] at back
  exact ⟨before, t, trace.trans path, ret, last, dest, back.trans stack.symm,
    goroutine.trans g, result⟩

end BtcLean.Impl.ISA.RV64.Execute
