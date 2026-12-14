import BtcLean.Impl.ISA.RV64.ExecuteCastScan

/-!
  # The linked RV64 PopBool call on a represented slice

  Popping the only stack item invokes nipN with index zero. Its
  checked return supplies the pointer and length used by the loop.

  Checked claims:
  * PopBool returns castToBool of the original bytes and a nil error.
  * The stack depth becomes zero. The frame stores and depth change
    leave the represented bytes intact.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes : List UInt8} {i n : Nat}

variable {buf : Word}

/-- At depth one, PopBool removes the sole slice and returns its
Script Boolean with a nil error, restoring the caller's registers
for the stack pointer and goroutine. -/
theorem popPayload (mapped : Mapped btcdRV64PopBoolBase btcdRV64PopBool m)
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
    (elem : SliceAt m main buf (word bytes.length) cap)
    (access : Span p.readable buf bytes.length) (limit : bytes.length < 2 ^ 63)
    (outside : DisjointRead sp 160 buf bytes.length)
    (miss : DisjointRead (vm + 8) 8 buf bytes.length)
    (view : ∀ j (hj : j < bytes.length), m (buf + word j) = bytes[j].toBitVec)
    (even : r 1 &&& ~~~1 = r 1) :
    Returns p ⟨btcdRV64PopBoolBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = popped m sp vm (r 1) ∧
      t.regs 10 = (if Script.castToBool bytes then 1 else 0) ∧
      t.regs 11 = 0 ∧ t.regs 12 = 0) := by
  obtain ⟨_, ⟨pc, a, out⟩, call, _, step, addr, top, g, same, payload, size, _, nil, _⟩ :=
    popOne mapped ex safe nip nipEx nipSafe write read aligned stack fits guard clear room
      header align update data first apart slot ptr basePtr depth elem
  dsimp only at addr top g same payload size nil
  subst pc out
  have trace := call.tail step
  have image := CheckedTrace.mapped trace mapped ex.2
  have link := Spend.rvSlot (off := 136) (n := 8) read aligned
    (by decide) (by decide) (by decide)
  have readable (j : Nat) (hj : j < bytes.length) :
      readLE (popped m sp vm (r 1)) (buf + word j) 1 = word bytes[j].toNat := by
    rw [popped_read (outside.field j 1 (by omega)) (miss.field j 1 (by omega)),
      readByte, view j hj]
    change bytes[j].toBitVec.zeroExtend 64 = word bytes[j].toBitVec.toNat
    exact (show ∀ x : BitVec 8, x.zeroExtend 64 = word x.toNat from
      fun x => by simp [word]) _
  obtain ⟨before, t, path, ret, last, dest, back, goroutine, result⟩ :=
    leavePopPayload image ex top (popped_link apart m (r 1)) even link nil payload size
      limit access readable
  rw [BitVec.add_assoc, show (136 : Word) + 24 = 160 by rfl] at back
  exact ⟨before, t, trace.trans path, ret, last, dest, back.trans stack.symm,
    goroutine.trans g, result⟩

end BtcLean.Impl.ISA.RV64.Execute
