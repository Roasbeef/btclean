import BtcLean.Impl.ISA.X86.CheckSigLinked
import BtcLean.Impl.ISA.X86.CountTests
import BtcLean.Impl.ISA.X86.HeapCall
import BtcLean.Impl.ISA.X86.WalkTactic

/-!
  # The storage call of prevector::change_capacity on x86-64

  Core grows a script object through one shared function. An inline
  object needs its first heap block. An external one resizes the block
  that it has.

  Checked claims:
  * An inline object calls malloc with the new capacity.
  * An external object calls realloc with its block and the new capacity.
  * The epilogue restores the caller's registers.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The linked address of prevector::change_capacity. -/
abbrev grow : Word := coreAMD64PrevectorChangeBase

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {f : Flags}
  {sp fs obj data back guard size : Word} {n c : Nat}

/-- The callee-saved registers in the body. The object and the two sizes
replace RBX, RBP and R12. -/
def growLive (g : Nat → Word) (obj want size : Word) : Nat → Word
  | 3 => obj
  | 5 => want
  | 12 => size
  | j => g j

/-- The slots that the epilogue reads. -/
structure GrowSaved (m : Memory) (sp : Word) (g : Nat → Word) (guard back : Word) : Prop where
  /-- The stack guard. -/
  guard : readLE m (sp + 8#64) 8 = guard
  /-- RBX. -/
  rbx : readLE m (sp + 16#64) 8 = g 3
  /-- RBP. -/
  rbp : readLE m (sp + 24#64) 8 = g 5
  /-- R12. -/
  r12 : readLE m (sp + 32#64) 8 = g 12
  /-- The return address. -/
  back : readLE m (sp + 40#64) 8 = back

/-- The function calls malloc for an inline object. -/
theorem growInline (code : Linked p m) (room : StackRoom p 4112 48 0 sp)
    (top : r 4 = sp + 40#64) (kept : ∀ j ∈ calleeSaved, r j = g j)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 4112) 4160 (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (link : readLE m (sp + 40#64) 8 = back)
    (dst : r 7 = obj) (want : r 6 = word c) (large : 28 < c) (small : c < 2 ^ 31)
    (access : UserSpan p.readable (obj + 28#64) 4)
    (gap : DisjointRead (sp - BitVec.ofNat 64 4112) 4160 (obj + 28#64) 4)
    (field : readLE m (obj + 28#64) 4 = word n) (short : n ≤ 28) :
    CheckedArrives p ⟨grow + 0, r, f, m, fs⟩ (fun t => ∃ heap,
      Calling sp fs (growLive g obj (word c) (word n)) heap (HeapService.malloc).base
        (grow + 128) t ∧ t.regs 7 = word c ∧ Changes (spots sp [(8, 32)]) m heap ∧
      GrowSaved heap sp g guard back) := by
  have ex := (code .capacity).2
  replace code := (code .capacity).1
  simp only [Code.base, Code.image] at code ex
  have low := Counts.low (n := n) (by omega)
  have lowc := Counts.low (n := c) (by omega)
  have value := Counts.value (n := n) (by omega)
  have direct := Counts.inline (n := n) (by omega)
  have valuec := Counts.value (n := c) (by omega)
  have directc := Counts.inline (n := c) (by omega)
  rw [calleeSaved_all] at kept
  x86_walk code ex room [top, dst, want, field, low, lowc, value, direct, valuec, directc,
    Counts.low28, StackReads.foreign away, StackReads.foreignTop away, StackReads.foreign gap,
    StackReads.foreignTop gap, short, Nat.not_le.mpr large, decide_true, decide_false,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, _, ⟨?_, rfl, by rw [linkSlot_eq], ?_, ?_⟩, ?_, ?_, ?_⟩
  · dsimp only; decide
  · rw [linkSlot_eq]; rfl
  · simp [calleeSaved, put_apply, growLive, kept]
  · simp [put_apply]
  · spot_changes
  · constructor <;> x86_norm [canary, kept, link]

/-- The function calls realloc for an external object. -/
theorem growExternal (code : Linked p m) (room : StackRoom p 4112 48 0 sp)
    (top : r 4 = sp + 40#64) (kept : ∀ j ∈ calleeSaved, r j = g j)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 4112) 4160 (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (link : readLE m (sp + 40#64) 8 = back)
    (dst : r 7 = obj) (want : r 6 = word c) (large : 28 < c) (small : c < 2 ^ 31)
    (access : UserSpan p.readable (obj + 28#64) 4) (access8 : UserSpan p.readable obj 8)
    (gap : DisjointRead (sp - BitVec.ofNat 64 4112) 4160 (obj + 28#64) 4)
    (gap8 : DisjointRead (sp - BitVec.ofNat 64 4112) 4160 obj 8)
    (field : readLE m (obj + 28#64) 4 = word n) (long : 28 < n) (limit : n < 2 ^ 32)
    (ptr : readLE m obj 8 = data) :
    CheckedArrives p ⟨grow + 0, r, f, m, fs⟩ (fun t => ∃ heap,
      Calling sp fs (growLive g obj (word c) (word n)) heap (HeapService.realloc).base
        (grow + 98) t ∧ t.regs 7 = data ∧ t.regs 6 = word c ∧
      Changes (spots sp [(8, 32)]) m heap ∧ GrowSaved heap sp g guard back) := by
  have ex := (code .capacity).2
  replace code := (code .capacity).1
  simp only [Code.base, Code.image] at code ex
  have low := Counts.low (n := n) (by omega)
  have lowc := Counts.low (n := c) (by omega)
  have value := Counts.value (n := n) (by omega)
  have direct := Counts.inline (n := n) (by omega)
  have valuec := Counts.value (n := c) (by omega)
  have directc := Counts.inline (n := c) (by omega)
  rw [calleeSaved_all] at kept
  x86_walk code ex room [top, dst, want, field, low, lowc, value, direct, valuec, directc,
    Counts.low28, StackReads.foreign away, StackReads.foreignTop away, StackReads.foreign gap,
    StackReads.foreignTop gap, StackReads.foreign gap8, StackReads.foreignTop gap8, ptr,
    Nat.not_le.mpr long, Nat.not_le.mpr large, decide_false,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, _, ⟨?_, rfl, by rw [linkSlot_eq], ?_, ?_⟩, ?_, ?_,
    ?_, ?_⟩
  · dsimp only; decide
  · rw [linkSlot_eq]; rfl
  · simp [calleeSaved, put_apply, growLive, kept]
  · simp [put_apply]
  · simp [put_apply]
  · spot_changes
  · constructor <;> x86_norm [canary, kept, link]

/-- The epilogue returns with the caller's registers. -/
theorem growLeave {size want : Word} (code : Linked p m) (room : StackRoom p 4112 48 0 sp)
    (top : r 4 = sp) (kept : ∀ j ∈ calleeSaved, r j = growLive g obj want size j)
    (tls : UserSpan p.readable (fs + 40#64) 8) (canary : readLE m (fs + 40#64) 8 = guard)
    (saved : GrowSaved m sp g guard back) (user : back.toNat < 2 ^ 47) :
    CheckedArrives p ⟨grow + 50, r, f, m, fs⟩ (fun t => t.pc = back ∧ t.regs 4 = sp + 48#64 ∧
      (∀ j ∈ calleeSaved, t.regs j = g j) ∧ t.fsBase = fs ∧ t.mem = m) := by
  have ex := (code .capacity).2
  replace code := (code .capacity).1
  simp only [Code.base, Code.image] at code ex
  obtain ⟨s8, s16, s24, s32, s40⟩ := saved
  rw [calleeSaved_all] at kept
  x86_walk code ex room [top, s8, s16, s24, s32, s40, canary, BitVec.sub_self,
    beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp [calleeSaved, growLive, kept]

end BtcLean.Impl.ISA.X86.CheckSig
