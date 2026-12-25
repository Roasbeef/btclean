import BtcLean.Impl.ISA.X86.InterpreterHelpers
import BtcLean.Impl.ISA.X86.ThrowTextCode

/-!
  # A number that is too long, in the constructor on x86-64

  The constructor of `CScriptNum` compares the size of the element with the
  limit first. If the element is longer, it builds an exception object and
  throws it.

  Checked claims:
  * Each of the five calls on this path gets the right arguments. The saved
    registers of the caller stay in their slots.

  The stack pointer of the constructor is `q`. The caller's is `q + 80`.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs q vec ptr back guard obj : Word} {r g : Nat → Word}
  {f : Flags} {n limit : Nat}

/-- The saved registers of the caller. -/
def throwSaved (g : Nat → Word) (back : Word) : List (Word × Word) :=
  [(48#64, g 3), (56#64, g 5), (64#64, g 12), (72#64, back)]

/-- The size test fails, and the constructor asks for an exception object. -/
theorem numberLong (helpers : StackHelpers p m) (room : ThrowRoom p q)
    (top : r 4 = q + 72#64) (link : readLE m (q + 72#64) 8 = back)
    (guardAt : readLE m (fs + 40#64) 8 = guard) (readGuard : UserSpan p.readable (fs + 40#64) 8)
    (awayGuard : DisjointRead (q - BitVec.ofNat 64 16392) 16472 (fs + 40#64) 8)
    (from_ : r 6 = vec) (largest : r 1 = word limit) (access : UserSpan p.readable vec 16)
    (gap : DisjointRead (q - BitVec.ofNat 64 16392) 16472 vec 16)
    (first : readLE m vec 8 = ptr) (last : readLE m (vec + 8#64) 8 = ptr + word n)
    (long : limit < n) (short : n < 2 ^ 64) :
    CheckedArrives p ⟨coreAMD64ReadNumberBase, r, f, m, fs⟩ (fun t =>
      (∃ heap, Calling q fs t.regs heap ThrowService.allocate.base
        (coreAMD64ReadNumberBase + 337) t) ∧ t.regs 7 = 16 ∧ t.regs 3 = q ∧
      Changes (spots q [(18446744073709551608#64, 8), (40#64, 32)]) m t.mem ∧
      Slots t.mem q (throwSaved r back) ∧ ∀ j ∈ [5, 12, 13, 14, 15], t.regs j = r j) := by
  have linked := (helpers .number).1
  have ex := (helpers .number).2
  simp only [Helper.base, Helper.image] at linked ex
  rw [show coreAMD64ReadNumberBase = coreAMD64ReadNumberBase + 0 by decide]
  have a8 : UserSpan p.readable (vec + 8#64) 8 := access.field 8 8 (by decide)
  have a0 : UserSpan p.readable vec 8 := by simpa using access.field 0 8 (by decide)
  have g8 := gap.field 8 8 (by decide)
  have g0 : DisjointRead (q - BitVec.ofNat 64 16392) 16472 vec 8 := fun i lt => gap i (by omega)
  have more : decide ((word limit).toNat < (word n).toNat) = true := by
    rw [Counts.value (n := n) short, Counts.value (n := limit) (by omega)]
    exact decide_eq_true long
  x86_steps 6 linked ex room [top, from_, largest, guardAt, first, last, more,
    StackReads.foreign awayGuard, StackReads.foreign g8, StackReads.foreign g0, Counts.distance,
    ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, ⟨_, .at_top (by
    dsimp only [ThrowService.base]; decide) rfl rfl rfl⟩, rfl, rfl, by spot_changes, ?_,
    by simp [put_apply]⟩
  simp only [Slots, throwSaved, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, List.forall_mem_nil _⟩ <;> x86_norm [link]

/-- The text of the error goes to a string. -/
theorem numberMessage (helpers : StackHelpers p m) (_room : ThrowRoom p q)
    (top : r 4 = q) (at_ : r 3 = q) (block : r 0 = obj) :
    CheckedArrives p ⟨coreAMD64ReadNumberBase + 337, r, f, m, fs⟩ (fun t =>
      (∃ heap, Calling q fs t.regs heap coreAMD64StringNewBase
        (coreAMD64ReadNumberBase + 355) t) ∧ t.regs 7 = q ∧
      t.regs 6 = coreAMD64NumberTextBase ∧ t.regs 3 = q ∧ t.regs 12 = obj ∧
      Changes (spots q [(18446744073709551608#64, 8)]) m t.mem ∧
      ∀ j ∈ [5, 13, 14, 15], t.regs j = r j) := by
  have linked := (helpers .number).1
  have ex := (helpers .number).2
  simp only [Helper.base, Helper.image] at linked ex
  x86_steps 1 linked ex _room [top, at_, block]
  exact ⟨by dsimp only; decide, _, .refl, ⟨_, .at_top (by dsimp only; decide) rfl rfl rfl⟩, rfl,
    show coreAMD64ReadNumberBase + 5758443#64 = coreAMD64NumberTextBase by decide, at_, rfl,
    by spot_changes, by simp [put_apply]⟩

/-- The object gets its own copy of the text. -/
theorem numberDescribe (helpers : StackHelpers p m) (_room : ThrowRoom p q)
    (top : r 4 = q) (at_ : r 3 = q) (block : r 12 = obj) :
    CheckedArrives p ⟨coreAMD64ReadNumberBase + 355, r, f, m, fs⟩ (fun t =>
      (∃ heap, Calling q fs t.regs heap ThrowService.describe.base
        (coreAMD64ReadNumberBase + 366) t) ∧ t.regs 7 = obj ∧ t.regs 6 = q ∧
      Changes (spots q [(18446744073709551608#64, 8)]) m t.mem ∧
      ∀ j ∈ [3, 5, 12, 13, 14, 15], t.regs j = r j) := by
  have linked := (helpers .number).1
  have ex := (helpers .number).2
  simp only [Helper.base, Helper.image] at linked ex
  x86_steps 1 linked ex _room [top, at_, block]
  exact ⟨by dsimp only; decide, _, .refl, ⟨_, .at_top (by
    dsimp only [ThrowService.base]; decide) rfl rfl rfl⟩, rfl, rfl, by spot_changes,
    by simp [put_apply]⟩

/-- The object gets its method table, and the string is released. -/
theorem numberClass (helpers : StackHelpers p m) (_room : ThrowRoom p q)
    (top : r 4 = q) (at_ : r 3 = q) (block : r 12 = obj) (write : UserSpan p.writable obj 8) :
    CheckedArrives p ⟨coreAMD64ReadNumberBase + 366, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(obj, 8)] m heap ∧ readLE heap obj 8 = coreAMD64NumberErrorTable ∧
      Calling q fs t.regs heap coreAMD64StringDisposeBase (coreAMD64ReadNumberBase + 285) t ∧
      t.regs 7 = q ∧ ∀ j ∈ [3, 5, 12, 13, 14, 15], t.regs j = r j) := by
  have linked := (helpers .number).1
  have ex := (helpers .number).2
  simp only [Helper.base, Helper.image] at linked ex
  x86_steps 3 linked ex _room [top, at_, block]
  exact ⟨by dsimp only; decide, _, .refl, _, storeLE_changes, (StackReads.eight _ _ _).trans
    (by decide), .at_top (by dsimp only; decide) rfl rfl rfl, rfl, by simp [put_apply]⟩

/-- The runtime gets the object and its class. -/
theorem numberRaise (helpers : StackHelpers p m) (_room : ThrowRoom p q)
    (top : r 4 = q) (block : r 12 = obj) :
    CheckedArrives p ⟨coreAMD64ReadNumberBase + 285, r, f, m, fs⟩ (fun t =>
      (∃ heap, Calling q fs t.regs heap ThrowService.raise.base
        (coreAMD64ReadNumberBase + 307) t) ∧ t.regs 7 = obj ∧
      t.regs 6 = coreAMD64NumberErrorType ∧ t.regs 2 = coreAMD64NumberErrorEnd ∧
      Changes (spots q [(18446744073709551608#64, 8)]) m t.mem ∧
      ∀ j ∈ [3, 5, 12, 13, 14, 15], t.regs j = r j) := by
  have linked := (helpers .number).1
  have ex := (helpers .number).2
  simp only [Helper.base, Helper.image] at linked ex
  x86_steps 1 linked ex _room [top, block]
  exact ⟨by dsimp only; decide, _, .refl, ⟨_, .at_top (by
    dsimp only [ThrowService.base]; decide) rfl rfl rfl⟩, rfl,
    show coreAMD64ReadNumberBase + 9282112#64 = coreAMD64NumberErrorType by decide,
    show coreAMD64ReadNumberBase + 18446744073709551344#64 = coreAMD64NumberErrorEnd by decide,
    by spot_changes, by simp [put_apply]⟩

end BtcLean.Impl.ISA.X86.Interpreter
