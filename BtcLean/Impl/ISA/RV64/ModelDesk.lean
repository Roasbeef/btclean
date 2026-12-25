import BtcLean.Impl.ISA.MultisigItem
import BtcLean.Impl.ISA.MultisigSceneCall
import BtcLean.Impl.ISA.RV64.MultisigEnv
import BtcLean.Impl.ISA.RV64.SpendAgree

/-!
  # The example memory at a call of opcodeCheckMultiSig on RV64

  The memory of the P2SH theorems gets an engine with its main stack and the
  operands of the opcode. They lie between the arena of the runtime and the
  stack, in memory that the runtime never gives away.

  Checked claims:
  * Every address of the example that the opcode may read keeps its value.
  * The stack area of the call is free, and the runtime knows it.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Call Seen)
open BtcLean.Impl.ISA.Multisig.Scene (scene scene_low)
open BtcLean.Impl.ISA.RV64.Runtime
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {unlocking script : List UInt8} {c : Call} {cur : Cursor} {flags : Script.Flags}
  {a x : Word} {n : Nat}

/-- The stack pointer inside the opcode. -/
def desk : Word := 0x20100000

/-- The memory at the first instruction of the opcode. -/
def called (unlocking script : List UInt8) (c : Call) (cur : Cursor) (flags : Script.Flags) :
    Memory := scene (mem unlocking script .none) tx c cur flags 0 script.length

/-- The inputs of the opcode: those of the P2SH theorems, and the engine without
the two words that the opcode writes. -/
def Given (x : Word) : Prop :=
  Input x ∨ (0x11000000 ≤ x.toNat ∧ x.toNat < 0x11110000) ∧
    ¬(0x11000128 ≤ x.toNat ∧ x.toNat < 0x11000130) ∧
    ¬(0x11000178 ≤ x.toNat ∧ x.toNat < 0x11000180)

/-- The first memory of the example is still there. -/
theorem called_same (h : Input x) :
    called unlocking script c cur flags x = mem unlocking script .none x :=
  scene_low (by unfold Input at h; omega)

/-- The records of the runtime are still there. -/
theorem called_record (h : arena.strict.records x) :
    called unlocking script c cur flags x = mem unlocking script .none x :=
  scene_low (by have := record_cells h; omega)

/-- A range of the engine is an input unless it touches one of the two words. -/
theorem given_high (low : 0x11000000 ≤ a.toNat) (high : a.toNat + n ≤ 0x11110000)
    (one : a.toNat + n ≤ 0x11000128 ∨ 0x11000130 ≤ a.toNat)
    (two : a.toNat + n ≤ 0x11000178 ∨ 0x11000180 ≤ a.toNat) : Span (Seen access Given) a n :=
  ⟨by omega, fun i hi => ⟨trivial, .inr (by
    have at_ := Pinned.place (by omega : a.toNat + n ≤ 2 ^ 64) hi
    omega)⟩⟩

/-- A range of the first inputs. -/
theorem given_input (h : Span Input a n) : Span (Seen access Given) a n :=
  h.mono fun _ k => ⟨trivial, .inl k⟩

/-- An input is no record. -/
theorem Given.user (h : Given x) : ¬arena.strict.records x := by
  rcases h with input | high
  · exact input.user
  exact fun mine => by
    have := record_cells mine
    omega

/-- What the runtime leaves alone at the call. -/
theorem called_safe {m : Memory} (free : ¬arena.strict.records x)
    (place : x.toNat < 0x10000000 ∨ 0x11000000 ≤ x.toNat ∧ x.toNat < 0x20000000 ∨
      desk.toNat ≤ x.toNat) : arena.strict.Safe desk m x := by
  have at_ : desk.toNat = 0x20100000 := rfl
  refine ⟨?_, free, ?_⟩
  · change x.toNat < 0x10000100 + _ ∨ 0x10000100 + 8 * 0x100000 ≤ x.toNat
    omega
  change x.toNat < 0x20000000 ∨ _
  omega

/-- So the runtime leaves the inputs alone. -/
theorem Given.safe {m : Memory} (h : Given x) : arena.strict.Safe desk m x :=
  called_safe h.user (by
    have at_ : desk.toNat = 0x20100000 := rfl
    unfold Given Input at h
    omega)

section

variable (one : unlocking.length ≤ 10000) (two : script.length ≤ 10000)

include one two

/-- The arena is empty at the call. -/
theorem called_room : 0x800000 ≤ arena.strict.room (called unlocking script c cur flags) :=
  (arena.strict.view _ _ fun _ mine => called_record mine).2 ▸ (started one two).room

/-- The stack area of the call. -/
theorem desk_frame : GoFrame access arena.strict ⟨desk, 0x10000, 648⟩ thread Given
    (called unlocking script c cur flags) (called unlocking script c cur flags) where
  held := {
    deep := by decide
    write := writable (by decide) (by decide)
    read := readable (by decide)
    records := fun x mine => by
      have := record_cells mine
      have := x.isLt
      change 0x10000 + 648 ≤ (x - (desk - word 0x10000)).toNat
      rw [BitVec.toNat_sub, show (desk - word 0x10000).toNat = 0x200f0000 by decide]
      omega }
  aligned := (by decide : desk.toNat % 8 = 0)
  used := {
    area := ⟨(by decide : desk.toNat + 648 ≤ 2 ^ 64), fun i hi => by
      have at_ := Pinned.place (n := 648) (base := desk) (by decide) hi
      have base : desk.toNat = 0x20100000 := rfl
      change i < 648 at hi
      refine called_safe (fun mine => ?_) (.inr (.inr ?_))
      · have := record_cells mine
        dsimp only at this
        omega
      · dsimp only
        omega⟩
    whole := fun x lo _ => .inr (le_trans (by decide) lo) }
  guard := ⟨by decide, readable (by decide),
    (high_input (by decide) (by decide)).mono fun _ => .inl⟩
  bound := by
    rw [Spend.TxRead.Spans.keep (P := Input) (fun _ h => called_same h)
      (high_input (by decide) (by decide)), guard_zero one two]
    decide
  off x input := by
    change 0x10000 + 648 ≤ (x - (desk - word 0x10000)).toNat
    have := x.isLt
    unfold Given Input at input
    rw [BitVec.toNat_sub, show (desk - word 0x10000).toNat = 0x200f0000 by decide]
    omega
  same _ _ := rfl
  safe _ input := input.safe

end

end BtcLean.Impl.ISA.RV64.Example
