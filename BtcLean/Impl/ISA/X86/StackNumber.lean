import BtcLean.Impl.ISA.X86.NumberPop
import BtcLean.Impl.ISA.X86.NumberPush

/-!
  # Numbers in the functions of the stack opcodes on x86-64

  OP_PICK and OP_ROLL pop a number, and OP_SIZE pushes one.

  Checked claims:
  * After PopInt the function goes on with the number and the other items, or
    with an error.
  * After PushInt the encoding of the number is on top of the stack, and its
    bytes are new.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.ScriptStack (Holds ranges)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ScriptNum.encode ScriptNum.read)
open BtcLean.Script.Interpreter (readNumber)

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)}
  {sp g stk main ret : Word} {depth d slots cost : Nat} {I : Word → Prop}
  {start first m : Memory} {l : Fields} {xs : List Item} {u : State} {post : State → Prop}

/-- The function calls PopInt and continues in both cases. -/
theorem StackStage.popInt
    (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs m)
    (at_ : Enters btcdAMD64StackPopIntBase ret sp g m u) (needs : PopCode p lib H d I start)
    (lax : Lax p I start stk) (seen : ∀ x ∈ xs, x.At p I start)
    (deep : 208 + d ≤ depth ∧ 272 ≤ depth) (canonical : ret.toNat < 2 ^ 47)
    (object : u.regs 0 = stk) (room : cost + H.charge 24 ≤ H.room first)
    (avoid : Avoid l [(0, 8)] L.top) (fits : 8 ≤ L.frame)
    (good : ∀ t x ys n, xs = x :: ys → readNumber x.bytes = .ok n → Runs ret sp g t →
      t.regs 0 = BitVec.ofInt 64 n → t.regs 3 = 0 →
      StackStage p H L rs sp g depth I start first stk main slots l (cost + H.charge 24) ys t.mem →
      Served p lib post t)
    (bad : ∀ t, (∀ x ys n, xs = x :: ys → readNumber x.bytes ≠ .ok n) → Runs ret sp g t →
      t.regs 3 ≠ 0 → Stage p H L rs sp g depth I start first l (cost + H.charge 24) t.mem →
      Served p lib post t) :
    Served p lib post u := by
  have frame := b.stage.kept.frame
  have fits' : 16 ≤ 8 + L.top := by unfold Layout.top; omega
  have ⟨owned, holds⟩ := b.object at_ (d := depth - 8) (top := 16) (by omega) fits'
  have hidden := (at_.hidden frame (by omega)).grown.room
  have before := b.stage.effect.grown.room
  refine (PopNumber.pop_run (at_.enter frame needs.pop (d := depth - 8) (slots := 16) (by omega)
    fits' canonical) needs (by omega) object lax owned holds seen (by omega)).bind
    fun t ⟨back, out, e⟩ => ?_
  have run := at_.back back
  have ⟨stage, later⟩ := b.visit (ys := xs.tail) at_ (by omega) e avoid fits
  cases xs with
  | nil => exact bad t (fun _ _ _ eq => by cases eq) run out stage
  | cons x ys =>
  obtain ⟨parsed, holds⟩ := out
  unfold Parsed at parsed
  cases eq : ScriptNum.read false 4 x.bytes with
  | none =>
    rw [eq] at parsed
    refine bad t (fun x' ys' n eq' => ?_) run parsed stage
    cases eq'
    simp [readNumber, eq]
  | some n =>
    rw [eq] at parsed
    exact good t x ys n rfl (by simp [readNumber, eq]) run parsed.1 parsed.2 (later holds)

/-- The function calls PushInt and continues. -/
theorem StackStage.pushInt {n : Int}
    (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs m)
    (at_ : Enters btcdAMD64PushIntBase ret sp g m u) (needs : PushCode p lib H d I start)
    (deep : 128 + d ≤ depth) (canonical : ret.toNat < 2 ^ 47)
    (object : u.regs 0 = stk) (number : u.regs 3 = BitVec.ofInt 64 n) (small : n.natAbs < 2 ^ 63)
    (free : xs.length < slots) (room : cost + H.charge 9 ≤ H.room first)
    (avoid : Avoid l [(0, 16)] L.top) (fits : 16 ≤ L.frame)
    (next : ∀ t x, Runs ret sp g t → x.bytes = ScriptNum.encode n → NewItem p H x first t.mem →
      StackStage p H L rs sp g depth I start first stk main slots l (cost + H.charge 9) (x :: xs)
        t.mem → Served p lib post t) :
    Served p lib post u := by
  have frame := b.stage.kept.frame
  have fits' : 24 ≤ 8 + L.top := by unfold Layout.top; omega
  have ⟨owned, holds⟩ := b.object at_ (d := depth - 8) (top := 24) (by omega) fits'
  have hidden := (at_.hidden frame (by omega)).grown
  have before := b.stage.effect.grown.trans hidden
  have space := before.room
  refine (NumberPush.push_run (at_.enter frame needs.push (d := depth - 8) (slots := 24) (by omega)
    fits' canonical) needs (by omega) object number small owned holds free (by omega)).bind
    fun t ⟨back, ⟨x, bytes, ⟨J, new, seen⟩, holds⟩, e⟩ => ?_
  exact next t x (at_.back back) bytes
    ⟨J, fun y mine => ⟨(new y mine).1, fun old => (new y mine).2 (before.live y old)⟩, seen⟩
    ((b.visit at_ (by omega) e avoid fits).2 holds)

end BtcLean.Impl.ISA.X86
