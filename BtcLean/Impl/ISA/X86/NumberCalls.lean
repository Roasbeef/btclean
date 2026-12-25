import BtcLean.Impl.ISA.X86.NumberPop
import BtcLean.Impl.ISA.X86.NumberPush

/-!
  # Calls of PopInt and PushInt on x86-64

  Checked claims:
  * A routine that calls PopInt keeps its frame. It goes on with the parsed top
    item and the other items, or with an error for an empty stack.
  * A routine that calls PushInt keeps its frame and goes on with the encoding
    of the number on top of the stack.
-/

namespace BtcLean.Impl.ISA.X86.StackStage

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.ScriptNum

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)}
  {sp g stk main ret : Word} {depth d slots cost : Nat} {I : Word → Prop}
  {start first m : Memory} {l : Fields} {xs : List Item} {u : State} {post : State → Prop} {n : Int}

/-- The routine calls PopInt and continues in both cases. -/
theorem popParsed (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs m)
    (at_ : Enters btcdAMD64StackPopIntBase ret sp g m u) (needs : PopCode p lib H d I start)
    (deep : 208 + d ≤ depth ∧ 272 ≤ depth) (canonical : ret.toNat < 2 ^ 47)
    (object : u.regs 0 = stk) (lax : Lax p I start stk) (seen : ∀ x ∈ xs, x.At p I start)
    (room : cost + H.charge 24 ≤ H.room first) (avoid : Avoid l [(0, 8)] L.top) (fits : 8 ≤ L.frame)
    (good : ∀ t x ys, xs = x :: ys → Runs ret sp g t → Parsed 4 x.bytes (t.regs 0) (t.regs 3) →
      StackStage p H L rs sp g depth I start first stk main slots l (cost + H.charge 24) ys t.mem →
      Served p lib post t)
    (bad : ∀ t, xs = [] → Runs ret sp g t → t.regs 3 ≠ 0 →
      Stage p H L rs sp g depth I start first l (cost + H.charge 24) t.mem → Served p lib post t) :
    Served p lib post u := by
  have frame := b.stage.kept.frame
  have hidden := at_.hidden frame (by omega)
  have fits' : 16 ≤ 8 + L.top := by unfold Layout.top; omega
  have ⟨owned, holds⟩ := b.object at_ (d := depth - 8) (top := 16) (by omega) fits'
  refine (PopNumber.pop_run (at_.enter frame needs.pop (d := depth - 8) (by omega) fits' canonical)
    needs (by omega) object lax owned holds seen (by
      have := b.stage.effect.grown.room
      have := hidden.grown.room
      omega)).bind fun t ⟨back, out, e⟩ => ?_
  cases xs with
  | nil => exact bad t rfl (at_.back back) out (b.visit (ys := []) at_ (by omega) e avoid fits).1
  | cons x ys =>
    exact good t x ys rfl (at_.back back) out.1 ((b.visit at_ (by omega) e avoid fits).2 out.2)

/-- The routine calls PushInt. -/
theorem pushEncoding (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs m)
    (at_ : Enters btcdAMD64PushIntBase ret sp g m u) (needs : PushCode p lib H d I start)
    (deep : 128 + d ≤ depth) (canonical : ret.toNat < 2 ^ 47) (object : u.regs 0 = stk)
    (arg : u.regs 3 = BitVec.ofInt 64 n) (small : n.natAbs < 2 ^ 63) (free : xs.length < slots)
    (room : cost + H.charge 9 ≤ H.room first) (avoid : Avoid l [(0, 16)] L.top)
    (fits : 16 ≤ L.frame)
    (next : ∀ t x, x.bytes = encode n → Runs ret sp g t → NewItem p H x first t.mem →
      StackStage p H L rs sp g depth I start first stk main slots l (cost + H.charge 9) (x :: xs)
        t.mem → Served p lib post t) :
    Served p lib post u := by
  have frame := b.stage.kept.frame
  have hidden := at_.hidden frame (by omega)
  have fits' : 24 ≤ 8 + L.top := by unfold Layout.top; omega
  have ⟨owned, holds⟩ := b.object at_ (d := depth - 8) (top := 24) (by omega) fits'
  refine (NumberPush.push_run (at_.enter frame needs.push (d := depth - 8) (by omega) fits'
    canonical) needs (by omega) object arg small owned holds free (by
      have := b.stage.effect.grown.room
      have := hidden.grown.room
      omega)).bind fun t ⟨back, ⟨x, bytes, new, holds⟩, e⟩ => ?_
  exact next t x bytes (at_.back back) (new.before (b.stage.effect.grown.trans hidden.grown))
    ((b.visit at_ (by omega) e avoid fits).2 holds)

end BtcLean.Impl.ISA.X86.StackStage
