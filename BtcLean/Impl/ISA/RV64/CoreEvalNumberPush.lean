import BtcLean.Impl.ISA.RV64.CoreEvalMoveCall
import BtcLean.Impl.ISA.RV64.CoreEvalNumberWrite

/-!
  # A handler pushes a number on RV64

  Five places of EvalScript turn a number into bytes and move the bytes onto
  the script stack. They differ only in the registers and in the slot of the
  vector.

  Checked claims:
  * The stack has one more element, the encoding of the number.
  * The vector of the frame gave its block away, so the handler has nothing
    to release.
  * The other slots of the frame keep their values.
  * Five requests are enough.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open CoreSha (saved)
open CoreSpend
open BtcLean.Script.ScriptNum (encode)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell old out b1 b2 goal o : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {g : Nat → Word} {u : State} {post : State → Prop} {v : Int}

/-- The code of a handler after the first call: it passes the vector at `o`
to the second call, and then finds no block to release. -/
def PushCode (p : Permissions) (E : EvalCall) (o : Word) (g : Nat → Word) (b1 b2 goal : Word)
    (Fin : (Nat → Word) → Prop) : Prop :=
  ∀ w, CallSite E.sp g b1 w → Linked p w.mem →
    CheckedArrives p w (fun t => ∃ g2,
      Calling E.sp g2 w.mem coreRV64StackMoveBase b2 t ∧ t.regs 10 = E.vec ∧
      t.regs 11 = E.sp + o ∧
      ∀ x, CallSite E.sp g2 b2 x → Linked p x.mem → readLE x.mem (E.sp + o) 8 = 0 →
        CheckedArrives p x (fun y => y.pc = goal ∧ Fin y.regs ∧ y.mem = x.mem))

/-- The room for the number that an opcode pushes, if the opcode saw a stack
of `i` elements. -/
theorem Stage.readyNumber {i : Nat} (h : Stage H S base start E mine (k + (5 + wide i)) m n old room
    last out cap rows []) (le : rows.length ≤ i + 2) : Stage H S base start E mine
      (k + growth rows.length cap + 4) m n old room last out cap rows [] :=
  h.less (by have := growth_share cap le; unfold wide; omega)

/-- The number becomes the top element. -/
theorem Stage.pushNumber {Fin : (Nat → Word) → Prop} (numeric : Numeric p H S base)
    (fixed : EvalFixed p H lib S base start cell E) (place : InBody (o, 24))
    (level : o.toNat % 8 = 0) (free : ∀ z ∈ stageSlots, SlotsApart (o, 24) z)
    (h : Stage H S base start E mine (k + growth rows.length cap + 4) u.mem n old room last out cap
      rows [])
    (call : Calling E.sp g m coreRV64ScriptNumBase b1 u)
    (even : b1.toNat % 2 = 0 ∧ b2.toNat % 2 = 0) (at_ : u.regs 10 = E.sp + o)
    (value : u.regs 11 = BitVec.ofInt 64 v) (small : v.natAbs < 2 ^ 32)
    (few : rows.length ≤ 4000000) (code : PushCode p E o g b1 b2 goal Fin)
    (next : ∀ w out' cap' row, w.pc = goal → Fin w.regs → row.bytes = encode v →
      BodyKept E (o, 24) u.mem w.mem →
      Stage H S base start E mine k w.mem n old room last out' cap' (rows ++ [row]) [] →
      Served p lib post w) : Served p lib post u := by
  refine h.serializeCall (k := k + growth rows.length cap) numeric fixed place level free call
    even.1 at_ value small fun w d c site vector kept1 stage => ?_
  obtain ⟨t, path, g2, call2, to_, from_, code⟩ := code w site
    (fixed.linked.work fixed.ses stage.work)
  have mem := call2.mem
  rw [← mem] at vector kept1 stage
  refine .code path (stage.moveCall numeric fixed vector place level free call2 even.2 to_ from_ few
    ?_ fun x out' cap' site2 null kept2 stage3 => ?_)
  · refine le_trans (BtcLean.Script.ScriptNum.encode_length_le (k := 5) ?_) (by decide)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast small.trans_le (by decide)
  · obtain ⟨y, path2, pc, fin, same⟩ := code x site2
      (fixed.linked.work fixed.ses stage3.work) null
    exact .code path2 (next y out' cap' _ pc fin rfl (same ▸ kept1.trans kept2) (same ▸ stage3))

end BtcLean.Impl.ISA.RV64.CoreEval
