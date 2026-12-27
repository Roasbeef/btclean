import BtcLean.Impl.ISA.X86.InterpreterNumberWrite
import BtcLean.Impl.ISA.X86.InterpreterSite
import BtcLean.Impl.ISA.X86.InterpreterTop

/-!
  # A handler pushes a number on x86-64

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

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script.ScriptNum (encode)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs old out b1 b2 goal o : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {g : Nat → Word} {u : State} {post : State → Prop} {v : Int}

/-- The code of a handler after the first call: it passes the vector at `o`
to the second call, and then finds no block to release. -/
def PushCode (p : Permissions) (fs : Word) (E : EvalCall) (o : Word) (g : Nat → Word)
    (b1 b2 goal : Word) : Prop :=
  ∀ w, CallSite E.sp fs g b1 w → Linked p w.mem → readLE w.mem (E.sp + 160#64) 8 = E.vec →
    CheckedArrives p w (fun t => ∃ g2,
      Calling E.sp fs g2 w.mem coreAMD64StackMoveBase b2 t ∧ t.regs 7 = E.vec ∧
      t.regs 6 = E.sp + o ∧
      ∀ x, CallSite E.sp fs g2 b2 x → Linked p x.mem → readLE x.mem (E.sp + 160#64) 8 = E.vec →
        readLE x.mem (E.sp + o) 8 = 0 →
        CheckedArrives p x (fun y => y.pc = goal ∧ y.fsBase = fs ∧ y.regs 4 = E.sp ∧
          y.regs 5 = E.sp + 1840#64 ∧ y.regs 12 = E.script ∧ y.mem = x.mem))

/-- The return link is below the frame. -/
private theorem link_upper {heap : Memory} {z : Word × Nat}
    (keep : Changes (StackBlock.spots E.sp [(18446744073709551608#64, 8)]) m heap) :
    UpperKept E z m heap := fun y up _ =>
  keep.read (Clear.apart (r := (E.sp + y.1, y.2)) (List.forall_mem_singleton.mpr
    (up.apart (by decide)).spots))

/-- The room for the number that an opcode pushes, if the opcode saw a stack
of `i` elements. -/
theorem Stage.readyNumber {i : Nat} (h : Stage H S base start E mine (k + (5 + wide i)) m n old room
    last out cap rows []) (le : rows.length ≤ i + 2) : Stage H S base start E mine
      (k + growth rows.length cap + 4) m n old room last out cap rows [] :=
  h.less (by have := growth_share cap le; unfold wide; omega)

/-- The number becomes the top element. -/
theorem Stage.pushNumber (numeric : Numeric p H S base)
    (fixed : EvalFixed p H lib S base start fs E) (place : Upper (o, 24))
    (free : ∀ z ∈ stageSlots, SlotsApart (o, 24) z)
    (h : Stage H S base start E mine (k + growth rows.length cap + 4) m n old room last out cap rows
      [])
    (call : Calling E.sp fs g m coreAMD64ScriptNumBase b1 u) (df : u.directionFlag = false)
    (user : b1.toNat < 2 ^ 47 ∧ b2.toNat < 2 ^ 47) (at_ : u.regs 7 = E.sp + o)
    (value : u.regs 6 = BitVec.ofInt 64 v) (small : v.natAbs < 2 ^ 32)
    (few : rows.length ≤ 4000256) (code : PushCode p fs E o g b1 b2 goal)
    (next : ∀ w out' cap' row, EvalSite fs E goal w → row.bytes = encode v →
      UpperKept E (o, 24) m w.mem →
      Stage H S base start E mine k w.mem n old room last out' cap' (rows ++ [row]) [] →
      Served p lib post w) : Served p lib post u := by
  have linkFit : ∀ q ∈ [((18446744073709551608#64 : Word), 8)],
      (q.1 + 65760#64).toNat + q.2 ≤ 67616 := by decide
  have vecCell {j : Nat} {heap : Memory} {out' : Word} {cap' : Nat} {rows' : List StackRow}
      {temp : List (Word × Nat)}
      (stage : Stage H S base start E mine j heap n old room last out' cap' rows' temp) :
      readLE heap (E.sp + 160#64) 8 = E.vec :=
    stage.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  have stage := h.changes fixed (link_changes call) (by decide) linkFit
  refine stage.serializeCall (k := k + growth rows.length cap) numeric fixed place free call df
    user.1 at_ value small fun w d c site vector kept1 stage => ?_
  obtain ⟨-, t, path, g2, call2, to_, from_, code⟩ := code w site
    (fixed.linked.work fixed.ses stage.work) (vecCell stage)
  have keep := link_changes call2
  have stage2 := stage.changes fixed keep (by decide) linkFit
  have vector2 := stage.vectorSlots fixed vector place.fit
    (fun b mem => List.mem_append_left _ mem)
    (.changes keep (fixed.frame.owned stage.work linkFit))
    (List.forall_mem_singleton.mpr (place.apart (by decide))) linkFit
  refine .code path (stage2.moveCall numeric fixed vector2 place free call2
    (path.direction.trans site.direction) user.2 to_ from_ few ?_
    fun x out' cap' site2 null kept2 stage3 => ?_)
  · refine le_trans (BtcLean.Script.ScriptNum.encode_length_le (k := 5) ?_) (by decide)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast small.trans_le (by decide)
  · obtain ⟨-, y, path2, pc, tls, top, frame, script, same⟩ := code x site2
      (fixed.linked.work fixed.ses stage3.work) (vecCell stage3) null
    exact .code path2 (next y out' cap' _ ⟨pc, top, frame, script, tls,
      path2.direction.trans site2.direction⟩ rfl (same ▸ ((((link_upper (link_changes call)).trans
        kept1).trans (link_upper keep)).trans kept2)) (same ▸ stage3))

end BtcLean.Impl.ISA.X86.Interpreter
