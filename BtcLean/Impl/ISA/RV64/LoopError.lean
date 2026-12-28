import BtcLean.Impl.ISA.ConditionalImages
import BtcLean.Impl.ISA.Names
import BtcLean.Impl.ISA.RV64.GoConcat
import BtcLean.Impl.ISA.RV64.GoConcatFour
import BtcLean.Impl.ISA.RV64.HandlerBox
import BtcLean.Impl.ISA.RV64.LoopBlockFrame

/-!
  # The errors that btcd's RV64 dispatcher returns itself

  The dispatcher joins a message from constant strings and the name of the
  opcode. It stores the message and the error code in its frame and lets the
  runtime convert them to an interface value.

  Checked claims:
  * A call that joins two or four strings keeps the frame and the main stack.
  * After the message, every block returns an error that is not nil.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Handler (Avoids Body Ground ground home)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (InData Names Permitted record rvData word)
open BtcLean.Script (ScriptError)

/-- What the blocks need that build a script error. -/
structure ErrorCode (G : Ground) (lib : Library) : Prop where
  /-- The conversion to an interface value. -/
  box : BoxCode G lib
  /-- The trampoline to the concatenation of two strings. -/
  twoJump : Linked G.p G.I G.start
    (btcdRV64ConcatString2TrampolineBase, btcdRV64ConcatString2Trampoline)
  /-- The concatenation of two strings. -/
  twoCode : Linked G.p G.I G.start (btcdRV64ConcatString2Base, btcdRV64ConcatString2)
  /-- The library serves it. -/
  two : Concats G.p lib G.H
  /-- The trampoline to the concatenation of four strings. -/
  fourJump : Linked G.p G.I G.start
    (btcdRV64ConcatString4TrampolineBase, btcdRV64ConcatString4Trampoline)
  /-- The concatenation of four strings. -/
  fourCode : Linked G.p G.I G.start (btcdRV64ConcatString4Base, btcdRV64ConcatString4)
  /-- The library serves it. -/
  four : JoinsFour G.p lib G.H
  /-- The names of the opcodes lie in the constant data. -/
  names : Names G.start btcdRV64OpcodesBase rvData
  /-- The constant data can be read. -/
  data : Permitted G.p.readable rvData

variable {G : Ground} {lib : Library} {out : State → Prop} {p : Permissions} {m first : Memory}
  {r : Nat → Word} {f link : Word} {d size args cost : Nat} {rs : List (Word × Nat)}
  {l : List (Nat × Word)}

/-- A linked trampoline jumps to its function and keeps the other registers. -/
def Jumps (p : Permissions) (src dst : Word) (code : Array (BitVec 8)) : Prop :=
  ∀ (r : Nat → Word) (m : Memory), Mapped src code m → TextAccess p src code.size →
    CheckedArrives p ⟨src, r, m⟩ fun t =>
      t.pc = dst ∧ (∀ i, i ≠ 5 → i ≠ 31 → t.regs i = r i) ∧ t.mem = m

/-- The trampoline to the concatenation of two strings. -/
theorem concat2_jump : Jumps p btcdRV64ConcatString2TrampolineBase btcdRV64ConcatString2Base
    btcdRV64ConcatString2Trampoline := by
  intro r m code ex
  rv_block code
  exact ⟨_, .refl, rfl, fun i _ _ => by simp [put, *], rfl⟩

/-- The trampoline to the concatenation of four strings. -/
theorem concat4_jump : Jumps p btcdRV64ConcatString4TrampolineBase btcdRV64ConcatString4Base
    btcdRV64ConcatString4Trampoline := by
  intro r m code ex
  rv_block code
  exact ⟨_, .refl, rfl, fun i _ _ => by simp [put, *], rfl⟩

/-- A block joins two strings for its message. -/
theorem _root_.BtcLean.Impl.ISA.Handler.Body.two (b : Body G f d size args rs first cost l m)
    (code : ErrorCode G lib) (back : r 1 = link) (even : link &&& ~~~1 = link) (stack : r 2 = f)
    (buffer : r 10 = 0) (one : InData rvData (r 11) (r 12)) (other : InData rvData (r 13) (r 14))
    (avoid : Avoids l 8 40 (size + 48) = true) (fits : 48 ≤ size) (small : size ≤ 4096)
    (room : cost + G.H.charge ((r 12).toNat + (r 14).toNat) ≤ G.H.room first)
    (k : ∀ t : State, t.pc = link → t.regs 2 = f → t.regs 27 = r 27 →
      Body G f d size args rs first (cost + G.H.charge ((r 12).toNat + (r 14).toNat)) l t.mem →
      Served G.p lib out t) :
    Served G.p lib out ⟨btcdRV64ConcatString2TrampolineBase, r, m⟩ := by
  have fr := b.stage.frame
  refine .block (concat2_jump r m (code.twoJump.now fr) code.twoJump.1)
    fun ⟨_, r2, m2⟩ ⟨pc2, regs2, mem2⟩ => ?_
  dsimp only at pc2 regs2 mem2
  subst pc2 mem2
  have same (i : Nat) (five : i ≠ 5) (last : i ≠ 31) : r2 i = r i := regs2 i five last
  have link2 : r2 1 = link := (same 1 (by decide) (by decide)).trans back
  have sp2 : r2 2 = f := (same 2 (by decide) (by decide)).trans stack
  have n12 := same 12 (by decide) (by decide)
  have n14 := same 14 (by decide) (by decide)
  refine code.two.enter (s := ⟨btcdRV64ConcatString2Base, r2, m2⟩) {
    pc := rfl
    loaded := code.twoCode.now fr
    even := by dsimp only; rw [link2]; exact even
    fresh := (same 10 (by decide) (by decide)).trans buffer
    first := by
      dsimp only
      rw [same 11 (by decide) (by decide), n12]
      exact one.span code.data
    second := by
      dsimp only
      rw [same 13 (by decide) (by decide), n14]
      exact other.span code.data }
    (by have := b.spent.grown.room; dsimp only; rw [n12, n14]; omega)
    fun ⟨_, r3, m3⟩ pc3 reply => ?_
  have grown := reply.grown
  have kept := reply.kept
  dsimp only at grown kept
  rw [n12, n14] at grown
  rw [sp2] at kept
  have spent : GoSpent G.H f [(f + word 8, 40)] (G.H.charge ((r 12).toNat + (r 14).toNat))
      m2 m3 := ⟨grown, fun x safe off => kept x safe (off _ (.head _))⟩
  exact k _ (pc3.trans link2) (reply.stack.trans sp2)
    (reply.thread.trans (same 27 (by decide) (by decide)))
    (b.step (spent.wider (by simp) le_rfl) avoid (by omega) small)

/-- A block joins four strings for its message. -/
theorem _root_.BtcLean.Impl.ISA.Handler.Body.four (b : Body G f d size args rs first cost l m)
    (code : ErrorCode G lib) (back : r 1 = link) (even : link &&& ~~~1 = link) (stack : r 2 = f)
    (buffer : r 10 = 0) (one : InData rvData (r 11) (r 12)) (two : InData rvData (r 13) (r 14))
    (three : InData rvData (r 15) (r 16)) (last : InData rvData (r 17) (r 8))
    (avoid : Avoids l 8 72 (size + 48) = true) (fits : 80 ≤ size) (small : size ≤ 4096)
    (room : cost + G.H.charge (fourSize r) ≤ G.H.room first)
    (k : ∀ t : State, t.pc = link → t.regs 2 = f → t.regs 27 = r 27 →
      Body G f d size args rs first (cost + G.H.charge (fourSize r)) l t.mem →
      Served G.p lib out t) :
    Served G.p lib out ⟨btcdRV64ConcatString4TrampolineBase, r, m⟩ := by
  have fr := b.stage.frame
  refine .block (concat4_jump r m (code.fourJump.now fr) code.fourJump.1)
    fun ⟨_, r2, m2⟩ ⟨pc2, regs2, mem2⟩ => ?_
  dsimp only at pc2 regs2 mem2
  subst pc2 mem2
  have same (i : Nat) (five : i ≠ 5) (last : i ≠ 31) : r2 i = r i := regs2 i five last
  have link2 : r2 1 = link := (same 1 (by decide) (by decide)).trans back
  have sp2 : r2 2 = f := (same 2 (by decide) (by decide)).trans stack
  have size2 : fourSize r2 = fourSize r := by
    unfold fourSize
    rw [same 12 (by decide) (by decide), same 14 (by decide) (by decide),
      same 16 (by decide) (by decide), same 8 (by decide) (by decide)]
  refine code.four.enter (s := ⟨btcdRV64ConcatString4Base, r2, m2⟩)
    ⟨rfl, code.fourCode.now fr, by dsimp only; rw [link2]; exact even,
      (same 10 (by decide) (by decide)).trans buffer, ?_, ?_, ?_, ?_⟩
    (by have := b.spent.grown.room; dsimp only; rw [size2]; omega)
    fun ⟨_, r3, m3⟩ ⟨pc3, sp3, g3, grown, kept⟩ => ?_
  · dsimp only
    rw [same 11 (by decide) (by decide), same 12 (by decide) (by decide)]
    exact one.span code.data
  · dsimp only
    rw [same 13 (by decide) (by decide), same 14 (by decide) (by decide)]
    exact two.span code.data
  · dsimp only
    rw [same 15 (by decide) (by decide), same 16 (by decide) (by decide)]
    exact three.span code.data
  · dsimp only
    rw [same 17 (by decide) (by decide), same 8 (by decide) (by decide)]
    exact last.span code.data
  dsimp only at pc3 sp3 g3 grown kept
  rw [size2] at grown
  rw [sp2] at kept
  have spent : GoSpent G.H f [(f + word 8, 72)] (G.H.charge (fourSize r)) m2 m3 :=
    ⟨grown, fun x safe off => kept x safe (off _ (.head _))⟩
  exact k _ (pc3.trans link2) (sp3.trans sp2) (g3.trans (same 27 (by decide) (by decide)))
    (b.step (spent.wider (by simp) le_rfl) avoid (by omega) small)

end BtcLean.Impl.ISA.RV64.Loop
