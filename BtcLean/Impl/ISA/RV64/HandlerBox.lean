import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.HandlerBody
import BtcLean.Impl.ISA.RV64.GoBox
import BtcLean.Impl.ISA.RV64.GoEnter

/-!
  # A script error made by an RV64 handler of btcd

  Every failure of an opcode builds a script error in the frame and converts it
  to a Go interface value with runtime.convT. The caller only tests whether the
  returned type word is zero, so the proof keeps no fact about the new object.

  Checked claims:
  * After the conversion the frame, the main stack and the inputs are as
    before.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- What the conversion needs: its linked code, the type of a script error and
the contract of the library. -/
structure BoxCode (G : Ground) (lib : Library) : Prop where
  /-- The trampoline to the conversion. -/
  jump : Linked G.p G.I G.start (btcdRV64ConvTTrampolineBase, btcdRV64ConvTTrampoline)
  /-- The conversion. -/
  conv : Linked G.p G.I G.start (btcdRV64ConvTBase, btcdRV64ConvT)
  /-- The type of a script error. -/
  type : Constant G.p G.I G.start (btcdRV64ScriptErrorTypeBase, btcdRV64ScriptErrorType)
  /-- The library serves conversions. -/
  box : Boxes G.p lib G.H

variable {G : Ground} {lib : Library} {out : State → Prop} {p : Permissions} {m first : Memory}
  {r : Nat → Word} {f link : Word} {d size args cost off : Nat} {rs : List (Word × Nat)}
  {l : List (Nat × Word)}

/-- The linked trampoline jumps to the conversion. -/
theorem convT_jump (code : Mapped btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline m)
    (ex : TextAccess p btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size) :
    CheckedArrives p ⟨btcdRV64ConvTTrampolineBase, r, m⟩ (fun t =>
      t.pc = btcdRV64ConvTBase ∧ (∀ i, i ≠ 5 → i ≠ 31 → t.regs i = r i) ∧ t.mem = m) := by
  rv_block code
  exact ⟨_, .refl, rfl, fun i _ _ => by simp [put, *], rfl⟩

/-- A handler converts the script error at offset `off` of its frame. -/
theorem _root_.BtcLean.Impl.ISA.Handler.Body.box (b : Body G f d size args rs first cost l m)
    (code : BoxCode G lib) (back : r 1 = link) (even : link &&& ~~~1 = link) (stack : r 2 = f)
    (type : r 10 = btcdRV64ScriptErrorTypeBase) (value : r 11 = f + word off)
    (lined : off % 8 = 0) (inside : off + 24 ≤ size + 48)
    (avoid : Avoids l 8 16 (size + 48) = true) (fits : 24 ≤ size) (small : size ≤ 4096)
    (room : cost + G.H.charge 24 ≤ G.H.room first)
    (k : ∀ t : State, t.pc = link → t.regs 2 = f → t.regs 27 = r 27 →
      Body G f d size args rs first (cost + G.H.charge 24) l t.mem →
      (∀ items, Items G items m → Items G items t.mem) → Served G.p lib out t) :
    Served G.p lib out ⟨btcdRV64ConvTTrampolineBase, r, m⟩ := by
  have fr := b.stage.frame
  refine .block (convT_jump (r := r) (code.jump.now fr) code.jump.1)
    fun ⟨_, r2, m2⟩ ⟨pc2, regs2, mem2⟩ => ?_
  dsimp only at pc2 regs2 mem2
  subst pc2 mem2
  have sp2 : r2 2 = f := (regs2 2 (by decide) (by decide)).trans stack
  have link2 : r2 1 = link := (regs2 1 (by decide) (by decide)).trans back
  have value2 : r2 11 = f + word off := (regs2 11 (by decide) (by decide)).trans value
  have access := fr.load (off := off) (by dsimp only; omega) lined
  refine code.box.enter (s := ⟨btcdRV64ConvTBase, r2, m2⟩) {
    pc := rfl
    loaded := code.conv.now fr
    even := by dsimp only; rw [link2]; exact even
    type := ⟨(regs2 10 (by decide) (by decide)).trans type, code.type.now fr⟩
    read := code.type.1
    value := by
      dsimp only
      rw [value2]
      exact ⟨access.1, fr.held.high fr.held.read inside⟩ }
    (by have := fr.held.deep; dsimp only at this ⊢; rw [sp2]; omega)
    (by have := b.spent.grown.room; dsimp only; omega) fun ⟨_, r3, m3⟩ pc3 reply => ?_
  have spent : GoSpent G.H f [(f + word 8, 16)] (G.H.charge 24) m2 m3 := by
    refine ⟨reply.grown, fun x safe off => reply.kept x (by dsimp only; rwa [sp2]) ?_⟩
    dsimp only
    rw [sp2]
    exact off _ (.head _)
  exact k _ (pc3.trans link2) (reply.stack.trans sp2)
    (reply.thread.trans (regs2 27 (by decide) (by decide)))
    (b.step (spent.wider (by simp) le_rfl) avoid (by omega) small)
    fun items st => b.stage.same st spent (by dsimp only; omega)

end BtcLean.Impl.ISA.RV64
