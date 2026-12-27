import BtcLean.Impl.ISA.MultisigStock
import BtcLean.Impl.ISA.RV64.MultisigBase
import BtcLean.Impl.ISA.RV64.MultisigPaused
import BtcLean.Impl.ISA.RV64.NumberPop

/-!
  # PopInt and nipN on any stack of btcd's RV64 opcodeCheckMultiSig

  The opcode calls PopInt and nipN without a look at the depth of the main
  stack. Here the stack has any number of items, and the number on top may be
  malformed.

  Checked claims:
  * PopInt returns the number that the Script rule reads, or an error.
  * nipN returns an error if the stack is empty.
  * In all cases the opcode keeps its facts.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (Items)
open BtcLean.Impl.ISA.Multisig (Call Item Stock)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V : Service} {I J : Word → Prop}
  {sp link : Word} {depth : Nat} {c : Call} {cur : SigParse.Cursor} {e ops cost : Nat}
  {script : List UInt8} {start : Memory} {w : List (Nat × Word)} {front rest : List Item}
  {s : State} {post : State → Prop}

/-- A word is a number. -/
theorem word_self (x : Word) : x = word x.toNat := by
  rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- PopInt on any stack. -/
theorem Paused.asks
    (h : Paused p H J sp depth c start rest.length ops cost w s.mem)
    (env : Base p J c start) (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (stock : Stock p H ⟨sp, depth, 648⟩ I J c start (front ++ rest))
    (code : PopCode (c.ground p H I start) lib)
    (inner : FrameWords.Inner w 16 648 = true) (room : cost + H.charge 24 ≤ H.room start)
    (pc : s.pc = btcdRV64StackPopIntBase) (back : s.regs 1 = link) (even : link &&& ~~~1 = link)
    (stack : s.regs 2 = sp) (thread : s.regs 27 = c.thread) (self : s.regs 10 = c.vm + 288)
    (next : ∀ r heap d, r 2 = sp → r 27 = c.thread →
      Paused p H J sp depth c start d ops (cost + H.charge 24) w heap →
      RV64.Popped (c.ground p H I start) rest (r 10) (r 11) heap →
      Served p lib post ⟨link, r, heap⟩) : Served p lib post s := by
  have deep := frame.deep.1
  have used := h.grown.room
  have few := stock.few
  rw [List.length_append] at few
  dsimp only at deep
  refine popInt code ⟨pc, by rw [back]; exact even, thread, ?_⟩ (show 184 ≤ depth by omega)
    (stock.below h.frame h.items) (by change rest.length ≤ c.rows; omega) self
    (by dsimp only; omega)
    fun ⟨_, r, m⟩ ⟨pc1, sp1, g1⟩ spent popped => ?_
  · rw [stack]
    exact (stock.now h.frame h.grown).enter le_rfl (show 48 ≤ 648 by decide)
  dsimp only at pc1 sp1 g1 spent popped
  rw [stack] at spent
  rw [pc1, back]
  exact next r m _ (sp1.trans stack) (g1.trans thread)
    (h.popCall (n := 8) env frame spent inner (by decide) (word_self _)) popped

/-- nipN on an empty stack. -/
theorem Paused.lacks
    (h : Paused p H J sp depth c start 0 ops cost w s.mem)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (stock : Stock p H ⟨sp, depth, 648⟩ I J c start front)
    (code : PopCode (c.ground p H I start) lib)
    (inner : FrameWords.Inner w 24 648 = true) (room : cost + H.charge 24 ≤ H.room start)
    (pc : s.pc = btcdRV64NipNBase) (back : s.regs 1 = link) (even : link &&& ~~~1 = link)
    (stack : s.regs 2 = sp) (thread : s.regs 27 = c.thread) (self : s.regs 10 = c.vm + 288)
    (zero : s.regs 11 = 0)
    (next : ∀ r heap, r 2 = sp → r 27 = c.thread → r 13 ≠ 0 →
      Paused p H J sp depth c start 0 ops (cost + H.charge 24) w heap →
      Served p lib post ⟨link, r, heap⟩) : Served p lib post s := by
  have deep := frame.deep.1
  have used := h.grown.room
  dsimp only at deep
  have stock' : Stock p H ⟨sp, depth, 648⟩ I J c start (front ++ []) := by
    rwa [List.append_nil]
  refine code.none depth s post ⟨pc, by rw [back]; exact even, thread, ?_⟩ (by omega)
    (stock'.below h.frame h.items) self zero (by dsimp only; omega)
    fun ⟨_, r, m⟩ ⟨pc1, sp1, g1⟩ spent bad => ?_
  · rw [stack]
    exact (stock.now h.frame h.grown).enter le_rfl (show 48 ≤ 648 by decide)
  dsimp only at pc1 sp1 g1 spent bad
  rw [stack] at spent
  rw [pc1, back]
  exact next r m (sp1.trans stack) (g1.trans thread) bad
    (h.call (n := 16) (rs := []) frame spent inner (by decide) (fun _ no => by cases no)
      (fun _ _ _ no => by cases no) fun _ no => by cases no)

end BtcLean.Impl.ISA.RV64.Multisig
