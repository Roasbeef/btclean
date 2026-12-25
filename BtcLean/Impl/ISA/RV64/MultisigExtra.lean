import BtcLean.Impl.ISA.RV64.MultisigBlamed
import BtcLean.Impl.ISA.RV64.MultisigDummy
import BtcLean.Impl.ISA.RV64.MultisigPopped
import BtcLean.Impl.ISA.RV64.MultisigPops
import BtcLean.Impl.ISA.RV64.MultisigSigs

/-!
  # The extra item in btcd's RV64 opcodeCheckMultiSig

  After the last signature the opcode pops one more item. NULLDUMMY requires
  this item to be empty.

  Checked claims:
  * The opcode goes on exactly if NULLDUMMY admits the item. Otherwise it
    returns a script error.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item Seen)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V : Service} {I : Word → Prop}
  {sp keys sigs : Word} {depth : Nat} {c : Call} {cur : SigParse.Cursor} {index e cost : Nat}
  {flags : Script.Flags} {script : List UInt8} {start m : Memory} {s : State} {recs : List Word}

/-- Bit 1 of the flag word is NULLDUMMY. -/
theorem flagWord_dummy (flags : Script.Flags) :
    Spend.flagWord flags &&& 2 = if flags.nullDummy then 2 else 0 := by
  cases flags
  decide +revert +kernel

/-- The flags are still in the engine. -/
theorem Env.flags_now (env : Env p S V I c cur index flags script start)
    (f : GoFrame p H ⟨sp, depth, 648⟩ c.thread I start m) :
    readLE m c.vm 4 = Spend.flagWord flags := by
  have own := env.fixed.1.field 0 4 (by decide)
  rw [show c.vm + BitVec.ofNat 64 0 = c.vm from BitVec.add_zero _] at own
  exact (f.read own).trans env.flags

/-- From the end of the second loop to the script code. -/
theorem Filing.next
    (at_ : Filing p H I sp depth c flags start keys sigs cost (c.below + 1) recs s)
    (all : recs.length = c.sigs.length)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script) (boxes : Boxes p lib H)
    (room : cost + c.sigs.length * H.charge 32 + H.charge 24 ≤ H.room start) :
    Served p lib (fun t => if flags.nullDummy && !c.dummy.bytes.isEmpty then
        Failed p H I sp depth c start (cost + c.sigs.length * H.charge 32 + H.charge 24) t
      else Popped p H I sp depth c flags start keys sigs (cost + c.sigs.length * H.charge 32)
        recs t) s := by
  obtain ⟨pc, ⟨stack, thread⟩, ⟨r6, r8, r9⟩, ⟨r10, -⟩, paused, tables⟩ := at_
  obtain ⟨_, r, m⟩ := s
  dsimp only at pc stack thread r6 r8 r9 r10 paused tables
  subst pc
  rw [all] at r8 r9 paused
  have limit := frame.counts
  -- The loop is over.
  refine .block (askDummy (r := r) (env.seat paused.frame frame) stack r8 r6 le_rfl)
    fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1, mem1⟩ => ?_
  dsimp only at pc1 sp1 g1 mem1
  subst pc1
  rw [r9, r10] at mem1
  obtain ⟨paused1, spent1⟩ := paused.puts (n := 520)
    (q := (288, sigs) :: (128, word c.sigs.length) :: filingWords c keys) frame mem1 rfl
    (by decide) rfl
  have tables1 := tables.spent paused.lower spent1 (.frame (by decide))
  refine .block (nipDummy (r := r1) (env.seat paused1.frame frame) sp1 (paused1.words.get rfl))
    fun ⟨_, r2, m2⟩ ⟨pc2, link2, sp2, g2, a2, b2, mem2⟩ => ?_
  dsimp only at pc2 link2 sp2 g2 a2 b2 mem2
  subst pc2 mem2
  -- nipN returns the extra item.
  refine .block (env.nip (s := ⟨_, r2, m2⟩) paused1.frame frame
    (env.operand frame c.item_dummy) paused1.items rfl link2 (by decide) sp2
    (g2.trans (g1.trans thread)) a2 b2)
    fun ⟨_, r3, m3⟩ ⟨pc3, sp3, g3, _, len3, _, nil3, spent3, depth3⟩ => ?_
  dsimp only at pc3 sp3 g3 len3 nil3 spent3 depth3
  subst pc3
  have paused3 := paused1.pop (n := 0) env.toBase frame (spent3.wider (by simp) le_rfl) rfl
    (by decide) depth3
  have tables3 := tables1.spent paused1.lower spent3 (.engine (off := 296) (by decide))
  have bits := flagWord_dummy flags
  have small := (env.items c.dummy (.head _)).2.2.1
  by_cases bad : (flags.nullDummy && !c.dummy.bytes.isEmpty) = true
  · obtain ⟨on, some⟩ := Bool.and_eq_true_iff.mp bad
    rw [on] at bits
    have long : c.dummy.bytes.length ≠ 0 := by simpa using some
    refine .block (blameDummy (r := r3) (env.seat paused3.frame frame) sp3 nil3 len3
      (paused3.words.get rfl) (env.flags_now paused3.frame) (by rw [bits]; decide)
      (fun zero => long (by
        have := congrArg BitVec.toNat zero
        rwa [word_nat (by omega)] at this)))
      fun ⟨_, r4, m4⟩ ⟨pc4, sp4, g4, mem4⟩ => ?_
    dsimp only at pc4 sp4 g4 mem4
    subst pc4 mem4
    refine (paused3.blame env.toBase frame boxes blame_dummy sp4 (g4.trans g3) rfl rfl room).mono
      fun t failed => ?_
    rw [ite_eq_left bad]
    exact failed
  refine .block (passDummy (r := r3) (env.seat paused3.frame frame) sp3 nil3 len3
    (paused3.words.get rfl) (env.flags_now paused3.frame) ?_)
    fun ⟨_, r4, m4⟩ ⟨pc4, sp4, g4, a4, mem4⟩ => .done ?_
  · rw [bits]
    cases on : flags.nullDummy with
    | false => exact .inl rfl
    | true =>
      right
      have none : c.dummy.bytes = [] := by simpa [on] using bad
      rw [none]
      rfl
  dsimp only at pc4 sp4 g4 a4 mem4
  subst mem4
  rw [ite_eq_right bad]
  exact ⟨pc4, ⟨sp4, g4.trans g3, a4⟩, paused3, tables3⟩

end BtcLean.Impl.ISA.RV64.Multisig
