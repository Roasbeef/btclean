import RattleSegmentRun

/-!
  # A decoded epilogue with its final checked RET

  The decoder determines where the block ends. A branch, call or
  store in place of its final RET fails this rule. The saved link
  comes from the same memory as all earlier instructions.

  Checked claims:
  * Every successful return block contributes a checked trace ending
    in RET with the processor's exact endpoint and cycle count.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000


open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

variable {code : Array Byte} {m : Memory} {base : Word}

/-- The last step of the processor segment is a checked near RET. -/
def ReturnSegment (p : RV64.Permissions) (s : State) (post : Nat → State → Prop) : Prop :=
  Segment p s (fun k t => Returns p s (· = t) ∧ post k t)

/-- A block can finish this check only by executing RET itself. -/
def returnPre (p : RV64.Permissions) (post : Nat → State → Prop) (s : State) : Block → Prop
  | .ret => Allowed p s 1 .ret ∧ SpendAligned .ret 1 s ∧
    requireStep (execute .ret 1 s) (fun t => t.pc.toNat < 2 ^ 47 ∧ post 1 t)
  | .exit .. => False
  | .next op n tail => Allowed p s n op ∧ SpendAligned op n s ∧
    requireStep (execute op n s) fun t =>
      t.pc = s.pc + BitVec.ofNat 64 n ∧ t.mem = s.mem ∧
        returnPre p (fun k u => post (k + 1) u) t tail

private theorem unpack {res : Option State} {k : State → Prop}
    (h : requireStep res k) : ∃ t, res = some t ∧ k t := by
  cases res with
  | none => contradiction
  | some t => exact ⟨t, rfl, h⟩

/-- A valid return block reaches the very same checked RET result
and physical endpoint in both dialects. -/
theorem return_block (mapped : Mapped base code m) (joins : List Nat) (off fuel : Nat) (b : Block)
    (decoded : decodeBlock code joins off fuel = some b)
    {p : RV64.Permissions} {r : Nat → Word} {f : Flags} {fs : Word} {post : Nat → State → Prop}
    (valid : segmentOK code off b = true) (ex : UserSpan p.executable base code.size)
    (ok : returnPre p post ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ b) :
    ReturnSegment p ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ post := by
  induction fuel generalizing off b r f fs post with
  | zero => contradiction
  | succ k ih =>
    rw [decodeBlock] at decoded
    cases h : decodeAt code off with
    | none => simp only [h] at decoded; contradiction
    | some pair =>
      obtain ⟨op, n⟩ := pair
      simp only [h] at decoded
      split at decoded
      · rename_i ret
        obtain ⟨rfl, rfl⟩ := ret
        cases Option.some.inj decoded
        rw [returnPre] at ok
        obtain ⟨t, effect, user, done⟩ := unpack ok.2.2
        have last := checked_of_decodeAt mapped ex h ok.1 effect user
        refine Segment.row mapped ex h valid ok.1 ok.2.1 effect ?_
        exact Segment.stop user ⟨⟨_, t, .refl, fetch_of_decodeAt mapped h, last, rfl⟩, done⟩
      · split at decoded
        · cases Option.some.inj decoded
          exact False.elim ok
        · obtain ⟨tail, rest, eq⟩ := Option.map_eq_some_iff.mp decoded
          subst b
          rw [returnPre] at ok
          obtain ⟨here, later⟩ := Bool.and_eq_true_iff.mp valid
          obtain ⟨⟨pc, regs, flags, mem, fs'⟩, effect, hp, hm, remaining⟩ := unpack ok.2.2
          change pc = base + BitVec.ofNat 64 off + BitVec.ofNat 64 n at hp
          change mem = m at hm
          rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hp
          subst pc mem
          have last := ih _ _ rest later remaining
          have step := checked_of_decodeAt mapped ex h ok.1 effect last.1
          refine Segment.row mapped ex h here ok.1 ok.2.1 effect ?_
          exact Segment.mono last fun _ _ done => ⟨Returns.prepend (.single step) done.1, done.2⟩

open Lean Meta Elab Tactic

/-- Decode and execute an epilogue through its checked final RET. -/
elab "rattle_return " mapping:ident : tactic => withMainContext do
  applyBlock mapping [] ``ReturnSegment ``BtcLean.Impl.ISA.X86.State.mk ``return_block decodeBlock
  evalTactic (← `(tactic| decide +kernel))
  evalTactic (← `(tactic| assumption))
  evalTactic (← `(tactic|
    simp (config := { decide := true }) only [returnPre, SpendAligned, Aligned, AlignedOperand,
      Allowed, Operand.modify, Operand.permitted, requireStep, execute, byteSource, source, write,
      put_apply, resize, addressOf, Flags.test, Flags.below, Flags.sign, Flags.zero, signedValue,
      Option.map, Option.getD, Option.bind, bind, pure,
      ↓reduceIte, State.pc, State.regs, State.mem, State.fsBase, State.flags,
      BitVec.add_zero, BitVec.zero_add, BitVec.add_assoc, BitVec.and_self,
      BitVec.xor_self, BitVec.shiftLeft_zero, true_and, and_true]))

#assert_axioms return_block

end BtcLean.Impl.ISA.X86.Rattle
