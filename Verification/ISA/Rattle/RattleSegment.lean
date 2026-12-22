import RattleByteCycle

/-!
  # Checked blocks with an exact number of Rattle cycles

  The existing block decoder selects instruction intervals from a
  mapped image. Both Rattle dialects must accept the exact interval
  for each instruction. A proof of the symbolic continuation supplies
  its permissions and the successor's user address.

  Checked claims:
  * Every checked row extends the concrete execution by one cycle.
  * A decoded block gives both a checked linked trace and the same
    endpoint in Rattle for every matching physical entry state.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

/-- A segment has a checked trace and a common endpoint and cycle count.
The entry PC must be a user address even for an empty segment. -/
def Segment (p : RV64.Permissions) (s : State) (post : Nat → State → Prop) : Prop :=
  s.pc.toNat < 2 ^ 47 ∧ ∃ k t, CheckedTrace p s t ∧ Runs false s t k ∧ post k t

variable {p : RV64.Permissions} {s t : State} {post : Nat → State → Prop}
  {code : Array Byte} {m : Memory} {base : Word} {off n : Nat} {op : Instruction}

/-- A segment can finish immediately at a canonical user PC. -/
theorem Segment.stop (pc : s.pc.toNat < 2 ^ 47) (done : post 0 s) : Segment p s post :=
  ⟨pc, 0, s, .refl, runs_zero false s, done⟩

/-- A row passes when the two Rattle decoders have applicable rules
on the same bytes and the same operation. -/
def rowOK (code : Array Byte) (off n : Nat) (op : Instruction) : Bool :=
  covers spendOK code intel off (off + n) op && covers spendOK code amd off (off + n) op

/-- A checked row contributes exactly one cycle to any following
segment. All registers, control fields and RAM pass to the next cycle. -/
theorem Segment.row {r : Nat → Word} {f : Flags} {fs : Word}
    (mapped : Mapped base code m) (ex : UserSpan p.executable base code.size)
    (dec : decodeAt code off = some (op, n)) (valid : rowOK code off n op = true)
    (allow : Allowed p ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ n op)
    (aligned : SpendAligned op n ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩)
    (exec : execute op n ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ = some t)
    (tail : Segment p t (fun k u => post (k + 1) u)) :
    Segment p ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ post := by
  obtain ⟨target, k, u, path, run, done⟩ := tail
  have step := checked_of_decodeAt mapped ex dec allow exec target
  refine ⟨step.pc, k + 1, u, path.head step, ?_, done⟩
  intro d bias initial q ram dial page matchStart
  obtain ⟨back, preserve, quiet, pc, regs, flags, _⟩ := matchStart
  have span := ex.field off n (decodeAt_first dec).2.2.1
  have check : covers spendOK code d off (off + n) op = true := by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp valid
    rcases dial with rfl | rfl
    · exact a
    exact b
  unfold covers at check
  rw [Array.toList_extract, List.extract_eq_take_drop, Nat.add_sub_cancel_left,
    ← parcels_eq_slice mapped (decodeAt_first dec).2.2.1] at check
  obtain ⟨i, decode, test⟩ := (Option.any_eq_true _ _).mp check
  change q.rip = base + BitVec.ofNat 64 off at pc
  rw [← pc] at span decode
  have dispatch := spend_cycle test quiet dial span decode pc regs flags allow aligned exec target page back
  refine dispatch.bind (cycles d.cpu k) ?_
  intro out q' reply
  obtain ⟨data, ctl, next, same, _, obs⟩ := reply
  exact run dial page ⟨data, preserve.trans ctl, ctl.ordinary quiet, next, same, obs, by
    intro impossible
    contradiction⟩

/-- Check the interval of each instruction, including a final return. -/
def segmentOK (code : Array Byte) (off : Nat) : Block → Bool
  | .ret => rowOK code off 1 .ret
  | .exit op n => rowOK code off n op
  | .next op n tail => rowOK code off n op && segmentOK code (off + n) tail

/-- Every admitted operation checks its own data permissions and alignment.
Inside a block execution must preserve fallthrough and the mapped image. -/
def segmentPre (p : RV64.Permissions) (post : Nat → State → Prop) (s : State) : Block → Prop
  | .ret => Allowed p s 1 .ret ∧ SpendAligned .ret 1 s ∧
    requireStep (execute .ret 1 s) (fun t => Segment p t (fun k u => post (k + 1) u))
  | .exit op n => Allowed p s n op ∧ SpendAligned op n s ∧
    requireStep (execute op n s) (fun t => Segment p t (fun k u => post (k + 1) u))
  | .next op n tail => Allowed p s n op ∧ SpendAligned op n s ∧
    requireStep (execute op n s) fun t =>
      t.pc = s.pc + BitVec.ofNat 64 n ∧ t.mem = s.mem ∧
        segmentPre p (fun k u => post (k + 1) u) t tail

private theorem unpack {res : Option State} {k : State → Prop}
    (h : requireStep res k) : ∃ t, res = some t ∧ k t := by
  cases res with
  | none => contradiction
  | some t => exact ⟨t, rfl, h⟩

/-- Successful block and instruction checks yield a finite segment
with the same endpoint and cycle count in both tested dialects. -/
theorem segment_block (mapped : Mapped base code m) (joins : List Nat) (off fuel : Nat) (b : Block)
    (decoded : decodeBlock code joins off fuel = some b)
    {p : RV64.Permissions} {r : Nat → Word} {f : Flags} {fs : Word} {post : Nat → State → Prop}
    (valid : segmentOK code off b = true) (ex : UserSpan p.executable base code.size)
    (ok : segmentPre p post ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ b) :
    Segment p ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ post := by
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
        rw [segmentPre] at ok
        obtain ⟨t, effect, done⟩ := unpack ok.2.2
        exact Segment.row mapped ex h valid ok.1 ok.2.1 effect done
      · split at decoded
        · cases Option.some.inj decoded
          rw [segmentPre] at ok
          obtain ⟨t, effect, done⟩ := unpack ok.2.2
          exact Segment.row mapped ex h valid ok.1 ok.2.1 effect done
        · obtain ⟨tail, rest, eq⟩ := Option.map_eq_some_iff.mp decoded
          subst b
          rw [segmentPre] at ok
          obtain ⟨here, later⟩ := Bool.and_eq_true_iff.mp valid
          obtain ⟨⟨pc, regs, flags, mem, fs'⟩, effect, hp, hm, remaining⟩ := unpack ok.2.2
          change pc = base + BitVec.ofNat 64 off + BitVec.ofNat 64 n at hp
          change mem = m at hm
          rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hp
          subst pc mem
          exact Segment.row mapped ex h here ok.1 ok.2.1 effect (ih _ _ rest later remaining)

open Lean Meta Elab Tactic

/-- Use the existing block decoder and check both Rattle dialects before
exposing permissions and the continuation for a segment. -/
elab "rattle_block " mapping:ident joins:num* : tactic => withMainContext do
  let cuts := joins.toList.map (·.getNat)
  applyBlock mapping cuts ``Segment ``BtcLean.Impl.ISA.X86.State.mk ``segment_block decodeBlock
  evalTactic (← `(tactic| decide +kernel))
  evalTactic (← `(tactic| assumption))
  evalTactic (← `(tactic|
    simp (config := { decide := true }) only [segmentPre, SpendAligned, Aligned, AlignedOperand, Allowed,
      Operand.modify, Operand.permitted, requireStep, execute, byteSource, source, write,
      put_apply, resize, addressOf, Flags.test, Flags.below, Flags.sign, Flags.zero, signedValue,
      Option.map, Option.getD, Option.bind, bind, pure,
      ↓reduceIte, State.pc, State.regs, State.mem, State.fsBase, State.flags,
      BitVec.add_zero, BitVec.zero_add, BitVec.add_assoc, BitVec.and_self,
      BitVec.xor_self, BitVec.shiftLeft_zero, true_and, and_true]))

#assert_axioms Segment.stop
#assert_axioms Segment.row
#assert_axioms segment_block

end BtcLean.Impl.ISA.X86.Rattle
