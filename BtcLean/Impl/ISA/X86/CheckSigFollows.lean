import BtcLean.Impl.ISA.X86.CheckAfter
import BtcLean.Impl.ISA.X86.CheckSigShort
import BtcLean.Impl.ISA.X86.CheckSigVisit
import BtcLean.Impl.ISA.X86.CheckVerify
import BtcLean.Impl.ISA.X86.StackEntry

/-!
  # btcd's x86-64 opcodeCheckSig in the script loop

  The loop calls the function with any stack and any state of a legacy script.
  This joins the run with two operands and the refusal of a shorter stack into
  one statement about the Script rule. It covers P2PK, P2PKH and P2SH.

  Checked claims:
  * The function does what the Script rule for OP_CHECKSIG says, for every
    stack. It returns an error if and only if the rule fails.
  * The dispatcher of the loop may call it for OP_CHECKSIG.
-/

namespace BtcLean.Impl.ISA.X86.CheckSigLoop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Script (ScriptError SpendContext)
open BtcLean.Script.Interpreter (checkSig encodeBool scriptCode)

variable {j : Job} {v : Visit} {m heap : Memory} {lib : Library} {ctx : SpendContext}
  {d fee shaFee checkFee askFee wireFee index cost : Nat} {key sig : Item} {items rest : List Item}
  {op : UInt8} {s t : State} {bit : Bool}

/-- The run of the opcode with two items on the stack. -/
theorem visit_run (given : Given j v s.mem)
    (needs : CheckNeeds j lib d fee shaFee checkFee askFee wireFee ctx index)
    (base : j.ctx.sigVersion = .base) (bare : ¬Bare v.op)
    (stack : s.regs 4 = v.a.sp) (self : s.regs 6 = j.pl.vm)
    (o : Opened j v 40 btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig s (key :: sig :: rest))
    (room : OpCheckSig.opcodeCost j.H fee shaFee checkFee askFee (entryArgs j key sig)
      (cursor j v) j.ctx.script sig.bytes s.mem ≤ j.fee) :
    Served j.p lib (fun t => Back s t ∧
      OpCheckSig.Returned j.p j.H j.pl.vm j.pl.main rest.length j.ctx.flags sig.bytes
        (Spend.checkSigAnswer j.ctx.flags ctx .base
          (j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter))) sig.bytes key.bytes) s t ∧
      GoEffect j.p writerAssert j.H v.a.sp
        (OpCheckSig.written j.pl.vm j.pl.main rest.length ++ [(v.a.sp + 8, 40)])
        (OpCheckSig.opcodeCost j.H fee shaFee checkFee askFee (entryArgs j key sig)
          (cursor j v) j.ctx.script sig.bytes s.mem) s.mem t.mem) s := by
  have known := needs.known _ _ given.extra
  have few : rest.length + 2 ≤ 1000 := o.few
  have owned := o.owned
  have holds := o.holds
  have next (k : Nat) : j.pl.vm + 288 + word k = j.pl.vm + word (288 + k) := by
    rw [BitVec.add_assoc, word, word, BitVec.ofNat_add]
    rfl
  have items : OpCheckSig.Items j.p j.H ⟨s.regs 4, j.need, 48⟩ v.I s.mem j.pl.vm j.pl.main
      rest.length 1003 := {
    table := ⟨owned.fixed.1, holds.table⟩
    count := by
      have := owned.count
      rwa [show j.pl.vm + 288 + 8 = j.pl.vm + 296 from next 8] at this
    limit := by
      have one := owned.fixed.2
      have two := holds.limit
      rw [show j.pl.vm + 288 + 16 = j.pl.vm + 304 from next 16] at one two
      exact ⟨one, two⟩
    room := by omega
    small := by decide
    slot := owned.slot (by omega)
    apart := given.stage.apart.field (24 * rest.length) 24 (by omega) }
  have size : readLE s.mem (j.pl.vm + 296) 8 = word (rest.length + 2) := by
    have := holds.count
    rwa [show j.pl.vm + 288 + 8 = j.pl.vm + 296 from next 8] at this
  have upper : Source j.p j.H ⟨s.regs 4, j.need, 48⟩ s.mem
      (j.pl.main + word (24 * (rest.length + 1))) 24 := .owned (owned.slot (by omega))
  have keyAt := holds.head
  have sigAt := holds.rows.2.1
  rw [Nat.zero_add] at sigAt
  have facts : ∀ heap, GoEffect j.p writerAssert j.H (s.regs 4)
      [(j.pl.vm + 296, 8), (s.regs 4 + 8, 40)] 0 s.mem heap →
        OpCheckSig.Given j.p j.H ⟨s.regs 4, j.need, 48⟩ heap (entryArgs j key sig) (cursor j v)
            j.ctx.flags j.ctx.script sig.bytes key.bytes index ∧
          Spend.TxRead.body heap (j.pl.vm + 8) = ctx.tx.body := by
    rw [stack]
    exact fun heap eff => visit_given given needs base bare (o.stack.2.2.2 key (.head _))
      (o.stack.2.2.2 sig (.tail _ (.head _))) eff
  have run := OpCheckSig.opcode_run (p := j.p) (H := j.H) (lib := lib) (I := v.I) (start := s.mem)
    (s := s) (depth := j.need) (d := d) (fee := fee) (shaFee := shaFee) (checkFee := checkFee)
    (askFee := askFee) (q := entryArgs j key sig) (cur := cursor j v) (main := j.pl.main)
    (n := rest.length) (cap := 1003) (flags := j.ctx.flags) (script := j.ctx.script)
    (sig := sig.bytes) (key := key.bytes) (index := index) (ctx := ctx) o.enter known.calls
    known.image.toImage needs.deep self items (by omega) size upper keyAt sigAt facts
    known.index.2.1.symm (room.trans o.room)
  rw [stack] at run
  exact run

/-- btcd's opcodeCheckSig follows the Script rule for OP_CHECKSIG. The fee of
the loop covers a call with any operands. -/
theorem checkSig_follows (needs : CheckNeeds j lib d fee shaFee checkFee askFee wireFee ctx index)
    (base : j.ctx.sigVersion = .base) (bare : ¬Bare op) (short : j.H.charge 24 ≤ j.fee)
    (price : ∀ (v : Visit) m (key sig : Item), j.extra v.I m → sig.bytes.length ≤ 520 →
      OpCheckSig.opcodeCost j.H fee shaFee checkFee askFee (entryArgs j key sig) (cursor j v)
        j.ctx.script sig.bytes m ≤ j.fee) :
    X86.Loop.Follows j lib btcdAMD64OpcodeCheckSigBase op (checkSig j.ctx false) := by
  intro v s name entered
  have given := entered.given
  have known := needs.known _ _ given.extra
  have code := known.image.code (btcdAMD64OpcodeCheckSigBase, btcdAMD64OpcodeCheckSig)
    (by simp [OpCheckSig.texts])
  obtain ⟨items, o⟩ := entered.opened code (n := 40) le_rfl
  have stack := entered.run.stack
  have self : s.regs 6 = j.pl.vm := entered.args.2.2.2.2
  have deep := needs.deep
  -- A stack with fewer than two items is refused.
  have refuse (few : items.length < 2) (fails : ∃ err, checkSig j.ctx false v.st = .error err) :
      Served j.p lib (fun t => Back s t ∧
        After j v s.mem (checkSig j.ctx false v.st) (t.regs 0) t.mem) s := by
    obtain ⟨err, eq⟩ := fails
    rw [eq]
    have engine : UserSpan j.p.readable j.pl.vm 1 := by
      simpa using (entered.user.read given.holds.engine.read).field 0 1 (by decide)
    refine (OpCheckSig.short_run o.enter code known.stack ⟨by omega, by omega⟩ self engine o.owned
      o.holds few (short.trans o.room)).mono fun t ⟨back, bad, eff⟩ => ⟨back, ?_, bad⟩
    rw [stack] at eff
    refine counted_spent (changed_spent eff fun r one => ⟨r, ?_, .refl _⟩) short
    rw [ScriptStack.ranges, BitVec.add_assoc] at one
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one ⊢
    exact one.imp_right .inr
  match items, o with
  | [], o => exact refuse (by decide) (checkSig_short o.bytes (by decide))
  | [_], o => exact refuse (by simp) (checkSig_short o.bytes (by simp))
  | key :: sig :: rest, o =>
  have cost := price v s.mem key sig given.extra (o.stack.2.2.2 sig (.tail _ (.head _))).2.2.1
  have run := visit_run given needs base (name ▸ bare) stack self o cost
  have code : scriptCode j.ctx v.st =
      j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter)) := by
    unfold scriptCode
    cases v.st.codeSeparator <;> rfl
  have rule := Spend.checkSig_answer j.ctx v.st (ctx := ctx) (key := key.bytes)
    (signature := sig.bytes) (rest := rest.map Item.bytes) needs.checker
    (by rw [base]; decide) (by rw [o.bytes]; simp)
  rw [base, code] at rule
  rw [rule]
  refine run.mono fun t ⟨back, done, eff⟩ => ⟨back, ?_⟩
  generalize Spend.checkSigAnswer j.ctx.flags ctx .base
    (j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter))) sig.bytes key.bytes = answer
    at done ⊢
  cases answer with
  | error err =>
    obtain ⟨failure, -, failed, -⟩ := done
    refine ⟨counted_spent (changed_spent eff fun r one => ?_) cost, ?_⟩
    · have few : rest.length + 2 ≤ 1000 := o.few
      simp only [OpCheckSig.written, List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl
      · exact ⟨_, .head _, .refl _⟩
      exact ⟨_, .tail _ (.tail _ (.head _)), 24 * rest.length, rfl, by dsimp only; omega⟩
    change t.regs 0 ≠ 0
    rw [failed.1]
    decide
  | ok bit =>
    obtain ⟨nil, -, count, pushed⟩ := done
    have few : rest.length + 2 ≤ 1000 := o.few
    have used := given.holds.owned (j.pl.vm + 376, 8) (List.mem_of_getElem? (i := 4) rfl)
    have ops : readLE t.mem (j.pl.vm + 376) 8 = word v.st.opCount := by
      refine (eff.read used.safe fun r one => ?_).trans given.holds.count.1
      simp only [OpCheckSig.written, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl | rfl
      · exact Segwit.gap_disjoint (b := 296) (k := 8) (c := 376) (n := 8) (by decide) (by decide)
          (by decide)
      · exact ((given.holds.cell_apart (i := 5) (k := 4) (by simp [cells, openWords])
          (by simp [cells, openWords]) (by decide)).mono
            (Handler.slot_part (by omega : rest.length < 1003))).reads
      exact used.frame given.frame (off := 8) (l := 40) (by have := given.area.2; omega)
    exact pushed_after (front := [key, sig]) given o.stack (by omega) nil count ops
      given.holds.count.2 pushed (eff.mono fun r one => by
        refine ⟨r, ?_, .refl r⟩
        simp only [OpCheckSig.written, changed, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at one ⊢
        tauto) cost

/-- The dispatcher of the loop may call opcodeCheckSig for OP_CHECKSIG. -/
theorem checkSig_runs (follows : X86.Loop.Follows j lib btcdAMD64OpcodeCheckSigBase 172
    (checkSig j.ctx false)) : Handles j lib btcdAMD64OpcodeCheckSigBase opcodeArgs 172 :=
  follows.runs (kind := .checkSig false) (by decide) rfl fun _ _ _ => rfl

end BtcLean.Impl.ISA.X86.CheckSigLoop
