import BtcLean.Impl.ISA.LoopScriptCode
import BtcLean.Impl.ISA.X86.CheckAfter
import BtcLean.Impl.ISA.X86.CheckSigShort
import BtcLean.Impl.ISA.X86.CheckSigVisit
import BtcLean.Impl.ISA.X86.CheckVerify
import BtcLean.Impl.ISA.X86.StackEntry

/-!
  # btcd's x86-64 opcodeCheckSig in the script loop

  The loop calls the function with any stack and any state of a legacy script
  or of a version-zero witness script. This joins the run with two operands and
  the refusal of a shorter stack into one statement about the Script rule. It
  covers P2PK, P2PKH, P2SH and P2WSH.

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
  {op : UInt8} {s t : State} {bit : Bool} {C : (Word → Prop) → Memory → Word → Prop}

/-- The run of the opcode with two items on the stack. -/
theorem visit_run (given : Given j v s.mem)
    (needs : CheckNeeds j lib d fee shaFee checkFee askFee wireFee ctx index C)
    (bare : ¬Bare v.op)
    (other : j.ctx.sigVersion = .witnessV0 → ¬WitnessScriptCode.KeyHash
      (j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter))))
    (stack : s.regs 4 = v.a.sp) (self : s.regs 6 = j.pl.vm)
    (o : Opened j v 40 btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig s (key :: sig :: rest))
    (legacy : j.ctx.sigVersion = .base → OpCheckSig.opcodeCost j.H fee shaFee checkFee askFee
      (entryArgs j key sig) (cursor j v) j.ctx.script sig.bytes s.mem ≤ j.fee)
    (witness : j.ctx.sigVersion = .witnessV0 →
      OpCheckSig.segwitCost j.H fee wireFee checkFee askFee ≤ j.fee) :
    ∃ cost ≤ j.fee, Served j.p lib (fun t => Back s t ∧
      OpCheckSig.Returned j.p j.H j.pl.vm j.pl.main rest.length j.ctx.flags sig.bytes
        (Spend.checkSigAnswer j.ctx.flags ctx j.ctx.sigVersion
          (j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter))) sig.bytes key.bytes) s t ∧
      GoEffect j.p writerAssert j.H v.a.sp
        (OpCheckSig.written j.pl.vm j.pl.main rest.length ++ [(v.a.sp + 8, 40)]) cost s.mem
        t.mem) s := by
  have known := needs.known _ _ given.extra
  have few : rest.length + 2 ≤ j.pl.rows := le_trans (Nat.le_add_right _ _) o.few
  have owned := o.owned
  have holds := o.holds
  have next (k : Nat) : j.pl.vm + 288 + word k = j.pl.vm + word (288 + k) := by
    rw [BitVec.add_assoc, word, word, BitVec.ofNat_add]
    rfl
  have items : OpCheckSig.Items j.p j.H ⟨s.regs 4, j.need, 48⟩ v.I s.mem j.pl.vm j.pl.main
      rest.length j.pl.rows := {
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
    small := owned.small
    slot := owned.slot (by omega)
    apart := given.stage.apart.field (24 * rest.length) 24
      (by change _ ≤ 24 * j.pl.rows; omega) }
  have size : readLE s.mem (j.pl.vm + 296) 8 = word (rest.length + 2) := by
    have := holds.count
    rwa [show j.pl.vm + 288 + 8 = j.pl.vm + 296 from next 8] at this
  have upper : Source j.p j.H ⟨s.regs 4, j.need, 48⟩ s.mem
      (j.pl.main + word (24 * (rest.length + 1))) 24 := .owned (owned.slot (by omega))
  have keyAt := holds.head
  have sigAt := holds.rows.2.1
  rw [Nat.zero_add] at sigAt
  have first := o.stack.2.2.2 key (.head _)
  have second := o.stack.2.2.2 sig (.tail _ (.head _))
  have start : GoEnter j.p j.H j.need 48 btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig v.I
      s.mem s := o.enter
  rcases version : j.ctx.sigVersion with _ | _ | _
  · have run := OpCheckSig.opcode_run (q := entryArgs j key sig) (cur := cursor j v) (ctx := ctx)
      (flags := j.ctx.flags) (script := j.ctx.script) (sig := sig.bytes) (key := key.bytes)
      start known.calls known.image.toImage needs.deep self items (by omega) size upper keyAt
      sigAt (by
        rw [stack]
        exact fun heap eff => visit_given given needs version bare first second eff)
      known.index.2.1.symm ((legacy version).trans o.room)
    rw [stack] at run
    exact ⟨_, legacy version, run⟩
  · have segwit := needs.segwit version _ _ given.extra
    have run := OpCheckSig.opcode_witness (q := entryArgs j key sig) (cur := cursor j v)
      (ctx := ctx) (flags := j.ctx.flags) (script := j.ctx.script) (sig := sig.bytes)
      (key := key.bytes) start known.calls known.image.toImage segwit.tools segwit.verifier
      needs.deep self items (by omega) size upper keyAt sigAt (by
        rw [stack]
        intro heap eff
        have ⟨facts, body⟩ := visit_facts given needs first second eff
        exact ⟨facts, visit_witness given version known.tx segwit eff, body⟩)
      (other version) known.index.2.1.symm ((witness version).trans o.room)
    rw [stack] at run
    exact ⟨_, witness version, run⟩
  exact absurd version needs.ecdsa

/-- btcd's opcodeCheckSig follows the Script rule for OP_CHECKSIG. The fee of
the loop covers a call with any operands. A script code that contains the
running opcode is no P2WPKH program, so `Loop.not_keyHash` gives the premise
`other`. -/
theorem checkSig_follows (needs : CheckNeeds j lib d fee shaFee checkFee askFee wireFee ctx index C)
    (bare : ¬Bare op)
    (other : j.ctx.sigVersion = .witnessV0 → ∀ v m, Given j v m → v.op = op →
      ¬WitnessScriptCode.KeyHash
        (j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter))))
    (short : j.H.charge 24 ≤ j.fee)
    (price : j.ctx.sigVersion = .base → ∀ (v : Visit) m (key sig : Item), j.extra v.I m →
      sig.bytes.length ≤ 520 → OpCheckSig.opcodeCost j.H fee shaFee checkFee askFee
        (entryArgs j key sig) (cursor j v) j.ctx.script sig.bytes m ≤ j.fee)
    (witness : j.ctx.sigVersion = .witnessV0 →
      OpCheckSig.segwitCost j.H fee wireFee checkFee askFee ≤ j.fee) :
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
  obtain ⟨_, cost, run⟩ := visit_run given needs (name ▸ bare)
    (fun kind => other kind v _ given name) stack self o
    (fun base => price base v s.mem key sig given.extra
      (o.stack.2.2.2 sig (.tail _ (.head _))).2.2.1) witness
  have code : scriptCode j.ctx v.st =
      j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter)) := by
    unfold scriptCode
    cases v.st.codeSeparator <;> rfl
  have rule := Spend.checkSig_answer j.ctx v.st (ctx := ctx) (key := key.bytes)
    (signature := sig.bytes) (rest := rest.map Item.bytes) needs.checker
    needs.ecdsa (by rw [o.bytes]; simp)
  rw [code] at rule
  rw [rule]
  refine run.mono fun t ⟨back, done, eff⟩ => ⟨back, ?_⟩
  generalize Spend.checkSigAnswer j.ctx.flags ctx j.ctx.sigVersion
    (j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter))) sig.bytes key.bytes = answer
    at done ⊢
  cases answer with
  | error err =>
    obtain ⟨failure, -, failed, -⟩ := done
    refine ⟨counted_spent (changed_spent eff fun r one => ?_) cost, ?_⟩
    · have few : rest.length + 2 ≤ j.pl.rows := le_trans (Nat.le_add_right _ _) o.few
      simp only [OpCheckSig.written, List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl
      · exact ⟨_, .head _, .refl _⟩
      exact ⟨_, .tail _ (.tail _ (.head _)), 24 * rest.length, rfl, by dsimp only; omega⟩
    change t.regs 0 ≠ 0
    rw [failed.1]
    decide
  | ok bit =>
    obtain ⟨nil, -, count, pushed⟩ := done
    have few : rest.length + 2 ≤ j.pl.rows := le_trans (Nat.le_add_right _ _) o.few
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
            (Handler.slot_part (by omega : rest.length < j.pl.rows)
              given.holds.engine.short)).reads
      exact used.frame given.frame (off := 8) (l := 40) (by have := given.area.2; omega)
    exact pushed_after (front := [key, sig]) given o.stack (by omega) nil count ops
      given.holds.count.2 pushed (eff.mono fun r one => by
        refine ⟨r, ?_, .refl r⟩
        simp only [OpCheckSig.written, changed, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at one ⊢
        clear * - one
        tauto) cost

/-- The dispatcher of the loop may call opcodeCheckSig for OP_CHECKSIG. -/
theorem checkSig_runs (follows : X86.Loop.Follows j lib btcdAMD64OpcodeCheckSigBase 172
    (checkSig j.ctx false)) : Handles j lib btcdAMD64OpcodeCheckSigBase opcodeArgs 172 :=
  follows.runs (kind := .checkSig false) (by decide) rfl fun _ _ _ => rfl

end BtcLean.Impl.ISA.X86.CheckSigLoop
