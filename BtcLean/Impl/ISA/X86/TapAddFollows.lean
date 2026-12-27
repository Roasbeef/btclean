import BtcLean.Impl.ISA.ScriptStackEngine
import BtcLean.Impl.ISA.X86.CheckVerify
import BtcLean.Impl.ISA.X86.CodeLater
import BtcLean.Impl.ISA.X86.TapCheckVisit

/-!
  # btcd's x86-64 opcodeCheckSigAdd in the script loop over a tapscript

  The loop calls the function with any stack and any state of a tapscript. The
  opcode takes a key, a number and a signature.

  Checked claims:
  * The function does what the Script rule for OP_CHECKSIGADD says in a
    tapscript, for every stack and every budget. It returns an error if and only
    if the rule fails.
  * The dispatcher of the loop may call it for OP_CHECKSIGADD.
-/

namespace BtcLean.Impl.ISA.X86.TapCheck

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot (accepts remaining)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Impl.ISA.X86.SigAdd (AddReturned addCost addRule addSig addWritten add_run)
open BtcLean.Script (ScriptError SpendContext)
open BtcLean.Script.Interpreter (checkSigAdd codeSeparatorPosition)

variable {j : Job} {v : Visit} {m : Memory} {lib : Library} {ctx : SpendContext}
  {d e fee most cost : Nat} {annex : Option (List UInt8)} {leaf : Hash256} {items : List Item}
  {rest : List Item} {s t : State} {bytes : List UInt8}

/-- The run of the opcode for any stack. -/
theorem add_visit (given : Given j v s.mem)
    (needs : TapNeeds j lib d e fee most ctx annex leaf) (stack : s.regs 4 = v.a.sp)
    (thread : s.regs 14 = v.g) (self : s.regs 6 = j.pl.vm)
    (o : Opened j v 40 btcdAMD64OpcodeCheckSigAddBase btcdAMD64OpcodeCheckSigAdd s items) :
    Served j.p lib (fun t => Back s t ∧
      AddReturned j.p j.H j.pl.vm j.pl.main j.pl.tap j.pl.rows
        (addRule (BitVec.ofInt 32 v.st.validationWeight) false (fun key sig =>
          accepts ctx annex key sig (some ⟨leaf, 0, codeSeparatorPosition v.st⟩)) items) s t ∧
      GoEffect j.p writerAssert j.H v.a.sp
        (addWritten j.pl.vm j.pl.main j.pl.tap j.pl.rows ++ [(v.a.sp + 8, 40)])
        (addCost j.H fee ⟨leaf, 0, codeSeparatorPosition v.st⟩ annex (addSig items)) s.mem
          t.mem) s := by
  have extra := given.extra
  have known := needs.signs _ _ extra
  have pair (key sig : List UInt8) := known.check given needs.tap (key := key) (sig := sig)
  obtain ⟨plain, wide⟩ := pair [] [] ⟨Nat.zero_le _, Nat.zero_le _⟩
  have select := plain.select
  have fr := visit_frame given wide
  have base := given.frame
  have deep := needs.deep
  have start : GoEnter j.p j.H j.need 48 btcdAMD64OpcodeCheckSigAddBase
      btcdAMD64OpcodeCheckSigAdd (tapKept j v s.mem) s.mem s :=
    { o.enter with frame := by rw [stack, thread]; exact fr }
  have budget : (j.pl.tap + 60, 4) ∈ cells j.pl v.conds v.room j.ctx.sigVersion := by
    rw [needs.tap]
    exact List.mem_of_getElem? (i := 9) rfl
  obtain ⟨_, _, value, range, _⟩ : TapHolds j.p v.I j.pl.tap v.st s.mem .tapscript :=
    needs.tap ▸ given.holds.tap
  have tally := owned_out (b := v.a) (rs := tapPlaces j.pl)
    ((given.holds.owned _ budget).enter given.frame (d := j.need) (top := 48)
      given.area.1 given.area.2.ge) (.tail _ (.tail _ (.head _)))
  have lax : ISA.Taproot.discourages s.mem j.pl.vm = false := by
    unfold ISA.Taproot.discourages
    rw [given.holds.engine.flags]
    exact flagWord_known _
  have mode : Lax j.p (tapKept j v s.mem) s.mem (j.pl.vm + 288) := by
    have eq : j.pl.vm + 288 + 24 = j.pl.vm + 312 := BitVec.add_assoc _ _ _
    have g := given.stage
    have own := g.fixed.2.field 8 1 (by decide)
    rw [BitVec.add_assoc] at own
    rw [Lax, eq]
    exact ⟨g.read.field 312 1 (by decide), own.mono wide, g.header.2.2⟩
  have run := add_run (x := j.pl.tap) (w := BitVec.ofInt 32 v.st.validationWeight)
    (D := j.need - 1056) (xs := items) start self select.place
    (select.context.trans_ne select.some) ((needs.add _ _ extra).later base wide)
    ((needs.pop _ _ extra).later base wide) ((needs.push _ _ extra).later base wide)
    (visit_tools (needs.tools _ _ extra) wide (by omega))
    (owned_kept (v := v) o.owned) o.holds mode
    (fun x mem => item_kept (o.stack.2.2.2 x mem) fun y one => ⟨wide y one, rfl⟩) needs.zero
    (fun key one sig two => (pair key.bytes sig.bytes ⟨(o.stack.2.2.2 key one).2.2.1,
      (o.stack.2.2.2 sig two).2.2.1⟩).1) ((needs.cache _ _ extra).now wide fun _ _ => rfl)
    (known.tx.mono fun y mem => ⟨mem.1, wide y mem.2⟩) (by rw [stack]; exact tally) value
    (by rw [weight_int range]; exact range.1) (tap_far given needs.tap)
    (needs.cached _ given.enough) (by omega) ⟨by omega, by omega⟩
    (((needs.pays _ _).2.trans (Nat.add_le_add_left
      (j.signing_hoard (weight := v.st.validationWeight) (n := v.room)) _)).trans given.rich)
  rw [lax, stack] at run
  exact run

/-- A stack with fewer than three items has no result. -/
theorem checkSigAdd_short {c : Script.Context} {st : Script.ExecState}
    (bytes : st.stack = items.map Item.bytes) (few : items.length < 3) :
    ∃ err, checkSigAdd c st = .error err := by
  unfold checkSigAdd
  split
  · exact ⟨_, rfl⟩
  rw [bytes]
  match items, few with
  | [], _ | [_], _ | [_, _], _ => exact ⟨_, rfl⟩

/-- The changes of the opcode in terms of the loop. -/
theorem add_spent (eff : GoEffect j.p writerAssert j.H v.a.sp
      (addWritten j.pl.vm j.pl.main j.pl.tap j.pl.rows ++ [(v.a.sp + 8, 40)]) cost m t.mem) :
    GoSpent j.H v.a.sp (slots v.a.sp :: tapPlaces j.pl) cost m t.mem :=
  eff.spent.wider (fun r mem => by
    rw [addWritten, show j.pl.vm + 288 + 8 = j.pl.vm + 296 from BitVec.add_assoc _ _ _] at mem
    simp only [tapPlaces, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at mem ⊢
    tauto) le_rfl

/-- The memory after the opcode has pushed the number `bytes`. -/
theorem added (given : Given j v m) (needs : TapNeeds j lib d e fee most ctx annex leaf)
    {sig key : Item} {left : BitVec 32} (old : ∀ x ∈ rest, x.At j.p v.I m) {bit : Bool}
    (answer : tapAnswer ctx annex leaf v.st sig.bytes key.bytes = some bit)
    (same : left = BitVec.ofInt 32 (tapWeight v.st sig.bytes))
    (h : AddReturned j.p j.H j.pl.vm j.pl.main j.pl.tap j.pl.rows (some (bytes, left, rest)) s t)
    (at_ : s.mem = m)
    (eff : GoEffect j.p writerAssert j.H v.a.sp
      (addWritten j.pl.vm j.pl.main j.pl.tap j.pl.rows ++ [(v.a.sp + 8, 40)]) cost m t.mem)
    (le : cost ≤ j.fee + if sig.bytes = [] then 0 else j.signing) :
    After j v m (.ok { v.st with stack := bytes :: rest.map Item.bytes
                                 validationWeight := tapWeight v.st sig.bytes })
      (t.regs 0) t.mem := by
  subst at_ same
  obtain ⟨_, _, _, range, _⟩ : TapHolds j.p v.I j.pl.tap v.st s.mem .tapscript :=
    needs.tap ▸ given.holds.tap
  obtain ⟨nil, ⟨x, rfl, ⟨J, new, at_⟩, holds⟩, value⟩ := h
  have count : j.pl.vm + 288 + 8 = j.pl.vm + 296 := BitVec.add_assoc _ _ _
  have spent := add_spent eff
  have pays : j.hoard (tapWeight v.st sig.bytes) v.room + _ = _ :=
    j.hoard_check (OpTapscript.answered_enough answer)
  have calm := given.holds.calm given.frame given.area.2.ge (charged_spent needs.tap spent le_rfl)
    fun y mine => (new y mine).2
  refine given.charged needs.tap spent (by omega) nil (items := x :: rest) new
    (holds.stacked count.symm fun y mem => ?_) value (weight_range range answer)
  rcases List.mem_cons.mp mem with rfl | mem
  · exact item_kept at_ fun _ mine => ⟨.inr mine, rfl⟩
  exact item_kept (old y mem) fun z mine => ⟨.inl mine, (calm.1 z mine).2⟩

/-- btcd's opcodeCheckSigAdd follows the Script rule for OP_CHECKSIGADD in a tapscript. -/
theorem tapAdd_follows {op : UInt8} (needs : TapNeeds j lib d e fee most ctx annex leaf) :
    X86.Loop.Follows j lib btcdAMD64OpcodeCheckSigAddBase op (checkSigAdd j.ctx) := by
  intro v s name entered
  have given := entered.given
  obtain ⟨items, o⟩ := entered.opened (needs.add _ _ given.extra) (n := 40) le_rfl
  refine (add_visit given needs entered.run.stack entered.run.thread entered.args.2.2.2.2 o).mono
    fun t ⟨back, done, eff⟩ => ⟨back, ?_⟩
  have le := (needs.pays (codeSeparatorPosition v.st) (addSig items)).2
  have refuse (none : AddReturned j.p j.H j.pl.vm j.pl.main j.pl.tap j.pl.rows none s t)
      (fails : ∃ err, checkSigAdd j.ctx v.st = .error err) :
      After j v s.mem (checkSigAdd j.ctx v.st) (t.regs 0) t.mem := by
    obtain ⟨err, eq⟩ := fails
    rw [eq]
    exact ⟨_, charged_spent needs.tap (add_spent eff) le_rfl, none, le.trans
      (Nat.add_le_add_left (j.signing_hoard (weight := v.st.validationWeight) (n := v.room)) _)⟩
  match items, o with
  | [], o => exact refuse done (checkSigAdd_short o.bytes (by decide))
  | [_], o => exact refuse done (checkSigAdd_short o.bytes (by simp))
  | [_, _], o => exact refuse done (checkSigAdd_short o.bytes (by simp))
  | key :: num :: sig :: rest, o =>
  have rule := checkSigAdd_tapscript needs.tap needs.checker (s := v.st) o.bytes
  obtain ⟨_, _, _, range, _⟩ : TapHolds j.p v.I j.pl.tap v.st s.mem .tapscript :=
    needs.tap ▸ given.holds.tap
  simp only [addRule, weight_int range] at done
  change AddReturned j.p j.H j.pl.vm j.pl.main j.pl.tap j.pl.rows (Option.bind _ fun n =>
    (tapAnswer ctx annex leaf v.st sig.bytes key.bytes).map _) s t at done
  unfold Script.Interpreter.readNumber at rule
  rcases read : Script.ScriptNum.read false 4 num.bytes with _ | n <;> rw [read] at rule done
  · exact refuse done (failed_of rule)
  generalize answer : tapAnswer ctx annex leaf v.st sig.bytes key.bytes = out at done rule
  cases out with
  | none => exact refuse done (failed_of rule)
  | some bit =>
    rw [passed_of rule]
    exact added given needs (fun x mem => o.stack.2.2.2 x (by simp [mem])) answer
      remaining_weight done rfl eff le

/-- The dispatcher of the loop may call opcodeCheckSigAdd for OP_CHECKSIGADD. -/
theorem tapAdd_runs (needs : TapNeeds j lib d e fee most ctx annex leaf) :
    Handles j lib btcdAMD64OpcodeCheckSigAddBase opcodeArgs 186 :=
  (tapAdd_follows needs).runs (kind := .checkSigAdd) (by decide) rfl fun _ _ _ => rfl

end BtcLean.Impl.ISA.X86.TapCheck
