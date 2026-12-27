import BtcLean.Impl.ISA.LoopCursor
import BtcLean.Impl.ISA.X86.CheckAfter
import BtcLean.Impl.ISA.X86.CheckSigShort
import BtcLean.Impl.ISA.X86.CheckVerify
import BtcLean.Impl.ISA.X86.TapCheckVisit

/-!
  # btcd's x86-64 opcodeCheckSig in the script loop over a tapscript

  The loop calls the function with any stack and any state of a tapscript. This
  joins the run with two operands and the refusal of a shorter stack into one
  statement about the Script rule.

  Checked claims:
  * The function does what the Script rule for OP_CHECKSIG says in a tapscript,
    for every stack and every budget. It returns an error if and only if the rule
    fails.
-/

namespace BtcLean.Impl.ISA.X86.TapCheck

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Impl.ISA.X86.OpTapscript (Placed TapReturned)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Interpreter (checkSig encodeBool)

variable {j : Job} {v : Visit} {m : Memory} {lib : Library} {ctx : SpendContext}
  {d e fee most cost : Nat} {annex : Option (List UInt8)} {leaf : Hash256} {key sig : Item}
  {rest front : List Item} {op : UInt8} {s t : State}

/-- The memory after the opcode has answered `bit`. -/
theorem answered (given : Given j v m) (needs : TapNeeds j lib d e fee most ctx annex leaf)
    (loaded : Handler.Items (Handler.ground j v m) (front ++ rest) m) (few : rest.length <
      j.pl.rows)
    {bit : Bool} (answer : tapAnswer ctx annex leaf v.st sig.bytes key.bytes = some bit)
    (nil : t.regs 0 = 0) (depth : readLE t.mem (j.pl.vm + 296) 8 = word (rest.length + 1))
    (placed : Placed j.p j.H bit (j.pl.main + word (24 * rest.length)) m t.mem)
    (left : readLE t.mem (j.pl.tap + 60) 4 =
      (BitVec.ofInt 32 (tapWeight v.st sig.bytes)).zeroExtend 64)
    (eff : GoEffect j.p writerAssert j.H v.a.sp
      (tapChanged j.pl rest.length ++ [(v.a.sp + 8, 40)]) cost m t.mem)
    (le : cost ≤ j.fee + if sig.bytes = [] then 0 else j.signing) :
    After j v m (.ok { v.st with stack := encodeBool bit :: rest.map Item.bytes
                                 validationWeight := tapWeight v.st sig.bytes })
      (t.regs 0) t.mem := by
  obtain ⟨_, _, _, range, _⟩ : TapHolds j.p v.I j.pl.tap v.st m .tapscript :=
    needs.tap ▸ given.holds.tap
  obtain ⟨ptr, header, value⟩ := placed
  obtain ⟨J, x, fresh, rfl, seen⟩ := truth_item (I := v.I) (H := j.H) (m := m) (heap := t.mem)
    (p := j.p) (ptr := ptr) (bit := bit) fun yes => by
      obtain ⟨new, stored⟩ := value yes
      have one := stored 0 (by decide)
      have free := new.free 0 (by decide)
      have live := new.live 0 (by decide)
      rw [show ptr + word 0 = ptr from BitVec.add_zero _] at one free live
      exact ⟨new.read, one, free, live⟩
  have size : (encodeBool bit).length = bit.toNat := by cases bit <;> rfl
  have pays : j.hoard (tapWeight v.st sig.bytes) v.room + _ = _ :=
    j.hoard_check (OpTapscript.answered_enough answer)
  exact given.tap_pushed needs.tap loaded few nil depth (by dsimp only; rw [size]; exact header)
    fresh seen left (weight_range range answer) eff (by omega)

/-- btcd's opcodeCheckSig follows the Script rule for OP_CHECKSIG in a tapscript. -/
theorem tapCheck_follows (needs : TapNeeds j lib d e fee most ctx annex leaf) :
    X86.Loop.Follows j lib btcdAMD64OpcodeCheckSigBase op (checkSig j.ctx false) := by
  intro v s name entered
  have given := entered.given
  have image := needs.image _ _ given.extra
  have code := image.code (btcdAMD64OpcodeCheckSigBase, btcdAMD64OpcodeCheckSig)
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
    have short : j.H.charge 24 ≤ j.fee := (Nat.le_add_right _ _).trans needs.empty.1
    refine (OpCheckSig.short_run o.enter code (needs.pop _ _ given.extra).stack
      ⟨by omega, by omega⟩ self engine o.owned
      o.holds few (short.trans o.room)).mono fun t ⟨back, bad, eff⟩ => ⟨back, .fails ?_ bad⟩
    rw [stack] at eff
    refine counted_spent (changed_spent eff fun r one => ⟨r, ?_, .refl _⟩) short
    rw [ScriptStack.ranges, BitVec.add_assoc] at one
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one ⊢
    exact one.imp_right .inr
  match items, o with
  | [], o => exact refuse (by decide) (checkSig_short o.bytes (by decide))
  | [_], o => exact refuse (by simp) (checkSig_short o.bytes (by simp))
  | key :: sig :: rest, o =>
  have few : rest.length + 2 ≤ j.pl.rows := le_trans (Nat.le_add_right _ _) o.few
  have rule := checkSig_tapscript needs.tap needs.checker (s := v.st) o.bytes
  refine (visit_run given needs stack entered.run.thread self o).mono
    fun t ⟨back, done, eff⟩ => ⟨back, ?_⟩
  generalize answer : tapAnswer ctx annex leaf v.st sig.bytes key.bytes = out at done rule
  cases out with
  | none =>
    obtain ⟨err, eq⟩ := failed_of rule
    rw [eq]
    exact ⟨_, charged_spent needs.tap (tapChanged_spent (by omega)
      given.holds.engine.short eff) le_rfl, done, (needs.pays _ _).1.trans
        (Nat.add_le_add_left (j.signing_hoard (weight := v.st.validationWeight) (n := v.room)) _)⟩
  | some bit =>
    rw [passed_of rule]
    obtain ⟨nil, count, placed, left⟩ := done
    exact answered (front := [key, sig]) given needs o.stack (by omega) answer nil count placed
      left eff (needs.pays _ _).1

end BtcLean.Impl.ISA.X86.TapCheck
