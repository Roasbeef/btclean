import BtcLean.Impl.ISA.LoopAnswered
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
  {d fee shaFee checkFee askFee index cost : Nat} {key sig : Item} {items rest : List Item}
  {op : UInt8} {s t : State} {bit : Bool}

/-- The change of the opcode is within the bound of the loop. -/
theorem visit_spent {rs : List (Word × Nat)}
    (eff : GoEffect j.p writerAssert j.H v.a.sp (rs ++ [(v.a.sp + 8, 40)]) cost m heap)
    (inside : ∀ r ∈ rs, ∃ q ∈ [(j.pl.vm + 296, 8), (j.pl.main, 24 * 1003)], Inside r q) :
    GoSpent j.H v.a.sp (slots v.a.sp ::
      [(j.pl.vm + 296, 8), (j.pl.vm + 376, 8), (j.pl.main, 24 * 1003)]) cost m heap := by
  refine ⟨eff.grown, fun x safe off => eff.kept x safe fun r one => ?_⟩
  rcases List.mem_append.mp one with one | one
  · obtain ⟨q, mem, part⟩ := inside r one
    refine part.outside (off q ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
    tauto
  obtain rfl := List.mem_singleton.mp one
  exact off _ (.head _)

/-- After a success the memory holds the new state. -/
theorem pushed_after (given : Given j v m)
    (loaded : Handler.Items (Handler.ground j v m) (key :: sig :: rest) m)
    (few : (key :: sig :: rest).length ≤ 1000) (nil : t.regs 0 = 0)
    (count : readLE t.mem (j.pl.vm + 296) 8 = word (rest.length + 1))
    (pushed : OpCheckSig.Pushed j.p j.H bit (j.pl.main + word (24 * rest.length)) m t.mem)
    (eff : GoEffect j.p writerAssert j.H v.a.sp
      (OpCheckSig.written j.pl.vm j.pl.main rest.length ++ [(v.a.sp + 8, 40)]) cost m t.mem)
    (le : cost ≤ j.fee) :
    After j v m (.ok { v.st with stack := encodeBool bit :: rest.map Item.bytes })
      (t.regs 0) t.mem := by
  have small : rest.length + 2 ≤ 1000 := few
  have own (i : Nat) {r : Word × Nat}
      (eq : (cells j.pl v.conds v.room j.ctx.sigVersion)[i]? = some r) :=
    given.holds.owned r (List.mem_of_getElem? eq)
  have depth := own 1 (r := (j.pl.vm + 296, 8)) rfl
  have rows := own 5 (r := (j.pl.main, 24 * 1003)) rfl
  have top := given.area.2
  have base (b : Word) : b + word 0 = b := BitVec.add_zero _
  -- The new item is one new byte, or it is empty.
  obtain ⟨ptr, row, value⟩ : ∃ ptr, RV64.NewEngine.SliceAt t.mem
      (StackPush.slot j.pl.main rest.length) ptr (word bit.toNat) (word bit.toNat) ∧
      if bit then
        Span j.p.readable ptr 1 ∧ t.mem ptr = 1 ∧ ¬j.H.live m ptr ∧ j.H.live t.mem ptr
      else ptr = 0 := by
    cases bit with
    | false => exact ⟨0, pushed, rfl⟩
    | true =>
      obtain ⟨ptr, row, new, stored⟩ := pushed
      have one := stored 0 (by decide)
      have free := new.free 0 (by decide)
      have live := new.live 0 (by decide)
      rw [base] at one free live
      exact ⟨ptr, row, new.read, one, free, live⟩
  obtain ⟨J, x, fresh, eq, seen⟩ := bool_item (I := v.I) value
  have size : (encodeBool bit).length = bit.toNat := by cases bit <;> rfl
  -- The other items are still there.
  have kept (off n : Nat) (inner : off + n ≤ 24 * rest.length) :
      readLE t.mem (j.pl.main + word off) n = readLE m (j.pl.main + word off) n := by
    refine eff.read (rows.safe.field off n (by dsimp only; omega)) fun r one => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      at one
    rcases one with rfl | rfl | rfl
    · exact given.stage.apart.field off n (by omega)
    · exact (StackPush.previous j.pl.main (by omega : rest.length < 1003)
        (by decide)).field off n inner
    exact (rows.frame given.frame (off := 8) (l := 40) (by omega)).field off n
      (by dsimp only; omega)
  have still : ∀ y, v.I y → t.mem y = m y := fun y mem =>
    eff.kept y (given.frame.safe y mem) fun r one => by
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
        at one
      rcases one with rfl | rfl | rfl
      · exact depth.apart y mem
      · exact Nat.le_of_not_lt fun hit => Nat.not_lt.mpr (rows.apart y mem)
          (Handler.slot_part (by omega : rest.length < 1003) y hit)
      exact given.frame.spare (l := 8) (by omega) y mem
  have stacked : Stacked j.p (fun y => v.I y ∨ J y) t.mem (j.pl.vm + 296) j.pl.main 1003
      (x :: rest) := by
    refine ⟨count, by simp only [List.length_cons]; omega,
      ⟨?_, (loaded.2.2.1.below (front := [key, sig])).kept kept⟩, fun y mem => ?_⟩
    · subst eq
      change RV64.NewEngine.SliceAt _ _ _ (word (encodeBool bit).length) _
      rw [size]
      exact row
    rcases List.mem_cons.mp mem with rfl | old
    · exact seen
    exact item_kept (loaded.2.2.2 y (.tail _ (.tail _ old)))
      fun z own => ⟨.inl own, still z own⟩
  have ops : readLE t.mem (j.pl.vm + 376) 8 = word v.st.opCount := by
    refine (eff.read (own 4 (r := (j.pl.vm + 376, 8)) rfl).safe fun r one => ?_).trans
      given.holds.count.1
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      at one
    rcases one with rfl | rfl | rfl
    · exact Segwit.gap_disjoint (b := 296) (k := 8) (c := 376) (n := 8) (by decide) (by decide)
        (by decide)
    · exact ((given.holds.cell_apart (i := 5) (k := 4) (by simp [cells, openWords])
        (by simp [cells, openWords]) (by decide)).mono
          (Handler.slot_part (by omega : rest.length < 1003))).reads
    exact (own 4 (r := (j.pl.vm + 376, 8)) rfl).frame given.frame (off := 8) (l := 40) (by omega)
  have after := given.counted (visit_spent eff fun r one => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · exact ⟨_, .head _, .refl _⟩
    exact ⟨_, .tail _ (.head _), 24 * rest.length, rfl, by dsimp only; omega⟩) le nil
    (fun y new => fresh y new) stacked ops given.holds.count.2
  subst eq
  exact after

/-- The run of the opcode with two items on the stack. -/
theorem visit_run (given : Given j v s.mem)
    (needs : CheckNeeds j lib d fee shaFee checkFee askFee ctx index) (bare : ¬Bare v.op)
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
    exact fun heap eff => visit_given given needs bare (o.stack.2.2.2 key (.head _))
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
theorem checkSig_follows (needs : CheckNeeds j lib d fee shaFee checkFee askFee ctx index)
    (bare : ¬Bare op) (short : j.H.charge 24 ≤ j.fee)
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
    refine counted_spent (visit_spent eff fun r one => ⟨r, ?_, .refl _⟩) short
    rwa [ScriptStack.ranges, BitVec.add_assoc] at one
  match items, o with
  | [], o => exact refuse (by decide) (checkSig_short o.bytes (by decide))
  | [_], o => exact refuse (by simp) (checkSig_short o.bytes (by simp))
  | key :: sig :: rest, o =>
  have cost := price v s.mem key sig given.extra (o.stack.2.2.2 sig (.tail _ (.head _))).2.2.1
  have run := visit_run given needs (name ▸ bare) stack self o cost
  have code : scriptCode j.ctx v.st =
      j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter)) := by
    unfold scriptCode
    cases v.st.codeSeparator <;> rfl
  have rule := Spend.checkSig_answer j.ctx v.st (ctx := ctx) (key := key.bytes)
    (signature := sig.bytes) (rest := rest.map Item.bytes) needs.checker
    (by rw [needs.base]; decide) (by rw [o.bytes]; simp)
  rw [needs.base, code] at rule
  rw [rule]
  refine run.mono fun t ⟨back, done, eff⟩ => ⟨back, ?_⟩
  generalize Spend.checkSigAnswer j.ctx.flags ctx .base
    (j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter))) sig.bytes key.bytes = answer
    at done ⊢
  cases answer with
  | error err =>
    obtain ⟨failure, -, failed, -⟩ := done
    refine ⟨counted_spent (visit_spent eff fun r one => ?_) cost, ?_⟩
    · have few : rest.length + 2 ≤ 1000 := o.few
      simp only [OpCheckSig.written, List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl
      · exact ⟨_, .head _, .refl _⟩
      exact ⟨_, .tail _ (.head _), 24 * rest.length, rfl, by dsimp only; omega⟩
    change t.regs 0 ≠ 0
    rw [failed.1]
    decide
  | ok bit =>
    obtain ⟨nil, -, count, pushed⟩ := done
    exact pushed_after given o.stack o.few nil count pushed eff cost

/-- The dispatcher of the loop may call opcodeCheckSig for OP_CHECKSIG. -/
theorem checkSig_runs (follows : X86.Loop.Follows j lib btcdAMD64OpcodeCheckSigBase 172
    (checkSig j.ctx false)) : Handles j lib btcdAMD64OpcodeCheckSigBase opcodeArgs 172 :=
  follows.runs (kind := .checkSig false) (by decide) rfl fun _ _ _ => rfl

end BtcLean.Impl.ISA.X86.CheckSigLoop
