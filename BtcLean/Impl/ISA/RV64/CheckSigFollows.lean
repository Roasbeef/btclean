import BtcLean.Impl.ISA.LoopAnswered
import BtcLean.Impl.ISA.LoopScriptCode
import BtcLean.Impl.ISA.RV64.CheckSigShort
import BtcLean.Impl.ISA.RV64.CheckSigVisit
import BtcLean.Impl.ISA.RV64.CheckVerify
import BtcLean.Impl.ISA.RV64.NumberNip
import BtcLean.Impl.ISA.RV64.OpCheckSigWitnessServed
import BtcLean.Impl.ISA.Spend.CheckSigRule

/-!
  # btcd's RV64 opcodeCheckSig in the script loop

  The loop calls the function with any stack and any state of a legacy script
  or of a version-zero witness script. This joins the run with two operands and
  the refusal of a shorter stack into one statement about the Script rule. It
  covers P2PK, P2PKH, P2SH and P2WSH.

  Checked claims:
  * The function does what the Script rule for OP_CHECKSIG says, for every
    stack. It returns an error if and only if the rule fails.
  * The dispatcher of the loop may call it for OP_CHECKSIG.
-/

namespace BtcLean.Impl.ISA.RV64.CheckSigLoop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Loop (Entered Follows Runs opcodeArgs)
open BtcLean.Impl.ISA.RV64.OpCheckSig (checkCost witnessCost)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ScriptError SpendContext)
open BtcLean.Script.Interpreter (checkSig encodeBool scriptCode)

variable {j : Job} {v : Visit} {m heap : Memory} {lib : Library} {S V E : Service}
  {ctx : SpendContext} {index e fee cost : Nat} {link : Word} {items rest : List Item}
  {key sig : Item} {op : UInt8} {t : State} {bit : Bool} {d : Nat}

/-- The change of the opcode as the loop sees it. -/
theorem visit_spent (given : Given j v m) (deep : 1056 ≤ v.a.depth)
    (step : (frameArea v).Step j.H cost (lowered j m rest.length) heap)
    (link : readLE heap v.a.sp 8 = readLE m v.a.sp 8) :
    GoSpent j.H v.a.sp (slots v.a.sp :: [(j.pl.vm + 296, 8)]) cost m heap := by
  have grown := lowered_grown (d := rest.length) given
  have total := grown.trans step.grown
  rw [Nat.zero_add] at total
  refine spared_spent given.frame.held given.area.2 (fun x mem => ?_) link total
  refine (step.kept x ((given.frame.held.safe mem.1 deep).grown grown) ?_).trans
    (lowered_changes x mem.2.2)
  exact given.frame.held.off_callee (k := 1056) (d := v.a.depth - 1056) (n := 1104) mem.2.1
    (by omega) (by have := given.area.2; omega)

/-- A bound for the loop on the ranges of the opcode. -/
private theorem widen {rs : List (Word × Nat)}
    (spent : GoSpent j.H v.a.sp rs cost m heap) (le : cost ≤ j.fee)
    (sub : ∀ r ∈ rs, r ∈ [slots v.a.sp, (j.pl.vm + 296, 8), (j.pl.main, 24 * j.pl.rows)]) :
    GoSpent j.H v.a.sp (slots v.a.sp ::
      [(j.pl.vm + 296, 8), (j.pl.vm + 376, 8), (j.pl.main, 24 * j.pl.rows)]) j.fee m heap :=
  spent.wider (fun r one => by
    have := sub r one
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto) le

/-- After a success the memory holds the new state. -/
theorem pushed_after (given : Given j v m) (deep : 1056 ≤ v.a.depth)
    (loaded : Handler.Items (Handler.ground j v m) (key :: sig :: rest) m)
    (few : (key :: sig :: rest).length ≤ j.pl.rows)
    (engine : Span ((frameArea v).Input j.p j.H (lowered j m rest.length)) j.pl.vm 440)
    (h : OpCheckSig.Pushed j.p j.H (frameArea v) (entryCall j v m link index key sig) j.pl.main
      rest.length bit cost (lowered j m rest.length) t) (le : cost ≤ j.fee) :
    After j v m (.ok { v.st with stack := encodeBool bit :: rest.map Item.bytes })
      (t.regs 10) t.mem := by
  obtain ⟨-, -, -, outer, nil, heap, ptr, step, mem, value⟩ := h
  have wide := given.holds.engine.wide
  have small : rest.length < j.pl.rows := by
    simp only [List.length_cons] at few
    omega
  have own (i : Nat) {r : Word × Nat}
      (eq : (cells j.pl v.conds v.room j.ctx.sigVersion)[i]? = some r) :=
    given.holds.owned r (List.mem_of_getElem? eq)
  have depth := own 1 (r := (j.pl.vm + 296, 8)) rfl
  have rows := own 5 (r := (j.pl.main, 24 * j.pl.rows)) rfl
  have writes := Handler.write_changes (vm := j.pl.vm) (main := j.pl.main) (m := heap) (ptr := ptr)
    (len := word bit.toNat) (cap := word bit.toNat) small given.holds.engine.short
  dsimp only at outer mem
  rw [← mem] at writes
  have top := given.area.2
  -- The return address is still in place before the push.
  have link1 : readLE heap v.a.sp 8 = readLE m v.a.sp 8 := by
    rw [show v.a.sp - word 1056 + 1056 = v.a.sp from BitVec.sub_add_cancel _ _] at outer
    refine (writes.read fun r one => ?_).symm.trans outer
    have base : v.a.sp + word 0 = v.a.sp := BitVec.add_zero _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · simpa only [base] using (depth.frame given.frame (off := 0) (l := 8) (by omega)).flip
    simpa only [base] using (rows.frame given.frame (off := 0) (l := 8) (by omega)).flip
  have spent := visit_spent given deep step link1
  have count : readLE heap (j.pl.vm + 296) 8 = word rest.length :=
    (step.read (engine.field 296 8 (by decide))).trans (Scan.read_eight _ _ _)
  have loaded1 : Handler.Items (Handler.ground j v m) rest heap :=
    given.stage.popped (front := [key, sig]) loaded spent (by omega) count
  have stage : Handler.Stage (Handler.ground j v m) v.a heap :=
    given.stage.next (o := 8) (n := 40)
      (spent.wider (by simp [slots, Handler.spots, Handler.ground]) le_rfl) (by omega)
  obtain ⟨J, x, fresh, eq, seen⟩ := bool_item (I := v.I) value
  have since : ∀ y, J y → j.H.live heap y ∧ ¬j.H.live m y := fun y new =>
    ⟨(fresh y new).1, fun old => (fresh y new).2 ((lowered_grown given).live y old)⟩
  have off : ∀ y, J y → Outside [(j.pl.vm + 296, 8), (j.pl.main, 24 * j.pl.rows)] y := by
    intro y new r one
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · exact depth.clear (since y new).2
    exact rows.clear (since y new).2
  obtain ⟨spent1, stacked⟩ := stage.push (slots := v.a.sp + word 8) (n := 40) loaded1 small seen off
  have size : (encodeBool bit).length = bit.toNat := by cases bit <;> rfl
  subst eq
  dsimp only [Handler.ground] at spent1 stacked
  rw [size, ← mem] at spent1 stacked
  have whole := (spent.wider (qs := Handler.spots j.pl.vm j.pl.main j.pl.rows (v.a.sp + word 8) 40)
    (by simp [slots, Handler.spots]) le_rfl).trans spent1
  have ops : readLE t.mem (j.pl.vm + 376) 8 = word v.st.opCount := by
    refine (whole.read (own 4 (r := (j.pl.vm + 376, 8)) rfl).safe fun r one => ?_).trans
      given.holds.count.1
    simp only [Handler.spots, List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl | rfl
    · exact (own 4 (r := (j.pl.vm + 376, 8)) rfl).frame given.frame (by omega)
    · exact Segwit.gap_disjoint (b := 296) (k := 8) (c := 376) (n := 8) (by decide) (by decide)
        (by decide)
    exact (given.holds.cell_apart (i := 4) (k := 5) (by simp [cells, openWords])
      (by simp [cells, openWords]) (by decide)).reads.flip
  exact given.counted (widen whole le (by simp [Handler.spots, slots])) le_rfl nil.1
    (fun y new => ⟨spent1.grown.live y (since y new).1, (since y new).2⟩) stacked ops
    given.holds.count.2

/-- The free slot for the answer. -/
theorem visit_room (given : Given j v m)
    (known : CheckGiven j.p S V E ctx j.pl.vm index v.I m)
    (few : (key :: sig :: rest).length ≤ j.pl.rows) :
    OpCheckSig.Room j.p j.pl.main (entryCall j v m link index key sig) rest.length
      (lowered j m rest.length) := by
  have engine := given.holds.engine
  have rows := given.holds.owned (j.pl.main, 24 * j.pl.rows) (List.mem_of_getElem? (i := 5) rfl)
  have small : rest.length + 2 ≤ j.pl.rows := few
  have wide : j.pl.rows < 2 ^ 31 := engine.short
  have read {off n : Nat} (apart : off + n ≤ 296 ∨ 304 ≤ off) (fits : off + n ≤ 440) :
      readLE (lowered j m rest.length) (j.pl.vm + word off) n = readLE m (j.pl.vm + word off) n :=
    (Segwit.gap_disjoint (b := 296) (k := 8) (by omega) (by omega) (by omega)).read_store _ _
  exact {
    header := ⟨(congrArg (readLE _ · 8) (BitVec.add_zero _)).trans
        ((read (off := 288) (n := 8) (by decide) (by decide)).trans engine.main.1), by
        rw [show j.pl.vm + 288 + 8 = j.pl.vm + 296 by rw [BitVec.add_assoc]; rfl]
        exact Scan.read_eight _ _ _, by
        rw [show j.pl.vm + 288 + 16 = j.pl.vm + 304 by rw [BitVec.add_assoc]; rfl]
        exact (read (off := 304) (n := 8) (by decide) (by decide)).trans engine.main.2⟩
    space := by change _ < j.pl.rows; omega
    wide := engine.short
    engine := ⟨engine.write, known.apart⟩
    slot := ⟨rows.write.field (24 * rest.length) 24 (by dsimp only; omega), by
        have := engine.lined.2.1
        have place : (StackPush.slot j.pl.main rest.length).toNat = _ :=
          given.stage.slot_in rest.length (by change _ < j.pl.rows; omega)
        rw [place]
        dsimp only [Handler.ground]
        omega,
      ((Apart.of_reads (r := (btcdRV64Barrier, 4)) (fun i lt =>
        rows.apart _ (known.barrier.1.2 i lt).2 : DisjointRead j.pl.main (24 * j.pl.rows)
          btcdRV64Barrier 4)).mono (Handler.slot_part (by omega) given.holds.engine.short)).reads⟩
    barrier := by decide }

/-- The row of the signature and the type descriptor of true are inputs of the
call. -/
theorem visit_push (given : Given j v m) (deep : 1056 ≤ v.a.depth)
    (known : CheckGiven j.p S V E ctx j.pl.vm index v.I m) (few : d < j.pl.rows) :
    Span ((frameArea v).Input j.p j.H (lowered j m d)) (StackPush.slot j.pl.main d) 24 ∧
      Span ((frameArea v).Input j.p j.H (lowered j m d)) btcdRV64TrueTypeBase
        btcdRV64TrueType.size ∧
      Text.Mapped btcdRV64TrueTypeBase btcdRV64TrueType (lowered j m d) := by
  have rows := given.holds.owned (j.pl.main, 24 * j.pl.rows) (List.mem_of_getElem? (i := 5) rfl)
  have fr := visit_frame (d := d) given deep
  have grown := lowered_grown (d := d) given
  have top := given.area.2
  have row : Span ((frameArea v).Input j.p j.H (lowered j m d)) j.pl.main (24 * j.pl.rows) :=
    ⟨rows.read.1, fun i lt => ⟨rows.read.2 i lt,
      given.frame.held.off_callee (k := 1056) (d := v.a.depth - 1056) (n := 1104)
        (rows.off.2 i lt) (by omega) (by omega),
      (given.frame.held.safe (rows.safe.2 i lt) deep).grown grown⟩⟩
  obtain ⟨readable, span, image⟩ := (visit_given (d := d) given known).datas
    (btcdRV64TrueTypeBase, btcdRV64TrueType) (by simp [Multisig.datas])
  exact ⟨row.field (24 * d) 24 (by omega),
    ⟨span.1, fun i hi => ⟨readable.2 i hi, fr.off _ (span.2 i hi), fr.safe _ (span.2 i hi)⟩⟩,
    image⟩

/-- The run of the opcode in a legacy script with two items on the stack. -/
theorem visit_legacy (given : Given j v m) (needs : CheckNeeds j lib S V E ctx index e fee)
    (base : j.ctx.sigVersion = .base) (bare : ¬Bare v.op) {r : Nat → Word}
    (even : r 1 &&& ~~~1 = r 1) (stack : r 2 = v.a.sp) (thread : r 27 = v.g) (self : r 14 = j.pl.vm)
    (loaded : Handler.Items (Handler.ground j v m) (key :: sig :: rest) m)
    (few : (key :: sig :: rest).length ≤ j.pl.rows)
    (cost : checkCost j.H S V E (frameArea v) (entryCall j v m (r 1) index key sig)
      (j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter))) sig.bytes
      (lowered j m rest.length) + j.H.charge 1 ≤ j.fee) :
    Served j.p lib (OpCheckSig.Returned j.p j.H (frameArea v)
        (entryCall j v m (r 1) index key sig) j.pl.main rest.length j.ctx.flags sig.bytes
        (Spend.checkSigAnswer j.ctx.flags ctx .base
          (j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter))) sig.bytes key.bytes)
        (checkCost j.H S V E (frameArea v) (entryCall j v m (r 1) index key sig)
          (j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter))) sig.bytes
          (lowered j m rest.length) + j.H.charge 1) (lowered j m rest.length))
      ⟨btcdRV64OpcodeCheckSigBase, r, m⟩ := by
  have known := needs.known _ _ given.extra
  have deep := needs.deep
  have area := given.area.1
  have first := loaded.2.2.2 key (.head _)
  have second := loaded.2.2.2 sig (.tail _ (.head _))
  have low := visit_given (d := rest.length) given known
  have push := visit_push (d := rest.length) given (by omega) known (by
    simp only [List.length_cons] at few
    omega)
  have left := cost.trans (given.enough.trans (by
    have := (lowered_grown (d := rest.length) given).room
    omega))
  have ops : OpCheckSig.Operands j.p ((frameArea v).sp - word 136) j.pl.main
      (entryCall j v m (r 1) index key sig) key.bytes.length sig.bytes.length rest.length
      ⟨btcdRV64OpcodeCheckSigBase, r, m⟩ :=
    visit_operands given needs stack thread self loaded few
  have run := ops.served (lib := lib) (H := j.H) (S := S) (V := V) (E := E) (a := frameArea v)
    (c := entryCall j v m (r 1) index key sig) (flags := j.ctx.flags) (script := j.ctx.script)
    (key := key.bytes) (sig := sig.bytes) (d := rest.length) (ctx := ctx) (e := e) (fee := fee)
    (by simp [base]) (visit_env given needs bare first second)
    (visit_limits given needs even first second)
    (visit_room given known few) push.1 push.2 given.parses low.body.symm known.index.2.1.symm
    low.index.2.2 (by dsimp only; omega) left needs.covers needs.calls
  exact run

/-- The run of the opcode in a witness script with two items on the stack. -/
theorem visit_segwit (given : Given j v m) (needs : CheckNeeds j lib S V E ctx index e fee)
    (version : j.ctx.sigVersion = .witnessV0) (bare : ¬Bare v.op)
    (other : ¬WitnessScriptCode.KeyHash
      (j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter)))) {r : Nat → Word}
    (even : r 1 &&& ~~~1 = r 1) (stack : r 2 = v.a.sp) (thread : r 27 = v.g) (self : r 14 = j.pl.vm)
    (loaded : Handler.Items (Handler.ground j v m) (key :: sig :: rest) m)
    (few : (key :: sig :: rest).length ≤ j.pl.rows)
    (cost : witnessCost j.H V E fee + j.H.charge 1 ≤ j.fee) :
    Served j.p lib (OpCheckSig.Returned j.p j.H (frameArea v)
        (entryCall j v m (r 1) index key sig) j.pl.main rest.length j.ctx.flags sig.bytes
        (Spend.checkSigAnswer j.ctx.flags ctx .witnessV0
          (j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter))) sig.bytes key.bytes)
        (witnessCost j.H V E fee + j.H.charge 1) (lowered j m rest.length))
      ⟨btcdRV64OpcodeCheckSigBase, r, m⟩ := by
  have known := needs.known _ _ given.extra
  have deep := needs.deep
  have area := given.area.1
  have first := loaded.2.2.2 key (.head _)
  have second := loaded.2.2.2 sig (.tail _ (.head _))
  have low := visit_given (d := rest.length) given known
  have push := visit_push (d := rest.length) given (by omega) known (by
    simp only [List.length_cons] at few
    omega)
  have left := cost.trans (given.enough.trans (by
    have := (lowered_grown (d := rest.length) given).room
    omega))
  have ops : OpCheckSig.Operands j.p ((frameArea v).sp - word 136) j.pl.main
      (entryCall j v m (r 1) index key sig) key.bytes.length sig.bytes.length rest.length
      ⟨btcdRV64OpcodeCheckSigBase, r, m⟩ :=
    visit_operands given needs stack thread self loaded few
  have ⟨serves, hashes, amount⟩ := visit_witness (d := rest.length) given needs version
  have frames := needs.covers.deep
  have run := ops.served_witness (lib := lib) (H := j.H) (S := S) (V := V) (E := E)
    (a := frameArea v)
    (c := entryCall j v m (r 1) index key sig) (flags := j.ctx.flags) (script := j.ctx.script)
    (key := key.bytes) (sig := sig.bytes) (d := rest.length) (ctx := ctx) (e := e) (fee := fee)
    (by simp [version]) (visit_env given needs bare first second)
    (visit_limits given needs even first second) (visit_room given known few) push.1 push.2 serves
    (fun m enough => (needs.segwit version _ _ given.extra).cached m
      (le_trans (by unfold WitnessVerify.segwitCost SegwitHash.cost; omega) enough)) hashes other
    low.body.symm known.index.2.1.symm amount low.index.2.2 (by dsimp only; omega) left needs.calls
  exact run

/-- The run of the opcode with two items on the stack. -/
theorem visit_run (given : Given j v m) (needs : CheckNeeds j lib S V E ctx index e fee)
    (bare : ¬Bare v.op)
    (other : j.ctx.sigVersion = .witnessV0 → ¬WitnessScriptCode.KeyHash
      (j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter)))) {r : Nat → Word}
    (even : r 1 &&& ~~~1 = r 1) (stack : r 2 = v.a.sp) (thread : r 27 = v.g) (self : r 14 = j.pl.vm)
    (loaded : Handler.Items (Handler.ground j v m) (key :: sig :: rest) m)
    (few : (key :: sig :: rest).length ≤ j.pl.rows)
    (legacy : j.ctx.sigVersion = .base → checkCost j.H S V E (frameArea v)
      (entryCall j v m (r 1) index key sig)
      (j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter))) sig.bytes
      (lowered j m rest.length) + j.H.charge 1 ≤ j.fee)
    (witness : j.ctx.sigVersion = .witnessV0 →
      witnessCost j.H V E fee + j.H.charge 1 ≤ j.fee) :
    ∃ cost ≤ j.fee, Served j.p lib (OpCheckSig.Returned j.p j.H (frameArea v)
        (entryCall j v m (r 1) index key sig) j.pl.main rest.length j.ctx.flags sig.bytes
        (Spend.checkSigAnswer j.ctx.flags ctx j.ctx.sigVersion
          (j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter))) sig.bytes key.bytes)
        cost (lowered j m rest.length))
      ⟨btcdRV64OpcodeCheckSigBase, r, m⟩ := by
  rcases version : j.ctx.sigVersion with _ | _ | _
  · exact ⟨_, legacy version, visit_legacy given needs version bare even stack thread self loaded
      few (legacy version)⟩
  · exact ⟨_, witness version, visit_segwit given needs version bare (other version) even stack
      thread self loaded few (witness version)⟩
  exact absurd version needs.ecdsa

/-- btcd's opcodeCheckSig follows the Script rule for OP_CHECKSIG. The fee of
the loop covers a call with any operands. A script code that contains the
running opcode is no P2WPKH program, so `Loop.not_keyHash` gives the premise
`other`. -/
theorem checkSig_follows (needs : CheckNeeds j lib S V E ctx index e fee)
    (bare : ¬Bare op)
    (other : j.ctx.sigVersion = .witnessV0 → ∀ v m, Given j v m → v.op = op →
      ¬WitnessScriptCode.KeyHash
        (j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter))))
    (short : j.H.charge 24 ≤ j.fee)
    (price : j.ctx.sigVersion = .base → ∀ I m a (c : OpCheckSig.Call) k sig, j.extra I m →
      c.vm = j.pl.vm → sig.length ≤ 520 →
        checkCost j.H S V E a c (j.ctx.script.drop k) sig m + j.H.charge 1 ≤ j.fee)
    (witness : j.ctx.sigVersion = .witnessV0 →
      witnessCost j.H V E fee + j.H.charge 1 ≤ j.fee) :
    Follows j lib btcdRV64OpcodeCheckSigBase op (checkSig j.ctx false) := by
  rintro v ⟨_, r, m⟩ name ⟨rfl, even, stack, thread, ⟨-, -, -, -, self⟩, given⟩
  dsimp only at even stack thread self given ⊢
  obtain ⟨items, eq, loaded, few⟩ := given.items
  replace few := Nat.le_of_add_right_le few
  have known := needs.known _ _ given.extra
  have deep := needs.deep
  have area := given.area.1
  have high := given.area.2
  have enough := given.enough
  have text {t : Word × Array (BitVec 8)} (mem : t ∈ Multisig.texts ++ OpCheckSig.texts) :=
    known.texts t mem
  -- A stack with fewer than two items is refused.
  have refuse {items : List Item} (loaded : Handler.Items (Handler.ground j v m) items m)
      (few : items.length < 2) (fails : ∃ err, checkSig j.ctx false v.st = .error err) :
      Served j.p lib (fun t => Back ⟨btcdRV64OpcodeCheckSigBase, r, m⟩ t ∧
        After j v m (checkSig j.ctx false v.st) (t.regs 10) t.mem)
        ⟨btcdRV64OpcodeCheckSigBase, r, m⟩ := by
    obtain ⟨err, eq⟩ := fails
    rw [eq]
    have nip := text (t := (btcdRV64NipNBase, btcdRV64NipN))
      (List.mem_append_left _ (by simp [Multisig.texts]))
    have box : BoxCode (Handler.ground j v m) lib :=
      ⟨text (List.mem_append_left _ (by simp [Multisig.texts, SigParse.texts])),
        text (List.mem_append_left _ (by simp [Multisig.texts, SigParse.texts])),
        known.datas _ (.tail _ (List.mem_append_left _
          (List.mem_append_right _ (.head _)))), needs.calls.boxes⟩
    refine CheckSigLoop.short (G := Handler.ground j v m) (d := v.a.depth)
      (text (List.mem_append_right _ (.head _))) nip
      (nip_fails nip box given.holds.engine.write)
      ⟨rfl, even, thread, by dsimp only; rw [stack]; exact given.stage.enter le_rfl (by omega)⟩
      (by omega) loaded few self (short.trans enough) fun t back spent bad => .done ⟨back, ?_, bad⟩
    dsimp only at spent
    rw [stack] at spent
    exact counted_spent (widen spent short (by simp [slots, Handler.ground])) le_rfl
  match items, eq, loaded, few with
  | [], eq, loaded, _ => exact refuse loaded (by decide) (checkSig_short eq (by decide))
  | [_], eq, loaded, _ => exact refuse loaded (by simp) (checkSig_short eq (by simp))
  | key :: sig :: rest, eq, loaded, few =>
  obtain ⟨_, cost, run⟩ := visit_run given needs (name ▸ bare)
    (fun kind => other kind v _ given name) even stack thread self loaded few
    (fun base => price base _ _ (frameArea v) (entryCall j v m (r 1) index key sig)
      (v.st.codeSeparator.elim 0 (·.byteAfter)) sig.bytes (j.steady _ _ _ _ given.extra
        fun x mem => ⟨input_kept given x mem, lowered_same (d := rest.length) x
          (input_kept given x mem)⟩) rfl (loaded.2.2.2 sig (.tail _ (.head _))).2.2.1) witness
  have code : scriptCode j.ctx v.st =
      j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter)) := by
    unfold scriptCode
    cases v.st.codeSeparator <;> rfl
  have rule := Spend.checkSig_answer j.ctx v.st (ctx := ctx) (key := key.bytes)
    (signature := sig.bytes) (rest := rest.map Item.bytes) needs.checker
    needs.ecdsa (by rw [eq]; simp)
  rw [code] at rule
  rw [rule]
  refine run.mono fun t done => ?_
  generalize Spend.checkSigAnswer j.ctx.flags ctx j.ctx.sigVersion
    (j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter))) sig.bytes key.bytes = answer
    at done ⊢
  have top : v.a.sp - word 1056 + 1056 = r 2 :=
    (BitVec.sub_add_cancel _ _).trans stack.symm
  cases answer with
  | error err =>
    obtain ⟨failure, -, failed⟩ := done
    have link := failed.outer
    rw [show (frameArea v).sp + 1056 = v.a.sp from BitVec.sub_add_cancel _ _] at link
    have spent := visit_spent given (by omega) failed.step link
    refine ⟨⟨failed.pc, failed.stack.trans top, failed.thread.trans thread.symm⟩,
      counted_spent (widen spent cost (by simp [slots])) le_rfl, ?_⟩
    change t.regs 10 ≠ 0
    rw [failed.outcome.1]
    decide
  | ok bit =>
    have pushed : OpCheckSig.Pushed _ _ _ _ _ _ _ _ _ _ := done
    refine ⟨⟨pushed.pc, pushed.stack.trans top, pushed.thread.trans thread.symm⟩, ?_⟩
    exact pushed_after given (by omega) loaded few (visit_env (link := r 1) (index := index) given
      needs (name ▸ bare) (loaded.2.2.2 key (.head _))
      (loaded.2.2.2 sig (.tail _ (.head _)))).engine pushed cost

/-- The dispatcher of the loop may call opcodeCheckSig for OP_CHECKSIG. -/
theorem checkSig_runs (follows : Follows j lib btcdRV64OpcodeCheckSigBase 172
    (checkSig j.ctx false)) : Runs j lib btcdRV64OpcodeCheckSigBase opcodeArgs 172 :=
  follows.runs (kind := .checkSig false) (by decide) rfl fun _ _ _ => rfl

end BtcLean.Impl.ISA.RV64.CheckSigLoop
