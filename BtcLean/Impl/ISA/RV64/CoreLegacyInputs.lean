import BtcLean.Impl.ISA.RV64.CoreLegacyRecord

/-!
  # The input vector of the RV64 legacy signature hash

  With ANYONECANPAY only the signed input is written. Without it every
  input of the transaction is written.

  Checked claims:
  * For any number of inputs the message grows by the reference records.
-/

namespace BtcLean.Impl.ISA.RV64.CoreLegacy

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (serializeLegacyScriptCode serializeLegacyInput emptyScript
  anyoneCanPay)
open BtcLean.Serialize
open CoreSha (Service library)
open Core.Sha (Buffered)
open Core.Legacy (inputRecord inputRecords inputCount selectedInput inputSource)
open Eval.WitnessHash

set_option maxRecDepth 65536

variable {p : Permissions} {sp cell guard script data tx gp tp : Word} {base : Memory}
  {code : List UInt8} {ext : Bool} {body : TxBody} {i j q : Nat} {method : UInt8}
  {bytes head : List UInt8} {t : State} {post : State → Prop} {x : TxIn}

/-- The outpoint hash is written from the record. -/
theorem hashBytes (sg : Signing p sp cell guard script data tx code ext body i method base)
    (keep : Changes (spots sp hot) base t.mem) (found : body.inputs.val[q]? = some x) :
    Span p.readable (readLE t.mem tx 8 + word (104 * q)) (32#64 : Word).toNat ∧
    Clear (spots sp quiet) (readLE t.mem tx 8 + word (104 * q)) (32#64 : Word).toNat ∧
    ShaReply.argument t.mem (readLE t.mem tx 8 + word (104 * q)) 32#64 =
      x.prevout.txid.bytes := by
  have row := (sg.after keep).object.input q x found
  have near := row.record.head 32 (by decide)
  exact ⟨near.1, near.2.clear (by decide), row.txid⟩

/-- The rest of a pass after its test: the next pass or the end. -/
theorem inputTurn (sg : Signing p sp cell guard script data tx code ext body i method base)
    (h : Flow sp script tx gp tp i base j bytes 678 t)
    (active : j < inputCount body method.toUInt32)
    (next : ∀ v, Flow sp script tx gp tp i base (j + 1) bytes
        (if j + 1 < inputCount body method.toUInt32 then 312 else 690) v →
      Served p (library p) post v) : Served p (library p) post t := by
  have now := sg.after h.mem
  have many := sg.object.inputCount
  have valid := sg.valid
  have most : inputCount body method.toUInt32 ≤ body.inputs.val.length := by
    unfold inputCount
    split <;> omega
  obtain ⟨pc, r, m⟩ := t
  obtain rfl : pc = _ := h.pc
  obtain ⟨w, path, pc, mem, live⟩ := againSite now.env h.live now.locals (by omega) (by omega)
  exact .code path (next w (h.on pc mem live))

/-- One pass of the loop appends the record of its input. -/
theorem inputStep (sg : Signing p sp cell guard script data tx code ext body i method base)
    (all : anyoneCanPay method.toUInt32 = false)
    (h : Flow sp script tx gp tp i base j bytes 312 t)
    (active : j < body.inputs.val.length) (room : bytes.length < 2 ^ 61)
    (next : ∀ v, Flow sp script tx gp tp i base j
        (bytes ++ inputRecord code body i method.toUInt32 j) 678 v →
      Served p (library p) post v) : Served p (library p) post t := by
  have found := List.getElem?_eq_getElem active
  generalize body.inputs.val[j] = x at found
  have now := sg.after h.mem
  have lead := now.object.header.head 8 (by decide)
  have record : inputRecord code body i method.toUInt32 j = serializeLegacyInput code
      (clears method) (j == i) (x.prevout, x.sequence) := by
    simp only [inputRecord, inputSource, selectedInput, all, Bool.false_eq_true, ↓reduceIte, found]
    rfl
  have width : x.prevout.txid.bytes.length = 32 := x.prevout.txid.property
  have four (y : UInt32) : (Codec.encode y).length = 4 := rfl
  have pair : Codec.encode x.prevout = x.prevout.txid.bytes ++ Codec.encode x.prevout.vout := rfl
  obtain ⟨near, away, value⟩ := hashBytes sg h.mem found
  have run := hashSite (r := t.regs) now.env h.live now.locals all now.header
  rw [← h.pc] at run
  refine h.write (ts := []) sg.env run
    Changes.refl (by simp) (by simp) value near away (by omega) (by decide)
    fun u v r23 same change quick flow => ?_
  have now := sg.after flow.mem
  have row := now.object.input j x found
  have at_ : v.regs 23 = readLE v.mem tx 8 + word (104 * j) := by
    rw [same 23 (by decide), r23, lead.keep change (by decide)]
  have run := numberSite (r := v.regs) now.env flow.live now.locals at_
    (now.field found 32#64 (by decide) (by decide))
  rw [← show v.pc = here + 572 from flow.pc] at run
  refine flow.copy (o := 152#64) (ts := [(152#64, 4)]) sg.env run
    (spotStore (r := (152#64, 4)) (by simp) (by decide) _ _)
    ((stored_field ..).trans row.vout) (by rw [List.length_append, width]; omega) (by decide)
    fun w _ _ flow => ?_
  have now := sg.after flow.mem
  have room2 : (bytes ++ x.prevout.txid.bytes ++ Codec.encode x.prevout.vout).length < 2 ^ 62 := by
    rw [List.length_append, List.length_append, width, four]
    omega
  by_cases mine : j = i
  · have run := choiceSigned (r := w.regs) now.env flow.live mine
    rw [← show w.pc = here + 588 from flow.pc] at run
    obtain ⟨z, path, pc, mem, live⟩ := run
    have step : Changes (spots sp [(0#64, 8)]) w.mem z.mem := mem ▸ topStore _
    refine .code path (signedTail (q := j) sg ⟨pc, live,
      flow.mem.trans (StackBlock.spots_cover step (by decide)),
      flow.data.changes step (clearSpot sp mainAt 104 (by decide))⟩ (by rw [mem, topRead]) found
      room2 fun y flow => next y ?_)
    rw [record, serializeLegacyInput, show (j == i) = true by simpa using mine]
    simpa only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      List.append_assoc, pair] using flow
  · have other : (j == i) = false := by simpa using mine
    refine otherTail sg flow mine found room2 fun y flow => next y ?_
    rw [record, serializeLegacyInput, other]
    simpa only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
      pair] using flow

/-- The loop from any input writes all remaining records. -/
theorem inputLoop (sg : Signing p sp cell guard script data tx code ext body i method base)
    (all : anyoneCanPay method.toUInt32 = false) (room : head.length ≤ 100)
    (next : ∀ v, Flow sp script tx gp tp i base body.inputs.val.length
        (head ++ inputRecords code body i method.toUInt32 body.inputs.val.length) 690 v →
      Served p (library p) post v)
    (h : Flow sp script tx gp tp i base j (head ++ inputRecords code body i method.toUInt32 j)
      312 t) (active : j < body.inputs.val.length) :
    Served p (library p) post t := by
  induction left : body.inputs.val.length - j using Nat.strongRecOn generalizing j t with
  | _ rem ih =>
  subst left
  have number : inputCount body method.toUInt32 = body.inputs.val.length := by
    simp [inputCount, all]
  have many := sg.object.inputCount
  have short := sg.small
  have bound : (inputRecords code body i method.toUInt32 j).length ≤ 2 ^ 15 * (64 + 2 ^ 31) :=
    Core.Legacy.inputRecords_le.trans (Nat.mul_le_mul (by omega) (by omega))
  refine inputStep sg all h active (by rw [List.length_append]; omega) fun v flow => ?_
  rw [List.append_assoc, ← Core.Legacy.inputRecords_succ] at flow
  refine inputTurn sg flow (number ▸ active) fun w flow => ?_
  rw [number] at flow
  by_cases more : j + 1 < body.inputs.val.length
  · rw [ite_eq_left more] at flow
    exact ih _ (by omega) flow more rfl
  · rw [ite_eq_right more] at flow
    obtain eq : j + 1 = body.inputs.val.length := by omega
    rw [eq] at flow
    exact next w flow

/-- With ANYONECANPAY only the signed input is written. -/
theorem inputAlone (sg : Signing p sp cell guard script data tx code ext body i method base)
    (one : anyoneCanPay method.toUInt32 = true) (room : head.length ≤ 100)
    (next : ∀ v, Flow sp script tx gp tp i base 1
        (head ++ inputRecords code body i method.toUInt32 1) 690 v →
      Served p (library p) post v)
    (h : Flow sp script tx gp tp i base 0 head 312 t) : Served p (library p) post t := by
  have active := sg.valid
  have found := List.getElem?_eq_getElem active
  generalize body.inputs.val[i] = x at found
  have now := sg.after h.mem
  have lead := now.object.header.head 8 (by decide)
  have number : inputCount body method.toUInt32 = 1 := by simp [inputCount, one]
  have record : inputRecords code body i method.toUInt32 1 = serializeLegacyInput code
      (clears method) true (x.prevout, x.sequence) := by
    simp only [inputRecords, List.range_one, List.flatMap_singleton, inputRecord, inputSource,
      selectedInput, one, ↓reduceIte, found]
    rfl
  have width : x.prevout.txid.bytes.length = 32 := x.prevout.txid.property
  have four (y : UInt32) : (Codec.encode y).length = 4 := rfl
  have pair : Codec.encode x.prevout = x.prevout.txid.bytes ++ Codec.encode x.prevout.vout := rfl
  obtain ⟨near, away, value⟩ := hashBytes sg h.mem found
  have run := aloneSite (r := t.regs) now.env h.live now.locals one now.header
  rw [← h.pc] at run
  refine h.write (ts := []) sg.env run
    Changes.refl (by simp) (by simp) value near away (by omega) (by decide)
    fun u v regs same change quick flow => ?_
  have now := sg.after flow.mem
  have row := now.object.input i x found
  have at_ : v.regs 23 = readLE v.mem tx 8 + word (104 * i) := by
    rw [same 23 (by decide), regs.1, lead.keep change (by decide)]
  have run := aloneNumber (r := v.regs) now.env flow.live now.locals at_
    ((same 25 (by decide)).trans regs.2) (now.field found 32#64 (by decide) (by decide))
  rw [← show v.pc = here + 340 from flow.pc] at run
  have low := spotStore (sp := sp) (r := (152#64, 4)) (os := [(0#64, 8), (152#64, 4)])
    (o := 152#64) (n := 4) (by simp) (by decide) v.mem
    (signed (readLE v.mem (readLE v.mem tx 8 + word (104 * i) + 32#64) 4))
  refine flow.copy (o := 152#64) (ts := [(0#64, 8), (152#64, 4)]) sg.env run
    (low.trans (StackBlock.spots_cover (topStore _) (by decide)))
    (((congrArg _ ((topStore _).read (clearSpot sp 152#64 4 (by decide)))).trans
      (stored_field ..)).trans row.vout) (by rw [List.length_append, width]; omega) (by decide)
    fun w _ quick flow => ?_
  have slot := (quick.read (clearTop sp 8 (by decide))).trans (topRead ..)
  refine signedTail (q := i) sg flow slot found ?_ fun y flow => ?_
  · rw [List.length_append, List.length_append, width, four]
    omega
  refine inputTurn sg flow (by omega) fun z flow => next z ?_
  rw [number, ite_eq_right (by omega)] at flow
  rw [record, serializeLegacyInput]
  simpa only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    List.append_assoc, pair] using flow

/-- From the first test the routine writes every effective input. -/
theorem inputVector (sg : Signing p sp cell guard script data tx code ext body i method base)
    (room : head.length ≤ 100)
    (next : ∀ v, Flow sp script tx gp tp i base (inputCount body method.toUInt32) (head ++
        inputRecords code body i method.toUInt32 (inputCount body method.toUInt32)) 690 v →
      Served p (library p) post v)
    (h : Flow sp script tx gp tp i base 0 head 312 t) : Served p (library p) post t := by
  cases one : anyoneCanPay method.toUInt32 with
  | true =>
    have number : inputCount body method.toUInt32 = 1 := by simp [inputCount, one]
    rw [number] at next
    exact inputAlone sg one room next h
  | false =>
    have number : inputCount body method.toUInt32 = body.inputs.val.length := by
      simp [inputCount, one]
    rw [number] at next
    exact inputLoop (j := 0) sg one room next (by simpa [inputRecords] using h)
      (Nat.zero_lt_of_lt sg.valid)

end BtcLean.Impl.ISA.RV64.CoreLegacy
