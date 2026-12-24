import BtcLean.Impl.ISA.X86.LegacyHashRecord

/-!
  # The input vector of the x86-64 legacy signature hash

  Without ANYONECANPAY the loop writes every input in order. With it only
  the signed input is written.

  Checked claims:
  * For any number of inputs the message grows by the reference records.
  * The loop ends at the output vector with the fixed locals intact.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyAny

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script.Sighash (serializeLegacyScriptCode serializeLegacyInput emptyScript
  anyoneCanPay isNone isSingle)
open BtcLean.Serialize
open WitnessHash
open Core.Legacy (inputRecord inputRecords inputCount selectedInput inputSource)
open LegacyHash (clearSequence payMask)
open CoreSha (Service library)
open Core.Sha (Buffered)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs script tx dst off back row : Word}
  {base : Memory} {data : Word} {code : List UInt8} {body : TxBody} {i j k q : Nat}
  {method : UInt8} {bytes input head : List UInt8} {t u : State} {post : State → Prop} {x : TxIn}

/-- The output number follows the outpoint hash in both arms. -/
theorem numberStep (sg : Signing p sp fs script data tx dst code body i method base)
    (h : Flow sp fs base script tx j bytes off t)
    (arm : off = 364#64 ∧ back = 392#64 ∨ off = 681#64 ∧ back = 709#64)
    (at_ : t.regs 5 = readLE t.mem tx 8 + word (104 * q)) (found : body.inputs.val[q]? = some x)
    (room : bytes.length + 4 < 2 ^ 64)
    (next : ∀ v, v.regs 12 = t.regs 12 → readLE v.mem (sp + 16#64) 8 = readLE t.mem (sp + 16#64) 8 →
      Flow sp fs base script tx j (bytes ++ Codec.encode x.prevout.vout) back v →
      Served p (library p) post v) : Served p (library p) post t := by
  have now := sg.after h.point.mem
  have row := now.object.input q x found
  have user : (here + back).toNat < 2 ^ 47 := by rcases arm with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  exact h.copy sg.env (numberSite h.point now.env h.live now.locals arm at_
      (row.record.field 32 4 (by decide)).1)
    ((narrow _).trans row.vout) room user fun _ v r12 same change flow =>
      next v ((same 12 (by decide)).trans r12) (change.read (clearSpot sp 16#64 8 (by decide))) flow

/-- The outpoint hash is written from the record. -/
theorem hashBytes (sg : Signing p sp fs script data tx dst code body i method base)
    (h : Flow sp fs base script tx j bytes off t) (found : body.inputs.val[q]? = some x) :
    UserSpan p.readable (readLE t.mem tx 8 + word (104 * q)) (32#64 : Word).toNat ∧
    Clear (spots sp quiet) (readLE t.mem tx 8 + word (104 * q)) (32#64 : Word).toNat ∧
    (∀ tmp, Changes (spots sp [(16#64, 8)]) t.mem tmp →
      ShaReply.argument tmp (readLE t.mem tx 8 + word (104 * q)) 32#64 = x.prevout.txid.bytes) := by
  have row := (sg.after h.point.mem).object.input q x found
  have near := row.record.head 32 (by decide)
  exact ⟨near.1, near.2.clear (by decide), fun tmp keep =>
    (keep.argument (near.2.clear (by decide))).trans row.txid⟩

/-- One pass of the loop appends the record of its input. -/
theorem inputStep (sg : Signing p sp fs script data tx dst code body i method base)
    (all : anyoneCanPay method.toUInt32 = false)
    (h : Flow sp fs base script tx j bytes 640#64 t) (rows : t.regs 0 = readLE t.mem tx 8)
    (active : j < body.inputs.val.length) (room : bytes.length < 2 ^ 61)
    (next : ∀ v, Flow sp fs base script tx (j + 1)
        (bytes ++ inputRecord code body i method.toUInt32 j)
        (if j + 1 < body.inputs.val.length then 640#64 else 960#64) v →
      (j + 1 < body.inputs.val.length → v.regs 0 = readLE v.mem tx 8) →
      Served p (library p) post v) : Served p (library p) post t := by
  have found := List.getElem?_eq_getElem active
  generalize body.inputs.val[j] = x at found
  have now := sg.after h.point.mem
  have lead := now.object.header.head 8 (by decide)
  have many := sg.object.inputCount
  have valid := sg.valid
  have number : inputCount body method.toUInt32 = body.inputs.val.length := by
    simp [inputCount, all]
  have free : payMask method = 0 := by simp [payMask, all]
  have record : inputRecord code body i method.toUInt32 j = serializeLegacyInput code
      (clearSequence method) (j == i) (x.prevout, x.sequence) := by
    simp only [inputRecord, inputSource, selectedInput, all, Bool.false_eq_true, ↓reduceIte, found]
    rfl
  have width : x.prevout.txid.bytes.length = 32 := x.prevout.txid.property
  have four (y : UInt32) : (Codec.encode y).length = 4 := rfl
  have pair : Codec.encode x.prevout = x.prevout.txid.bytes ++ Codec.encode x.prevout.vout := rfl
  -- after a kept sequence the test is at the end of the loop
  have again (v : State) (flow : Flow sp fs base script tx (j + 1)
      (bytes ++ inputRecord code body i method.toUInt32 j) 947#64 v) :
      Served p (library p) post v := by
    have now := sg.after flow.point.mem
    obtain ⟨-, w, path, pt, mem, live⟩ := againSite flow.point now.env flow.live now.locals
      (by omega) (by omega)
    rw [number] at pt
    refine .code path ?_
    have flow := flow.on pt mem live
    by_cases more : j + 1 < body.inputs.val.length
    · rw [ite_eq_left more] at flow
      have now := sg.after flow.point.mem
      obtain ⟨-, z, path, pt, mem, live, r0⟩ := loopSite flow.point now.env flow.live now.locals
        free (now.object.header.head 8 (by decide)).1
      refine .code path (next z ?_ fun _ => mem ▸ r0)
      rw [ite_eq_left more]
      exact flow.on pt mem live
    · rw [ite_eq_right more] at flow
      exact next w (by rwa [ite_eq_right more]) fun yes => absurd yes more
  obtain ⟨near, away, value⟩ := hashBytes sg h found
  refine h.write (ts := [(16#64, 8)]) sg.env (hashSite h.point now.env h.live rows)
    (spotStore (r := (16#64, 8)) (by simp) (by decide) _ _) (by decide) (by decide)
    (value _ (spotStore (r := (16#64, 8)) (by simp) (by decide) _ _)) near away (by omega)
    (by decide) fun u v r5 same change quick flow => ?_
  have slot := (quick.read (clearSpot sp 16#64 8 (by decide))).trans
    (Scan.read_eight (m := t.mem) (a := sp + 16#64) (v := word (104 * j)))
  refine numberStep (q := j) sg flow (.inr ⟨rfl, rfl⟩) ?_ found
    (by rw [List.length_append]; omega) fun w _ slot1 flow => ?_
  · rw [same 5 (by decide), r5, lead.keep change (by decide)]
  have slot := slot1.trans slot
  have now := sg.after flow.point.mem
  obtain ⟨-, z, path, pt, mem, live⟩ := choiceSite flow.point now.env flow.live now.locals
    (by omega) (by omega)
  refine .code path ?_
  have flow := flow.on pt mem live
  rw [← mem] at slot
  have room2 : (bytes ++ x.prevout.txid.bytes ++ Codec.encode x.prevout.vout).length < 2 ^ 62 := by
    rw [List.length_append, List.length_append, width, four]
    omega
  by_cases mine : j = i
  · rw [ite_eq_left mine] at flow
    refine signedTail sg flow slot found room2 fun y flow => again y ?_
    rw [record, serializeLegacyInput, show (j == i) = true by simpa using mine]
    simpa only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      List.append_assoc, pair] using flow
  · rw [ite_eq_right mine] at flow
    have other : (j == i) = false := by simpa using mine
    refine otherTail sg flow slot found room2 (fun clear y flow => ?_) fun clear y flow =>
      again y ?_
    · have now := sg.after flow.point.mem
      obtain ⟨-, a, path, pt, mem, live, r0⟩ := zeroNext flow.point now.env flow.live now.locals
        (by omega) (by omega) (now.object.header.head 8 (by decide)).1
      rw [number] at pt r0
      refine .code path (next a ?_ fun more => mem ▸ r0 more)
      have flow := flow.on pt mem live
      rw [record, serializeLegacyInput, other, clear]
      simpa only [Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
        List.append_assoc, pair] using flow
    · rw [record, serializeLegacyInput, other, clear]
      simpa only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.append_assoc, pair]
        using flow

/-- The loop from any input writes all remaining records. -/
theorem inputLoop (sg : Signing p sp fs script data tx dst code body i method base)
    (all : anyoneCanPay method.toUInt32 = false) (room : head.length ≤ 100)
    (next : ∀ v, Flow sp fs base script tx body.inputs.val.length
        (head ++ inputRecords code body i method.toUInt32 body.inputs.val.length) 960#64 v →
      Served p (library p) post v)
    (h : Flow sp fs base script tx j (head ++ inputRecords code body i method.toUInt32 j) 640#64 t)
    (rows : t.regs 0 = readLE t.mem tx 8) (active : j < body.inputs.val.length) :
    Served p (library p) post t := by
  induction left : body.inputs.val.length - j using Nat.strongRecOn generalizing j t with
  | _ rem ih =>
  subst left
  have many := sg.object.inputCount
  have short := sg.obj.small
  have bound : (inputRecords code body i method.toUInt32 j).length ≤ 2 ^ 15 * (64 + 2 ^ 31) :=
    Core.Legacy.inputRecords_le.trans (Nat.mul_le_mul (by omega) (by omega))
  refine inputStep sg all h rows active (by rw [List.length_append]; omega) fun v flow r0 => ?_
  rw [List.append_assoc, ← Core.Legacy.inputRecords_succ] at flow
  by_cases more : j + 1 < body.inputs.val.length
  · rw [ite_eq_left more] at flow
    exact ih _ (by omega) flow (r0 more) more rfl
  · rw [ite_eq_right more] at flow
    obtain eq : j + 1 = body.inputs.val.length := by omega
    rw [eq] at flow
    exact next v flow

/-- With ANYONECANPAY only the signed input is written. -/
theorem inputAlone (sg : Signing p sp fs script data tx dst code body i method base)
    (one : anyoneCanPay method.toUInt32 = true) (room : head.length ≤ 100)
    (next : ∀ v, Flow sp fs base script tx 1
        (head ++ inputRecords code body i method.toUInt32 1) 960#64 v →
      Served p (library p) post v)
    (h : Flow sp fs base script tx 0 head 324#64 t) : Served p (library p) post t := by
  have active := sg.valid
  have found := List.getElem?_eq_getElem active
  generalize body.inputs.val[i] = x at found
  have now := sg.after h.point.mem
  have lead := now.object.header.head 8 (by decide)
  have number : inputCount body method.toUInt32 = 1 := by simp [inputCount, one]
  have mask : payMask method = 128 := by simp [payMask, one]
  have record : inputRecords code body i method.toUInt32 1 = serializeLegacyInput code
      (clearSequence method) true (x.prevout, x.sequence) := by
    simp only [inputRecords, List.range_one, List.flatMap_singleton, inputRecord, inputSource,
      selectedInput, one, ↓reduceIte, found]
    rfl
  have width : x.prevout.txid.bytes.length = 32 := x.prevout.txid.property
  have four (y : UInt32) : (Codec.encode y).length = 4 := rfl
  have pair : Codec.encode x.prevout = x.prevout.txid.bytes ++ Codec.encode x.prevout.vout := rfl
  obtain ⟨near, away, value⟩ := hashBytes sg h found
  refine h.write (ts := []) sg.env (aloneSite h.point now.env h.live now.locals mask lead.1)
    Changes.refl (by simp) (by simp) (value _ Changes.refl) near away (by omega)
    (by decide) fun u v regs same change quick flow => ?_
  refine numberStep (q := i) sg flow (.inl ⟨rfl, rfl⟩) ?_ found
    (by rw [List.length_append]; omega) fun w r12 _ flow => ?_
  · rw [same 5 (by decide), regs.1, lead.keep change (by decide)]
  have now := sg.after flow.point.mem
  obtain ⟨-, z, path, pc, top, tls, mem, live⟩ := aloneScript flow.point now.env flow.live
  have step : Changes (spots sp [(16#64, 8)]) w.mem z.mem := by
    rw [mem]
    exact spotStore (r := (16#64, 8)) (by simp) (by decide) _ _
  have slot : readLE z.mem (sp + 16#64) 8 = word (104 * i) := by
    rw [mem, Scan.read_eight, r12, same 12 (by decide), regs.2]
  refine .code path (signedTail (j := 0) sg ⟨⟨pc, top, fun _ _ => rfl, tls,
    path.direction.trans flow.point.direction,
    flow.point.mem.trans (StackBlock.spots_cover step (by decide))⟩, live,
    flow.data.changes step (clearSpot sp mainAt 104 (by decide))⟩ slot found ?_ fun y flow => ?_)
  · rw [List.length_append, List.length_append, width, four]
    omega
  have now := sg.after flow.point.mem
  obtain ⟨-, a, path, pt, mem, live⟩ := againSite flow.point now.env flow.live now.locals
    (by omega) (by omega)
  rw [number, ite_eq_right (by omega)] at pt
  refine .code path (next a ?_)
  have flow := flow.on pt mem live
  rw [record, serializeLegacyInput]
  simpa only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    List.append_assoc, pair] using flow

/-- From the first test the routine writes every effective input. -/
theorem inputVector (sg : Signing p sp fs script data tx dst code body i method base)
    (room : head.length ≤ 100)
    (next : ∀ v, Flow sp fs base script tx (inputCount body method.toUInt32) (head ++
        inputRecords code body i method.toUInt32 (inputCount body method.toUInt32)) 960#64 v →
      Served p (library p) post v)
    (h : Flow sp fs base script tx 0 head 324#64 t) : Served p (library p) post t := by
  cases one : anyoneCanPay method.toUInt32 with
  | true =>
    have number : inputCount body method.toUInt32 = 1 := by simp [inputCount, one]
    rw [number] at next
    exact inputAlone sg one room next h
  | false =>
    have number : inputCount body method.toUInt32 = body.inputs.val.length := by
      simp [inputCount, one]
    rw [number] at next
    have now := sg.after h.point.mem
    obtain ⟨-, u, path, pt, mem, live, r0⟩ := loopSite h.point now.env h.live now.locals
      (by simp [payMask, one]) (now.object.header.head 8 (by decide)).1
    refine .code path (inputLoop (j := 0) sg one room next ?_ (mem ▸ r0)
      (Nat.zero_lt_of_lt sg.valid))
    have flow := h.on pt mem live
    simpa [inputRecords] using flow

end BtcLean.Impl.ISA.X86.Eval.LegacyAny
