import BtcLean.Impl.ISA.RV64.CoreLegacyTail

/-!
  # The output vector of the RV64 legacy signature hash

  NONE writes only the count zero. SINGLE writes blank outputs up to the
  signed position and then the real one. The other modes write every
  output of the transaction.

  Checked claims:
  * For any number of outputs the message grows by the reference records.
-/

namespace BtcLean.Impl.ISA.RV64.CoreLegacy

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (isNone isSingle blankOutput)
open BtcLean.Serialize
open Core.Legacy (outputCount outputRecord outputRecords outputValue)
open Core.Bip143 (scriptLength scriptData outputBytes)
open CoreSha (Service library)
open Core.Sha (Buffered)
open Eval.WitnessHash
open CoreSpend (first_access)

set_option maxRecDepth 65536

variable {p : Permissions} {sp cell guard script data tx gp tp off : Word} {base : Memory}
  {code : List UInt8} {ext : Bool} {body : TxBody} {i j n : Nat} {method : UInt8}
  {bytes head : List UInt8} {t : State} {post : State → Prop}

/-- A 64-bit field of the header can be loaded. -/
theorem Signing.lead (h : Signing p sp cell guard script data tx code ext body i method base)
    (o : Word) (fit : o.toNat + 8 ≤ 56) (part : o.toNat % 8 = 0) :
    DataAccess p.readable (tx + o) 8 :=
  CoreSpend.field_access h.object.header.1 h.txEven o 8 fit ⟨by decide, part⟩

/-- The count of the effective outputs is written first. -/
theorem outputStart (sg : Signing p sp cell guard script data tx code ext body i method base)
    (five : Foreign p sp coreRV64InverseFiveBase 8)
    (inverse : readLE base coreRV64InverseFiveBase 8 = 14757395258967641293)
    (h : Tail sp tx gp tp i base bytes 690 t) (room : bytes.length < 2 ^ 62)
    (next : ∀ v, Tail sp tx gp tp i base (bytes ++ CompactSize.encode
        (UInt64.ofNat (outputCount body i method.toUInt32)))
        (if isNone method.toUInt32 then 710 else 1126) v →
      (isNone method.toUInt32 = false → v.regs 18 = word (outputCount body i method.toUInt32)) →
      Served p (library p) post v) : Served p (library p) post t := by
  have now := sg.after h.mem
  have ob := now.object
  have few := ob.outputCount
  have many := ob.inputCount
  have valid := sg.valid
  obtain ⟨pc, r, m⟩ := t
  obtain rfl : pc = _ := h.pc
  cases none : isNone method.toUInt32 with
  | true =>
    obtain ⟨u, path, call, live, r11⟩ := countNone now.env h.live now.locals none
    have zero : outputCount body i method.toUInt32 = 0 := by simp [outputCount, none]
    rw [zero] at next
    exact .code path (h.count sg.env call live r11 (by omega) (by decide)
      fun v _ tail => next v (by rw [none]; exact tail)
        fun no => by rw [none] at no; cases no)
  | false =>
    have last {u : State} {c : Nat} (eq : outputCount body i method.toUInt32 = c)
        (call : Call .count sp u.regs m (sp + mainAt) 1126#64 u)
        (live : Rest sp tx gp tp i u.regs) (r11 : u.regs 11 = word c)
        (r18 : u.regs 18 = word c) : Served p (library p) post u :=
      h.count sg.env call live r11 (by omega) (by decide) fun v same tail =>
        next v (by rw [eq, none]; exact tail) fun _ =>
          (same 18 (by decide)).trans (r18.trans (by rw [eq]))
    cases single : isSingle method.toUInt32 with
    | true =>
      obtain ⟨u, path, call, live, r11, r18⟩ := countSingle now.env h.live now.locals single
        (by omega)
      exact .code path (last (by simp [outputCount, none, single]) call live r11 r18)
    | false =>
      obtain ⟨u, path, call, live, r11, r18⟩ := countAll now.env h.live now.locals none single
        (now.lead 24#64 (by decide) (by decide)) (now.lead 32#64 (by decide) (by decide))
        ob.outputGap few (first_access five.1 (by decide) 8 (by decide) (by decide))
        ((five.keep h.mem (by decide)).trans inverse)
      exact .code path (last (by simp [outputCount, none, single]) call live r11 r18)

/-- The state of the output loop at the start of a pass. -/
structure RowFlow (sp tx gp tp : Word) (i : Nat) (base : Memory) (method : UInt8) (j n : Nat)
    (bytes : List UInt8) (t : State) : Prop where
  /-- The start of the pass. -/
  site : ∃ off, PassAt method off ∧ t.pc = here + off
  /-- The live registers. -/
  rows : Rows sp tx gp tp i j n t.regs
  /-- The changes since the loops started. -/
  mem : Changes (spots sp hot) base t.mem
  /-- The message so far. -/
  data : Buffered t.mem (sp + mainAt) bytes

/-- The local blank output changes only its own slot. -/
theorem blank_changes (m : Memory) (sp : Word) :
    Changes (spots sp [(504#64, 40)]) m (blankObject m sp) := by
  have one (o v : Word) (m : Memory) (fit : (o - 504#64).toNat + 8 ≤ 40) :
      Changes (spots sp [(504#64, 40)]) m (storeLE 8 m (sp + o) v) :=
    spotStore (r := (504#64, 40)) (by simp) fit _ _
  have tag (o v : Word) (m : Memory) (fit : (o - 504#64).toNat + 4 ≤ 40) :
      Changes (spots sp [(504#64, 40)]) m (storeLE 4 m (sp + o) v) :=
    spotStore (r := (504#64, 40)) (by simp) fit _ _
  exact ((((one 512 0 _ (by decide)).trans (one 520 0 _ (by decide))).trans
    (one 528 0 _ (by decide))).trans ((tag 536 0 _ (by decide)).trans
    (tag 540 0 _ (by decide)))).trans (one 504 _ _ (by decide))

/-- The size field of the local blank output is zero. -/
theorem blank_size (m : Memory) (sp : Word) :
    readLE (blankObject m sp) (sp + 540#64) 4 = 0 := by
  unfold blankObject
  rw [X86.StackReads.skip _ _ (by decide), X86.StackReads.four]
  decide

/-- The serializer writes the local object as the blank output. -/
theorem blank_bytes (m : Memory) (sp : Word) :
    scriptLength (blankObject m sp) (sp + 512#64) = 0 ∧
    scriptData (blankObject m sp) (sp + 512#64) = sp + 512#64 ∧
    outputBytes (blankObject m sp) (-1) (sp + 512#64) = Codec.encode blankOutput := by
  have at_ : sp + 512#64 + 28 = sp + 540#64 := by
    rw [BitVec.add_assoc]
    rfl
  have len : scriptLength (blankObject m sp) (sp + 512#64) = 0 := by
    unfold scriptLength
    rw [at_, blank_size]
    rfl
  refine ⟨len, ?_, ?_⟩
  · unfold scriptData
    rw [at_, blank_size]
    rfl
  · unfold outputBytes
    rw [len]
    rfl

/-- One pass of the output loop appends the record of its position. -/
theorem outputStep (sg : Signing p sp cell guard script data tx code ext body i method base)
    (h : RowFlow sp tx gp tp i base method j n bytes t) (active : j < n)
    (count : n = outputCount body i method.toUInt32)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (room : bytes.length < 2 ^ 62)
    (last : j + 1 = n → ∀ v, Tail sp tx gp tp i base
      (bytes ++ outputRecord body i method.toUInt32 j) 710 v → Served p (library p) post v)
    (more : j + 1 < n → ∀ v, RowFlow sp tx gp tp i base method (j + 1) n
      (bytes ++ outputRecord body i method.toUInt32 j) v →
      Served p (library p) post v) : Served p (library p) post t := by
  have total := Core.Legacy.outputCount_valid regular
  have now := sg.after h.mem
  have ob := now.object
  have most := ob.outputCount
  have valid : j < body.outputs.val.length := by omega
  have found := List.getElem?_eq_getElem valid
  generalize body.outputs.val[j] = x at found
  have record : outputRecord body i method.toUInt32 j =
      Codec.encode (outputValue i j method.toUInt32 x) := by rw [outputRecord, found]
  have wide : bytes.length + (outputRecord body i method.toUInt32 j).length < 2 ^ 64 := by
    have := Core.Legacy.outputRecord_le (body := body) (i := i) (method := method.toUInt32)
      (n := j) (most := 2 ^ 31) fun y mem => by
        obtain ⟨k, at_⟩ := List.getElem?_of_mem mem
        obtain ⟨_, row⟩ := ob.output k y at_
        exact row.small.le
    omega
  have limit : isSingle method.toUInt32 = true → j ≤ i := fun one => by
    have : n = i + 1 := by
      rw [count, outputCount]
      split
      · rename_i none
        simp only [isNone, isSingle, beq_iff_eq] at none one
        rw [none] at one
        cases one
      · simp
    omega
  have bound : i ≤ 2 ^ 17 := by
    have := sg.valid
    have := ob.inputCount
    omega
  have fit : n ≤ 2 ^ 17 := by omega
  obtain ⟨⟨off, at_, site⟩, rows, change, data_⟩ := h
  obtain ⟨pc, r, m⟩ := t
  obtain rfl : pc = _ := site
  rw [record] at last more wide
  by_cases blank : isSingle method.toUInt32 ∧ j < i
  · have same : outputValue i j method.toUInt32 x = blankOutput :=
      Core.Legacy.output_blank x blank.1 blank.2
    rw [same] at last more wide
    obtain ⟨⟨pc1, r1, m1⟩, path1, rfl, rfl, rows1⟩ :=
      passBlank now.env rows now.locals at_ blank.1 (by omega) (by omega) (by omega)
    obtain ⟨u, path, call, rows, r11, r12⟩ := rowBlank now.env rows1
    have temps := blank_changes m1 sp
    have total := change.trans (StackBlock.spots_cover (qs := hot) temps (by decide))
    obtain ⟨len, first, enc⟩ := blank_bytes m1 sp
    have even := now.env.aligned
    refine .code path1 (.code path (serveOutput call (sg.env.within total (by decide)) (by decide)
      r11 r12 (data_.changes temps (clearSpot sp mainAt 104 (by decide))) enc
      (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (now.env.load 512#64 32 (by decide)) (clearSpot sp 512#64 32 (by decide)) len first
      (now.env.load 512#64 0 (by decide)) (clearSpot sp 512#64 0 (by decide)) wide
      fun v pt grown => ?_))
    have tail := Tail.served total rows.toRest pt grown
    have rows := rows.saved (b := v.regs) fun q mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact pt.top.trans rows.top.symm
      all_goals exact pt.kept _ (by decide)
    have env := (sg.after tail.mem).env
    have tag := (pt.mem.read (clearSpot sp 540#64 4 (by decide))).trans (blank_size m1 sp)
    obtain ⟨pc, r, m2⟩ := v
    obtain rfl : pc = _ := pt.pc
    obtain ⟨w, path, pc, mem, rows⟩ := blankNext env rows (by omega) (by omega) tag
    refine .code path ?_
    by_cases eq : j + 1 = n
    · rw [ite_eq_left eq.symm] at pc
      exact last eq w (tail.on pc mem rows.toRest)
    · rw [ite_eq_right (Ne.symm eq)] at pc
      exact more (by omega) w ⟨⟨_, .inr ⟨rfl, blank.1⟩, pc⟩, rows, mem ▸ tail.mem, mem ▸ grown⟩
  · rw [Core.Legacy.output_original x blank] at last more wide
    obtain ⟨ptr, row⟩ := ob.output j x found
    have inner := row.record.field 8 32 (by decide)
    obtain ⟨len, first⟩ := row.decode
    have rowEven : (readLE m (tx + 24#64) 8).toNat % 8 = 0 := now.outputsEven
    have even : (readLE m (tx + 24#64) 8 + word (40 * j)).toNat % 8 = 0 := by
      rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
      omega
    have even8 : (readLE m (tx + 24#64) 8 + word (40 * j) + 8#64).toNat % 8 = 0 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    obtain ⟨⟨pc1, r1, m1⟩, path1, rfl, rfl, rows1⟩ :=
      passReal now.env rows now.locals at_ fun one => by
        exact Nat.le_antisymm (limit one) (Nat.le_of_not_lt fun lt => blank ⟨one, lt⟩)
    obtain ⟨u, path, call, rows, r11, r12⟩ := rowReal now.env rows1 (by omega)
      (now.lead 24#64 (by decide) (by decide))
      (first_access row.record.1 even 8 (by decide) (by decide))
    refine .code path1 (.code path (serveOutput call now.env (by decide)
      r11 r12 data_ row.encode
      even8 inner.1 (inner.2.clear (by decide))
      len first row.payload.1 (row.payload.2.clear (by decide)) wide
      fun v pt grown => ?_))
    have tail := Tail.served change rows.toRest pt grown
    have rows := rows.saved (b := v.regs) fun q mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact pt.top.trans rows.top.symm
      all_goals exact pt.kept _ (by decide)
    have env := (sg.after tail.mem).env
    obtain ⟨pc, r, m2⟩ := v
    obtain rfl : pc = _ := pt.pc
    obtain ⟨w, path, pc, mem, regs⟩ := rowNext env rows (by omega) (by omega)
    refine .code path ?_
    by_cases eq : j + 1 = n
    · rw [ite_eq_left eq.symm] at pc
      exact last eq w (tail.on pc mem (regs ▸ rows.toRest))
    · rw [ite_eq_right (Ne.symm eq)] at pc
      exact more (by omega) w ⟨⟨_, .inl rfl, pc⟩, regs ▸ rows, mem ▸ tail.mem, mem ▸ grown⟩

/-- The loop from any output writes all remaining records. -/
theorem outputLoop (sg : Signing p sp cell guard script data tx code ext body i method base)
    (count : n = outputCount body i method.toUInt32)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (room : head.length < 2 ^ 61)
    (next : ∀ v, Tail sp tx gp tp i base (head ++ outputRecords body i method.toUInt32 n) 710 v →
      Served p (library p) post v)
    (h : RowFlow sp tx gp tp i base method j n (head ++ outputRecords body i method.toUInt32 j) t)
    (active : j < n) : Served p (library p) post t := by
  induction left : n - j using Nat.strongRecOn generalizing j t with
  | _ rem ih =>
  subst left
  have total := Core.Legacy.outputCount_valid regular
  have many := sg.object.outputCount
  have bound : (outputRecords body i method.toUInt32 j).length ≤ 2 ^ 17 * (64 + 2 ^ 31) := by
    refine (Core.Legacy.outputRecords_le (most := 2 ^ 31) fun y mem => ?_).trans
      (Nat.mul_le_mul (by omega) le_rfl)
    obtain ⟨k, at_⟩ := List.getElem?_of_mem mem
    obtain ⟨_, row⟩ := sg.object.output k y at_
    exact row.small.le
  refine outputStep sg h active count regular (by rw [List.length_append]; omega)
    (fun eq v tail => ?_) fun more v flow => ?_
  · rw [List.append_assoc, ← Core.Legacy.outputRecords_succ, eq] at tail
    exact next v tail
  · rw [List.append_assoc, ← Core.Legacy.outputRecords_succ] at flow
    exact ih _ (by omega) flow more rfl

/-- The whole output vector follows the inputs. -/
theorem outputVector (sg : Signing p sp cell guard script data tx code ext body i method base)
    (five : Foreign p sp coreRV64InverseFiveBase 8)
    (inverse : readLE base coreRV64InverseFiveBase 8 = 14757395258967641293)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (h : Tail sp tx gp tp i base bytes 690 t) (room : bytes.length < 2 ^ 60)
    (next : ∀ v, Tail sp tx gp tp i base (bytes ++
        (CompactSize.encode (UInt64.ofNat (outputCount body i method.toUInt32)) ++
          outputRecords body i method.toUInt32 (outputCount body i method.toUInt32))) 710 v →
      Served p (library p) post v) : Served p (library p) post t := by
  refine outputStart sg five inverse h (by omega) fun u tail held => ?_
  have total := Core.Legacy.outputCount_valid regular
  have many := sg.object.outputCount
  have nine := CompactSize.encode_length_le
    (UInt64.ofNat (outputCount body i method.toUInt32))
  rw [← List.append_assoc] at next
  generalize count : outputCount body i method.toUInt32 = n at *
  cases none : isNone method.toUInt32 with
  | true =>
    have zero : n = 0 := by rw [← count, outputCount, ite_eq_left none]
    subst zero
    rw [none] at tail
    exact next u (by simpa [outputRecords] using tail)
  | false =>
    have r18 := held none
    rw [none] at tail
    have now := sg.after tail.mem
    obtain ⟨pc, r, m⟩ := u
    obtain rfl : pc = _ := tail.pc
    by_cases empty : n = 0
    · subst empty
      obtain ⟨w, path, pc, mem, regs⟩ := rowsNone now.env r18
      exact .code path (next w (by
        simpa [outputRecords] using tail.on pc mem (regs ▸ tail.live)))
    · obtain ⟨w, path, pc, mem, rows⟩ := rowsStart now.env tail.live r18 (by omega) (by omega)
      refine .code path (outputLoop (j := 0) sg count.symm regular (by
        rw [List.length_append]; omega) next ⟨⟨_, .inl rfl, pc⟩, rows, mem ▸ tail.mem, ?_⟩
        (by omega))
      rw [mem]
      simpa [outputRecords] using tail.data

end BtcLean.Impl.ISA.RV64.CoreLegacy
