import BtcLean.Impl.ISA.X86.EvalLegacyModeBlank
import BtcLean.Impl.ISA.X86.EvalLegacyModeBlankNext
import BtcLean.Impl.ISA.X86.EvalLegacyOutputCall
import BtcLean.Impl.ISA.X86.LegacyHashInputs

/-!
  # The output vector of the x86-64 legacy signature hash

  NONE writes only the count zero. SINGLE writes blank outputs up to the
  signed position and then the real one. The other modes write every
  output of the transaction.

  Checked claims:
  * For any number of outputs the message grows by the reference records.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyAny

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script.Sighash (isNone isSingle blankOutput)
open BtcLean.Serialize
open WitnessHash
open Core.Legacy (outputCount outputRecord outputRecords outputValue)
open Core.Bip143 (scriptLength scriptData outputBytes)
open CoreSha (Service library)
open Core.Sha (Buffered)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs script tx dst off back row : Word}
  {base : Memory} {data : Word} {code : List UInt8} {body : TxBody} {i j n : Nat}
  {method : UInt8} {bytes head : List UInt8} {t u : State} {post : State → Prop}

/-- A state is given by its fields. -/
theorem start {m : Memory} {rs : List (Word × Nat)} {g : Nat → Word}
    (h : Point sp fs m rs g off t) : (⟨here + off, t.regs, t.flags, t.mem, fs⟩ : State) = t := by
  rw [← h.pc, ← h.tls]

/-- The live registers in the output loop. -/
structure Rows (sp tx : Word) (method : UInt8) (j n : Nat) (g : Nat → Word) : Prop where
  /-- The position. -/
  index : g 3 = word j
  /-- The distance of the record. -/
  dist : g 5 = word (40 * j)
  /-- The number of outputs that are written. -/
  count : g 12 = word n
  /-- The hash context. -/
  hash : g 13 = sp + mainAt
  /-- Whether the mode is SINGLE. -/
  flag : (g 14).truncate 8 = LegacyHash.singleFlag method
  /-- The transaction. -/
  tx : g 15 = tx

/-- These registers are callee-saved. -/
theorem Rows.saved {a b : Nat → Word} (h : Rows sp tx method j n a)
    (same : ∀ q ∈ saved, b q = a q) : Rows sp tx method j n b :=
  ⟨(same 3 (by decide)).trans h.index, (same 5 (by decide)).trans h.dist,
    (same 12 (by decide)).trans h.count, (same 13 (by decide)).trans h.hash,
    (same 14 (by decide)).symm ▸ h.flag, (same 15 (by decide)).trans h.tx⟩

/-- The state after the inputs, with the message so far. The script is no
longer needed. -/
structure Tail (sp fs : Word) (base : Memory) (tx : Word) (bytes : List UInt8) (off : Word)
    (t : State) : Prop where
  /-- Control and the changes since the loops started. -/
  point : Point sp fs base (spots sp hot) t.regs off t
  /-- The hash context. -/
  hash : t.regs 13 = sp + mainAt
  /-- The transaction. -/
  tx : t.regs 15 = tx
  /-- The message so far. -/
  data : Buffered t.mem (sp + mainAt) bytes

/-- The count of the effective outputs is written first. -/
theorem outputStart (sg : Signing p sp fs script data tx dst code body i method base)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (h : Flow sp fs base script tx j bytes 960#64 t) (room : bytes.length < 2 ^ 62)
    (next : ∀ v, Tail sp fs base tx (bytes ++ CompactSize.encode
        (UInt64.ofNat (outputCount body i method.toUInt32))) (LegacyHash.outputResume method) v →
      (¬isNone method.toUInt32 → v.regs 12 = word (outputCount body i method.toUInt32)) →
      Served p (library p) post v) : Served p (library p) post t := by
  have now := sg.after h.point.mem
  have ob := now.object
  obtain ⟨pt, live, data_⟩ := h
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, -, rfl, df, change⟩ := pt
  obtain ⟨-, u, path, pc, tls, mem1, top1, a15, a13, a7, a6, a12⟩ :=
    LegacyHash.modeOutputCount (f := f) (fs := seg) (method := method) (body := body) (i := i)
      now.env.text.1 now.env.text.2 live.tx top (congrArg _ now.locals.kind)
      (congrArg _ now.locals.index) (now.env.load 68#64 4 (by decide))
      (now.env.load 24#64 4 (by decide)) (ob.header.head 40 (by decide)).1 now.env.push
      (by decide) ob.outputGap ob.outputCount regular
  dsimp only at *
  have nine := CompactSize.encode_length_le
    (UInt64.ofNat (outputCount body i method.toUInt32))
  have user : (here + LegacyHash.outputResume method).toNat < 2 ^ 47 := by
    unfold LegacyHash.outputResume
    split <;> decide
  refine .code path (serveCount (g := u.regs) ⟨pc, tls, mem1, top1, a7.trans live.hash,
    fun _ _ => rfl⟩ (path.direction.trans df) now.env user a6 data_
    (input := CompactSize.encode (UInt64.ofNat (outputCount body i method.toUInt32))) rfl
    (by omega)
    fun v pt grown => ?_)
  refine next v ⟨⟨pt.pc, pt.top, fun _ _ => rfl, pt.tls, pt.direction,
    change.trans (StackBlock.spots_cover pt.mem (by decide))⟩, ?_, ?_, grown⟩ fun no => ?_
  · exact ((pt.kept 13 (by decide)).trans a13).trans live.hash
  · exact (pt.kept 15 (by decide)).trans a15
  · exact (pt.kept 12 (by decide)).trans (a12 no)

/-- The state of the output loop between two calls. -/
structure RowFlow (sp fs : Word) (base : Memory) (tx : Word) (method : UInt8) (j n : Nat)
    (bytes : List UInt8) (off : Word) (t : State) : Prop where
  /-- Control and the changes since the loops started. -/
  point : Point sp fs base (spots sp hot) t.regs off t
  /-- The live registers. -/
  rows : Rows sp tx method j n t.regs
  /-- The message so far. -/
  data : Buffered t.mem (sp + mainAt) bytes

/-- The loop state after a block without stores. -/
theorem RowFlow.next (h : RowFlow sp fs base tx method j n bytes off t) (active : j < n)
    (run : ∃ u, CheckedTrace p t u ∧ u.pc = (if j + 1 = n then here + 981 else here + 2061) ∧
      u.mem = t.mem ∧ u.fsBase = fs ∧ u.regs 4 = t.regs 4 ∧ u.regs 15 = t.regs 15 ∧
      u.regs 13 = t.regs 13 ∧ u.regs 12 = t.regs 12 ∧ u.regs 14 = t.regs 14 ∧
      u.regs 3 = word (j + 1) ∧ u.regs 5 = word (40 * (j + 1)))
    (last : j + 1 = n → ∀ v, Tail sp fs base tx bytes 981#64 v → Served p (library p) post v)
    (more : j + 1 < n → ∀ v, RowFlow sp fs base tx method (j + 1) n bytes 2061#64 v →
      Served p (library p) post v) : Served p (library p) post t := by
  obtain ⟨u, path, pc, mem, tls, r4, r15, r13, r12, r14, r3, r5⟩ := run
  obtain ⟨pt, rows, data_⟩ := h
  have top := r4.trans pt.top
  have df := path.direction.trans pt.direction
  have change : Changes (spots sp hot) base u.mem := mem ▸ pt.mem
  refine .code path ?_
  by_cases eq : j + 1 = n
  · rw [ite_eq_left eq] at pc
    exact last eq u ⟨⟨pc, top, fun _ _ => rfl, tls, df, change⟩, r13.trans rows.hash,
      r15.trans rows.tx, mem ▸ data_⟩
  · rw [ite_eq_right eq] at pc
    exact more (by omega) u ⟨⟨pc, top, fun _ _ => rfl, tls, df, change⟩,
      ⟨r3, r5, r12.trans rows.count, r13.trans rows.hash, r14.symm ▸ rows.flag,
        r15.trans rows.tx⟩, mem ▸ data_⟩

/-- The local blank output changes only its own slot. -/
theorem blank_changes (m : Memory) (sp : Word) :
    Changes (spots sp [(512#64, 40)]) m (LegacyHash.blankObject m sp) := by
  have one (o v : Word) (m : Memory) (fit : (o - 512#64).toNat + 8 ≤ 40) :
      Changes (spots sp [(512#64, 40)]) m (storeLE 8 m (sp + o) v) :=
    spotStore (r := (512#64, 40)) (by simp) fit _ _
  have tag (o v : Word) (m : Memory) (fit : (o - 512#64).toNat + 4 ≤ 40) :
      Changes (spots sp [(512#64, 40)]) m (storeLE 4 m (sp + o) v) :=
    spotStore (r := (512#64, 40)) (by simp) fit _ _
  exact (((((one 520 0 _ (by decide)).trans (one 528 0 _ (by decide))).trans
    (tag 548 0 _ (by decide))).trans (one 512 (-1) _ (by decide))).trans
    (one 532 0 _ (by decide))).trans (one 540 0 _ (by decide))

/-- The size field of the local blank output is zero. -/
theorem blank_size (m : Memory) (sp : Word) :
    readLE (LegacyHash.blankObject m sp) (sp + 548#64) 4 = 0 := by
  simp (disch := decide) only [LegacyHash.blankObject, BitVec.ofNat_eq_ofNat, StackReads.skip,
    StackReads.four]
  decide

/-- The serializer writes the local object as the blank output. -/
theorem blank_bytes (m : Memory) (sp : Word) :
    scriptLength (LegacyHash.blankObject m sp) (sp + 520#64) = 0 ∧
    scriptData (LegacyHash.blankObject m sp) (sp + 520#64) = sp + 520#64 ∧
    outputBytes (LegacyHash.blankObject m sp) (-1) (sp + 520#64) = Codec.encode blankOutput := by
  have at_ : sp + 520#64 + 28 = sp + 548#64 := by
    rw [BitVec.add_assoc]
    rfl
  have len : scriptLength (LegacyHash.blankObject m sp) (sp + 520#64) = 0 := by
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
theorem outputStep (sg : Signing p sp fs script data tx dst code body i method base)
    (h : RowFlow sp fs base tx method j n bytes 2061#64 t) (active : j < n)
    (count : n = outputCount body i method.toUInt32)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (room : bytes.length < 2 ^ 62)
    (last : j + 1 = n → ∀ v, Tail sp fs base tx
      (bytes ++ outputRecord body i method.toUInt32 j) 981#64 v → Served p (library p) post v)
    (more : j + 1 < n → ∀ v, RowFlow sp fs base tx method (j + 1) n
      (bytes ++ outputRecord body i method.toUInt32 j) 2061#64 v →
      Served p (library p) post v) : Served p (library p) post t := by
  have total := Core.Legacy.outputCount_valid regular
  have now := sg.after h.point.mem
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
  have limit : isSingle method.toUInt32 → j ≤ i := fun one => by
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
  obtain ⟨pt, rows, data_⟩ := h
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, -, rfl, df, change⟩ := pt
  obtain ⟨-, u, path1, pc1, mem1, regs1, tls1⟩ := LegacyHash.modeOutputChoice (f := f)
    (fs := seg) (method := method) (i := i) (j := j) now.env.text.1 now.env.text.2 top rows.flag
    (now.env.load 24#64 4 (by decide)) (congrArg _ now.locals.index) rows.index bound limit
  dsimp only at *
  obtain ⟨pc, r1, f1, m1, fs1⟩ := u
  dsimp only at *
  subst mem1 regs1 tls1
  have df1 : (⟨pc, r1, f1, m1, fs1⟩ : State).directionFlag = false := path1.direction.trans df
  refine .code path1 ?_
  rw [record] at last more wide
  by_cases blank : isSingle method.toUInt32 ∧ j < i
  · rw [ite_eq_left blank] at pc1
    subst pc1
    have same : outputValue i j method.toUInt32 x = blankOutput :=
      Core.Legacy.output_blank x blank.1 blank.2
    rw [same] at last more wide
    have own := now.env.store 0#64 552 (by decide)
    rw [BitVec.add_zero] at own
    obtain ⟨-, u, path, pc, tls, mem, r4, r7, r6, r2, r3, r5, r12, r13, r14, r15⟩ :=
      LegacyHash.blankOutputCall (f := f1) (fs := fs1) now.env.text.1 now.env.text.2 top own
        now.env.push (by decide)
    have temps := blank_changes m1 sp
    have total := change.trans (StackBlock.spots_cover (qs := hot) temps (by decide))
    obtain ⟨len, first, enc⟩ := blank_bytes m1 sp
    refine .code path (serveOutput (g := u.regs) ⟨pc, tls, mem, r4, r7.trans rows.hash,
      fun _ _ => rfl⟩ (path.direction.trans df1) (sg.env.within total (by decide)) (by decide)
      r6 r2 (data_.changes temps (clearSpot sp mainAt 104 (by decide))) enc
      (now.env.load 520#64 32 (by decide)) (clearSpot sp 520#64 32 (by decide)) len first
      (by decide) (now.env.load 520#64 0 (by decide)) (clearSpot sp 520#64 0 (by decide)) wide
      fun v pt grown => ?_)
    have flow : RowFlow sp fs1 base tx method j n (bytes ++ Codec.encode blankOutput) 2031#64 v :=
      ⟨⟨pt.pc, pt.top, fun _ _ => rfl, pt.tls, pt.direction,
        total.trans (StackBlock.spots_cover pt.mem (by decide))⟩,
        (Rows.saved (a := r1) rows (by simp [saved, *])).saved pt.kept, grown⟩
    refine flow.next active ?_ last more
    have env := (sg.after flow.point.mem).env
    have tag := (pt.mem.read (clearSpot sp 548#64 4 (by decide))).trans (blank_size m1 sp)
    obtain ⟨-, w, path, same⟩ := LegacyHash.blankNext (f := v.flags) (fs := fs1) env.text.1
      env.text.2 flow.point.top tag (env.load 548#64 4 (by decide)) flow.rows.index flow.rows.dist
      flow.rows.count active fit
    exact ⟨w, start flow.point ▸ path, same⟩
  · rw [ite_eq_right blank] at pc1
    subst pc1
    rw [Core.Legacy.output_original x blank] at last more wide
    obtain ⟨ptr, row⟩ := ob.output j x found
    have header := ob.header.field 24 8 (by decide)
    have inner := row.record.field 8 32 (by decide)
    obtain ⟨len, first⟩ := row.decode
    obtain ⟨-, u, path, pc, tls, mem, r4, r7, r6, r2, r3, r5, r12, r13, r14, r15⟩ :=
      LegacyHash.outputCall (f := f1) (fs := fs1) now.env.text.1 now.env.text.2 top rows.tx
        (congrArg (readLE m1 (tx + 24#64) 8 + ·) rows.dist) header.1
        (row.record.head 8 (by decide)).1 now.env.push (by decide)
    refine .code path (serveOutput (g := u.regs) ⟨pc, tls, mem, r4, r7.trans rows.hash,
      fun _ _ => rfl⟩ (path.direction.trans df1) now.env (by decide)
      r6 r2 data_ row.encode inner.1 (inner.2.clear (by decide)) len first
      (row.small.trans (by decide)) row.payload.1 (row.payload.2.clear (by decide)) wide
      fun v pt grown => ?_)
    have flow : RowFlow sp fs1 base tx method j n (bytes ++ Codec.encode x) 2089#64 v :=
      ⟨⟨pt.pc, pt.top, fun _ _ => rfl, pt.tls, pt.direction,
        change.trans (StackBlock.spots_cover pt.mem (by decide))⟩,
        (Rows.saved (a := r1) rows (by simp [saved, r15.trans rows.tx.symm, *])).saved pt.kept,
        grown⟩
    refine flow.next active ?_ last more
    have env := (sg.after flow.point.mem).env
    obtain ⟨-, w, path, same⟩ := LegacyHash.outputNext (f := v.flags) (fs := fs1) env.text.1
      env.text.2 flow.rows.index flow.rows.dist flow.rows.count active fit
    exact ⟨w, start flow.point ▸ path, same⟩

/-- The loop from any output writes all remaining records. -/
theorem outputLoop (sg : Signing p sp fs script data tx dst code body i method base)
    (count : n = outputCount body i method.toUInt32)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (room : head.length < 2 ^ 61)
    (next : ∀ v, Tail sp fs base tx (head ++ outputRecords body i method.toUInt32 n) 981#64 v →
      Served p (library p) post v)
    (h : RowFlow sp fs base tx method j n (head ++ outputRecords body i method.toUInt32 j)
      2061#64 t) (active : j < n) : Served p (library p) post t := by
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
theorem outputVector (sg : Signing p sp fs script data tx dst code body i method base)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (h : Flow sp fs base script tx j bytes 960#64 t) (room : bytes.length < 2 ^ 60)
    (next : ∀ v, Tail sp fs base tx (bytes ++
        (CompactSize.encode (UInt64.ofNat (outputCount body i method.toUInt32)) ++
          outputRecords body i method.toUInt32 (outputCount body i method.toUInt32))) 981#64 v →
      Served p (library p) post v) : Served p (library p) post t := by
  refine outputStart sg regular h (by omega) fun u tail held => ?_
  have total := Core.Legacy.outputCount_valid regular
  have many := sg.object.outputCount
  have nine := CompactSize.encode_length_le
    (UInt64.ofNat (outputCount body i method.toUInt32))
  rw [← List.append_assoc] at next
  generalize count : outputCount body i method.toUInt32 = n at *
  by_cases none : isNone method.toUInt32
  · have zero : n = 0 := by rw [← count, outputCount, ite_eq_left none]
    subst zero
    rw [LegacyHash.outputResume, ite_eq_left none] at tail
    exact next u (by simpa [outputRecords] using tail)
  rw [LegacyHash.outputResume, ite_eq_right none] at tail
  have r12 := held none
  have now := sg.after tail.point.mem
  obtain ⟨-, v, path1, pc1, mem1, regs1, tls1⟩ := LegacyHash.outputTest (f := u.flags) (fs := fs)
    now.env.text.1 now.env.text.2 r12 (by omega)
  rw [start tail.point] at path1
  have df1 := path1.direction.trans tail.point.direction
  refine .code path1 ?_
  by_cases empty : n = 0
  · subst empty
    rw [ite_eq_left rfl] at pc1
    refine next v ?_
    have done : Tail sp fs base tx (bytes ++ CompactSize.encode (UInt64.ofNat 0)) 981#64 v :=
      ⟨⟨pc1, regs1 ▸ tail.point.top, fun _ _ => rfl, tls1, df1, mem1 ▸ tail.point.mem⟩,
        regs1 ▸ tail.hash, regs1 ▸ tail.tx, mem1 ▸ tail.data⟩
    simpa [outputRecords] using done
  rw [ite_eq_right empty] at pc1
  have now := mem1.symm ▸ now
  obtain ⟨-, w, path2, pc2, mem2, tls2, top2, r15, r13, r12', r14, r3, r5⟩ :=
    LegacyHash.modeOutputStart (f := v.flags) (fs := fs) (r := v.regs) (method := method)
      now.env.text.1 now.env.text.2 (regs1 ▸ tail.point.top) (congrArg _ now.locals.kind)
      (now.env.load 68#64 4 (by decide))
  have eta : (⟨here + 1938, v.regs, v.flags, v.mem, fs⟩ : State) = v := by rw [← pc1, ← tls1]
  rw [eta] at path2
  refine .code path2 (outputLoop (j := 0) sg count.symm regular (by
    rw [List.length_append]; omega) next ⟨⟨pc2, top2, fun _ _ => rfl, tls2,
      path2.direction.trans df1, mem2 ▸ mem1 ▸ tail.point.mem⟩, ⟨r3, r5,
        r12'.trans (regs1 ▸ r12), r13.trans (regs1 ▸ tail.hash), r14,
        r15.trans (regs1 ▸ tail.tx)⟩, ?_⟩ (by omega))
  rw [mem2, mem1]
  simpa [outputRecords] using tail.data

end BtcLean.Impl.ISA.X86.Eval.LegacyAny
