import BtcLean.Impl.ISA.RV64.TaprootHashes

/-!
  # The spend type and the signed input in the btcd BIP341 message on RV64

  The function computes the spend type from the options. With ANYONECANPAY it
  then writes the outpoint, the spent output and the sequence of the signed
  input. Otherwise it writes the index.

  Checked claims:
  * The message holds the data of the input that the reference commits to.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Script.Sighash.Taproot (anyoneCanPay isNone isSingle)
open BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g o q link : Word}
  {depth e fee cost size i most : Nat} {I : Word → Prop} {start : Memory} {msg : List UInt8}
  {s : State} {post : State → Prop} {v : Args} {kind : UInt8} {outs : List TxOut}
  {annex : Option (List UInt8)} {ext : Option ScriptPathExtension}

/-- The frame with the offset of the index in a table, the record of the signed
input and the pointer to the annex hash. -/
abbrev located (link q o : Word) (v : Args) (kind : UInt8) (i : Nat) (start : Memory) : Fields :=
  (168, 8, readLE start (q + 8) 8) :: (104, 8, row start v i) :: (80, 8, word (8 * i)) ::
    flagged link q o v kind

local notation "At" => Stage p H sp g depth I start o
local notation "fields" => located link q o v kind i start

/-- The function finds the record of the signed input and passes the spend
type. -/
private theorem spend (h : At (here + 596) (flagged link q o v kind) cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u =>
      At btcdRV64BufferWriteByteTrampolineBase fields cost size msg u ∧
        u.regs 1 = here + 650 ∧ u.regs 10 = o ∧
        (u.regs 11).truncate 8 = (spendType annex ext).toBitVec := by
  refine from_pc h.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have txAt : readLE s.mem (sp + 216) 8 = v.tx := h.know (216, 8, _) (by field_mem)
  have indexAt : readLE s.mem (sp + 224) 8 = v.index := h.know (224, 8, _) (by field_mem)
  have count := env.header 16 8 (by decide) (.inr rfl) rfl
  have table := env.header 8 8 (by decide) (.inr rfl) rfl
  have num := env.inputs.number
  have lt := env.inputs.index.2
  rv_window text ex
  simp only [h.stack, txAt, indexAt]
  rw [show readLE s.mem (v.tx + 16) 8 = _ from h.seat.locals.frame.read count.2]
  refine ⟨h.get (by decide), count.1, h.get (by decide), ?_⟩
  have total : (readLE start (v.tx + 16) 8).toNat = TxRead.count start (v.tx + 8) := by
    rw [TxRead.count, BitVec.add_assoc]
    rfl
  rw [ite_eq_right (by rw [decide_eq_true_iff, total, num.1]; omega)]
  rv_window text ex
  simp only [h.stack]
  rw [show readLE s.mem (v.tx + 8) 8 = _ from h.seat.locals.frame.read table.2]
  have shift : v.index <<< 3 = word (8 * i) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, num.1, word, BitVec.toNat_ofNat]
    simp only [Nat.shiftLeft_eq]
    omega
  rw [shift]
  refine ⟨table.1, keep h.seat env.code 80 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun q0 seat text => ?_⟩
  rv_window text ex
  have frame := seat.locals.frame
  have object : readLE q0 (sp + 88) 8 = q := seat.locals.holds (88, 8, _) (by field_mem)
  have options := env.inputs.options
  have entry := field (env.inputs.tx.ins) env.inputs.lined.ins (8 * i) 8
    (by omega) (.inr rfl) (by omega)
  have found : readLE q0 (readLE start (v.tx + 8) 8 + word (8 * i)) 8 = row start v i :=
    frame.read entry.2
  have bytes : Span (fun x => p.readable x ∧ I x) q 1 := by
    simpa using options.object.field 0 1 (by decide)
  have flag : readLE q0 q 1 = readLE start q 1 := frame.read (bytes.mono fun _ h => h.2)
  simp only [h.stack, object, found, flag]
  refine ⟨load seat (by decide), ⟨Nat.mod_one _, bytes.mono fun _ h => h.1⟩, entry.1,
    keep seat env.code 104 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun q1 seat text => ?_⟩
  rv_window text ex
  have pointer := field options.object options.aligned 8 8 (by decide) (.inr rfl) rfl
  rw [show readLE q1 (q + 8) 8 = _ from seat.locals.frame.read pointer.2]
  simp only [h.stack]
  refine ⟨pointer.1, keep seat env.code 168 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun q2 seat text => ?_⟩
  rv_window text ex
  have cell : readLE q2 (sp + 184) 8 = o := seat.locals.holds (184, 8, _) (by field_mem)
  have one : readLE start q 1 = if ext.isSome then 1 else 0 := by
    have byte : readLE start q 1 = (start q).zeroExtend 64 := by simp [readLE]
    rw [byte, options.flag]
    split <;> rfl
  rcases annex with _ | a
  · rw [ite_eq_left (beq_iff_eq.mpr (options.plain rfl))]
    rv_window text ex
    simp only [h.stack, cell]
    refine ⟨load seat (by decide), _, .refl,
      ⟨by dsimp only; decide, h.stack, h.thread, seat, h.short⟩, rfl, rfl, ?_⟩
    change BitVec.truncate 8 (readLE start q 1 <<< 1) = _
    rw [one]
    cases ext <;> rfl
  rw [ite_eq_right fun same => (options.annexed a rfl).1 (beq_iff_eq.mp same)]
  rv_window text ex
  simp only [h.stack, cell]
  refine ⟨load seat (by decide), _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, seat, h.short⟩, rfl, rfl, ?_⟩
  change BitVec.truncate 8 (readLE start q 1 <<< 1 + 1) = _
  rw [one]
  cases ext <;> rfl

/-- With ANYONECANPAY the function passes the outpoint, and otherwise it goes
to the index. -/
private theorem choose (h : At (here + 650) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 10 = 0) :
    CheckedArrives p s fun u =>
      At (if anyoneCanPay kind then here + 662 else here + 900) fields cost size msg u := by
  refine from_pc h.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have bit : readLE s.mem (sp + 76) 4 = if anyoneCanPay kind then 128 else 0 :=
    h.know (76, 4, _) (by field_mem)
  rv_window text ex
  simp only [none, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rv_window text ex
  simp only [h.stack, bit]
  refine ⟨h.get (by decide), _, .refl, h.goto ⟨?_, h.stack, h.thread⟩ rfl⟩
  dsimp only
  split <;> rfl

/-- The function passes the outpoint of the signed input. -/
private theorem passOutpoint (h : At (here + 662) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u =>
      At btcdRV64WriteOutPointBase fields cost size msg u ∧ u.regs 1 = here + 686 ∧
        Stage.Wire u o (row start v i) := by
  refine from_pc h.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have cell : readLE s.mem (sp + 184) 8 = o := h.know (184, 8, _) (by field_mem)
  have rowAt : readLE s.mem (sp + 104) 8 = row start v i := h.know (104, 8, _) (by field_mem)
  have record : Span (fun x => p.readable x ∧ I x) (row start v i) 96 :=
    env.inputs.tx.input i env.inputs.index.2
  have bytes : Span (fun x => p.readable x ∧ I x) (row start v i) 1 := by
    simpa using record.field 0 1 (by decide)
  rv_window text ex
  simp only [h.stack, cell, rowAt]
  exact ⟨h.get (by decide), ⟨Nat.mod_one _, bytes.mono fun _ h => h.1⟩, h.get (by decide), _,
    .refl, h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The function finds the spent output in the table and passes it. -/
private theorem passSpent (h : At (here + 686) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 10 = 0)
    (any : anyoneCanPay kind = true) :
    CheckedArrives p s fun u =>
      At btcdRV64WriteTxOutBase fields cost size msg u ∧ u.regs 1 = here + 790 ∧
        Stage.Wire u o (readLE start (slot v i) 8) := by
  refine from_pc h.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have cell : readLE s.mem (sp + 184) 8 = o := h.know (184, 8, _) (by field_mem)
  have indexAt : readLE s.mem (sp + 224) 8 = v.index := h.know (224, 8, _) (by field_mem)
  have countAt : readLE s.mem (sp + 240) 8 = v.count := h.know (240, 8, _) (by field_mem)
  have prevsAt : readLE s.mem (sp + 232) 8 = v.prevs := h.know (232, 8, _) (by field_mem)
  have offset : readLE s.mem (sp + 80) 8 = word (8 * i) := h.know (80, 8, _) (by field_mem)
  obtain ⟨inside, few, align, span, full, -⟩ := env.inputs.prev any
  rv_window text ex
  simp only [none, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rv_window text ex
  simp only [h.stack, indexAt, countAt]
  rw [ite_eq_right fun late => absurd ((env.inputs.below few).mpr inside)
    (Int.not_lt.mpr (of_decide_eq_true late))]
  refine ⟨h.get (by decide), h.get (by decide), ?_⟩
  rv_window text ex
  have entry := span.mono fun _ h => h.2
  simp only [h.stack, offset, prevsAt]
  rw [show readLE s.mem (v.prevs + word (8 * i)) 8 = readLE start (slot v i) 8 from
    h.seat.locals.frame.read entry]
  refine ⟨h.get (by decide), h.get (by decide), ⟨align, span.mono fun _ h => h.1⟩, ?_⟩
  rw [ite_eq_left (bne_iff_ne.mpr full)]
  rv_window text ex
  simp only [h.stack, cell]
  exact ⟨h.get (by decide), _, .refl, h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩

/-- The function stores the sequence and passes it to binary.Write. -/
private theorem passSequence (h : At (here + 790) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 10 = 0) :
    CheckedArrives p s fun u =>
      At btcdRV64BinaryWriteTrampolineBase
        ((64, 4, readLE start (row start v i + 88) 4 &&& 0xffffffff) :: fields) cost size msg u ∧
        u.regs 1 = here + 842 ∧ u.regs 10 = btcdRV64WriterITabBase ∧ u.regs 11 = o ∧
        (u.regs 12 = btcdRV64LittleEndianITabBase ∧ u.regs 13 = btcdRV64ZeroBase) ∧
        u.regs 14 = btcdRV64Uint32TypeBase ∧ u.regs 15 = sp + word 64 := by
  refine from_pc h.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have rowAt : readLE s.mem (sp + 104) 8 = row start v i := h.know (104, 8, _) (by field_mem)
  have record := field (env.inputs.tx.input i env.inputs.index.2)
    (env.inputs.lined.input i env.inputs.index.2) 88 4 (by decide) (.inl rfl) rfl
  change DataAccess p.readable (row start v i + 88) 4 ∧ Span I (row start v i + 88) 4 at record
  rv_window text ex
  simp only [none, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rv_window text ex
  simp only [h.stack, rowAt]
  rw [show readLE s.mem (row start v i + 88) 4 = _ from h.seat.locals.frame.read record.2]
  refine ⟨h.get (by decide), record.1, keep h.seat env.code 64 4 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun q => (slot_four _ _ _).trans rfl) fun q0 seat text => ?_⟩
  rv_window text ex
  have cell : readLE q0 (sp + 184) 8 = o := seat.locals.holds (184, 8, _) (by field_mem)
  simp only [h.stack, cell]
  exact ⟨load seat (by decide), _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, seat, h.short⟩, rfl, rfl, rfl,
    ⟨rfl, rfl⟩, rfl, rfl⟩

/-- The function stores the index and passes it to binary.Write. -/
private theorem passIndex (h : At (here + 900) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u =>
      At btcdRV64BinaryWriteTrampolineBase ((60, 4, v.index &&& 0xffffffff) :: fields) cost size
        msg u ∧
        u.regs 1 = here + 944 ∧ u.regs 10 = btcdRV64WriterITabBase ∧ u.regs 11 = o ∧
        (u.regs 12 = btcdRV64LittleEndianITabBase ∧ u.regs 13 = btcdRV64ZeroBase) ∧
        u.regs 14 = btcdRV64Uint32TypeBase ∧ u.regs 15 = sp + word 60 := by
  refine from_pc h.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have indexAt : readLE s.mem (sp + 224) 8 = v.index := h.know (224, 8, _) (by field_mem)
  rv_window text ex
  simp only [h.stack, indexAt]
  refine ⟨h.get (by decide), keep h.seat env.code 60 4 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun q => (slot_four _ _ _).trans rfl) fun q0 seat text => ?_⟩
  rv_window text ex
  have cell : readLE q0 (sp + 184) 8 = o := seat.locals.holds (184, 8, _) (by field_mem)
  simp only [h.stack, cell]
  exact ⟨load seat (by decide), _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, seat, h.short⟩, rfl, rfl, rfl,
    ⟨rfl, rfl⟩, rfl, rfl⟩

/-- Both routes continue at the annex when binary.Write returns no error. -/
private theorem joinInput {a : Word} (h : At a fields cost size msg s)
    (at_ : a = here + 842 ∨ a = here + 944)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 10 = 0) :
    CheckedArrives p s fun u => At (here + 948) fields cost size msg u := by
  refine from_pc h.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  rcases at_ with rfl | rfl
  all_goals
    rv_window text ex
    simp only [none, BEq.rfl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, .refl, h.goto ⟨rfl, h.stack, h.thread⟩ rfl⟩

private theorem word_low (a : Word) (m : Memory) : (readLE m a 4 &&& 0xffffffff).truncate 32 =
    (UInt32.ofBitVec ((readLE m a 4).truncate 32)).toBitVec := by
  change BitVec.truncate 32 (readLE m a 4 &&& 0xffffffff) = BitVec.truncate 32 (readLE m a 4)
  bv_decide

/-- The message holds the spend type and the data of the signed input. The
bound `extra` leaves room for the locking script of the spent output. -/
theorem Stage.signed (h : At (here + 596) (flagged link q o v kind) cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) {extra : Nat}
    (small : size + 90 + extra ≤ most) (room : cost + 4 * fee ≤ H.room start)
    (script : anyoneCanPay kind = true →
      (Codec.encode (TxRead.output start (readLE start (slot v i) 8))).length ≤ 20 + extra)
    (next : ∀ t, At (here + 948) fields (cost + 4 * fee) (size + 90 + extra)
      (msg ++ [spendType annex ext] ++ inputPart start v kind i) t → Served p lib post t) :
    Served p lib post s := by
  refine .block (spend h env) fun t ⟨ht, t1, t10, t11⟩ => ?_
  refine ht.byte env t1 (by decide) t10 t11 (of_decide_eq_true rfl) (by omega) (by omega)
    fun t none ht => ?_
  refine .block (choose ht env none) fun t ht => ?_
  unfold inputPart at next
  by_cases any : anyoneCanPay kind = true
  · rw [ite_eq_left any] at ht next
    have script := script any
    obtain ⟨-, -, -, -, -, align, span, lock, -, -, full⟩ := env.inputs.prev any
    refine .block (passOutpoint ht env) fun t ⟨ht, t1, args⟩ => ?_
    have record : Span (fun x => p.readable x ∧ I x) (row start v i) 96 :=
      env.inputs.tx.input i env.inputs.index.2
    refine ht.outpoint env t1 (by decide) args (env.inputs.lined.input i env.inputs.index.2)
      (by simpa using record.field 0 36 (by decide)) (of_decide_eq_true rfl) (by omega) (by omega)
      fun t none ht => ?_
    refine .block (passSpent ht env none any) fun t ⟨ht, t1, args⟩ => ?_
    refine ht.output env t1 (by decide) args align span lock full (of_decide_eq_true rfl) (by omega)
      (by omega) fun t none ht => ?_
    refine .block (passSequence ht env none) fun t ⟨ht, t1, t10, t11, t12, t14, t15⟩ => ?_
    refine ht.number env t1 (by decide) t10 t11 t12 (.inl t14) t15 (word_low _ _)
      (of_decide_eq_true rfl) (by decide) (by omega) (by omega) fun t none ht => ?_
    refine .block (joinInput ht (.inl rfl) env none) fun t ht => next t ?_
    rw [← List.append_assoc, ← List.append_assoc, SerializerWord.read32 (m := start)
      (src := row start v i + 88) rfl]
    exact ht.relax (fun _ => id) (by omega) (by omega)
  rw [ite_eq_right any] at ht next
  have index : (v.index &&& 0xffffffff).truncate 32 = (UInt32.ofNat i).toBitVec := by
    rw [env.inputs.index.1]
    change BitVec.truncate 32 (word i &&& 0xffffffff) = BitVec.ofNat 32 i
    trans BitVec.truncate 32 (word i)
    · bv_decide
    exact BitVec.setWidth_ofNat_of_le (by decide) i
  refine .block (passIndex ht env) fun t ⟨ht, t1, t10, t11, t12, t14, t15⟩ => ?_
  refine ht.number env t1 (by decide) t10 t11 t12 (.inl t14) t15 index
    (of_decide_eq_true rfl) (by decide) (by omega) (by omega) fun t none ht => ?_
  refine .block (joinInput ht (.inr rfl) env none) fun t ht => next t ?_
  exact ht.relax (fun _ => id) (by omega) (by omega)

end BtcLean.Impl.ISA.RV64.Taproot
