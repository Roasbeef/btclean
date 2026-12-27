import BtcLean.Impl.ISA.X86.TaprootHashes

/-!
  # The spend type and the signed input in the btcd BIP341 message on x86-64

  The function computes the spend type from the options. With ANYONECANPAY it
  then writes the outpoint, the spent output and the sequence of the signed
  input. Otherwise it writes the index.

  Checked claims:
  * The message holds the data of the input that the reference commits to.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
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

/-- The frame with the record of the signed input and the pointer to the annex
hash. -/
abbrev located (link q o : Word) (v : Args) (kind : UInt8) (i : Nat) (start : Memory) : Fields :=
  (72, 8, readLE start (q + 8) 8) :: (104, 8, row start v i) :: flagged link q o v kind

local notation "At" => Stage p H sp g depth I start o
local notation "Ask" => fun (f back : Word) => At (Calls f back sp g)
local notation "fields" => located link q o v kind i start

/-- The function finds the record of the signed input and passes the spend
type. -/
private theorem spend (h : At (Runs (here + 855) sp g) (flagged link q o v kind) cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u =>
      Ask btcdAMD64BufferWriteByteBase (here + 948) fields cost size msg u ∧ u.regs 0 = o ∧
        (u.regs 3).truncate 8 = (spendType annex ext).toBitVec := by
  refine from_pc h.run.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  have run := h.run
  dsimp only at text ex
  have txAt : readLE s.mem (sp + 232) 8 = v.tx := h.know (232, 8, _) (by field_mem)
  have indexAt : readLE s.mem (sp + 240) 8 = v.index := h.know (240, 8, _) (by field_mem)
  have object : readLE s.mem (sp + 88) 8 = q := h.know (88, 8, _) (by field_mem)
  have count := env.header 16 8 (by decide)
  have table := env.header 8 8 (by decide)
  have num := env.inputs.number
  have lt := env.inputs.index.2
  have total : (readLE start (v.tx + 16) 8).toNat = TxRead.count start (v.tx + 8) := by
    rw [TxRead.count, BitVec.add_assoc]
    rfl
  x86_block text
  simp only [zeroAdd, run.stack, txAt, indexAt]
  rw [show readLE s.mem (v.tx + 16) 8 = _ from h.seat.locals.frame.read count.2]
  refine ⟨h.get env.user (by decide), count.1, h.get env.user (by decide), ?_⟩
  rw [ite_eq_right (by rw [Bool.not_eq_true', decide_eq_false_iff_not, total, num.1]; omega)]
  x86_block text
  simp only [zeroAdd, addZero, run.stack, object]
  rw [show readLE s.mem (v.tx + 8) 8 = _ from h.seat.locals.frame.read table.2]
  have shift : v.index <<< 3 = word (8 * i) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, num.1, word, BitVec.toNat_ofNat]
    simp only [Nat.shiftLeft_eq]
    omega
  rw [shift]
  have options := env.inputs.options
  have entry := field env.user env.inputs.tx.ins (8 * i) 8 (by omega)
  have found : readLE s.mem (readLE start (v.tx + 8) 8 + word (8 * i)) 8 = row start v i :=
    h.seat.locals.frame.read entry.2
  have bytes : Span (fun x => p.readable x ∧ I x) q 1 := by
    simpa using options.object.field 0 1 (by decide)
  have one : readLE start q 1 = if ext.isSome then 1 else 0 := by
    have byte : readLE start q 1 = (start q).zeroExtend 64 := by simp [readLE]
    rw [byte, options.flag]
    split <;> rfl
  have flag : readLE s.mem q 1 = if ext.isSome then 1 else 0 :=
    (h.seat.locals.frame.read (bytes.mono fun _ h => h.2)).trans one
  simp only [found, flag]
  refine ⟨table.1, h.get env.user (by decide), env.user.read (bytes.mono fun _ h => h.1), entry.1,
    keep env.user h.seat env.code 104 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun q0 seat text => ?_⟩
  have pointer := field env.user options.object 8 8 (by decide)
  x86_block text
  simp only [zeroAdd, run.stack]
  rw [show readLE q0 (q + 8) 8 = _ from seat.locals.frame.read pointer.2]
  refine ⟨pointer.1, keep env.user seat env.code 72 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun q1 seat text => ?_⟩
  have cell : readLE q1 (sp + 168) 8 = o := seat.locals.holds (168, 8, _) (by field_mem)
  x86_block text
  rcases annex with _ | a
  · rw [ite_eq_left (beq_iff_eq.mpr (options.plain rfl))]
    x86_block text
    simp only [zeroAdd, run.stack, cell]
    refine ⟨load env.user seat (by decide), below env.user seat.locals.frame env.push,
      by dsimp only; decide, _, .refl, asks seat env.push h.short (enters% run) (by decide), rfl,
        ?_⟩
    cases ext <;> rfl
  rw [ite_eq_right fun same => (options.annexed a rfl).1 (beq_iff_eq.mp same)]
  x86_block text
  simp only [zeroAdd, run.stack, cell]
  refine ⟨load env.user seat (by decide), below env.user seat.locals.frame env.push,
    by dsimp only; decide, _, .refl, asks seat env.push h.short (enters% run) (by decide), rfl, ?_⟩
  cases ext <;> rfl

/-- With ANYONECANPAY the function passes the outpoint, and otherwise it goes
to the index. -/
private theorem choose (h : At (Runs (here + 948) sp g) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 0 = 0) :
    CheckedArrives p s fun u =>
      At (Runs (if anyoneCanPay kind then here + 969 else here + 1305) sp g) fields cost size msg
        u := by
  refine from_pc h.run.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  have run := h.run
  dsimp only at text ex
  have bit : readLE s.mem (sp + 68) 4 = if anyoneCanPay kind then 128 else 0 :=
    h.know (68, 4, _) (by field_mem)
  x86_block text
  simp only [none, BEq.rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_block text
  simp only [zeroAdd, run.stack, bit]
  refine ⟨h.get env.user (by decide), ?_, _, .refl,
    h.goto (run.next ?_ ⟨rfl, rfl, rfl, rfl⟩) rfl⟩ <;>
  · dsimp only
    split <;> decide

/-- The function passes the outpoint of the signed input. -/
private theorem passOutpoint (h : At (Runs (here + 969) sp g) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u =>
      Ask btcdAMD64WriteOutPointBase (here + 1000) fields cost size msg u ∧
        Stage.Wire u o (row start v i) := by
  refine from_pc h.run.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  have run := h.run
  dsimp only at text ex
  have cell : readLE s.mem (sp + 168) 8 = o := h.know (168, 8, _) (by field_mem)
  have rowAt : readLE s.mem (sp + 104) 8 = row start v i := h.know (104, 8, _) (by field_mem)
  have record : Span (fun x => p.readable x ∧ I x) (row start v i) 96 :=
    env.inputs.tx.input i env.inputs.index.2
  have bytes : Span (fun x => p.readable x ∧ I x) (row start v i) 1 := by
    simpa using record.field 0 1 (by decide)
  x86_block text
  simp only [zeroAdd, addZero, run.stack, cell, rowAt]
  exact ⟨h.get env.user (by decide), env.user.read (bytes.mono fun _ h => h.1),
    h.get env.user (by decide), below env.user h.seat.locals.frame env.push,
    by dsimp only; decide, _, .refl, asks h.seat env.push h.short (enters% run) (by decide),
    by change here + _ = _; decide, rfl, rfl, rfl, rfl⟩

/-- The function finds the spent output in the table and passes it. -/
private theorem passSpent (h : At (Runs (here + 1000) sp g) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 0 = 0)
    (any : anyoneCanPay kind = true) :
    CheckedArrives p s fun u =>
      Ask btcdAMD64WriteTxOutBase (here + 1157) fields cost size msg u ∧
        Stage.Wire u o (readLE start (slot v i) 8) := by
  refine from_pc h.run.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  have run := h.run
  dsimp only at text ex
  have cell : readLE s.mem (sp + 168) 8 = o := h.know (168, 8, _) (by field_mem)
  have indexAt : readLE s.mem (sp + 240) 8 = v.index := h.know (240, 8, _) (by field_mem)
  have countAt : readLE s.mem (sp + 256) 8 = v.count := h.know (256, 8, _) (by field_mem)
  have prevsAt : readLE s.mem (sp + 248) 8 = v.prevs := h.know (248, 8, _) (by field_mem)
  obtain ⟨inside, few, align, span, full, -⟩ := env.inputs.prev any
  have num := env.inputs.number
  have shift : v.index <<< 3 = word (8 * i) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, num.1, word, BitVec.toNat_ofNat]
    simp only [Nat.shiftLeft_eq]
    omega
  x86_block text
  simp only [none, BEq.rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_block text
  simp only [zeroAdd, run.stack, indexAt, countAt]
  refine ⟨h.get env.user (by decide), h.get env.user (by decide), ?_⟩
  rw [ite_eq_right fun late => absurd ((env.inputs.below few).mpr inside)
    (Int.not_lt.mpr (of_decide_eq_true late))]
  x86_block text
  simp only [zeroAdd, addZero, run.stack, prevsAt, shift]
  rw [show readLE s.mem (v.prevs + word (8 * i)) 8 = readLE start (slot v i) 8 from
    h.seat.locals.frame.read (span.mono fun _ h => h.2)]
  refine ⟨h.get env.user (by decide), env.user.read (span.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_left (by simpa using full)]
  x86_block text
  simp only [zeroAdd, run.stack, cell]
  exact ⟨h.get env.user (by decide), below env.user h.seat.locals.frame env.push,
    by dsimp only; decide, _, .refl, asks h.seat env.push h.short (enters% run) (by decide),
    by change here + _ = _; decide, rfl, rfl, rfl, rfl⟩

/-- The function stores the sequence and passes it to binary.Write. -/
private theorem passSequence (h : At (Runs (here + 1157) sp g) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 0 = 0) :
    CheckedArrives p s fun u =>
      Ask btcdAMD64BinaryWriteBase (here + 1221)
        ((56, 4, readLE start (row start v i + 88) 4 &&& 0xffffffff) :: fields) cost size msg u ∧
          u.regs 0 = btcdAMD64WriterITabBase ∧ u.regs 3 = o ∧
        (u.regs 1 = btcdAMD64LittleEndianITabBase ∧ u.regs 7 = btcdAMD64ZeroBase) ∧
        u.regs 6 = btcdAMD64Uint32TypeBase ∧ u.regs 8 = sp + word 56 := by
  refine from_pc h.run.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  have run := h.run
  dsimp only at text ex
  have rowAt : readLE s.mem (sp + 104) 8 = row start v i := h.know (104, 8, _) (by field_mem)
  have record := field env.user (env.inputs.tx.input i env.inputs.index.2) 88 4 (by decide)
  change UserSpan p.readable (row start v i + 88) 4 ∧ Span I (row start v i + 88) 4 at record
  x86_block text
  simp only [none, BEq.rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_block text
  simp only [zeroAdd, run.stack, rowAt]
  rw [show readLE s.mem (row start v i + 88) 4 = _ from h.seat.locals.frame.read record.2]
  refine ⟨h.get env.user (by decide), record.1, keep env.user h.seat env.code 56 4
    (x := readLE start (row start v i + 88) 4 &&& 0xffffffff) (of_decide_eq_true rfl) (by decide)
    (fun q => (RV64.slot_four _ _ _).trans (by bv_decide)) fun q0 seat text => ?_⟩
  have cell : readLE q0 (sp + 168) 8 = o := seat.locals.holds (168, 8, _) (by field_mem)
  x86_block text
  simp only [zeroAdd, run.stack, cell]
  exact ⟨load env.user seat (by decide), below env.user seat.locals.frame env.push,
    by dsimp only; decide, _, .refl, asks seat env.push h.short (enters% run) (by decide),
    by change here + _ = _; decide, rfl,
    ⟨by change here + _ = _; decide, by change here + _ = _; decide⟩,
    by change here + _ = _; decide, rfl⟩

/-- The function stores the index and passes it to binary.Write. -/
private theorem passIndex (h : At (Runs (here + 1305) sp g) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u =>
      Ask btcdAMD64BinaryWriteBase (here + 1363) ((52, 4, v.index &&& 0xffffffff) :: fields)
        cost size msg u ∧ u.regs 0 = btcdAMD64WriterITabBase ∧ u.regs 3 = o ∧
        (u.regs 1 = btcdAMD64LittleEndianITabBase ∧ u.regs 7 = btcdAMD64ZeroBase) ∧
        u.regs 6 = btcdAMD64Uint32TypeBase ∧ u.regs 8 = sp + word 52 := by
  refine from_pc h.run.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  have run := h.run
  dsimp only at text ex
  have indexAt : readLE s.mem (sp + 240) 8 = v.index := h.know (240, 8, _) (by field_mem)
  x86_block text
  simp only [zeroAdd, run.stack, indexAt]
  refine ⟨h.get env.user (by decide), keep env.user h.seat env.code 52 4
    (x := v.index &&& 0xffffffff) (of_decide_eq_true rfl) (by decide)
    (fun q => (RV64.slot_four _ _ _).trans (by bv_decide)) fun q0 seat text => ?_⟩
  have cell : readLE q0 (sp + 168) 8 = o := seat.locals.holds (168, 8, _) (by field_mem)
  x86_block text
  simp only [zeroAdd, run.stack, cell]
  exact ⟨load env.user seat (by decide), below env.user seat.locals.frame env.push,
    by dsimp only; decide, _, .refl, asks seat env.push h.short (enters% run) (by decide),
    by change here + _ = _; decide, rfl,
    ⟨by change here + _ = _; decide, by change here + _ = _; decide⟩,
    by change here + _ = _; decide, rfl⟩

/-- Both routes test the pointer to the annex hash when binary.Write returns no
error. -/
private theorem joinInput {a : Word} (h : At (Runs a sp g) fields cost size msg s)
    (at_ : a = here + 1221 ∨ a = here + 1363)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 0 = 0) :
    CheckedArrives p s fun u =>
      At (Runs (if annex.isSome then here + 1382 else here + 1413) sp g) fields cost size msg
        u := by
  refine from_pc h.run.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  have run := h.run
  dsimp only at text ex
  have pointer : readLE s.mem (sp + 72) 8 = readLE start (q + 8) 8 :=
    h.know (72, 8, _) (by field_mem)
  have options := env.inputs.options
  rcases at_ with rfl | rfl
  all_goals
    x86_block text
    simp only [none, BEq.rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    x86_block text 1380
    simp only [zeroAdd, run.stack, pointer]
    refine ⟨h.get env.user (by decide), ?_⟩
    x86_block text
    refine ⟨?_, _, .refl, h.goto (run.next ?_ ⟨rfl, rfl, rfl, rfl⟩) rfl⟩ <;>
    · dsimp only
      rcases annex with _ | a
      · rw [ite_eq_left (beq_iff_eq.mpr (options.plain rfl))]
        decide
      rw [ite_eq_right fun same => (options.annexed a rfl).1 (beq_iff_eq.mp same)]
      first
        | decide
        | exact (by decide : here + (1380#64 + 2#64) = here + 1382)

private theorem word_low (a : Word) (m : Memory) : (readLE m a 4 &&& 0xffffffff).truncate 32 =
    (UInt32.ofBitVec ((readLE m a 4).truncate 32)).toBitVec := by
  change BitVec.truncate 32 (readLE m a 4 &&& 0xffffffff) = BitVec.truncate 32 (readLE m a 4)
  bv_decide

/-- The message holds the spend type and the data of the signed input. The
bound `extra` leaves room for the locking script of the spent output. -/
theorem Stage.signed (h : At (Runs (here + 855) sp g) (flagged link q o v kind) cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) {extra : Nat}
    (small : size + 90 + extra ≤ most) (room : cost + 4 * fee ≤ H.room start)
    (script : anyoneCanPay kind = true →
      (Codec.encode (TxRead.output start (readLE start (slot v i) 8))).length ≤ 20 + extra)
    (next : ∀ t, At (Runs (if annex.isSome then here + 1382 else here + 1413) sp g) fields
      (cost + 4 * fee) (size + 90 + extra)
      (msg ++ [spendType annex ext] ++ inputPart start v kind i) t → Served p lib post t) :
    Served p lib post s := by
  refine .block (spend h env) fun t ⟨ht, t0, t3⟩ => ?_
  refine ht.byte env t0 t3 (of_decide_eq_true rfl) (by omega) (by omega) fun t none ht => ?_
  refine .block (choose ht env none) fun t ht => ?_
  unfold inputPart at next
  by_cases any : anyoneCanPay kind = true
  · rw [ite_eq_left any] at ht next
    have script := script any
    obtain ⟨-, -, -, -, -, align, span, lock, -, -, full, -⟩ := env.inputs.prev any
    refine .block (passOutpoint ht env) fun t ⟨ht, args⟩ => ?_
    have record : Span (fun x => p.readable x ∧ I x) (row start v i) 96 :=
      env.inputs.tx.input i env.inputs.index.2
    refine ht.outpoint env args (env.inputs.lined.input i env.inputs.index.2)
      (by simpa using record.field 0 36 (by decide)) (of_decide_eq_true rfl) (by omega) (by omega)
      fun t none ht => ?_
    refine .block (passSpent ht env none any) fun t ⟨ht, args⟩ => ?_
    refine ht.output env args align span lock full (of_decide_eq_true rfl) (by omega)
      (by omega) fun t none ht => ?_
    refine .block (passSequence ht env none) fun t ⟨ht, t0, t3, t1, t6, t8⟩ => ?_
    refine ht.number env t0 t3 t1 (.inl t6) t8 (word_low _ _)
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
  refine .block (passIndex ht env) fun t ⟨ht, t0, t3, t1, t6, t8⟩ => ?_
  refine ht.number env t0 t3 t1 (.inl t6) t8 index
    (of_decide_eq_true rfl) (by decide) (by omega) (by omega) fun t none ht => ?_
  refine .block (joinInput ht (.inr rfl) env none) fun t ht => next t ?_
  exact ht.relax (fun _ => id) (by omega) (by omega)

end BtcLean.Impl.ISA.X86.Taproot
