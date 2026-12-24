import BtcLean.Impl.ISA.X86.TaprootStage
import BtcLean.Impl.ISA.TaprootModes

/-!
  # The first four fields of the btcd BIP341 message on x86-64

  The function writes the epoch byte, the hash type, the version and the lock
  time. The two integers go through slots of the frame.

  Checked claims:
  * After these calls the buffer holds the first ten bytes of the message.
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
open BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g o q link : Word}
  {depth e fee cost size i most : Nat} {I : Word → Prop} {start : Memory} {msg : List UInt8}
  {s : State} {post : State → Prop} {v : Args} {kind : UInt8} {outs : List TxOut}
  {annex : Option (List UInt8)} {ext : Option ScriptPathExtension}

/-- The words of the frame while the message grows. -/
abbrev base (link q o : Word) (v : Args) : Fields := (168, 8, o) :: saved link q v

local notation "At" => Stage p H sp g depth I start o

local notation "Ask" => fun (f back : Word) => At (Calls f back sp g)

/-- The function saves the buffer and passes the epoch byte. -/
private theorem epoch (h : At (Runs (here + 217) sp g) (saved link q v) cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (arg : s.regs 0 = o) :
    CheckedArrives p s fun u =>
      Ask btcdAMD64BufferWriteByteBase (here + 232) (base link q o v) cost size msg u ∧
        u.regs 0 = o ∧ u.regs 3 = 0 := by
  refine from_pc h.run.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  have run := h.run
  have deep := env.deep
  dsimp only at text ex
  x86_block text
  simp only [zeroAdd, run.stack, arg]
  refine keep env.user h.seat env.code 168 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun q0 seat text => ?_
  x86_block text
  simp only [run.stack]
  exact ⟨below env.user seat.locals.frame env.push, by dsimp only; decide, _, .refl,
    asks seat env.push h.short (enters% run) (by decide), arg, rfl⟩

/-- The function passes the hash type. -/
private theorem passType (h : At (Runs (here + 232) sp g) (base link q o v) cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u =>
      Ask btcdAMD64BufferWriteByteBase (here + 252) (base link q o v) cost size msg u ∧
        u.regs 0 = o ∧ u.regs 3 = typeWord v := by
  refine from_pc h.run.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  have run := h.run
  dsimp only at text ex
  have cell : readLE s.mem (sp + 168) 8 = o := h.know (168, 8, _) (by field_mem)
  have type : readLE s.mem (sp + 224) 4 = typeWord v := h.know (224, 4, _) (by field_mem)
  x86_block text
  simp only [zeroAdd, run.stack, cell, type]
  exact ⟨h.get env.user (by decide), h.get env.user (by decide),
    below env.user h.seat.locals.frame env.push, by dsimp only; decide, _, .refl,
    asks h.seat env.push h.short (enters% run) (by decide), rfl, clean⟩

/-- The function stores the version and passes it to binary.Write. -/
private theorem passVersion (h : At (Runs (here + 252) sp g) (base link q o v) cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 0 = 0) :
    CheckedArrives p s fun u =>
      Ask btcdAMD64BinaryWriteBase (here + 325)
        ((64, 4, readLE start v.tx 4 &&& 0xffffffff) :: base link q o v) cost size msg u ∧
        u.regs 0 = btcdAMD64WriterITabBase ∧ u.regs 3 = o ∧
        (u.regs 1 = btcdAMD64LittleEndianITabBase ∧ u.regs 7 = btcdAMD64ZeroBase) ∧
        u.regs 6 = btcdAMD64Int32TypeBase ∧ u.regs 8 = sp + word 64 := by
  refine from_pc h.run.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  have run := h.run
  dsimp only at text ex
  have txAt : readLE s.mem (sp + 232) 8 = v.tx := h.know (232, 8, _) (by field_mem)
  have field := env.header 0 4 (by decide)
  rw [show v.tx + word 0 = v.tx from BitVec.add_zero _] at field
  x86_block text
  simp only [none, BEq.rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_block text
  simp only [zeroAdd, addZero, run.stack, txAt]
  rw [show readLE s.mem v.tx 4 = _ from h.seat.locals.frame.read field.2]
  refine ⟨h.get env.user (by decide), field.1, keep env.user h.seat env.code 64 4
    (x := readLE start v.tx 4 &&& 0xffffffff) (of_decide_eq_true rfl) (by decide)
    (fun q => (RV64.slot_four _ _ _).trans (by bv_decide)) fun q0 seat text => ?_⟩
  have cell : readLE q0 (sp + 168) 8 = o := seat.locals.holds (168, 8, _) (by field_mem)
  x86_block text
  simp only [zeroAdd, run.stack, cell]
  exact ⟨load env.user seat (by decide), below env.user seat.locals.frame env.push,
    by dsimp only; decide, _, .refl, asks seat env.push h.short (enters% run) (by decide),
    by change here + _ = _; decide, rfl,
    ⟨by change here + _ = _; decide, by change here + _ = _; decide⟩,
    by change here + _ = _; decide, rfl⟩

/-- The function stores the lock time and passes it to binary.Write. -/
private theorem passLock (h : At (Runs (here + 325) sp g) (base link q o v) cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 0 = 0) :
    CheckedArrives p s fun u =>
      Ask btcdAMD64BinaryWriteBase (here + 395)
        ((60, 4, readLE start (v.tx + 56) 4 &&& 0xffffffff) :: base link q o v) cost size msg u ∧
        u.regs 0 = btcdAMD64WriterITabBase ∧ u.regs 3 = o ∧
        (u.regs 1 = btcdAMD64LittleEndianITabBase ∧ u.regs 7 = btcdAMD64ZeroBase) ∧
        u.regs 6 = btcdAMD64Uint32TypeBase ∧ u.regs 8 = sp + word 60 := by
  refine from_pc h.run.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  have run := h.run
  dsimp only at text ex
  have txAt : readLE s.mem (sp + 232) 8 = v.tx := h.know (232, 8, _) (by field_mem)
  have field := env.header 56 4 (by decide)
  x86_block text
  simp only [none, BEq.rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_block text
  simp only [zeroAdd, run.stack, txAt]
  rw [show readLE s.mem (v.tx + 56) 4 = _ from h.seat.locals.frame.read field.2]
  refine ⟨h.get env.user (by decide), field.1, keep env.user h.seat env.code 60 4
    (x := readLE start (v.tx + 56) 4 &&& 0xffffffff) (of_decide_eq_true rfl) (by decide)
    (fun q => (RV64.slot_four _ _ _).trans (by bv_decide)) fun q0 seat text => ?_⟩
  have cell : readLE q0 (sp + 168) 8 = o := seat.locals.holds (168, 8, _) (by field_mem)
  x86_block text
  simp only [zeroAdd, run.stack, cell]
  exact ⟨load env.user seat (by decide), below env.user seat.locals.frame env.push,
    by dsimp only; decide, _, .refl, asks seat env.push h.short (enters% run) (by decide),
    by change here + _ = _; decide, rfl,
    ⟨by change here + _ = _; decide, by change here + _ = _; decide⟩,
    by change here + _ = _; decide, rfl⟩

private theorem low (a : Word) (m : Memory) : (readLE m a 4 &&& 0xffffffff).truncate 32 =
    (UInt32.ofBitVec ((readLE m a 8).truncate 32)).toBitVec := by
  change BitVec.truncate 32 (readLE m a 4 &&& 0xffffffff) = BitVec.truncate 32 (readLE m a 8)
  simp only [readLE]
  bv_decide

/-- The buffer holds the first four fields. -/
theorem Stage.opening (h : At (Runs (here + 217) sp g) (saved link q v) cost 0 [] s)
    (arg : s.regs 0 = o) (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (room : cost + 4 * fee ≤ H.room start)
    (next : ∀ t, t.regs 0 = 0 → At (Runs (here + 395) sp g) (base link q o v) (cost + 4 * fee) 10
      (BtcLean.Impl.ISA.Taproot.opening start v kind) t → Served p lib post t) :
    Served p lib post s := by
  have most := env.inputs.most
  refine .block (epoch h env arg) fun t ⟨ht, t0, t3⟩ => ?_
  refine ht.byte env t0 (c := 0) (by rw [t3]; rfl) (of_decide_eq_true rfl)
    (by omega) (by omega) fun t _ ht => ?_
  refine .block (passType ht env) fun t ⟨ht, t0, t3⟩ => ?_
  refine ht.byte env t0 (c := kind) (by rw [t3, env.inputs.typed]; bv_decide)
    (of_decide_eq_true rfl) (by omega) (by omega) fun t none ht => ?_
  refine .block (passVersion ht env none) fun t ⟨ht, t0, t3, t1, t6, t8⟩ => ?_
  refine ht.number env t0 t3 t1 (.inr t6) t8 (low _ _)
    (of_decide_eq_true rfl) (by decide) (by omega) (by omega) fun t none ht => ?_
  refine .block (passLock ht env none) fun t ⟨ht, t0, t3, t1, t6, t8⟩ => ?_
  refine ht.number env t0 t3 t1 (.inl t6) t8 (low _ _)
    (of_decide_eq_true rfl) (by decide) (by omega) (by omega) fun t none ht => next t none ?_
  rw [BtcLean.Impl.ISA.Taproot.opening, four, four]
  exact ht.relax (fun _ => id) (by omega) (by omega)

end BtcLean.Impl.ISA.X86.Taproot

