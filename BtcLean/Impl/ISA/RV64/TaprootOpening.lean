import BtcLean.Impl.ISA.RV64.BlockWindow
import BtcLean.Impl.ISA.RV64.TaprootStage
import BtcLean.Impl.ISA.TaprootModes

/-!
  # The first four fields of the btcd BIP341 message on RV64

  The function writes the epoch byte, the hash type, the version and the lock
  time. The two integers go through slots of the frame.

  Checked claims:
  * After these calls the buffer holds the first ten bytes of the message.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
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
abbrev base (link q o : Word) (v : Args) : Fields := (184, 8, o) :: saved link q v

local notation "At" => Stage p H sp g depth I start o

/-- The function saves the buffer and passes the epoch byte. -/
private theorem epoch (h : At (here + 198) (saved link q v) cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (arg : s.regs 10 = o) :
    CheckedArrives p s fun u =>
      At btcdRV64BufferWriteByteTrampolineBase (base link q o v) cost size msg u ∧
        u.regs 1 = here + 206 ∧ u.regs 10 = o ∧ u.regs 11 = 0 := by
  refine from_pc h.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  rv_window text ex
  simp only [h.stack, arg]
  refine keep h.seat env.code 184 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun q0 seat text => ?_
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat, h.short⟩, rfl, arg, rfl⟩

/-- The function passes the hash type. -/
private theorem passType (h : At (here + 206) (base link q o v) cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u =>
      At btcdRV64BufferWriteByteTrampolineBase (base link q o v) cost size msg u ∧
        u.regs 1 = here + 216 ∧ u.regs 10 = o ∧ u.regs 11 = typeWord v := by
  refine from_pc h.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have cell : readLE s.mem (sp + 184) 8 = o := h.know (184, 8, _) (by field_mem)
  have type : readLE s.mem (sp + 208) 4 = typeWord v := h.know (208, 4, _) (by field_mem)
  rv_window text ex
  simp only [h.stack, cell, type]
  exact ⟨h.get (by decide), h.get (by decide), _, .refl,
    h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl, rfl, rfl, rfl⟩

/-- The function stores the version and passes it to binary.Write. -/
private theorem passVersion (h : At (here + 216) (base link q o v) cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 10 = 0) :
    CheckedArrives p s fun u =>
      At btcdRV64BinaryWriteTrampolineBase
        ((72, 4, readLE start v.tx 4 &&& 0xffffffff) :: base link q o v) cost
        size msg u ∧
        u.regs 1 = here + 268 ∧ u.regs 10 = btcdRV64WriterITabBase ∧ u.regs 11 = o ∧
        (u.regs 12 = btcdRV64LittleEndianITabBase ∧ u.regs 13 = btcdRV64ZeroBase) ∧
        u.regs 14 = btcdRV64Int32TypeBase ∧ u.regs 15 = sp + word 72 := by
  refine from_pc h.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have txAt : readLE s.mem (sp + 216) 8 = v.tx := h.know (216, 8, _) (by field_mem)
  have field := env.header 0 4 (by decide) (.inl rfl) rfl
  rw [show v.tx + word 0 = v.tx from BitVec.add_zero _] at field
  rv_window text ex
  simp only [none, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rv_window text ex
  simp only [h.stack, txAt]
  rw [show readLE s.mem v.tx 4 = _ from h.seat.locals.frame.read field.2]
  refine ⟨h.get (by decide), field.1, keep h.seat env.code 72 4
    (x := readLE start v.tx 4 &&& 0xffffffff) (of_decide_eq_true rfl) (by decide)
    (by decide) (fun q => (slot_four _ _ _).trans (by bv_decide)) fun q0 seat text => ?_⟩
  rv_window text ex
  have cell : readLE q0 (sp + 184) 8 = o := seat.locals.holds (184, 8, _) (by field_mem)
  simp only [h.stack, cell]
  exact ⟨load seat (by decide), _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, seat, h.short⟩, rfl, rfl, rfl,
    ⟨rfl, rfl⟩, rfl, rfl⟩

/-- The function stores the lock time and passes it to binary.Write. -/
private theorem passLock (h : At (here + 268) (base link q o v) cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 10 = 0) :
    CheckedArrives p s fun u =>
      At btcdRV64BinaryWriteTrampolineBase
        ((68, 4, readLE start (v.tx + 56) 4 &&& 0xffffffff) :: base link q o v) cost size msg u ∧
        u.regs 1 = here + 320 ∧ u.regs 10 = btcdRV64WriterITabBase ∧ u.regs 11 = o ∧
        (u.regs 12 = btcdRV64LittleEndianITabBase ∧ u.regs 13 = btcdRV64ZeroBase) ∧
        u.regs 14 = btcdRV64Uint32TypeBase ∧ u.regs 15 = sp + word 68 := by
  refine from_pc h.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have txAt : readLE s.mem (sp + 216) 8 = v.tx := h.know (216, 8, _) (by field_mem)
  have field := env.header 56 4 (by decide) (.inl rfl) rfl
  rv_window text ex
  simp only [none, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rv_window text ex
  simp only [h.stack, txAt]
  rw [show readLE s.mem (v.tx + 56) 4 = _ from h.seat.locals.frame.read field.2]
  refine ⟨h.get (by decide), field.1, keep h.seat env.code 68 4 (of_decide_eq_true rfl) (by decide)
    (by decide) (fun q => (slot_four _ _ _).trans rfl) fun q0 seat text => ?_⟩
  rv_window text ex
  have cell : readLE q0 (sp + 184) 8 = o := seat.locals.holds (184, 8, _) (by field_mem)
  simp only [h.stack, cell]
  exact ⟨load seat (by decide), _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, seat, h.short⟩, rfl, rfl, rfl,
    ⟨rfl, rfl⟩, rfl, rfl⟩

private theorem low (a : Word) (m : Memory) : (readLE m a 4 &&& 0xffffffff).truncate 32 =
    (UInt32.ofBitVec ((readLE m a 8).truncate 32)).toBitVec := by
  change BitVec.truncate 32 (readLE m a 4 &&& 0xffffffff) = BitVec.truncate 32 (readLE m a 8)
  simp only [readLE]
  bv_decide

/-- The buffer holds the first four fields. -/
theorem Stage.opening (h : At (here + 198) (saved link q v) cost 0 [] s) (arg : s.regs 10 = o)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (room : cost + 4 * fee ≤ H.room start)
    (next : ∀ t, t.regs 10 = 0 → At (here + 320) (base link q o v) (cost + 4 * fee) 10
      (BtcLean.Impl.ISA.Taproot.opening start v kind) t → Served p lib post t) :
    Served p lib post s := by
  have most := env.inputs.most
  refine .block (epoch h env arg) fun t ⟨ht, t1, t10, t11⟩ => ?_
  refine ht.byte env t1 (by decide) t10 (c := 0) (by rw [t11]; rfl) (of_decide_eq_true rfl)
    (by omega) (by omega) fun t _ ht => ?_
  refine .block (passType ht env) fun t ⟨ht, t1, t10, t11⟩ => ?_
  refine ht.byte env t1 (by decide) t10 (c := kind) (by rw [t11, env.inputs.typed]; bv_decide)
    (of_decide_eq_true rfl) (by omega) (by omega) fun t none ht => ?_
  refine .block (passVersion ht env none) fun t ⟨ht, t1, t10, t11, t12, t14, t15⟩ => ?_
  refine ht.number env t1 (by decide) t10 t11 t12 (.inr t14) t15 (low _ _)
    (of_decide_eq_true rfl) (by decide) (by omega) (by omega) fun t none ht => ?_
  refine .block (passLock ht env none) fun t ⟨ht, t1, t10, t11, t12, t14, t15⟩ => ?_
  refine ht.number env t1 (by decide) t10 t11 t12 (.inl t14) t15 (low _ _)
    (of_decide_eq_true rfl) (by decide) (by omega) (by omega) fun t none ht => next t none ?_
  rw [BtcLean.Impl.ISA.Taproot.opening, four, four]
  exact ht.relax (fun _ => id) (by omega) (by omega)

end BtcLean.Impl.ISA.RV64.Taproot
