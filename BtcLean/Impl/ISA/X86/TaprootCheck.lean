import BtcLean.Impl.ISA.BufferNew
import BtcLean.Impl.ISA.X86.TaprootStage
import BtcLean.Impl.ISA.TaprootModes

/-!
  # The checks of the btcd BIP341 signature hash on x86-64

  After the options the function tests the hash type and the index. It then
  allocates the buffer.

  Checked claims:
  * For each hash type that BIP341 defines and each index that names an input,
    the function continues with an empty buffer.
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
open BtcLean.Script.Sighash.Taproot (isValidHashType)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g q link : Word}
  {depth e fee cost i most : Nat} {I : Word → Prop} {start : Memory} {s : State}
  {post : State → Prop} {v : Args} {kind : UInt8} {outs : List TxOut}
  {annex : Option (List UInt8)} {ext : Option ScriptPathExtension}

private theorem three : BitVec.zeroExtend 64 (BitVec.truncate 32 (3 : Word)) = 3 := by decide

private theorem two : BitVec.zeroExtend 64 (BitVec.truncate 32 (2 : Word)) = 2 := by decide

private theorem shifts (x : Word) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x))) =
      x <<< 32 >>> 32 := by bv_decide

/-- The flags of an unsigned comparison that is not above. -/
private theorem notAbove {x y : Word} :
    (decide (x.toNat < y.toNat) || x == y) = true ↔ x.toNat ≤ y.toNat := by
  rw [Bool.or_eq_true, decide_eq_true_iff, beq_iff_eq, ← BitVec.toNat_inj]
  omega

/-- The index names an input, so the function asks for the buffer. -/
private theorem index {r : Nat → Word} {f : Flags} {fs : Word}
    (h : Ready p H sp g depth I start start (Runs (here + 143) sp g) (saved link q v) cost s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (run : Runs (here + 173) sp g ⟨here + 173, r, f, s.mem, fs⟩) :
    CheckedArrives p ⟨here + 173, r, f, s.mem, fs⟩ fun u =>
      Ready p H sp g depth I start start (Calls btcdAMD64NewObjectBase (here + 217) sp g)
        (saved link q v) cost u ∧ u.regs 0 = GoType.buffer.base := by
  have text := env.code.now h.locals.frame
  have ex := env.code.1
  have deep := env.deep
  dsimp only at text ex
  have txAt : readLE s.mem (sp + 232) 8 = v.tx := h.know (232, 8, _) (by field_mem)
  have indexAt : readLE s.mem (sp + 240) 8 = v.index := h.know (240, 8, _) (by field_mem)
  have count := env.header 16 8 (by decide)
  have stack : r 4 = sp := run.stack
  x86_block text
  simp only [zeroAdd, stack, txAt, indexAt]
  rw [show readLE s.mem (v.tx + 16) 8 = _ from h.locals.frame.read count.2]
  refine ⟨h.get env.user (by decide), count.1, h.get env.user (by decide), ?_⟩
  have inside := env.inputs.inside
  rw [← BitVec.sub_eq_add_neg] at inside
  rw [ite_eq_right fun yes => inside (of_decide_eq_true yes)]
  x86_block text
  simp only [stack]
  exact ⟨below env.user h.locals.frame (by omega), by dsimp only; decide, _, .refl,
    h.call (by omega) ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩,
      congrArg (storeLE _ _ _) (by decide)⟩ (by decide), by change here + _ = _; decide⟩

/-- The function accepts the hash type and the index, and asks for the buffer. -/
theorem check (h : Ready p H sp g depth I start start (Runs (here + 143) sp g) (saved link q v)
      cost s) (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u =>
      Ready p H sp g depth I start start (Calls btcdAMD64NewObjectBase (here + 217) sp g)
        (saved link q v) cost u ∧ u.regs 0 = GoType.buffer.base := by
  refine from_pc h.run.pc ?_
  have text := env.code.now h.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have type : readLE s.mem (sp + 224) 4 = typeWord v := h.know (224, 4, _) (by field_mem)
  have stack := h.run.stack
  x86_block text
  simp only [zeroAdd, stack, type]
  refine ⟨h.get env.user (by decide), ?_⟩
  simp only [clean, three]
  by_cases low : (typeWord v).toNat ≤ (3 : Word).toNat
  · rw [ite_eq_left (notAbove.mpr low)]
    exact index h env (h.run.next rfl ⟨rfl, rfl, rfl, rfl⟩)
  rw [ite_eq_right fun yes => low (notAbove.mp yes)]
  x86_block text
  simp only [zeroAdd, shifts, two]
  have high := notAbove.mpr (Nat.not_lt.mp (env.inputs.high low))
  rw [ite_eq_right (by rw [high]; decide)]
  exact index h env (h.run.next rfl ⟨rfl, rfl, rfl, rfl⟩)

/-- The function continues with an empty buffer. -/
theorem allocate (h : Ready p H sp g depth I start start (Runs (here + 143) sp g) (saved link q v)
      cost s) (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (room : cost + H.charge 40 ≤ H.room start)
    (next : ∀ t o, t.regs 0 = o → Stage p H sp g depth I start o (Runs (here + 217) sp g)
      (saved link q v) (cost + H.charge 40) 0 [] t → Served p lib post t) :
    Served p lib post s := by
  refine .block (check h env) fun u ⟨hu, u0⟩ => ?_
  refine hu.make env.texts .buffer (env.types _) env.makes env.deep u0
    (of_decide_eq_true rfl) room fun t o t0 align own _ zero _ ht => next t o t0
      ⟨ht.run, ⟨ht.locals, 0, 0, .empty own (align (by decide)) zero⟩, Nat.le_refl _⟩

end BtcLean.Impl.ISA.X86.Taproot
