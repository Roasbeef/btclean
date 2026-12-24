import BtcLean.Impl.ISA.RV64.BlockWindow
import BtcLean.Impl.ISA.RV64.TaprootStage
import BtcLean.Impl.ISA.TaprootModes

/-!
  # The checks of the btcd BIP341 signature hash on RV64

  After the options the function tests the hash type and the index. It then
  allocates the buffer.

  Checked claims:
  * For each hash type that BIP341 defines and each index that names an input,
    the function continues with an empty buffer.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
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

/-- The index names an input, so the function asks for the buffer. -/
private theorem index {r : Nat → Word}
    (h : Ready p H sp g depth I start start (here + 142) (saved link q v) cost s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (stack : r 2 = sp)
    (thread : r 27 = g) :
    CheckedArrives p ⟨here + 172, r, s.mem⟩ fun u =>
      Ready p H sp g depth I start start btcdRV64NewObjectTrampolineBase (saved link q v) cost u ∧
        u.regs 1 = here + 198 ∧ u.regs 10 = GoType.buffer.base := by
  have text := env.code.now h.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have txAt : readLE s.mem (sp + 216) 8 = v.tx := h.know (216, 8, _) (by field_mem)
  have indexAt : readLE s.mem (sp + 224) 8 = v.index := h.know (224, 8, _) (by field_mem)
  have count := env.header 16 8 (by decide) (.inr rfl) rfl
  rv_window text ex
  simp only [stack, txAt, indexAt]
  refine ⟨h.get (by decide), count.1, h.get (by decide), ?_⟩
  rw [show readLE s.mem (v.tx + 16) 8 = _ from h.locals.frame.read count.2]
  rw [show (if decide ((readLE start (v.tx + 16) 8 + -1).toInt < v.index.toInt) = true then
    here + 1194#64 else here + 186#64) = here + 186#64 from
    ite_eq_right fun yes => env.inputs.inside (of_decide_eq_true yes)]
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, stack, thread, h.locals⟩, rfl, rfl⟩

/-- The function accepts the hash type and the index, and asks for the buffer. -/
theorem check (h : Ready p H sp g depth I start start (here + 142) (saved link q v) cost s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u =>
      Ready p H sp g depth I start start btcdRV64NewObjectTrampolineBase (saved link q v) cost u ∧
        u.regs 1 = here + 198 ∧ u.regs 10 = GoType.buffer.base := by
  refine from_pc h.pc ?_
  have text := env.code.now h.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have type : readLE s.mem (sp + 208) 4 = typeWord v := h.know (208, 4, _) (by field_mem)
  rv_window text ex
  simp only [h.stack, type]
  refine ⟨h.get (by decide), ?_⟩
  by_cases low : (typeWord v).toNat ≤ (3 : Word).toNat
  · rw [show (if decide (BitVec.toNat (typeWord v) ≤ BitVec.toNat 3) = true then here + 172#64 else
      here + 156#64) = here + 172#64 from ite_eq_left (decide_eq_true low)]
    exact index h env h.stack h.thread
  rw [show (if decide (BitVec.toNat (typeWord v) ≤ BitVec.toNat 3) = true then here + 172#64 else
    here + 156#64) = here + 156#64 from ite_eq_right fun yes => low (of_decide_eq_true yes)]
  rv_window text ex
  rw [show (if decide ((2 : Word).toNat < ((typeWord v + -129) <<< 32 >>> 32).toNat) = true then
    here + 1224#64 else here + 172#64) = here + 172#64 from
    ite_eq_right fun yes => env.inputs.high low (of_decide_eq_true yes)]
  exact index h env h.stack h.thread

/-- The function continues with an empty buffer. -/
theorem allocate (h : Ready p H sp g depth I start start (here + 142) (saved link q v) cost s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (room : cost + H.charge 40 ≤ H.room start)
    (next : ∀ t o, t.regs 10 = o → Stage p H sp g depth I start o (here + 198) (saved link q v)
      (cost + H.charge 40) 0 [] t → Served p lib post t) : Served p lib post s := by
  refine .block (check h env) fun u ⟨hu, u1, u10⟩ => ?_
  refine hu.make env.texts .buffer (env.types _) env.makes env.deep u1 (by decide) u10
    (of_decide_eq_true rfl) room fun t o t10 align own _ zero _ ht => next t o t10 ?_
  obtain ⟨own, free⟩ := own _ (List.mem_singleton_self _)
  have clear (off : Nat) (fits : off + 8 ≤ 40) : readLE t.mem (o + word off) 8 = 0 := by
    have byte (j : Nat) (hj : j < 8) : t.mem (o + word off + BitVec.ofNat 64 j) = 0 := by
      rw [BitVec.add_assoc, show word off + BitVec.ofNat 64 j = word (off + j) from
        (BitVec.ofNat_add off j).symm]
      exact zero _ (by change off + j < 40; omega)
    simp only [readLE, byte 0 (by decide), byte 1 (by decide), byte 2 (by decide),
      byte 3 (by decide), byte 4 (by decide), byte 5 (by decide), byte 6 (by decide),
      byte 7 (by decide)]
    decide
  have none {P : Word → Prop} : Span P 0 (0 : Word).toNat :=
    ⟨by decide, fun _ no => absurd no (Nat.not_lt_zero _)⟩
  refine ⟨ht.pc, ht.stack, ht.thread, ⟨ht.locals, 0, 0, ?_⟩, Nat.le_refl _⟩
  exact {
    head := own
    data := ⟨none, none, none, none, fun _ _ => Nat.zero_le _⟩
    aligned := align (by decide)
    apart := fun _ no => absurd no (Nat.not_lt_zero _)
    newHead := free
    newData := fun _ no => absurd no (Nat.not_lt_zero _)
    holds := ⟨(congrArg (readLE t.mem · 8) (BitVec.add_zero o)).symm.trans (clear 0 (by decide)),
      clear 8 (by decide), clear 16 (by decide), clear 24 (by decide), Nat.zero_le _, by decide,
      rfl⟩ }

end BtcLean.Impl.ISA.RV64.Taproot
