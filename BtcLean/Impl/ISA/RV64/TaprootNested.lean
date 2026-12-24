import BtcLean.Impl.ISA.RV64.TaprootAnnex
import BtcLean.Impl.ISA.RV64.TaprootDigest

/-!
  # The start of the nested digest in the btcd BIP341 message on RV64

  With SINGLE the function checks that the transaction has an output at the
  index of the signed input. It then allocates and resets a second digest.

  Checked claims:
  * The digest starts with the empty message, and it misses the frame and the
    buffer.
  * For the other hash types the function goes on with the extension.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Script.Sighash.Taproot (isSingle)
open BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g o q link : Word}
  {depth e fee cost size i most : Nat} {I : Word → Prop} {start : Memory} {msg : List UInt8}
  {s : State} {post : State → Prop} {v : Args} {kind : UInt8} {outs : List TxOut}
  {annex : Option (List UInt8)} {ext : Option ScriptPathExtension}

local notation "At" => Stage p H sp g depth I start o
local notation "fields" => located link q o v kind i start

/-- The function goes to the extension unless the type is SINGLE. -/
private theorem choose (h : At (here + 974) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u =>
      At (if isSingle kind then here + 988 else here + 1254) fields cost size msg u := by
  refine from_pc h.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have typeAt : readLE s.mem (sp + 208) 4 = typeWord v := h.know (208, 4, _) (by field_mem)
  rv_window text ex
  simp only [h.stack, typeAt]
  refine ⟨h.get (by decide), _, .refl, h.goto ⟨?_, h.stack, h.thread⟩ rfl⟩
  dsimp only
  have three := env.inputs.three
  by_cases one : isSingle kind = true
  · rw [ite_eq_right fun ne => bne_iff_ne.mp ne (three.mpr one), ite_eq_left one]
    rfl
  rw [ite_eq_left (bne_iff_ne.mpr fun eq => one (three.mp eq)), ite_eq_right one]
  rfl

/-- The function finds the output and asks for a digest. -/
private theorem ask (h : At (here + 988) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (lt : i < TxRead.count start (v.tx + 32)) :
    CheckedArrives p s fun u =>
      At btcdRV64NewObjectTrampolineBase fields cost size msg u ∧ u.regs 1 = here + 1016 ∧
        u.regs 10 = GoType.digest.base := by
  refine from_pc h.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have txAt : readLE s.mem (sp + 216) 8 = v.tx := h.know (216, 8, _) (by field_mem)
  have indexAt : readLE s.mem (sp + 224) 8 = v.index := h.know (224, 8, _) (by field_mem)
  have count := env.header 40 8 (by decide) (.inr rfl) rfl
  have few := env.inputs.tx.outs.1
  have total : (readLE start (v.tx + 40) 8).toNat = TxRead.count start (v.tx + 32) := by
    rw [TxRead.count, BitVec.add_assoc]
    rfl
  rv_window text ex
  simp only [h.stack, txAt, indexAt]
  rw [show readLE s.mem (v.tx + 40) 8 = _ from h.seat.locals.frame.read count.2]
  refine ⟨h.get (by decide), count.1, h.get (by decide), ?_⟩
  rw [ite_eq_right fun late => absurd ((env.inputs.below (by omega)).mpr
    (by rw [total]; exact lt)) (Int.not_lt.mpr (of_decide_eq_true late))]
  rv_window text ex
  exact ⟨_, .refl, h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl, rfl, rfl⟩

/-- Without an output at the index the function goes to its error return. -/
private theorem refuse (h : At (here + 988) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (late : ¬i < TxRead.count start (v.tx + 32)) :
    CheckedArrives p s fun u => At (here + 1074) fields cost size msg u := by
  refine from_pc h.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have txAt : readLE s.mem (sp + 216) 8 = v.tx := h.know (216, 8, _) (by field_mem)
  have indexAt : readLE s.mem (sp + 224) 8 = v.index := h.know (224, 8, _) (by field_mem)
  have count := env.header 40 8 (by decide) (.inr rfl) rfl
  have few := env.inputs.tx.outs.1
  have total : (readLE start (v.tx + 40) 8).toNat = TxRead.count start (v.tx + 32) := by
    rw [TxRead.count, BitVec.add_assoc]
    rfl
  rv_window text ex
  simp only [h.stack, txAt, indexAt]
  rw [show readLE s.mem (v.tx + 40) 8 = _ from h.seat.locals.frame.read count.2]
  refine ⟨h.get (by decide), count.1, h.get (by decide), ?_⟩
  rw [ite_eq_left (decide_eq_true (Int.not_lt.mp fun early => late (total ▸
    (env.inputs.below (by omega)).mp early)))]
  exact ⟨_, .refl, h.goto ⟨rfl, h.stack, h.thread⟩ rfl⟩

/-- The function saves the new digest and resets it. -/
private theorem reset {ptr cap d : Word} {l : Fields}
    (h : Ready p H sp g depth I start start (here + 1016) l cost s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (buffer : GoBuffer p H ⟨sp, depth, 280⟩ I start o ptr cap msg s.mem) (arg : s.regs 10 = d)
    (align : d.toNat % 8 = 0) (own : GoLocals.Fresh p H ⟨sp, depth, 280⟩ I start s.mem [(d, 120)])
    (one : DisjointRead d 120 o 40) (two : DisjointRead d 120 ptr cap.toNat)
    (zero : ∀ i, i < 120 → s.mem (d + word i) = 0) (avoid : Avoid l [(112, 8)] 280)
    (next : ∀ t, Nested p H sp g depth I start o ptr cap d (here + 1022) ((112, 8, d) :: l) cost msg
      [] t → Served p lib post t) : Served p lib post s := by
  obtain ⟨own, free⟩ := own _ (List.mem_singleton_self _)
  have run : CheckedArrives p s fun u =>
      Ready p H sp g depth I start start btcdRV64ShaResetTrampolineBase ((112, 8, d) :: l) cost u ∧
        u.regs 1 = here + 1022 ∧ u.regs 10 = d ∧ u.mem = storeLE 8 s.mem (sp + word 112) d := by
    refine from_pc h.pc ?_
    have text := env.code.now h.locals.frame
    have ex := env.code.1
    dsimp only at text ex
    rv_window text ex
    simp only [h.stack, arg]
    have saved := h.locals.save (w := d) 112 8 avoid (by decide)
      (by change 112 + 8 ≤ 280; decide) (Scan.read_eight _ _ _)
    refine ⟨h.locals.frame.grant (by change Slot 280 112 8; decide), ?_⟩
    have text := env.code.now saved.frame
    dsimp only at text
    rv_window text ex
    exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, saved⟩, rfl, arg, rfl⟩
  refine .block run fun t ⟨ht, t1, t10, tm⟩ => ?_
  have stored := h.locals.stored 112 8 d (by change 112 + 8 ≤ 280; decide)
  rw [← show t.mem = storeLE 8 s.mem (sp + word 112) d from tm] at stored
  have frame := h.locals.frame
  have away : ∀ r ∈ [(112, 8)], r.1 + r.2 ≤ 280 := by decide
  have own' := own.after stored.grown
  have buffer := buffer.after stored (buffer.head.parts (rs := [(112, 8)]) frame away)
    (buffer.data.parts (rs := [(112, 8)]) frame away)
  have zero' : ∀ i, i < 120 → t.mem (d + word i) = 0 := fun i hi =>
    (stored.kept _ (own.safe.2 i hi) fun r mem =>
      own.parts (rs := [(112, 8)]) frame away r mem i hi).trans (zero i hi)
  refine .block (from_pc ht.pc (hopReset env.texts t.mem t.regs ht.locals.frame.same))
    fun u ⟨upc, regs, um⟩ => ?_
  have u1 := (regs 1 (by decide)).trans t1
  have object := env.texts (btcdRV64ShaResetBase, btcdRV64ShaReset) (by simp [texts])
  refine .block (ShaReset.run (d := d) (by rw [um]; exact object.now ht.locals.frame) object.1 upc
    ((regs 10 (by decide)).trans t10) own.read own.write align (by rw [u1]; decide)
    (by rwa [um])) fun w ⟨wpc, w2, w27, writes, stream⟩ => next w ?_
  rw [um] at writes
  have effect : GoEffect p writerAssert H sp [(d, 120)] 0 t.mem w.mem :=
    own'.own (List.mem_singleton_self _) writes
  exact {
    ready := ⟨wpc.trans u1, w2.trans ((regs 2 (by decide)).trans ht.stack),
      w27.trans ((regs 27 (by decide)).trans ht.thread),
      ht.locals.object (fun r mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨own', free⟩) writes⟩
    buffer := buffer.after effect (.single one) (.single two)
    sink := ⟨own'.after effect.grown, align, stream⟩
    free := free
    one := one
    two := two }

/-- With SINGLE the function continues with a new digest in the slot at 112. -/
theorem Stage.nested (h : At (here + 974) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (room : cost + H.charge 120 ≤ H.room start)
    (other : isSingle kind = false → ∀ t, At (here + 1254) fields cost size msg t →
      Served p lib post t)
    (bad : isSingle kind = true → ¬i < TxRead.count start (v.tx + 32) →
      ∀ t, At (here + 1074) fields cost size msg t → Served p lib post t)
    (next : isSingle kind = true → i < TxRead.count start (v.tx + 32) → ∀ t ptr cap d,
      Nested p H sp g depth I start o ptr cap d (here + 1022) ((112, 8, d) :: fields)
        (cost + H.charge 120) msg [] t → Served p lib post t) : Served p lib post s := by
  refine .block (choose h env) fun t ht => ?_
  by_cases one : isSingle kind = true
  · rw [ite_eq_left one] at ht
    by_cases lt : i < TxRead.count start (v.tx + 32)
    swap
    · exact .block (refuse ht env lt) fun t ht => bad one lt t ht
    refine .block (ask ht env lt) fun t ⟨ht, t1, t10⟩ => ?_
    obtain ⟨ptr, cap, buffer⟩ := ht.seat.buffer
    have ready : Ready p H sp g depth I start start _ _ _ t :=
      ⟨ht.pc, ht.stack, ht.thread, ht.seat.locals⟩
    refine ready.make env.texts .digest
      (env.types .digest) env.makes env.deep t1 (by decide) t10 (of_decide_eq_true rfl) room
      fun u d u10 align own free zero effect hu => ?_
    have away : ∀ r ∈ [(8, 8)], r.1 + r.2 ≤ 280 := by decide
    have frame := ht.seat.locals.frame
    exact reset hu env (buffer.after effect (buffer.head.parts (rs := [(8, 8)]) frame away)
      (buffer.data.parts (rs := [(8, 8)]) frame away)) u10 (align rfl) own (buffer.head.miss free)
      (buffer.data.miss free) zero (of_decide_eq_true rfl) fun t ht => next one lt t ptr cap d ht
  rw [ite_eq_right one] at ht
  exact other (Bool.eq_false_iff.mpr one) t ht

end BtcLean.Impl.ISA.RV64.Taproot
