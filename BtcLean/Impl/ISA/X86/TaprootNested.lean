import BtcLean.Impl.ISA.X86.ShaResetRun
import BtcLean.Impl.ISA.X86.TaprootAnnex
import BtcLean.Impl.ISA.X86.TaprootDigest

/-!
  # The start of the nested digest in the btcd BIP341 message on x86-64

  With SINGLE the function checks that the transaction has an output at the
  index of the signed input. It then allocates and resets a second digest.

  Checked claims:
  * The digest starts with the empty message, and it misses the frame and the
    buffer.
  * For the other hash types the function goes on with the extension.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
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
local notation "Ask" => fun (f back : Word) => At (Calls f back sp g)
local notation "fields" => located link q o v kind i start

/-- The low five bits of the type word. -/
private theorem low (x : Word) : BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (x &&& 31)))) = x &&& 31 := by bv_decide

private theorem three : BitVec.zeroExtend 64 (BitVec.truncate 32 (3 : Word)) = 3 := by decide

/-- The function goes to the extension unless the type is SINGLE. -/
private theorem choose (h : At (Runs (here + 1413) sp g) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u =>
      At (Runs (if isSingle kind then here + 1432 else here + 1743) sp g) fields cost size msg
        u := by
  refine from_pc h.run.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  have run := h.run
  dsimp only at text ex
  have typeAt : readLE s.mem (sp + 224) 4 = typeWord v := h.know (224, 4, _) (by field_mem)
  have single := env.inputs.three
  x86_block text
  simp only [zeroAdd, run.stack, typeAt, clean, low, three]
  refine ⟨h.get env.user (by decide), ?_⟩
  by_cases one : isSingle kind = true
  · simp only [single.mpr one, one, BEq.rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, h.goto (run.next rfl ⟨rfl, rfl, rfl, rfl⟩) rfl⟩
  rw [ite_eq_left (by simpa using fun same => one (single.mp same)), ite_eq_right one]
  exact ⟨by dsimp only; decide, _, .refl, h.goto (run.next rfl ⟨rfl, rfl, rfl, rfl⟩) rfl⟩

/-- The function finds the output and asks for a digest. -/
private theorem ask (h : At (Runs (here + 1432) sp g) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (lt : i < TxRead.count start (v.tx + 32)) :
    CheckedArrives p s fun u =>
      Ask btcdAMD64NewObjectBase (here + 1468) fields cost size msg u ∧
        u.regs 0 = GoType.digest.base := by
  refine from_pc h.run.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  have run := h.run
  dsimp only at text ex
  have txAt : readLE s.mem (sp + 232) 8 = v.tx := h.know (232, 8, _) (by field_mem)
  have indexAt : readLE s.mem (sp + 240) 8 = v.index := h.know (240, 8, _) (by field_mem)
  have count := env.header 40 8 (by decide)
  have few := env.inputs.tx.outs.1
  have total : (readLE start (v.tx + 40) 8).toNat = TxRead.count start (v.tx + 32) := by
    rw [TxRead.count, BitVec.add_assoc]
    rfl
  x86_block text
  simp only [zeroAdd, run.stack, txAt, indexAt]
  rw [show readLE s.mem (v.tx + 40) 8 = _ from h.seat.locals.frame.read count.2]
  refine ⟨h.get env.user (by decide), h.get env.user (by decide), count.1, ?_⟩
  rw [ite_eq_right fun late => absurd ((env.inputs.below (by omega)).mpr
    (by rw [total]; exact lt)) (Int.not_lt.mpr (of_decide_eq_true late))]
  x86_block text
  simp only [run.stack]
  exact ⟨below env.user h.seat.locals.frame env.push, by dsimp only; decide, _, .refl,
    asks h.seat env.push h.short (enters% run) (by decide), by change here + _ = _; decide⟩

/-- Without an output at the index the function goes to its error return. -/
private theorem refuse (h : At (Runs (here + 1432) sp g) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (late : ¬i < TxRead.count start (v.tx + 32)) :
    CheckedArrives p s fun u => At (Runs (here + 1543) sp g) fields cost size msg u := by
  refine from_pc h.run.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  have run := h.run
  dsimp only at text ex
  have txAt : readLE s.mem (sp + 232) 8 = v.tx := h.know (232, 8, _) (by field_mem)
  have indexAt : readLE s.mem (sp + 240) 8 = v.index := h.know (240, 8, _) (by field_mem)
  have count := env.header 40 8 (by decide)
  have few := env.inputs.tx.outs.1
  have total : (readLE start (v.tx + 40) 8).toNat = TxRead.count start (v.tx + 32) := by
    rw [TxRead.count, BitVec.add_assoc]
    rfl
  x86_block text
  simp only [zeroAdd, run.stack, txAt, indexAt]
  rw [show readLE s.mem (v.tx + 40) 8 = _ from h.seat.locals.frame.read count.2]
  refine ⟨h.get env.user (by decide), h.get env.user (by decide), count.1, ?_⟩
  rw [ite_eq_left (decide_eq_true (Int.not_lt.mp fun early => late (total ▸
    (env.inputs.below (by omega)).mp early)))]
  exact ⟨by dsimp only; decide, _, .refl, h.goto (run.next rfl ⟨rfl, rfl, rfl, rfl⟩) rfl⟩

/-- The function saves the new digest and resets it. -/
private theorem reset {ptr cap d : Word} {l : Fields}
    (h : Ready p H sp g depth I start start (Runs (here + 1468) sp g) l cost s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (buffer : GoBuffer p H ⟨sp, depth, 272⟩ I start o ptr cap msg s.mem) (arg : s.regs 0 = d)
    (align : d.toNat % 8 = 0) (own : GoLocals.Fresh p H ⟨sp, depth, 272⟩ I start s.mem [(d, 120)])
    (one : DisjointRead d 120 o 40) (two : DisjointRead d 120 ptr cap.toNat)
    (zero : ∀ i, i < 120 → s.mem (d + word i) = 0) (avoid : Avoid l [(112, 8)] 272)
    (next : ∀ t, Nested p H sp g depth I start o ptr cap d (Runs (here + 1478) sp g)
      ((112, 8, d) :: l) cost msg [] t → Served p lib post t) : Served p lib post s := by
  obtain ⟨own, free⟩ := own _ (List.mem_singleton_self _)
  have saved := h.locals.save (w := d) 112 8 avoid (by decide)
    (by change 112 + 8 ≤ 272; decide) (Scan.read_eight _ _ _)
  have go : CheckedArrives p s fun u =>
      Enters btcdAMD64ShaResetBase (here + 1478) sp g (storeLE 8 s.mem (sp + word 112) d) u ∧
        u.regs 0 = d := by
    refine from_pc h.run.pc ?_
    have text := env.code.now h.locals.frame
    have ex := env.code.1
    have run := h.run
    dsimp only at text ex
    x86_block text
    simp only [zeroAdd, run.stack, arg]
    refine ⟨grant env.user h.locals.frame (by change 112 + 8 ≤ 272; decide), ?_⟩
    have text := env.code.now saved.frame
    dsimp only at text
    x86_block text
    simp only [run.stack]
    exact ⟨below env.user saved.frame env.push, by dsimp only; decide, _, .refl, enters% run, arg⟩
  refine .block go fun t ⟨at_, t0⟩ => ?_
  have frame := h.locals.frame
  have stored := (h.locals.stored 112 8 d (by change 112 + 8 ≤ 272; decide)).trans
    ((pushed (ret := here + 1478) saved.frame env.push).mono
      (qs := GoLocals.parts ⟨sp, depth, 272⟩ [(112, 8)]) fun _ no => by cases no)
  have saved := saved.called (b := here + 1478) env.push
  rw [← at_.2] at stored saved
  have away : ∀ r ∈ [(112, 8)], r.1 + r.2 ≤ 272 := by decide
  have own' := own.after stored.grown
  have buffer := buffer.after stored (buffer.head.parts (rs := [(112, 8)]) frame away)
    (buffer.data.parts (rs := [(112, 8)]) frame away)
  have zero' : ∀ i, i < 120 → t.mem (d + word i) = 0 := fun i hi =>
    (stored.kept _ (own.safe.2 i hi) fun r mem =>
      own.parts (rs := [(112, 8)]) frame away r mem i hi).trans (zero i hi)
  have object := env.texts (btcdAMD64ShaResetBase, btcdAMD64ShaReset) (by simp [texts])
  refine .block (ShaReset.run object env.user (.of at_ (by decide)) saved.frame env.push t0 own'
    zero') fun w ⟨run, writes, stream⟩ => next w ?_
  have effect : GoEffect p writerAssert H sp [(d, 120)] 0 t.mem w.mem :=
    own'.own (List.mem_singleton_self _) writes
  exact {
    ready := ⟨run, saved.object (fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨own', free⟩) writes⟩
    buffer := buffer.after effect (.single one) (.single two)
    sink := ⟨own'.after effect.grown, align, stream⟩
    free := free
    one := one
    two := two }

/-- With SINGLE the function continues with a new digest in the slot at 112. -/
theorem Stage.nested (h : At (Runs (here + 1413) sp g) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (room : cost + H.charge 120 ≤ H.room start)
    (other : isSingle kind = false → ∀ t, At (Runs (here + 1743) sp g) fields cost size msg t →
      Served p lib post t)
    (bad : isSingle kind = true → ¬i < TxRead.count start (v.tx + 32) →
      ∀ t, At (Runs (here + 1543) sp g) fields cost size msg t → Served p lib post t)
    (next : isSingle kind = true → i < TxRead.count start (v.tx + 32) → ∀ t ptr cap d,
      Nested p H sp g depth I start o ptr cap d (Runs (here + 1478) sp g) ((112, 8, d) :: fields)
        (cost + H.charge 120) msg [] t → Served p lib post t) : Served p lib post s := by
  refine .block (choose h env) fun t ht => ?_
  by_cases one : isSingle kind = true
  · rw [ite_eq_left one] at ht
    by_cases lt : i < TxRead.count start (v.tx + 32)
    swap
    · exact .block (refuse ht env lt) fun t ht => bad one lt t ht
    refine .block (ask ht env lt) fun t ⟨ht, t0⟩ => ?_
    obtain ⟨ptr, cap, buffer⟩ := ht.seat.buffer
    have ready : Ready p H sp g depth I start start _ _ _ t := ⟨ht.run, ht.seat.locals⟩
    refine ready.make env.texts .digest
      (env.types .digest) env.makes env.deep t0 (of_decide_eq_true rfl) room
      fun u d u0 align own free zero effect hu => ?_
    have away : ∀ r ∈ [(0, 8)], r.1 + r.2 ≤ 272 := by decide
    have frame := ht.seat.locals.frame
    exact reset hu env (buffer.after effect (buffer.head.parts (rs := [(0, 8)]) frame away)
      (buffer.data.parts (rs := [(0, 8)]) frame away)) u0 (align rfl) own (buffer.head.miss free)
      (buffer.data.miss free) zero (of_decide_eq_true rfl) fun t ht => next one lt t ptr cap d ht
  rw [ite_eq_right one] at ht
  exact other (Bool.eq_false_iff.mpr one) t ht

end BtcLean.Impl.ISA.X86.Taproot
