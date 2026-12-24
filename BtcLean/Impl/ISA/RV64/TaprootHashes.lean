import BtcLean.Impl.ISA.RV64.TaprootOpening
import BtcLean.Impl.ISA.RV64.TaprootWire

/-!
  # The cached hashes in the btcd BIP341 message on RV64

  Without ANYONECANPAY the function appends four cached hashes over all
  inputs. Unless the output type is NONE or SINGLE it appends the cached hash
  over all outputs.

  Checked claims:
  * The hash type decides which hashes the message holds, as in the
    reference.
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

/-- The frame with the bit of ANYONECANPAY. -/
abbrev flagged (link q o : Word) (v : Args) (kind : UInt8) : Fields :=
  (76, 4, if anyoneCanPay kind then 128 else 0) :: base link q o v

local notation "At" => Stage p H sp g depth I start o
local notation "fields" => flagged link q o v kind

/-- The arguments of Write for a hash of 32 bytes. -/
def Sends (o src : Word) (u : State) : Prop :=
  u.regs 10 = o ∧ u.regs 11 = src ∧ u.regs 12 = 32 ∧ 32 ≤ (u.regs 13).toNat

/-- The function saves the bit of ANYONECANPAY and tests it. -/
private theorem test (h : At (here + 320) (base link q o v) cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 10 = 0) :
    CheckedArrives p s fun u =>
      At (if anyoneCanPay kind then here + 484 else here + 338) fields cost size msg u ∧
        u.regs 5 = typeWord v := by
  refine from_pc h.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have type : readLE s.mem (sp + 208) 4 = typeWord v := h.know (208, 4, _) (by field_mem)
  have any := env.inputs.any
  rv_window text ex
  simp only [none, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rv_window text ex
  simp only [h.stack, type, any]
  refine ⟨h.get (by decide), keep h.seat env.code 76 4 (x := if anyoneCanPay kind then 128 else 0)
    (of_decide_eq_true rfl) (by decide) (by decide)
    (fun q => (slot_four _ _ _).trans (by split <;> decide)) fun q0 seat text => ?_⟩
  rv_window text ex
  refine ⟨_, .refl, ⟨?_, h.stack, h.thread, seat, h.short⟩, rfl⟩
  dsimp only
  split <;> rfl

/-- The function passes the hash of all outpoints. -/
private theorem first (h : At (here + 338) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (full : v.hashes ≠ 0) :
    CheckedArrives p s fun u =>
      At btcdRV64BufferWriteTrampolineBase fields cost size msg u ∧ u.regs 1 = here + 360 ∧
        Sends o (v.hashes + 96) u := by
  refine from_pc h.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have hashes : readLE s.mem (sp + 200) 8 = v.hashes := h.know (200, 8, _) (by field_mem)
  have cell : readLE s.mem (sp + 184) 8 = o := h.know (184, 8, _) (by field_mem)
  rv_window text ex
  simp only [h.stack, hashes]
  refine ⟨h.get (by decide), ?_⟩
  rw [show (if (v.hashes == 0) = true then here + 426#64 else here + 344#64) = here + 344#64 from
    ite_eq_right (by simpa using full)]
  rv_window text ex
  simp only [h.stack, cell]
  exact ⟨h.get (by decide), _, .refl, h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl, rfl,
    rfl, rfl, rfl, Nat.le_refl _⟩

/-- The offsets of the block, of the hash and of the return for the hashes of
the amounts, the locking scripts and the sequences. -/
def others : List (Nat × Nat × Nat) := [(360, 224, 378), (378, 192, 396), (396, 128, 414)]

/-- The function passes one of these hashes. -/
private theorem other {c : Nat × Nat × Nat} (mem : c ∈ others)
    (h : At (here + word c.1) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u =>
      At btcdRV64BufferWriteTrampolineBase fields cost size msg u ∧ u.regs 1 = here + word c.2.2 ∧
        Sends o (v.hashes + word c.2.1) u := by
  refine from_pc h.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have hashes : readLE s.mem (sp + 200) 8 = v.hashes := h.know (200, 8, _) (by field_mem)
  have cell : readLE s.mem (sp + 184) 8 = o := h.know (184, 8, _) (by field_mem)
  simp only [others, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  all_goals
    dsimp only [word]
    rv_window text ex
    simp only [h.stack, hashes, cell]
    exact ⟨h.get (by decide), h.get (by decide), _, .refl,
      h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩

/-- After the hashes over all inputs the function loads the hash type. -/
private theorem join (h : At (here + 414) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u =>
      At (here + 484) fields cost size msg u ∧ u.regs 5 = typeWord v := by
  refine from_pc h.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have type : readLE s.mem (sp + 208) 4 = typeWord v := h.know (208, 4, _) (by field_mem)
  rv_window text ex
  simp only [h.stack, type]
  exact ⟨h.get (by decide), h.get (by decide), _, .refl, h.goto ⟨rfl, h.stack, h.thread⟩ rfl, rfl⟩

/-- The message holds the hashes over all inputs unless the hash type has
ANYONECANPAY. -/
theorem Stage.everyInput (h : At (here + 320) (base link q o v) cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 10 = 0)
    (small : size + 128 ≤ most) (room : cost + 4 * fee ≤ H.room start)
    (next : ∀ t, t.regs 5 = typeWord v → At (here + 484) fields (cost + 4 * fee) (size + 128)
      (msg ++ everyPart start v kind outs) t → Served p lib post t) : Served p lib post s := by
  refine .block (test h env none) fun t ⟨ht, t5⟩ => ?_
  unfold everyPart at next
  by_cases any : anyoneCanPay kind = true
  · rw [ite_eq_left any] at ht next
    rw [List.append_nil] at next
    exact next t t5 (ht.relax (fun _ => id) (by omega) (by omega))
  rw [ite_eq_right any] at ht next
  obtain ⟨full, span, one, two, three, four⟩ :=
    env.inputs.every (by simpa using any)
  have part (off : Nat) (fits : off + 32 ≤ 160) : Span (fun x => p.readable x ∧ I x)
      (v.hashes + word (96 + off)) 32 := by
    have inner := span.field off 32 fits
    rwa [BitVec.add_assoc, show (96 : Word) + BitVec.ofNat 64 off = word (96 + off) from
      (BitVec.ofNat_add 96 off).symm] at inner
  refine .block (first ht env full) fun t ⟨ht, t1, args⟩ => ?_
  refine ht.hash env t1 (by decide) args (part 0 (by decide)) one (of_decide_eq_true rfl)
    (by omega) (by omega) fun t ht => ?_
  refine .block (other (c := (360, 224, 378)) (by simp [others]) ht env) fun t ⟨ht, t1, args⟩ => ?_
  refine ht.hash env t1 (by decide) args (part 128 (by decide)) two (of_decide_eq_true rfl)
    (by omega) (by omega) fun t ht => ?_
  refine .block (other (c := (378, 192, 396)) (by simp [others]) ht env) fun t ⟨ht, t1, args⟩ => ?_
  refine ht.hash env t1 (by decide) args (part 96 (by decide)) three (of_decide_eq_true rfl)
    (by omega) (by omega) fun t ht => ?_
  refine .block (other (c := (396, 128, 414)) (by simp [others]) ht env) fun t ⟨ht, t1, args⟩ => ?_
  refine ht.hash env t1 (by decide) args (part 32 (by decide)) four (of_decide_eq_true rfl)
    (by omega) (by omega) fun t ht => ?_
  refine .block (join ht env) fun t ⟨ht, t5⟩ => next t t5 ?_
  rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
  exact ht.relax (fun _ => id) (by omega) (by omega)

/-- The function tests the output type. -/
private theorem testOutputs (h : At (here + 484) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (type : s.regs 5 = typeWord v) :
    CheckedArrives p s fun u =>
      At (if isNone kind || isSingle kind then here + 596 else here + 504) fields cost size msg
        u := by
  refine from_pc h.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have odd := env.inputs.odd
  rv_window text ex
  simp only [type]
  refine ⟨_, .refl, h.goto ⟨?_, h.stack, h.thread⟩ rfl⟩
  dsimp only
  have clean : (typeWord v &&& 3 ||| 1) <<< 32 >>> 32 = typeWord v &&& 3 ||| 1 := by bv_decide
  rw [clean]
  by_cases skip : (isNone kind || isSingle kind) = true
  · rw [ite_eq_left (beq_iff_eq.mpr (odd.mpr skip)), ite_eq_left skip]
    rfl
  rw [ite_eq_right fun same => skip (odd.mp (beq_iff_eq.mp same)), ite_eq_right skip]
  rfl

/-- The function passes the hash of all outputs. -/
private theorem passOutputs (h : At (here + 504) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (full : v.hashes ≠ 0) :
    CheckedArrives p s fun u =>
      At btcdRV64BufferWriteTrampolineBase fields cost size msg u ∧ u.regs 1 = here + 526 ∧
        Sends o (v.hashes + 160) u := by
  refine from_pc h.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have hashes : readLE s.mem (sp + 200) 8 = v.hashes := h.know (200, 8, _) (by field_mem)
  have cell : readLE s.mem (sp + 184) 8 = o := h.know (184, 8, _) (by field_mem)
  rv_window text ex
  simp only [h.stack, hashes]
  refine ⟨h.get (by decide), ?_⟩
  rw [show (if (v.hashes == 0) = true then here + 538#64 else here + 510#64) = here + 510#64 from
    ite_eq_right (by simpa using full)]
  rv_window text ex
  simp only [h.stack, cell]
  exact ⟨h.get (by decide), _, .refl, h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl, rfl,
    rfl, rfl, rfl, Nat.le_refl _⟩

/-- After the hash over all outputs the function skips the error. -/
private theorem joinOutputs (h : At (here + 526) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u => At (here + 596) fields cost size msg u := by
  refine from_pc h.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  rv_window text ex
  simp only [h.stack]
  exact ⟨h.get (by decide), h.get (by decide), _, .refl, h.goto ⟨rfl, h.stack, h.thread⟩ rfl⟩

/-- The message holds the hash over all outputs unless the output type is NONE
or SINGLE. -/
theorem Stage.everyOutput (h : At (here + 484) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (type : s.regs 5 = typeWord v) (small : size + 32 ≤ most) (room : cost + fee ≤ H.room start)
    (next : ∀ t, At (here + 596) fields (cost + fee) (size + 32) (msg ++ outputsPart start v kind)
      t → Served p lib post t) : Served p lib post s := by
  refine .block (testOutputs h env type) fun t ht => ?_
  unfold outputsPart at next
  by_cases skip : (isNone kind || isSingle kind) = true
  · rw [ite_eq_left skip] at ht next
    rw [List.append_nil] at next
    exact next t (ht.relax (fun _ => id) (by omega) (by omega))
  rw [ite_eq_right skip] at ht next
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at skip
  obtain ⟨full, span, bytes⟩ := env.inputs.outputs skip.1 skip.2
  refine .block (passOutputs ht env full) fun t ⟨ht, t1, args⟩ => ?_
  refine ht.hash env t1 (by decide) args span bytes (of_decide_eq_true rfl) (by omega) room
    fun t ht => ?_
  exact .block (joinOutputs ht env) next

end BtcLean.Impl.ISA.RV64.Taproot
