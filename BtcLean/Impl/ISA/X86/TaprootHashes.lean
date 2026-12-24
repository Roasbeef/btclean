import BtcLean.Impl.ISA.X86.TaprootOpening
import BtcLean.Impl.ISA.X86.TaprootWire

/-!
  # The cached hashes in the btcd BIP341 message on x86-64

  Without ANYONECANPAY the function appends four cached hashes over all
  inputs. Unless the output type is NONE or SINGLE it appends the cached hash
  over all outputs.

  Checked claims:
  * The hash type decides which hashes the message holds, as in the
    reference.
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

/-- The frame with the bit of ANYONECANPAY. -/
abbrev flagged (link q o : Word) (v : Args) (kind : UInt8) : Fields :=
  (68, 4, if anyoneCanPay kind then 128 else 0) :: base link q o v

local notation "At" => Stage p H sp g depth I start o
local notation "Ask" => fun (f back : Word) => At (Calls f back sp g)
local notation "fields" => flagged link q o v kind

/-- The arguments of Write for a hash of 32 bytes. -/
def Sends (o src : Word) (u : State) : Prop :=
  u.regs 0 = o ∧ u.regs 3 = src ∧ u.regs 1 = 32 ∧ 32 ≤ (u.regs 7).toNat

/-- The function saves the bit of ANYONECANPAY and tests it. -/
private theorem test (h : At (Runs (here + 395) sp g) (base link q o v) cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 0 = 0) :
    CheckedArrives p s fun u =>
      At (Runs (if anyoneCanPay kind then here + 688 else here + 431) sp g) fields cost size msg
        u ∧ u.regs 6 = typeWord v := by
  refine from_pc h.run.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  have run := h.run
  dsimp only at text ex
  have type : readLE s.mem (sp + 224) 4 = typeWord v := h.know (224, 4, _) (by field_mem)
  have any := env.inputs.any
  x86_block text
  simp only [none, BEq.rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_block text
  simp only [zeroAdd, run.stack, type, clean]
  refine ⟨h.get env.user (by decide), keep env.user h.seat env.code 68 4
    (x := if anyoneCanPay kind then 128 else 0) (of_decide_eq_true rfl) (by decide)
    (fun q => (RV64.slot_four _ _ _).trans ?_) fun q0 seat text => ?_⟩
  · rw [any]
    split <;> decide
  x86_block text
  simp only [any]
  refine ⟨?_, _, .refl, ⟨run.next ?_ ⟨rfl, rfl, rfl, rfl⟩, seat, h.short⟩, rfl⟩ <;>
  · dsimp only
    split <;> decide

/-- The function passes the hash of all outpoints. -/
private theorem first (h : At (Runs (here + 431) sp g) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (full : v.hashes ≠ 0) :
    CheckedArrives p s fun u =>
      Ask btcdAMD64BufferWriteBase (here + 485) fields cost size msg u ∧
        Sends o (v.hashes + 96) u := by
  refine from_pc h.run.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  have run := h.run
  dsimp only at text ex
  have hashes : readLE s.mem (sp + 216) 8 = v.hashes := h.know (216, 8, _) (by field_mem)
  have cell : readLE s.mem (sp + 168) 8 = o := h.know (168, 8, _) (by field_mem)
  x86_block text
  simp only [zeroAdd, run.stack, hashes]
  refine ⟨h.get env.user (by decide), ?_⟩
  rw [ite_eq_right (by simpa using full)]
  x86_block text
  simp only [zeroAdd, run.stack, cell]
  exact ⟨h.get env.user (by decide), below env.user h.seat.locals.frame env.push,
    by dsimp only; decide, _, .refl, asks h.seat env.push h.short (enters% run) (by decide), rfl,
    rfl, rfl, Nat.le_refl _⟩

/-- The offsets of the block, of the hash and of the return for the hashes of
the amounts, the locking scripts and the sequences. -/
def others : List (Nat × Nat × Nat) := [(485, 224, 521), (521, 192, 557), (557, 128, 590)]

/-- The function passes one of these hashes. -/
private theorem other {c : Nat × Nat × Nat} (mem : c ∈ others)
    (h : At (Runs (here + word c.1) sp g) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u =>
      Ask btcdAMD64BufferWriteBase (here + word c.2.2) fields cost size msg u ∧
        Sends o (v.hashes + word c.2.1) u := by
  refine from_pc h.run.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  have run := h.run
  dsimp only at text ex
  have hashes : readLE s.mem (sp + 216) 8 = v.hashes := h.know (216, 8, _) (by field_mem)
  have cell : readLE s.mem (sp + 168) 8 = o := h.know (168, 8, _) (by field_mem)
  simp only [others, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  all_goals
    dsimp only [word]
    x86_block text
    simp only [zeroAdd, run.stack, hashes, cell]
    exact ⟨h.get env.user (by decide), h.get env.user (by decide),
      below env.user h.seat.locals.frame env.push, by dsimp only; decide, _, .refl,
      asks h.seat env.push h.short (enters% run) (by decide), rfl,
      by first | rfl | exact BitVec.sub_eq_add_neg _ _, rfl, Nat.le_refl _⟩

/-- After the hashes over all inputs the function loads the hash type. -/
private theorem join (h : At (Runs (here + 590) sp g) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u =>
      At (Runs (here + 688) sp g) fields cost size msg u ∧ u.regs 6 = typeWord v := by
  refine from_pc h.run.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  have run := h.run
  dsimp only at text ex
  have type : readLE s.mem (sp + 224) 4 = typeWord v := h.know (224, 4, _) (by field_mem)
  x86_block text
  simp only [zeroAdd, run.stack, type, clean]
  exact ⟨h.get env.user (by decide), h.get env.user (by decide), by dsimp only; decide, _, .refl,
    h.goto (run.next rfl ⟨rfl, rfl, rfl, rfl⟩) rfl, rfl⟩

/-- The message holds the hashes over all inputs unless the hash type has
ANYONECANPAY. -/
theorem Stage.everyInput (h : At (Runs (here + 395) sp g) (base link q o v) cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (none : s.regs 0 = 0)
    (small : size + 128 ≤ most) (room : cost + 4 * fee ≤ H.room start)
    (next : ∀ t, t.regs 6 = typeWord v → At (Runs (here + 688) sp g) fields (cost + 4 * fee)
      (size + 128) (msg ++ everyPart start v kind outs) t → Served p lib post t) :
    Served p lib post s := by
  refine .block (test h env none) fun t ⟨ht, t6⟩ => ?_
  unfold everyPart at next
  by_cases any : anyoneCanPay kind = true
  · rw [ite_eq_left any] at ht next
    rw [List.append_nil] at next
    exact next t t6 (ht.relax (fun _ => id) (by omega) (by omega))
  rw [ite_eq_right any] at ht next
  obtain ⟨full, span, one, two, three, four⟩ :=
    env.inputs.every (by simpa using any)
  have part (off : Nat) (fits : off + 32 ≤ 160) : Span (fun x => p.readable x ∧ I x)
      (v.hashes + word (96 + off)) 32 := by
    have inner := span.field off 32 fits
    rwa [BitVec.add_assoc, show (96 : Word) + BitVec.ofNat 64 off = word (96 + off) from
      (BitVec.ofNat_add 96 off).symm] at inner
  refine .block (first ht env full) fun t ⟨ht, args⟩ => ?_
  refine ht.hash env args (part 0 (by decide)) one (of_decide_eq_true rfl)
    (by omega) (by omega) fun t ht => ?_
  refine .block (other (c := (485, 224, 521)) (by simp [others]) ht env) fun t ⟨ht, args⟩ => ?_
  refine ht.hash env args (part 128 (by decide)) two (of_decide_eq_true rfl)
    (by omega) (by omega) fun t ht => ?_
  refine .block (other (c := (521, 192, 557)) (by simp [others]) ht env) fun t ⟨ht, args⟩ => ?_
  refine ht.hash env args (part 96 (by decide)) three (of_decide_eq_true rfl)
    (by omega) (by omega) fun t ht => ?_
  refine .block (other (c := (557, 128, 590)) (by simp [others]) ht env) fun t ⟨ht, args⟩ => ?_
  refine ht.hash env args (part 32 (by decide)) four (of_decide_eq_true rfl)
    (by omega) (by omega) fun t ht => ?_
  refine .block (join ht env) fun t ⟨ht, t6⟩ => next t t6 ?_
  rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
  exact ht.relax (fun _ => id) (by omega) (by omega)

private theorem oddWord (x : Word) : BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (x &&& 3)) ||| 1)))) = x &&& 3 ||| 1 := by
  bv_decide

private theorem three : BitVec.zeroExtend 64 (BitVec.truncate 32 (3 : Word)) = 3 := by decide

/-- The function tests the output type. -/
private theorem testOutputs (h : At (Runs (here + 688) sp g) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (type : s.regs 6 = typeWord v) :
    CheckedArrives p s fun u =>
      At (Runs (if isNone kind || isSingle kind then here + 855 else here + 713) sp g) fields cost
        size msg u := by
  refine from_pc h.run.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  have run := h.run
  dsimp only at text ex
  have odd := env.inputs.odd
  x86_block text
  simp only [type, oddWord, three]
  refine ⟨?_, _, .refl, h.goto (run.next ?_ ⟨rfl, rfl, rfl, rfl⟩) rfl⟩
  · dsimp only
    split <;> decide
  dsimp only
  by_cases skip : (isNone kind || isSingle kind) = true
  · rw [ite_eq_left (beq_iff_eq.mpr (odd.mpr skip)), ite_eq_left skip]
    rfl
  rw [ite_eq_right fun same => skip (odd.mp (beq_iff_eq.mp same)), ite_eq_right skip]
  rfl

/-- The function passes the hash of all outputs. -/
private theorem passOutputs (h : At (Runs (here + 713) sp g) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (full : v.hashes ≠ 0) :
    CheckedArrives p s fun u =>
      Ask btcdAMD64BufferWriteBase (here + 754) fields cost size msg u ∧
        Sends o (v.hashes + 160) u := by
  refine from_pc h.run.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  have run := h.run
  dsimp only at text ex
  have hashes : readLE s.mem (sp + 216) 8 = v.hashes := h.know (216, 8, _) (by field_mem)
  have cell : readLE s.mem (sp + 168) 8 = o := h.know (168, 8, _) (by field_mem)
  x86_block text
  simp only [zeroAdd, run.stack, hashes]
  refine ⟨h.get env.user (by decide), ?_⟩
  rw [ite_eq_right (by simpa using full)]
  x86_block text
  simp only [zeroAdd, run.stack, cell]
  exact ⟨h.get env.user (by decide), below env.user h.seat.locals.frame env.push,
    by dsimp only; decide, _, .refl, asks h.seat env.push h.short (enters% run) (by decide), rfl,
    rfl, rfl, Nat.le_refl _⟩

/-- After the hash over all outputs the function skips the error. -/
private theorem joinOutputs (h : At (Runs (here + 754) sp g) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u => At (Runs (here + 855) sp g) fields cost size msg u := by
  refine from_pc h.run.pc ?_
  have text := env.code.now h.seat.locals.frame
  have ex := env.code.1
  have run := h.run
  dsimp only at text ex
  x86_block text
  simp only [zeroAdd, run.stack]
  exact ⟨h.get env.user (by decide), h.get env.user (by decide), by dsimp only; decide, _, .refl,
    h.goto (run.next rfl ⟨rfl, rfl, rfl, rfl⟩) rfl⟩

/-- The message holds the hash over all outputs unless the output type is NONE
or SINGLE. -/
theorem Stage.everyOutput (h : At (Runs (here + 688) sp g) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (type : s.regs 6 = typeWord v) (small : size + 32 ≤ most) (room : cost + fee ≤ H.room start)
    (next : ∀ t, At (Runs (here + 855) sp g) fields (cost + fee) (size + 32)
      (msg ++ outputsPart start v kind) t → Served p lib post t) : Served p lib post s := by
  refine .block (testOutputs h env type) fun t ht => ?_
  unfold outputsPart at next
  by_cases skip : (isNone kind || isSingle kind) = true
  · rw [ite_eq_left skip] at ht next
    rw [List.append_nil] at next
    exact next t (ht.relax (fun _ => id) (by omega) (by omega))
  rw [ite_eq_right skip] at ht next
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at skip
  obtain ⟨full, span, bytes⟩ := env.inputs.outputs skip.1 skip.2
  refine .block (passOutputs ht env full) fun t ⟨ht, args⟩ => ?_
  refine ht.hash env args span bytes (of_decide_eq_true rfl) (by omega) room
    fun t ht => ?_
  exact .block (joinOutputs ht env) next

end BtcLean.Impl.ISA.X86.Taproot
