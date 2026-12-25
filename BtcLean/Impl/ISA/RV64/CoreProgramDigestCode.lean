import BtcLean.Impl.ISA.HeapScriptTake
import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.RV64.CoreCounts
import BtcLean.Impl.ISA.RV64.CoreProgramCallCode
import BtcLean.Impl.ISA.RV64.CoreShaService

/-!
  # RV64 VerifyWitnessProgram hashes the witness script

  Checked claims:
  * The copy moves into the object of the script.
  * The hash functions get the script, a context and a place for the digest.
  * The comparison gets the digest and the program.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs)
open CoreScriptHash (keepRegs joinRegs headRegs)
open CoreSpend hiding Linked
open Program
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {C : ProgramCall} {r : Nat → Word}
  {src q : Word} {n cap l : Nat}

/-- The registers while the script is hashed. S1 is the context and later
the digest. -/
def ProgramCall.hashing (C : ProgramCall) (src : Word) (n : Nat) (o : Word) :
    List (Nat × Word) := C.main src n ++ [(9, C.sp + o)]

/-- The register of the context. -/
private theorem hashReg {o : Word} (h : Regs (C.hashing src n o) r) : r 9 = C.sp + o :=
  h (9, _) (by simp [ProgramCall.hashing])

/-- Every callee keeps the registers of the hash. -/
theorem hashingOwn {o : Word} : ∀ v ∈ C.hashing src n o, v.1 ∈ CoreSha.saved ∨
    v = (2, C.sp) := by
  intro v mem
  rcases List.mem_append.mp mem with mem | mem
  · exact mainOwn v mem
  · obtain rfl := List.mem_singleton.mp mem
    simp [CoreSha.saved]

/-- Show that a step keeps the registers of the hash. -/
local macro "hash_kept" : tactic => `(tactic| simp [ProgramCall.hashing, ProgramCall.main,
  ProgramCall.ground, ProgramCall.live, put_apply])

/-- The new object and the cleared temporary one. -/
def movedSlots : List (Word × Nat) := [(152#64, 32), (184#64, 32)]

/-- A four-byte store ignores a sign extension. -/
private theorem store_signed (m : Memory) (a v : Word) :
    storeLE 4 m a ((v.truncate 32).signExtend 64) = storeLE 4 m a v := by
  funext x
  simp only [storeLE]
  split
  · rename_i lt
    have cases4 : (x - a).toNat = 0 ∨ (x - a).toNat = 1 ∨ (x - a).toNat = 2 ∨
        (x - a).toNat = 3 := by omega
    rcases cases4 with h | h | h | h <;> rw [h] <;> bv_decide
  · rfl

/-- The vector moves and the size fields cover the object. -/
private theorem objectTaken {sp : Word} : ∃ done, Taken m (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8
    (storeLE 8 (storeLE 4 (storeLE 4 (storeLE 8 (storeLE 8 m (sp + 152#64)
      (readLE m (sp + 184#64) 8)) (sp + 160#64) (readLE m (sp + 192#64) 8)) (sp + 176#64)
        (((readLE m (sp + 208#64) 4).truncate 32).signExtend 64)) (sp + 180#64)
          (((readLE m (sp + 212#64) 4).truncate 32).signExtend 64)) (sp + 168#64)
            (readLE m (sp + 200#64) 8)) (sp + 184#64) 0#64) (sp + 192#64) 0#64) (sp + 200#64)
              0#64) (sp + 208#64) 0#64) (sp + 152#64) (sp + 184#64) 32 done ∧
      ∀ j < 32, done j := by
  have step {mid : Memory} {done : Nat → Prop} (o w : Nat) (small : w ≤ 8) (fit : o + w ≤ 32)
      (h : Taken m mid (sp + 152#64) (sp + 184#64) 32 done) := h.move small fit (by decide)
  have c1 := step (mid := m) 0 8 (by decide) (by decide) .start
  have c2 := step 8 8 (by decide) (by decide) c1
  have c3 := step 24 4 (by decide) (by decide) c2
  have c4 := step 28 4 (by decide) (by decide) c3
  have c5 := step 16 8 (by decide) (by decide) c4
  have gap (o : Word) (h : SlotsApart (o, 8) (152#64, 32)) :
      Apart (sp + o, 8) (sp + 152#64, 32) :=
    SlotsApart.spots (r := (o, 8)) (s := (152#64, 32)) h
  have all := (((c5.skip (v := 0#64) (gap 184#64 (by decide))).skip (v := 0#64)
    (gap 192#64 (by decide))).skip (v := 0#64) (gap 200#64 (by decide))).skip (v := 0#64)
      (gap 208#64 (by decide))
  have found : ∃ done, Taken m _ (sp + 152#64) (sp + 184#64) 32 done ∧ ∀ j < 32, done j :=
    ⟨_, all, fun j lt => by omega⟩
  simp only [word, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at found
  rw [store_signed, store_signed]
  exact found

/-- The copy moves into the script object, and the hash of the script
begins. -/
theorem itemMove (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.main src n) r) :
    CheckedArrives p ⟨programEntry + 530, r, m⟩ fun t =>
      t.pc = coreRV64Sha256CtorBase ∧ t.regs 1 = programEntry + 566 ∧
      t.regs 10 = C.sp + 344#64 ∧ Regs (C.hashing src n 344#64) t.regs ∧
      Changes (spots C.sp movedSlots) m t.mem ∧
      ∃ done, Taken m t.mem (C.sp + 152#64) (C.sp + 184#64) 32 done ∧ ∀ j < 32, done j := by
  have r2 := (groundRegs (headRegs hold)).1
  refine enterPiece .copy 112 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex room [r2]
  refine ⟨_, .refl, by dsimp only; decide, rfl, rfl, ?_, by rv_spots, objectTaken⟩
  refine joinRegs (keepRegs hold (by hash_kept)) ?_
  simp [Regs, put_apply]

/-- The hash takes in the whole script. -/
theorem digestWrite (linked : Linked p m) (room : Room p 67696 800 0 C.sp)
    (hold : Regs (C.hashing src n 344#64) r)
    (size : readLE m (C.sp + 180#64) 4 = word (sizeField cap l))
    (inline : cap = 0 → l ≤ 28) (small : l + 29 < 2 ^ 31)
    (ptr : cap ≠ 0 → readLE m (C.sp + 152#64) 8 = q) :
    CheckedArrives p ⟨programEntry + 566, r, m⟩ fun t =>
      t.pc = coreRV64Sha256WriteBase ∧ t.regs 1 = programEntry + 590 ∧
      t.regs 10 = C.sp + 344#64 ∧ t.regs 11 = (if cap = 0 then C.sp + 152#64 else q) ∧
      t.regs 12 = word l ∧ Regs (C.main src n) t.regs ∧ t.mem = m := by
  have r2 := (groundRegs (headRegs (headRegs hold))).1
  have r9 := hashReg hold
  refine enterPiece .copy 148 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  by_cases none : cap = 0
  · have short := inline none
    rw [sizeField, ite_eq_left none] at size
    rv_steps 1 code ex room [r2, size, X86.Counts.signed (n := l) (by omega),
      X86.Counts.value (n := l) (by omega), short, decide_true, ↓reduceIte]
    rv_steps 1 code ex room [r2, r9, shifts (n := l) (by omega)]
    simp only [none, ↓reduceIte]
    exact ⟨_, .refl, by dsimp only; decide, rfl, rfl, rfl, rfl,
      keepRegs (headRegs hold) (by hash_kept), rfl⟩
  · rw [sizeField, ite_eq_right none] at size
    have ptr := ptr none
    have back : ((word (l + 29) + 18446744073709551587#64).truncate 32).signExtend 64 =
        word l := by
      rw [X86.Counts.unbias, X86.Counts.signed (by omega)]
    rv_steps 1 code ex room [r2, size, X86.Counts.signed (n := l + 29) (by omega),
      X86.Counts.value (n := l + 29) (by omega), show ¬l + 29 ≤ 28 by omega, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex room [r2, r9, ptr, back, shifts (n := l) (by omega)]
    simp only [none, ↓reduceIte]
    exact ⟨_, .refl, by dsimp only; decide, rfl, rfl, rfl, rfl,
      keepRegs (headRegs hold) (by hash_kept), rfl⟩

/-- The digest goes into the frame. -/
theorem digestFinish (linked : Linked p m) (hold : Regs (C.main src n) r)
    (ctx : r 10 = C.sp + 344#64) :
    CheckedArrives p ⟨programEntry + 590, r, m⟩ fun t =>
      t.pc = coreRV64Sha256FinalizeBase ∧ t.regs 1 = programEntry + 598 ∧
      t.regs 10 = C.sp + 344#64 ∧ t.regs 11 = C.sp + 184#64 ∧
      Regs (C.hashing src n 184#64) t.regs ∧ t.mem = m := by
  have r2 := (groundRegs (headRegs hold)).1
  refine enterPiece .copy 172 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex linked [r2]
  refine ⟨_, .refl, by dsimp only; decide, rfl, ctx, rfl, ?_, rfl⟩
  refine joinRegs (keepRegs hold (by hash_kept)) ?_
  simp [Regs, put_apply]

/-- The digest is compared with the program. -/
theorem digestCompare (linked : Linked p m) (hold : Regs (C.hashing src n 184#64) r)
    (read : Span p.readable C.program 16) (even : C.program.toNat % 8 = 0)
    (first : readLE m C.program 8 = C.data) :
    CheckedArrives p ⟨programEntry + 598, r, m⟩ fun t =>
      t.pc = coreRV64MemcmpPLTBase ∧ t.regs 1 = programEntry + 616 ∧
      t.regs 10 = C.sp + 184#64 ∧ t.regs 11 = C.data ∧ t.regs 12 = word 32 ∧
      Regs (C.main src n) t.regs ∧ t.mem = m := by
  have r26 := (groundRegs (headRegs (headRegs hold))).2.2.2.2.2.2.2
  have r9 := hashReg hold
  have v0 := first_access read even 8 (by decide) (by decide)
  refine enterPiece .copy 180 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_walk code ex linked [r26, r9, first, BitVec.add_zero]
  exact ⟨_, .refl, by dsimp only; decide, rfl, rfl, rfl, rfl,
    keepRegs (headRegs hold) (by hash_kept), rfl⟩

end BtcLean.Impl.ISA.RV64.CoreWitness
