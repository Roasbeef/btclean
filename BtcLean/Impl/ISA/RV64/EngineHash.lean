import BtcLean.Impl.ISA.RV64.EngineFields
import BtcLean.Impl.ISA.RV64.P2SH

/-!
  # The inline RV64 Go script-hash check

  When P2SH is enabled the constructor examines the locking
  script before it allocates the two script headers.

  Checked claims:
  * On a 23-byte candidate the linked test reads only the opcode,
    the push length and the last byte of the locking script.
  * The hash slice has a nonzero pointer exactly when the
    independent script-hash predicate succeeds.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m : Memory}
  {sp data : Word} {bytes : List UInt8}

/-- A matching template selects the 20-byte payload at offset
two. A mismatch leaves a nil pointer. Neither case writes memory,
changes the stack pointer or loses the engine and flags. -/
theorem inspectHash (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (access : Span p.readable sp 296) (top : sp.toNat % 8 = 0)
    (stack : r 2 = sp) (slot : readLE m (sp + 208) 8 = data)
    (read : Span p.readable data 23) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 510, r, m⟩ (fun t =>
      t.pc = btcdRV64NewEngineBase + 558 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = r 5 ∧ t.regs 6 = r 6 ∧
      t.regs 13 = (if Verify.P2SH.matchesBytes m data then data + 2 else 0) ∧ t.mem = m) := by
  rv_block mapped
  simp only [stack]
  refine ⟨Spend.rvSlot access top (by decide) (by decide) (by decide), ?_⟩
  rw [slot]
  refine ⟨⟨Nat.mod_one _, by simpa using read.field 0 1 (by decide)⟩, ?_⟩
  by_cases first : readLE m data 1 = 169
  case neg =>
    rw [ite_eq_left (by rw [bne_iff_ne]; exact Ne.symm first)]
    rv_block mapped 558
    refine ⟨_, .refl, rfl, stack, rfl, rfl, rfl, ?_, rfl⟩
    simp only [Verify.P2SH.matchesBytes, first, decide_false, Bool.false_and]
    rfl
  rw [first, ite_eq_right (by decide)]
  rv_block mapped
  refine ⟨⟨Nat.mod_one _, read.field 1 1 (by decide)⟩, ?_⟩
  by_cases size : readLE m (data + 1) 1 = 20
  case neg =>
    rw [ite_eq_left (by rw [bne_iff_ne]; exact Ne.symm size)]
    rv_block mapped 558
    refine ⟨_, .refl, rfl, stack, rfl, rfl, rfl, ?_, rfl⟩
    simp only [Verify.P2SH.matchesBytes, size, decide_false, Bool.false_and, Bool.and_false]
    rfl
  rw [size, ite_eq_right (by decide)]
  rv_block mapped
  refine ⟨⟨Nat.mod_one _, read.field 22 1 (by decide)⟩, ?_⟩
  by_cases eq : readLE m (data + 22) 1 = 135
  case neg =>
    rw [ite_eq_left (by rw [bne_iff_ne]; exact Ne.symm eq)]
    rv_block mapped 558
    refine ⟨_, .refl, rfl, stack, rfl, rfl, rfl, ?_, rfl⟩
    simp only [Verify.P2SH.matchesBytes, eq, decide_false, Bool.and_false]
    rfl
  rw [eq, ite_eq_right (by decide)]
  rv_block mapped
  exact ⟨_, .refl, rfl, stack, rfl, rfl, rfl,
    by rw [Verify.P2SH.matchesBytes, first, size, eq]; rfl, rfl⟩

/-- Starting at the length test, the constructor computes the
address of the embedded hash exactly for the independent template.
A noncandidate length needs no access to the script data. -/
theorem hashPointer (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (access : Span p.readable sp 296) (top : sp.toNat % 8 = 0)
    (stack : r 2 = sp) (slot : readLE m (sp + 208) 8 = data)
    (size : readLE m (sp + 216) 8 = word bytes.length)
    (bound : bytes.length < 2 ^ 64)
    (candidate : bytes.length = 23 → Span p.readable data 23 ∧
      ∀ i (hi : i < bytes.length), m (data + word i) = bytes[i].toBitVec) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 500, r, m⟩ (fun t =>
      t.pc = btcdRV64NewEngineBase + 558 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = r 5 ∧ t.regs 6 = r 6 ∧
      t.regs 13 = (if Script.isPayToScriptHash bytes then data + 2 else 0) ∧
      (t.regs 13 ≠ 0 ↔ Script.isPayToScriptHash bytes = true) ∧ t.mem = m) := by
  rv_block mapped
  simp only [stack]
  refine ⟨Spend.rvSlot access top (by decide) (by decide) (by decide), ?_⟩
  rw [size]
  by_cases len : bytes.length = 23
  · rw [len, ite_eq_right (by decide)]
    obtain ⟨read, view⟩ := candidate len
    generalize h : put _ 9 _ = regs
    have rsp : regs 2 = sp := by rw [← h]; exact stack
    obtain ⟨t, path, pc, top', g, dst, flag, ptr, mem⟩ :=
      inspectHash mapped ex access top rsp slot read
    subst regs
    rw [Verify.P2SH.matches_of_bytes view len] at ptr
    refine ⟨t, path, pc, top', g, dst, flag, ptr, ?_, mem⟩
    rw [ptr]
    split
    · rename_i ok
      have h := read.1
      have safe : data + 2 ≠ 0 := by
        intro zero
        have val := congrArg BitVec.toNat zero
        rw [BitVec.toNat_add] at val
        change (data.toNat + 2) % 2 ^ 64 = 0 at val
        omega
      exact iff_of_true safe ok
    · rename_i no
      exact iff_of_false (fun h => h rfl) no
  have ne : word bytes.length ≠ 23 := by
    intro eq
    apply len
    have val := congrArg BitVec.toNat eq
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at val
    exact val
  rw [ite_eq_left (by
    rw [bne_iff_ne, BitVec.add_neg_eq_sub, ne_eq, BitVec.sub_eq_iff_eq_add]
    exact ne)]
  rv_block mapped 558
  simp only [stack]
  refine ⟨Spend.rvSlot access top (by decide) (by decide) (by decide), ?_⟩
  have no : Script.isPayToScriptHash bytes = false := by simp [Script.isPayToScriptHash, len]
  rw [no]
  exact ⟨_, .refl, rfl, stack, rfl, rfl, rfl, rfl, iff_of_false (fun h => h rfl) (by decide), rfl⟩

end BtcLean.Impl.ISA.RV64.NewEngine
