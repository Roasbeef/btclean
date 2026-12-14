import BtcLean.Impl.ISA.X86.EngineFields
import BtcLean.Impl.ISA.RV64.P2SH

/-!
  # The inline x86-64 Go script-hash check

  When P2SH is enabled the constructor examines the locking script
  before the second allocation. The byte predicate is shared with
  the RV64 proof of Core's helper.

  Checked claims:
  * On a 23-byte candidate, the constructor checks at most the
    opcode, push length and final opcode.
  * The computed hash pointer is nonzero exactly when the script
    satisfies the independent P2SH predicate.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Verify.P2SH (matchesBytes matches_of_bytes)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m : Memory}
  {sp data fs : Word} {bytes : List UInt8} {f : Flags}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x
private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

private theorem byteEq (x : Word) (b : BitVec 8) :
    readLE m x 1 <<< 56 = b.zeroExtend 64 <<< 56 ↔ readLE m x 1 = b.zeroExtend 64 := by
  rw [readByte]
  refine ⟨?_, fun h => by rw [h]⟩
  intro h
  suffices m x = b by rw [this]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have eq := congrArg (fun w : Word => w.getLsbD (56 + i)) h
  simpa [BitVec.zeroExtend, show 56 + i < 64 by omega, show i < 64 by omega] using eq

/-- The constructor places a pointer to the 20-byte hash in R9
on a match and zero there otherwise. It preserves all registers
except R8 and R9, along with the FS base and memory. -/
theorem inspectHash (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (access : UserSpan p.readable sp 296)
    (stack : r 4 = sp + 8) (slot : readLE m (sp + 224#64) 8 = data)
    (read : UserSpan p.readable data 23) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 599, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewEngineBase + 644 ∧ t.regs 8 = data ∧
      t.regs 9 = (if matchesBytes m data then data + 2 else 0) ∧
      (∀ i, i ≠ 8 → i ≠ 9 → t.regs i = r i) ∧ t.fsBase = fs ∧ t.mem = m) := by
  x86_block mapped
  simp only [zeroAdd, addZero, stack, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [slot]
  refine ⟨by simpa using read.field 0 1 (by decide), ?_⟩
  have user : (btcdAMD64NewEngineBase + 644).toNat < 2 ^ 47 := by decide
  by_cases first : readLE m data 1 = 169
  case' pos =>
    rw [first, ite_eq_right (by decide)]
    x86_block mapped
    simp only [zeroAdd]
    refine ⟨read.field 1 1 (by decide), ?_⟩
    by_cases size : readLE m (data + 1) 1 = 20
    case' pos =>
      rw [size, ite_eq_right (by decide)]
      x86_block mapped
      simp only [zeroAdd]
      refine ⟨read.field 22 1 (by decide), ?_⟩
      by_cases last : readLE m (data + 22) 1 = 135
      case' pos =>
        rw [last, ite_eq_right (by decide)]
        x86_block mapped
        simp only [zeroAdd]
        refine ⟨user, _, .refl, rfl, rfl, ?_, ?_, rfl, rfl⟩
        · rw [matchesBytes, first, size, last]
          rfl
        · intro i h₈ h₉
          simp only [put, h₈, h₉, ↓reduceIte]
  all_goals
    rw [ite_eq_left (by rwa [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, byteEq])]
    x86_block mapped 644
    refine ⟨user, _, .refl, rfl, rfl, ?_, ?_, rfl, rfl⟩
    · simp only [matchesBytes, *, decide_false, Bool.false_and, Bool.and_false]
      rfl
    · intro i h₈ h₉
      simp only [put, h₈, h₉, ↓reduceIte]

/-- From the length test, the constructor sets R9 to the address of
the embedded hash exactly for a P2SH template. All other lengths skip
the locking bytes entirely. -/
theorem hashPointer (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (access : UserSpan p.readable sp 296)
    (stack : r 4 = sp + 8) (slot : readLE m (sp + 224#64) 8 = data)
    (size : readLE m (sp + 232#64) 8 = word bytes.length)
    (bound : bytes.length < 2 ^ 64)
    (candidate : bytes.length = 23 → UserSpan p.readable data 23 ∧
      ∀ i (hi : i < bytes.length), m (data + word i) = bytes[i].toBitVec) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 585, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NewEngineBase + 644 ∧ t.regs 8 = data ∧
      t.regs 9 = (if Script.isPayToScriptHash bytes then data + 2 else 0) ∧
      (t.regs 9 ≠ 0 ↔ Script.isPayToScriptHash bytes = true) ∧
      (∀ i, i ≠ 7 → i ≠ 8 → i ≠ 9 → t.regs i = r i) ∧ t.fsBase = fs ∧ t.mem = m) := by
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [size]
  by_cases len : bytes.length = 23
  · rw [len, ite_eq_right (by decide)]
    obtain ⟨read, contents⟩ := candidate len
    obtain ⟨user, t, path, pc, ptr, result, same, tls, mem⟩ :=
      inspectHash (r := put r 7 23) (fs := fs) (f := Flags.compare true 23 23)
        mapped ex access stack slot read
    rw [matches_of_bytes contents len] at result
    refine ⟨user, t, path, pc, ptr, result, ?_, ?_, tls, mem⟩
    · rw [result]
      split
      · rename_i ok
        refine iff_of_true ?_ ok
        intro eq
        have valid := read.1
        have val := congrArg BitVec.toNat eq
        rw [BitVec.toNat_add] at val
        change (data.toNat + 2) % 2 ^ 64 = 0 at val
        omega
      · rename_i no
        exact iff_of_false (fun h => h rfl) no
    · intro i h₇ h₈ h₉
      rw [same i h₈ h₉, put, ite_eq_right h₇]
  have ne : word bytes.length ≠ 23 := by
    intro eq
    apply len
    have val := congrArg BitVec.toNat eq
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at val
    exact val
  rw [ite_eq_left (by simpa using ne)]
  x86_block mapped 644
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  have no : Script.isPayToScriptHash bytes = false := by simp [Script.isPayToScriptHash, len]
  rw [slot, no]
  refine ⟨by change (btcdAMD64NewEngineBase + 644).toNat < 2 ^ 47; decide,
    _, .refl, rfl, rfl, rfl, iff_of_false (fun h => h rfl) (by decide), ?_, rfl, rfl⟩
  intro i h₇ h₈ h₉
  simp only [put, h₇, h₈, h₉, ↓reduceIte]

end BtcLean.Impl.ISA.X86.NewEngine
