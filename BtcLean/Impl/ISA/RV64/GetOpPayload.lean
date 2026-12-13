import BtcLean.Impl.ISA.RV64.GetOpParseAccess
import BtcLean.Impl.ISA.Core.Area
import BtcLean.Impl.ISA.RV64.Tactic
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # The RV64 GetScriptOp payload check

  GetSigOpCount requests no payload copy. Once the opcode and length
  have been read, the machine checks the remaining distance with SUBW
  followed by an unsigned comparison. A four-byte length whose top bit
  is set sign-extends to a large unsigned value.

  Checked claims:
  * A short payload returns zero at the guard check with opcode 255.
  * A complete payload reaches the vector test. With null output the
    reader advances the iterator and publishes the opcode. Otherwise
    it reaches the capacity check with the exact span to copy.
  * A supplied map checks the cursor advance and opcode store.
-/

namespace BtcLean.Impl.ISA.RV64.GetOp

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word extend_small word_signed)

set_option maxRecDepth 8192

/-- The reader retains its references, the output argument, the
guard pointer and all unsaved registers required by the caller. -/
def HeldAt (vec : Word) (w : Area) (initial r : Nat → Word) : Prop :=
  r 2 = w.sp ∧ r 8 = w.iter ∧ r 12 = w.dst ∧ r 13 = vec ∧
  r 18 = initial 18 ∧ r 3 = initial 3 ∧ r 4 = initial 4 ∧
  r 24 = initial 24 ∧ r 25 = initial 25 ∧ r 26 = initial 26 ∧ r 27 = initial 27

/-- At the guard check, the opcode, iterator and result word represent
the Lean token read. Disjoint reads retain their original values. -/
def AtGuard (vec : Word) (base : Word) (w : Area) (initial : Nat → Word) (m : Memory)
    (p : Word) (bytes : List UInt8) (s : State) : Prop :=
  s.pc = base + 222 ∧ HeldAt vec w initial s.regs ∧ w.Kept m s.mem ∧
    ReadResult bytes p (readLE s.mem w.iter 8) (readLE s.mem w.dst 4) (s.regs 10)

/-- The counter requests the null-output specialization. -/
abbrev Held := HeldAt 0

/-- The counter reaches the guard check without requesting a copy. -/
abbrev Done := AtGuard 0

/-- With a non-null output vector the reader either reaches the guard
after a failure or non-push, or checks capacity for a complete push.
The latter case records the entire push and the remaining input. -/
def Parsed (vec base : Word) (w : Area) (initial : Nat → Word) (m : Memory)
    (p : Word) (bytes : List UInt8) (s : State) : Prop :=
  (AtGuard vec base w initial m p bytes s ∧
    (vec = 0 ∨ s.regs 10 = 0 ∨ ∃ op tail, bytes = op :: tail ∧ 78 < op.toNat)) ∨
  (vec ≠ 0 ∧ s.pc = base + 118 ∧ HeldAt vec w initial s.regs ∧
    ∃ op tail k n, bytes = op :: tail ∧ op.toNat ≤ 78 ∧
      Payload op tail k n ∧ n ≤ (tail.drop k).length ∧
      w.Fields m s.mem (p + word (1 + k)) 0xff ∧ s.regs 19 = word op.toNat ∧
      s.regs 9 = p + word (1 + k) ∧ s.regs 14 = word n ∧ s.regs 20 = word n)

variable {vec base p stop q : Word} {w : Area} {m heap : Memory}
  {initial : Nat → Word} {bytes tail : List UInt8} {op : UInt8} {k n : Nat}

/-- A null argument rules out the copy branch. -/
theorem withoutCopyWithAccess {mode : Option Permissions} {s : State}
    (h : ArrivesWith mode s (Parsed 0 base w initial m p bytes)) :
    ArrivesWith mode s (Done base w initial m p bytes) := by
  obtain ⟨t, run, done | copy⟩ := h
  · exact ⟨t, run, done.1⟩
  · exact (copy.1 rfl).elim

/-- A null argument rules out the copy branch. -/
theorem withoutCopy {s : State} (h : Arrives s (Parsed 0 base w initial m p bytes)) :
    Arrives s (Done base w initial m p bytes) :=
  withoutCopyWithAccess (mode := none) h

/-- At a successful guard check, a null destination or an ordinary opcode
means the caller needs no payload bytes. -/
theorem noPushWithAccess {mode : Option Permissions} {s : State}
    (why : vec = 0 ∨ ∃ op tail, bytes = op :: tail ∧ 78 < op.toNat)
    (done : ArrivesWith mode s (AtGuard vec base w initial m p bytes)) :
    ArrivesWith mode s (Parsed vec base w initial m p bytes) := by
  obtain ⟨t, run, result⟩ := done
  exact ⟨t, run, .inl ⟨result, why.imp_right Or.inr⟩⟩

/-- At a successful guard check, a null destination or an ordinary opcode
means the caller needs no payload bytes. -/
theorem noPush {s : State}
    (why : vec = 0 ∨ ∃ op tail, bytes = op :: tail ∧ 78 < op.toNat)
    (done : Arrives s (AtGuard vec base w initial m p bytes)) :
    Arrives s (Parsed vec base w initial m p bytes) :=
  noPushWithAccess (mode := none) why done

/-- The reader reaches the guard with a zero result and checks the fetch
when execution permissions are supplied. -/
theorem rejectAtWithAccess {mode : Option Permissions}
    (ex : Need mode (fun p => TextAccess p base coreRV64GetOp.size))
    (r : Nat → Word) (layout : w.Layout base coreRV64GetOp m p stop bytes)
    (held : HeldAt vec w initial r) (fields : w.Fields m heap q 0xff)
    (result : ReadResult bytes p q 0xff 0) :
    ArrivesWith mode ⟨base + 220, r, heap⟩ (Parsed vec base w initial m p bytes) := by
  have hm := layout.mapped fields.1
  rv_block hm 222
  refine ⟨_, .refl, .inl ⟨⟨rfl, held, fields.1, ?_⟩, .inr (.inl rfl)⟩⟩
  dsimp only
  rw [fields.2.1, fields.2.2]
  exact result

/-- The false branch reaches the common exit without changing either output. -/
theorem rejectAt (r : Nat → Word) (layout : w.Layout base coreRV64GetOp m p stop bytes)
    (held : HeldAt vec w initial r) (fields : w.Fields m heap q 0xff)
    (result : ReadResult bytes p q 0xff 0) :
    Arrives ⟨base + 220, r, heap⟩ (Parsed vec base w initial m p bytes) :=
  rejectAtWithAccess (mode := none) (by simp [Need])
    r layout held fields result

/-- The false branch reaches the common exit without changing either output. -/
theorem reject (r : Nat → Word) (layout : w.Layout base coreRV64GetOp m p stop bytes)
    (held : Held w initial r) (fields : w.Fields m heap q 0xff)
    (result : ReadResult bytes p q 0xff 0) :
    Arrives ⟨base + 220, r, heap⟩ (Done base w initial m p bytes) := by
  exact withoutCopy (rejectAt _ layout held fields result)

/-- The reader publishes the opcode and success word with the supplied
fetch and output permissions. -/
theorem publishAtWithAccess {mode : Option Permissions}
    (ex : Need mode (fun p => TextAccess p base coreRV64GetOp.size))
    (write : Need mode (fun a => DataAccess a.writable w.dst 4))
    (r : Nat → Word) (layout : w.Layout base coreRV64GetOp m p stop bytes)
    (held : HeldAt vec w initial r) (fields : w.Fields m heap q 0xff)
    (code : r 19 = word op.toNat) (result : ReadResult bytes p q (word op.toNat) 1) :
    ArrivesWith mode ⟨base + 186, r, heap⟩ (AtGuard vec base w initial m p bytes) := by
  have hm := layout.mapped fields.1
  rv_block hm
  rw [held.2.2.1, code]
  refine ⟨write, ?_⟩
  have final := fields.commit layout.1 op
  have image := layout.mapped final.1
  rv_block image
  refine ⟨_, .refl, rfl, held, final.1, ?_⟩
  dsimp only
  rw [final.2.1, final.2.2]
  exact result

/-- The successful branch stores the decoded opcode in the caller's
four-byte field and sets a0 to one. -/
theorem publishAt (r : Nat → Word) (layout : w.Layout base coreRV64GetOp m p stop bytes)
    (held : HeldAt vec w initial r) (fields : w.Fields m heap q 0xff)
    (code : r 19 = word op.toNat) (result : ReadResult bytes p q (word op.toNat) 1) :
    Arrives ⟨base + 186, r, heap⟩ (AtGuard vec base w initial m p bytes) :=
  publishAtWithAccess (mode := none) (by simp [Need]) (by simp [Need])
    r layout held fields code result

/-- The successful branch stores the decoded opcode in the caller's
four-byte field and sets a0 to one. -/
theorem publish (r : Nat → Word) (layout : w.Layout base coreRV64GetOp m p stop bytes)
    (held : Held w initial r) (fields : w.Fields m heap q 0xff)
    (code : r 19 = word op.toNat) (result : ReadResult bytes p q (word op.toNat) 1) :
    Arrives ⟨base + 186, r, heap⟩ (Done base w initial m p bytes) := by
  exact publishAt _ layout held fields code result

private theorem large_word (lim : n < 2 ^ 32) :
    n ≤ (((word n).truncate 32).signExtend 64).toNat := by
  have low (v : BitVec 32) : v.zeroExtend 64 ≤ v.signExtend 64 := by bv_decide
  have h := (BitVec.le_def.mp (low ((word n).truncate 32)))
  rw [BitVec.toNat_setWidth_of_le (by decide)] at h
  change n < 4294967296 at lim
  simpa [word, BitVec.truncate, Nat.mod_eq_of_lt lim] using h

/-- The reader compares the remaining length with the payload, checking
all accesses through rejection, null-output success or capacity selection. -/
theorem parsePayloadWithAccess {mode : Option Permissions}
    (ex : Need mode (fun p => TextAccess p base coreRV64GetOp.size))
    (access : Need mode (fun a => ParseAccess a w p (op :: tail).length))
    (r : Nat → Word) (layout : w.Layout base coreRV64GetOp m p stop (op :: tail))
    (held : HeldAt vec w initial r) (fields : w.Fields m heap (p + word (1 + k)) 0xff)
    (push : vec ≠ 0 → op.toNat ≤ 78)
    (payload : Payload op tail k n) (code : r 19 = word op.toNat)
    (atData : r 9 = p + word (1 + k)) (last : r 11 = stop)
    (len : r 14 = ((word n).truncate 32).signExtend 64) :
    ArrivesWith mode ⟨base + 98, r, heap⟩ (Parsed vec base w initial m p (op :: tail)) := by
  have hm := layout.mapped fields.1
  have full := layout.view fields.1
  have rest : ScriptRange heap (p + word (1 + k)) stop (tail.drop k) := by
    have fit := payload.2.1
    have view := full.drop (show 1 + k ≤ (op :: tail).length by simp; omega)
    simpa only [Nat.add_comm 1, List.drop_succ_cons] using view
  have small := rest.bound
  rv_block hm
  rw [last, atData, rest.subw, word_signed (by omega), ite_eq_right (by simp)]
  rv_block hm
  rw [len]
  by_cases fits : n ≤ (tail.drop k).length
  · have le : ¬ (word (tail.drop k).length).toNat < (word n).toNat := by
      rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : (tail.drop k).length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
      omega
    rw [extend_small (by omega), decide_eq_false le, ite_eq_right (by decide : false ≠ true)]
    rv_block hm
    have shift : (word n <<< 32) >>> 32 = word n := by
      have shiftSmall (v : Word) (bound : v < 0x100000000) : (v <<< 32) >>> 32 = v := by
        bv_decide
      apply shiftSmall
      change (word n).toNat < 2 ^ 32
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [held.2.2.2.1]
    by_cases null : vec = 0
    · rw [ite_eq_left (by simp [null])]
      rv_block hm
      rw [len, extend_small (by omega), shift, held.2.1, atData]
      refine ⟨fun a h => (access a h).advance, ?_⟩
      apply noPushWithAccess (.inl null)
      exact publishAtWithAccess ex (fun a h => (access a h).publish) _ layout held
        (fields.advance layout.1 _) code (payload.complete fits)
    · rw [ite_eq_right (by simpa using null)]
      refine ⟨_, .refl, .inr ⟨null, rfl, held, op, tail, k, n, rfl, push null,
        payload, fits, fields, code, atData, ?_, ?_⟩⟩
      · exact len.trans (extend_small (by omega))
      · change (r 14 <<< 32) >>> 32 = word n
        rw [len, extend_small (by omega), shift]
  · have lt : (word (tail.drop k).length).toNat <
        (((word n).truncate 32).signExtend 64).toNat := by
      apply lt_of_lt_of_le _ (large_word payload.2.2.1)
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [decide_eq_true lt, ite_eq_left rfl]
    exact rejectAtWithAccess ex _ layout held fields (payload.short (by omega))

/-- At the shared payload branch, the unsigned comparison rejects
exactly the lengths that exceed the bytes left after the header. -/
theorem parsePayload (r : Nat → Word) (layout : w.Layout base coreRV64GetOp m p stop (op :: tail))
    (held : HeldAt vec w initial r) (fields : w.Fields m heap (p + word (1 + k)) 0xff)
    (push : vec ≠ 0 → op.toNat ≤ 78)
    (payload : Payload op tail k n) (code : r 19 = word op.toNat)
    (atData : r 9 = p + word (1 + k)) (last : r 11 = stop)
    (len : r 14 = ((word n).truncate 32).signExtend 64) :
    Arrives ⟨base + 98, r, heap⟩ (Parsed vec base w initial m p (op :: tail)) :=
  parsePayloadWithAccess (mode := none) (by simp [Need]) (by simp [Need])
    r layout held fields push payload code atData last len

/-- At the shared payload branch, the unsigned comparison rejects
exactly the lengths that exceed the bytes left after the header. -/
theorem payload (r : Nat → Word) (layout : w.Layout base coreRV64GetOp m p stop (op :: tail))
    (held : Held w initial r) (fields : w.Fields m heap (p + word (1 + k)) 0xff)
    (payload : Payload op tail k n) (code : r 19 = word op.toNat)
    (atData : r 9 = p + word (1 + k)) (last : r 11 = stop)
    (len : r 14 = ((word n).truncate 32).signExtend 64) :
    Arrives ⟨base + 98, r, heap⟩ (Done base w initial m p (op :: tail)) := by
  exact withoutCopy (parsePayload _ layout held fields (fun h => (h rfl).elim)
    payload code atData last len)

end BtcLean.Impl.ISA.RV64.GetOp
