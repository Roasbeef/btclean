import BtcLean.Impl.ISA.X86.ErrorCalls
import BtcLean.Impl.ISA.X86.LoopLibrary
import BtcLean.Impl.ISA.X86.SchnorrCalls
import BtcLean.Impl.ISA.X86.TagLookup

/-!
  # The library also serves a Taproot spend on x86-64

  The proofs of BIP341's signature hash and of btcd's Taproot verifier assume
  contracts for the lookup of a tag, for the BIP340 package and for the
  conversion of an error. If two of these contracts contradicted each other, the
  theorems would say nothing. The model of the Go runtime meets all of them.

  Checked claims:
  * The library that meets all contracts of the script loop also meets the
    contract of the BIP340 package.
  * The lookup of a tag returns the value of the entry with this key.
-/

namespace BtcLean.Impl.ISA.X86.Services

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {A : GoBump writerAssert} {I : Word → Prop} {start m : Memory}
  {s t : State} {depth d top fee most : Nat} {base a b c : Word}
  {code : Array (BitVec 8)} {result : State → Prop}

private theorem back (e : GoEnter p A.heap depth top base code I start s) :
    Back s (ret s a b c m) := ⟨rfl, rfl, rfl, e.run.low, e.run.high⟩

/-- An entry point that has no earlier reply. -/
def Late (base : Word) : Prop :=
  base ≠ btcdAMD64GrowSliceBase ∧ base ≠ btcdAMD64ConcatString4Base ∧
    base ≠ btcdAMD64GrowSliceBufBase ∧ base ≠ btcdAMD64MoveSliceNoScanBase ∧
      base ≠ btcdAMD64NewObjectBase ∧ base ≠ btcdAMD64WriteVarBytesBase ∧
        base ≠ btcdAMD64WriteTxOutBase

/-- The replies to a Taproot spend are replies of the library. -/
theorem taproot_own (late : Late base) (pc : s.pc = base) (eq : taprootReply s = some t)
    (h : result t) : Answers (loopLibrary A) s result := by
  refine Library.over_own (eq ▸ ?_) h
  subst pc
  obtain ⟨grow, join, buffer, move, make, script, output⟩ := late
  unfold loopReply programReply
  rw [ite_eq_right fun both => grow both.1, ite_eq_right join,
    ite_eq_right fun both => grow both.1, ite_eq_right fun both => grow both.1,
    ite_eq_right buffer, ite_eq_right move, ite_eq_right fun both => make both.1,
    ite_eq_right fun both => script both.1, ite_eq_right fun both => output both.1]

/-- The library serves the lookup of a tag. -/
theorem look_services : Looks p (loopLibrary A) A.heap depth := by
  intro I start key s e _ _ table zero size _ _ actual
  have same {b : Word} {n : Nat} (span : Span (fun x => p.readable x ∧ I x) b n) :
      readLE s.mem b n = readLE start b n := e.frame.read (span.mono fun _ h => h.2)
  have group : readLE s.mem (s.regs 3 + 16) 8 = readLE start (s.regs 3 + 16) 8 :=
    same (table.header.field 16 8 (by decide))
  refine taproot_own (by unfold Late; decide) e.run.pc
    (t := tagAt s (readLE s.mem (s.regs 3 + 16) 8) key) ?_ ?_
  · unfold taprootReply
    dsimp only
    rw [e.run.pc, size, actual]
    iterate 6 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  unfold tagAt
  dsimp only
  split
  · rename_i j found
    have lt : j < 8 := List.mem_range.mp (List.mem_of_find?_eq_some found)
    have hit := List.find?_some found
    obtain ⟨used, hit⟩ := of_decide_eq_true hit
    have part (off n : Nat) (fits : off + n ≤ 392) := table.group.field off n fits
    rw [group] at used hit ⊢
    refine ⟨back e, part _ 32 (by omega), fun _ => ?_, .refl⟩
    rcases table.entries j lt with free | ⟨other, few, len, span, bytes, value⟩
    · have byte := e.frame.same _ ((part j 1 (by omega)).2 0 (by decide)).2
      rw [show ∀ x : Word, x + BitVec.ofNat 64 0 = x from BitVec.add_zero] at byte
      rw [show word j = BitVec.ofNat 64 j from rfl, byte] at used
      exact absurd used (Nat.not_lt.mpr free)
    rw [show readLE s.mem (_ + word (8 + 48 * j)) 8 = _ from same (part _ 8 (by omega)),
      show readLE s.mem (_ + word (8 + 48 * j + 8)) 8 = _ from same (part _ 8 (by omega))] at hit
    erw [len, e.frame.argument (by
      rw [show (word other.length).toNat = _ from Nat.mod_eq_of_lt (by omega)]
      exact span.mono fun _ h => h.2), bytes] at hit
    rw [← hit]
    exact value
  exact ⟨back e, zero, fun no => absurd rfl no, .refl⟩

private theorem bit_zero {b : Bool} : bit (!b) = 0 ↔ b = true := by cases b <;> decide

private theorem bit_low {b : Bool} : bit b &&& 0xff = if b then 1 else 0 := by cases b <;> rfl

/-- The library serves the calls of the BIP340 package. -/
theorem schnorr_services : SchnorrCalls p (loopLibrary A) A.heap depth most fee where
  key I start key s e slice _ _ _ := by
    refine taproot_own (by unfold Late; decide) e.run.pc
      (t := ret s 0 (bit (!Schnorr.keyParses key)) 0 s.mem) ?_
      ⟨back e, bit_zero, GoEffect.refl.weaken (Nat.zero_le _)⟩
    unfold taprootReply
    dsimp only
    rw [e.run.pc, slice.bytes]
    rw [ite_eq_left rfl]
  sig I start sig s e slice _ _ := by
    refine taproot_own (by unfold Late; decide) e.run.pc
      (t := ret s (bit (!Schnorr.sigParses sig)) 0 0 s.mem) ?_
      ⟨back e, bit_zero, GoEffect.refl.weaken (Nat.zero_le _)⟩
    unfold taprootReply
    dsimp only
    rw [e.run.pc, slice.bytes]
    rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  verify I start key sig hash s e one two three _ _ _ _ _ := by
    refine taproot_own (by unfold Late; decide) e.run.pc
      (t := ret s (bit (Secp256k1.Schnorr.verify key hash sig)) 0 0 s.mem) ?_
      ⟨back e, bit_low, GoEffect.refl.weaken (Nat.zero_le _)⟩
    unfold taprootReply
    dsimp only
    rw [e.run.pc, one.bytes, two.bytes, three.bytes]
    iterate 2 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]

/-- A library that boxes the errors of the engine also boxes this one. -/
theorem error_services {lib : Library} {H : GoHeap} (h : Boxes p lib H d) : ErrorCalls p lib H d :=
  fun I start s e type image read source room => by
    obtain ⟨ready, some', all⟩ := h I start _ _ _ s e type image read source ⟨rfl, rfl, rfl⟩ room
    exact ⟨ready, some', fun t back => ⟨(all t back).1, (all t back).2.2⟩⟩

end BtcLean.Impl.ISA.X86.Services
