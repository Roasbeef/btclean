import BtcLean.Impl.ISA.X86.AnnexCalls
import BtcLean.Impl.ISA.X86.BufferCalls
import BtcLean.Impl.ISA.X86.BufferScripts
import BtcLean.Impl.ISA.X86.ErrorCalls
import BtcLean.Impl.ISA.X86.LoopLibrary
import BtcLean.Impl.ISA.X86.SchnorrCalls

/-!
  # The library also serves a Taproot spend on x86-64

  The proofs of BIP341's signature hash and of btcd's Taproot verifier assume
  contracts for the buffer, for the wire writers, for the tagged hash and for the
  BIP340 package. If two of these contracts contradicted each other, the
  theorems would say nothing. The model of the Go runtime meets all of them.

  Checked claims:
  * The library that meets all contracts of the script loop also meets the
    contracts of the buffer, of the annex closure and of the BIP340 package.
-/

namespace BtcLean.Impl.ISA.X86.Services

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {A : GoBump writerAssert} {I : Word → Prop} {start first m : Memory}
  {s t : State} {depth d top fee most : Nat} {base a b c o ptr cap : Word}
  {code : Array (BitVec 8)} {result : State → Prop} {msg input : List UInt8}

private theorem back (e : GoEnter p A.heap depth top base code I start s) :
    Back s (ret s a b c m) := ⟨rfl, rfl, rfl, e.run.low, e.run.high⟩

/-- An entry point that has no earlier reply. -/
def Late (base : Word) : Prop :=
  base ≠ btcdAMD64GrowSliceBase ∧ base ≠ btcdAMD64ConcatString4Base ∧
    base ≠ btcdAMD64GrowSliceBufBase ∧ base ≠ btcdAMD64MoveSliceNoScanBase ∧
      base ≠ btcdAMD64NewObjectBase

/-- The replies to a Taproot spend are replies of the library. A wire writer must not
have a digest as its first argument. -/
theorem taproot_own (late : Late base) (pc : s.pc = base)
    (sink : ToDigest s → base ≠ btcdAMD64WriteVarBytesBase ∧ base ≠ btcdAMD64WriteTxOutBase)
    (eq : taprootReply A s = some t) (h : result t) : Answers (loopLibrary A) s result := by
  refine Library.over_own (eq ▸ ?_) h
  subst pc
  obtain ⟨grow, join, buffer, move, make⟩ := late
  unfold loopReply programReply
  rw [ite_eq_right fun both => grow both.1, ite_eq_right join,
    ite_eq_right fun both => grow both.1, ite_eq_right buffer, ite_eq_right move,
    ite_eq_right fun both => make both.1,
    ite_eq_right fun both => (sink both.2).1 both.1,
    ite_eq_right fun both => (sink both.2).2 both.1]

/-- The method table of a buffer is not the one of a digest. -/
private theorem no_digest (table : s.regs 0 = btcdAMD64WriterITabBase)
    (image : Mapped btcdAMD64WriterITabBase btcdAMD64WriterITab s.mem) : ¬ToDigest s := by
  intro same
  rw [ToDigest, table] at same
  have read := Btcd.RiscV.Text.readText (by decide) image 24 8 (by decide)
  exact absurd (read.symm.trans same) (by decide +kernel)

/-- The library answers a call with an append to a buffer. -/
private theorem append (u : Usable p A) (bound : most < 2 ^ 62) (price : A.heap.charge most ≤ fee)
    (late : Late base) (pc : s.pc = base)
    (sink : ToDigest s → base ≠ btcdAMD64WriteVarBytesBase ∧ base ≠ btcdAMD64WriteTxOutBase)
    (own : GoBuffer p A.heap ⟨s.regs 4, d, top⟩ I first o ptr cap msg s.mem)
    (few : msg.length + input.length ≤ most) (room : fee ≤ A.heap.room s.mem)
    (rs : List (Word × Nat)) (ends : ∀ x y m, Back s (ret s x y 0 m))
    (eq : taprootReply A s = some (ret s a 0 0 (enlarge A s.mem o input)))
    (next : ∀ t, Back s t ∧ t.regs 0 = a ∧ t.regs 3 = 0 →
      Appends p A.heap o ptr cap (msg ++ input) s.mem t.mem →
      GoEffect p writerAssert A.heap (s.regs 4) ((o, 40) :: rs) fee s.mem t.mem → result t) :
    Answers (loopLibrary A) s result := by
  have cheap : A.heap.charge (msg.length + input.length) ≤ A.heap.charge most := by
    change 8 * ((_ + 7) / 8) ≤ 8 * ((most + 7) / 8)
    omega
  have done := enlarge_spec (rs := rs) u own (input := input) (by omega) (by omega)
  exact taproot_own late pc sink eq
    (next _ ⟨ends _ _ _, rfl, rfl⟩ done.1 (done.2.weaken (by omega)))

/-- The library appends to a buffer. -/
theorem buffer_services (u : Usable p A) (bound : most < 2 ^ 62)
    (price : A.heap.charge most ≤ fee) (enough : 32 ≤ fee) :
    BufferCalls p (loopLibrary A) A.heap depth most fee where
  byte I start first ptr cap msg s e own few room := by
    refine append u bound price (by unfold Late; decide) e.run.pc (fun _ => by decide) own
      (input := [UInt8.ofBitVec ((s.regs 3).truncate 8)]) few room _ (fun _ _ _ => back e) ?_
      fun t h grow effect => ⟨h.1, h.2.1, grow, effect⟩
    unfold taprootReply
    rw [e.run.pc, ite_eq_left rfl]
  write I start first ptr cap msg input s e own few room size _ _ _ actual := by
    refine append u bound price (by unfold Late; decide) e.run.pc (fun _ => by decide) own few
      room _
      (a := s.regs 1) (fun _ _ _ => back e) ?_ fun t h grow effect => ⟨h.1, h.2.2, grow, effect⟩
    unfold taprootReply
    dsimp only
    rw [e.run.pc, actual, ite_eq_right (by decide), ite_eq_left rfl]
  tagged I start input s e tag _ _ _ _ _ _ _ size _ _ actual _ room := by
    have text : holding s.mem (s.regs 7) = input := by rw [holding, size, actual]
    obtain ⟨-, read, write, free, live, digest, effect⟩ := digest_spec (s := s) (sp := s.regs 4)
      (rs := [(s.regs 4 + 8, 48)]) u (Secp256k1.taggedHash_length "TapSighash" input)
      (enough.trans room)
    refine taproot_own (by unfold Late; decide) e.run.pc (fun _ => by decide)
      (t := digestAt A s _) ?_
      ⟨back e, read, write, free, live, digest, effect.weaken enough⟩
    unfold taprootReply
    dsimp only
    rw [e.run.pc, text, tag, show tagName btcdAMD64TapSighashTextBase = "TapSighash" by decide]
    iterate 6 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]

/-- The library serves the four writers. -/
theorem script_services (u : Usable p A) (bound : most < 2 ^ 62)
    (price : A.heap.charge most ≤ fee) :
    BufferScripts p (loopLibrary A) A.heap depth most fee where
  script I start first ptr cap msg input s e itab image own few _ _ _ _ _ actual room := by
    refine append u bound price (by unfold Late; decide) e.run.pc
      (fun one => absurd one (no_digest itab image))
      own few room _ (fun _ _ _ => back e) ?_
      fun t h grow effect => ⟨h.1, h.2.1, grow, effect⟩
    unfold taprootReply
    dsimp only
    rw [e.run.pc, actual]
    iterate 5 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  output I start first ptr cap msg s e itab image own _ _ few room _ _ _ _ _ := by
    refine append u bound price (by unfold Late; decide) e.run.pc
      (fun one => absurd one (no_digest itab image))
      own few room _ (fun _ _ _ => back e) ?_
      fun t h grow effect => ⟨h.1, h.2.1, grow, effect⟩
    unfold taprootReply
    dsimp only
    rw [e.run.pc]
    iterate 4 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  outpoint I start first ptr cap msg s e _ _ own _ _ few room _ _ _ := by
    refine append u bound price (by unfold Late; decide) e.run.pc (fun _ => by decide) own
      (input := ShaReply.argument s.mem (s.regs 6) 36) (by simpa [ShaReply.argument] using few) room
      _ (fun _ _ _ => back e) ?_ fun t h grow effect => ⟨h.1, h.2.1, grow, effect⟩
    unfold taprootReply
    dsimp only
    rw [e.run.pc]
    iterate 3 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  number I start first ptr cap msg s e _ _ own _ _ _ _ few room _ _ _ := by
    refine append u bound price (by unfold Late; decide) e.run.pc (fun _ => by decide) own
      (input := ShaReply.argument s.mem (s.regs 8) 4) (by simpa [ShaReply.argument] using few) room
      _ (fun _ _ _ => back e) ?_ fun t h grow effect => ⟨h.1, h.2.1, grow, effect⟩
    unfold taprootReply
    dsimp only
    rw [e.run.pc]
    iterate 2 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]

/-- The library serves the closure for the annex. -/
theorem annex_services (u : Usable p A) (enough : 32 ≤ fee) :
    AnnexCalls p (loopLibrary A) A.heap depth most fee where
  hash I start input s e _ _ _ _ actual room := by
    obtain ⟨some', read, write, free, live, digest, effect⟩ := digest_spec (s := s) (sp := s.regs 4)
      (rs := [(s.regs 4 + 8, 24)]) u (Sha256.sha256_length input) (enough.trans room)
    refine taproot_own (by unfold Late; decide) e.run.pc (fun _ => by decide)
      (t := digestAt A s _) ?_
      ⟨back e, some', rfl, rfl, read, write, free, live, digest, effect.weaken enough⟩
    unfold taprootReply
    dsimp only
    rw [e.run.pc, actual]
    iterate 7 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]

private theorem bit_zero {b : Bool} : bit (!b) = 0 ↔ b = true := by cases b <;> decide

private theorem bit_low {b : Bool} : bit b &&& 0xff = if b then 1 else 0 := by cases b <;> rfl

/-- The library serves the calls of the BIP340 package. -/
theorem schnorr_services : SchnorrCalls p (loopLibrary A) A.heap depth most fee where
  key I start key s e slice _ _ _ := by
    refine taproot_own (by unfold Late; decide) e.run.pc (fun _ => by decide)
      (t := ret s 0 (bit (!Schnorr.keyParses key)) 0 s.mem) ?_
      ⟨back e, bit_zero, GoEffect.refl.weaken (Nat.zero_le _)⟩
    unfold taprootReply
    dsimp only
    rw [e.run.pc, slice.bytes]
    iterate 8 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  sig I start sig s e slice _ _ := by
    refine taproot_own (by unfold Late; decide) e.run.pc (fun _ => by decide)
      (t := ret s (bit (!Schnorr.sigParses sig)) 0 0 s.mem) ?_
      ⟨back e, bit_zero, GoEffect.refl.weaken (Nat.zero_le _)⟩
    unfold taprootReply
    dsimp only
    rw [e.run.pc, slice.bytes]
    iterate 9 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  verify I start key sig hash s e one two three _ _ _ _ _ := by
    refine taproot_own (by unfold Late; decide) e.run.pc (fun _ => by decide)
      (t := ret s (bit (Secp256k1.Schnorr.verify key hash sig)) 0 0 s.mem) ?_
      ⟨back e, bit_low, GoEffect.refl.weaken (Nat.zero_le _)⟩
    unfold taprootReply
    dsimp only
    rw [e.run.pc, one.bytes, two.bytes, three.bytes]
    iterate 10 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]

/-- A library that boxes the errors of the engine also boxes this one. -/
theorem error_services {lib : Library} {H : GoHeap} (h : Boxes p lib H d) : ErrorCalls p lib H d :=
  fun I start s e type image read source room => by
    obtain ⟨ready, some', all⟩ := h I start _ _ _ s e type image read source ⟨rfl, rfl, rfl⟩ room
    exact ⟨ready, some', fun t back => ⟨(all t back).1, (all t back).2.2⟩⟩

end BtcLean.Impl.ISA.X86.Services
