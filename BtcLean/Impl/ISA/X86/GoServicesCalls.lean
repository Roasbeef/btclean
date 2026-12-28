import BtcLean.Impl.ISA.X86.GoServices
import BtcLean.Impl.ISA.X86.ServedSegment

/-!
  # One library meets the contracts of btcd's CHECKSIG on x86-64

  The theorem about opcodeCheckSig assumes twelve contracts for library calls.
  If two of them contradicted each other, the theorem would say nothing. The
  library of simple functions meets all of them at once.

  Checked claims:
  * For every arena and every image, one library and one view of the heap meet
    all contracts of the opcode.
  * This library also keeps the segment base.
-/

namespace BtcLean.Impl.ISA.X86.Services

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Ecdsa (Slice)
open BtcLean.Impl.ISA.Spend (keyParses signatureParses)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {A : GoBump writerAssert} {I : Word → Prop} {start m : Memory}
  {s : State} {depth top n fee : Nat} {base a b c : Word} {code : Array (BitVec 8)}
  {result post : State → Prop}

/-- The records can be read, and the arena can also be written. -/
def Usable (p : Permissions) (A : GoBump writerAssert) : Prop :=
  (∀ x, A.Record x → p.readable x) ∧ ∀ x : Word, A.low ≤ x.toNat → x.toNat < A.low + 8 * A.size →
    p.readable x ∧ p.writable x

private theorem answer {t : State} (eq : next A s = t) (h : result t) :
    Answers (library A) s result := ⟨trivial, ⟨_, rfl⟩, fun _ same => by rwa [same, eq]⟩

private theorem serve {t : State} (eq : next A s = t) (h : post t) :
    Served p (library A) post s := (answer (result := post) eq h).run fun _ h => .done h

private theorem back (e : GoEnter p A.heap depth top base code I start s) :
    Back s (ret s a b c m) := ⟨rfl, rfl, rfl, e.run.low, e.run.high⟩

private theorem slice_eq {P : Word → Prop} {ptr len cap : Word} {bytes : List UInt8}
    (h : Slice P m ptr len cap bytes) : ShaReply.argument m ptr len = bytes :=
  ShaReply.reads h.size (by have := h.room; omega) h.bytes

private theorem copies : Copies p (library A) A.heap := fun I start s e _ _ _ =>
  answer (t := ret s 0 0 0 (LegacyBuffer.move s.mem (s.regs 0) (s.regs 3) (s.regs 1)))
    (by unfold next; dsimp only; rw [e.run.pc, ite_eq_left rfl]) ⟨back e, rfl⟩

private theorem compares : Compares p (library A) A.heap := by
  intro I start s a b e _ size even left right sa sb
  have small : a.length < 2 ^ 64 := by rw [← size]; exact (s.regs 1).isLt
  have len : s.regs 1 = word a.length := by
    rw [← size, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have x : ShaReply.argument s.mem (s.regs 0) (s.regs 1) = a := ShaReply.reads len small sa
  have y : ShaReply.argument s.mem (s.regs 3) (s.regs 1) = b :=
    ShaReply.reads (by rw [even]; exact len) (by omega) sb
  refine answer (by
    unfold next
    dsimp only
    rw [e.run.pc, ite_eq_right (by decide), ite_eq_left rfl]) ⟨back e, rfl, ?_⟩
  change (bit (decide (ShaReply.argument s.mem (s.regs 0) (s.regs 1) =
    ShaReply.argument s.mem (s.regs 3) (s.regs 1)))).truncate 8 = _
  simp only [x, y]
  by_cases same : a = b <;> simp [bit, same]

private theorem slices (u : Usable p A) : Slices p (library A) A.heap depth := by
  intro k len cap I start s e type _ _ _ capAt _ small room
  have spec := A.take_spec (C := writerAssert) (p := p) (m := s.mem) (n := k.width * cap)
    (sp := s.regs 4) (rs := [(s.regs 4 + 8, 24)]) u.1 u.2 room fun _ => 0
  obtain ⟨lined, read, write, free, live, zero, effect⟩ := spec
  have cap_eq : (s.regs 1).toNat = cap := by
    rw [capAt, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine answer (t := ret s (A.top s.mem) (word (k.width * cap)) (word (k.width * cap))
    (A.take s.mem (k.width * cap) fun _ => 0)) ?_
    ⟨back e, ⟨⟨read, write, free, live⟩, fun _ => lined, zero⟩, effect⟩
  unfold next
  dsimp only
  rw [e.run.pc]
  iterate 2 rw [ite_eq_right (by decide)]
  rw [ite_eq_left rfl, type, width_eq, cap_eq]

private theorem made (u : Usable p A)
    (e : GoEnter p A.heap depth 16 btcdAMD64NewObjectBase btcdAMD64NewObject I start s)
    (size : object (s.regs 0) = n) (room : A.heap.charge n ≤ A.heap.room s.mem) :
    Answers (library A) s (GoType.Made p A.heap n s) := by
  have spec := A.take_spec (C := writerAssert) (p := p) (m := s.mem) (n := n)
    (sp := s.regs 4) (rs := [(s.regs 4 + 8, 8)]) u.1 u.2 room fun _ => 0
  obtain ⟨lined, read, write, free, live, zero, effect⟩ := spec
  refine answer (t := ret s (A.top s.mem) (word n) (word n) (A.take s.mem n fun _ => 0)) ?_
    ⟨back e, fun _ => lined, read, write, free, live, zero, effect⟩
  unfold next
  dsimp only
  rw [e.run.pc]
  iterate 3 rw [ite_eq_right (by decide)]
  rw [ite_eq_left rfl, size]

/-- A copy of three words holds the same words. -/
theorem copied {out : Memory} {src dst : Word} {off : Nat}
    (h : ∀ i, i < 24 → out (dst + word i) = m (src + word i)) (fits : off + 8 ≤ 24) :
    readLE out (dst + word off) 8 = readLE m (src + word off) 8 := by
  have part (k : Nat) (le : k ≤ 8) :
      readLE out (dst + word off) k = readLE m (src + word off) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have byte := h (off + k) (by omega)
      rw [word, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at byte
      rw [readLE, readLE, ih (by omega)]
      exact congrArg (fun b : BitVec 8 => readLE m (src + word off) k |||
        (b.zeroExtend 64 <<< (8 * k))) byte
  exact part 8 le_rfl

private theorem boxes (u : Usable p A) : Boxes p (library A) A.heap depth := by
  intro I start code ptr len s e _ _ _ _ err room
  have spec := A.take_spec (C := writerAssert) (p := p) (m := s.mem) (n := 24)
    (sp := s.regs 4) (rs := [(s.regs 4 + 8, 16)]) u.1 u.2 room fun i => s.mem (s.regs 3 + word i)
  obtain ⟨lined, read, write, free, live, bytes, effect⟩ := spec
  have zero (a : Word) : a + word 0 = a := BitVec.add_zero a
  have first := copied (off := 0) bytes (by decide)
  rw [zero, zero] at first
  have near : skip (A.top s.mem) (s.regs 4) = 0 := by
    have deep := e.frame.held.deep
    have stop := A.stop.1
    change A.floor + depth ≤ (s.regs 4).toNat at deep
    change 8 * 3 ≤ 8 * (A.size - A.used s.mem) at room
    refine ite_eq_left (.inl ?_)
    rw [GoBump.top, word, BitVec.toNat_ofNat]
    have := Nat.mod_le (A.low + 8 * A.used s.mem) (2 ^ 64)
    omega
  refine answer (t := ret s (A.top s.mem) 0 0
    (A.take s.mem 24 fun i => s.mem (s.regs 3 + word i))) ?_
    ⟨back e, ⟨lined, ⟨read, write, free, live⟩, first.trans err.1,
      (copied (off := 8) bytes (by decide)).trans err.2.1,
      (copied (off := 16) bytes (by decide)).trans err.2.2⟩, effect⟩
  unfold next
  dsimp only
  rw [e.run.pc]
  iterate 4 rw [ite_eq_right (by decide)]
  rw [ite_eq_left rfl, near]
  simp only [Nat.zero_add, Nat.sub_zero, zero]

/-- Writes to the argument slots are an effect of the call. -/
private theorem stacked {out : Memory} {off k : Nat}
    (e : GoEnter p A.heap depth top base code I start s) (fits : off + k ≤ top)
    (h : Changes [(s.regs 4 + word off, k)] s.mem out) :
    GoEffect p writerAssert A.heap (s.regs 4) [(s.regs 4 + word off, k)] 0 s.mem out :=
  .changes h fun x mine r one => by
    obtain rfl := List.mem_singleton.mp one
    exact e.frame.held.off_high (e.frame.held.records x mine) fits

private theorem legal_cap : 32 ≤ (word 32).toNat ∧ (word 32).toNat < 2 ^ 63 := by
  rw [show (word 32).toNat = 32 from rfl]
  omega

private theorem sha (u : Usable p A) (enough : A.heap.charge 32 ≤ fee) :
    ShaWrites p (library A) A.heap depth fee where
  write I start msg input s e sink fits _ _ _ _ actual := by
    have frame := ShaStream.write_frame s.mem (s.regs 0) (s.regs 3) (s.regs 1)
    refine answer (t := ret s (s.regs 1) 0 0
      (ShaStream.write s.mem (s.regs 0) (s.regs 3) (s.regs 1))) ?_
      ⟨back e, sink.stream.write (by omega) actual,
        sink.toGoOwned.own (.head _) (.framed frame (.head _))⟩
    unfold next
    dsimp only
    rw [e.run.pc]
    iterate 5 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  sum I start msg s e sink _ _ room := by
    have spec := A.take_spec (C := writerAssert) (p := p) (m := s.mem) (n := 32)
      (sp := s.regs 4) (rs := [(s.regs 4 + 8, 32)]) u.1 u.2 (enough.trans room)
      fun i => (ShaStream.finish s.mem (s.regs 0))[i]!.toBitVec
    obtain ⟨-, read, -, free, live, bytes, effect⟩ := spec
    refine answer (t := ret s (A.top s.mem) (word 32) (word 32)
      (A.take s.mem 32 fun i => (ShaStream.finish s.mem (s.regs 0))[i]!.toBitVec)) ?_
      ⟨back e, rfl, legal_cap, read, free, live, ?_,
        effect.weaken enough⟩
    · unfold next
      dsimp only
      rw [e.run.pc]
      iterate 6 rw [ite_eq_right (by decide)]
      rw [ite_eq_left rfl]
    refine ShaReply.reads (by rw [Sha256.sha256_length]; rfl)
      (by rw [Sha256.sha256_length]; decide) fun j hj => ?_
    refine (bytes j (by rwa [Sha256.sha256_length] at hj)).trans ?_
    rw [sink.stream.finish, getElem!_pos (Sha256.sha256 msg) j hj]
  single I start input s e fits size _ _ actual := by
    have effect := (stacked (off := 8) (k := 32) e (by decide)
      (.framed (ShaReply.framed s.mem (s.regs 0) (s.regs 3) (s.regs 4 + 8)) (.head _))).mono
      (qs := [(s.regs 4 + 8, 56)]) fun r one => by
        obtain rfl := List.mem_singleton.mp one
        exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, show 0 + 32 ≤ 56 by decide⟩
    refine answer (t := ret s 0 0 0
      (ShaReply.write s.mem (s.regs 0) (s.regs 3) (s.regs 4 + 8))) ?_ ⟨back e, ?_, effect⟩
    · unfold next
      dsimp only
      rw [e.run.pc]
      iterate 7 rw [ite_eq_right (by decide)]
      rw [ite_eq_left rfl]
    refine ShaReply.reads (by rw [Sha256.sha256_length]; rfl)
      (by rw [Sha256.sha256_length]; decide) fun j hj => ?_
    have small : j < 32 := by rwa [Sha256.sha256_length] at hj
    change ShaReply.write _ _ _ _ _ = _
    have off : (s.regs 4 + 8 + word j - (s.regs 4 + 8)).toNat = j := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
      omega
    simp only [ShaReply.write, off, actual, dite_eq_left small]
  assertion I start s e _ _ _ _ := by
    refine answer (t := ret s A.table 0 0 (A.settle s.mem (A.used s.mem))) ?_
      ⟨back e, (A.settled u.1).2, (A.settle_effect u.1).weaken (Nat.zero_le _)⟩
    unfold next
    dsimp only
    rw [e.run.pc]
    iterate 8 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  silent s t pc reply := by
    have eq : t = next A s := reply
    unfold next at eq
    dsimp only at eq
    rw [pc] at eq
    iterate 5 rw [ite_eq_right (by decide)] at eq
    rw [ite_eq_left rfl] at eq
    subst eq
    exact ⟨rfl, rfl⟩

private theorem pool : Wire.Pool p (library A) A.heap depth where
  recv I start s e _ _ _ := by
    refine answer (t := ret s 0 0 0 s.mem) ?_ ⟨back e, .inl rfl, .refl⟩
    unfold next
    dsimp only
    rw [e.run.pc]
    iterate 22 rw [ite_eq_right (by decide)]
  send I start b s e _ _ _ _ _ _ _ := by
    refine answer (t := ret s 0 0 0 s.mem) ?_ ⟨back e, ?_⟩
    · unfold next
      dsimp only
      rw [e.run.pc]
      iterate 22 rw [ite_eq_right (by decide)]
    exact ⟨fun _ h _ => h, le_rfl, fun _ _ _ _ => rfl, fun _ h => h, fun h => h⟩

private theorem low_bit (x : Bool) : (bit x).truncate 8 = (if x then 1 else 0 : BitVec 8) := by
  cases x <;> rfl

private theorem keys : SigParse.Parses p (library A) A.heap depth fee I start
    btcdAMD64ECDSAPubKeyParsesBase btcdAMD64ECDSAPubKeyParses keyParses := by
  intro bytes s e slice _ _
  refine serve (t := ret s (bit (keyParses (ShaReply.argument s.mem (s.regs 0) (s.regs 3))))
    0 0 s.mem) ?_ ⟨back e, ?_, GoEffect.refl.weaken (Nat.zero_le _)⟩
  · unfold next
    dsimp only
    rw [e.run.pc]
    iterate 9 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  rw [slice_eq slice]
  exact low_bit _

private theorem signatures : SigParse.Parses p (library A) A.heap depth fee I start
    btcdAMD64ECDSASignatureParsesBase btcdAMD64ECDSASignatureParses signatureParses := by
  intro bytes s e slice _ _
  refine serve (t := ret s (bit (signatureParses (ShaReply.argument s.mem (s.regs 0) (s.regs 3))))
    0 0 s.mem) ?_ ⟨back e, ?_, GoEffect.refl.weaken (Nat.zero_le _)⟩
  · unfold next
    dsimp only
    rw [e.run.pc]
    iterate 10 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  rw [slice_eq slice]
  exact low_bit _

private theorem verifies : Ecdsa.Verifies p (library A) A.heap depth fee I start := by
  intro key der msg s e keyAt derAt msgAt _ _ _ _
  refine serve (t := ret s (bit (Secp256k1.Ecdsa.verifyEncoded false
    (ShaReply.argument s.mem (s.regs 0) (s.regs 3)) (ShaReply.argument s.mem (s.regs 7) (s.regs 6))
    (ShaReply.argument s.mem (s.regs 9) (s.regs 10)))) 0 0 s.mem) ?_
    ⟨back e, ?_, GoEffect.refl.weaken (Nat.zero_le _)⟩
  · unfold next
    dsimp only
    rw [e.run.pc]
    iterate 11 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  rw [slice_eq keyAt, slice_eq derAt, slice_eq msgAt]
  exact low_bit _

private theorem classifies : Classifies p (library A) A.heap depth fee I start := by
  intro s e _ _ _ _ _ _
  refine serve (t := ret s (bit (s.regs 0 = btcdAMD64ErrorITabBase)) 0 0 s.mem) ?_
    ⟨back e, ?_, GoEffect.refl.weaken (Nat.zero_le _)⟩
  · unfold next
    dsimp only
    rw [e.run.pc]
    iterate 12 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  refine (low_bit _).trans ?_
  simp only [decide_eq_true_eq]

/-- One library meets all contracts of the opcode, for every stack allowance
and every allowance of the heap that covers a digest. -/
theorem calls (u : Usable p A) {fee shaFee checkFee askFee : Nat} (enough : 32 ≤ shaFee) :
    OpCheckSig.Calls p (library A) A.heap depth fee shaFee checkFee askFee I start where
  copies := copies
  compares := compares
  slices := slices u
  makes k _ _ _ e type _ _ room := made u e (by rw [type, object_eq]) room
  targets _ _ _ e type _ _ room := made u e (by rw [type]; decide) room
  boxes := boxes u
  sha := sha u enough
  pool := pool
  keys := keys
  signatures := signatures
  verifies := verifies
  classifies := classifies

/-- The library keeps the segment base. -/
theorem steady (A : GoBump writerAssert) : Steady (library A) := by
  rintro s _ - rfl
  unfold next
  dsimp only
  simp only [apply_ite State.fsBase, ret, added, ite_self]

end BtcLean.Impl.ISA.X86.Services
