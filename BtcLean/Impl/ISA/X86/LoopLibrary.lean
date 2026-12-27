import BtcLean.Impl.ISA.ProgramImages
import BtcLean.Impl.ISA.SavedStackImages
import BtcLean.Impl.ISA.SegwitImages
import BtcLean.Impl.ISA.ShaStreamExtend
import BtcLean.Impl.ISA.X86.GoServicesHash
import BtcLean.Impl.ISA.X86.HashLibrary
import BtcLean.Impl.ISA.X86.LoopRuntime
import BtcLean.Impl.ISA.X86.TaprootReplies

/-!
  # One library meets the contracts of btcd's script loop on x86-64

  The theorem about the loop assumes contracts for all library calls of all
  opcodes. The model of the Go runtime for the hash opcodes gets replies for two
  more calls: a longer array of words and the join of four strings. It also gets the
  replies that only a witness program needs.

  Checked claims:
  * For every usable arena, one library and one view of the heap meet all
    contracts of the loop.
-/

namespace BtcLean.Impl.ISA.X86.Services

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Ecdsa (Slice)
open BtcLean.Impl.ISA.Spend (keyParses signatureParses)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (Fees Runtime fourSize)

/-- The writer in the first two registers is a digest. -/
def ToDigest (s : State) : Prop := readLE s.mem (s.regs 0 + 24) 8 = writerAssert.write

instance {s : State} : Decidable (ToDigest s) := inferInstanceAs (Decidable (_ = _))

/-- The replies that only a witness program needs. They are a new array of bytes for the growth
of a buffer, three calls that move the bytes of a P2PKH script, an array of three bytes, the
two wire writers of the BIP143 hash, and the calls of a Taproot spend. -/
def programReply (A : GoBump writerAssert) (s : State) : Option State :=
  if s.pc = btcdAMD64GrowSliceBase ∧ s.regs 6 = btcdAMD64ByteTypeBase ∧ s.regs 1 = 0 then
    some (ret s (A.top s.mem) (s.regs 3) (s.regs 3) (A.take s.mem (s.regs 3).toNat fun _ => 0))
  else if s.pc = btcdAMD64GrowSliceBase ∧ s.regs 6 = btcdAMD64ByteTypeBase then
    some (ret s (A.top s.mem) 23 24 (A.take s.mem 24 fun i => s.mem (s.regs 0 + word i)))
  else if s.pc = btcdAMD64GrowSliceBufBase then
    some (ret s (s.regs 8) 25 32 (LegacyBuffer.move s.mem (s.regs 8) (s.regs 0) 23))
  else if s.pc = btcdAMD64MoveSliceNoScanBase then
    some (ret s (A.top s.mem) 25 32 (A.take s.mem 32 fun i => s.mem (s.regs 3 + word i)))
  else if s.pc = btcdAMD64NewObjectBase ∧ s.regs 0 = btcdAMD64Bytes3TypeBase then
    some (ret s (A.top s.mem) 0 0 (A.take s.mem 3 fun _ => 0))
  else if s.pc = btcdAMD64WriteVarBytesBase ∧ ToDigest s then
    some (ret s 0 0 0 (ShaStream.extend s.mem (s.regs 3)
      (Script.Sighash.serializeScriptCode (ShaReply.argument s.mem (s.regs 7) (s.regs 6)))))
  else if s.pc = btcdAMD64WriteTxOutBase ∧ ToDigest s then
    some (ret s 0 0 0 (ShaStream.extend s.mem (s.regs 3)
      (Serialize.Codec.encode (Spend.TxRead.output s.mem (s.regs 6)))))
  else taprootReply s

/-- The replies for a longer array of words and for the join of four strings.
The longer array has a quarter more words and one more. The joined string has
unspecified bytes, so the model stores zeros. -/
def loopReply (A : GoBump writerAssert) (s : State) : Option State :=
  if s.pc = btcdAMD64GrowSliceBase ∧ s.regs 6 = btcdAMD64IntTypeBase then
    let words := (s.regs 1).toNat + 1
    let cap := words + (s.regs 1).toNat / 4
    some (ret s (A.top s.mem) (word words) (word cap)
      (A.take s.mem (8 * cap) fun i => s.mem (s.regs 0 + word i)))
  else if s.pc = btcdAMD64ConcatString4Base then
    some (ret s (A.top s.mem) 0 0 (A.take s.mem (fourSize s.regs) fun _ => 0))
  else programReply A s

/-- The model of the runtime with these replies. -/
def loopLibrary (A : GoBump writerAssert) : Library := .over (loopReply A) (hashLibrary A)

variable {p : Permissions} {A : GoBump writerAssert} {I : Word → Prop} {start m : Memory}
  {s t : State} {depth top fee : Nat} {base a b c : Word} {code : Array (BitVec 8)}
  {result : State → Prop} {P : Word → Prop}

/-- An entry point without a new reply. The allocator is not one of them. -/
def Quiet (base : Word) : Prop :=
  base ≠ btcdAMD64GrowSliceBase ∧ base ≠ btcdAMD64ConcatString4Base ∧
    base ≠ btcdAMD64GrowSliceBufBase ∧ base ≠ btcdAMD64MoveSliceNoScanBase ∧
      base ≠ btcdAMD64WriteVarBytesBase ∧ base ≠ btcdAMD64WriteTxOutBase ∧
        base ∉ taprootEntries

/-- The model of the hash opcodes serves these calls. The type of a new object is
not the array of three bytes. -/
theorem no_loop (pc : s.pc = base) (far : Quiet base)
    (type : base = btcdAMD64NewObjectBase → s.regs 0 ≠ btcdAMD64Bytes3TypeBase) :
    loopReply A s = none := by
  subst pc
  obtain ⟨grow, join, buffer, move, script, output, rest⟩ := far
  unfold loopReply programReply
  rw [ite_eq_right fun both => grow both.1, ite_eq_right join,
    ite_eq_right fun both => grow both.1, ite_eq_right fun both => grow both.1,
    ite_eq_right buffer, ite_eq_right move,
    ite_eq_right fun both => type both.1 both.2, ite_eq_right fun both => script both.1,
    ite_eq_right fun both => output both.1, no_taproot rest]

/-- The entry points where the library for CHECKSIG gives the reply. -/
private def Plain (base : Word) : Prop :=
  (base ≠ btcdAMD64Ripemd160Base ∧ base ≠ btcdAMD64Sha1SumBase ∧ base ≠ btcdAMD64Hash160Base ∧
    base ≠ btcdAMD64NewObjectBase) ∧ Quiet base

private theorem same_loop (pc : s.pc = base) (far : Quiet base ∧ base ≠ btcdAMD64NewObjectBase) :
    loopReply A s = none := no_loop pc far.1 fun eq => absurd eq far.2

/-- The other calls have the reply of the library for CHECKSIG. -/
private theorem pass (pc : s.pc = base) (far : Plain base) (h : Answers (library A) s result) :
    Answers (loopLibrary A) s result :=
  Library.over_pass (same_loop pc ⟨far.2, far.1.2.2.2⟩) (Library.over_pass (no_reply pc far.1) h)

private theorem answer (pc : s.pc = base) (far : Plain base) (eq : next A s = t) (h : result t) :
    Answers (loopLibrary A) s result :=
  pass pc far ⟨trivial, ⟨_, rfl⟩, fun _ same => by rwa [same, eq]⟩

private theorem back (e : GoEnter p A.heap depth top base code I start s) :
    Back s (ret s a b c m) := ⟨rfl, rfl, rfl, e.run.low, e.run.high⟩

private theorem slice_eq {P : Word → Prop} {ptr len cap : Word} {bytes : List UInt8}
    (h : Slice P m ptr len cap bytes) : ShaReply.argument m ptr len = bytes :=
  ShaReply.reads h.size (by have := h.room; omega) h.bytes

private theorem low_bit (x : Bool) : (bit x).truncate 8 = (if x then 1 else 0 : BitVec 8) := by
  cases x <;> rfl

/-- The library answers whether a public key parses. -/
theorem key_answers {bytes : List UInt8} (e : GoEnter p A.heap depth 32
    btcdAMD64ECDSAPubKeyParsesBase btcdAMD64ECDSAPubKeyParses I start s)
    (slice : Slice P s.mem (s.regs 0) (s.regs 3) (s.regs 1) bytes) :
    Answers (loopLibrary A) s fun t => Back s t ∧
      (t.regs 0).truncate 8 = (if keyParses bytes then 1 else 0 : BitVec 8) ∧
      GoEffect p writerAssert A.heap (s.regs 4) [(s.regs 4 + 8, 24)] fee s.mem t.mem := by
  refine answer e.run.pc (by unfold Plain Quiet; decide)
    (t := ret s (bit (keyParses (ShaReply.argument s.mem (s.regs 0) (s.regs 3)))) 0 0 s.mem) ?_
    ⟨back e, ?_, GoEffect.refl.weaken (Nat.zero_le _)⟩
  · unfold next
    dsimp only
    rw [e.run.pc]
    iterate 9 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  rw [slice_eq slice]
  exact low_bit _

/-- The library answers whether a signature parses. -/
theorem signature_answers {bytes : List UInt8} (e : GoEnter p A.heap depth 32
    btcdAMD64ECDSASignatureParsesBase btcdAMD64ECDSASignatureParses I start s)
    (slice : Slice P s.mem (s.regs 0) (s.regs 3) (s.regs 1) bytes) :
    Answers (loopLibrary A) s fun t => Back s t ∧
      (t.regs 0).truncate 8 = (if signatureParses bytes then 1 else 0 : BitVec 8) ∧
      GoEffect p writerAssert A.heap (s.regs 4) [(s.regs 4 + 8, 24)] fee s.mem t.mem := by
  refine answer e.run.pc (by unfold Plain Quiet; decide)
    (t := ret s (bit (signatureParses (ShaReply.argument s.mem (s.regs 0) (s.regs 3)))) 0 0 s.mem)
    ?_ ⟨back e, ?_, GoEffect.refl.weaken (Nat.zero_le _)⟩
  · unfold next
    dsimp only
    rw [e.run.pc]
    iterate 10 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  rw [slice_eq slice]
  exact low_bit _

/-- The library answers whether an ECDSA signature is valid. -/
theorem verify_answers {key der msg : List UInt8} (e : GoEnter p A.heap depth 80
    btcdAMD64ECDSAVerifyBase btcdAMD64ECDSAVerify I start s)
    (keyAt : Slice P s.mem (s.regs 0) (s.regs 3) (s.regs 1) key)
    (derAt : Slice P s.mem (s.regs 7) (s.regs 6) (s.regs 8) der)
    (msgAt : Slice P s.mem (s.regs 9) (s.regs 10) (s.regs 11) msg) :
    Answers (loopLibrary A) s fun t => Back s t ∧
      (t.regs 0).truncate 8 = Ecdsa.verdict key der msg ∧
      GoEffect p writerAssert A.heap (s.regs 4) [(s.regs 4 + 8, 72)] fee s.mem t.mem := by
  refine answer e.run.pc (by unfold Plain Quiet; decide)
    (t := ret s (bit (Secp256k1.Ecdsa.verifyEncoded
    false (ShaReply.argument s.mem (s.regs 0) (s.regs 3))
    (ShaReply.argument s.mem (s.regs 7) (s.regs 6))
    (ShaReply.argument s.mem (s.regs 9) (s.regs 10)))) 0 0 s.mem) ?_
    ⟨back e, ?_, GoEffect.refl.weaken (Nat.zero_le _)⟩
  · unfold next
    dsimp only
    rw [e.run.pc]
    iterate 11 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  rw [slice_eq keyAt, slice_eq derAt, slice_eq msgAt]
  exact low_bit _

/-- The library answers whether an error is one of the script engine. -/
theorem error_answers (e : GoEnter p A.heap depth 40 btcdAMD64ErrorsAsBase btcdAMD64ErrorsAs I
    start s) : Answers (loopLibrary A) s fun t => Back s t ∧
      (t.regs 0).truncate 8 = (if s.regs 0 = btcdAMD64ErrorITabBase then 1 else 0 : BitVec 8) ∧
      GoEffect p writerAssert A.heap (s.regs 4) [(s.regs 7, 24), (s.regs 4 + 8, 32)] fee s.mem
        t.mem := by
  refine answer e.run.pc (by unfold Plain Quiet; decide)
    (t := ret s (bit (s.regs 0 = btcdAMD64ErrorITabBase)) 0 0 s.mem) ?_
    ⟨back e, ?_, GoEffect.refl.weaken (Nat.zero_le _)⟩
  · unfold next
    dsimp only
    rw [e.run.pc]
    iterate 12 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  refine (low_bit _).trans ?_
  simp only [decide_eq_true_eq]

private theorem objects (pc : s.pc = btcdAMD64NewObjectBase)
    (type : s.regs 0 ≠ btcdAMD64Bytes3TypeBase) (h : Answers (hashLibrary A) s result) :
    Answers (loopLibrary A) s result :=
  Library.over_pass (no_loop pc (by unfold Quiet; decide) fun _ => type) h

private theorem sums (u : Usable p A) (enough : 32 ≤ fee) :
    ShaCalls p (loopLibrary A) A.heap depth fee := by
  have old := (hash_services (d := depth) (depth := depth) u enough).2.1
  have go {base : Word} {top : Nat} {code : Array (BitVec 8)} {I : Word → Prop} {start : Memory}
      {s : State} {result : State → Prop} (e : GoEnter p A.heap depth top base code I start s)
      (far : Quiet base ∧ base ≠ btcdAMD64NewObjectBase)
      (h : Answers (hashLibrary A) s result) : Answers (loopLibrary A) s result :=
    Library.over_pass (same_loop e.run.pc far) h
  exact {
    write := fun I start msg input s e h1 h2 h3 h4 h5 h6 h7 =>
      go e (by unfold Quiet; decide) (old.write I start msg input s e h1 h2 h3 h4 h5 h6 h7)
    sum := fun I start msg s e h1 h2 h3 h4 =>
      go e (by unfold Quiet; decide) (old.sum I start msg s e h1 h2 h3 h4)
    single := fun I start input s e h1 h2 h3 h4 h5 =>
      go e (by unfold Quiet; decide) (old.single I start input s e h1 h2 h3 h4 h5)
    assertion := fun I start s e h1 h2 h3 h4 =>
      go e (by unfold Quiet; decide) (old.assertion I start s e h1 h2 h3 h4) }

private theorem grows (u : Usable p A) : GrowsWords p (loopLibrary A) A.heap depth := by
  intro n I start s e _ size _ small type _ _ _ room
  have count : (s.regs 1).toNat = n := by
    rw [size, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨lined, read, write, free, live, bytes, effect⟩ := A.take_spec (C := writerAssert)
    (p := p) (m := s.mem) (n := 8 * (n + 1 + n / 4)) (sp := s.regs 4)
    (rs := [(s.regs 4 + 8, 40)]) u.1 u.2 ((Nat.le_add_left _ _).trans
      (room _ (by omega) (by omega) (by omega))) fun i => s.mem (s.regs 0 + word i)
  refine Library.over_own (t := ret s (A.top s.mem) (word (n + 1)) (word (n + 1 + n / 4))
    (A.take s.mem (8 * (n + 1 + n / 4)) fun i => s.mem (s.regs 0 + word i))) ?_
    ⟨back e, rfl, _, rfl, ⟨⟨by omega, by omega⟩, by omega, lined, read, write, free, live,
      fun i lt => bytes i (by omega), effect.grown⟩, effect⟩
  unfold loopReply
  dsimp only
  rw [ite_eq_left ⟨e.run.pc, type⟩, count]

private theorem joins (u : Usable p A) : Loop.JoinsFour p (loopLibrary A) A.heap depth := by
  intro I start s e _ _ _ _ _ room
  have spec := A.take_spec (C := writerAssert) (p := p) (m := s.mem) (n := fourSize s.regs)
    (sp := s.regs 4) (rs := [(s.regs 4 + 8, 72)]) u.1 u.2 room fun _ => 0
  refine Library.over_own (t := ret s (A.top s.mem) 0 0
    (A.take s.mem (fourSize s.regs) fun _ => 0)) ?_ ⟨back e, spec.2.2.2.2.2.2⟩
  unfold loopReply
  rw [ite_eq_right fun both => absurd (e.run.pc.symm.trans both.1) (by decide),
    ite_eq_left e.run.pc]

private theorem ripemd : HashRoutine p (loopLibrary A) A.heap I start
    (btcdAMD64Ripemd160Base, btcdAMD64Ripemd160) 20 depth fee Ripemd160.ripemd160 := by
  intro s bytes e size _ _ source stored short _
  have arg : ShaReply.argument s.mem (s.regs 0) (s.regs 3) = bytes :=
    ShaReply.reads size (by omega) stored
  refine Answers.run (Library.over_pass (same_loop e.run.pc (by unfold Quiet; decide))
    (Library.over_own (t := digested s (Ripemd160.ripemd160 bytes)) ?_
      (digested_spec e (Ripemd160.ripemd160_length _) (by decide) (by decide)))) fun _ h => .done h
  unfold hashReply
  dsimp only
  rw [e.run.pc, arg, ite_eq_left rfl]

private theorem sha1 : HashRoutine p (loopLibrary A) A.heap I start
    (btcdAMD64Sha1SumBase, btcdAMD64Sha1Sum) 20 depth fee Sha1.sha1 := by
  intro s bytes e size _ _ source stored short _
  have arg : ShaReply.argument s.mem (s.regs 0) (s.regs 3) = bytes :=
    ShaReply.reads size (by omega) stored
  refine Answers.run (Library.over_pass (same_loop e.run.pc (by unfold Quiet; decide))
    (Library.over_own (t := digested s (Sha1.sha1 bytes)) ?_
      (digested_spec e (Sha1.sha1_length _) (by decide) (by decide)))) fun _ h => .done h
  unfold hashReply
  dsimp only
  rw [e.run.pc, arg, ite_eq_right (by decide), ite_eq_left rfl]

/-- One library meets all contracts of the loop. The parsers, the check of a
signature and errors.As take nothing from the heap. -/
theorem loop_services (u : Usable p A) (d : Nat) :
    Runtime p (loopLibrary A) A.heap ⟨d, 32, 0, 32, 0, 0, 32⟩ := by
  have old (k : Nat) (I : Word → Prop) (start : Memory) := calls (I := I) (start := start)
    (depth := k) (fee := 0) (shaFee := 32) (checkFee := 0) (askFee := 0) u le_rfl
  have hash := hash_services (d := d) (depth := d) (fee := 32) u le_rfl
  have spend := spends (depth := d) (fee := 32) u
  exact {
    signing := fun I start => {
      copies := fun J m s e h1 h2 h3 =>
        pass e.run.pc (by unfold Plain Quiet; decide) ((old d I start).copies J m s e h1 h2 h3)
      compares := fun J m s x y e h1 h2 h3 h4 h5 h6 h7 =>
        pass e.run.pc (by unfold Plain Quiet; decide)
          ((old d I start).compares J m s x y e h1 h2 h3 h4 h5 h6 h7)
      slices := fun k len cap J m s e h1 h2 h3 h4 h5 h6 h7 h8 =>
        pass e.run.pc (by unfold Plain Quiet; decide)
          ((old d I start).slices k len cap J m s e h1 h2 h3 h4 h5 h6 h7 h8)
      makes := fun k J m s e h1 h2 h3 h4 =>
        objects e.run.pc (by rw [h1]; cases k <;> decide) (hash.2.2.2.1 k J m s e h1 h2 h3 h4)
      targets := fun J m s e type h2 h3 h4 =>
        objects e.run.pc (by rw [type]; decide)
          (Library.over_pass (no_object e.run.pc (by rw [type]; decide))
          ((old d I start).targets J m s e type h2 h3 h4))
      boxes := fun J m x ptr len s e h1 h2 h3 h4 h5 h6 =>
        pass e.run.pc (by unfold Plain Quiet; decide)
          ((old d I start).boxes J m x ptr len s e h1 h2 h3 h4 h5 h6)
      sha := { sums u le_rfl with
        silent := fun s t pc reply => by
          rw [loopLibrary, Library.over_reply (same_loop pc (by unfold Quiet; decide)), hashLibrary,
            Library.over_reply (no_reply pc (by decide))] at reply
          exact (old d I start).sha.silent s t pc reply }
      pool := {
        recv := fun J m s e h1 h2 h3 =>
          pass e.run.pc (by unfold Plain Quiet; decide) ((old d I start).pool.recv J m s e h1 h2 h3)
        send := fun J m x s e h1 h2 h3 h4 h5 h6 h7 =>
          pass e.run.pc (by unfold Plain Quiet; decide)
            ((old d I start).pool.send J m x s e h1 h2 h3 h4 h5 h6 h7) }
      keys := fun _ _ e slice _ _ => (key_answers e slice).run fun _ h => .done h
      signatures := fun _ _ e slice _ _ => (signature_answers e slice).run fun _ h => .done h
      verifies := fun _ _ _ _ e one two three _ _ _ _ =>
        (verify_answers e one two three).run fun _ h => .done h
      classifies := fun _ e _ _ _ _ _ _ => (error_answers e).run fun _ h => .done h }
    joins := fun J m s e h1 h2 h3 h4 =>
      pass e.run.pc (by unfold Plain Quiet; decide) (spend.concats J m s e h1 h2 h3 h4)
    joinsFour := joins u
    grows := grows u
    hashes := {
      create := fun J m s e h1 h2 h3 =>
        objects e.run.pc (by rw [h1]; decide) (hash.1.create J m s e h1 h2 h3)
      ripemd := fun _ _ => ripemd
      sha1 := fun _ _ => sha1 }
    sums := sums u le_rfl
    hash160 := fun J m s bytes e h1 h2 h3 h4 h5 h6 =>
      Library.over_pass (same_loop e.run.pc (by unfold Quiet; decide))
        (hash.2.2.1 J m s bytes e h1 h2 h3 h4 h5 h6) }

end BtcLean.Impl.ISA.X86.Services
