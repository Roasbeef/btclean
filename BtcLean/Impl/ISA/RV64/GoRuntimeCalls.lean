import BtcLean.Impl.ISA.RV64.GoRuntimeHash
import BtcLean.Impl.ISA.RV64.HashRoutines

/-!
  # One library meets the contracts of a P2SH spend on RV64

  The theorems about btcd's P2SH path assume contracts for library calls. If two
  of them contradicted each other, the theorems would say nothing. The library
  of simple functions meets all of them at once.

  Checked claims:
  * For every arena, one library and one view of the heap meet all contracts of
    the opcodes, of the script list and of string concatenation.
-/

namespace BtcLean.Impl.ISA.RV64.Runtime

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Ecdsa (Slice)
open BtcLean.Impl.ISA.Spend (keyParses signatureParses)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {own : Library} {p : Permissions} {A : GoBump writerAssert} {I : Word → Prop}
  {start m : Memory} {s t : State} {depth top n e fee e' fee' k : Nat} {base a b c : Word}
  {code : Array (BitVec 8)} {S V E : Service} {result post : State → Prop}

private theorem serve {x y z : Word} (eq : plan A s = some (0, ret s x y z s.mem))
    (h : post (ret s x y z s.mem)) : Served p (library own p A) post s :=
  (answer (result := post) eq free kept_same h).run fun _ h => .done h

private theorem slice_eq {P : Word → Prop} {ptr len cap : Word} {bytes : List UInt8}
    (h : Slice P m ptr len cap bytes) : ShaReply.argument m ptr len = bytes :=
  ShaReply.reads h.size (by have := h.room; omega) h.bytes

private theorem low_bit (x : Bool) : bit x &&& 0xff = if x then 1 else 0 := by
  cases x <;> rfl

/-- The library moves bytes. -/
theorem moves (u : Usable p A) : Moves p (library own p A) := by
  have eq {s : State} (call : MoveCall p s) : plan A s =
      some (0, ret s 0 0 0 (LegacyBuffer.move s.mem (s.regs 10) (s.regs 11) (s.regs 12))) := by
    unfold plan
    dsimp only
    rw [call.pc, ite_eq_left rfl]
  have kept {s : State} (call : MoveCall p s) : Kept p A s.mem
      (LegacyBuffer.move s.mem (s.regs 10) (s.regs 11) (s.regs 12)) :=
    kept_range u (.framed (LegacyBuffer.move_frame _ _ _ _) (.head _)) call.write
  refine ⟨fun s call => ready (eq call) free (kept call),
    fun s call => ⟨_, planned (eq call) free (kept call)⟩,
    fun s t call reply => ?_⟩
  obtain ⟨rfl, -⟩ := replied (eq call) reply
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- It runs the SHA-256 digest. -/
theorem sha (u : Usable p A) (deep : 840 ≤ depth) (runs : Performs own p A.strict)
    (enough : A.strict.charge 32 ≤ fee) : ShaWrites p (library own p A) A.strict depth fee where
  write I start msg input s e sink fits size room legal source clear actual := by
    refine hash_answer runs (.write e sink fits size room legal source clear deep)
      fun t reply => ?_
    obtain ⟨-, stream, effect⟩ := reply.write e.pc
    have count : (s.regs 12).toNat = input.length := by
      rw [size, word, BitVec.toNat_ofNat]
      omega
    have at_ := stream msg sink.stream (by omega)
    rw [sliced, actual] at at_
    exact ⟨reply.back, at_, effect⟩
  sum I start msg s e sink fits nil room := by
    refine hash_answer runs (.sum e sink fits nil (enough.trans room) deep) fun t reply => ?_
    obtain ⟨size, cap, read, fresh, live, bytes, effect⟩ := reply.sum e.pc
    exact ⟨reply.back, size, cap, read, fresh, live, bytes.trans sink.stream.finish,
      effect.weaken enough⟩
  single I start input s e fits size room legal source actual := by
    refine hash_answer runs (.single (.inl e.pc) ⟨by decide, fun _ => le_rfl⟩ e.even e.frame fits
      size room legal source deep) fun t reply => ?_
    obtain ⟨bytes, effect⟩ := reply.sha256 e.pc
    rw [sliced, actual] at bytes
    exact ⟨reply.back, bytes, effect⟩
  assertion I start s e _ _ _ _ := by
    refine answer (n := 0) (t := ret s A.table 0 0 (A.settle s.mem (A.used s.mem))) ?_ free
      (kept_settle (min_le_left _ _))
      ⟨⟨rfl, rfl, rfl⟩, (A.settled u.1).2, (GoBump.strict_effect (A.settle_effect u.1)
        fun _ => GoBump.valid_settle (min_le_left _ _) fun _ _ => rfl).weaken (Nat.zero_le _)⟩
    unfold plan
    dsimp only
    rw [e.pc]
    iterate 10 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  silent s t pc reply :=
    ((runs.replied s t (reply.1 (hash_unplanned (by simp [pc])))).write pc).1

/-- The channel of buffers is always empty, and the library makes a buffer. -/
theorem pool (u : Usable p A) : Wire.Pool p (library own p A) A.strict depth where
  recv I start s e _ _ _ := by
    refine answer (n := 0) (t := ret s 0 0 0 s.mem) ?_ free kept_same
      ⟨⟨rfl, rfl, rfl⟩, .inl (by change (0 : Word) &&& 255 = 0; decide), .refl⟩
    unfold plan
    dsimp only
    rw [e.pc]
    repeat rw [ite_eq_right (by decide)]
    rw [ite_eq_left (by decide)]
  send I start b s e _ _ _ _ _ _ _ _ := by
    refine answer (n := 0) (t := ret s 0 0 0 s.mem) ?_ free kept_same ⟨⟨rfl, rfl, rfl⟩, ?_⟩
    · unfold plan
      dsimp only
      rw [e.pc]
      repeat rw [ite_eq_right (by decide)]
      rw [ite_eq_left (by decide)]
    exact ⟨fun _ h _ => h, le_rfl, fun _ _ _ _ => rfl, fun _ h => h, fun h => h⟩
  make I start n s e type _ _ _ cap _ small room := by
    obtain ⟨lined, read, write, fresh, live, bytes, effect⟩ :=
      take_spec (sp := s.regs 2) (rs := [(s.regs 2 + 8, 24)]) u room fun _ => 0
    refine answer (plan_slice e.pc ?_) room (kept_take u room fun _ => 0) ⟨⟨rfl, rfl, rfl⟩,
      ⟨fun _ => lined, read, write, fresh, live⟩, effect⟩
    rw [type, cap, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact Nat.one_mul _

private theorem parses : Ecdsa.Parses p (library own p A) A.strict V where
  key c bytes s e := by
    refine serve (x := bit (keyParses (ShaReply.argument s.mem (s.regs 10)
      (s.regs 11)))) (y := 0) (z := 0) ?_ ⟨e.back, e.stack, e.thread, ?_,
      ⟨fun _ h => h, Nat.le_add_right _ _⟩, fun _ _ _ => rfl⟩
    · unfold plan
      dsimp only
      rw [e.pc]
      iterate 11 rw [ite_eq_right (by decide)]
      rw [ite_eq_left rfl]
    rw [slice_eq e.bytesAt]
    exact low_bit _
  signature c bytes s e := by
    refine serve (x := bit (signatureParses (ShaReply.argument s.mem (s.regs 10)
      (s.regs 11)))) (y := 0) (z := 0) ?_ ⟨e.back, e.stack, e.thread, ?_,
      ⟨fun _ h => h, Nat.le_add_right _ _⟩, fun _ _ _ => rfl⟩
    · unfold plan
      dsimp only
      rw [e.pc]
      iterate 12 rw [ite_eq_right (by decide)]
      rw [ite_eq_left rfl]
    rw [slice_eq e.bytesAt]
    exact low_bit _

/-- It verifies ECDSA signatures. -/
theorem verifies : Ecdsa.Verifies p (library own p A) A.strict V := by
  intro c key der msg s e
  refine serve (x := bit (Secp256k1.Ecdsa.verifyEncoded false
    (ShaReply.argument s.mem (s.regs 10) (s.regs 11))
    (ShaReply.argument s.mem (s.regs 13) (s.regs 14))
    (ShaReply.argument s.mem (s.regs 16) (s.regs 17)))) (y := 0) (z := 0) ?_
    ⟨e.back, e.stack, e.thread, ?_, ⟨fun _ h => h, Nat.le_add_right _ _⟩, fun _ _ _ => rfl⟩
  · unfold plan
    dsimp only
    rw [e.pc]
    iterate 13 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  rw [slice_eq e.keyAt, slice_eq e.derAt, slice_eq e.msgAt]
  exact low_bit _

private theorem classifies : Classifies p (library own p A) A.strict E := by
  intro sp thread back tag value target s e
  refine serve (x := bit (s.regs 10 = btcdRV64ErrorITabBase)) (y := 0) (z := 0) ?_
    ⟨e.link, e.stack, e.goroutine, ?_, ⟨fun _ h => h, Nat.le_add_right _ _⟩, fun _ _ _ _ => rfl⟩
  · unfold plan
    dsimp only
    rw [e.pc]
    iterate 14 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  refine (low_bit _).trans ?_
  simp only [decide_eq_true_eq, e.source.1]

/-- It runs Hash160. -/
theorem hashes (deep : 840 ≤ e) (runs : Performs own p A.strict) :
    Hashes160 p (library own p A) A.strict e fee := by
  have asked {bytes : List UInt8} {s : State} (call : Hash160Call p A.strict bytes e s) :
      Answers (library own p A) s fun t => HashReplied p A.strict s t := by
    obtain ⟨I, start, frame⟩ := call.frame
    exact hash_answer runs (.single (.inr (.inr (.inr call.pc))) ⟨le_rfl, fun pc =>
      absurd (call.pc.symm.trans pc) (by decide)⟩ call.even frame call.small call.size.1
      call.size.2.1 call.size.2.2 call.source deep) fun _ h => h
  refine ⟨fun bytes s call _ => (asked call).1, fun bytes s call _ => (asked call).2.1,
    fun bytes s t call reply => ?_⟩
  have reply := (asked call).2.2 t reply
  obtain ⟨digest, effect⟩ := reply.hash160 call.pc
  have input : sliced s 10 11 = bytes :=
    ShaReply.reads call.size.1 (by have := call.small; omega) call.contents
  rw [input] at digest
  exact ⟨reply.back.1, reply.back.2.1, reply.back.2.2,
    Digest.digest_bytes digest (Hash160.hash160_length _), (effect.weaken (Nat.zero_le _)).grown,
    fun x safe off => effect.kept x safe fun r one => by
      obtain rfl := List.mem_singleton.mp one
      exact off⟩

/-- One library meets all contracts of CHECKSIG if CheckSignature meets its
contract. -/
theorem calls (u : Usable p A) (deep : 840 ≤ e') (runs : Performs own p A.strict)
    (enough : 32 ≤ fee')
    (checks : SigCache.Checks p (library own p A) A.strict V) :
    OpCheckSig.Calls p (library own p A) A.strict S V E e' fee' where
  moves := moves u
  slices := allocates u
  hash := digests u
  tables := tables u
  digest := makes u
  sha := sha u deep runs enough
  pool := pool u
  cached _ := GoBump.strict_cached u.1
  parses := parses
  checks := checks
  boxes := boxes u
  target := targets u
  classifies := classifies

/-- One library meets all contracts of a P2SH spend, for every image that
covers the double hash, if CheckSignature meets its contract. -/
theorem services (u : Usable p A) (deep : 840 ≤ e ∧ 840 ≤ e') (runs : Performs own p A.strict)
    (covers : Digest.Covers p A.strict S e' fee') (enough : 32 ≤ fee')
    (checks : SigCache.Checks p (library own p A) A.strict V) :
    ScriptHash.Services p (library own p A) A.strict S V E e fee e' fee' k ∧
      Concats p (library own p A) A.strict where
  left := {
    boxes := boxes u
    tables := tables u
    grow := grows u
    make := creates u
    makes := makes u
    hash := hashes deep.1 runs
    covers := covers
    calls := calls u deep.2 runs enough checks }
  right := concats u

end BtcLean.Impl.ISA.RV64.Runtime
