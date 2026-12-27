import BtcLean.Impl.ISA.RV64.GoRuntimeAlloc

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

variable {p : Permissions} {A : GoBump writerAssert} {I : Word → Prop} {start m : Memory}
  {s t : State} {depth top n e fee e' fee' k : Nat} {base a b c : Word} {code : Array (BitVec 8)}
  {S V E : Service} {result post : State → Prop}

/-- Equal records are kept records. -/
private theorem kept_same : Kept A m m := .inl fun _ _ => rfl

/-- A write outside the records keeps them. -/
theorem kept_changes {rs : List (Word × Nat)} {out : Memory} (h : Changes rs m out)
    (off : ∀ x, A.Record x → Outside rs x) : Kept A m out :=
  .inl fun x mine => h x (off x mine)

private theorem serve {x y z : Word} (eq : plan A s = (0, ret s x y z s.mem))
    (h : post (ret s x y z s.mem)) : Served p (library A) post s :=
  (answer (result := post) eq free kept_same h).run fun _ h => .done h

private theorem slice_eq {P : Word → Prop} {ptr len cap : Word} {bytes : List UInt8}
    (h : Slice P m ptr len cap bytes) : ShaReply.argument m ptr len = bytes :=
  ShaReply.reads h.size (by have := h.room; omega) h.bytes

private theorem low_bit (x : Bool) : bit x &&& 0xff = if x then 1 else 0 := by
  cases x <;> rfl

/-- A write to the destination of a move does not touch the records. -/
theorem unwritten (u : Usable p A) {dst : Word} {k : Nat} (write : Span p.writable dst k)
    {x : Word} (mine : A.Record x) : Outside [(dst, k)] x := fun r one => by
  obtain rfl := List.mem_singleton.mp one
  dsimp only
  by_contra! inside
  have bad := write.2 _ inside
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at bad
  exact u.2.2 x mine bad

/-- The library moves bytes. -/
theorem moves (u : Usable p A) : Moves p (library A) := by
  have eq {s : State} (call : MoveCall p s) : plan A s =
      (0, ret s 0 0 0 (LegacyBuffer.move s.mem (s.regs 10) (s.regs 11) (s.regs 12))) := by
    unfold plan
    dsimp only
    rw [call.pc, ite_eq_left rfl]
  have kept {s : State} (call : MoveCall p s) : Kept A s.mem
      (LegacyBuffer.move s.mem (s.regs 10) (s.regs 11) (s.regs 12)) :=
    kept_changes (.framed (LegacyBuffer.move_frame _ _ _ _) (.head _))
      fun _ => unwritten u call.write
  refine ⟨fun s call => ready (eq call) free (kept call),
    fun s call => ⟨_, rfl, ready (eq call) free (kept call)⟩,
    fun s t call reply => ?_⟩
  obtain ⟨rfl, -⟩ := replied (eq call) reply
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The argument slots of a call hold no record. -/
theorem slots {off k : Nat} (e : GoEnter p A.strict depth top base code I start s)
    (fits : off + k ≤ top) {x : Word} (mine : A.Record x) :
    Outside [(s.regs 2 + word off, k)] x := fun r one => by
  obtain rfl := List.mem_singleton.mp one
  exact e.frame.held.off_high (e.frame.held.records x mine) fits

/-- Writes to the argument slots are an effect of the call. -/
theorem stacked {out : Memory} {off k : Nat}
    (e : GoEnter p A.strict depth top base code I start s) (fits : off + k ≤ top)
    (h : Changes [(s.regs 2 + word off, k)] s.mem out) :
    GoEffect p writerAssert A.strict (s.regs 2) [(s.regs 2 + word off, k)] 0 s.mem out :=
  .changes h fun _ => slots e fits

/-- A digest holds no record. -/
theorem owned {a : StackArea} {d : Word} {k : Nat} (h : GoOwned p A.strict a I d k m)
    {x : Word} (mine : A.Record x) : Outside [(d, k)] x := fun r one => by
  obtain rfl := List.mem_singleton.mp one
  dsimp only
  by_contra! inside
  have bad := (h.safe.2 _ inside).user
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at bad
  exact bad mine

/-- It runs the SHA-256 digest. -/
theorem sha (u : Usable p A) (enough : A.strict.charge 32 ≤ fee) :
    ShaWrites p (library A) A.strict depth fee where
  write I start msg input s e sink fits _ _ _ _ actual := by
    have frame := ShaStream.write_frame s.mem (s.regs 10) (s.regs 11) (s.regs 12)
    refine answer (n := 0) (t := ret s (s.regs 12) 0 0
      (ShaStream.write s.mem (s.regs 10) (s.regs 11) (s.regs 12))) ?_ free
      (kept_changes (.framed frame (.head _)) fun _ => owned sink.toGoOwned)
      ⟨⟨rfl, rfl, rfl⟩, sink.stream.write (by omega) actual,
        sink.toGoOwned.own (.head _) (.framed frame (.head _))⟩
    unfold plan
    dsimp only
    rw [e.pc]
    iterate 7 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  sum I start msg s e sink _ _ room := by
    obtain ⟨-, read, -, fresh, live, bytes, effect⟩ :=
      take_spec (sp := s.regs 2) (rs := [(s.regs 2 + 8, 32)]) u (enough.trans room)
        fun i => (ShaStream.finish s.mem (s.regs 10))[i]!.toBitVec
    refine answer (n := 32) (t := ret s (A.top s.mem) 32 32
      (A.take s.mem 32 fun i => (ShaStream.finish s.mem (s.regs 10))[i]!.toBitVec)) ?_
      (enough.trans room) (kept_take (enough.trans room)
        fun i => (ShaStream.finish s.mem (s.regs 10))[i]!.toBitVec)
      ⟨⟨rfl, rfl, rfl⟩, rfl, by change 32 ≤ (32 : Word).toNat; decide, read,
        fresh, live, ?_, effect.weaken enough⟩
    · unfold plan
      dsimp only
      rw [e.pc]
      iterate 8 rw [ite_eq_right (by decide)]
      rw [ite_eq_left rfl]
    refine ShaReply.reads (by rw [Sha256.sha256_length]; rfl)
      (by rw [Sha256.sha256_length]; decide) fun j hj => ?_
    refine (bytes j (by rwa [Sha256.sha256_length] at hj)).trans ?_
    rw [sink.stream.finish, getElem!_pos (Sha256.sha256 msg) j hj]
  single I start input s e fits size _ _ actual := by
    have effect := (stacked (off := 8) (k := 32) e (by decide)
      (.framed (ShaReply.framed s.mem (s.regs 10) (s.regs 11) (s.regs 2 + 8)) (.head _))).mono
      (qs := [(s.regs 2 + 8, 56)]) fun r one => by
        obtain rfl := List.mem_singleton.mp one
        exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, show 0 + 32 ≤ 56 by decide⟩
    refine answer (n := 0) (t := ret s 0 0 0
      (ShaReply.write s.mem (s.regs 10) (s.regs 11) (s.regs 2 + 8))) ?_ free
      (kept_changes (.framed (ShaReply.framed s.mem _ _ (s.regs 2 + 8)) (.head _))
        fun _ => slots (off := 8) (k := 32) e (by decide))
      ⟨⟨rfl, rfl, rfl⟩, ?_, effect⟩
    · unfold plan
      dsimp only
      rw [e.pc]
      iterate 9 rw [ite_eq_right (by decide)]
      rw [ite_eq_left rfl]
    refine ShaReply.reads (by rw [Sha256.sha256_length]; rfl)
      (by rw [Sha256.sha256_length]; decide) fun j hj => ?_
    have small : j < 32 := by rwa [Sha256.sha256_length] at hj
    change ShaReply.write _ _ _ _ _ = _
    have off : (s.regs 2 + 8 + word j - (s.regs 2 + 8)).toNat = j := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
      omega
    simp only [ShaReply.write, off, actual, dite_eq_left small]
  assertion I start s e _ _ _ _ := by
    refine answer (n := 0) (t := ret s A.table 0 0 (A.settle s.mem (A.used s.mem))) ?_ free
      (.inr (GoBump.valid_settle (min_le_left _ _) fun _ _ => rfl))
      ⟨⟨rfl, rfl, rfl⟩, (A.settled u.1).2, (GoBump.strict_effect (A.settle_effect u.1)
        fun _ => GoBump.valid_settle (min_le_left _ _) fun _ _ => rfl).weaken (Nat.zero_le _)⟩
    unfold plan
    dsimp only
    rw [e.pc]
    iterate 10 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  silent s t pc reply := by
    obtain ⟨rfl, -⟩ := reply
    unfold plan
    dsimp only
    rw [pc]
    iterate 7 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
    exact ⟨rfl, rfl⟩

/-- The channel of buffers is always empty, and the library makes a buffer. -/
theorem pool (u : Usable p A) : Wire.Pool p (library A) A.strict depth where
  recv I start s e _ _ _ := by
    refine answer (n := 0) (t := ret s 0 0 0 s.mem) ?_ free kept_same
      ⟨⟨rfl, rfl, rfl⟩, .inl (by change (0 : Word) &&& 255 = 0; decide), .refl⟩
    unfold plan
    dsimp only
    rw [e.pc]
    repeat rw [ite_eq_right (by decide)]
  send I start b s e _ _ _ _ _ _ _ _ := by
    refine answer (n := 0) (t := ret s 0 0 0 s.mem) ?_ free kept_same ⟨⟨rfl, rfl, rfl⟩, ?_⟩
    · unfold plan
      dsimp only
      rw [e.pc]
      repeat rw [ite_eq_right (by decide)]
    exact ⟨fun _ h _ => h, le_rfl, fun _ _ _ _ => rfl, fun _ h => h, fun h => h⟩
  make I start n s e type _ _ _ cap _ small room := by
    obtain ⟨lined, read, write, fresh, live, bytes, effect⟩ :=
      take_spec (sp := s.regs 2) (rs := [(s.regs 2 + 8, 24)]) u room fun _ => 0
    refine answer (plan_slice e.pc ?_) room (kept_take room fun _ => 0) ⟨⟨rfl, rfl, rfl⟩,
      ⟨fun _ => lined, read, write, fresh, live⟩, effect⟩
    rw [type, cap, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact Nat.one_mul _

private theorem parses : Ecdsa.Parses p (library A) A.strict V where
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
theorem verifies : Ecdsa.Verifies p (library A) A.strict V := by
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

private theorem classifies : Classifies p (library A) A.strict E := by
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

private theorem hashes (high : 64 ≤ A.first.toNat) : Hashes160 p (library A) A.strict e fee := by
  have eq {s : State} (pc : s.pc = btcdRV64Hash160Base) : plan A s = (0, ret s 0 0 0
      (put s.mem (s.regs 2 + word 8)
        (Hash160.hash160 (ShaReply.argument s.mem (s.regs 10) (s.regs 11))))) := by
    unfold plan
    dsimp only
    rw [pc]
    iterate 6 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  have miss {bytes : List UInt8} {s : State} (call : Hash160Call p A.strict bytes e s) {x : Word}
      (mine : A.Record x) : 20 ≤ (x - (s.regs 2 + word 8)).toNat := by
    have low : x.toNat < (s.regs 2).toNat := by
      have order := A.order
      have stop := A.stop
      have stack : A.floor + e ≤ (s.regs 2).toNat := call.stack.1
      change A.Record x at mine
      unfold GoBump.Record at mine
      omega
    have wrap := call.spill.1.1
    have even := call.aligned
    have above : 64 ≤ x.toNat := by
      have order := A.order
      change A.Record x at mine
      unfold GoBump.Record at mine
      omega
    have := x.isLt
    rw [word, BitVec.toNat_sub]
    rw [word] at wrap
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at wrap ⊢
    omega
  have kept {bytes : List UInt8} {s : State} (call : Hash160Call p A.strict bytes e s) :
      Kept A s.mem (put s.mem (s.regs 2 + word 8)
        (Hash160.hash160 (ShaReply.argument s.mem (s.regs 10) (s.regs 11)))) :=
    .inl fun x mine => by
      have := miss call mine
      rw [put, Hash160.hash160_length, ite_eq_right (by omega)]
  refine ⟨fun bytes s call _ => ready (eq call.pc) free (kept call),
    fun bytes s call _ => ⟨_, rfl, ready (eq call.pc) free (kept call)⟩,
    fun bytes s t call reply => ?_⟩
  obtain ⟨rfl, -⟩ := replied (eq call.pc) reply
  have input : ShaReply.argument s.mem (s.regs 10) (s.regs 11) = bytes :=
    ShaReply.reads call.size.1 (by have := call.size; omega) call.contents
  have length : (Hash160.hash160 bytes).length = 20 := Hash160.hash160_length bytes
  have far {x : Word} (h : 20 ≤ (x - (s.regs 2 + word 8)).toNat) :
      (ret s 0 0 0 (put s.mem (s.regs 2 + word 8)
        (Hash160.hash160 (ShaReply.argument s.mem (s.regs 10) (s.regs 11))))).mem x = s.mem x := by
    change put _ _ _ _ = _
    rw [input, put, ite_eq_right (by omega)]
  refine ⟨rfl, rfl, rfl, fun i hi => ?_, ?_, fun x _ h => far (by omega)⟩
  · change put _ _ _ _ = _
    have off : (s.regs 2 + word 8 + word i - (s.regs 2 + word 8)).toNat = i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
      omega
    rw [input, put, off, ite_eq_left (by omega)]
  have plain := GoHeap.Grown.plain (H := A.strict) (m := s.mem) fun x mine =>
    far (x := x) (miss call mine)
  exact ⟨plain.live, plain.room.trans (by omega)⟩

/-- One library meets all contracts of CHECKSIG when the check allows no cache
object. -/
theorem calls (u : Usable p A) (enough : 32 ≤ fee')
    (none : ∀ I m sc, V.allows I m sc → sc = 0) :
    OpCheckSig.Calls p (library A) A.strict S V E e' fee' where
  moves := moves u
  slices := allocates u
  hash := digests u
  tables := tables u
  digest := makes u
  sha := sha u enough
  pool := pool u
  cached _ := GoBump.strict_cached u.1
  parses := parses
  checks := SigCache.checks_nil none verifies
  boxes := boxes u
  target := targets u
  classifies := classifies

/-- One library meets all contracts of a P2SH spend, for every image that
covers the double hash, when the check allows no cache object. The runtime keeps
its records out of the first 64 bytes of memory. -/
theorem services (u : Usable p A) (high : 64 ≤ A.first.toNat)
    (covers : Digest.Covers p A.strict S e' fee') (enough : 32 ≤ fee')
    (none : ∀ I m sc, V.allows I m sc → sc = 0) :
    ScriptHash.Services p (library A) A.strict S V E e fee e' fee' k ∧
      Concats p (library A) A.strict where
  left := {
    boxes := boxes u
    tables := tables u
    grow := grows u
    make := creates u
    makes := makes u
    hash := hashes high
    covers := covers
    calls := calls u enough none }
  right := concats u

end BtcLean.Impl.ISA.RV64.Runtime
