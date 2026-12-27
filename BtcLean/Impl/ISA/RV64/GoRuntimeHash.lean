import BtcLean.Impl.ISA.LibraryOver
import BtcLean.Impl.ISA.RV64.GoRuntimeAlloc
import BtcLean.Impl.ISA.RV64.HashPerforms

/-!
  # The hash functions of the runtime model on RV64

  The library has contracts for the machine code of the hash functions. This module shows that
  the specifications of the hashes meet these contracts, so no contract asks for a reply that
  does not exist.

  Checked claims:
  * Every legal call of a hash function has a reply.
  * The library answers a legal call with the replies of the library for the hash functions.
  * The contracts themselves are such a library, and there is one with unique replies.
-/

namespace BtcLean.Impl.ISA.RV64.Runtime

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {own : Library} {p : Permissions} {A : GoBump writerAssert} {I : Word → Prop}
  {start m : Memory} {s t : State} {depth top n k off : Nat} {g : Word} {result : State → Prop}
  {digest : List UInt8} {base : Word} {code : Array (BitVec 8)}

/-- A range in the argument slots of a call holds no record. -/
theorem slot_off {a : StackArea} (f : GoFrame p A.strict a g I start m) (fits : off + k ≤ a.top)
    {x : Word} (mine : A.Record x) : Outside [(a.sp + word off, k)] x := fun r one => by
  obtain rfl := List.mem_singleton.mp one
  exact f.held.off_high (f.held.records x mine) fits

/-- The argument slots of a call hold no record. -/
theorem slots (e : GoEnter p A.strict depth top base code I start s)
    (fits : off + k ≤ top) {x : Word} (mine : A.Record x) :
    Outside [(s.regs 2 + word off, k)] x := slot_off e.frame fits mine

/-- The argument slots of a call can be written. -/
theorem slot_own (e : GoEnter p A.strict depth top base code I start s)
    (fits : off + k ≤ top) : Span p.writable (s.regs 2 + word off) k :=
  e.frame.held.high e.frame.held.write fits

/-- Writes to the argument slots are an effect of the call. -/
theorem stacked {out : Memory} (e : GoEnter p A.strict depth top base code I start s)
    (fits : off + k ≤ top) (h : Changes [(s.regs 2 + word off, k)] s.mem out) :
    GoEffect p writerAssert A.strict (s.regs 2) [(s.regs 2 + word off, k)] 0 s.mem out :=
  .changes h fun _ => slots e fits

/-- A digest holds no record. -/
theorem owned {a : StackArea} {d : Word} (h : GoOwned p A.strict a I d k m)
    {x : Word} (mine : A.Record x) : Outside [(d, k)] x := fun r one => by
  obtain rfl := List.mem_singleton.mp one
  dsimp only
  by_contra! inside
  have bad := (h.safe.2 _ inside).user
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at bad
  exact bad mine

/-- The state after a hash function that stored `digest`. -/
def digested (s : State) (digest : List UInt8) : State :=
  ret s 0 0 0 (writeList s.mem (s.regs 2 + 8) digest)

/-- The digest is in the argument slots, and only these changed. -/
theorem stamped (f : GoFrame p A.strict ⟨s.regs 2, depth, top⟩ g I start s.mem)
    (size : digest.length = n) (low : n ≤ k) (fits : 8 + k ≤ top) (small : n < 2 ^ 64) :
    Stamped p A.strict k n digest s (digested s digest) := by
  refine ⟨writeList_argument size small, (GoEffect.changes (rs := [(s.regs 2 + 8, n)])
    (size ▸ writeList_changes) fun x mine => slot_off (off := 8) f
      (by dsimp only; omega) mine).mono fun r one => ?_⟩
  obtain rfl := List.mem_singleton.mp one
  exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, by dsimp only; omega⟩

/-- No other entry point is that of a hash function. -/
private theorem other {P : Prop} {a b : Word} (pc : s.pc = a) (ne : a ≠ b) : s.pc = b → P :=
  fun same => absurd (pc.symm.trans same) ne

/-- Every legal call of a hash function has a reply. -/
theorem hash_replies (u : Usable p A) (ask : HashAsked p A.strict s) :
    ∃ t, HashReplied p A.strict s t := by
  cases ask with
  | write enter sink fits size room legal source clear deep =>
    have frame := ShaStream.write_frame s.mem (s.regs 10) (s.regs 11) (s.regs 12)
    have writes : Changes [(s.regs 10, 120)] s.mem _ := .framed frame (.head _)
    refine ⟨ret s (s.regs 12) 0 0 (ShaStream.write s.mem (s.regs 10) (s.regs 11) (s.regs 12)),
      ⟨rfl, rfl, rfl⟩, (kept_range u writes sink.write).1, fun _ => ⟨⟨rfl, rfl⟩,
        fun msg at_ few => at_.write (by simp [sliced, ShaReply.argument]; omega) rfl,
        sink.toGoOwned.own (.head _) (.framed frame (.head _))⟩, other enter.pc (by decide),
      other enter.pc (by decide), other enter.pc (by decide), other enter.pc (by decide),
      other enter.pc (by decide)⟩
  | sum enter sink fits nil room deep =>
    obtain ⟨-, read, -, fresh, live, bytes, effect⟩ :=
      take_spec (sp := s.regs 2) (rs := [(s.regs 2 + 8, 32)]) u room
        fun i => (ShaStream.finish s.mem (s.regs 10))[i]!.toBitVec
    refine ⟨ret s (A.top s.mem) 32 32 (A.take s.mem 32 fun i =>
      (ShaStream.finish s.mem (s.regs 10))[i]!.toBitVec), ⟨rfl, rfl, rfl⟩,
      (kept_take u room fun i => (ShaStream.finish s.mem (s.regs 10))[i]!.toBitVec).1,
      other enter.pc (by decide), fun _ => ⟨rfl, by
        change 32 ≤ (32 : Word).toNat ∧ (32 : Word).toNat < 2 ^ 63
        decide, read, fresh, live, ?_, effect⟩,
      other enter.pc (by decide), other enter.pc (by decide), other enter.pc (by decide),
      other enter.pc (by decide)⟩
    refine (ShaReply.reads (by rw [Sha256.sha256_length]; rfl)
      (by rw [Sha256.sha256_length]; decide) fun j hj => ?_).trans sink.stream.finish.symm
    refine (bytes j (by rwa [Sha256.sha256_length] at hj)).trans ?_
    rw [sink.stream.finish, getElem!_pos _ j hj]
  | single entry slots even frame fits size room legal source deep =>
    have area : Span p.writable (s.regs 2 + 8) 48 :=
      frame.held.high (off := 8) frame.held.write (show 8 + 48 ≤ _ from slots.1)
    have still {digest : List UInt8} {n : Nat} (size : digest.length = n) (low : n ≤ 48) :
        ∀ x, ¬p.writable x → ¬A.strict.records x → (digested s digest).mem x = s.mem x :=
      (kept_range u (dst := s.regs 2 + 8) (k := n) (size ▸ writeList_changes)
        ⟨(Nat.add_le_add_left low _).trans area.1, fun i hi => area.2 i (hi.trans_le low)⟩).1
    rcases entry with pc | pc | pc | pc
    · exact ⟨digested s (Sha256.sha256 (sliced s 10 11)), ⟨rfl, rfl, rfl⟩,
        still (Sha256.sha256_length _) (by decide), other pc (by decide), other pc (by decide),
        fun _ => stamped frame (Sha256.sha256_length _) (by decide) (slots.2 pc) (by decide),
        other pc (by decide), other pc (by decide), other pc (by decide)⟩
    · exact ⟨digested s (Ripemd160.ripemd160 (sliced s 10 11)), ⟨rfl, rfl, rfl⟩,
        still (Ripemd160.ripemd160_length _) (by decide), other pc (by decide),
        other pc (by decide), other pc (by decide),
        fun _ => stamped frame (Ripemd160.ripemd160_length _) (by decide) slots.1 (by decide),
        other pc (by decide), other pc (by decide)⟩
    · exact ⟨digested s (Sha1.sha1 (sliced s 10 11)), ⟨rfl, rfl, rfl⟩,
        still (Sha1.sha1_length _) (by decide), other pc (by decide), other pc (by decide),
        other pc (by decide), other pc (by decide),
        fun _ => stamped frame (Sha1.sha1_length _) (by decide) slots.1 (by decide),
        other pc (by decide)⟩
    · exact ⟨digested s (Hash160.hash160 (sliced s 10 11)), ⟨rfl, rfl, rfl⟩,
        still (Hash160.hash160_length _) (by decide), other pc (by decide), other pc (by decide),
        other pc (by decide), other pc (by decide), other pc (by decide),
        fun _ => stamped frame (Hash160.hash160_length _) (by decide) slots.1 (by decide)⟩

/-- The runtime plans no reply for a hash function. -/
theorem hash_unplanned (h : s.pc ∈ [btcdRV64ShaWriteBase, btcdRV64ShaSumBase,
    btcdRV64Sha256Base, btcdRV64Ripemd160Base, btcdRV64Sha1SumBase, btcdRV64Hash160Base]) :
    plan A s = none := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with pc | pc | pc | pc | pc | pc
  all_goals
    unfold plan
    dsimp only
    rw [pc]
    repeat rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]

/-- The entry point of a legal call. -/
theorem hash_entry (ask : HashAsked p A.strict s) : plan A s = none := by
  refine hash_unplanned ?_
  cases ask with
  | write enter => simp [enter.pc]
  | sum enter => simp [enter.pc]
  | single entry => rcases entry with pc | pc | pc | pc <;> simp [pc]

/-- The library answers a legal call of a hash function. -/
theorem hash_answer (runs : Performs own p A.strict) (ask : HashAsked p A.strict s)
    (h : ∀ t, HashReplied p A.strict s t → result t) : Answers (library own p A) s result := by
  have none := hash_entry ask
  obtain ⟨ready, t, reply⟩ := runs.serves s ask
  exact ⟨.inl ⟨none, ready⟩, ⟨t, fun _ => reply, fun some' => absurd none some'⟩,
    fun t reply => h t (runs.replied s t (reply.1 none))⟩

/-- The contracts of the hash functions, as a library. -/
theorem hashing_performs (u : Usable p A) :
    Performs (hashing p A.strict) p A.strict :=
  ⟨fun _ ask => ask, fun _ ask => ⟨ask, hash_replies u ask⟩, fun _ _ reply => reply⟩

/-- A library with exactly one reply for each legal call. -/
def chosen (p : Permissions) (H : GoHeap) : Library where
  ready := HashAsked p H
  reply s t := HashAsked p H s ∧ ∃ h : ∃ u, HashReplied p H s u, t = h.choose

/-- It also runs the hash functions. -/
theorem chosen_performs (u : Usable p A) :
    Performs (chosen p A.strict) p A.strict :=
  ⟨fun _ ask => ask, fun _ ask => ⟨ask, _, ask, hash_replies u ask, rfl⟩,
    fun _ _ ⟨_, h, eq⟩ => eq ▸ h.choose_spec⟩

end BtcLean.Impl.ISA.RV64.Runtime
