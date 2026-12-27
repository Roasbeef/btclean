import BtcLean.Impl.ISA.HeldBuffer
import BtcLean.Impl.ISA.RV64.AnnexCalls
import BtcLean.Impl.ISA.RV64.BufferCalls
import BtcLean.Impl.ISA.RV64.GoRuntimeCalls

/-!
  # One library meets the contracts of a byte buffer on RV64

  The signature hash of BIP341 collects its message in a bytes.Buffer. The
  library of simple functions moves the buffer to a new slice for each append.

  Checked claims:
  * The library serves the calls that append to a buffer.
  * It serves TaggedHash and HashB.
-/

namespace BtcLean.Impl.ISA.RV64.Runtime

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {A : GoBump writerAssert} {I : Word → Prop} {first m : Memory}
  {s : State} {depth top fee most : Nat} {o ptr cap : Word} {msg input : List UInt8}
  {rs : List (Word × Nat)} {result : State → Prop}

/-- The header of the moved buffer. -/
private def header (m : Memory) (o ptr n : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m o ptr) (o + word 8) n) (o + word 16) n

private theorem header_changes (m : Memory) (o ptr n : Word) :
    Changes [(o, 40)] m (header m o ptr n) :=
  ((Changes.store (off := 0) (.head _) (by decide) (by simp) _ _).trans
    (.store (off := 8) (.head _) (by decide) rfl _ _)).trans
    (.store (off := 16) (.head _) (by decide) rfl _ _)

private theorem header_read (m : Memory) (o ptr n : Word) :
    readLE (header m o ptr n) o 8 = ptr ∧ readLE (header m o ptr n) (o + 8) 8 = n ∧
      readLE (header m o ptr n) (o + 16) 8 = n ∧
      readLE (header m o ptr n) (o + 24) 8 = readLE m (o + 24) 8 := by
  have zero : o + 0#64 = o := BitVec.add_zero o
  have at_ : header m o ptr n = storeLE 8 (storeLE 8 (storeLE 8 m (o + 0#64) ptr) (o + 8#64) n)
      (o + 16#64) n := by rw [zero]; rfl
  have first : readLE (header m o ptr n) (o + 0#64) 8 = ptr := by
    rw [at_]
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
  rw [zero] at first
  rw [first, at_]
  simp (disch := decide) only [BitVec.ofNat_eq_ofNat, DisjointRead.read_field, Scan.read_eight,
    and_self]

/-- The library appends to a buffer. -/
theorem extends_ (u : Usable p A) (eq : plan A s = extend A s o input)
    (b : HeldBuffer p A.strict ⟨s.regs 2, depth, top⟩ I o ptr cap msg s.mem)
    (fits : msg.length + input.length ≤ most) (small : most < 2 ^ 62)
    (enough : A.strict.charge most ≤ fee) (room : fee ≤ A.strict.room s.mem)
    (mem : (o, 40) ∈ rs)
    (h : ∀ heap, Appends p A.strict o ptr cap (msg ++ input) s.mem heap →
      GoEffect p writerAssert A.strict (s.regs 2) rs fee s.mem heap →
      result (ret s 0 0 0 heap)) : Answers (library A) s result := by
  have old : ShaReply.argument s.mem (readLE s.mem o 8) (readLE s.mem (o + 8) 8) = msg := by
    rw [b.holds.base, b.holds.size, b.holds.bytes]
  have total : (msg ++ input).length ≤ most := by rwa [List.length_append]
  have cost : A.strict.charge (msg ++ input).length ≤ A.strict.charge most := by
    change 8 * ((_ + 7) / 8) ≤ 8 * ((_ + 7) / 8)
    omega
  have left := (cost.trans enough).trans room
  obtain ⟨-, read, write, free, live, bytes, effect⟩ :=
    take_spec (sp := s.regs 2) (rs := rs) u left fun i => ((msg ++ input).getD i 0).toBitVec
  obtain ⟨-, -, -, -, -, -, quiet⟩ :=
    take_spec (sp := s.regs 2) (rs := []) u left fun i => ((msg ++ input).getD i 0).toBitVec
  have gap : DisjointRead (A.top s.mem) (msg ++ input).length o 40 := b.head.miss free
  generalize taken : A.take s.mem (msg ++ input).length
    (fun i => ((msg ++ input).getD i 0).toBitVec) = heap at live bytes effect quiet
  have writes := header_changes heap o (A.top s.mem) (word (msg ++ input).length)
  have records : ∀ x, A.Record x → Outside [(o, 40)] x := fun _ => owned b.head
  obtain ⟨h0, h8, h16, h24⟩ := header_read heap o (A.top s.mem) (word (msg ++ input).length)
  have size : (word (msg ++ input).length).toNat = (msg ++ input).length :=
    Nat.mod_eq_of_lt (by omega)
  have plan_ : plan A s = ((msg ++ input).length, ret s 0 0 0
      (header heap o (A.top s.mem) (word (msg ++ input).length))) := by
    rw [eq, extend, old, taken]
    rfl
  have valid : Kept A s.mem (header heap o (A.top s.mem) (word (msg ++ input).length)) := by
    rw [← taken]
    rcases kept_take left (fun i => ((msg ++ input).getD i 0).toBitVec) with same | valid
    · exact .inl fun x mine => (by
        rw [taken]
        exact writes x (records x mine) : _ = _).trans (same x mine)
    · refine .inr (valid.same fun x mine => ?_)
      rw [taken]
      exact writes x (records x mine)
  refine answer plan_ left valid (h _ ⟨A.top s.mem, word (msg ++ input).length, ?_, .inr ?_⟩ ?_)
  · refine ⟨h0, h8, h16, ?_, size.ge, by omega, ?_⟩
    · rw [h24]
      refine Eq.trans ?_ b.holds.unread
      exact quiet.read (b.head.safe.field 24 8 (by decide)) fun _ none => by cases none
    · refine ShaReply.reads rfl (by omega) fun j hj => ?_
      refine (writes _ fun r one => ?_).trans ((bytes j hj).trans ?_)
      · obtain rfl := List.mem_singleton.mp one
        exact gap.flip j hj
      · rw [List.getD_eq_getElem _ _ hj]
  · rw [size]
    refine ⟨read, write, free, fun i hi => ?_⟩
    exact (GoHeap.Grown.plain fun x mine => writes x (records x mine)).live _ (live i hi)
  · have wrote : GoEffect p writerAssert A.strict (s.regs 2) rs 0 heap _ :=
      (GoEffect.changes writes records).mono fun r one => by
        obtain rfl := List.mem_singleton.mp one
        exact ⟨_, mem, .refl _⟩
    exact (effect.trans wrote).weaken (cost.trans enough)

/-- The method table of the buffer is not the one of the digest. -/
private theorem other (held : Mapped btcdRV64WriterITabBase btcdRV64WriterITab m) :
    readLE m (btcdRV64WriterITabBase + 24) 8 ≠ writerAssert.write := by
  have each (i : Nat) (hi : i < 8) : m (btcdRV64WriterITabBase + 24 + BitVec.ofNat 64 i) =
      btcdRV64WriterITab[24 + i]! := by
    rw [BitVec.add_assoc, show (24 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 (24 + i) from
      (BitVec.ofNat_add 24 i).symm]
    exact held _ (by change 24 + i < 32; omega)
  simp only [readLE, each _ (by decide : 1 < 8), each _ (by decide : 2 < 8),
    each _ (by decide : 3 < 8), each _ (by decide : 4 < 8), each _ (by decide : 5 < 8),
    each _ (by decide : 6 < 8), each _ (by decide : 7 < 8), each _ (by decide : 0 < 8)]
  decide

/-- The length of a slice in memory. -/
theorem argument_length {a n : Word} : (ShaReply.argument m a n).length = n.toNat :=
  List.length_ofFn

/-- The list of ranges that such a call may change. -/
theorem listed {o ptr : Word} {n k : Nat} {c : Word} :
    (o, 40) ∈ [(o, 40), (ptr, n), (c, k)] := .head _

/-- The library serves the calls that use the buffer of the signature hash. -/
theorem collects (u : Usable p A) (small : most < 2 ^ 62) (enough : A.strict.charge most ≤ fee)
    (digest : A.strict.charge 32 ≤ fee) : BufferCalls p (library A) A.strict depth most fee where
  byte I start first ptr cap msg s e b fits room := by
    refine extends_ u ?_ b.held (by simpa using fits) small enough room listed
      fun heap a g => ⟨⟨rfl, rfl, rfl⟩, rfl, a, g⟩
    unfold plan
    dsimp only
    rw [e.pc]
    iterate 19 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  write I start first ptr cap msg input s e b fits room _ _ _ _ actual := by
    refine extends_ u ?_ b.held fits small enough room listed fun heap a g =>
      ⟨⟨rfl, rfl, rfl⟩, rfl, a, g⟩
    unfold plan
    dsimp only
    rw [e.pc]
    iterate 20 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl, actual]
  number I start first ptr cap msg s e _ _ b _ _ _ type fits room _ _ _ := by
    refine extends_ u ?_ b.held (by rw [argument_length]; exact fits) small enough room listed
      fun heap a g => ⟨⟨rfl, rfl, rfl⟩, rfl, a, g⟩
    unfold plan
    dsimp only
    rw [e.pc]
    iterate 21 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl, ite_eq_right]
    rcases type with ⟨type, -⟩ | ⟨type, -⟩ <;> rw [type] <;> decide
  outpoint I start first ptr cap msg s e _ _ b _ _ fits room _ _ _ := by
    refine extends_ u ?_ b.held (by rw [argument_length]; exact fits) small enough room listed
      fun heap a g => ⟨⟨rfl, rfl, rfl⟩, rfl, a, g⟩
    unfold plan
    dsimp only
    rw [e.pc]
    iterate 22 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  output I start first ptr cap msg s e table held b _ _ fits room _ _ _ _ _ := by
    refine extends_ u ?_ b.held fits small enough room listed fun heap a g =>
      ⟨⟨rfl, rfl, rfl⟩, rfl, a, g⟩
    unfold plan
    dsimp only
    rw [e.pc]
    iterate 18 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl, table, ite_eq_right (other held)]
  tagged I start input s e tag _ _ _ _ _ _ _ len _ _ actual _ room := by
    have hash : (Secp256k1.taggedHash "TapSighash" input).length = 32 := by
      rw [Secp256k1.taggedHash]
      exact Sha256.sha256_length _
    have eq : plan A s = (32, ret s (A.top s.mem) 0 0 (A.take s.mem 32 fun i =>
        (Secp256k1.taggedHash "TapSighash" input)[i]!.toBitVec)) := by
      unfold plan
      dsimp only
      rw [e.pc]
      iterate 23 rw [ite_eq_right (by decide)]
      rw [ite_eq_left rfl, len, actual, tag]
      rfl
    obtain ⟨-, read, write, fresh, live, bytes, effect⟩ :=
      take_spec (sp := s.regs 2) (rs := [(s.regs 2 + 8, 48)]) u (digest.trans room)
        fun i => (Secp256k1.taggedHash "TapSighash" input)[i]!.toBitVec
    refine answerTake eq (digest.trans room) ⟨⟨rfl, rfl, rfl⟩, read, write, fresh, live, ?_,
      effect.weaken digest⟩
    refine ShaReply.reads (by rw [hash]; rfl) (by rw [hash]; decide) fun j hj => ?_
    refine (bytes j (by rwa [hash] at hj)).trans ?_
    rw [getElem!_pos _ j hj]

/-- The library serves the calls that hash the annex. -/
theorem annexes (u : Usable p A) (small : most < 2 ^ 62) (enough : A.strict.charge most ≤ fee)
    (digest : A.strict.charge 32 ≤ fee) : AnnexCalls p (library A) A.strict depth most fee where
  varBytes I start first ptr cap msg input s e table held b fits _ _ _ _ _ actual room := by
    refine extends_ u ?_ b.held fits small enough room listed fun heap a g =>
      ⟨⟨rfl, rfl, rfl⟩, rfl, a, g⟩
    unfold plan
    dsimp only
    rw [e.pc]
    iterate 17 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl, table, ite_eq_right (other held), actual]
  hash I start input s e _ _ _ _ actual room := by
    have eq : plan A s = (32, ret s (A.top s.mem) 32 32 (A.take s.mem 32 fun i =>
        (Sha256.sha256 input)[i]!.toBitVec)) := by
      unfold plan
      dsimp only
      rw [e.pc]
      iterate 24 rw [ite_eq_right (by decide)]
      rw [ite_eq_left rfl, actual]
    obtain ⟨-, read, write, fresh, live, bytes, effect⟩ :=
      take_spec (sp := s.regs 2) (rs := [(s.regs 2 + 8, 24)]) u (digest.trans room)
        fun i => (Sha256.sha256 input)[i]!.toBitVec
    have some_ : A.top s.mem ≠ 0 := fun zero => fresh 0 (by decide) (by
      rw [zero]
      exact A.strict.nil s.mem)
    refine answerTake eq (digest.trans room) ⟨⟨rfl, rfl, rfl⟩, some_, rfl, rfl, read, write, fresh,
      live, ?_, effect.weaken digest⟩
    refine ShaReply.reads (by rw [Sha256.sha256_length]; rfl)
      (by rw [Sha256.sha256_length]; decide) fun j hj => ?_
    refine (bytes j (by rwa [Sha256.sha256_length] at hj)).trans ?_
    rw [getElem!_pos _ j hj]

end BtcLean.Impl.ISA.RV64.Runtime
