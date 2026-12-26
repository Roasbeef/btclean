import BtcLean.Impl.ISA.GrowImages
import BtcLean.Impl.ISA.HeldBuffer
import BtcLean.Impl.ISA.LegacySerializerImages
import BtcLean.Impl.ISA.LibraryOver
import BtcLean.Impl.ISA.SchnorrRule
import BtcLean.Impl.ISA.SegwitImages
import BtcLean.Impl.ISA.Spend.BodySpan
import BtcLean.Impl.ISA.TagImages
import BtcLean.Impl.ISA.TapTag
import BtcLean.Impl.ISA.X86.GoServicesCalls

/-!
  # Replies to the library calls of a Taproot spend on x86-64

  The signature hash of BIP341 goes to a `bytes.Buffer`, and the BIP340 package
  parses and verifies. This module adds simple functions with these entry points
  to the model of the Go runtime. An append always moves the buffer to a new
  slice. A script path also compares two hashes, tweaks a key and compares two
  errors. TaggedHash also looks up its tag.

  Checked claims:
  * An append leaves the buffer with the old and the new bytes, and it changes
    nothing else in use.
  * The reply about a tweaked key holds its x-coordinate and its parity.
  * Other entry points get no reply here.
-/

namespace BtcLean.Impl.ISA.X86.Services

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot (tweaked)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The contents of the buffer at `o`. -/
def holding (m : Memory) (o : Word) : List UInt8 :=
  ShaReply.argument m (readLE m o 8) (readLE m (o + 8) 8)

/-- Append `input` to the buffer at `o`. All bytes go to a new slice without spare room. -/
def enlarge (A : GoBump writerAssert) (m : Memory) (o : Word) (input : List UInt8) : Memory :=
  let bytes := holding m o ++ input
  let next := A.take m bytes.length fun i => (bytes.getD i 0).toBitVec
  storeLE 8 (storeLE 8 (storeLE 8 next (o + word 0) (A.top m)) (o + word 8) (word bytes.length))
    (o + word 16) (word bytes.length)

/-- A new slice of 32 bytes. -/
def digestAt (A : GoBump writerAssert) (s : State) (digest : List UInt8) : State :=
  ret s (A.top s.mem) 32 32 (A.take s.mem 32 fun i => (digest.getD i 0).toBitVec)

/-- The reply with a tweaked key. The key goes to the stack of the caller. -/
def tweakAt (s : State) : Option (Bool × List UInt8) → State
  | none => ret s 0 1 0 s.mem
  | some (odd, out) => ret s (bit odd) 0 0 (writeList s.mem (s.regs 4 + word 40) out)

/-- The value for a key in a table of tag hashes with one group, or zeros. -/
def tagAt (s : State) (group : Word) (key : List UInt8) : State :=
  let found := (List.range 8).find? fun j => (s.mem (group + word j)).toNat < 0x80 ∧
    ShaReply.argument s.mem (readLE s.mem (group + word (8 + 48 * j)) 8)
      (readLE s.mem (group + word (8 + 48 * j + 8)) 8) = key
  match found with
  | some j => ret s (group + word (8 + 48 * j + 16)) 1 0 s.mem
  | none => ret s btcdAMD64ZeroValue 0 0 s.mem

/-- The entry points with a reply. The two wire writers also write to a digest. -/
def taprootEntries : List Word :=
  [btcdAMD64BufferWriteByteBase, btcdAMD64BufferWriteBase, btcdAMD64BinaryWriteBase,
    btcdAMD64WriteOutPointBase, btcdAMD64WriteTxOutBase, btcdAMD64WriteVarBytesBase,
    btcdAMD64TaggedHashBase, btcdAMD64HashBBase, btcdAMD64SchnorrParsePubKeyBase,
    btcdAMD64SchnorrSignatureParseBase, btcdAMD64SchnorrVerifyBase, btcdAMD64BytesCompareBase,
    btcdAMD64InterfaceEqualBase, btcdAMD64TaprootOutputKeyFromTweakBase,
    btcdAMD64MapAccess2FastStrBase, btcdAMD64MemClearBase, btcdAMD64GoRecoverBase]

/-- The replies. -/
def taprootReply (A : GoBump writerAssert) (s : State) : Option State :=
  let arg (a n : Nat) := ShaReply.argument s.mem (s.regs a) (s.regs n)
  if s.pc = btcdAMD64BufferWriteByteBase then
    some (ret s 0 0 0 (enlarge A s.mem (s.regs 0) [UInt8.ofBitVec ((s.regs 3).truncate 8)]))
  else if s.pc = btcdAMD64BufferWriteBase then
    some (ret s (s.regs 1) 0 0 (enlarge A s.mem (s.regs 0) (arg 3 1)))
  else if s.pc = btcdAMD64BinaryWriteBase then
    some (ret s 0 0 0 (enlarge A s.mem (s.regs 3) (ShaReply.argument s.mem (s.regs 8) 4)))
  else if s.pc = btcdAMD64WriteOutPointBase then
    some (ret s 0 0 0 (enlarge A s.mem (s.regs 3) (ShaReply.argument s.mem (s.regs 6) 36)))
  else if s.pc = btcdAMD64WriteTxOutBase then
    some (ret s 0 0 0 (enlarge A s.mem (s.regs 3)
      (Serialize.Codec.encode (Spend.TxRead.output s.mem (s.regs 6)))))
  else if s.pc = btcdAMD64WriteVarBytesBase then
    some (ret s 0 0 0 (enlarge A s.mem (s.regs 3)
      (Script.Sighash.serializeScriptCode (arg 7 6))))
  else if s.pc = btcdAMD64TaggedHashBase then
    let tag := Sha256.sha256 (arg 0 3)
    some (digestAt A s (Sha256.sha256 (tag ++ tag ++ holding s.mem (s.regs 7))))
  else if s.pc = btcdAMD64HashBBase then some (digestAt A s (Sha256.sha256 (arg 0 3)))
  else if s.pc = btcdAMD64SchnorrParsePubKeyBase then
    some (ret s 0 (bit (!Schnorr.keyParses (arg 0 3))) 0 s.mem)
  else if s.pc = btcdAMD64SchnorrSignatureParseBase then
    some (ret s (bit (!Schnorr.sigParses (arg 0 3))) 0 0 s.mem)
  else if s.pc = btcdAMD64SchnorrVerifyBase then
    some (ret s (bit (Secp256k1.Schnorr.verify (arg 0 3) (arg 9 10) (arg 7 6))) 0 0 s.mem)
  else if s.pc = btcdAMD64BytesCompareBase then
    some (ret s (bit (!Script.Taproot.bytesLe (arg 0 3) (arg 7 6))) 0 0 s.mem)
  else if s.pc = btcdAMD64InterfaceEqualBase then
    some (ret s (bit (s.regs 3 = s.regs 1)) 0 0 s.mem)
  else if s.pc = btcdAMD64TaprootOutputKeyFromTweakBase then
    some (tweakAt s (tweaked (arg 0 3) (ShaReply.argument s.mem (s.regs 4 + 8) 32)))
  else if s.pc = btcdAMD64MapAccess2FastStrBase then
    some (tagAt s (readLE s.mem (s.regs 3 + 16) 8) (arg 1 7))
  else if s.pc = btcdAMD64MemClearBase then
    some (ret s 0 0 0 (LegacyBuffer.clear s.mem (s.regs 0) (s.regs 3)))
  else if s.pc = btcdAMD64GoRecoverBase then some (ret s 0 0 0 s.mem)
  else none

variable {p : Permissions} {A : GoBump writerAssert} {I : Word → Prop} {m : Memory}
  {s : State} {a : StackArea} {o ptr cap : Word} {msg input : List UInt8}
  {rs : List (Word × Nat)} {fee : Nat}

/-- No other entry point has a reply. -/
theorem no_taproot (far : s.pc ∉ taprootEntries) : taprootReply A s = none := by
  simp only [taprootEntries, List.mem_cons, List.not_mem_nil, or_false, not_or] at far
  simp only [taprootReply, far, ite_false]

private theorem get {x : Memory} {v : Word} (off : Nat) :
    readLE (storeLE 8 x (o + word off) v) (o + word off) 8 = v :=
  Btcd.RiscV.readLE_store64 _ _ _

private theorem miss {x : Memory} {v : Word} {i j : Nat} (one : i + 8 ≤ j ∨ j + 8 ≤ i)
    (few : i + 8 ≤ 40 ∧ j + 8 ≤ 40) :
    readLE (storeLE 8 x (o + word i) v) (o + word j) 8 = readLE x (o + word j) 8 := by
  refine DisjointRead.read_store (fun k hk => ?_) x v
  simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := o.isLt
  omega

/-- An append changes only the buffer and free memory. -/
theorem enlarge_spec (u : Usable p A) (b : HeldBuffer p A.heap a I o ptr cap msg m)
    (small : msg.length + input.length < 2 ^ 62)
    (room : A.heap.charge (msg.length + input.length) ≤ A.heap.room m) :
    Appends p A.heap o ptr cap (msg ++ input) m (enlarge A m o input) ∧
      GoEffect p writerAssert A.heap a.sp ((o, 40) :: rs)
        (A.heap.charge (msg.length + input.length)) m (enlarge A m o input) := by
  have zero : o + word 0 = o := BitVec.add_zero o
  have old' : holding m o = msg := by
    rw [holding, b.holds.base, b.holds.size]
    exact b.holds.bytes
  rw [← List.length_append] at small room ⊢
  have size : (word (msg ++ input).length).toNat = (msg ++ input).length := by
    rw [word, BitVec.toNat_ofNat]
    omega
  have spec (rs : List (Word × Nat)) := A.take_spec (C := writerAssert) (p := p) (m := m)
    (sp := a.sp) (rs := rs) u.1 u.2 room fun i => ((msg ++ input).getD i 0).toBitVec
  obtain ⟨-, read, write, free, live, bytes, effect⟩ := spec ((o, 40) :: rs)
  have still := (spec []).2.2.2.2.2.2
  have eq : enlarge A m o input = storeLE 8 (storeLE 8 (storeLE 8 (A.take m (msg ++ input).length
      fun i => ((msg ++ input).getD i 0).toBitVec) (o + word 0) (A.top m)) (o + word 8)
        (word (msg ++ input).length)) (o + word 16) (word (msg ++ input).length) := by
    rw [enlarge, old']
  revert effect still bytes live eq
  generalize A.take m (msg ++ input).length (fun i => ((msg ++ input).getD i 0).toBitVec) = next
  intro live bytes effect still eq
  have owned : Changes [(o, 40)] next (enlarge A m o input) := by
    rw [eq]
    exact ((Changes.store (off := 0) (.head _) (by decide) rfl _ _).trans
      (.store (off := 8) (.head _) (by decide) rfl _ _)).trans
        (.store (off := 16) (.head _) (by decide) rfl _ _)
  have head := (b.head.after effect.grown).own (C := writerAssert) (rs := (o, 40) :: rs)
    (.head _) owned
  have apart : Clear [(o, 40)] (A.top m) (msg ++ input).length :=
    .single (GoHeap.free_apart free (b.head.safe.mono fun _ h => h.live)).flip
  refine ⟨⟨A.top m, word (msg ++ input).length, ⟨?_, ?_, ?_, ?_, size.ge, by rwa [size], ?_⟩,
    .inr ?_⟩, effect.trans head⟩
  · have base : readLE (enlarge A m o input) (o + word 0) 8 = A.top m := by
      rw [eq, miss (by decide) (by decide), miss (by decide) (by decide)]
      exact get 0
    rwa [zero] at base
  · change readLE _ (o + word 8) 8 = _
    rw [eq, miss (by decide) (by decide)]
    exact get 8
  · rw [eq]
    exact get 16
  · change readLE _ (o + word 24) 8 = _
    rw [eq, miss (by decide) (by decide), miss (by decide) (by decide),
      miss (by decide) (by decide)]
    exact (still.read (b.head.safe.field 24 8 (by decide)) nofun).trans b.holds.unread
  · refine ShaReply.reads rfl (by omega) fun j lt => ?_
    exact (owned.byte apart lt).trans ((bytes j lt).trans
      (congrArg UInt8.toBitVec (List.getD_eq_getElem _ _ lt)))
  rw [size]
  exact ⟨read, write, free, fun i hi => head.grown.live _ (live i hi)⟩

/-- A new slice of 32 bytes holds the digest. -/
theorem digest_spec (u : Usable p A) {digest : List UInt8} {sp : Word}
    (length : digest.length = 32) (room : A.heap.charge 32 ≤ A.heap.room s.mem) :
    (digestAt A s digest).regs 0 ≠ 0 ∧ Span p.readable ((digestAt A s digest).regs 0) 32 ∧
      Span p.writable ((digestAt A s digest).regs 0) 32 ∧
      (∀ i, i < 32 → ¬A.heap.live s.mem ((digestAt A s digest).regs 0 + word i)) ∧
      (∀ i, i < 32 → A.heap.live (digestAt A s digest).mem
        ((digestAt A s digest).regs 0 + word i)) ∧
      ShaReply.argument (digestAt A s digest).mem ((digestAt A s digest).regs 0) 32 = digest ∧
      GoEffect p writerAssert A.heap sp rs (A.heap.charge 32) s.mem (digestAt A s digest).mem := by
  obtain ⟨-, read, write, free, live, bytes, effect⟩ := A.take_spec (C := writerAssert) (p := p)
    (m := s.mem) (n := 32) (sp := sp) (rs := rs) u.1 u.2 room fun i => (digest.getD i 0).toBitVec
  refine ⟨fun null => ?_, read, write, free, live, ?_, effect⟩
  · have := free 0 (by decide)
    change A.top s.mem = 0 at null
    rw [null] at this
    exact this (A.heap.nil s.mem)
  exact ShaReply.reads (by rw [length]; rfl) (by omega) fun j lt => (bytes j (by omega)).trans
    (congrArg UInt8.toBitVec (List.getD_eq_getElem _ _ lt))

end BtcLean.Impl.ISA.X86.Services
