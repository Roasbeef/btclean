import BtcLean.Impl.ISA.RV64.Parse.BodyAt
import BtcLean.Impl.ISA.RV64.Parse.HashStart

/-!
  # The hash of a transaction in Core on RV64

  Checked claims:
  * `encode_body`: the four parts of a transaction without witness data.
  * `hashVectors`: the inputs and the outputs.
  * `hashPlainTx`: a hash without witness data.
  * `hashSegwitTx`: a hash with witness data.
  * `leads_hashTx`: `SerializeTransaction` hashes the encoding of the transaction.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Core.Sha (Buffered)
open Chain Wide

variable {p : Permissions} {lib : Library} {cell h flag : Word} {m heap : Memory}
  {r u : Nat → Word} {message left : List UInt8} {tx : Tx}

/-- An input takes at least one byte. -/
theorem input_length (x : TxIn) : 0 < (Codec.encode x).length := by
  have := size_length (UInt64.ofNat x.scriptSig.code.val.length)
  rw [← List.append_nil (Codec.encode x), encode_input]
  simp only [List.length_append]
  omega

/-- An output takes at least one byte. -/
theorem output_length (x : TxOut) : 0 < (Codec.encode x).length := by
  have := size_length (UInt64.ofNat x.scriptPubKey.code.val.length)
  rw [← List.append_nil (Codec.encode x), encode_output]
  simp only [List.length_append]
  omega

/-- A counted list is no longer than its encoding. -/
theorem counted_length [Codec α] (one : ∀ x : α, 0 < (Codec.encode x).length)
    (xs : CountedList α) : xs.val.length ≤ (Codec.encode xs).length := by
  have := elems_length one xs.val
  rw [show Codec.encode xs = CompactSize.encode (UInt64.ofNat xs.val.length) ++
    encodeElems xs.val from rfl, List.length_append]
  omega

/-- The four parts of a transaction without witness data. -/
theorem encode_body (body : TxBody) : Codec.encode body = Codec.encode body.version ++
    (Codec.encode body.inputs ++ (Codec.encode body.outputs ++ Codec.encode body.lockTime)) :=
  rfl

/-- The inputs and the outputs. -/
theorem hashVectors (sink : HashSink p r (r 11) h 4320 m) (short : message.length < 2 ^ 32)
    (s : Hashing p lib cell h r m message
      (Codec.encode tx.body.inputs ++ (Codec.encode tx.body.outputs ++ left)) heap)
    (body : BodyAt p (r 10) tx heap) (regs : HashEndRegs r cell u) (u18 : u 18 = flag) :
    Leads p lib ⟨coreRV64HashTxBase + 74#64, u, heap⟩ fun t =>
      t.pc = coreRV64HashTxBase + 350#64 ∧ HashRegs r cell flag t.regs ∧
      Hashing p lib cell h r m message left t.mem ∧ BodyAt p (r 10) tx t.mem := by
  have short' : message.length < 2 ^ 63 := by omega
  have ⟨u2, u9, u19, u23, kept⟩ := regs
  have keep := s.env.host.keep
  have few := counted_length input_length tx.body.inputs
  have fits := s.fits
  simp only [List.length_append] at fits
  refine ((hashInputs sink short' (by omega) s body.raw.inputs u2 u9 u18 u19 u23
    kept).frozen keep).bind fun t done => ?_
  obtain ⟨pc, w, m1⟩ := t
  obtain ⟨⟨at_, regs, s⟩, frozen⟩ := done
  dsimp only at at_ regs s frozen
  subst at_
  have body := body.frozen frozen
  have few := counted_length output_length tx.body.outputs
  refine ((hashOutputs sink short' (by omega) s body.raw.outputs regs).frozen keep).mono
    fun t done => ?_
  obtain ⟨⟨at_, regs, s⟩, frozen⟩ := done
  exact ⟨at_, regs, s, body.frozen frozen⟩

/-- The function returns with the message in the hasher. -/
abbrev TxHashed (h : Word) (r : Nat → Word) (m : Memory) (message : List UInt8) : State → Prop :=
  Returned ⟨coreRV64HashTxBase, r, m⟩ [(r 2 - 4320#64, 4320), (h, 104)] fun _ heap =>
    Buffered heap h message

/-- A hash without witness data. -/
theorem hashPlainTx (sink : HashSink p r (r 11) h 4320 m) (short : message.length < 2 ^ 32)
    (s : Hashing p lib cell h r m message (Codec.encode tx.body.inputs ++
      (Codec.encode tx.body.outputs ++ Codec.encode tx.body.lockTime)) heap)
    (body : BodyAt p (r 10) tx heap) (regs : HashEndRegs r cell u) (u18 : u 18 = 0#64) :
    Leads p lib ⟨coreRV64HashTxBase + 74#64, u, heap⟩ (TxHashed h r m message) := by
  refine (hashVectors sink short s body regs u18).bind fun t done => ?_
  obtain ⟨pc, w, m1⟩ := t
  obtain ⟨at_, regs, s, body⟩ := done
  dsimp only at at_ regs s body
  subst at_
  refine (hashNoWitness s regs).bind fun t done => ?_
  subst done
  exact hashEnd sink (by omega) s body.raw.object body.raw.lockTime
    ⟨regs.u2, regs.u9, regs.u19, regs.u23, regs.kept⟩

/-- A hash with witness data. -/
theorem hashSegwitTx {version : UInt32} {ins : CountedList SegwitInput}
    {outs : CountedList TxOut} {time : UInt32}
    {some : ∃ input, input ∈ ins.val ∧ input.witness.NonEmpty}
    (sink : HashSink p r (r 11) h 4320 m) (short : message.length < 2 ^ 32)
    (s : Hashing p lib cell h r m message (encodeSegwitBody ins outs time) heap)
    (body : BodyAt p (r 10) (.segwit version ins outs time some) heap)
    (regs : HashEndRegs r cell u) (u18 : u 18 = 1#64) :
    Leads p lib ⟨coreRV64HashTxBase + 74#64, u, heap⟩ (TxHashed h r m message) := by
  rw [encodeSegwitBody, List.append_assoc, List.append_assoc] at s
  refine (hashVectors (tx := .segwit version ins outs time some)
    (left := encodeElems (segwitWitnesses ins) ++ Codec.encode time) sink short s body regs
    u18).bind fun t done => ?_
  obtain ⟨pc, w, m1⟩ := t
  obtain ⟨at_, regs, s, body⟩ := done
  dsimp only at at_ regs s body
  subst at_
  have ⟨_, ⟨record, ⟨header, c, first, second, small, _⟩, witness, _, _, time'⟩, _⟩ := body
  have size : (segwitWitnesses ins).length = ins.val.length := List.length_map _
  have size' : (Tx.segwit version ins outs time some).body.inputs.val.length =
    (segwitWitnesses ins).length := by rw [size]; exact List.length_map _
  rw [size'] at second small
  have many : segwitWitnesses ins ≠ [] := by
    obtain ⟨x, mem, _⟩ := some
    intro none
    exact List.ne_nil_of_mem mem (List.map_eq_nil_iff.mp none)
  rw [first, witnessStacks_segwit] at witness
  refine ((hashWitness sink short many small s witness header first second regs).frozen
    s.env.host.keep).bind fun t done => ?_
  obtain ⟨pc, w, m2⟩ := t
  obtain ⟨⟨at_, regs, s⟩, frozen⟩ := done
  dsimp only at at_ regs s frozen
  subst at_
  exact hashEnd sink (by omega) s record ((body.frozen frozen).raw.lockTime)
    ⟨regs.u2, regs.u9, regs.u19, regs.u23, regs.kept⟩

/-- `SerializeTransaction` with a hasher as its stream. The hasher takes the
encoding of the transaction, with or without the witness data. -/
theorem leads_hashTx {allow : Bool} (env : HashEnv p lib cell m)
    (sink : HashSink p r (r 11) h 4320 m) (fresh : Buffered m h [])
    (body : BodyAt p (r 10) tx m) (choice : r 12 = if allow then 1#64 else 0#64)
    (all : (if allow then Codec.encode tx else Codec.encode tx.body) = message)
    (short : message.length < 2 ^ 32) :
    Leads p lib ⟨coreRV64HashTxBase, r, m⟩ (TxHashed h r m message) := by
  have short' : message.length < 2 ^ 63 := by omega
  have object : Given p 8 (r 10, 57) := body.object
  have plain (left : List UInt8) (split : Codec.encode tx.body.version ++ left = message)
      (form : allow = false ∨ tx.isSegWit = false) (eq : left = Codec.encode tx.body.inputs ++
        (Codec.encode tx.body.outputs ++ Codec.encode tx.body.lockTime)) :
      Leads p lib ⟨coreRV64HashTxBase, r, m⟩ (TxHashed h r m message) := by
    refine (hashOpen env sink short' fresh split body.raw.object body.raw.version).bind
      fun t done => ?_
    obtain ⟨pc, w, m1⟩ := t
    obtain ⟨at_, regs, w8, s, frozen⟩ := done
    dsimp only at at_ regs w8 s frozen
    subst at_
    have body := body.frozen frozen
    refine (hashPlain s object (form.imp_right fun no => ?_) (w8.trans choice) regs).bind
      fun t done => ?_
    · rw [body.segwit, no, ite_eq_right (by decide)]
    obtain ⟨pc, v, m2⟩ := t
    obtain ⟨at_, regs, v18, same⟩ := done
    dsimp only at at_ regs v18 same
    subst at_ same
    rw [eq] at s
    exact hashPlainTx sink short s body regs v18
  cases allow with
  | false => exact plain _ ((encode_body tx.body).symm.trans all) (.inl rfl) rfl
  | true =>
    cases tx with
    | legacy parts some => exact plain _ ((encode_body parts).symm.trans all) (.inr rfl) rfl
    | empty version time => exact plain _ ((encode_body _).symm.trans all) (.inr rfl) rfl
    | segwit version ins outs time some =>
      refine (hashOpen (version := version) env sink short' fresh all body.raw.object
        body.raw.version).bind fun t done => ?_
      obtain ⟨pc, w, m1⟩ := t
      obtain ⟨at_, regs, w8, s, frozen⟩ := done
      dsimp only at at_ regs w8 s frozen
      subst at_
      have body := body.frozen frozen
      refine (hashMark sink short' s object body.segwit (w8.trans choice) regs).bind
        fun t done => ?_
      obtain ⟨pc, v, m2⟩ := t
      obtain ⟨at_, regs, v18, s, frozen⟩ := done
      dsimp only at at_ regs v18 s frozen
      subst at_
      exact hashSegwitTx sink short s (body.frozen frozen) regs v18

end BtcLean.Impl.ISA.RV64.Parse
