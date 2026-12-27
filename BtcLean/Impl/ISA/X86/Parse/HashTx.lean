import BtcLean.Impl.ISA.X86.Parse.HashEnd
import BtcLean.Impl.ISA.X86.Parse.HashWitness
import BtcLean.Impl.ISA.RV64.Parse.HashTx

/-!
  # `SerializeTransaction` with a hasher on x86-64

  Checked claims:
  * `leads_hashTx`: the function hands the encoding of a transaction to the
    hasher, with or without the witness data, and returns.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (witnessStacks_segwit)
open BtcLean.Impl.ISA.RV64.Parse (BodyAt counted_length encode_body input_length output_length
  stackBytes)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Core.Sha (Buffered)
open Chain Wide

variable {p : Permissions} {lib : Library} {fs v h : Word} {m : Memory}
  {r : Nat → Word} {message : List UInt8} {f : Flags} {tx : Tx} {allow : Bool}

/-- The function returns with the message in the hasher. -/
abbrev TxHashed (h : Word) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (message : List UInt8) : State → Prop :=
  Returned saved ⟨coreAMD64HashTxBase, r, f, m, fs⟩ [(r 4 - 4312#64, 4312), (h, 104)]
    fun _ heap => Buffered heap h message

/-- `SerializeTransaction` with a hasher as its stream. The hasher takes the
encoding of the transaction, with or without the witness data. -/
theorem leads_hashTx (env : HashEnv p lib fs v m) (sink : HashSink p r (r 6) h 4312 m)
    (fresh : Buffered m h []) (body : BodyAt (user p) (r 7) tx m)
    (choice : r 2 = if allow then 1#64 else 0#64)
    (all : (if allow then Codec.encode tx else Codec.encode tx.body) = message)
    (short : message.length < 2 ^ 32) :
    Leads p lib ⟨coreAMD64HashTxBase, r, f, m, fs⟩ (TxHashed h r f m fs message) := by
  have short' : message.length < 2 ^ 63 := by omega
  have given : RV64.Chain.Given (user p) 8 (r 7, 56) := body.raw.object
  have plain (left : List UInt8) (mark : (allow && tx.isSegWit) = false)
      (split : Codec.encode tx.body.version ++ left = message)
      (eq : left = Codec.encode tx.body.inputs ++
        (Codec.encode tx.body.outputs ++ Codec.encode tx.body.lockTime)) :
      Leads p lib ⟨coreAMD64HashTxBase, r, f, m, fs⟩ (TxHashed h r f m fs message) := by
    refine (hashStart (tx := tx) (allow := allow) (left := left) env sink fresh body choice short'
      (by rw [mark]; exact split)).bind fun t done => ?_
    obtain ⟨pc, w, g, m1, fs1⟩ := t
    obtain ⟨at_, tls, s⟩ := done
    dsimp only at at_ tls s
    subst at_ tls
    rw [mark, eq] at s
    have fits := s.fits
    simp only [List.length_append] at fits
    have few := counted_length input_length tx.body.inputs
    refine (hashInputs sink short' (by omega) s body.raw.inputs).bind fun t done => ?_
    obtain ⟨pc, w, g, m2, fs2⟩ := t
    obtain ⟨at_, tls, s⟩ := done
    dsimp only at at_ tls s
    subst at_ tls
    have few := counted_length output_length tx.body.outputs
    refine (hashOutputs sink short' (by omega) s body.raw.outputs).bind fun t done => ?_
    obtain ⟨pc, w, g, m3, fs3⟩ := t
    obtain ⟨at_, tls, s⟩ := done
    dsimp only at at_ tls s
    subst at_ tls
    refine (noWitness sink s).bind fun t done => ?_
    obtain ⟨pc, w, g, m4, fs4⟩ := t
    obtain ⟨at_, tls, s⟩ := done
    dsimp only at at_ tls s
    subst at_ tls
    exact lockEnd sink short' s given body.raw.lockTime
  cases allow with
  | false => exact plain _ rfl ((encode_body tx.body).symm.trans all) rfl
  | true =>
    cases tx with
    | legacy parts some => exact plain _ rfl ((encode_body parts).symm.trans all) rfl
    | empty version time => exact plain _ rfl ((encode_body _).symm.trans all) rfl
    | segwit version ins outs time some =>
      have split : Codec.encode version ++ ([0x00, 0x01] ++
          (Codec.encode (segwitInputs ins) ++ (Codec.encode outs ++
            (encodeElems (segwitWitnesses ins) ++ Codec.encode time)))) = message := by
        refine Eq.trans ?_ all
        change _ = Codec.encode version ++ 0x00 :: 0x01 :: encodeSegwitBody ins outs time
        simp only [encodeSegwitBody, List.append_assoc, List.cons_append, List.nil_append]
      refine (hashStart (tx := .segwit version ins outs time some) (allow := true) env sink fresh
        body choice short' split).bind fun t done => ?_
      obtain ⟨pc, w, g, m1, fs1⟩ := t
      obtain ⟨at_, tls, s⟩ := done
      dsimp only at at_ tls s
      subst at_ tls
      have fits := s.fits
      simp only [List.length_append] at fits
      have few : ins.val.length ≤ (Codec.encode (segwitInputs ins)).length := by
        have := counted_length input_length (segwitInputs ins)
        rwa [show (segwitInputs ins).val.length = ins.val.length from List.length_map _] at this
      have inputs : RV64.Chain.VectorAt (user p) (RV64.Chain.InputAt (user p)) 104 (r 7)
          (segwitInputs ins).val m := body.raw.inputs
      have count : (segwitInputs ins).val.length = ins.val.length := List.length_map _
      refine (hashInputs (ins := segwitInputs ins) sink short' (by omega) s inputs).bind
        fun t done => ?_
      obtain ⟨pc, w, g, m2, fs2⟩ := t
      obtain ⟨at_, tls, s⟩ := done
      dsimp only at at_ tls s
      subst at_ tls
      have few' := counted_length output_length outs
      have fits := s.fits
      simp only [List.length_append] at fits
      refine (hashOutputs (ins := outs) sink short' (by omega) s body.raw.outputs).bind
        fun t done => ?_
      obtain ⟨pc, w, g, m3, fs3⟩ := t
      obtain ⟨at_, tls, s⟩ := done
      dsimp only at at_ tls s
      subst at_ tls
      obtain ⟨header, c, first, second, small, _⟩ := inputs
      have size : (segwitWitnesses ins).length = ins.val.length := List.length_map _
      rw [count, ← size] at second small
      have many : segwitWitnesses ins ≠ [] := by
        obtain ⟨x, mem, _⟩ := some
        intro none
        exact List.ne_nil_of_mem mem (List.map_eq_nil_iff.mp none)
      have witness := body.raw.witness
      rw [first, witnessStacks_segwit] at witness
      refine (hashWitness sink short many small s witness header first second).bind
        fun t done => ?_
      obtain ⟨pc, w, g, m4, fs4⟩ := t
      obtain ⟨at_, tls, s⟩ := done
      dsimp only at at_ tls s
      subst at_ tls
      exact lockEnd sink short' s given body.raw.lockTime

end BtcLean.Impl.ISA.X86.Parse
