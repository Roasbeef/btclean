import BtcLean.Impl.ISA.RV64.EngineWitnessSigningBodyFrame

/-!
  # The complete effective RV64 transaction at body entry

  Checked claims:
  * Both forms of scriptCode and every source output script survive.
  * The working header and both edited arrays retain their measured values.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer channel)

/-- The working header lies entirely between the caller's spills and
the new eight-byte buffer, including the two four-byte end fields. -/
theorem BodyFrame.header (held : BodyFrame m heap)
    (fields : SigningView body i method m) : SigningView body i method heap := by
  obtain ⟨v, inRows, room, outRows, cap, lock⟩ := fields
  constructor
  all_goals simp (disch := decide) only [TxCopy.SigningSlice, TxCopy.OutputSlice, held.read]
  exacts [v, inRows, room, outRows, cap, lock]

/-- The output script pool never overlaps the frame or fallback
storage, even at the last byte of the last output. -/
theorem BodyFrame.output (held : BodyFrame m heap) (limits : TxLimits body)
    (j : Nat) (hj : j < body.outputs.val.length)
    (k : Nat) (hk : k < body.outputs.val[j].scriptPubKey.code.val.length) :
    heap (TxFixture.outputScript body j + word k) =
      m (TxFixture.outputScript body j + word k) := by
  let xs := body.outputs.val.map (fun x => x.scriptPubKey.code.val)
  have width : xs.flatten.length ≤ 2 ^ 20 := by
    simpa only [xs, List.length_flatten, List.map_map, Function.comp_def] using limits.locking
  have valid : j < xs.length := by simpa only [xs, List.length_map]
  have offset : (xs.take j).flatten.length + k < xs.flatten.length := by
    have small : k < xs[j].length := by simpa only [xs, List.getElem_map]
    have decomp : xs.flatten =
        (xs.take j).flatten ++ (xs[j] ++ (xs.drop (j + 1)).flatten) := by
      conv => lhs; rw [← List.take_append_drop j xs]
      rw [List.flatten_append, List.drop_eq_getElem_cons valid, List.flatten_cons]
    rw [decomp, List.length_append, List.length_append]
    omega
  unfold TxFixture.outputScript TxFixture.scriptPtr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact held.byte (n := 2 ^ 20) (by decide) (by decide) (offset.trans_le width)

/-- The encoder entered on the measured transaction. Its two service
calls and local stores retain every input, output and script byte. -/
theorem BodyFrame.transaction (held : BodyFrame m heap) (limits : TxLimits body)
    (size : h.length = 20) (store : ptr = (if sig = h then deletionPtr else 0x9000))
    (before : SerializerData body i method ptr (LegacyInputs.keyHashScript h sig size) m) :
    SerializerData body i method ptr (LegacyInputs.keyHashScript h sig size) heap := by
  refine ⟨before.valid, before.regular, held.header before.fields,
    before.data.lower held.low (by decide), ?_, fun j hj k hk =>
      (held.output limits j hj k hk).trans (before.outputs j hj k hk)⟩
  intro j hj
  have fit : j < 25 := by
    change j < (keyHashCode h sig).length at hj
    rw [keyHashCode_length size] at hj
    split at hj <;> omega
  exact (held.byte (a := ptr) (by rw [store]; split <;> decide)
    (by rw [store]; split <;> decide) fit).trans (before.program j hj)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
