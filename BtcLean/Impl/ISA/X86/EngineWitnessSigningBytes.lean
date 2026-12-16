import BtcLean.Impl.ISA.X86.EngineWitnessSigningSlice
import BtcLean.Impl.ISA.Spend.TxCopyBody

/-!
  # Script bytes in the signing transaction

  Checked claims:
  * The processed script and every output
    script remain available after the edits through both pointer arrays.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

/-- Neither local header nor a high-vector edit touches the earlier
program or the source transaction's script pools. -/
theorem SigningFrame.byte (held : SigningFrame m heap)
    (lo : 0x9000 ≤ ptr.toNat) (hi : ptr.toNat + n ≤ 0x4070000) (k : Nat) (hk : k < n) :
    heap (ptr + word k) = m (ptr + word k) := by
  have width : (word k).toNat = k := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have plus : (ptr + word k).toNat = ptr.toNat + (word k).toNat :=
    BitVec.toNat_add_of_lt (by omega)
  have a : (signingSP + 72).toNat + 64 ≤ 0x9000 := by decide
  have b : (signingSP + 144).toNat + 64 ≤ 0x9000 := by decide
  have eq := held.read (x := ptr + word k) (n := 1) (by omega)
    (separate (by omega) (by omega) (.inl (by omega)))
    (separate (by omega) (by omega) (.inl (by omega)))
  rw [BtcLean.Impl.Btcd.RiscV.readByte, BtcLean.Impl.Btcd.RiscV.readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The locking script at each original output still has its prior
bytes, including when a signing mode omits it from serialization. -/
theorem SigningFrame.outputBytes (held : SigningFrame m heap)
    (original : TxFixture.BodyAt m (window 0 + 8) i body)
    (j : Nat) (hj : j < body.outputs.val.length)
    (k : Nat) (hk : k < body.outputs.val[j].scriptPubKey.code.val.length) :
    heap (TxFixture.outputScript body j + word k) =
      body.outputs.val[j].scriptPubKey.code.val[k].toBitVec := by
  let xs := body.outputs.val.map (fun x => x.scriptPubKey.code.val)
  have bound : xs.flatten.length ≤ 2 ^ 20 := by
    simpa only [xs, List.length_flatten, List.map_map, Function.comp_def]
      using original.limits.locking
  have fit : j < xs.length := by simpa only [xs, List.length_map] using hj
  have sum : (xs.take j).flatten.length + body.outputs.val[j].scriptPubKey.code.val.length ≤
      xs.flatten.length := by
    have eq : xs[j].length = body.outputs.val[j].scriptPubKey.code.val.length := by
      simp only [xs, List.getElem_map]
    conv => rhs; rw [← List.take_append_drop j xs]
    rw [List.flatten_append, List.drop_eq_getElem_cons fit, List.flatten_cons,
      List.length_append, List.length_append, eq]
    omega
  have address : (TxFixture.outputScript body j).toNat =
      0x3200000 + (xs.take j).flatten.length := by
    rw [TxFixture.outputScript, TxFixture.scriptPtr, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    change (0x3200000 + (xs.take j).flatten.length % _) % _ = _
    omega
  exact (held.byte (ptr := TxFixture.outputScript body j) (by omega) (by omega) k hk).trans
    ((original.output j hj).2.2 k hk)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
