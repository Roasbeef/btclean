import BtcLean.Impl.ISA.RV64.EngineWitnessHashPush

/-!
  # The four operands before the RV64 key-hash comparison

  Checked claims:
  * The selected caller reaches Step +214 after pushing the locking
    script's actual twenty-byte hash, for any three scratch memories.
  * The computed and expected hashes are present simultaneously above
    the original signature and key, without a premise about equality.
    The comparison and signature check still lie ahead.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {n : Nat}

open BtcLean.Impl.ISA.Core.Copy (Prefix)

variable {a b c q z : State} {x : Word}


/-- The selected caller reaches the completed direct push on the same
checked path through the three explicit hash service responses. -/
def KeyHashPushedIn (m : Memory) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) : Prop :=
  HashThroughIn m i sig h signature key fun c =>
    ∃ t z w, AfterPublication m i sig h signature key c t ∧
      ReadyHash m i sig h signature key t z ∧ PushedHash m i sig h signature key z w

/-- The same checkpoint in the original zero-filled caller. -/
def KeyHashPushed (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  KeyHashPushedIn (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
    i sig h signature key

/-- The direct push reaches Step +214 at byte 23 with depth four,
opcode index two and charge two for any 20-byte locking hash. -/
theorem keyHashPushedIn {initial : Memory}
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed initial
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    KeyHashPushedIn initial i sig h signature key := by
  obtain ⟨images, ctx⟩ := lockingContextIn size ok
  apply HashThroughIn.continueWith (hashReadyIn valid fit unlock size ok)
  rintro _ _ _ _ ⟨t, z, post, ready⟩
  obtain ⟨w, pushed⟩ := ready.push (DigestLayout.setupIn ok).1 images (DigestLayout.imageIn ok)
    ctx (DigestLayout.reloadIn ok 26 rfl (text 24 rfl (by decide +kernel)))
    (DigestLayout.reloadIn ok 37 rfl (text 30 rfl (by decide +kernel))) size
  exact ⟨t, z, w, post, ready, pushed⟩

/-- The original caller specializes this path to its initial memory. -/
theorem keyHashPushed (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    KeyHashPushed i count sig h signature key :=
  keyHashPushedIn valid fit unlock size (stock valid fit unlock size)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
